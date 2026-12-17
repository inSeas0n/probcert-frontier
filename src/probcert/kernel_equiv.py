"""Second-order rational loop kernel composition, equivalence certification, and Z3 counterexamples."""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

from probcert.checker import CheckVerdict, verify_envelope
from probcert.ir import KernelSpec, biv_to_json, wrap_envelope
from probcert.poly import (
    BivPoly,
    RatPoly,
    biv_eq,
    biv_eval,
    biv_eval_at_u,
    biv_mul,
    poly_add,
    poly_mul,
    poly_scale,
)


@dataclass(frozen=True)
class KernelEquivResult:
    equivalent: bool
    reason: str
    envelope: dict[str, Any] | None = None
    verdict: CheckVerdict | None = None
    counterexample: dict[str, Any] | None = None


def compose_kernel_mixture(
    K: KernelSpec,
    inputs: Sequence[tuple[Fraction, Fraction]],
) -> tuple[RatPoly, RatPoly]:
    """Exact rational composition of `K(u, z)` with finite weighted input mixture `[(w_k, u_k)]`."""
    p_acc: RatPoly = []
    q_acc: RatPoly = [Fraction(1)]
    for w, u in inputs:
        p1 = poly_scale(w, biv_eval_at_u(K.num, u))
        q1 = biv_eval_at_u(K.den, u)
        p_acc = poly_add(poly_mul(p1, q_acc), poly_mul(p_acc, q1))
        q_acc = poly_mul(q1, q_acc)
    return p_acc, q_acc


def find_kernel_counterexample(
    K1: KernelSpec,
    K2: KernelSpec,
    timeout_ms: int = 3000,
) -> dict[str, Any] | None:
    """Find an exact rational separating pair `(u, z)` via Z3 (with deterministic grid fallback)."""
    # Fast deterministic rational grid probe first (instant for small rational loops)
    grid = [
        Fraction(0),
        Fraction(1, 2),
        Fraction(1, 3),
        Fraction(1, 4),
        Fraction(2, 3),
        Fraction(3, 4),
        Fraction(1),
    ]
    for u in grid:
        for z in grid:
            q1 = biv_eval(K1.den, u, z)
            q2 = biv_eval(K2.den, u, z)
            if q1 == 0 or q2 == 0:
                continue
            p1 = biv_eval(K1.num, u, z)
            p2 = biv_eval(K2.num, u, z)
            if p1 * q2 != p2 * q1:
                return {
                    "u": str(u),
                    "z": str(z),
                    "K1": str(p1 / q1),
                    "K2": str(p2 / q2),
                    "source": "exact_grid",
                }
    try:
        import z3
    except ImportError:
        return None

    def _eval_z3(biv: BivPoly, u_v: Any, z_v: Any) -> Any:
        tot: Any = z3.RealVal(0)
        up: Any = z3.RealVal(1)
        for row in biv:
            sub: Any = z3.RealVal(0)
            zp: Any = z3.RealVal(1)
            for c in row:
                sub = sub + z3.Q(c.numerator, c.denominator) * zp
                zp = zp * z_v
            tot = tot + sub * up
            up = up * u_v
        return tot

    s = z3.Solver()
    s.set("timeout", timeout_ms)
    u_s, z_s = z3.Reals("u z")
    P1 = _eval_z3(K1.num, u_s, z_s)
    Q1 = _eval_z3(K1.den, u_s, z_s)
    P2 = _eval_z3(K2.num, u_s, z_s)
    Q2 = _eval_z3(K2.den, u_s, z_s)
    s.add(u_s >= 0, u_s <= 1, z_s >= 0, z_s <= 1, Q1 != 0, Q2 != 0, P1 * Q2 != P2 * Q1)
    if s.check() == z3.sat:
        m = s.model()
        return {
            "u": str(m.evaluate(u_s, model_completion=True)),
            "z": str(m.evaluate(z_s, model_completion=True)),
            "K1": f"({m.evaluate(P1, model_completion=True)})/({m.evaluate(Q1, model_completion=True)})",
            "K2": f"({m.evaluate(P2, model_completion=True)})/({m.evaluate(Q2, model_completion=True)})",
            "source": "z3_qfnra",
        }
    return None


def certify_kernel_equivalence(K1: KernelSpec, K2: KernelSpec) -> KernelEquivResult:
    """Certify all-inputs second-order loop kernel equivalence or return a concrete counterexample."""
    payload: dict[str, Any] = {
        "cert_type": "kernel_equiv",
        "K1": {"num": biv_to_json(K1.num), "den": biv_to_json(K1.den)},
        "K2": {"num": biv_to_json(K2.num), "den": biv_to_json(K2.den)},
    }
    if not biv_eq(biv_mul(K1.num, K2.den), biv_mul(K2.num, K1.den)):
        cex = find_kernel_counterexample(K1, K2)
        return KernelEquivResult(
            False,
            "Loop kernels are NOT equivalent for all inputs (P1*Q2 != P2*Q1)",
            counterexample=cex,
        )
    env = wrap_envelope(payload, metadata={"k1": K1.name, "k2": K2.name})
    verdict = verify_envelope(env, use_native=True)
    if not verdict.accepted:
        return KernelEquivResult(False, f"Self-verification failed: {verdict.reason}", envelope=env, verdict=verdict)
    return KernelEquivResult(True, "certified_equivalent", envelope=env, verdict=verdict)
