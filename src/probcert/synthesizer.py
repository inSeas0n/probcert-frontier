"""Untrusted exact-rational + Z3 certificate synthesizer (every output is self-checked by checker.py)."""

from __future__ import annotations

import math
from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

from probcert.checker import CheckVerdict, verify_envelope
from probcert.ir import LoopSpec, mat_to_json, poly_to_json, wrap_envelope
from probcert.poly import (
    RatPoly,
    backward_cholesky_udut,
    bezoutian_matrix,
    check_jury_deg1,
    check_jury_deg2,
    clear_poly_denominators,
    dilated_coeffs,
    exact_moments,
    frac_to_pair,
    poly_degree,
    poly_divmod,
    poly_eval,
    poly_gcd,
    poly_primitive_int,
    poly_trim,
    series_unroll,
)

DEFAULT_DILATION_RADII: tuple[Fraction, ...] = (
    Fraction(3, 2),
    Fraction(5, 4),
    Fraction(9, 8),
    Fraction(17, 16),
    Fraction(33, 32),
    Fraction(65, 64),
    Fraction(129, 128),
    Fraction(257, 256),
    Fraction(1001, 1000),
    Fraction(10001, 10000),
)


@dataclass(frozen=True)
class SynthesisResult:
    success: bool
    reason: str
    envelope: dict[str, Any] | None = None
    verdict: CheckVerdict | None = None
    P: RatPoly | None = None
    Q: RatPoly | None = None
    series: list[Fraction] | None = None
    moments: dict[str, Fraction] | None = None
    counterexample: dict[str, Any] | None = None


def _try_find_unit_disk_root_z3(Q: Sequence[Fraction]) -> dict[str, Any] | None:
    """Optional Z3 root counterexample extraction on failed zero-freeness synthesis."""
    try:
        import z3
    except ImportError:
        return None
    s = z3.Solver()
    s.set("timeout", 3000)
    x, y = z3.Reals("x y")
    re_sum: Any = z3.RealVal(0)
    im_sum: Any = z3.RealVal(0)
    px: Any = z3.RealVal(1)
    py: Any = z3.RealVal(0)
    for c in Q:
        cz = z3.Q(c.numerator, c.denominator)
        re_sum = re_sum + cz * px
        im_sum = im_sum + cz * py
        px, py = px * x - py * y, px * y + py * x
    s.add(x * x + y * y <= 1, re_sum == 0, im_sum == 0)
    if s.check() == z3.sat:
        m = s.model()
        return {
            "x": str(m.evaluate(x, model_completion=True)),
            "y": str(m.evaluate(y, model_completion=True)),
            "norm_sq": str(m.evaluate(x * x + y * y, model_completion=True)),
        }
    return None


def synthesize_dilated_bezoutian(
    Q: Sequence[Fraction],
    radii: Sequence[Fraction] | None = None,
) -> dict[str, Any] | None:
    """Synthesize an exact Dilated Schur-Cohn-Bezoutian certificate for any degree >= 1."""
    q_trim = poly_trim(Q)
    d = poly_degree(q_trim)
    if d <= 0:
        return None
    cand_radii = radii if radii is not None else DEFAULT_DILATION_RADII
    for r in cand_radii:
        if r <= 1:
            continue
        raw = [q_trim[k] * (r**k) for k in range(d + 1)]
        _, lcm_d = clear_poly_denominators(raw)
        scale = Fraction(lcm_d, 1)
        c = dilated_coeffs(q_trim, d, r, scale)
        # Ensure positive constant term sign doesn't break anything; H_c is quadratic in c
        H = bezoutian_matrix(c, d)
        fac = backward_cholesky_udut(H)
        if fac is not None:
            U, D = fac
            return {
                "kind": "dilated_bezoutian",
                "degree": d,
                "r": frac_to_pair(r),
                "scale": frac_to_pair(scale),
                "U": mat_to_json(U),
                "D": poly_to_json(D),
            }
    return None


def synthesize_zero_free_cert(
    Q: Sequence[Fraction],
    prefer_bezoutian: bool = False,
    radii: Sequence[Fraction] | None = None,
) -> dict[str, Any] | None:
    """Synthesize a proof-carrying `ZeroFreeCert` for `Q(z)` on `|z| <= 1`."""
    q_trim = poly_trim(Q)
    d = poly_degree(q_trim)
    if d < 0:
        return None
    if d == 0:
        # Constant nonzero polynomial: represent as deg-1 Jury with a1 = 0 if a0 > 0
        a0 = q_trim[0]
        if a0 > 0:
            return {"kind": "jury_deg1", "coeffs": [frac_to_pair(a0), [0, 1]]}
        return None

    if not prefer_bezoutian:
        if d == 1 and check_jury_deg1(q_trim[0], q_trim[1]):
            return {"kind": "jury_deg1", "coeffs": [frac_to_pair(q_trim[0]), frac_to_pair(q_trim[1])]}
        if d == 2 and check_jury_deg2(q_trim[0], q_trim[1], q_trim[2]):
            return {
                "kind": "jury_deg2",
                "coeffs": [frac_to_pair(q_trim[0]), frac_to_pair(q_trim[1]), frac_to_pair(q_trim[2])],
            }
    return synthesize_dilated_bezoutian(q_trim, radii=radii)


def reduce_rational_gf(P: Sequence[Fraction], Q: Sequence[Fraction]) -> tuple[RatPoly, RatPoly]:
    """Cancel any common polynomial factors (eliminating spurious hidden poles like BUG1a)
    and normalize to coprime integer coefficients with Q(0) > 0."""
    p_t = poly_trim(P)
    q_t = poly_trim(Q)
    if not q_t:
        raise ZeroDivisionError("Zero denominator polynomial")
    g = poly_gcd(p_t, q_t)
    if poly_degree(g) >= 1:
        p_t, _ = poly_divmod(p_t, g)
        q_t, _ = poly_divmod(q_t, g)
    # Clear common denominators across both P and Q together to preserve ratio P/Q!
    all_coeffs = p_t + q_t
    _, lcm_d = clear_poly_denominators(all_coeffs)
    p_ints = [int(c * lcm_d) for c in p_t]
    q_ints = [int(c * lcm_d) for c in q_t]
    g_int = 0
    for v in (*p_ints, *q_ints):
        g_int = math.gcd(g_int, abs(v))
    if g_int > 1:
        p_ints = [v // g_int for v in p_ints]
        q_ints = [v // g_int for v in q_ints]
    # Make Q(0) > 0 (or leading coeff positive if Q(0) == 0)
    sign_ref = q_ints[0] if q_ints and q_ints[0] != 0 else (q_ints[-1] if q_ints else 1)
    if sign_ref < 0:
        p_ints = [-v for v in p_ints]
        q_ints = [-v for v in q_ints]
    return [Fraction(v, 1) for v in p_ints], [Fraction(v, 1) for v in q_ints]


def synthesize_fixed_point(
    spec: LoopSpec,
    series_terms: int = 12,
    prefer_bezoutian: bool = False,
    radii: Sequence[Fraction] | None = None,
) -> SynthesisResult:
    """Synthesize and self-verify a `fixed_point` ProbCert certificate for `A(z) H(z) = B(z)`."""
    if not poly_trim(spec.A):
        return SynthesisResult(False, "Degenerate loop equation: A(z) is identically zero")

    P, Q = reduce_rational_gf(spec.B, spec.A)
    zf = synthesize_zero_free_cert(Q, prefer_bezoutian=prefer_bezoutian, radii=radii)
    if zf is None:
        cex = _try_find_unit_disk_root_z3(Q)
        return SynthesisResult(
            False,
            "Failed to certify closed-unit-disk zero-freeness of denominator Q(z)",
            P=P,
            Q=Q,
            counterexample=cex,
        )

    payload: dict[str, Any] = {
        "cert_type": "fixed_point",
        "A": poly_to_json(poly_trim(spec.A)),
        "B": poly_to_json(poly_trim(spec.B)),
        "P": poly_to_json(P),
        "Q": poly_to_json(Q),
        "zf": zf,
        "require_norm": spec.require_norm,
    }
    env = wrap_envelope(payload, metadata={"name": spec.name, "signed": spec.signed})
    verdict = verify_envelope(env, use_native=True)
    if not verdict.accepted:
        return SynthesisResult(False, f"Self-verification failed: {verdict.reason}", envelope=env, verdict=verdict, P=P, Q=Q)

    ser = series_unroll(P, Q, series_terms)
    moms = exact_moments(P, Q)
    return SynthesisResult(
        True,
        "certified",
        envelope=env,
        verdict=verdict,
        P=P,
        Q=Q,
        series=ser,
        moments=moms,
    )


def synthesize_bayes_posterior(
    P_obs: Sequence[Fraction],
    Q_obs: Sequence[Fraction],
    series_terms: int = 12,
) -> SynthesisResult:
    """Synthesize and self-verify an exact normalized Bayesian posterior ProbCert certificate."""
    p_obs = poly_trim(P_obs)
    q_obs = poly_primitive_int(Q_obs) if poly_trim(Q_obs) else []
    # Keep P_obs / Q_obs exact by using the original unscaled P_obs, Q_obs after canceling gcd
    p_obs, q_obs = reduce_rational_gf(P_obs, Q_obs)
    p1 = poly_eval(p_obs, Fraction(1))
    q1 = poly_eval(q_obs, Fraction(1))
    if p1 * q1 <= 0:
        return SynthesisResult(False, "Bayesian evidence O_obs(1) <= 0 (conditioning impossible)")

    # Posterior = (q1 * P_obs) / (p1 * Q_obs), reduced to primitive coprime integer polynomials
    p_post_raw = [q1 * c for c in p_obs]
    q_post_raw = [p1 * c for c in q_obs]
    p_post, q_post = reduce_rational_gf(p_post_raw, q_post_raw)

    zf_obs = synthesize_zero_free_cert(q_obs)
    zf_post = synthesize_zero_free_cert(q_post)
    if zf_obs is None or zf_post is None:
        return SynthesisResult(
            False,
            "Denominator failed closed-unit-disk zero-freeness",
            counterexample=_try_find_unit_disk_root_z3(q_obs),
        )

    payload: dict[str, Any] = {
        "cert_type": "bayes_posterior",
        "P_obs": poly_to_json(p_obs),
        "Q_obs": poly_to_json(q_obs),
        "P_post": poly_to_json(p_post),
        "Q_post": poly_to_json(q_post),
        "zf_obs": zf_obs,
        "zf_post": zf_post,
    }
    env = wrap_envelope(payload, metadata={"evidence": frac_to_pair(p1 / q1)})
    verdict = verify_envelope(env, use_native=True)
    if not verdict.accepted:
        return SynthesisResult(False, f"Self-verification failed: {verdict.reason}", envelope=env, verdict=verdict)
    return SynthesisResult(
        True,
        "certified",
        envelope=env,
        verdict=verdict,
        P=p_post,
        Q=q_post,
        series=series_unroll(p_post, q_post, series_terms),
        moments=exact_moments(p_post, q_post),
    )


def synthesize_exp_tail(
    P: Sequence[Fraction],
    Q: Sequence[Fraction],
    N: int,
    radii: Sequence[Fraction] | None = None,
) -> SynthesisResult:
    """Synthesize a certified exponential tail bound `Pr[X >= N] <= O(r) / r^N`."""
    p_red, q_red = reduce_rational_gf(P, Q)
    d = poly_degree(q_red)
    if d <= 0:
        return SynthesisResult(False, "Constant denominator has finite support (no infinite tail)")

    cand_radii = radii if radii is not None else DEFAULT_DILATION_RADII
    best_env: dict[str, Any] | None = None
    best_bound: Fraction | None = None

    for r in cand_radii:
        if r <= 1:
            continue
        qr = poly_eval(q_red, r)
        pr = poly_eval(p_red, r)
        if qr <= 0 or pr < 0:
            continue
        zf = synthesize_dilated_bezoutian(q_red, radii=[r])
        if zf is None:
            continue
        bound = pr / (qr * (r**N))
        if best_bound is None or bound < best_bound:
            payload: dict[str, Any] = {
                "cert_type": "exp_tail",
                "P": poly_to_json(p_red),
                "Q": poly_to_json(q_red),
                "degree": d,
                "r": zf["r"],
                "scale": zf["scale"],
                "U": zf["U"],
                "D": zf["D"],
                "N": N,
                "bound": frac_to_pair(bound),
            }
            env = wrap_envelope(payload, metadata={"O_at_r": frac_to_pair(pr / qr)})
            verdict = verify_envelope(env, use_native=True)
            if verdict.accepted:
                best_bound = bound
                best_env = env

    if best_env is None or best_bound is None:
        return SynthesisResult(False, "Could not find a valid dilation radius r > 1 certifying exp_tail")
    verdict = verify_envelope(best_env, use_native=True)
    return SynthesisResult(
        True,
        "certified",
        envelope=best_env,
        verdict=verdict,
        P=p_red,
        Q=q_red,
        moments={"bound": best_bound},
    )
