"""Classical-quantum homogeneous OFPS `det(I - z M_cont)` unit-disk stability certifier."""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

from probcert.checker import CheckVerdict, verify_envelope
from probcert.ir import mat_to_json, poly_to_json, wrap_envelope
from probcert.poly import RatPoly, exact_moments, poly_eval, series_unroll
from probcert.synthesizer import synthesize_dilated_bezoutian


@dataclass(frozen=True)
class QuantumOFPSResult:
    certified: bool
    reason: str
    char_poly: RatPoly
    envelope: dict[str, Any] | None = None
    verdict: CheckVerdict | None = None
    series: list[Fraction] | None = None
    moments: dict[str, Fraction] | None = None


def char_poly_I_minus_zM(M: Sequence[Sequence[Fraction]]) -> RatPoly:
    """Exact rational Faddeev-LeVerrier computation of `det(I - z M)` for any d x d matrix."""
    d = len(M)
    if d == 0 or any(len(row) != d for row in M):
        raise ValueError("M must be a non-empty square matrix")
    # Compute det(I - z M) = 1 + c_1 z + ... + c_d z^d where B_k = M B_{k-1} + c_{k-1} I, c_k = -tr(M B_{k-1}) / k
    coeffs: list[Fraction] = [Fraction(1)]
    # Start with B_0 = I
    B: list[list[Fraction]] = [[Fraction(1 if i == j else 0) for j in range(d)] for i in range(d)]
    for k in range(1, d + 1):
        # Compute MB = M * B
        MB = [
            [sum((M[i][t] * B[t][j] for t in range(d)), Fraction(0)) for j in range(d)]
            for i in range(d)
        ]
        tr_mb = sum((MB[i][i] for i in range(d)), Fraction(0))
        ck = -tr_mb / Fraction(k)
        coeffs.append(ck)
        if k < d:
            B = [
                [MB[i][j] + (ck if i == j else Fraction(0)) for j in range(d)]
                for i in range(d)
            ]
    return coeffs


def certify_quantum_ofps(
    M: Sequence[Sequence[Fraction]],
    P_out: Sequence[Fraction] | None = None,
    require_norm: bool = False,
    series_terms: int = 10,
    radii: Sequence[Fraction] | None = None,
) -> QuantumOFPSResult:
    """Certify unit-disk invertibility of `I - z M_cont` for 2x2 (Jury) or 3x3 (Dilated Bezoutian)."""
    mat = [[Fraction(v) for v in row] for row in M]
    d = len(mat)
    cp = char_poly_I_minus_zM(mat)
    cp_at_1 = poly_eval(cp, Fraction(1))
    p_out_poly = [Fraction(v) for v in P_out] if P_out is not None else [cp_at_1]

    if d == 2:
        payload: dict[str, Any] = {
            "cert_type": "quantum_ofps2",
            "M": mat_to_json(mat),
            "P_out": poly_to_json(p_out_poly),
            "require_norm": require_norm,
        }
        env = wrap_envelope(payload, metadata={"dim": 2})
        verdict = verify_envelope(env, use_native=True)
        if not verdict.accepted:
            return QuantumOFPSResult(False, verdict.reason, cp, envelope=env, verdict=verdict)
        return QuantumOFPSResult(
            True,
            "certified",
            cp,
            envelope=env,
            verdict=verdict,
            series=series_unroll(p_out_poly, cp, series_terms),
            moments=exact_moments(p_out_poly, cp),
        )

    if d == 3:
        zf = synthesize_dilated_bezoutian(cp, radii=radii)
        if zf is None:
            return QuantumOFPSResult(False, "Failed to certify 3x3 det(I - z M) via Dilated Bezoutian", cp)
        payload = {
            "cert_type": "quantum_ofps3",
            "M": mat_to_json(mat),
            "r": zf["r"],
            "scale": zf["scale"],
            "U": zf["U"],
            "D": zf["D"],
        }
        env = wrap_envelope(payload, metadata={"dim": 3})
        verdict = verify_envelope(env, use_native=True)
        if not verdict.accepted:
            return QuantumOFPSResult(False, verdict.reason, cp, envelope=env, verdict=verdict)
        return QuantumOFPSResult(
            True,
            "certified",
            cp,
            envelope=env,
            verdict=verdict,
            series=series_unroll(p_out_poly, cp, series_terms),
            moments=exact_moments(p_out_poly, cp),
        )

    return QuantumOFPSResult(False, f"Unsupported quantum OFPS dimension {d} (supported: 2, 3)", cp)
