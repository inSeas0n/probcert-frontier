"""ProbCert v1.0.0 — Z3 QF_NRA/QF_LIA Symbolic Verification Suite.

Verifies every core mathematical obligation PC1a–PC5 with paired:
  - SAT anti-vacuity checks (hypotheses are jointly satisfiable), and
  - UNSAT negation checks (universal soundness holds with zero counterexamples),
plus concrete BUG1a–BUG5 adversarial witnesses and automated counterexample
root / separating-input extraction.
"""

from __future__ import annotations

import json
import sys
import time
from collections.abc import Sequence
from dataclasses import asdict, dataclass
from fractions import Fraction
from typing import Any

import z3


@dataclass(frozen=True)
class CheckResult:
    name: str
    category: str
    passed: bool
    status: str
    elapsed_ms: float
    witness: dict[str, Any]


def _frac_to_z3(val: Fraction | int) -> Any:
    f = Fraction(val)
    return z3.Q(f.numerator, f.denominator)


def _eval_poly_complex_z3(
    coeffs: Sequence[Fraction | int],
    x: Any,
    y: Any,
) -> tuple[Any, Any]:
    """Evaluate real-coefficient polynomial sum_k c_k (x + i y)^k as (Re, Im)."""
    re_sum: Any = z3.RealVal(0)
    im_sum: Any = z3.RealVal(0)
    px: Any = z3.RealVal(1)
    py: Any = z3.RealVal(0)
    for c in coeffs:
        cz = _frac_to_z3(c)
        re_sum = re_sum + cz * px
        im_sum = im_sum + cz * py
        px, py = px * x - py * y, px * y + py * x
    return re_sum, im_sum


def find_unit_disk_root_z3(
    coeffs: Sequence[Fraction | int],
    timeout_ms: int = 5000,
) -> dict[str, Any] | None:
    """Search for a complex root z = x + i y in the closed unit disk x^2 + y^2 <= 1."""
    s = z3.Solver()
    s.set("timeout", timeout_ms)
    x, y = z3.Reals("x y")
    re_p, im_p = _eval_poly_complex_z3(coeffs, x, y)
    s.add(x * x + y * y <= 1, re_p == 0, im_p == 0)
    if s.check() == z3.sat:
        m = s.model()
        return {
            "x": str(m.evaluate(x, model_completion=True)),
            "y": str(m.evaluate(y, model_completion=True)),
            "norm_sq": str(m.evaluate(x * x + y * y, model_completion=True)),
        }
    return None


def _eval_biv_z3(
    poly_u: Sequence[Sequence[Fraction | int]],
    u: Any,
    z: Any,
) -> Any:
    total: Any = z3.RealVal(0)
    u_pow: Any = z3.RealVal(1)
    for p_z in poly_u:
        sub: Any = z3.RealVal(0)
        z_pow: Any = z3.RealVal(1)
        for c in p_z:
            sub = sub + _frac_to_z3(c) * z_pow
            z_pow = z_pow * z
        total = total + sub * u_pow
        u_pow = u_pow * u
    return total


def find_kernel_counterexample_z3(
    p1: Sequence[Sequence[Fraction | int]],
    q1: Sequence[Sequence[Fraction | int]],
    p2: Sequence[Sequence[Fraction | int]],
    q2: Sequence[Sequence[Fraction | int]],
    timeout_ms: int = 5000,
) -> dict[str, Any] | None:
    """Find an exact rational pair (u, z) in [0, 1]^2 separating K1=P1/Q1 from K2=P2/Q2."""
    s = z3.Solver()
    s.set("timeout", timeout_ms)
    u, z = z3.Reals("u z")
    P1 = _eval_biv_z3(p1, u, z)
    Q1 = _eval_biv_z3(q1, u, z)
    P2 = _eval_biv_z3(p2, u, z)
    Q2 = _eval_biv_z3(q2, u, z)
    s.add(u >= 0, u <= 1, z >= 0, z <= 1, Q1 != 0, Q2 != 0, P1 * Q2 != P2 * Q1)
    if s.check() == z3.sat:
        m = s.model()
        return {
            "u": str(m.evaluate(u, model_completion=True)),
            "z": str(m.evaluate(z, model_completion=True)),
            "K1": f"({m.evaluate(P1, model_completion=True)})/({m.evaluate(Q1, model_completion=True)})",
            "K2": f"({m.evaluate(P2, model_completion=True)})/({m.evaluate(Q2, model_completion=True)})",
        }
    return None


def _run_paired_sat_unsat(
    name: str,
    category: str,
    hyps: Sequence[Any],
    concl: Any,
    sample_vars: Sequence[Any],
    timeout_ms: int = 10000,
) -> CheckResult:
    t0 = time.perf_counter()
    s_sat = z3.Solver()
    s_sat.set("timeout", timeout_ms)
    s_sat.add(*hyps)
    r_sat = s_sat.check()

    s_unsat = z3.Solver()
    s_unsat.set("timeout", timeout_ms)
    s_unsat.add(*hyps, z3.Not(concl))
    r_unsat = s_unsat.check()

    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    witness: dict[str, Any] = {}
    if r_sat == z3.sat:
        m = s_sat.model()
        witness = {str(v): str(m.evaluate(v, model_completion=True)) for v in sample_vars}
    passed = r_sat == z3.sat and r_unsat == z3.unsat
    status = f"antivac={r_sat}, neg={r_unsat}"
    return CheckResult(name, category, passed, status, round(elapsed_ms, 3), witness)


def run_all_z3_checks() -> dict[str, Any]:
    results: list[CheckResult] = []

    # 1. PC1a: Signed l1 contraction uniqueness
    gamma, d, exit_err = z3.Reals("gamma d exit_err")
    results.append(
        _run_paired_sat_unsat(
            "PC1a_signed_l1_contraction_uniqueness",
            "obligation",
            [gamma >= 0, gamma < 1, d >= 0, d <= gamma * d, exit_err >= 0, exit_err <= d],
            z3.And(d == 0, exit_err == 0),
            [gamma, d, exit_err],
        )
    )

    # 2. PC1b: Oscillating signed-l1 fixed point (Q = 4 - 2z + z^2, P = 3 => c_3 = -3/32 < 0)
    t0 = time.perf_counter()
    c0, c1, c2, c3 = z3.Reals("c0 c1 c2 c3")
    s_osc = z3.Solver()
    s_osc.add(
        4 * c0 == 3,
        4 * c1 - 2 * c0 == 0,
        4 * c2 - 2 * c1 + c0 == 0,
        4 * c3 - 2 * c2 + c1 == 0,
    )
    r_osc = s_osc.check()
    m_osc = s_osc.model() if r_osc == z3.sat else None
    s_neg = z3.Solver()
    s_neg.add(
        4 * c0 == 3,
        4 * c1 - 2 * c0 == 0,
        4 * c2 - 2 * c1 + c0 == 0,
        4 * c3 - 2 * c2 + c1 == 0,
        c3 >= 0,
    )
    r_neg = s_neg.check()
    results.append(
        CheckResult(
            "PC1b_oscillating_signed_negative_coeff",
            "obligation",
            r_osc == z3.sat and r_neg == z3.unsat,
            f"sat={r_osc}, nonneg_c3={r_neg}",
            round((time.perf_counter() - t0) * 1000.0, 3),
            {
                "c0": str(m_osc[c0]) if m_osc else "",
                "c1": str(m_osc[c1]) if m_osc else "",
                "c2": str(m_osc[c2]) if m_osc else "",
                "c3": str(m_osc[c3]) if m_osc else "",
            },
        )
    )

    # 3. PC2a (Deg 1): Universal closed-unit-disk Jury zero-freeness
    a0, a1, x, y = z3.Reals("a0 a1 x y")
    results.append(
        _run_paired_sat_unsat(
            "PC2a_jury_deg1_unit_disk_zero_free",
            "obligation",
            [a0 > 0, a1 < a0, -a1 < a0, x * x + y * y <= 1],
            z3.Or(a0 + a1 * x != 0, a1 * y != 0),
            [a0, a1, x, y],
        )
    )

    # 4. PC2a (Deg 2): Universal closed-unit-disk Jury zero-freeness
    a0, a1, a2, x, y = z3.Reals("a0 a1 a2 x y")
    re2 = a0 + a1 * x + a2 * (x * x - y * y)
    im2 = y * (a1 + 2 * a2 * x)
    results.append(
        _run_paired_sat_unsat(
            "PC2a_jury_deg2_unit_disk_zero_free",
            "obligation",
            [a0 > 0, a2 < a0, -a2 < a0, a0 + a1 + a2 > 0, a0 - a1 + a2 > 0, x * x + y * y <= 1],
            z3.Or(re2 != 0, im2 != 0),
            [a0, a1, a2, x, y],
        )
    )

    # 5. PC2b (Deg 3): Dilated Schur-Cohn-Bezoutian strict lower bound for Q(z) = 8 - 4z + 2z^2 - z^3
    x, y = z3.Reals("x y")
    re3, im3 = _eval_poly_complex_z3([8, -4, 2, -1], x, y)
    # Lean theorem guarantees 64 * |Q(z)|^2 >= (1 - 4/9) * 2359 = 11795 / 9 on |z| <= 1
    results.append(
        _run_paired_sat_unsat(
            "PC2b_dilated_bezoutian_deg3_lower_bound",
            "obligation",
            [x * x + y * y <= 1],
            64 * (re3 * re3 + im3 * im3) >= z3.Q(11795, 9),
            [x, y],
        )
    )

    # 6. PC3a: Exact second-order kernel mixture linearity
    w1, w2, k1, k2, c = z3.Reals("w1 w2 k1 k2 c")
    results.append(
        _run_paired_sat_unsat(
            "PC3a_kernel_mixture_linearity",
            "obligation",
            [w1 >= 0, w2 >= 0, w1 + w2 == 1, c > 0],
            c * (w1 * k1 + w2 * k2) == (c * w1) * k1 + (c * w2) * k2,
            [w1, w2, c],
        )
    )

    # 7. PC3b: Parameterized cross-multiplication equivalence soundness
    P1, Q1, P2, Q2 = z3.Reals("P1 Q1 P2 Q2")
    results.append(
        _run_paired_sat_unsat(
            "PC3b_kernel_cross_mul_equiv",
            "obligation",
            [Q1 != 0, Q2 != 0, P1 * Q2 == P2 * Q1],
            P1 / Q1 == P2 / Q2,
            [P1, Q1, P2, Q2],
        )
    )

    # 8. PC4a: Exact Bayesian conditioning normalization + geometric moments
    p1_ev, q1_ev, p_z, q_z = z3.Reals("p1_ev q1_ev p_z q_z")
    results.append(
        _run_paired_sat_unsat(
            "PC4a_bayes_normalization_and_ratio",
            "obligation",
            [p1_ev * q1_ev > 0, q_z != 0],
            z3.And(
                (q1_ev * p1_ev) / (p1_ev * q1_ev) == 1,
                (q1_ev * p_z) / (p1_ev * q_z) == (p_z / q_z) / (p1_ev / q1_ev),
            ),
            [p1_ev, q1_ev, p_z, q_z],
        )
    )

    # 9. PC4a_moments: Universal geometric mean & variance for all p in (0, 1)
    p = z3.Real("p")
    q1 = 1 - p
    m1 = (0 * q1 - (1 - p) * (-p)) / (q1 * q1)
    m2 = (0 - 2 * (-p) * (-(1 - p) * (-p))) / (q1 * q1 * q1)
    var = m2 + m1 - m1 * m1
    results.append(
        _run_paired_sat_unsat(
            "PC4a_geometric_exact_moments",
            "obligation",
            [p > 0, p < 1],
            z3.And(m1 == p / (1 - p), var == p / ((1 - p) * (1 - p))),
            [p],
        )
    )

    # 10. PC4b: 2x2 Classical-Quantum homogeneous OFPS det(I - z M) unit-disk invertibility
    m00, m01, m10, m11, x, y = z3.Reals("m00 m01 m10 m11 x y")
    tr = m00 + m11
    det = m00 * m11 - m01 * m10
    # Complex det(I - z M) = (1 - m00 z)(1 - m11 z) - m01 m10 z^2
    re_det = 1 - tr * x + det * (x * x - y * y)
    im_det = y * (-tr + 2 * det * x)
    results.append(
        _run_paired_sat_unsat(
            "PC4b_quantum_ofps2_det_unit_disk_invertible",
            "obligation",
            [det < 1, -det < 1, 1 - tr + det > 0, 1 + tr + det > 0, x * x + y * y <= 1],
            z3.Or(re_det != 0, im_det != 0),
            [m00, m01, m10, m11, x, y],
        )
    )

    # 11. PC5: Exact exponential tail bound Pr[X >= N] <= O(r) / r^N (symbolic finite horizon K=5, N=3)
    f0, f1, f2, f3, f4, r, Or = z3.Reals("f0 f1 f2 f3 f4 r Or")
    pgf_r = f0 + f1 * r + f2 * r * r + f3 * r * r * r + f4 * r * r * r * r
    tail = f3 + f4
    results.append(
        _run_paired_sat_unsat(
            "PC5_exponential_tail_bound",
            "obligation",
            [f0 >= 0, f1 >= 0, f2 >= 0, f3 >= 0, f4 >= 0, r > 1, pgf_r <= Or],
            tail <= Or / (r * r * r),
            [f3, f4, r, Or],
        )
    )

    # 12. BUG1a: Spurious positive pole inside unit disk Q = (2-z)(1-2z) = 2 - 5z + 2z^2
    t0 = time.perf_counter()
    root_1a = find_unit_disk_root_z3([2, -5, 2])
    results.append(
        CheckResult(
            "BUG1a_spurious_positive_pole_root",
            "bug_witness",
            root_1a is not None,
            "sat_root_extracted" if root_1a else "missed",
            round((time.perf_counter() - t0) * 1000.0, 3),
            root_1a or {},
        )
    )

    # 13. BUG1b: Unit-circle pole Q = 1 - z
    t0 = time.perf_counter()
    root_1b = find_unit_disk_root_z3([1, -1])
    results.append(
        CheckResult(
            "BUG1b_unit_circle_pole_root",
            "bug_witness",
            root_1b is not None,
            "sat_root_extracted" if root_1b else "missed",
            round((time.perf_counter() - t0) * 1000.0, 3),
            root_1b or {},
        )
    )

    # 14. BUG2: Oscillating complex inside-disk pole Q = 1 - z + 2z^2
    t0 = time.perf_counter()
    root_2 = find_unit_disk_root_z3([1, -1, 2])
    results.append(
        CheckResult(
            "BUG2_oscillating_complex_inside_disk_pole",
            "bug_witness",
            root_2 is not None,
            "sat_complex_root_extracted" if root_2 else "missed",
            round((time.perf_counter() - t0) * 1000.0, 3),
            root_2 or {},
        )
    )

    # 15. BUG3: Pointwise-at-0 agreement vs all-inputs separation witness
    t0 = time.perf_counter()
    # K1 = 1 / ((2-z)(1-uz)) = 1 / ((2-z) + (-2z + z^2) u)
    # K2 = 1 / ((2-z)(1-u))  = 1 / ((2-z) + (-2 + z) u)
    k1_p = [[1]]
    k1_q = [[2, -1], [0, -2, 1]]
    k2_p = [[1]]
    k2_q = [[2, -1], [-2, 1]]
    s_u0 = z3.Solver()
    z_sym = z3.Real("z_sym")
    s_u0.add(_eval_biv_z3(k1_q, z3.RealVal(0), z_sym) != _eval_biv_z3(k2_q, z3.RealVal(0), z_sym))
    u0_agrees = s_u0.check() == z3.unsat
    sep = find_kernel_counterexample_z3(k1_p, k1_q, k2_p, k2_q)
    results.append(
        CheckResult(
            "BUG3_pointwise_at_0_vs_all_inputs_separation",
            "bug_witness",
            u0_agrees and sep is not None,
            f"u0_agrees={u0_agrees}, sep_found={sep is not None}",
            round((time.perf_counter() - t0) * 1000.0, 3),
            sep or {},
        )
    )

    # 16. BUG4: Zero-evidence Bayesian conditioning rejection witness
    t0 = time.perf_counter()
    p_obs_1, q_obs_1 = z3.Reals("p_obs_1 q_obs_1")
    s_b4 = z3.Solver()
    s_b4.add(p_obs_1 == 0, q_obs_1 == 1, p_obs_1 * q_obs_1 > 0)
    r_b4 = s_b4.check()
    results.append(
        CheckResult(
            "BUG4_zero_evidence_bayes_unsat",
            "bug_witness",
            r_b4 == z3.unsat,
            f"evidence_pos_check={r_b4}",
            round((time.perf_counter() - t0) * 1000.0, 3),
            {"P_obs(1)": "0", "Q_obs(1)": "1"},
        )
    )

    # 17. BUG5: Invalid tail radius r = 2 hitting pole of Q(z) = 2 - z
    t0 = time.perf_counter()
    r_pole = z3.Real("r_pole")
    s_b5 = z3.Solver()
    s_b5.add(r_pole > 1, 2 - r_pole == 0)
    r_b5 = s_b5.check()
    m_b5 = s_b5.model() if r_b5 == z3.sat else None
    results.append(
        CheckResult(
            "BUG5_bad_tail_radius_hits_pole",
            "bug_witness",
            r_b5 == z3.sat,
            f"pole_radius={r_b5}",
            round((time.perf_counter() - t0) * 1000.0, 3),
            {"r": str(m_b5[r_pole]) if m_b5 else ""},
        )
    )

    passed_count = sum(1 for r in results if r.passed)
    return {
        "schema_version": "probcert-z3-v1",
        "z3_version": z3.get_version_string(),
        "total": len(results),
        "passed": passed_count,
        "all_passed": passed_count == len(results),
        "results": [asdict(r) for r in results],
    }


def main() -> int:
    report = run_all_z3_checks()
    print(json.dumps(report, indent=2))
    return 0 if report["all_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
