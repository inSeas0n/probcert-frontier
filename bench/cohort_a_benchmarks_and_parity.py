"""Cohort A: 4-Way Golden-Vector Parity + 24 Canonical Probabilistic Loop Benchmarks."""

from __future__ import annotations

import json
import sys
import time
from fractions import Fraction
from typing import Any

from probcert.ir import KernelSpec, LoopSpec
from probcert.oracle_sim import run_operational_oracle
from probcert.poly import poly_eval, series_unroll
from probcert.shim import (
    certify_posterior,
    certify_quantum_loop,
    infer_exact,
    verify_certificate,
    verify_equivalence,
)
from probcert.synthesizer import synthesize_exp_tail
from probcert.verify import verify_4way_golden_parity


def _frac_pair(f: Fraction) -> list[int]:
    return [f.numerator, f.denominator]


def _run_24_canonical_benchmarks() -> dict[str, Any]:
    rows: list[dict[str, Any]] = []

    def _record(
        bench_id: str,
        family: str,
        passed: bool,
        details: dict[str, Any],
    ) -> None:
        rows.append(
            {
                "id": bench_id,
                "family": family,
                "passed": passed,
                "details": details,
            }
        )

    # ── 1..6: Classic Prodigy Geometric & Shifted-Geometric Loops ────────────────
    geo_cases = [
        ("prodigy_01_geo_half", Fraction(1, 2), 0),
        ("prodigy_02_geo_third", Fraction(1, 3), 0),
        ("prodigy_03_geo_three_quarters", Fraction(3, 4), 0),
        ("prodigy_04_geo_nine_tenths", Fraction(9, 10), 0),
        ("prodigy_05_shifted_geo_s2", Fraction(1, 2), 2),
        ("prodigy_06_shifted_geo_s5", Fraction(2, 5), 5),
    ]
    for idx, (bid, p_cont, shift) in enumerate(geo_cases):
        src = f"x = {shift}\nwhile flip({p_cont.numerator}, {p_cont.denominator}):\n    x += 1\n"
        res = infer_exact(src, series_terms=12)
        verdict = verify_certificate(res["certificate"], use_native=True) if res["accepted"] else None
        expected_mean = Fraction(shift) + p_cont / (Fraction(1) - p_cont)
        got_series = [Fraction(a, b) for a, b in res.get("series", [])]
        got_mean = Fraction(*res["moments"]["mean"]) if res["accepted"] else None
        oracle = run_operational_oracle(
            {"kind": "geometric", "p_continue": p_cont, "shift": shift},
            got_series,
            certified_mean=expected_mean,
            mc_samples=15000,
            seed=1000 + idx,
        )
        passed = bool(
            res["accepted"]
            and verdict is not None
            and verdict.accepted
            and got_mean == expected_mean
            and oracle.exact_dp_matches_series
            and oracle.mc_within_5sigma
        )
        _record(
            bid,
            "prodigy_geometric",
            passed,
            {
                "cert_kind": res["certificate"]["payload"]["zf"]["kind"] if res["accepted"] else None,
                "exact_mean": _frac_pair(expected_mean),
                "dp_exact_match": oracle.exact_dp_matches_series,
                "mc_within_5sigma": oracle.mc_within_5sigma,
                "mc_max_abs_prob_err": round(oracle.mc_max_abs_prob_err, 6),
            },
        )

    # ── 7..8: Negative Binomial loops (multi-phase sequential Python AST loops) ─
    negbin_cases = [
        ("prodigy_07_negbin_r2_half", Fraction(1, 2), 2),
        ("prodigy_08_negbin_r3_half", Fraction(1, 2), 3),
    ]
    for idx, (bid, p_cont, phases) in enumerate(negbin_cases):
        loops_src = "\n".join(
            f"while flip({p_cont.numerator}, {p_cont.denominator}):\n    x += 1"
            for _ in range(phases)
        )
        src = f"x = 0\n{loops_src}\n"
        res = infer_exact(src, series_terms=12)
        verdict = verify_certificate(res["certificate"], use_native=True) if res["accepted"] else None
        expected_mean = Fraction(phases) * p_cont / (Fraction(1) - p_cont)
        got_series = [Fraction(a, b) for a, b in res.get("series", [])]
        got_mean = Fraction(*res["moments"]["mean"]) if res["accepted"] else None
        oracle = run_operational_oracle(
            {"kind": "negbin", "p_continue": p_cont, "r_phases": phases},
            got_series,
            certified_mean=expected_mean,
            mc_samples=15000,
            seed=2000 + idx,
        )
        passed = bool(
            res["accepted"]
            and verdict is not None
            and verdict.accepted
            and got_mean == expected_mean
            and oracle.exact_dp_matches_series
            and oracle.mc_within_5sigma
        )
        _record(
            bid,
            "prodigy_negbin",
            passed,
            {
                "cert_kind": res["certificate"]["payload"]["zf"]["kind"] if res["accepted"] else None,
                "exact_mean": _frac_pair(expected_mean),
                "dp_exact_match": oracle.exact_dp_matches_series,
                "mc_within_5sigma": oracle.mc_within_5sigma,
                "mc_max_abs_prob_err": round(oracle.mc_max_abs_prob_err, 6),
            },
        )

    # ── 9..10: Multi-step strides (z^2 and z^3) ────────────────────────────────
    stride_cases = [
        ("prodigy_09_stride2_geo", Fraction(1, 2), 2),
        ("prodigy_10_stride3_geo", Fraction(1, 3), 3),
    ]
    for bid, p_cont, step in stride_cases:
        src = f"x = 0\nwhile flip({p_cont.numerator}, {p_cont.denominator}):\n    x += {step}\n"
        res = infer_exact(src, series_terms=12)
        verdict = verify_certificate(res["certificate"], use_native=True) if res["accepted"] else None
        expected_mean = Fraction(step) * p_cont / (Fraction(1) - p_cont)
        got_mean = Fraction(*res["moments"]["mean"]) if res["accepted"] else None
        passed = bool(res["accepted"] and verdict is not None and verdict.accepted and got_mean == expected_mean)
        _record(
            bid,
            "prodigy_stride",
            passed,
            {
                "cert_kind": res["certificate"]["payload"]["zf"]["kind"] if res["accepted"] else None,
                "exact_mean": _frac_pair(expected_mean),
            },
        )

    # ── 11: Bernoulli-Geometric mixture ────────────────────────────────────────
    mix_spec = LoopSpec(
        name="prodigy_11_bernoulli_geo_mixture",
        A=[Fraction(1), Fraction(-1, 2)],
        B=[Fraction(2, 3), Fraction(-1, 6)],
        require_norm=True,
    )
    mix_res = infer_exact(mix_spec, series_terms=10)
    mix_v = verify_certificate(mix_res["certificate"], use_native=True) if mix_res["accepted"] else None
    mix_ok = bool(
        mix_res["accepted"]
        and mix_v is not None
        and mix_v.accepted
        and Fraction(*mix_res["moments"]["mean"]) == Fraction(2, 3)
    )
    _record(
        "prodigy_11_bernoulli_geo_mixture",
        "prodigy_mixture",
        mix_ok,
        {"exact_mean": mix_res.get("moments", {}).get("mean")},
    )

    # ── 12: Bounded-retry two-stage asymmetric geometric composition ───────────
    asym_src = "x = 1\nwhile flip(1, 3):\n    x += 1\nwhile flip(1, 4):\n    x += 2\n"
    asym_res = infer_exact(asym_src, series_terms=10)
    asym_v = verify_certificate(asym_res["certificate"], use_native=True) if asym_res["accepted"] else None
    expected_asym_mean = Fraction(1) + Fraction(1, 2) + Fraction(2, 3)  # 13/6
    asym_ok = bool(
        asym_res["accepted"]
        and asym_v is not None
        and asym_v.accepted
        and Fraction(*asym_res["moments"]["mean"]) == expected_asym_mean
    )
    _record(
        "prodigy_12_two_stage_asymmetric",
        "prodigy_composed",
        asym_ok,
        {
            "cert_kind": asym_res["certificate"]["payload"]["zf"]["kind"] if asym_res["accepted"] else None,
            "exact_mean": _frac_pair(expected_asym_mean),
        },
    )

    # ── 13..16: Oscillating Signed-l1 Loops (Beyond Positivity Baselines!) ─────
    signed_cases = [
        (
            "signed_l1_13_osc_deg2_q4",
            [Fraction(1), Fraction(-1, 2), Fraction(1, 4)],
            [Fraction(3, 4)],
            False,
        ),
        (
            "signed_l1_14_osc_deg2_q9",
            [Fraction(1), Fraction(-1, 3), Fraction(2, 9)],
            [Fraction(8, 9)],
            False,
        ),
        (
            "signed_l1_15_osc_deg3_bezoutian",
            [Fraction(1), Fraction(-1, 2), Fraction(3, 8), Fraction(-1, 8)],
            [Fraction(3, 4)],
            True,
        ),
        (
            "signed_l1_16_osc_deg4_bezoutian",
            [Fraction(1), Fraction(-1, 2), Fraction(1, 4), Fraction(-1, 8), Fraction(1, 16)],
            [Fraction(11, 16)],
            True,
        ),
    ]
    for bid, poly_a, poly_b, pref_bez in signed_cases:
        spec = LoopSpec(name=bid, A=poly_a, B=poly_b, require_norm=True, signed=True)
        res = infer_exact(spec, series_terms=14, prefer_bezoutian=pref_bez)
        verdict = verify_certificate(res["certificate"], use_native=True) if res["accepted"] else None
        series = [Fraction(a, b) for a, b in res.get("series", [])]
        neg_indices = [i for i, c in enumerate(series) if c < 0]
        cert_kind = res["certificate"]["payload"]["zf"]["kind"] if res["accepted"] else None
        passed = bool(
            res["accepted"]
            and verdict is not None
            and verdict.accepted
            and len(neg_indices) > 0
            and (not pref_bez or cert_kind == "dilated_bezoutian")
        )
        _record(
            bid,
            "signed_l1_oscillating",
            passed,
            {
                "cert_kind": cert_kind,
                "first_negative_term_index": neg_indices[0] if neg_indices else None,
                "first_negative_term": _frac_pair(series[neg_indices[0]]) if neg_indices else None,
                "sum_at_1": res.get("moments", {}).get("mass"),
            },
        )

    # ── 17..18: Second-Order Loop Kernel Equivalence & BUG3 Separation ─────────
    k_eq1 = KernelSpec(
        name="K_orig",
        num=[[Fraction(2)]],
        den=[[Fraction(2)], [Fraction(0), Fraction(-1)]],
    )
    k_eq2 = KernelSpec(
        name="K_refactored",
        num=[[Fraction(6)]],
        den=[[Fraction(6)], [Fraction(0), Fraction(-3)]],
    )
    ke_res = verify_equivalence(k_eq1, k_eq2)
    ke_v = verify_certificate(ke_res.envelope, use_native=True) if ke_res.envelope else None
    _record(
        "kernel_17_refactored_all_inputs_equiv",
        "loop_kernel_equiv",
        bool(ke_res.equivalent and ke_v is not None and ke_v.accepted),
        {"equivalent": ke_res.equivalent, "native_status": ke_v.native_status if ke_v else None},
    )

    k_bug3_a = KernelSpec(
        name="BUG3_K1",
        num=[[Fraction(1)]],
        den=[[Fraction(1)], [Fraction(0), Fraction(-1)]],
    )
    k_bug3_b = KernelSpec(
        name="BUG3_K2",
        num=[[Fraction(1)]],
        den=[[Fraction(1)], [Fraction(-1)]],
    )
    bug3_res = verify_equivalence(k_bug3_a, k_bug3_b)
    _record(
        "kernel_18_bug3_pointwise0_separation",
        "loop_kernel_bug3",
        bool((not bug3_res.equivalent) and bug3_res.counterexample is not None),
        {"equivalent": bug3_res.equivalent, "counterexample": bug3_res.counterexample},
    )

    # ── 19..20: Exact Bayesian Conditioning Posteriors ─────────────────────────
    b1 = certify_posterior([0, 0, Fraction(1, 4)], [2, -1], series_terms=10)
    b1_v = verify_certificate(b1.envelope, use_native=True) if b1.envelope else None
    _record(
        "bayes_19_geo_cond_ge2",
        "bayes_conditioning",
        bool(b1.success and b1_v is not None and b1_v.accepted and b1.moments and b1.moments["mean"] == Fraction(3)),
        {"posterior_mean": _frac_pair(b1.moments["mean"]) if b1.moments else None},
    )

    b2 = certify_posterior([0, 0, 0, Fraction(8, 81)], [1, Fraction(-2, 3)], series_terms=10)
    b2_v = verify_certificate(b2.envelope, use_native=True) if b2.envelope else None
    _record(
        "bayes_20_geo_cond_ge3",
        "bayes_conditioning",
        bool(b2.success and b2_v is not None and b2_v.accepted and b2.moments and b2.moments["mean"] == Fraction(5)),
        {"posterior_mean": _frac_pair(b2.moments["mean"]) if b2.moments else None},
    )

    # ── 21..23: Classical-Quantum Homogeneous OFPS ─────────────────────────────
    q1 = certify_quantum_loop(
        [[Fraction(1, 3), Fraction(1, 5)], [Fraction(-1, 5), Fraction(1, 3)]],
        p_out=[Fraction(109, 225)],
        require_norm=True,
    )
    q1_v = verify_certificate(q1.envelope, use_native=True) if q1.envelope else None
    _record(
        "quantum_21_ofps_2x2_complex_eig",
        "quantum_ofps",
        bool(q1.certified and q1_v is not None and q1_v.accepted),
        {"char_poly": [_frac_pair(c) for c in q1.char_poly]},
    )

    q2 = certify_quantum_loop(
        [[Fraction(1, 2), Fraction(1, 6)], [Fraction(1, 12), Fraction(1, 3)]],
        p_out=[Fraction(23, 72)],
        require_norm=True,
    )
    q2_v = verify_certificate(q2.envelope, use_native=True) if q2.envelope else None
    _record(
        "quantum_22_ofps_2x2_damping",
        "quantum_ofps",
        bool(q2.certified and q2_v is not None and q2_v.accepted),
        {"char_poly": [_frac_pair(c) for c in q2.char_poly]},
    )

    q3 = certify_quantum_loop(
        [
            [Fraction(1, 2), Fraction(-1, 4), Fraction(1, 8)],
            [Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)],
            [Fraction(0, 1), Fraction(1, 1), Fraction(0, 1)],
        ],
        p_out=[Fraction(5, 8)],
        require_norm=True,
    )
    q3_v = verify_certificate(q3.envelope, use_native=True) if q3.envelope else None
    _record(
        "quantum_23_ofps_3x3_bezoutian",
        "quantum_ofps",
        bool(
            q3.certified
            and q3_v is not None
            and q3_v.accepted
            and q3.envelope is not None
            and q3.envelope["payload"]["cert_type"] == "quantum_ofps3"
        ),
        {
            "char_poly": [_frac_pair(c) for c in q3.char_poly],
            "cert_type": q3.envelope["payload"]["cert_type"] if q3.envelope else None,
        },
    )

    # ── 24: Exponential Tail Bound & BUG5 Truncation-Bias Contrast ─────────────
    p_tail = [Fraction(1)]
    q_tail = [Fraction(10), Fraction(-9)]
    tail_n = 20
    tail_res = synthesize_exp_tail(p_tail, q_tail, N=tail_n, radii=[Fraction(105, 100)])
    tail_v = verify_certificate(tail_res.envelope, use_native=True) if tail_res.envelope else None
    exact_tail_prob = Fraction(9, 10) ** tail_n
    cert_bound = (
        Fraction(*tail_res.envelope["payload"]["bound"])
        if tail_res.envelope is not None
        else Fraction(1)
    )
    naive_n10_series = series_unroll(p_tail, q_tail, 10)
    naive_dropped_mass = Fraction(1) - sum(naive_n10_series)
    naive_trunc_mean = sum(Fraction(k) * c for k, c in enumerate(naive_n10_series))
    tail_ok = bool(
        tail_res.success
        and tail_v is not None
        and tail_v.accepted
        and exact_tail_prob <= cert_bound
        and poly_eval(q_tail, Fraction(105, 100)) > 0
        and naive_dropped_mass > Fraction(34, 100)
    )
    _record(
        "tail_24_geo_09_exp_tail_vs_bug5",
        "exp_tail_vs_truncation",
        tail_ok,
        {
            "N": tail_n,
            "certified_upper_bound_float": round(float(cert_bound), 6),
            "exact_tail_prob_float": round(float(exact_tail_prob), 6),
            "naive_n10_dropped_mass_pct": round(float(naive_dropped_mass) * 100.0, 2),
            "naive_n10_trunc_mean": round(float(naive_trunc_mean), 4),
            "exact_true_mean": 9.0,
        },
    )

    passed_count = sum(1 for r in rows if r["passed"])
    return {
        "total_benchmarks": len(rows),
        "passed_benchmarks": passed_count,
        "all_passed": passed_count == len(rows),
        "benchmarks": rows,
    }


def run_cohort_a(mc_samples: int = 20000) -> dict[str, Any]:
    t0 = time.perf_counter()
    parity = verify_4way_golden_parity(mc_samples=mc_samples)
    canonical = _run_24_canonical_benchmarks()
    elapsed_ms = round((time.perf_counter() - t0) * 1000.0, 2)
    return {
        "cohort": "A",
        "elapsed_ms": elapsed_ms,
        "all_passed": bool(parity["all_passed"] and canonical["all_passed"]),
        "golden_4way_parity": parity,
        "canonical_24_benchmarks": canonical,
    }


if __name__ == "__main__":
    report = run_cohort_a()
    print(json.dumps(report, indent=2))
    sys.exit(0 if report["all_passed"] else 1)
