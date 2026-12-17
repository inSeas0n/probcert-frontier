"""Cohort B: Channel-1 Read-Only Connectome Markov/Stopping Audit + Quiescent 9800X3D AVX-512F Benchmark."""

from __future__ import annotations

import ctypes
import json
import statistics
import sys
import time
from fractions import Fraction
from typing import Any

from probcert.native_bridge import PROBCERT_OK, NativeProbCertCore
from probcert.poly import poly_mul, verify_bezoutian_udut
from probcert.shim import certify_quantum_loop, infer_exact, verify_certificate
from probcert.synthesizer import synthesize_dilated_bezoutian, synthesize_exp_tail


def _run_channel1_connectome_readonly_audit() -> dict[str, Any]:
    """Audit modeled Connectome randomized stopping, adaptive-K, and retry chains (strictly read-only, 0 host writes)."""
    audits: list[dict[str, Any]] = []

    # 1. Connectome transient-failure retry loop (1 initial attempt + geometric retry p=1/4)
    retry_src = "x = 1\nwhile flip(1, 4):\n    x += 1\n"
    r1 = infer_exact(retry_src, series_terms=14, tail_N=12)
    v1 = verify_certificate(r1["certificate"], use_native=True) if r1["accepted"] else None
    t1_ok = bool(r1.get("exp_tail", {}).get("accepted"))
    t1_v = verify_certificate(r1["exp_tail"]["certificate"], use_native=True) if t1_ok else None
    audits.append(
        {
            "id": "channel1_connectome_retry_backoff",
            "modeled_system": "Connectome transient tool-call retry loop (p_retry=1/4, shift=1)",
            "read_only": True,
            "certified": bool(r1["accepted"] and v1 is not None and v1.accepted and t1_v is not None and t1_v.accepted),
            "exact_mean": r1.get("moments", {}).get("mean"),
            "exact_variance": r1.get("moments", {}).get("variance"),
            "tail_N": 12,
            "certified_tail_bound_float": (
                round(float(Fraction(*r1["exp_tail"]["certificate"]["payload"]["bound"])), 8) if t1_ok else None
            ),
        }
    )

    # 2. Hippo adaptive-K two-phase escalation loop (base K=4 + two geometric probe expansions p=2/5)
    hippo_src = "x = 4\nwhile flip(2, 5):\n    x += 1\nwhile flip(2, 5):\n    x += 1\n"
    r2 = infer_exact(hippo_src, series_terms=14, tail_N=16)
    v2 = verify_certificate(r2["certificate"], use_native=True) if r2["accepted"] else None
    t2_ok = bool(r2.get("exp_tail", {}).get("accepted"))
    t2_v = verify_certificate(r2["exp_tail"]["certificate"], use_native=True) if t2_ok else None
    audits.append(
        {
            "id": "channel1_hippo_adaptive_k_depth",
            "modeled_system": "Hippo adaptive-K two-phase probe expansion (base=4, 2x Geom(2/5))",
            "read_only": True,
            "certified": bool(r2["accepted"] and v2 is not None and v2.accepted and t2_v is not None and t2_v.accepted),
            "exact_mean": r2.get("moments", {}).get("mean"),
            "exact_variance": r2.get("moments", {}).get("variance"),
            "tail_N": 16,
            "certified_tail_bound_float": (
                round(float(Fraction(*r2["exp_tail"]["certificate"]["payload"]["bound"])), 8) if t2_ok else None
            ),
        }
    )

    # 3. rc ev 2-state adaptive-probe Markov stopping chain
    m2 = [[Fraction(1, 2), Fraction(1, 5)], [Fraction(1, 10), Fraction(2, 5)]]
    q2 = certify_quantum_loop(m2, p_out=[Fraction(7, 25)], require_norm=True)
    v3 = verify_certificate(q2.envelope, use_native=True) if q2.envelope else None
    t3 = synthesize_exp_tail([Fraction(7, 25)], q2.char_poly, N=20)
    v3_tail = verify_certificate(t3.envelope, use_native=True) if t3.envelope else None
    audits.append(
        {
            "id": "channel1_rc_ev_2state_stopping",
            "modeled_system": "rc ev 2-state adaptive probe stopping Markov chain",
            "read_only": True,
            "certified": bool(q2.certified and v3 is not None and v3.accepted and v3_tail is not None and v3_tail.accepted),
            "char_poly": [[c.numerator, c.denominator] for c in q2.char_poly],
            "exact_mean": [q2.moments["mean"].numerator, q2.moments["mean"].denominator] if q2.moments else None,
            "tail_N": 20,
            "certified_tail_bound_float": (
                round(float(Fraction(*t3.envelope["payload"]["bound"])), 8) if t3.envelope else None
            ),
        }
    )

    # 4. 3-state hierarchical verification escalation chain (deg-3 Dilated Schur-Cohn-Bezoutian)
    m3 = [
        [Fraction(1, 2), Fraction(-1, 4), Fraction(1, 8)],
        [Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(1, 1), Fraction(0, 1)],
    ]
    q3 = certify_quantum_loop(m3, p_out=[Fraction(5, 8)], require_norm=True)
    v4 = verify_certificate(q3.envelope, use_native=True) if q3.envelope else None
    audits.append(
        {
            "id": "channel1_dred_3state_escalation",
            "modeled_system": "DRed 3-state hierarchical verification escalation chain (deg-3 Bezoutian)",
            "read_only": True,
            "certified": bool(
                q3.certified
                and v4 is not None
                and v4.accepted
                and q3.envelope is not None
                and q3.envelope["payload"]["cert_type"] == "quantum_ofps3"
            ),
            "char_poly": [[c.numerator, c.denominator] for c in q3.char_poly],
            "cert_type": q3.envelope["payload"]["cert_type"] if q3.envelope else None,
        }
    )

    return {
        "strictly_read_only": True,
        "external_writes": 0,
        "total_chains": len(audits),
        "certified_chains": sum(1 for a in audits if a["certified"]),
        "all_passed": all(a["certified"] for a in audits),
        "chains": audits,
    }


def _median_iqr(samples: list[float]) -> tuple[float, float]:
    s = sorted(samples)
    med = statistics.median(s)
    q1 = s[len(s) // 4]
    q3 = s[(3 * len(s)) // 4]
    return med, q3 - q1


def _run_avx512_speedup_bench(trials: int = 9, warmup: int = 2) -> dict[str, Any]:
    """Quiescent interleaved median-of-R benchmark: C++20/AVX-512F DLL vs Pure-Python Fraction."""
    native = NativeProbCertCore()
    lib = native._lib

    results: list[dict[str, Any]] = []

    # ── Workload 1: Batch Bellman Residual Check (batch=2000, deg=15, int64 AVX-512F) ──
    batch_b = 2000
    stride_b = 16
    a_py: list[list[Fraction]] = []
    b_py: list[list[Fraction]] = []
    p_py: list[list[Fraction]] = []
    q_py: list[list[Fraction]] = []

    a_flat = (ctypes.c_int64 * (batch_b * stride_b))()
    b_flat = (ctypes.c_int64 * (batch_b * stride_b))()
    p_flat = (ctypes.c_int64 * (batch_b * stride_b))()
    q_flat = (ctypes.c_int64 * (batch_b * stride_b))()
    len_arr = (ctypes.c_int32 * batch_b)()
    out_rc = (ctypes.c_int32 * batch_b)()

    for k in range(batch_b):
        len_arr[k] = stride_b
        base_a = [((i + k) % 7) - 3 for i in range(stride_b)]
        base_b = [((2 * i + k + 1) % 5) - 2 for i in range(stride_b)]
        base_a[0] = 5
        base_b[0] = 3
        base_p = list(base_b)
        base_q = list(base_a)
        if k % 2 == 1:
            base_p[stride_b - 1] += 1
        for i in range(stride_b):
            off = k * stride_b + i
            a_flat[off] = base_a[i]
            b_flat[off] = base_b[i]
            p_flat[off] = base_p[i]
            q_flat[off] = base_q[i]
        a_py.append([Fraction(v) for v in base_a])
        b_py.append([Fraction(v) for v in base_b])
        p_py.append([Fraction(v) for v in base_p])
        q_py.append([Fraction(v) for v in base_q])

    def _run_c_bellman() -> list[bool]:
        rc = int(
            lib.probcert_batch_bellman_check_i64(
                batch_b, stride_b, a_flat, len_arr, b_flat, len_arr, p_flat, len_arr, q_flat, len_arr, out_rc
            )
        )
        if rc != PROBCERT_OK:
            raise RuntimeError(f"batch bellman rc={rc}")
        return [out_rc[i] == PROBCERT_OK for i in range(batch_b)]

    def _run_py_bellman() -> list[bool]:
        return [poly_mul(a_py[i], p_py[i]) == poly_mul(b_py[i], q_py[i]) for i in range(batch_b)]

    c_times: list[float] = []
    py_times: list[float] = []
    c_verdicts: list[bool] = []
    py_verdicts: list[bool] = []
    for t in range(warmup + trials):
        if t % 2 == 0:
            t0 = time.perf_counter()
            c_verdicts = _run_c_bellman()
            tc = (time.perf_counter() - t0) * 1000.0
            t1 = time.perf_counter()
            py_verdicts = _run_py_bellman()
            tp = (time.perf_counter() - t1) * 1000.0
        else:
            t1 = time.perf_counter()
            py_verdicts = _run_py_bellman()
            tp = (time.perf_counter() - t1) * 1000.0
            t0 = time.perf_counter()
            c_verdicts = _run_c_bellman()
            tc = (time.perf_counter() - t0) * 1000.0
        if t >= warmup:
            c_times.append(tc)
            py_times.append(tp)

    mismatches_b = sum(1 for x, y in zip(c_verdicts, py_verdicts, strict=True) if x != y)
    c_med, c_iqr = _median_iqr(c_times)
    py_med, py_iqr = _median_iqr(py_times)
    results.append(
        {
            "workload": "batch_bellman_deg15_x2000",
            "batch_size": batch_b,
            "degree": 15,
            "mismatches": mismatches_b,
            "c_avx512_median_ms": round(c_med, 4),
            "c_avx512_iqr_ms": round(c_iqr, 4),
            "python_fraction_median_ms": round(py_med, 4),
            "python_fraction_iqr_ms": round(py_iqr, 4),
            "speedup_x": round(py_med / c_med, 2) if c_med > 0 else 0.0,
            "c_throughput_certs_per_sec": round(batch_b / (c_med / 1000.0), 1) if c_med > 0 else 0.0,
        }
    )

    # ── Workload 2: Batch Degree-3 Dilated Bezoutian U D U^T Verification (batch=2000) ──
    q_deg3 = [Fraction(8), Fraction(-4), Fraction(2), Fraction(-1)]
    bez_cert = synthesize_dilated_bezoutian(q_deg3, radii=[Fraction(3, 2)])
    assert bez_cert is not None
    d = 3
    r_val = Fraction(*bez_cert["r"])
    scale_val = Fraction(*bez_cert["scale"])
    u_good = [[Fraction(*v) for v in row] for row in bez_cert["U"]]
    d_good = [Fraction(*v) for v in bez_cert["D"]]
    d_bad = [d_good[0] - Fraction(1), d_good[1], d_good[2]]
    c_ints_good = [int(scale_val * q_deg3[k] * (r_val ** k)) for k in range(d + 1)]

    batch_z = 2000
    c_flat = (ctypes.c_int64 * (batch_z * (d + 1)))()
    un_flat = (ctypes.c_int64 * (batch_z * d * d))()
    ud_flat = (ctypes.c_int64 * (batch_z * d * d))()
    dn_flat = (ctypes.c_int64 * (batch_z * d))()
    dd_flat = (ctypes.c_int64 * (batch_z * d))()
    out_z = (ctypes.c_int32 * batch_z)()

    py_bez_items: list[tuple[list[list[Fraction]], list[Fraction]]] = []
    for k in range(batch_z):
        dk = d_good if (k % 2 == 0) else d_bad
        py_bez_items.append((u_good, dk))
        for j in range(d + 1):
            c_flat[k * (d + 1) + j] = c_ints_good[j]
        for i in range(d):
            for j in range(d):
                idx = k * d * d + i * d + j
                un_flat[idx] = u_good[i][j].numerator
                ud_flat[idx] = u_good[i][j].denominator
        for i in range(d):
            idx = k * d + i
            dn_flat[idx] = dk[i].numerator
            dd_flat[idx] = dk[i].denominator

    def _run_c_bez() -> list[bool]:
        rc = int(
            lib.probcert_batch_bezoutian_verify_rat(
                batch_z, d, c_flat, un_flat, ud_flat, dn_flat, dd_flat, out_z
            )
        )
        if rc != PROBCERT_OK:
            raise RuntimeError(f"batch bezoutian rc={rc}")
        return [out_z[i] == PROBCERT_OK for i in range(batch_z)]

    def _run_py_bez() -> list[bool]:
        return [verify_bezoutian_udut(q_deg3, d, r_val, scale_val, u_i, d_i) for u_i, d_i in py_bez_items]

    cz_times: list[float] = []
    pz_times: list[float] = []
    cz_out: list[bool] = []
    pz_out: list[bool] = []
    for t in range(warmup + trials):
        if t % 2 == 0:
            t0 = time.perf_counter()
            cz_out = _run_c_bez()
            tc = (time.perf_counter() - t0) * 1000.0
            t1 = time.perf_counter()
            pz_out = _run_py_bez()
            tp = (time.perf_counter() - t1) * 1000.0
        else:
            t1 = time.perf_counter()
            pz_out = _run_py_bez()
            tp = (time.perf_counter() - t1) * 1000.0
            t0 = time.perf_counter()
            cz_out = _run_c_bez()
            tc = (time.perf_counter() - t0) * 1000.0
        if t >= warmup:
            cz_times.append(tc)
            pz_times.append(tp)

    mismatches_z = sum(1 for x, y in zip(cz_out, pz_out, strict=True) if x != y)
    cz_med, cz_iqr = _median_iqr(cz_times)
    pz_med, pz_iqr = _median_iqr(pz_times)
    results.append(
        {
            "workload": "batch_bezoutian_deg3_x2000",
            "batch_size": batch_z,
            "degree": d,
            "mismatches": mismatches_z,
            "c_avx512_median_ms": round(cz_med, 4),
            "c_avx512_iqr_ms": round(cz_iqr, 4),
            "python_fraction_median_ms": round(pz_med, 4),
            "python_fraction_iqr_ms": round(pz_iqr, 4),
            "speedup_x": round(pz_med / cz_med, 2) if cz_med > 0 else 0.0,
            "c_throughput_certs_per_sec": round(batch_z / (cz_med / 1000.0), 1) if cz_med > 0 else 0.0,
        }
    )

    # ── Workload 3: Degree-63 Exact Polynomial Convolution (2000x via AVX-512F) ──
    n_mul = 64
    iters_mul = 2000
    a64 = [((i * 3 + 1) % 11) - 5 for i in range(n_mul)]
    b64 = [((i * 5 + 2) % 13) - 6 for i in range(n_mul)]
    ca64 = (ctypes.c_int64 * n_mul)(*a64)
    cb64 = (ctypes.c_int64 * n_mul)(*b64)
    cout64 = (ctypes.c_int64 * (2 * n_mul - 1))()
    a64_f = [Fraction(v) for v in a64]
    b64_f = [Fraction(v) for v in b64]

    def _run_c_mul() -> list[int]:
        for _ in range(iters_mul):
            rc = int(lib.probcert_poly_mul_i64(ca64, n_mul, cb64, n_mul, cout64))
            if rc != PROBCERT_OK:
                raise RuntimeError(f"poly_mul rc={rc}")
        return list(cout64)

    def _run_py_mul() -> list[int]:
        out: list[Fraction] = []
        for _ in range(iters_mul):
            out = poly_mul(a64_f, b64_f)
        return [int(v) for v in out]

    cm_times: list[float] = []
    pm_times: list[float] = []
    cm_out: list[int] = []
    pm_out: list[int] = []
    for t in range(warmup + trials):
        if t % 2 == 0:
            t0 = time.perf_counter()
            cm_out = _run_c_mul()
            tc = (time.perf_counter() - t0) * 1000.0
            t1 = time.perf_counter()
            pm_out = _run_py_mul()
            tp = (time.perf_counter() - t1) * 1000.0
        else:
            t1 = time.perf_counter()
            pm_out = _run_py_mul()
            tp = (time.perf_counter() - t1) * 1000.0
            t0 = time.perf_counter()
            cm_out = _run_c_mul()
            tc = (time.perf_counter() - t0) * 1000.0
        if t >= warmup:
            cm_times.append(tc)
            pm_times.append(tp)

    mismatches_m = 0 if cm_out == pm_out else 1
    cm_med, cm_iqr = _median_iqr(cm_times)
    pm_med, pm_iqr = _median_iqr(pm_times)
    results.append(
        {
            "workload": "poly_mul_deg63_x2000",
            "batch_size": iters_mul,
            "degree": 63,
            "mismatches": mismatches_m,
            "c_avx512_median_ms": round(cm_med, 4),
            "c_avx512_iqr_ms": round(cm_iqr, 4),
            "python_fraction_median_ms": round(pm_med, 4),
            "python_fraction_iqr_ms": round(pm_iqr, 4),
            "speedup_x": round(pm_med / cm_med, 2) if cm_med > 0 else 0.0,
            "c_throughput_certs_per_sec": round(iters_mul / (cm_med / 1000.0), 1) if cm_med > 0 else 0.0,
        }
    )

    return {
        "native_abi": native.abi_version,
        "avx512f_enabled": native.has_avx512f,
        "trials": trials,
        "warmup": warmup,
        "all_exact_match": all(r["mismatches"] == 0 for r in results),
        "workloads": results,
    }


def run_cohort_b() -> dict[str, Any]:
    t0 = time.perf_counter()
    ch1 = _run_channel1_connectome_readonly_audit()
    avx = _run_avx512_speedup_bench()
    elapsed_ms = round((time.perf_counter() - t0) * 1000.0, 2)
    return {
        "cohort": "B",
        "elapsed_ms": elapsed_ms,
        "all_passed": bool(ch1["all_passed"] and avx["all_exact_match"] and avx["avx512f_enabled"]),
        "channel1_connectome_audit": ch1,
        "avx512_speedup_benchmark": avx,
    }


if __name__ == "__main__":
    report = run_cohort_b()
    print(json.dumps(report, indent=2))
    sys.exit(0 if report["all_passed"] else 1)
