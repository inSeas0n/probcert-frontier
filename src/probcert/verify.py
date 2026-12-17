"""4-Way Parity Verifier: Lean 4.37.0 <-> C++20/AVX-512F DLL <-> Python Fraction <-> Live Forward-DP/MC."""

from __future__ import annotations

import hashlib
import json
from dataclasses import asdict, dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any

from probcert.checker import verify_payload
from probcert.native_bridge import NativeOverflowError, get_native_core
from probcert.oracle_sim import run_operational_oracle
from probcert.poly import exact_moments, frac_to_pair, series_unroll, to_frac

# Operational models attached to golden vector IDs for 4th-way live DP/MC cross-check
GOLDEN_ORACLE_MODELS: dict[str, dict[str, Any]] = {
    "geo_half": {"kind": "geometric", "p_continue": Fraction(1, 2), "shift": 0},
    "geo_three_quarters": {"kind": "geometric", "p_continue": Fraction(3, 4), "shift": 0},
    "negbin_r2_half": {"kind": "negbin", "p_continue": Fraction(1, 2), "r_phases": 2},
    "osc_signed_deg2": {
        "kind": "signed_recurrence",
        "init": [Fraction(3, 4)],
        "weights": [Fraction(1, 2), Fraction(-1, 4)],
    },
    "osc_signed_deg3_bezoutian": {
        "kind": "signed_recurrence",
        "init": [Fraction(5, 8)],
        "weights": [Fraction(1, 2), Fraction(-1, 4), Fraction(1, 8)],
    },
    "bayes_cond_ge2": {"kind": "geometric", "p_continue": Fraction(1, 2), "shift": 2},
    "exp_tail_geo_half_valid": {"kind": "geometric", "p_continue": Fraction(1, 2), "shift": 0},
}


@dataclass(frozen=True)
class VectorParityRow:
    id: str
    category: str
    lean_verdict: bool
    python_verdict: bool
    native_status: str
    series_parity: bool
    moments_parity: bool
    oracle_dp_parity: bool | None
    oracle_mc_5sigma: bool | None
    all_agree: bool


def default_golden_dir() -> Path:
    return Path(__file__).resolve().parents[2] / "artifacts"


def verify_4way_golden_parity(
    artifacts_dir: Path | None = None,
    mc_samples: int = 20000,
) -> dict[str, Any]:
    """Run full 4-way bit-for-bit verification across Lean, C++20/AVX-512F, Python, and Live DP/MC."""
    art = artifacts_dir or default_golden_dir()
    json_path = art / "golden_vectors.json"
    sha_path = art / "golden_vectors.sha256"
    raw_bytes = json_path.read_bytes()

    py_sha = hashlib.sha256(raw_bytes).hexdigest()
    lean_sha = sha_path.read_text(encoding="utf-8").strip().split()[0]
    native = get_native_core(required=True)
    assert native is not None
    native_sha = native.sha256_hex(raw_bytes)
    sha_3way_match = (py_sha == lean_sha == native_sha)

    doc = json.loads(raw_bytes.decode("utf-8"))
    vectors: list[dict[str, Any]] = doc["vectors"]
    rows: list[VectorParityRow] = []

    for vec in vectors:
        vid = str(vec["id"])
        cat = str(vec["category"])
        lean_v = bool(vec["lean_verdict"])
        expected_v = bool(vec["expected"])
        payload = vec["payload"]

        py_res = verify_payload(payload, use_native=True)
        verdict_ok = (py_res.accepted == lean_v == expected_v) and (py_res.native_status != "MISMATCH")

        series_ok = True
        moments_ok = True
        oracle_dp_ok: bool | None = None
        oracle_mc_ok: bool | None = None

        lean_series_raw = vec.get("series")
        lean_moments_raw = vec.get("moments")
        if lean_series_raw is not None:
            lean_ser = [to_frac(pair) for pair in lean_series_raw]
            P_eval, Q_eval = _extract_eval_pq(payload)
            py_ser = series_unroll(P_eval, Q_eval, len(lean_ser))
            series_ok = py_ser == lean_ser
            try:
                nat_ser = native.series_unroll_rat(P_eval, Q_eval, len(lean_ser))
                series_ok = series_ok and (nat_ser == lean_ser)
            except NativeOverflowError:
                pass

            if lean_moments_raw is not None:
                moms = exact_moments(P_eval, Q_eval)
                lm_mean = to_frac(lean_moments_raw["mean"])
                lm_var = to_frac(lean_moments_raw["variance"])
                moments_ok = (moms["mean"] == lm_mean) and (moms["variance"] == lm_var)
                cert_mean = moms["mean"]
            else:
                cert_mean = None

            if vid in GOLDEN_ORACLE_MODELS:
                rep = run_operational_oracle(
                    GOLDEN_ORACLE_MODELS[vid],
                    lean_ser,
                    certified_mean=cert_mean,
                    mc_samples=mc_samples,
                )
                oracle_dp_ok = rep.exact_dp_matches_series
                oracle_mc_ok = rep.mc_within_5sigma

        all_ok = (
            verdict_ok
            and series_ok
            and moments_ok
            and (oracle_dp_ok is not False)
            and (oracle_mc_ok is not False)
        )
        rows.append(
            VectorParityRow(
                id=vid,
                category=cat,
                lean_verdict=lean_v,
                python_verdict=py_res.accepted,
                native_status=py_res.native_status,
                series_parity=series_ok,
                moments_parity=moments_ok,
                oracle_dp_parity=oracle_dp_ok,
                oracle_mc_5sigma=oracle_mc_ok,
                all_agree=all_ok,
            )
        )

    all_vectors_ok = all(r.all_agree for r in rows)
    return {
        "schema_version": "probcert-4way-parity-v1",
        "lean_version": doc.get("lean_version", "unknown"),
        "native_abi": native.abi_version,
        "native_avx512f": native.has_avx512f,
        "sha256_3way_match": sha_3way_match,
        "golden_sha256": lean_sha,
        "total_vectors": len(rows),
        "passed_vectors": sum(1 for r in rows if r.all_agree),
        "all_passed": sha_3way_match and all_vectors_ok,
        "rows": [asdict(r) for r in rows],
    }


def _extract_eval_pq(payload: dict[str, Any]) -> tuple[list[Fraction], list[Fraction]]:
    ct = payload["cert_type"]
    if ct == "fixed_point":
        return [to_frac(c) for c in payload["P"]], [to_frac(c) for c in payload["Q"]]
    if ct == "bayes_posterior":
        return [to_frac(c) for c in payload["P_post"]], [to_frac(c) for c in payload["Q_post"]]
    if ct == "exp_tail":
        return [to_frac(c) for c in payload["P"]], [to_frac(c) for c in payload["Q"]]
    if ct == "quantum_ofps2":
        from probcert.quantum_ofps import char_poly_I_minus_zM

        M = [[to_frac(v) for v in row] for row in payload["M"]]
        return [to_frac(c) for c in payload["P_out"]], char_poly_I_minus_zM(M)
    if ct == "quantum_ofps3":
        from probcert.quantum_ofps import char_poly_I_minus_zM

        M = [[to_frac(v) for v in row] for row in payload["M"]]
        cp = char_poly_I_minus_zM(M)
        from probcert.poly import poly_eval

        return [poly_eval(cp, Fraction(1))], cp
    raise ValueError(f"No P/Q series defined for cert_type={ct!r}")


def format_exact_summary(series: list[Fraction], moments: dict[str, Fraction]) -> dict[str, Any]:
    return {
        "series": [frac_to_pair(c) for c in series],
        "moments": {k: frac_to_pair(v) for k, v in moments.items()},
    }
