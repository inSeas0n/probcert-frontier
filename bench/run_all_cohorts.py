"""Unified reproducible entrypoint running Cohorts A, B, and C -> artifacts/phase1_report.json."""

from __future__ import annotations

import json
import os
import sys
import time
import urllib.request
from pathlib import Path
from typing import Any

_ROOT = Path(__file__).resolve().parents[1]


def check_ollama_zero_vram() -> dict[str, Any]:
    """Query local Ollama /api/ps with proxy bypass to confirm size_vram == 0."""
    opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
    try:
        with opener.open("http://127.0.0.1:11434/api/ps", timeout=2.0) as resp:
            data = json.loads(resp.read().decode("utf-8"))
        models = data.get("models", [])
        total_vram = sum(int(m.get("size_vram", 0)) for m in models)
        return {
            "ollama_reachable": True,
            "loaded_models": len(models),
            "size_vram_bytes": total_vram,
            "zero_vram_ok": total_vram == 0,
        }
    except Exception:
        return {
            "ollama_reachable": False,
            "loaded_models": 0,
            "size_vram_bytes": 0,
            "zero_vram_ok": True,
        }


def main() -> int:
    if str(_ROOT) not in sys.path:
        sys.path.insert(0, str(_ROOT))
    from bench.cohort_a_benchmarks_and_parity import run_cohort_a
    from bench.cohort_b_channel1_avx512 import run_cohort_b
    from bench.cohort_c_dred_and_redteam import run_cohort_c

    os.environ.setdefault("CUDA_VISIBLE_DEVICES", "-1")
    os.environ.setdefault("HIPPO_TELEMETRY", "0")
    os.environ.setdefault("CONNECTOME_DISABLE_LEDGER", "1")
    os.environ.setdefault("PYTHONUTF8", "1")

    t0 = time.perf_counter()
    gpu_posture = {
        "CUDA_VISIBLE_DEVICES": os.environ.get("CUDA_VISIBLE_DEVICES", ""),
        "zero_gpu_env_ok": os.environ.get("CUDA_VISIBLE_DEVICES") == "-1",
        "ollama": check_ollama_zero_vram(),
    }
    cohort_a = run_cohort_a(mc_samples=20000)
    cohort_b = run_cohort_b()
    cohort_c = run_cohort_c()

    all_passed = bool(
        gpu_posture["zero_gpu_env_ok"]
        and gpu_posture["ollama"]["zero_vram_ok"]
        and cohort_a["all_passed"]
        and cohort_b["all_passed"]
        and cohort_c["all_passed"]
    )
    report: dict[str, Any] = {
        "schema_version": "probcert-phase1-report-v1",
        "probcert_version": "1.0.0",
        "all_passed": all_passed,
        "total_elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        "gpu_posture": gpu_posture,
        "cohort_a": cohort_a,
        "cohort_b": cohort_b,
        "cohort_c": cohort_c,
    }

    out_path = _ROOT / "artifacts" / "phase1_report.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")

    print(
        json.dumps(
            {
                "all_passed": all_passed,
                "report_path": str(out_path.relative_to(_ROOT)),
                "gpu_size_vram_bytes": gpu_posture["ollama"]["size_vram_bytes"],
                "cohort_a_golden": f"{cohort_a['golden_4way_parity']['passed_vectors']}/{cohort_a['golden_4way_parity']['total_vectors']}",
                "cohort_a_benchmarks": f"{cohort_a['canonical_24_benchmarks']['passed_benchmarks']}/{cohort_a['canonical_24_benchmarks']['total_benchmarks']}",
                "cohort_b_channel1": f"{cohort_b['channel1_connectome_audit']['certified_chains']}/{cohort_b['channel1_connectome_audit']['total_chains']}",
                "cohort_b_speedups": {
                    w["workload"]: w["speedup_x"] for w in cohort_b["avx512_speedup_benchmark"]["workloads"]
                },
                "cohort_c_dred32_speedup_x": cohort_c["dred_scaling"]["dag_32"]["leaf_edit_speedup_x"],
                "cohort_c_dred64_speedup_x": cohort_c["dred_scaling"]["dag_64"]["leaf_edit_speedup_x"],
                "cohort_c_redteam": f"{cohort_c['redteam_12_attacks']['blocked_attacks']}/{cohort_c['redteam_12_attacks']['total_attacks']}",
            },
            indent=2,
        )
    )
    return 0 if all_passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
