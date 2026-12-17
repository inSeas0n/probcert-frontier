# `ProbCert` (`v1.0.0`) — Detailed Benchmarks & Reproduction

All measurements were collected at strictly `0 B` GPU (`CUDA_VISIBLE_DEVICES=-1`, Ollama `size_vram == 0`) on AMD Ryzen 7 9800X3D (Windows x64, AVX-512F enabled, MSVC VS 2022 `/O2 /arch:AVX512 /fp:precise /std:c++20`), recorded in [`artifacts/phase1_report.json`](../artifacts/phase1_report.json).

## Cohort B — Quiescent C++20 / AVX-512F Native Checker vs. Pure-Python `Fraction`

Median of 9 interleaved trials:

| Workload | Batch / Deg | C++20 / AVX-512F Median (IQR) | Python `Fraction` Median (IQR) | Speedup | Throughput | Mismatches |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `batch_bellman_deg15_x2000` | `2000` / `d=15` | `0.4243 ms` (`0.0838`) | `671.3745 ms` (`48.3818`) | **`1,582.31×`** | `4.71M certs/s` | `0` |
| `batch_bezoutian_deg3_x2000` | `2000` / `d=3` | `1.0304 ms` (`0.2264`) | `110.2554 ms` (`14.1747`) | **`107.00×`** | `1.94M certs/s` | `0` |
| `poly_mul_deg63_x2000` | `2000` / `d=63` | `2.0094 ms` (`0.0380`) | `5,430.1485 ms` (`218.7258`) | **`2,702.37×`** | `995.3k ops/s` | `0` |

## Cohort C — Incremental `DRed` Loop-DAG Re-Certification Scaling (`0` Stale Certificates)

| Loop-DAG Size | Full Scratch Median | Leaf Edit (`delta = 1`) | Leaf Speedup | Branch Root Edit (`delta = 4`) | Branch Speedup | Stale Certs (vs. Scratch SHA-256) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`32` loops** | `8.3935 ms` | `0.2461 ms` (`31` cache hits) | **`34.11×`** | `1.1611 ms` (`28` cache hits) | **`7.23×`** | **`0`** |
| **`64` loops** | `14.0128 ms` | `0.1852 ms` (`63` cache hits) | **`75.66×`** | `0.8294 ms` (`60` cache hits) | **`16.90×`** | **`0`** |

## Full Reproduction Commands

Run Lean commands sequentially (`concurrency = 1`) so `VerifyAxioms.lean` never reads partially written `.olean` files.

```bash
# 0. Strict 0 B GPU environment
export CUDA_VISIBLE_DEVICES=-1
export PYTHONUTF8=1

# 1. Python environment
uv sync --locked

# 2. Pure-Init Lean 4.37.0 build, axiom audit, and golden-vector emission (sequential)
lake -d lean build
lake -d lean env lean -D warningAsError=true -D warn.sorry=true lean/VerifyAxioms.lean
lake -d lean env lean -D warningAsError=true -D warn.sorry=true --run lean/EmitGoldenVectors.lean

# 3. Compile zero-dep C++20 checker library (Linux g++ or Windows MSVC VS 2022)
mkdir -p artifacts/build
g++ -O2 -std=c++20 -shared -fPIC csrc/probcert_core.cpp -o artifacts/build/probcert_core.dll

# 4. Run Z3 symbolic suite, all 3 benchmark cohorts, tests, and linters
uv run --no-sync python proofs/symbolic/verify_probcert_z3.py
uv run --no-sync python -m bench.run_all_cohorts
uv run --no-sync pytest -v
uv run --no-sync ruff check .
uv run --no-sync ty check
```

## Architecture & Python Drop-In API

```text
probcert-frontier/
├── lean/                      # 5-module Pure-Init Lean 4.37.0 tower + VerifyAxioms + EmitGoldenVectors + neg/ (10)
├── proofs/symbolic/           # verify_probcert_z3.py (17/17 Z3 QF_NRA/QF_LIA SAT+UNSAT & BUG1a-BUG5 witnesses)
├── csrc/                      # Zero-dep C++20/AVX-512F exact integer polynomial, Bezoutian, series & SHA-256 DLL
├── src/probcert/              # ProbIR, poly, synthesizer, checker, kernel_equiv, quantum_ofps, dred_cache,
│                              # oracle_sim, native_bridge, verify (4-way), shim, mcp_adapter (CLI + JSON-RPC 2.0)
├── bench/                     # Cohorts A (parity + 24 bench), B (Channel-1 + AVX-512), C (DRed + 12 red-team)
├── tests/                     # 19 pytest suites (Lean phase-0, Z3, 4-way parity, native DLL, DRed, MCP, red-team)
└── artifacts/                 # golden_vectors.json + .sha256, build/probcert_core.dll, phase1_report.json
```

```python
from fractions import Fraction
import probcert

# 1. Restricted safe AST inference (zero eval/exec) + certified exponential tail
res = probcert.infer_exact(
    "x = 1\nwhile flip(1, 4):\n    x += 1\n",
    series_terms=12,
    tail_N=12,
)
assert res["accepted"]
assert probcert.verify_certificate(res["certificate"]).accepted

# 2. Oscillating signed-l1 loop via Dilated Bezoutian (beyond positivity baselines)
osc = probcert.infer_exact(
    {"name": "osc_deg3", "A": [[1, 1], [-1, 2], [3, 8], [-1, 8]], "B": [[3, 4]], "require_norm": True, "signed": True},
    prefer_bezoutian=True,
)
assert osc["accepted"] and osc["series"][2] == [-3, 32]

# 3. Second-order loop kernel equivalence, Bayesian posterior & quantum OFPS
eq = probcert.verify_equivalence(
    {"num": [[[1, 1]]], "den": [[[1, 1]], [[0, 1], [-1, 1]]]},
    {"num": [[[1, 1]]], "den": [[[1, 1]], [[-1, 1]]]},
)
assert not eq.equivalent and eq.counterexample is not None
post = probcert.certify_posterior([0, 0, Fraction(1, 4)], [2, -1])
```
