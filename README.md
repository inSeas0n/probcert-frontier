# `ProbCert` (`v1.0.0`)

**Proof-Carrying Exact Probabilistic Loop Kernels, Signed Fixed-Point Inference & Dilated Schur–Cohn–Bezoutian Certifier**

[![Lean 4.37.0 Pure-Init](https://img.shields.io/badge/Lean-4.37.0_Pure--Init-1a73e8)](#1-pure-init-lean-4370-proof-tower)
[![Zero Mathlib / Zero sorry](https://img.shields.io/badge/sorryAx-0_%7C_0_Mathlib-00c86b)](#1-pure-init-lean-4370-proof-tower)
[![4-Way Parity](https://img.shields.io/badge/4--Way_Parity-20%2F20_Bit--Exact-00c86b)](#3-verified-results--benchmarks)
[![Red-Team Fail-Closed](https://img.shields.io/badge/Red--Team-12%2F12_Blocked-7c3aed)](#3-verified-results--benchmarks)
[![License: MIT + CC0-1.0](https://img.shields.io/badge/License-MIT_%2B_CC0--1.0-5f6368)](#6-license-citation--authorship)

`ProbCert` is a standalone, zero-TCB, CPU-only (`0 B` GPU) proof-carrying verifier and inference engine for unbounded discrete probabilistic loops, second-order probabilistic loop kernels, exact Bayesian conditioning, and classical–quantum homogeneous operator-valued formal power series (OFPS).

Rather than stalling on the open **Positivity Problem** for linear recurrence sequences or trusting floating-point truncation/MCMC, `ProbCert` shifts to **signed $\ell^1$ occupation fixed points** certified by **arbitrary-degree dilated Schur–Cohn–Bezoutian $U D U^T$ closed-unit-disk zero-freeness certificates** in Pure-`Init` Lean `4.37.0` (`0` Mathlib, `0` `sorryAx`, `0` `native_decide`, `0` `bv_decide`, `0` `grind`, `0` `Classical.choice` on the constructive decidable checker core), cross-verified bit-for-bit across four independent execution oracles:

1. **Pure-`Init` Lean `4.37.0` Executable Kernel Oracle** (`lean/EmitGoldenVectors.lean`)
2. **Compiled Zero-Dependency C++20 / AVX-512F Native Checker DLL** (`csrc/probcert_core.cpp` → `artifacts/build/probcert_core.dll`)
3. **Pure-Python Arbitrary-Precision `Fraction` Mirror** (`src/probcert/checker.py`)
4. **Live Exact Forward-DP & Seeded Monte Carlo Operational Oracle** (`src/probcert/oracle_sim.py`)

---

## 1. Pure-`Init` Lean `4.37.0` Proof Tower

Pinned strictly to `leanprover/lean4:v4.37.0` with `-DwarningAsError=true -Dwarn.sorry=true -Dlinter.unusedSimpArgs=true -Dlinter.unusedVariables=true`, zero Mathlib dependencies, and **78 audited symbols** in [`lean/VerifyAxioms.lean`](lean/VerifyAxioms.lean) (`18` constructive decidable core functions with strictly `0 Classical.choice` / `0 Quot.sound`, plus `60` public theorems with `0 sorryAx`, `0 Lean.ofReduceBool`, `0 Lean.trustCompiler`, and `0` custom axioms).

| Module | Core Formalized Mechanisms |
| :--- | :--- |
| [`lean/ProbCert/SignedFixedPointsAndL1.lean`](lean/ProbCert/SignedFixedPointsAndL1.lean) | Exact rational `Q` & structural `RatPoly` algebra, Bellman residual soundness (`A*P = B*Q`), signed $\ell^1$ contraction & exit-state uniqueness (`PC1a`), oscillating signed $\ell^1$ witness with negative Taylor coefficient (`PC1b`), and rejection of supercritical inside-disk (`BUG1a`) & unit-circle (`BUG1b`) poles. |
| [`lean/ProbCert/SchurCohnBezoutianZeroFree.lean`](lean/ProbCert/SchurCohnBezoutianZeroFree.lean) | Exact rational complex arithmetic (`QComplex`), universal degree-1 & degree-2 Jury closed-unit-disk zero-freeness (`PC2a`), product closure, **arbitrary-degree Schur–Cohn–Bezoutian polynomial identity** and **dilated $U D U^T$ quantitative lower bound** `|Q(z)|^2 >= (1 - r^{-2}) D_0 > 0` on `|z| <= 1` (`PC2b`), and multivariate polydisk diagonal-dominance sufficiency. |
| [`lean/ProbCert/LoopKernelsAndEquivalence.lean`](lean/ProbCert/LoopKernelsAndEquivalence.lean) | Bivariate rational second-order loop kernels `K(u, z) = P(u, z)/Q(u, z)`, exact input-PGF mixture composition (`PC3a`), parameterized cross-multiplication equivalence soundness (`PC3b`), and pointwise-at-0 vs. all-inputs separation witness (`BUG3`). |
| [`lean/ProbCert/BayesianConditioningAndQuantumOFPS.lean`](lean/ProbCert/BayesianConditioningAndQuantumOFPS.lean) | Exact Bayesian normalization under `O_obs(1) > 0` (`PC4a`), symbolic exact factorial moments, `2×2` & `3×3` classical–quantum homogeneous OFPS `det(I - z M_cont)` closed-unit-disk stability (`PC4b`), exact exponential tail bound `Pr[X >= N] <= O(r)/r^N` (`PC5`), and constructive `DRed` incremental loop-DAG re-certification soundness (`0` axioms). |
| [`lean/ProbCert/CertificateCheckerAndSoundness.lean`](lean/ProbCert/CertificateCheckerAndSoundness.lean) | Unified constructive `checkProbCert : ProbCert -> Bool`, master soundness theorem (`checkProbCert_sound`), 8 concrete kernel-`decide` inhabitation witnesses (including deg-2 & deg-3 oscillating signed $\ell^1$ witnesses), and executable evaluator shared with `EmitGoldenVectors.lean`. |
| [`lean/neg/`](lean/neg/) (`10` files) | `10 / 10` adversarial negative controls (`neg_01`..`neg_10`) verified to fail strictly on Lean kernel elaboration (`rc = 1`, `Tactic 'decide' proved that the proposition ... is false`). |

### Key Algebraic Theorem (`PC2b` — Arbitrary-Degree Dilated Schur–Cohn–Bezoutian)

For any degree $d$ denominator polynomial $Q \in \mathbb{Q}[z]$, choosing a rational dilation radius $r > 1$ and integer clearing scale $s > 0$ forms $\tilde{Q}(w) = s \cdot Q(r w)$ and its reciprocal $\tilde{Q}^*(w) = w^d \tilde{Q}(1/w)$. The symmetric $d \times d$ Schur–Cohn–Bezoutian matrix $H_{\tilde{Q}}$ satisfies:

```math
|\tilde{Q}(w)|^2 - |\tilde{Q}^*(w)|^2 = (1 - |w|^2) v(w)^* H_{\tilde{Q}} v(w), \qquad v(w) = (1, w, \dots, w^{d-1})^T.
```

Given an untrusted rational backward-Cholesky factorization $H_{\tilde{Q}} = U D U^T$ with **unit upper-triangular** $U$ (guaranteeing $(U^T v(w))_0 = 1$) and strictly positive diagonal $`D_0, \dots, D_{d-1} > 0`$, evaluating at $w = z / r$ for any $|z| \le 1$ yields the constructive, Mathlib-free lower bound:

```math
|Q(z)|^2 \ge \frac{1}{s^2}\left(1 - \frac{1}{r^2}\right) D_0 > 0 \implies Q(z) \neq 0 \quad (\forall |z| \le 1).
```

---

## 2. Architecture & Drop-In API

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

### Python Drop-In Shim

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

# 2. Oscillating signed-l1 loop (beyond positivity baselines) via Dilated Bezoutian
osc = probcert.infer_exact(
    {
        "name": "osc_deg3",
        "A": [[1, 1], [-1, 2], [3, 8], [-1, 8]],
        "B": [[3, 4]],
        "require_norm": True,
        "signed": True,
    },
    prefer_bezoutian=True,
)
assert osc["accepted"] and osc["series"][2] == [-3, 32]  # certified negative Taylor coeff!

# 3. All-inputs second-order loop kernel equivalence (catches BUG3 pointwise-at-0 divergence)
eq = probcert.verify_equivalence(
    {"num": [[[1, 1]]], "den": [[[1, 1]], [[0, 1], [-1, 1]]]},
    {"num": [[[1, 1]]], "den": [[[1, 1]], [[-1, 1]]]},
)
assert not eq.equivalent and eq.counterexample is not None

# 4. Exact Bayesian posterior (fail-closed on O_obs(1) <= 0) & Classical-Quantum OFPS
post = probcert.certify_posterior([0, 0, Fraction(1, 4)], [2, -1])
qofps = probcert.certify_quantum_loop(
    [[Fraction(1, 3), Fraction(1, 5)], [Fraction(-1, 5), Fraction(1, 3)]],
    p_out=[Fraction(109, 225)],
    require_norm=True,
)
```

### Zero-Dep CLI & Stdio MCP JSON-RPC 2.0 Server

```bash
uv run probcert golden-parity
uv run probcert infer "x = 0\nwhile flip(1, 2):\n    x += 1\n" --python
uv run probcert serve-mcp
```

Exposes 5 fail-closed MCP tools (`probcert_verify`, `probcert_infer`, `probcert_equiv`, `probcert_bayes`, `probcert_quantum`) with strict `additionalProperties: false`, 1 MiB payload DoS guards, and canonical SHA-256 envelope checks.

---

## 3. Verified Results & Benchmarks

All measurements collected at strictly `0 B` GPU (`CUDA_VISIBLE_DEVICES=-1`, Ollama `size_vram == 0`) on AMD Ryzen 7 9800X3D (Windows x64, AVX-512F enabled, MSVC VS 2022 `/O2 /arch:AVX512 /fp:precise /std:c++20`), recorded in [`artifacts/phase1_report.json`](artifacts/phase1_report.json).

### Gate Summary

| Verification Gate | Verified Result |
| :--- | :--- |
| **Pure-`Init` Lean `4.37.0` Proof Tower** | `5/5` modules built (`-DwarningAsError=true`), `78` audited symbols (`18` core `0`-`Classical.choice` defs + `60` theorems), `0` `sorryAx`, `0` Mathlib, `10/10` `lean/neg/` controls fail on kernel elaboration (`rc = 1`). |
| **Z3 Symbolic Suite (`verify_probcert_z3.py`)** | `17 / 17` PASS (`PC1a`–`PC5` paired `SAT` + `UNSAT`, `BUG1a`–`BUG5` concrete root & kernel separation witnesses). |
| **Cohort A — 4-Way Golden-Vector Parity** | `20 / 20` bit-for-bit across Lean `4.37.0` ↔ C++20/AVX-512F DLL ↔ Python `Fraction` ↔ Live Exact Forward-DP + 20,000-sample MC; 3-way FIPS 180-4 SHA-256 match (`90263dcbdbbbad2d2c8eec5c6c600365cfccfc4df9a605b9d1481ebd787bf058`). |
| **Cohort A — Canonical Benchmarks** | `24 / 24` PASS (`12` Prodigy loops, `4` oscillating signed $\ell^1$ deg-2/3/4 loops with verified negative Taylor terms, `2` loop-kernel equivalence & `BUG3`, `2` Bayesian posteriors, `3` `2×2`/`3×3` quantum OFPS, `1` `PC5` exponential tail vs `BUG5` 34.87% truncation bias). |
| **Cohort B — Channel-1 Read-Only Markov Audit** | `4 / 4` modeled Connectome retry, Hippo adaptive-K, `rc ev` 2-state stopping, and 3-state DRed escalation chains certified (`0` external writes). |
| **Cohort C — Adversarial Red-Team Matrix** | `12 / 12` attacks (`ATK-01`..`ATK-12`) blocked fail-closed across **both** Python shims and CLI/MCP JSON-RPC adapter. |
| **Test & Static Hygiene Suite** | `19 / 19` `pytest` passed, `ruff check .` clean (`0`), `ty check` clean (`0`). |

### Cohort B — Quiescent C++20 / AVX-512F Native Checker vs. Pure-Python `Fraction` (Median of 9 Interleaved Trials)

| Workload | Batch / Deg | C++20 / AVX-512F Median (IQR) | Python `Fraction` Median (IQR) | Speedup | Throughput | Mismatches |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `batch_bellman_deg15_x2000` | `2000` / `d=15` | `0.4243 ms` (`0.0838`) | `671.3745 ms` (`48.3818`) | **`1,582.31×`** | `4.71M certs/s` | `0` |
| `batch_bezoutian_deg3_x2000` | `2000` / `d=3` | `1.0304 ms` (`0.2264`) | `110.2554 ms` (`14.1747`) | **`107.00×`** | `1.94M certs/s` | `0` |
| `poly_mul_deg63_x2000` | `2000` / `d=63` | `2.0094 ms` (`0.0380`) | `5,430.1485 ms` (`218.7258`) | **`2,702.37×`** | `995.3k ops/s` | `0` |

### Cohort C — Incremental `DRed` Loop-DAG Re-Certification Scaling (`0` Stale Certificates)

| Loop-DAG Size | Full Scratch Median | Leaf Edit (`delta = 1`) | Leaf Speedup | Branch Root Edit (`delta = 4`) | Branch Speedup | Stale Certs (vs. Scratch SHA-256) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`32` loops** | `8.3935 ms` | `0.2461 ms` (`31` cache hits) | **`34.11×`** | `1.1611 ms` (`28` cache hits) | **`7.23×`** | **`0`** |
| **`64` loops** | `14.0128 ms` | `0.1852 ms` (`63` cache hits) | **`75.66×`** | `0.8294 ms` (`60` cache hits) | **`16.90×`** | **`0`** |

---

## 4. Reproducing From Scratch

Run Lean commands **sequentially** (`concurrency = 1`) so `VerifyAxioms.lean` never reads partially written `.olean` files.

```powershell
# 0. Strict 0 B GPU environment
$env:CUDA_VISIBLE_DEVICES = '-1'
$env:PYTHONUTF8 = '1'

# 1. Python environment
uv sync --locked

# 2. Pure-Init Lean 4.37.0 build, axiom audit, and golden-vector emission (sequential)
lake -d lean build
lake -d lean env lean -D warningAsError=true -D warn.sorry=true lean/VerifyAxioms.lean
lake -d lean env lean -D warningAsError=true -D warn.sorry=true --run lean/EmitGoldenVectors.lean

# 3. Compile zero-dep C++20/AVX-512F checker DLL (Windows MSVC VS 2022 BuildTools)
cmd /c '"C:\Program Files (x86)\Microsoft Visual Studio\2022\BuildTools\VC\Auxiliary\Build\vcvars64.bat" >nul && cl /nologo /O2 /arch:AVX512 /fp:precise /std:c++20 /LD /W3 csrc\probcert_core.cpp /Fe:artifacts\build\probcert_core.dll'

# 4. Run Z3 symbolic suite, all 3 benchmark cohorts, tests, and linters
uv run --no-sync python proofs/symbolic/verify_probcert_z3.py
uv run --no-sync python -m bench.run_all_cohorts
uv run --no-sync pytest -v
uv run --no-sync ruff check .
uv run --no-sync ty check
```

---

## 5. Scientific Grounding

- Yang, Ma, Yin & Chen (2026), *Exact Inference Without Positivity: Certifying Signed Fixed Points for Probabilistic Loops* (`arXiv:2612.02006`).
- Ma, Yang, Chen, Feng & Zhou (2026), *Probabilistic Loop Kernels: Exact Inference and Equivalence* (`arXiv:2612.01773`).
- Gao, Ma, Yu, Chen & Yin (2026), *Operator-Valued Generating Functions for Classical-Quantum Programs* (`arXiv:2611.38474`).
- Hansen et al. (2026), *Navier–Stokes Lost in Translation* (`arXiv:2610.08144`).

---

## 6. License, Citation & Authorship

- **Code License:** [MIT License](LICENSE)
- **Proof Certificates & Golden Vectors License:** [CC0-1.0 Public Domain Dedication](LICENSE-DATA-CC0)
- **Author:** Jordan D. Endres (Independent Researcher · ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X) · [jordanendres.com](https://jordanendres.com) · `jdendres93@gmail.com`)
- **AI Assistance:** Built and formally verified with AI engineering assistance from **Gemini 4 Neon xHigh**; all mathematical theorems, Lean `4.37.0` proofs, Z3 symbolic checks, C++20/AVX-512F kernels, and 4-way differential parity invariants were mechanically verified by the Lean kernel, Z3, MSVC, and pytest.
- **Non-Affiliation Disclaimer:** This is independent research by Jordan D. Endres and is not affiliated with, sponsored by, or endorsed by Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.
- **Citation:** See [`CITATION.cff`](CITATION.cff) and [`codemeta.json`](codemeta.json).
