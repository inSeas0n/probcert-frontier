<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="probcert-frontier — Verified Results Overview" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal & Tools](https://jordanendres.com/systems#math-abstract) · `E-Graphs, Data, Prob & Tools` · Related: [`safebarrier-av`](https://github.com/inSeas0n/safebarrier-av) · [`reltaylor-fp`](https://github.com/inSeas0n/reltaylor-fp) · [`dred-egglog`](https://github.com/inSeas0n/dred-egglog) · [`eqabscert-frontier`](https://github.com/inSeas0n/eqabscert-frontier) · [Agent Index](llms.txt) · [Full Catalog](https://github.com/inSeas0n/inSeas0n/blob/main/docs/CATALOG.md)
<!-- fleet:constellation:end -->

> **Preprint (7 pp, CC-BY-4.0):** [Monograph & BibTeX](https://jordanendres.com/papers/probcert-frontier) · [Preprint PDF](https://jordanendres.com/papers/probcert-frontier.pdf) · TeX in [`paper/`](paper/main.tex)

# `ProbCert` (`v1.0.0`)

**Proof-Carrying Exact Probabilistic Loop Kernels, Signed Fixed-Point Inference & Dilated Schur–Cohn–Bezoutian Certifier**

[![Lean 4.37.0 Pure-Init](https://img.shields.io/badge/Lean-4.37.0_Pure--Init-1a73e8)](#1-pure-init-lean-4370-proof-tower)
[![Zero Mathlib / Zero sorry](https://img.shields.io/badge/sorryAx-0_%7C_0_Mathlib-00c86b)](#1-pure-init-lean-4370-proof-tower)
[![4-Way Parity](https://img.shields.io/badge/4--Way_Parity-20%2F20_Bit--Exact-00c86b)](#3-verified-results--benchmarks)
[![Red-Team Fail-Closed](https://img.shields.io/badge/Red--Team-12%2F12_Blocked-7c3aed)](#3-verified-results--benchmarks)
[![License: MIT + CC0-1.0](https://img.shields.io/badge/License-MIT_%2B_CC0--1.0-5f6368)](#6-license-citation--authorship)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25314332.svg)](https://doi.org/10.5281/zenodo.25314332)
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

## 2. Drop-In API, CLI & MCP Server

```python
import probcert

res = probcert.infer_exact("x = 1\nwhile flip(1, 4):\n    x += 1\n", series_terms=12, tail_N=12)
assert res["accepted"] and probcert.verify_certificate(res["certificate"]).accepted
```

```bash
uv run probcert golden-parity
uv run probcert infer "x = 0\nwhile flip(1, 2):\n    x += 1\n" --python
uv run probcert serve-mcp
```

Exposes 5 fail-closed JSON-RPC 2.0 MCP tools (`probcert_verify`, `probcert_infer`, `probcert_equiv`, `probcert_bayes`, `probcert_quantum`) with strict `additionalProperties: false`, 1 MiB payload DoS guards, and canonical SHA-256 checks. See [`docs/BENCHMARKS.md`](docs/BENCHMARKS.md) for the directory layout and oscillating signed-$`\ell^1`$, loop-kernel equivalence, Bayesian posterior, and quantum OFPS examples.

---

## 3. Verified Results & Benchmarks

All measurements collected at `0 B` GPU (`CUDA_VISIBLE_DEVICES=-1`) on AMD Ryzen 7 9800X3D (Windows x64, AVX-512F, MSVC VS 2022), recorded in [`artifacts/phase1_report.json`](artifacts/phase1_report.json).

| Verification Gate | Verified Result |
| :--- | :--- |
| **Pure-`Init` Lean `4.37.0`** | `5/5` modules (`-DwarningAsError=true`), `78` audited symbols (`18` constructive defs + `60` theorems), `0` `sorryAx`, `0` Mathlib, `10/10` `lean/neg/` controls fail (`rc = 1`). |
| **Z3 Symbolic Suite** | `17 / 17` PASS (`PC1a`–`PC5` SAT+UNSAT, `BUG1a`–`BUG5` concrete root & kernel separation witnesses). |
| **4-Way Golden Parity** | `20 / 20` bit-exact across Lean ↔ C++20/AVX-512F ↔ Python `Fraction` ↔ Forward-DP + 20k MC; 3-way SHA-256 match. |
| **Canonical & Channel-1** | `24 / 24` benchmarks PASS (`12` Prodigy, `4` oscillating signed $\ell^1$, `2` kernel equiv, `2` Bayesian, `3` quantum OFPS, `1` `PC5` tail) + `4 / 4` read-only Markov chains. |
| **Red-Team & Hygiene** | `12 / 12` attacks blocked fail-closed (Python + CLI/MCP); `19 / 19` `pytest`, `0` `ruff`, `0` `ty`. |

- **C++20 / AVX-512F Native Checker (`0` mismatches):** `1,582.31×` on `batch_bellman_deg15_x2000` (`4.71M certs/s`), `107.00×` on `batch_bezoutian_deg3_x2000` (`1.94M certs/s`), `2,702.37×` on `poly_mul_deg63_x2000`.
- **Incremental `DRed` Loop-DAG Re-Certification (`0` stale certs):** `34.11×` (`32` loops) to **`75.66×`** (`64` loops) leaf-edit speedup; full tables & build commands in [`docs/BENCHMARKS.md`](docs/BENCHMARKS.md).

---

## 4. Quick Reproduction

```bash
export CUDA_VISIBLE_DEVICES=-1 PYTHONUTF8=1
uv sync --locked
lake -d lean build && lake -d lean env lean -D warningAsError=true -D warn.sorry=true lean/VerifyAxioms.lean
uv run --no-sync python proofs/symbolic/verify_probcert_z3.py
uv run --no-sync pytest -v
```

See [`docs/BENCHMARKS.md`](docs/BENCHMARKS.md) for the native C++20 build flags and full 3-cohort harness.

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
- **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.
- **Citation:** See [`CITATION.cff`](CITATION.cff) and [`codemeta.json`](codemeta.json).
