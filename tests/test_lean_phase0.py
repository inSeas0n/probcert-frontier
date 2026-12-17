"""Phase-0 Pure-Init Lean 4.37.0 axiom audit, golden-vector integrity, and 10/10 negative controls."""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
LEAN_DIR = REPO_ROOT / "lean"

CONSTRUCTIVE_CORE_DEFS = [
    "ProbCert.qOfInt",
    "ProbCert.qInv",
    "ProbCert.qDiv",
    "ProbCert.qReduce",
    "ProbCert.checkBellmanResidual",
    "ProbCert.checkJuryDeg1",
    "ProbCert.checkJuryDeg2",
    "ProbCert.checkDilatedBezoutian",
    "ProbCert.checkZeroFreeCert",
    "ProbCert.checkKernelEquiv",
    "ProbCert.checkBayesEvidence",
    "ProbCert.checkQuantumOFPS2",
    "ProbCert.checkProbCert",
    "ProbCert.seriesUnroll",
    "ProbCert.evalSeriesReduced",
    "ProbCert.evalMomentsReduced",
    "ProbCert.checkDRedClosed",
    "ProbCert.dredPropagate",
]


def _resolve_lake() -> str:
    found = shutil.which("lake")
    if found:
        return found
    for name in ("lake.exe", "lake"):
        candidate = Path.home() / ".elan" / "bin" / name
        if candidate.is_file():
            return str(candidate)
    raise FileNotFoundError("Could not find `lake` on PATH or under ~/.elan/bin")


def _clean_env() -> dict[str, str]:
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["HIPPO_TELEMETRY"] = "0"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"
    env["PYTHONUTF8"] = "1"
    return env


def test_lean_toolchain_and_zero_forbidden_tactics() -> None:
    toolchain = (LEAN_DIR / "lean-toolchain").read_text(encoding="utf-8").strip()
    assert toolchain == "leanprover/lean4:v4.37.0"

    lakefile = (LEAN_DIR / "lakefile.toml").read_text(encoding="utf-8")
    assert "mathlib" not in lakefile.lower()

    source_files = [
        LEAN_DIR / "ProbCert.lean",
        LEAN_DIR / "VerifyAxioms.lean",
        LEAN_DIR / "EmitGoldenVectors.lean",
        *sorted((LEAN_DIR / "ProbCert").glob("*.lean")),
    ]
    assert len(source_files) == 8

    forbidden = [
        re.compile(r"\bsorry\b"),
        re.compile(r"\bnative_decide\b"),
        re.compile(r"\bbv_decide\b"),
        re.compile(r"\bgrind\b"),
        re.compile(r"\bimport\s+Mathlib\b"),
        re.compile(r"\baxiom\s+"),
    ]
    for path in source_files:
        text = path.read_text(encoding="utf-8")
        # Strip line/block comments before scanning tactic keywords
        no_block = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
        no_line = re.sub(r"--[^\n]*", "", no_block)
        for pat in forbidden:
            assert pat.search(no_line) is None, f"Forbidden pattern {pat.pattern!r} found in {path.name}"


def test_verify_axioms_clean_and_zero_classical_choice_on_core() -> None:
    lake = _resolve_lake()
    proc = subprocess.run(
        [
            lake,
            "-d",
            "lean",
            "env",
            "lean",
            "-D",
            "warningAsError=true",
            "-D",
            "warn.sorry=true",
            "lean/VerifyAxioms.lean",
        ],
        cwd=str(REPO_ROOT),
        env=_clean_env(),
        capture_output=True,
        text=True,
        timeout=120,
        check=False,
    )
    assert proc.returncode == 0, f"VerifyAxioms failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
    out = proc.stdout

    # Strict ban on unsound or compiler-trust axioms anywhere in the tower
    for banned in ("sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"):
        assert banned not in out, f"Banned axiom {banned!r} appeared in VerifyAxioms output"

    # Parse every `'Symbol' depends on axioms: [...]` or `'Symbol' does not depend on any axioms`
    axioms_by_sym: dict[str, set[str]] = {}
    for line in out.splitlines():
        m_none = re.match(r"^'([^']+)' does not depend on any axioms$", line.strip())
        if m_none:
            axioms_by_sym[m_none.group(1)] = set()
            continue
        m_some = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line.strip())
        if m_some:
            syms = {s.strip() for s in m_some.group(2).split(",") if s.strip()}
            axioms_by_sym[m_some.group(1)] = syms

    assert len(axioms_by_sym) >= 60, f"Expected >= 60 audited symbols, got {len(axioms_by_sym)}"

    # Every theorem may only use standard Lean core axioms (propext, Classical.choice, Quot.sound)
    allowed_theorem_axioms = {"propext", "Classical.choice", "Quot.sound"}
    for sym, ax_set in axioms_by_sym.items():
        unknown = ax_set - allowed_theorem_axioms
        assert not unknown, f"Custom/unexpected axioms {unknown} on {sym}"

    # All 18 constructive decidable core defs must have ZERO Classical.choice and ZERO Quot.sound
    for core_def in CONSTRUCTIVE_CORE_DEFS:
        assert core_def in axioms_by_sym, f"Missing core def {core_def} in VerifyAxioms"
        assert "Classical.choice" not in axioms_by_sym[core_def], f"Classical.choice leaked into {core_def}"
        assert "Quot.sound" not in axioms_by_sym[core_def], f"Quot.sound leaked into {core_def}"


def test_golden_vectors_file_and_sha256_integrity() -> None:
    json_path = REPO_ROOT / "artifacts" / "golden_vectors.json"
    sha_path = REPO_ROOT / "artifacts" / "golden_vectors.sha256"
    assert json_path.is_file()
    assert sha_path.is_file()

    raw = json_path.read_bytes()
    actual_sha = hashlib.sha256(raw).hexdigest()
    recorded = sha_path.read_text(encoding="utf-8").strip().split()[0]
    assert actual_sha == recorded

    doc = json.loads(raw.decode("utf-8"))
    assert doc["lean_version"] == "4.37.0"
    assert len(doc["vectors"]) == 20


def test_ten_negative_controls_fail_on_kernel_elaboration() -> None:
    lake = _resolve_lake()
    neg_files = sorted((LEAN_DIR / "neg").glob("neg_*.lean"))
    assert len(neg_files) == 10, f"Expected 10 negative control files, found {len(neg_files)}"

    for nf in neg_files:
        rel = nf.relative_to(REPO_ROOT).as_posix()
        proc = subprocess.run(
            [
                lake,
                "-d",
                "lean",
                "env",
                "lean",
                "-D",
                "warningAsError=true",
                "-D",
                "warn.sorry=true",
                rel,
            ],
            cwd=str(REPO_ROOT),
            env=_clean_env(),
            capture_output=True,
            text=True,
            timeout=90,
            check=False,
        )
        combined = proc.stdout + "\n" + proc.stderr
        assert proc.returncode == 1, f"{nf.name} unexpectedly exited with rc={proc.returncode}"
        assert "proved that the proposition" in combined and "is false" in combined, (
            f"{nf.name} failed for wrong reason (must fail via Lean kernel decide):\n{combined}"
        )
