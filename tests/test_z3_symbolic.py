"""Z3 symbolic verification suite tests (PC1a-PC5 + BUG1a-BUG5)."""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]


def test_z3_symbolic_suite_passes_all() -> None:
    mod_path = REPO_ROOT / "proofs" / "symbolic" / "verify_probcert_z3.py"
    spec = importlib.util.spec_from_file_location("verify_probcert_z3", mod_path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)

    report = mod.run_all_z3_checks()
    assert report["all_passed"] is True
    assert report["total"] >= 17
    assert report["passed"] == report["total"]

    by_name = {r["name"]: r for r in report["results"]}
    assert all(r["passed"] is True for r in report["results"])
    assert by_name["PC2b_dilated_bezoutian_deg3_lower_bound"]["passed"] is True
    assert by_name["BUG3_pointwise_at_0_vs_all_inputs_separation"]["passed"] is True
    assert by_name["BUG4_zero_evidence_bayes_unsat"]["passed"] is True
    assert by_name["BUG5_bad_tail_radius_hits_pole"]["passed"] is True
    assert sum(1 for r in report["results"] if r["category"] == "bug_witness") >= 6
