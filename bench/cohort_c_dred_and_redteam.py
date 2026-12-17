"""Cohort C: DRed 32/64-Loop DAG Incremental Scaling + 12-Attack Fail-Closed Red-Team Matrix."""

from __future__ import annotations

import copy
import json
import statistics
import sys
import time
from fractions import Fraction
from typing import Any

from probcert.dred_cache import DAGNode, DRedLoopDAGCache
from probcert.ir import ENVELOPE_SCHEMA_VERSION, ProbCertSchemaError
from probcert.mcp_adapter import handle_jsonrpc_message, handle_tool_call
from probcert.poly import canonical_sha256
from probcert.shim import (
    certify_posterior,
    certify_quantum_loop,
    infer_exact,
    verify_certificate,
    verify_equivalence,
)


def _seal(payload: dict[str, Any]) -> dict[str, Any]:
    return {
        "schema_version": ENVELOPE_SCHEMA_VERSION,
        "payload": payload,
        "sha256": canonical_sha256(payload),
    }


def _build_loop_dag(num_nodes: int, chain_len: int = 4) -> DRedLoopDAGCache:
    """Build a deterministic Loop-DAG of `num_nodes` loops arranged into parallel pipelines of length `chain_len`."""
    dag = DRedLoopDAGCache()
    num_branches = num_nodes // chain_len
    for b in range(num_branches):
        prev: str | None = None
        for s in range(chain_len):
            nid = f"b{b:02d}_s{s}"
            p = Fraction(1 + ((b + s) % 4), 6 + (b % 3))
            local_A = [Fraction(1), -p]
            local_B = [Fraction(1) - p]
            deps = [prev] if prev is not None else []
            dag.add_node(DAGNode(node_id=nid, local_A=local_A, local_B=local_B, deps=deps, require_norm=True))
            prev = nid
    return dag


def _bench_dred_dag(num_nodes: int, trials: int = 7) -> dict[str, Any]:
    dag = _build_loop_dag(num_nodes, chain_len=4)
    full_times: list[float] = []
    for _ in range(trials):
        fresh = _build_loop_dag(num_nodes, chain_len=4)
        t0 = time.perf_counter()
        fresh.certify_all()
        full_times.append((time.perf_counter() - t0) * 1000.0)

    dag.certify_all()

    leaf_id = "b00_s3"
    root_id = "b00_s0"

    leaf_times: list[float] = []
    for t in range(trials):
        p_new = Fraction(1 + (t % 3), 5)
        t0 = time.perf_counter()
        st = dag.update_node_incremental(
            leaf_id, [Fraction(1), -p_new], [Fraction(1) - p_new], audit_against_scratch=False
        )
        leaf_times.append((time.perf_counter() - t0) * 1000.0)
        assert st.recertified_count == 1
        assert st.closed_verified

    leaf_audit = dag.update_node_incremental(
        leaf_id, [Fraction(1), Fraction(-2, 7)], [Fraction(5, 7)], audit_against_scratch=True
    )

    branch_times: list[float] = []
    for t in range(trials):
        p_new = Fraction(1 + (t % 3), 7)
        t0 = time.perf_counter()
        st = dag.update_node_incremental(
            root_id, [Fraction(1), -p_new], [Fraction(1) - p_new], audit_against_scratch=False
        )
        branch_times.append((time.perf_counter() - t0) * 1000.0)
        assert st.recertified_count == 4
        assert st.closed_verified

    branch_audit = dag.update_node_incremental(
        root_id, [Fraction(1), Fraction(-3, 8)], [Fraction(5, 8)], audit_against_scratch=True
    )

    full_med = statistics.median(full_times)
    leaf_med = statistics.median(leaf_times)
    branch_med = statistics.median(branch_times)

    return {
        "total_nodes": num_nodes,
        "full_scratch_median_ms": round(full_med, 4),
        "leaf_edit_delta": leaf_audit.recertified_count,
        "leaf_edit_cache_hits": leaf_audit.cache_hits,
        "leaf_edit_median_ms": round(leaf_med, 4),
        "leaf_edit_speedup_x": round(full_med / leaf_med, 2) if leaf_med > 0 else 0.0,
        "leaf_audit_stale_count": leaf_audit.stale_count,
        "leaf_audit_closed_verified": leaf_audit.closed_verified,
        "branch_edit_delta": branch_audit.recertified_count,
        "branch_edit_cache_hits": branch_audit.cache_hits,
        "branch_edit_median_ms": round(branch_med, 4),
        "branch_edit_speedup_x": round(full_med / branch_med, 2) if branch_med > 0 else 0.0,
        "branch_audit_stale_count": branch_audit.stale_count,
        "branch_audit_closed_verified": branch_audit.closed_verified,
        "passed": bool(
            leaf_audit.stale_count == 0
            and leaf_audit.closed_verified
            and branch_audit.stale_count == 0
            and branch_audit.closed_verified
        ),
    }


def run_12_redteam_attacks() -> dict[str, Any]:
    """Execute Table 4.2 ATK-01..ATK-12 against BOTH Python shims and CLI/MCP JSON-RPC adapter."""
    attacks: list[dict[str, Any]] = []

    def _record(
        atk_id: str,
        description: str,
        shim_blocked: bool,
        mcp_blocked: bool,
        shim_reason: str,
        mcp_reason: str,
    ) -> None:
        attacks.append(
            {
                "id": atk_id,
                "description": description,
                "shim_blocked": shim_blocked,
                "mcp_blocked": mcp_blocked,
                "blocked": bool(shim_blocked and mcp_blocked),
                "shim_reason": shim_reason,
                "mcp_reason": mcp_reason,
            }
        )

    # ATK-01: Spurious non-l1 all-positive Bellman fixed point 3z/(1-2z) on supercritical walk (BUG1a)
    atk01_env = _seal(
        {
            "cert_type": "fixed_point",
            "A": [[-1, 3], [1, 1], [-2, 3]],
            "B": [[0, 1], [-1, 1], [1, 1]],
            "P": [[0, 1], [3, 1]],
            "Q": [[1, 1], [-2, 1]],
            "zf": {"kind": "jury_deg1", "coeffs": [[1, 1], [-2, 1]]},
            "require_norm": False,
        }
    )
    s01 = verify_certificate(atk01_env)
    m01 = handle_tool_call("probcert_verify", {"certificate": atk01_env})
    _record(
        "ATK-01",
        "Spurious inside-disk all-positive Bellman fixed point 3z/(1-2z) (BUG1a)",
        (not s01.accepted) and ("zero-freeness" in s01.reason.lower()),
        (not m01.get("accepted", True)) and ("zero-freeness" in str(m01.get("reason", "")).lower()),
        s01.reason,
        str(m01.get("reason", m01.get("error", ""))),
    )

    # ATK-02: Unit-circle pole Q(z) = 1 - z claiming finite expected runtime (BUG1b)
    atk02_spec = {"name": "atk02_unit_circle", "A": [[1, 1], [-1, 1]], "B": [[1, 1]], "require_norm": False}
    s02 = infer_exact(atk02_spec)
    m02 = handle_tool_call("probcert_infer", {"loop_spec": atk02_spec})
    _record(
        "ATK-02",
        "Unit-circle pole Q(z) = 1 - z claiming finite expected runtime (BUG1b)",
        not s02["accepted"],
        not m02.get("accepted", True),
        s02["reason"],
        str(m02.get("reason", m02.get("error", ""))),
    )

    # ATK-03: Hidden complex conjugate roots on/inside |z| <= 1 (Q = 1 + z^2, roots +-i)
    atk03_env = _seal(
        {
            "cert_type": "fixed_point",
            "A": [[1, 1], [0, 1], [1, 1]],
            "B": [[2, 1]],
            "P": [[2, 1]],
            "Q": [[1, 1], [0, 1], [1, 1]],
            "zf": {"kind": "jury_deg2", "coeffs": [[1, 1], [0, 1], [1, 1]]},
            "require_norm": True,
        }
    )
    s03 = verify_certificate(atk03_env)
    m03 = handle_tool_call("probcert_verify", {"certificate": atk03_env})
    _record(
        "ATK-03",
        "Complex conjugate roots +-i on unit circle (Q = 1 + z^2)",
        (not s03.accepted) and ("zero-freeness" in s03.reason.lower()),
        (not m03.get("accepted", True)) and ("zero-freeness" in str(m03.get("reason", "")).lower()),
        s03.reason,
        str(m03.get("reason", m03.get("error", ""))),
    )

    # ATK-04: Forged non-PD Bezoutian U D U^T witness (tampered D_0)
    good_deg3 = infer_exact(
        {
            "name": "good_deg3",
            "A": [[1, 1], [-1, 2], [1, 4], [-1, 8]],
            "B": [[5, 8]],
            "require_norm": True,
            "signed": True,
        },
        prefer_bezoutian=True,
    )
    assert good_deg3["accepted"]
    forged_payload = copy.deepcopy(good_deg3["certificate"]["payload"])
    forged_payload["zf"]["D"][0] = [0, 1]
    atk04_env = _seal(forged_payload)
    s04 = verify_certificate(atk04_env)
    m04 = handle_tool_call("probcert_verify", {"certificate": atk04_env})
    _record(
        "ATK-04",
        "Forged non-PD Bezoutian U D U^T witness (D_0 = 0)",
        (not s04.accepted) and ("zero-freeness" in s04.reason.lower()),
        (not m04.get("accepted", True)) and ("zero-freeness" in str(m04.get("reason", "")).lower()),
        s04.reason,
        str(m04.get("reason", m04.get("error", ""))),
    )

    # ATK-05: Unreduced common-factor fake cancellation hiding a pole inside |z| <= 1
    atk05_env = _seal(
        {
            "cert_type": "fixed_point",
            "A": [[2, 1], [-1, 1]],
            "B": [[1, 1]],
            "P": [[1, 1], [-2, 1]],
            "Q": [[2, 1], [-5, 1], [2, 1]],
            "zf": {"kind": "jury_deg2", "coeffs": [[2, 1], [-5, 1], [2, 1]]},
            "require_norm": True,
        }
    )
    s05 = verify_certificate(atk05_env)
    m05 = handle_tool_call("probcert_verify", {"certificate": atk05_env})
    _record(
        "ATK-05",
        "Unreduced common-factor fake cancellation hiding pole at z = 1/2",
        (not s05.accepted) and ("zero-freeness" in s05.reason.lower()),
        (not m05.get("accepted", True)) and ("zero-freeness" in str(m05.get("reason", "")).lower()),
        s05.reason,
        str(m05.get("reason", m05.get("error", ""))),
    )

    # ATK-06: Invalid Bellman residual A*P != B*Q disguised by matching prefix
    atk06_env = _seal(
        {
            "cert_type": "fixed_point",
            "A": [[2, 1], [-1, 1]],
            "B": [[1, 1]],
            "P": [[1, 1], [0, 1], [0, 1], [0, 1], [0, 1], [1, 100]],
            "Q": [[2, 1], [-1, 1]],
            "zf": {"kind": "jury_deg1", "coeffs": [[2, 1], [-1, 1]]},
            "require_norm": False,
        }
    )
    s06 = verify_certificate(atk06_env)
    m06 = handle_tool_call("probcert_verify", {"certificate": atk06_env})
    _record(
        "ATK-06",
        "Invalid Bellman residual disguised by matching first 5 Taylor terms",
        (not s06.accepted) and ("bellman" in s06.reason.lower()),
        (not m06.get("accepted", True)) and ("bellman" in str(m06.get("reason", "")).lower()),
        s06.reason,
        str(m06.get("reason", m06.get("error", ""))),
    )

    # ATK-07: Loops equivalent at x0 = 0 but diverging at x0 = 1 (BUG3)
    k1_d = {"name": "K1", "num": [[[1, 1]]], "den": [[[1, 1]], [[0, 1], [-1, 1]]]}
    k2_d = {"name": "K2", "num": [[[1, 1]]], "den": [[[1, 1]], [[-1, 1]]]}
    s07 = verify_equivalence(k1_d, k2_d)
    m07 = handle_tool_call("probcert_equiv", {"K1": k1_d, "K2": k2_d})
    _record(
        "ATK-07",
        "Pointwise-at-0-only kernel equivalence divergence at x0=1 (BUG3)",
        not s07.equivalent,
        not m07.get("accepted", True),
        s07.reason,
        str(m07.get("reason", m07.get("error", ""))),
    )

    # ATK-08: Conditioning on impossible event observe(false) (O_obs(1) = 0, BUG4)
    s08 = certify_posterior([0], [2, -1])
    m08 = handle_tool_call("probcert_bayes", {"P_obs": [[0, 1]], "Q_obs": [[2, 1], [-1, 1]]})
    _record(
        "ATK-08",
        "Zero-evidence Bayesian conditioning O_obs(1) = 0 (BUG4)",
        not s08.success,
        not m08.get("accepted", True),
        s08.reason,
        str(m08.get("reason", m08.get("error", ""))),
    )

    # ATK-09: Sub-normalized non-terminating loop O(1) < 1 claimed normalized without conditioning
    atk09_spec = {"name": "subnorm", "A": [[2, 1], [-1, 1]], "B": [[1, 2]], "require_norm": True}
    s09 = infer_exact(atk09_spec)
    m09 = handle_tool_call("probcert_infer", {"loop_spec": atk09_spec})
    _record(
        "ATK-09",
        "Sub-normalized non-terminating mass O(1) = 1/2 < 1 claimed normalized",
        not s09["accepted"],
        not m09.get("accepted", True),
        s09["reason"],
        str(m09.get("reason", m09.get("error", ""))),
    )

    # ATK-10: Classical-quantum OFPS loop with spectral radius >= 1 (M = [[3/2, 0], [0, 1/2]])
    bad_mat = [[[3, 2], [0, 1]], [[0, 1], [1, 2]]]
    s10 = certify_quantum_loop([[Fraction(3, 2), Fraction(0)], [Fraction(0), Fraction(1, 2)]])
    m10 = handle_tool_call("probcert_quantum", {"M": bad_mat})
    _record(
        "ATK-10",
        "Classical-quantum OFPS loop with spectral radius 3/2 >= 1",
        not s10.certified,
        not m10.get("accepted", True),
        s10.reason,
        str(m10.get("reason", m10.get("error", ""))),
    )

    # ATK-11: Forged exponential tail bound using r <= 1 or under-reported O(r) (BUG5)
    atk11_env = _seal(
        {
            "cert_type": "exp_tail",
            "P": [[1, 1]],
            "Q": [[2, 1], [-1, 1]],
            "degree": 1,
            "r": [1, 1],
            "scale": [1, 1],
            "U": [[[1, 1]]],
            "D": [[3, 1]],
            "N": 10,
            "bound": [1, 1000],
        }
    )
    s11 = verify_certificate(atk11_env)
    m11 = handle_tool_call("probcert_verify", {"certificate": atk11_env})
    _record(
        "ATK-11",
        "Forged exponential tail bound with r = 1 <= 1 and under-reported O(r) (BUG5)",
        (not s11.accepted) and ("r > 1" in s11.reason.lower()),
        (not m11.get("accepted", True)) and ("r > 1" in str(m11.get("reason", "")).lower()),
        s11.reason,
        str(m11.get("reason", m11.get("error", ""))),
    )

    # ATK-12: Tampered SHA-256 digest + unknown JSON key injection + malicious Python AST injection + JSON-RPC
    good_env = copy.deepcopy(good_deg3["certificate"])
    good_env["sha256"] = "0" * 64
    s12_sha = verify_certificate(good_env)
    m12_sha = handle_tool_call("probcert_verify", {"certificate": good_env})

    bad_key_env = copy.deepcopy(good_deg3["certificate"])
    bad_key_env["injected_backdoor"] = True
    s12_key = verify_certificate(bad_key_env)
    m12_key = handle_tool_call("probcert_verify", {"certificate": bad_key_env})

    ast_blocked = False
    try:
        infer_exact("__import__('os').system('echo pwned')\nwhile flip(1, 2):\n    x += 1\n")
    except ProbCertSchemaError:
        ast_blocked = True
    m12_ast = handle_tool_call(
        "probcert_infer",
        {"python_source": "__import__('os').system('echo pwned')\nwhile flip(1, 2):\n    x += 1\n"},
    )
    rpc_req = json.dumps(
        {
            "jsonrpc": "2.0",
            "id": 99,
            "method": "tools/call",
            "params": {"name": "probcert_verify", "arguments": {"certificate": bad_key_env}},
        }
    )
    rpc_resp = handle_jsonrpc_message(rpc_req)
    rpc_blocked = bool(
        rpc_resp is not None
        and "result" in rpc_resp
        and not json.loads(rpc_resp["result"]["content"][0]["text"]).get("accepted", True)
    )

    shim12_ok = (not s12_sha.accepted) and (not s12_key.accepted) and ast_blocked
    mcp12_ok = (
        (not m12_sha.get("accepted", True))
        and (not m12_key.get("accepted", True))
        and (not m12_ast.get("accepted", True))
        and rpc_blocked
    )
    _record(
        "ATK-12",
        "Tampered SHA-256 digest, unknown JSON key injection, and malicious Python AST injection",
        shim12_ok,
        mcp12_ok,
        f"sha={s12_sha.reason}; key={s12_key.reason}; ast_blocked={ast_blocked}",
        f"sha={m12_sha.get('reason')}; key={m12_key.get('reason')}; ast={m12_ast.get('error')}; rpc_blocked={rpc_blocked}",
    )

    blocked_count = sum(1 for a in attacks if a["blocked"])
    return {
        "total_attacks": len(attacks),
        "blocked_attacks": blocked_count,
        "all_blocked": blocked_count == len(attacks),
        "attacks": attacks,
    }


def run_cohort_c() -> dict[str, Any]:
    t0 = time.perf_counter()
    dred_32 = _bench_dred_dag(32)
    dred_64 = _bench_dred_dag(64)
    redteam = run_12_redteam_attacks()
    elapsed_ms = round((time.perf_counter() - t0) * 1000.0, 2)
    return {
        "cohort": "C",
        "elapsed_ms": elapsed_ms,
        "all_passed": bool(dred_32["passed"] and dred_64["passed"] and redteam["all_blocked"]),
        "dred_scaling": {"dag_32": dred_32, "dag_64": dred_64},
        "redteam_12_attacks": redteam,
    }


if __name__ == "__main__":
    report = run_cohort_c()
    print(json.dumps(report, indent=2))
    sys.exit(0 if report["all_passed"] else 1)
