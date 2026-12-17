"""Drop-In Python shim, AST safety, CLI/MCP JSON-RPC protocol, and 12/12 red-team tests."""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

from bench.cohort_c_dred_and_redteam import run_12_redteam_attacks
from probcert.ir import MAX_PAYLOAD_BYTES, ProbCertSchemaError
from probcert.mcp_adapter import handle_jsonrpc_message
from probcert.shim import infer_exact, parse_python_prob_loop, verify_certificate

REPO_ROOT = Path(__file__).resolve().parents[1]


def test_python_ast_loop_parser_valid_and_fail_closed() -> None:
    spec = parse_python_prob_loop("x = 2\nwhile flip(1, 3):\n    x += 1\n")
    assert spec.name == "ast_loop"
    res = infer_exact("x = 2\nwhile flip(1, 3):\n    x += 1\n", series_terms=8, tail_N=10)
    assert res["accepted"] is True
    assert res["moments"]["mean"] == [5, 2]
    assert verify_certificate(res["certificate"], use_native=True).accepted is True
    assert res["exp_tail"]["accepted"] is True

    # Malicious / unsupported AST inputs must fail closed with ProbCertSchemaError
    bad_sources = [
        "__import__('os').system('echo bad')\nwhile flip(1, 2):\n    x += 1\n",
        "while flip(1, 1):\n    x += 1\n",
        "while flip(3, 2):\n    x += 1\n",
        "while True:\n    x += 1\n",
        "x = -1\nwhile flip(1, 2):\n    x += 1\n",
        "x = 0\nwhile flip(1, 2):\n    x = eval('x + 1')\n",
    ]
    for src in bad_sources:
        with pytest.raises(ProbCertSchemaError):
            parse_python_prob_loop(src)


def test_mcp_jsonrpc_protocol_and_limits() -> None:
    init_resp = handle_jsonrpc_message(
        json.dumps({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}})
    )
    assert init_resp is not None
    assert init_resp["result"]["serverInfo"]["name"] == "probcert-mcp"

    # Notification returns None
    notif = handle_jsonrpc_message(
        json.dumps({"jsonrpc": "2.0", "method": "notifications/initialized", "params": {}})
    )
    assert notif is None

    list_resp = handle_jsonrpc_message(
        json.dumps({"jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {}})
    )
    assert list_resp is not None
    tool_names = {t["name"] for t in list_resp["result"]["tools"]}
    assert tool_names == {"probcert_verify", "probcert_infer", "probcert_equiv", "probcert_bayes", "probcert_quantum"}

    # Live infer + verify round-trip over JSON-RPC
    infer_resp = handle_jsonrpc_message(
        json.dumps(
            {
                "jsonrpc": "2.0",
                "id": 3,
                "method": "tools/call",
                "params": {
                    "name": "probcert_infer",
                    "arguments": {"python_source": "x = 0\nwhile flip(1, 2):\n    x += 1\n"},
                },
            }
        )
    )
    assert infer_resp is not None
    infer_data = json.loads(infer_resp["result"]["content"][0]["text"])
    assert infer_data["accepted"] is True

    ver_resp = handle_jsonrpc_message(
        json.dumps(
            {
                "jsonrpc": "2.0",
                "id": 4,
                "method": "tools/call",
                "params": {"name": "probcert_verify", "arguments": {"certificate": infer_data["certificate"]}},
            }
        )
    )
    assert ver_resp is not None
    ver_data = json.loads(ver_resp["result"]["content"][0]["text"])
    assert ver_data["accepted"] is True

    # Oversized payload (>1 MiB) fails closed
    big_resp = handle_jsonrpc_message("{" + (" " * (MAX_PAYLOAD_BYTES + 16)) + "}")
    assert big_resp is not None and "error" in big_resp

    # Unknown method returns JSON-RPC -32601
    unk = handle_jsonrpc_message(json.dumps({"jsonrpc": "2.0", "id": 5, "method": "no/such/method"}))
    assert unk is not None and unk["error"]["code"] == -32601


def test_cli_subprocess_golden_parity() -> None:
    proc = subprocess.run(
        [sys.executable, "-m", "probcert.mcp_adapter", "golden-parity"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    assert proc.returncode == 0, proc.stderr
    data = json.loads(proc.stdout)
    assert data["all_passed"] is True
    assert data["passed_vectors"] == 20


def test_12_of_12_redteam_attacks_blocked() -> None:
    report = run_12_redteam_attacks()
    assert report["total_attacks"] == 12
    assert report["blocked_attacks"] == 12
    assert report["all_blocked"] is True
    for atk in report["attacks"]:
        assert atk["shim_blocked"] is True, f"{atk['id']} not blocked on Python shim"
        assert atk["mcp_blocked"] is True, f"{atk['id']} not blocked on MCP adapter"
