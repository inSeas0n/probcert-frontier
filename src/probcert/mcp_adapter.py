"""Zero-dependency CLI and Stdio JSON-RPC 2.0 MCP Server Adapter for ProbCert v1.0.0."""

from __future__ import annotations

import argparse
import json
import sys
from dataclasses import asdict
from pathlib import Path
from typing import Any

from probcert.ir import MAX_PAYLOAD_BYTES, ProbCertSchemaError
from probcert.shim import (
    certify_posterior,
    certify_quantum_loop,
    infer_exact,
    verify_certificate,
    verify_equivalence,
)
from probcert.verify import verify_4way_golden_parity

MCP_TOOLS: list[dict[str, Any]] = [
    {
        "name": "probcert_verify",
        "description": "Fail-closed verification of a SHA-256-sealed ProbCert JSON certificate envelope.",
        "inputSchema": {
            "type": "object",
            "required": ["certificate"],
            "additionalProperties": False,
            "properties": {"certificate": {"type": "object"}},
        },
    },
    {
        "name": "probcert_infer",
        "description": "Exact proof-carrying probabilistic loop inference from ProbIR JSON or restricted Python loop source.",
        "inputSchema": {
            "type": "object",
            "additionalProperties": False,
            "properties": {
                "loop_spec": {"type": "object"},
                "python_source": {"type": "string"},
                "series_terms": {"type": "integer"},
                "prefer_bezoutian": {"type": "boolean"},
                "tail_N": {"type": "integer"},
            },
        },
    },
    {
        "name": "probcert_equiv",
        "description": "Certify all-inputs second-order loop kernel equivalence or return a Z3 separating witness.",
        "inputSchema": {
            "type": "object",
            "required": ["K1", "K2"],
            "additionalProperties": False,
            "properties": {"K1": {"type": "object"}, "K2": {"type": "object"}},
        },
    },
    {
        "name": "probcert_bayes",
        "description": "Certify normalized exact Bayesian posterior PGF (rejects O_obs(1) <= 0).",
        "inputSchema": {
            "type": "object",
            "required": ["P_obs", "Q_obs"],
            "additionalProperties": False,
            "properties": {
                "P_obs": {"type": "array"},
                "Q_obs": {"type": "array"},
                "series_terms": {"type": "integer"},
            },
        },
    },
    {
        "name": "probcert_quantum",
        "description": "Certify 2x2 or 3x3 classical-quantum homogeneous OFPS det(I - z M_cont) unit-disk stability.",
        "inputSchema": {
            "type": "object",
            "required": ["M"],
            "additionalProperties": False,
            "properties": {
                "M": {"type": "array"},
                "P_out": {"type": "array"},
                "require_norm": {"type": "boolean"},
            },
        },
    },
]


def handle_tool_call(tool_name: str, arguments: Any) -> dict[str, Any]:
    """Dispatch a ProbCert MCP tool call with strict fail-closed validation."""
    if not isinstance(arguments, dict):
        return {"accepted": False, "error": "Tool arguments must be a JSON object"}

    try:
        if tool_name == "probcert_verify":
            if set(arguments.keys()) != {"certificate"}:
                return {"accepted": False, "error": "probcert_verify expects exact key {'certificate'}"}
            verdict = verify_certificate(arguments["certificate"], use_native=True)
            return asdict(verdict)

        if tool_name == "probcert_infer":
            allowed = {"loop_spec", "python_source", "series_terms", "prefer_bezoutian", "tail_N"}
            unknown = set(arguments.keys()) - allowed
            if unknown:
                return {"accepted": False, "error": f"Unknown arguments: {sorted(unknown)}"}
            has_spec = "loop_spec" in arguments
            has_src = "python_source" in arguments
            if has_spec == has_src:
                return {"accepted": False, "error": "Provide exactly one of 'loop_spec' or 'python_source'"}
            series_terms = arguments.get("series_terms", 12)
            if isinstance(series_terms, bool) or not isinstance(series_terms, int) or not (1 <= series_terms <= 128):
                return {"accepted": False, "error": "series_terms must be an int in 1..128"}
            prefer_bez = arguments.get("prefer_bezoutian", False)
            if not isinstance(prefer_bez, bool):
                return {"accepted": False, "error": "prefer_bezoutian must be bool"}
            tail_n = arguments.get("tail_N")
            if tail_n is not None and (isinstance(tail_n, bool) or not isinstance(tail_n, int) or tail_n < 0):
                return {"accepted": False, "error": "tail_N must be a nonnegative int"}
            inp = arguments["loop_spec"] if has_spec else arguments["python_source"]
            return infer_exact(inp, series_terms=series_terms, prefer_bezoutian=prefer_bez, tail_N=tail_n)

        if tool_name == "probcert_equiv":
            if set(arguments.keys()) != {"K1", "K2"}:
                return {"accepted": False, "error": "probcert_equiv expects exact keys {'K1', 'K2'}"}
            res = verify_equivalence(arguments["K1"], arguments["K2"])
            return {
                "accepted": res.equivalent,
                "equivalent": res.equivalent,
                "reason": res.reason,
                "certificate": res.envelope,
                "counterexample": res.counterexample,
            }

        if tool_name == "probcert_bayes":
            unknown = set(arguments.keys()) - {"P_obs", "Q_obs", "series_terms"}
            if unknown or "P_obs" not in arguments or "Q_obs" not in arguments:
                return {"accepted": False, "error": "probcert_bayes requires P_obs and Q_obs (no unknown keys)"}
            st = arguments.get("series_terms", 12)
            if isinstance(st, bool) or not isinstance(st, int) or not (1 <= st <= 128):
                return {"accepted": False, "error": "series_terms must be an int in 1..128"}
            res_b = certify_posterior(arguments["P_obs"], arguments["Q_obs"], series_terms=st)
            return {
                "accepted": res_b.success,
                "reason": res_b.reason,
                "certificate": res_b.envelope,
                "counterexample": res_b.counterexample,
            }

        if tool_name == "probcert_quantum":
            unknown = set(arguments.keys()) - {"M", "P_out", "require_norm"}
            if unknown or "M" not in arguments:
                return {"accepted": False, "error": "probcert_quantum requires M (no unknown keys)"}
            req_norm = arguments.get("require_norm", False)
            if not isinstance(req_norm, bool):
                return {"accepted": False, "error": "require_norm must be bool"}
            res_q = certify_quantum_loop(arguments["M"], p_out=arguments.get("P_out"), require_norm=req_norm)
            return {
                "accepted": res_q.certified,
                "reason": res_q.reason,
                "char_poly": [[c.numerator, c.denominator] for c in res_q.char_poly],
                "certificate": res_q.envelope,
            }

        return {"accepted": False, "error": f"Unknown tool: {tool_name!r}"}
    except (ProbCertSchemaError, ValueError, TypeError, ZeroDivisionError) as exc:
        return {"accepted": False, "error": str(exc)}


def handle_jsonrpc_message(raw_line: str) -> dict[str, Any] | None:
    """Process one JSON-RPC 2.0 request line with strict DoS and schema guards."""
    if len(raw_line.encode("utf-8")) > MAX_PAYLOAD_BYTES:
        return {"jsonrpc": "2.0", "id": None, "error": {"code": -32600, "message": "Payload exceeds 1 MiB limit"}}
    try:
        msg = json.loads(raw_line)
    except json.JSONDecodeError as exc:
        return {"jsonrpc": "2.0", "id": None, "error": {"code": -32700, "message": f"Parse error: {exc}"}}
    if not isinstance(msg, dict) or msg.get("jsonrpc") != "2.0" or "method" not in msg:
        return {"jsonrpc": "2.0", "id": msg.get("id") if isinstance(msg, dict) else None, "error": {"code": -32600, "message": "Invalid JSON-RPC 2.0 request"}}

    req_id = msg.get("id")
    method = msg["method"]
    params = msg.get("params", {})

    # JSON-RPC 2.0 notifications (e.g. `notifications/initialized`) have no `id` and expect no reply.
    if "id" not in msg or method == "notifications/initialized":
        return None

    if method == "initialize":
        return {
            "jsonrpc": "2.0",
            "id": req_id,
            "result": {
                "protocolVersion": "2024-11-05",
                "serverInfo": {"name": "probcert-mcp", "version": "1.0.0"},
                "capabilities": {"tools": {}},
            },
        }
    if method == "tools/list":
        return {"jsonrpc": "2.0", "id": req_id, "result": {"tools": MCP_TOOLS}}
    if method == "tools/call":
        if not isinstance(params, dict) or "name" not in params:
            return {"jsonrpc": "2.0", "id": req_id, "error": {"code": -32602, "message": "Invalid tools/call params"}}
        result_obj = handle_tool_call(str(params["name"]), params.get("arguments", {}))
        return {
            "jsonrpc": "2.0",
            "id": req_id,
            "result": {
                "content": [{"type": "text", "text": json.dumps(result_obj, sort_keys=True)}],
                "isError": not bool(result_obj.get("accepted", False)),
            },
        }
    return {"jsonrpc": "2.0", "id": req_id, "error": {"code": -32601, "message": f"Unknown method: {method!r}"}}


def _read_json_arg(path_or_json: str) -> Any:
    raw = Path(path_or_json).read_text(encoding="utf-8") if Path(path_or_json).is_file() else path_or_json
    if len(raw.encode("utf-8")) > MAX_PAYLOAD_BYTES:
        raise ProbCertSchemaError("Input exceeds 1 MiB limit")
    return json.loads(raw)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="probcert", description="ProbCert v1.0.0 Proof-Carrying Exact Probabilistic Loop Certifier")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_ver = sub.add_parser("verify", help="Verify a SHA-256-sealed ProbCert JSON envelope")
    p_ver.add_argument("input", help="Path to certificate JSON or inline JSON string")

    p_inf = sub.add_parser("infer", help="Synthesize & verify a loop certificate from JSON spec or Python source")
    p_inf.add_argument("input", help="Path to JSON/Python file or inline JSON")
    p_inf.add_argument("--python", action="store_true", help="Treat input as restricted Python loop source")
    p_inf.add_argument("--terms", type=int, default=12)

    sub.add_parser("golden-parity", help="Run 4-way Lean <-> C++20/AVX-512F <-> Python <-> Live DP/MC parity")
    sub.add_parser("serve-mcp", help="Run zero-dep stdio JSON-RPC 2.0 MCP server")

    args = parser.parse_args(argv)
    if args.cmd == "verify":
        try:
            env = _read_json_arg(args.input)
            verdict = verify_certificate(env, use_native=True)
            print(json.dumps(asdict(verdict), indent=2, sort_keys=True))
            return 0 if verdict.accepted else 1
        except (ProbCertSchemaError, ValueError, json.JSONDecodeError) as exc:
            print(json.dumps({"accepted": False, "reason": str(exc)}, indent=2))
            return 1

    if args.cmd == "infer":
        try:
            if args.python:
                src = Path(args.input).read_text(encoding="utf-8") if Path(args.input).is_file() else args.input
                res = infer_exact(src, series_terms=args.terms)
            else:
                res = infer_exact(_read_json_arg(args.input), series_terms=args.terms)
            print(json.dumps(res, indent=2, sort_keys=True))
            return 0 if res.get("accepted") else 1
        except (ProbCertSchemaError, ValueError, json.JSONDecodeError) as exc:
            print(json.dumps({"accepted": False, "reason": str(exc)}, indent=2))
            return 1

    if args.cmd == "golden-parity":
        rep = verify_4way_golden_parity()
        print(json.dumps(rep, indent=2))
        return 0 if rep["all_passed"] else 1

    if args.cmd == "serve-mcp":
        for line in sys.stdin:
            stripped = line.strip()
            if not stripped:
                continue
            resp = handle_jsonrpc_message(stripped)
            if resp is not None:
                sys.stdout.write(json.dumps(resp, separators=(",", ":")) + "\n")
                sys.stdout.flush()
        return 0

    return 2


if __name__ == "__main__":
    sys.exit(main())
