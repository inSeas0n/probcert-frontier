"""Drop-In User API & safe `ast.parse`-only Python probabilistic loop frontend."""

from __future__ import annotations

import ast
from collections.abc import Sequence
from fractions import Fraction
from typing import Any

from probcert.checker import CheckVerdict, verify_envelope
from probcert.ir import (
    KernelSpec,
    LoopSpec,
    ProbCertSchemaError,
    check_exact_keys,
    parse_biv_poly,
    parse_rat_poly,
    parse_strict_bool,
)
from probcert.kernel_equiv import KernelEquivResult, certify_kernel_equivalence
from probcert.poly import to_frac
from probcert.quantum_ofps import QuantumOFPSResult, certify_quantum_ofps
from probcert.synthesizer import (
    SynthesisResult,
    synthesize_bayes_posterior,
    synthesize_exp_tail,
    synthesize_fixed_point,
)


def _ast_const_int(node: ast.AST) -> int:
    if isinstance(node, ast.Constant) and isinstance(node.value, int) and not isinstance(node.value, bool):
        return node.value
    if (
        isinstance(node, ast.UnaryOp)
        and isinstance(node.op, ast.USub)
        and isinstance(node.operand, ast.Constant)
        and isinstance(node.operand.value, int)
        and not isinstance(node.operand.value, bool)
    ):
        return -node.operand.value
    raise ProbCertSchemaError("Only exact integer literals are allowed in probabilistic loop AST")


def parse_python_prob_loop(source: str, name: str = "ast_loop") -> LoopSpec:
    """Safely parse a restricted Python probabilistic `while flip(num, den):` loop via `ast.parse`.

    Zero `eval`/`exec`. Fails closed on any unsupported AST construct, side effect,
    or invalid probability outside (0, 1).

    Supported canonical loop idioms:
      ```python
      x = 0            # optional initial shift >= 0
      while flip(1, 2):
          x = x + 1    # or x += step (positive integer step)
      ```
    Multiple sequential `while flip(num, den): x += step` loops are composed by exact
    PGF multiplication!
    """
    try:
        tree = ast.parse(source, mode="exec")
    except SyntaxError as exc:
        raise ProbCertSchemaError(f"Invalid Python loop syntax: {exc}") from exc

    if not tree.body:
        raise ProbCertSchemaError("Empty loop source")

    var_name: str | None = None
    init_shift = 0
    loops: list[tuple[Fraction, int]] = []

    for stmt in tree.body:
        if isinstance(stmt, ast.Assign):
            if len(stmt.targets) != 1 or not isinstance(stmt.targets[0], ast.Name):
                raise ProbCertSchemaError("Only simple variable initialization `x = <int>` is supported")
            vname = stmt.targets[0].id
            val = _ast_const_int(stmt.value)
            if val < 0:
                raise ProbCertSchemaError("Initial counter value must be nonnegative")
            if var_name is not None and var_name != vname:
                raise ProbCertSchemaError(f"Multiple loop variables not supported: {var_name!r} vs {vname!r}")
            var_name = vname
            init_shift = val
        elif isinstance(stmt, ast.While):
            if stmt.orelse:
                raise ProbCertSchemaError("while-else is not supported")
            test = stmt.test
            if (
                not isinstance(test, ast.Call)
                or not isinstance(test.func, ast.Name)
                or test.func.id != "flip"
                or len(test.args) != 2
                or test.keywords
            ):
                raise ProbCertSchemaError("Loop guard must be `flip(num, den)` with two integer arguments")
            num = _ast_const_int(test.args[0])
            den = _ast_const_int(test.args[1])
            if den <= 0 or num <= 0 or num >= den:
                raise ProbCertSchemaError(f"flip probability {num}/{den} must lie strictly in (0, 1)")
            p_cont = Fraction(num, den)
            if len(stmt.body) != 1:
                raise ProbCertSchemaError("Loop body must contain a single counter increment statement")
            body_stmt = stmt.body[0]
            step = 0
            if isinstance(body_stmt, ast.AugAssign) and isinstance(body_stmt.op, ast.Add):
                if not isinstance(body_stmt.target, ast.Name):
                    raise ProbCertSchemaError("Loop increment target must be a variable")
                tname = body_stmt.target.id
                step = _ast_const_int(body_stmt.value)
            elif (
                isinstance(body_stmt, ast.Assign)
                and len(body_stmt.targets) == 1
                and isinstance(body_stmt.targets[0], ast.Name)
                and isinstance(body_stmt.value, ast.BinOp)
                and isinstance(body_stmt.value.op, ast.Add)
                and isinstance(body_stmt.value.left, ast.Name)
                and body_stmt.value.left.id == body_stmt.targets[0].id
            ):
                tname = body_stmt.targets[0].id
                step = _ast_const_int(body_stmt.value.right)
            else:
                raise ProbCertSchemaError("Loop body must be `x = x + k` or `x += k` with constant integer k >= 1")
            if step <= 0 or step > 16:
                raise ProbCertSchemaError(f"Loop step must be in 1..16, got {step}")
            if var_name is None:
                var_name = tname
            elif var_name != tname:
                raise ProbCertSchemaError(f"Inconsistent loop counter {tname!r} != {var_name!r}")
            loops.append((p_cont, step))
        else:
            raise ProbCertSchemaError(f"Unsupported AST statement: {type(stmt).__name__}")

    if not loops:
        raise ProbCertSchemaError("Source must contain at least one `while flip(num, den):` loop")

    # Build exact composed Bellman equation A(z) H(z) = B(z)
    # Each loop contributes factor (1 - p) / (1 - p z^step); initial shift contributes z^init_shift.
    from probcert.poly import poly_mul

    A: list[Fraction] = [Fraction(1)]
    B: list[Fraction] = [Fraction(0)] * init_shift + [Fraction(1)]
    for p_cont, step in loops:
        factor_A = [Fraction(1)] + [Fraction(0)] * (step - 1) + [-p_cont]
        factor_B = [Fraction(1) - p_cont]
        A = poly_mul(A, factor_A)
        B = poly_mul(B, factor_B)

    op_model: dict[str, Any] = {}
    if len(loops) == 1 and loops[0][1] == 1:
        op_model = {"kind": "geometric", "p_continue": loops[0][0], "shift": init_shift}
    elif init_shift == 0 and all(p == loops[0][0] and s == 1 for p, s in loops):
        op_model = {"kind": "negbin", "p_continue": loops[0][0], "r_phases": len(loops)}

    return LoopSpec(
        name=name,
        A=A,
        B=B,
        require_norm=True,
        signed=False,
        description="Parsed from restricted Python probabilistic loop AST",
        operational_model=op_model,
    )


def infer_exact(
    loop_input: LoopSpec | dict[str, Any] | str,
    series_terms: int = 12,
    prefer_bezoutian: bool = False,
    tail_N: int | None = None,
) -> dict[str, Any]:
    """Drop-in exact proof-carrying inference from LoopSpec, strict JSON dict, or Python loop source."""
    if isinstance(loop_input, str):
        spec = parse_python_prob_loop(loop_input)
    elif isinstance(loop_input, LoopSpec):
        spec = loop_input
    elif isinstance(loop_input, dict):
        check_exact_keys(
            loop_input,
            {"A", "B"},
            optional={"name", "require_norm", "signed", "description"},
            ctx="loop_spec",
        )
        spec = LoopSpec(
            name=str(loop_input.get("name", "json_loop")),
            A=parse_rat_poly(loop_input["A"], "A"),
            B=parse_rat_poly(loop_input["B"], "B"),
            require_norm=parse_strict_bool(loop_input.get("require_norm", True), "require_norm"),
            signed=parse_strict_bool(loop_input.get("signed", False), "signed"),
            description=str(loop_input.get("description", "")),
        )
    else:
        raise ProbCertSchemaError(f"Unsupported loop_input type: {type(loop_input).__name__}")

    res: SynthesisResult = synthesize_fixed_point(
        spec,
        series_terms=series_terms,
        prefer_bezoutian=prefer_bezoutian,
    )
    out: dict[str, Any] = {
        "accepted": res.success,
        "reason": res.reason,
        "name": spec.name,
        "certificate": res.envelope,
        "counterexample": res.counterexample,
    }
    if res.success and res.P is not None and res.Q is not None and res.series is not None and res.moments is not None:
        out["P"] = [[c.numerator, c.denominator] for c in res.P]
        out["Q"] = [[c.numerator, c.denominator] for c in res.Q]
        out["series"] = [[c.numerator, c.denominator] for c in res.series]
        out["moments"] = {k: [v.numerator, v.denominator] for k, v in res.moments.items()}
        if tail_N is not None:
            tail_res = synthesize_exp_tail(res.P, res.Q, N=tail_N)
            out["exp_tail"] = {
                "accepted": tail_res.success,
                "reason": tail_res.reason,
                "certificate": tail_res.envelope,
            }
    return out


def verify_equivalence(k1: KernelSpec | dict[str, Any], k2: KernelSpec | dict[str, Any]) -> KernelEquivResult:
    """Verify all-inputs second-order loop kernel equivalence or return a separating (u, z) witness."""
    def _coerce(k: KernelSpec | dict[str, Any], default_name: str) -> KernelSpec:
        if isinstance(k, KernelSpec):
            return k
        if isinstance(k, dict):
            check_exact_keys(k, {"num", "den"}, optional={"name"}, ctx=default_name)
            return KernelSpec(
                name=str(k.get("name", default_name)),
                num=parse_biv_poly(k["num"], f"{default_name}.num"),
                den=parse_biv_poly(k["den"], f"{default_name}.den"),
            )
        raise ProbCertSchemaError(f"{default_name} must be KernelSpec or dict")

    return certify_kernel_equivalence(_coerce(k1, "K1"), _coerce(k2, "K2"))


def certify_posterior(
    p_obs: Sequence[Any],
    q_obs: Sequence[Any],
    series_terms: int = 12,
) -> SynthesisResult:
    """Certify an exact normalized Bayesian posterior PGF (fail-closed if O_obs(1) <= 0)."""
    return synthesize_bayes_posterior(
        [to_frac(v) for v in p_obs],
        [to_frac(v) for v in q_obs],
        series_terms=series_terms,
    )


def certify_quantum_loop(
    matrix_M: Sequence[Sequence[Any]],
    p_out: Sequence[Any] | None = None,
    require_norm: bool = False,
    series_terms: int = 10,
) -> QuantumOFPSResult:
    """Certify classical-quantum homogeneous OFPS `det(I - z M_cont)` unit-disk stability."""
    mat = [[to_frac(v) for v in row] for row in matrix_M]
    po = [to_frac(v) for v in p_out] if p_out is not None else None
    return certify_quantum_ofps(mat, P_out=po, require_norm=require_norm, series_terms=series_terms)


def verify_certificate(cert_envelope: Any, use_native: bool = True) -> CheckVerdict:
    """Fail-closed entry point to verify any SHA-256-sealed ProbCert JSON envelope."""
    return verify_envelope(cert_envelope, use_native=use_native)
