"""Self-contained ProbIR specifications and strict fail-closed certificate envelopes."""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any

from probcert.poly import (
    BivPoly,
    RatPoly,
    canonical_sha256,
    frac_to_pair,
    to_frac,
)

ENVELOPE_SCHEMA_VERSION = "probcert-cert-v1"
MAX_PAYLOAD_BYTES = 1_048_576  # 1 MiB DoS cap
MAX_POLY_LEN = 256
MAX_MATRIX_DIM = 32


class ProbCertSchemaError(ValueError):
    """Raised when an untrusted input or certificate violates strict fail-closed schema rules."""


def parse_rat_poly(raw: Any, field_name: str = "poly") -> RatPoly:
    if not isinstance(raw, list):
        raise ProbCertSchemaError(f"{field_name} must be a list of exact rationals")
    if len(raw) > MAX_POLY_LEN:
        raise ProbCertSchemaError(f"{field_name} exceeds maximum length {MAX_POLY_LEN}")
    try:
        return [to_frac(item) for item in raw]
    except ValueError as exc:
        raise ProbCertSchemaError(f"Invalid rational in {field_name}: {exc}") from exc


def parse_biv_poly(raw: Any, field_name: str = "biv_poly") -> BivPoly:
    if not isinstance(raw, list):
        raise ProbCertSchemaError(f"{field_name} must be a list of z-polynomials")
    if len(raw) > MAX_POLY_LEN:
        raise ProbCertSchemaError(f"{field_name} exceeds maximum u-degree {MAX_POLY_LEN}")
    return [parse_rat_poly(row, f"{field_name}[{i}]") for i, row in enumerate(raw)]


def parse_rat_matrix(raw: Any, rows: int, cols: int, field_name: str = "matrix") -> list[list[Fraction]]:
    if not isinstance(raw, list) or len(raw) != rows:
        raise ProbCertSchemaError(f"{field_name} must have {rows} rows")
    out: list[list[Fraction]] = []
    for i, row in enumerate(raw):
        if not isinstance(row, list) or len(row) != cols:
            raise ProbCertSchemaError(f"{field_name}[{i}] must have {cols} columns")
        try:
            out.append([to_frac(v) for v in row])
        except ValueError as exc:
            raise ProbCertSchemaError(f"Invalid rational in {field_name}[{i}]: {exc}") from exc
    return out


def parse_strict_int(raw: Any, field_name: str) -> int:
    if isinstance(raw, bool) or not isinstance(raw, int):
        raise ProbCertSchemaError(f"{field_name} must be an integer, got {type(raw).__name__}")
    return raw


def parse_strict_bool(raw: Any, field_name: str) -> bool:
    if not isinstance(raw, bool):
        raise ProbCertSchemaError(f"{field_name} must be a boolean, got {type(raw).__name__}")
    return raw


def check_exact_keys(obj: Any, required: set[str], optional: set[str] | None = None, ctx: str = "object") -> None:
    if not isinstance(obj, dict):
        raise ProbCertSchemaError(f"{ctx} must be a JSON object")
    allowed = required | (optional or set())
    keys = set(obj.keys())
    unknown = keys - allowed
    if unknown:
        raise ProbCertSchemaError(f"Unknown key(s) in {ctx}: {sorted(unknown)}")
    missing = required - keys
    if missing:
        raise ProbCertSchemaError(f"Missing required key(s) in {ctx}: {sorted(missing)}")


def poly_to_json(p: RatPoly) -> list[list[int]]:
    return [frac_to_pair(c) for c in p]


def biv_to_json(b: BivPoly) -> list[list[list[int]]]:
    return [poly_to_json(row) for row in b]


def mat_to_json(m: list[list[Fraction]]) -> list[list[list[int]]]:
    return [[frac_to_pair(v) for v in row] for row in m]


@dataclass(frozen=True)
class LoopSpec:
    """ProbIR specification for a rational Bellman fixed-point loop `A(z) H(z) = B(z)`."""

    name: str
    A: RatPoly
    B: RatPoly
    require_norm: bool = True
    signed: bool = False
    description: str = ""
    operational_model: dict[str, Any] = field(default_factory=dict)


@dataclass(frozen=True)
class KernelSpec:
    """ProbIR specification for a second-order rational loop kernel `K(u, z) = num(u, z) / den(u, z)`."""

    name: str
    num: BivPoly
    den: BivPoly


def wrap_envelope(payload: dict[str, Any], metadata: dict[str, Any] | None = None) -> dict[str, Any]:
    """Wrap a certificate payload in a canonical SHA-256 sealed envelope."""
    digest = canonical_sha256(payload)
    env: dict[str, Any] = {
        "schema_version": ENVELOPE_SCHEMA_VERSION,
        "payload": payload,
        "sha256": digest,
    }
    if metadata is not None:
        env["metadata"] = metadata
    return env
