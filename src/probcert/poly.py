"""Exact rational polynomial, bivariate polynomial, Jury, Bezoutian, and moment engine."""

from __future__ import annotations

import hashlib
import json
import math
from collections.abc import Sequence
from fractions import Fraction
from typing import Any

RatPoly = list[Fraction]
BivPoly = list[RatPoly]


def to_frac(val: Any) -> Fraction:
    """Strictly convert an exact rational representation to Fraction (rejects float/bool)."""
    if isinstance(val, bool):
        raise ValueError("Boolean is not a valid exact rational")
    if isinstance(val, Fraction):
        return val
    if isinstance(val, int):
        return Fraction(val, 1)
    if isinstance(val, (list, tuple)) and len(val) == 2:
        n, d = val
        if isinstance(n, bool) or isinstance(d, bool) or not isinstance(n, int) or not isinstance(d, int):
            raise ValueError(f"Rational pair must be [int, int], got {val!r}")
        if d <= 0:
            raise ValueError(f"Rational denominator must be strictly positive, got {d}")
        return Fraction(n, d)
    if isinstance(val, str):
        if "." in val or "e" in val.lower() or "nan" in val.lower() or "inf" in val.lower():
            raise ValueError(f"Floating-point string rejected in exact rational mode: {val!r}")
        return Fraction(val)
    raise ValueError(f"Unsupported exact rational value: {val!r}")


def frac_to_pair(val: Fraction) -> list[int]:
    return [val.numerator, val.denominator]


def poly_trim(p: Sequence[Fraction]) -> RatPoly:
    out = [Fraction(c) for c in p]
    while out and out[-1] == 0:
        out.pop()
    return out


def poly_degree(p: Sequence[Fraction]) -> int:
    t = poly_trim(p)
    return len(t) - 1 if t else -1


def poly_eval(p: Sequence[Fraction], z: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * z + c
    return acc


def poly_add(p: Sequence[Fraction], q: Sequence[Fraction]) -> RatPoly:
    n = max(len(p), len(q))
    out: RatPoly = []
    for i in range(n):
        a = p[i] if i < len(p) else Fraction(0)
        b = q[i] if i < len(q) else Fraction(0)
        out.append(a + b)
    return poly_trim(out)


def poly_sub(p: Sequence[Fraction], q: Sequence[Fraction]) -> RatPoly:
    n = max(len(p), len(q))
    out: RatPoly = []
    for i in range(n):
        a = p[i] if i < len(p) else Fraction(0)
        b = q[i] if i < len(q) else Fraction(0)
        out.append(a - b)
    return poly_trim(out)


def poly_scale(s: Fraction, p: Sequence[Fraction]) -> RatPoly:
    if s == 0:
        return []
    return poly_trim([s * c for c in p])


def poly_mul(p: Sequence[Fraction], q: Sequence[Fraction]) -> RatPoly:
    if not p or not q:
        return []
    out = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            out[i + j] += a * b
    return poly_trim(out)


def poly_eq(p: Sequence[Fraction], q: Sequence[Fraction]) -> bool:
    return poly_trim(p) == poly_trim(q)


def poly_divmod(a: Sequence[Fraction], b: Sequence[Fraction]) -> tuple[RatPoly, RatPoly]:
    rem = poly_trim(a)
    div = poly_trim(b)
    if not div:
        raise ZeroDivisionError("Polynomial division by zero")
    deg_d = len(div) - 1
    lc_d = div[-1]
    if len(rem) < len(div):
        return [], rem
    quot = [Fraction(0)] * (len(rem) - len(div) + 1)
    while len(rem) >= len(div):
        deg_r = len(rem) - 1
        shift = deg_r - deg_d
        coef = rem[-1] / lc_d
        quot[shift] = coef
        for i in range(len(div)):
            rem[shift + i] -= coef * div[i]
        rem = poly_trim(rem)
    return poly_trim(quot), rem


def poly_gcd(a: Sequence[Fraction], b: Sequence[Fraction]) -> RatPoly:
    x = poly_trim(a)
    y = poly_trim(b)
    while y:
        _, r = poly_divmod(x, y)
        x, y = y, r
    if not x:
        return []
    lc = x[-1]
    return [c / lc for c in x]


def poly_deriv(p: Sequence[Fraction]) -> RatPoly:
    if len(p) <= 1:
        return []
    return poly_trim([Fraction(k) * p[k] for k in range(1, len(p))])


def clear_poly_denominators(p: Sequence[Fraction]) -> tuple[list[int], int]:
    """Scale rational polynomial by LCM of denominators -> (int_coeffs, lcm_scale)."""
    if not p:
        return [0], 1
    lcm_d = 1
    for c in p:
        lcm_d = math.lcm(lcm_d, c.denominator)
    ints = [int(c * lcm_d) for c in p]
    return ints, lcm_d


def poly_primitive_int(p: Sequence[Fraction]) -> RatPoly:
    """Scale a nonzero rational polynomial to coprime integer coefficients with positive constant/leading term."""
    t = poly_trim(p)
    if not t:
        return []
    ints, _ = clear_poly_denominators(t)
    g = 0
    for v in ints:
        g = math.gcd(g, abs(v))
    if g > 1:
        ints = [v // g for v in ints]
    # Prefer positive constant term when nonzero (matches Jury convention Q(0) > 0)
    if ints[0] < 0 or (ints[0] == 0 and ints[-1] < 0):
        ints = [-v for v in ints]
    return [Fraction(v, 1) for v in ints]


def series_unroll(p: Sequence[Fraction], q: Sequence[Fraction], n: int) -> list[Fraction]:
    """Exact power series coefficients [c_0, ..., c_{n-1}] of P(z) / Q(z)."""
    if n < 0:
        raise ValueError("Series length must be nonnegative")
    if not q or q[0] == 0:
        raise ZeroDivisionError("Denominator constant term Q(0) is zero")
    q0 = q[0]
    out: list[Fraction] = []
    for k in range(n):
        acc = p[k] if k < len(p) else Fraction(0)
        max_j = min(k, len(q) - 1)
        for j in range(1, max_j + 1):
            acc -= q[j] * out[k - j]
        out.append(acc / q0)
    return out


def exact_moments(p: Sequence[Fraction], q: Sequence[Fraction]) -> dict[str, Fraction]:
    """Compute exact O(1), E[X] = O'(1), E[X(X-1)] = O''(1), and Var[X] via quotient rule."""
    p1 = poly_eval(p, Fraction(1))
    q1 = poly_eval(q, Fraction(1))
    if q1 == 0:
        raise ZeroDivisionError("Denominator vanishes at z = 1")
    dp = poly_deriv(p)
    dq = poly_deriv(q)
    d2p = poly_deriv(dp)
    d2q = poly_deriv(dq)
    dp1 = poly_eval(dp, Fraction(1))
    dq1 = poly_eval(dq, Fraction(1))
    d2p1 = poly_eval(d2p, Fraction(1))
    d2q1 = poly_eval(d2q, Fraction(1))
    o1 = p1 / q1
    m1 = (dp1 * q1 - p1 * dq1) / (q1 * q1)
    m2 = ((d2p1 * q1 - p1 * d2q1) * q1 - 2 * dq1 * (dp1 * q1 - p1 * dq1)) / (q1 * q1 * q1)
    var = m2 + m1 - m1 * m1
    return {
        "mass": o1,
        "mean": m1,
        "second_factorial": m2,
        "variance": var,
    }


def check_jury_deg1(a0: Fraction, a1: Fraction) -> bool:
    return a0 > 0 and -a0 < a1 < a0


def check_jury_deg2(a0: Fraction, a1: Fraction, a2: Fraction) -> bool:
    return a0 > 0 and -a0 < a2 < a0 and (a0 + a1 + a2 > 0) and (a0 - a1 + a2 > 0)


def dilated_coeffs(p: Sequence[Fraction], d: int, r: Fraction, scale: Fraction) -> list[Fraction]:
    """Compute c_k = scale * p_k * r^k for k = 0..d."""
    out: list[Fraction] = []
    r_pow = Fraction(1)
    for k in range(d + 1):
        pk = p[k] if k < len(p) else Fraction(0)
        out.append(scale * pk * r_pow)
        r_pow *= r
    return out


def bezoutian_matrix(c: Sequence[Fraction], d: int) -> list[list[Fraction]]:
    """Construct the exact d x d symmetric Schur-Cohn-Bezoutian matrix H_c."""
    H = [[Fraction(0) for _ in range(d)] for _ in range(d)]
    for i in range(d):
        for j in range(d):
            s = Fraction(0)
            for k in range(min(i, j) + 1):
                s += c[i - k] * c[j - k] - c[d - i + k] * c[d - j + k]
            H[i][j] = s
    return H


def backward_cholesky_udut(H: Sequence[Sequence[Fraction]]) -> tuple[list[list[Fraction]], list[Fraction]] | None:
    """Exact rational backward Cholesky factorization H = U diag(D) U^T with unit upper-triangular U.

    Returns (U, D) iff H is strictly positive definite (all D_k > 0), else None.
    """
    d = len(H)
    if d == 0:
        return None
    U = [[Fraction(1 if i == j else 0) for j in range(d)] for i in range(d)]
    D = [Fraction(0)] * d
    for m in range(d - 1, -1, -1):
        diag = H[m][m] - sum(U[m][k] * D[k] * U[m][k] for k in range(m + 1, d))
        if diag <= 0:
            return None
        D[m] = diag
        for i in range(m):
            num = H[i][m] - sum(U[i][k] * D[k] * U[m][k] for k in range(m + 1, d))
            U[i][m] = num / diag
    return U, D


def verify_bezoutian_udut(
    p: Sequence[Fraction],
    d: int,
    r: Fraction,
    scale: Fraction,
    U: Sequence[Sequence[Fraction]],
    D: Sequence[Fraction],
) -> bool:
    """Exact mirror of Lean's `checkDilatedBezoutian`."""
    if d <= 0 or len(p) > d + 1 or r <= 1 or scale <= 0:
        return False
    if len(D) < d or len(U) < d:
        return False
    for k in range(d):
        if D[k] <= 0:
            return False
    for i in range(d):
        if len(U[i]) < d:
            return False
        if U[i][i] != 1:
            return False
        for j in range(i):
            if U[i][j] != 0:
                return False
    c = dilated_coeffs(p, d, r, scale)
    H = bezoutian_matrix(c, d)
    for i in range(d):
        for j in range(d):
            recon = sum((U[i][k] * D[k] * U[j][k] for k in range(d)), Fraction(0))
            if recon != H[i][j]:
                return False
    return True


# ---------------------------------------------------------------------------
# Bivariate exact rational polynomials BivPoly = list[RatPoly] in (u, z)
# ---------------------------------------------------------------------------

def biv_trim(b: Sequence[Sequence[Fraction]]) -> BivPoly:
    out = [poly_trim(row) for row in b]
    while out and not out[-1]:
        out.pop()
    return out


def biv_eval(b: Sequence[Sequence[Fraction]], u: Fraction, z: Fraction) -> Fraction:
    acc = Fraction(0)
    for row in reversed(b):
        acc = acc * u + poly_eval(row, z)
    return acc


def biv_eval_at_u(b: Sequence[Sequence[Fraction]], u: Fraction) -> RatPoly:
    acc: RatPoly = []
    for row in reversed(b):
        acc = poly_add(row, poly_scale(u, acc))
    return poly_trim(acc)


def biv_add(a: Sequence[Sequence[Fraction]], b: Sequence[Sequence[Fraction]]) -> BivPoly:
    n = max(len(a), len(b))
    out: BivPoly = []
    for i in range(n):
        ra = a[i] if i < len(a) else []
        rb = b[i] if i < len(b) else []
        out.append(poly_add(ra, rb))
    return biv_trim(out)


def biv_mul(a: Sequence[Sequence[Fraction]], b: Sequence[Sequence[Fraction]]) -> BivPoly:
    ta = biv_trim(a)
    tb = biv_trim(b)
    if not ta or not tb:
        return []
    out: BivPoly = [[] for _ in range(len(ta) + len(tb) - 1)]
    for i, ra in enumerate(ta):
        if not ra:
            continue
        for j, rb in enumerate(tb):
            if not rb:
                continue
            out[i + j] = poly_add(out[i + j], poly_mul(ra, rb))
    return biv_trim(out)


def biv_eq(a: Sequence[Sequence[Fraction]], b: Sequence[Sequence[Fraction]]) -> bool:
    return biv_trim(a) == biv_trim(b)


def canonical_json_bytes(obj: Any) -> bytes:
    """Deterministic UTF-8 canonical JSON bytes for cryptographic SHA-256 hashing."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")


def canonical_sha256(obj: Any) -> str:
    return hashlib.sha256(canonical_json_bytes(obj)).hexdigest()
