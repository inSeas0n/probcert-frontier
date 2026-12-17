"""Zero-dependency ctypes bridge to the C++20/AVX-512F checker DLL (`probcert_core.dll`)."""

from __future__ import annotations

import ctypes
import os
from collections.abc import Sequence
from fractions import Fraction
from pathlib import Path

from probcert.poly import clear_poly_denominators, poly_trim

PROBCERT_ABI_VERSION = 1
PROBCERT_OK = 0
PROBCERT_REJECT = 1
PROBCERT_ERR_INVALID_ARG = -1
PROBCERT_ERR_OVERFLOW = -2
PROBCERT_ERR_ZERO_DENOM = -3

_INT64_MIN = -(1 << 63)
_INT64_MAX = (1 << 63) - 1


class NativeUnavailableError(RuntimeError):
    """Raised when the compiled native DLL cannot be located or loaded."""


class NativeOverflowError(OverflowError):
    """Raised when exact integer intermediates exceed int64 dynamic range."""


def _fits_i64(val: int) -> bool:
    return _INT64_MIN <= val <= _INT64_MAX


def default_dll_path() -> Path:
    env_override = os.environ.get("PROBCERT_DLL_PATH")
    if env_override:
        return Path(env_override)
    repo_root = Path(__file__).resolve().parents[2]
    return repo_root / "artifacts" / "build" / "probcert_core.dll"


class NativeProbCertCore:
    """Thin checked wrapper around `probcert_core.dll`."""

    def __init__(self, dll_path: Path | None = None) -> None:
        path = dll_path or default_dll_path()
        if not path.is_file():
            raise NativeUnavailableError(f"Native DLL not found at {path}")
        self.dll_path = path
        lib = ctypes.CDLL(str(path))
        self._lib = lib

        c_i32 = ctypes.c_int32
        c_i64_p = ctypes.POINTER(ctypes.c_int64)
        c_i32_p = ctypes.POINTER(ctypes.c_int32)
        c_u8_p = ctypes.POINTER(ctypes.c_uint8)

        lib.probcert_abi_version.argtypes = []
        lib.probcert_abi_version.restype = c_i32

        lib.probcert_has_avx512f.argtypes = []
        lib.probcert_has_avx512f.restype = c_i32

        lib.probcert_poly_mul_i64.argtypes = [c_i64_p, c_i32, c_i64_p, c_i32, c_i64_p]
        lib.probcert_poly_mul_i64.restype = c_i32

        lib.probcert_bellman_check_i64.argtypes = [
            c_i64_p, c_i32, c_i64_p, c_i32, c_i64_p, c_i32, c_i64_p, c_i32,
        ]
        lib.probcert_bellman_check_i64.restype = c_i32

        lib.probcert_batch_bellman_check_i64.argtypes = [
            c_i32, c_i32,
            c_i64_p, c_i32_p, c_i64_p, c_i32_p, c_i64_p, c_i32_p, c_i64_p, c_i32_p,
            c_i32_p,
        ]
        lib.probcert_batch_bellman_check_i64.restype = c_i32

        lib.probcert_jury_deg1_i64.argtypes = [ctypes.c_int64, ctypes.c_int64]
        lib.probcert_jury_deg1_i64.restype = c_i32

        lib.probcert_jury_deg2_i64.argtypes = [ctypes.c_int64, ctypes.c_int64, ctypes.c_int64]
        lib.probcert_jury_deg2_i64.restype = c_i32

        lib.probcert_bezoutian_matrix_i64.argtypes = [c_i64_p, c_i32, c_i64_p]
        lib.probcert_bezoutian_matrix_i64.restype = c_i32

        lib.probcert_check_bezoutian_udut_rat.argtypes = [
            c_i64_p, c_i32, c_i64_p, c_i64_p, c_i64_p, c_i64_p,
        ]
        lib.probcert_check_bezoutian_udut_rat.restype = c_i32

        lib.probcert_batch_bezoutian_verify_rat.argtypes = [
            c_i32, c_i32, c_i64_p, c_i64_p, c_i64_p, c_i64_p, c_i64_p, c_i32_p,
        ]
        lib.probcert_batch_bezoutian_verify_rat.restype = c_i32

        lib.probcert_series_unroll_rat.argtypes = [
            c_i64_p, c_i64_p, c_i32, c_i64_p, c_i64_p, c_i32, c_i32, c_i64_p, c_i64_p,
        ]
        lib.probcert_series_unroll_rat.restype = c_i32

        lib.probcert_biv_kernel_equiv_i64.argtypes = [
            c_i64_p, c_i32, c_i32, c_i64_p, c_i32, c_i32,
            c_i64_p, c_i32, c_i32, c_i64_p, c_i32, c_i32,
        ]
        lib.probcert_biv_kernel_equiv_i64.restype = c_i32

        lib.probcert_sha256.argtypes = [c_u8_p, ctypes.c_uint64, c_u8_p]
        lib.probcert_sha256.restype = c_i32

        abi = int(lib.probcert_abi_version())
        if abi != PROBCERT_ABI_VERSION:
            raise NativeUnavailableError(f"ABI mismatch: expected {PROBCERT_ABI_VERSION}, got {abi}")

    @property
    def abi_version(self) -> int:
        return int(self._lib.probcert_abi_version())

    @property
    def has_avx512f(self) -> bool:
        return bool(self._lib.probcert_has_avx512f())

    def sha256_hex(self, data: bytes) -> str:
        out = (ctypes.c_uint8 * 32)()
        buf = (ctypes.c_uint8 * len(data)).from_buffer_copy(data) if data else (ctypes.c_uint8 * 1)()
        rc = int(self._lib.probcert_sha256(buf, ctypes.c_uint64(len(data)), out))
        if rc != PROBCERT_OK:
            raise RuntimeError(f"probcert_sha256 failed with code {rc}")
        return bytes(out).hex()

    def poly_mul_i64(self, a: Sequence[int], b: Sequence[int]) -> list[int]:
        if not a or not b:
            return []
        if not all(_fits_i64(v) for v in a) or not all(_fits_i64(v) for v in b):
            raise NativeOverflowError("Input coefficient exceeds int64")
        arr_a = (ctypes.c_int64 * len(a))(*a)
        arr_b = (ctypes.c_int64 * len(b))(*b)
        out = (ctypes.c_int64 * (len(a) + len(b) - 1))()
        rc = int(self._lib.probcert_poly_mul_i64(arr_a, len(a), arr_b, len(b), out))
        if rc == PROBCERT_ERR_OVERFLOW:
            raise NativeOverflowError("Polynomial convolution overflowed int64")
        if rc != PROBCERT_OK:
            raise ValueError(f"probcert_poly_mul_i64 error {rc}")
        return list(out)

    def bellman_check_rat(
        self,
        A: Sequence[Fraction],
        B: Sequence[Fraction],
        P: Sequence[Fraction],
        Q: Sequence[Fraction],
    ) -> int:
        """Check exact A*P == B*Q by clearing denominators to exact int64 arrays."""
        Ai, sA = clear_poly_denominators(A or [Fraction(0)])
        Bi, sB = clear_poly_denominators(B or [Fraction(0)])
        Pi, sP = clear_poly_denominators(P or [Fraction(0)])
        Qi, sQ = clear_poly_denominators(Q or [Fraction(0)])
        # A*P = (Ai*Pi)/(sA*sP), B*Q = (Bi*Qi)/(sB*sQ) => (Ai*sB*sQ)*Pi == (Bi*sA*sP)*Qi
        scale_lhs = sB * sQ
        scale_rhs = sA * sP
        A_scaled = [v * scale_lhs for v in Ai]
        B_scaled = [v * scale_rhs for v in Bi]
        for arr in (A_scaled, B_scaled, Pi, Qi):
            if not all(_fits_i64(v) for v in arr):
                return PROBCERT_ERR_OVERFLOW
        cA = (ctypes.c_int64 * len(A_scaled))(*A_scaled)
        cB = (ctypes.c_int64 * len(B_scaled))(*B_scaled)
        cP = (ctypes.c_int64 * len(Pi))(*Pi)
        cQ = (ctypes.c_int64 * len(Qi))(*Qi)
        return int(self._lib.probcert_bellman_check_i64(cA, len(A_scaled), cB, len(B_scaled), cP, len(Pi), cQ, len(Qi)))

    def jury_deg1_rat(self, a0: Fraction, a1: Fraction) -> int:
        ints, _ = clear_poly_denominators([a0, a1])
        if not all(_fits_i64(v) for v in ints):
            return PROBCERT_ERR_OVERFLOW
        return int(self._lib.probcert_jury_deg1_i64(ints[0], ints[1]))

    def jury_deg2_rat(self, a0: Fraction, a1: Fraction, a2: Fraction) -> int:
        ints, _ = clear_poly_denominators([a0, a1, a2])
        if not all(_fits_i64(v) for v in ints):
            return PROBCERT_ERR_OVERFLOW
        return int(self._lib.probcert_jury_deg2_i64(ints[0], ints[1], ints[2]))

    def check_bezoutian_udut_rat(
        self,
        c_ints: Sequence[int],
        d: int,
        U: Sequence[Sequence[Fraction]],
        D: Sequence[Fraction],
    ) -> int:
        if len(c_ints) != d + 1 or len(U) < d or len(D) < d:
            return PROBCERT_ERR_INVALID_ARG
        if not all(_fits_i64(v) for v in c_ints):
            return PROBCERT_ERR_OVERFLOW
        u_num: list[int] = []
        u_den: list[int] = []
        for i in range(d):
            if len(U[i]) < d:
                return PROBCERT_ERR_INVALID_ARG
            for j in range(d):
                v = U[i][j]
                if not _fits_i64(v.numerator) or not _fits_i64(v.denominator):
                    return PROBCERT_ERR_OVERFLOW
                u_num.append(v.numerator)
                u_den.append(v.denominator)
        d_num: list[int] = []
        d_den: list[int] = []
        for k in range(d):
            v = D[k]
            if not _fits_i64(v.numerator) or not _fits_i64(v.denominator):
                return PROBCERT_ERR_OVERFLOW
            d_num.append(v.numerator)
            d_den.append(v.denominator)

        c_arr = (ctypes.c_int64 * (d + 1))(*c_ints)
        un_arr = (ctypes.c_int64 * (d * d))(*u_num)
        ud_arr = (ctypes.c_int64 * (d * d))(*u_den)
        dn_arr = (ctypes.c_int64 * d)(*d_num)
        dd_arr = (ctypes.c_int64 * d)(*d_den)
        return int(self._lib.probcert_check_bezoutian_udut_rat(c_arr, d, un_arr, ud_arr, dn_arr, dd_arr))

    def series_unroll_rat(
        self,
        P: Sequence[Fraction],
        Q: Sequence[Fraction],
        N: int,
    ) -> list[Fraction]:
        p_t = poly_trim(P)
        q_t = poly_trim(Q)
        if not q_t or q_t[0] == 0:
            raise ZeroDivisionError("Q(0) is zero")
        for v in (*p_t, *q_t):
            if not _fits_i64(v.numerator) or not _fits_i64(v.denominator):
                raise NativeOverflowError("Series input rational exceeds int64")
        p_num = (ctypes.c_int64 * max(1, len(p_t)))(*([v.numerator for v in p_t] or [0]))
        p_den = (ctypes.c_int64 * max(1, len(p_t)))(*([v.denominator for v in p_t] or [1]))
        q_num = (ctypes.c_int64 * len(q_t))(*[v.numerator for v in q_t])
        q_den = (ctypes.c_int64 * len(q_t))(*[v.denominator for v in q_t])
        out_num = (ctypes.c_int64 * max(1, N))()
        out_den = (ctypes.c_int64 * max(1, N))()
        rc = int(
            self._lib.probcert_series_unroll_rat(
                p_num, p_den, len(p_t), q_num, q_den, len(q_t), N, out_num, out_den
            )
        )
        if rc == PROBCERT_ERR_OVERFLOW:
            raise NativeOverflowError("Series recurrence overflowed int64")
        if rc == PROBCERT_ERR_ZERO_DENOM:
            raise ZeroDivisionError("Zero denominator in native series unroll")
        if rc != PROBCERT_OK:
            raise ValueError(f"probcert_series_unroll_rat failed with code {rc}")
        return [Fraction(int(out_num[i]), int(out_den[i])) for i in range(N)]

    def biv_kernel_equiv_rat(
        self,
        P1: Sequence[Sequence[Fraction]],
        Q1: Sequence[Sequence[Fraction]],
        P2: Sequence[Sequence[Fraction]],
        Q2: Sequence[Sequence[Fraction]],
    ) -> int:
        def _pack(biv: Sequence[Sequence[Fraction]]) -> tuple[list[int], int, int, int]:
            rows = [list(r) for r in biv] or [[Fraction(0)]]
            u_len = len(rows)
            z_len = max((len(r) for r in rows), default=1)
            z_len = max(1, z_len)
            flat = [rows[i][j] if j < len(rows[i]) else Fraction(0) for i in range(u_len) for j in range(z_len)]
            ints, scale = clear_poly_denominators(flat)
            return ints, u_len, z_len, scale

        p1i, u1, z1, sp1 = _pack(P1)
        q1i, qu1, qz1, sq1 = _pack(Q1)
        p2i, u2, z2, sp2 = _pack(P2)
        q2i, qu2, qz2, sq2 = _pack(Q2)
        # Scale so (p1*s_rhs)*q2 == (p2*s_lhs)*q1
        lhs_mul = sp2 * sq1
        rhs_mul = sp1 * sq2
        p1s = [v * lhs_mul for v in p1i]
        p2s = [v * rhs_mul for v in p2i]
        for arr in (p1s, q1i, p2s, q2i):
            if not all(_fits_i64(v) for v in arr):
                return PROBCERT_ERR_OVERFLOW
        return int(
            self._lib.probcert_biv_kernel_equiv_i64(
                (ctypes.c_int64 * len(p1s))(*p1s), u1, z1,
                (ctypes.c_int64 * len(q1i))(*q1i), qu1, qz1,
                (ctypes.c_int64 * len(p2s))(*p2s), u2, z2,
                (ctypes.c_int64 * len(q2i))(*q2i), qu2, qz2,
            )
        )


_CACHED_CORE: NativeProbCertCore | None = None


def get_native_core(required: bool = False) -> NativeProbCertCore | None:
    global _CACHED_CORE
    if _CACHED_CORE is not None:
        return _CACHED_CORE
    try:
        _CACHED_CORE = NativeProbCertCore()
        return _CACHED_CORE
    except NativeUnavailableError:
        if required:
            raise
        return None
