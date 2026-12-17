"""4-way golden-vector parity & C++20/AVX-512F native checker DLL tests."""

from __future__ import annotations

import hashlib
import os
from fractions import Fraction

import pytest

from probcert.native_bridge import (
    PROBCERT_ABI_VERSION,
    PROBCERT_OK,
    PROBCERT_REJECT,
    NativeOverflowError,
    NativeProbCertCore,
)
from probcert.poly import poly_mul, series_unroll
from probcert.synthesizer import synthesize_dilated_bezoutian
from probcert.verify import verify_4way_golden_parity


def test_4way_golden_vector_parity_20_of_20() -> None:
    report = verify_4way_golden_parity(mc_samples=10000)
    assert report["all_passed"] is True
    assert report["total_vectors"] == 20
    assert report["passed_vectors"] == 20
    assert report["sha256_3way_match"] is True
    assert report["native_abi"] == PROBCERT_ABI_VERSION
    assert isinstance(report["native_avx512f"], bool)
    if os.name == "nt":
        assert report["native_avx512f"] is True


def test_native_sha256_nist_vectors() -> None:
    core = NativeProbCertCore()
    assert core.abi_version == PROBCERT_ABI_VERSION
    assert isinstance(core.has_avx512f, bool)
    if os.name == "nt":
        assert core.has_avx512f is True
    for payload in (b"", b"abc", b"probcert-v1.0.0-sha256-exact-check" * 17):
        assert core.sha256_hex(payload) == hashlib.sha256(payload).hexdigest()


def test_native_poly_mul_exact_and_overflow_guard() -> None:
    core = NativeProbCertCore()
    # Non-multiple of 8 lengths to test masked AVX-512F tail path thoroughly
    a = [3, -2, 5, 7, -11, 13, 17, -19, 23, -29, 31]
    b = [1, 4, -6, 8, -10, 12, -14, 16, -18, 20, -22, 24, -26]
    c_out = core.poly_mul_i64(a, b)
    py_out = [int(x) for x in poly_mul([Fraction(v) for v in a], [Fraction(v) for v in b])]
    assert c_out == py_out

    # Overflow must fail closed with NativeOverflowError
    with pytest.raises(NativeOverflowError):
        core.poly_mul_i64([1 << 50, 1 << 50], [1 << 50, 1 << 50])


def test_native_jury_bezoutian_series_and_kernel_equiv() -> None:
    core = NativeProbCertCore()

    # Jury deg-1 & deg-2
    assert core.jury_deg1_rat(Fraction(2), Fraction(-1)) == PROBCERT_OK
    assert core.jury_deg1_rat(Fraction(1), Fraction(-2)) == PROBCERT_REJECT
    assert core.jury_deg2_rat(Fraction(4), Fraction(-2), Fraction(1)) == PROBCERT_OK
    assert core.jury_deg2_rat(Fraction(2), Fraction(-3), Fraction(1)) == PROBCERT_REJECT

    # Deg-3 Dilated Bezoutian U D U^T
    q3 = [Fraction(8), Fraction(-4), Fraction(2), Fraction(-1)]
    bez = synthesize_dilated_bezoutian(q3, radii=[Fraction(3, 2)])
    assert bez is not None
    r = Fraction(*bez["r"])
    scale = Fraction(*bez["scale"])
    u = [[Fraction(*x) for x in row] for row in bez["U"]]
    d_vec = [Fraction(*x) for x in bez["D"]]
    c_ints = [int(scale * q3[k] * (r**k)) for k in range(4)]

    assert core.check_bezoutian_udut_rat(c_ints, 3, u, d_vec) == PROBCERT_OK
    d_bad = [d_vec[0] - Fraction(1), d_vec[1], d_vec[2]]
    assert core.check_bezoutian_udut_rat(c_ints, 3, u, d_bad) == PROBCERT_REJECT

    # Series unroll parity (both deg-3 Bezoutian & oscillating deg-2 negative coeff)
    p = [Fraction(5)]
    c_ser = core.series_unroll_rat(p, q3, 12)
    py_ser = series_unroll(p, q3, 12)
    assert c_ser == py_ser
    assert c_ser[4] == Fraction(5, 128)
    osc_ser = core.series_unroll_rat([Fraction(3)], [Fraction(4), Fraction(-2), Fraction(1)], 8)
    assert osc_ser[3] == Fraction(-3, 32)

    # Bivariate kernel equivalence parity (valid vs BUG3)
    assert (
        core.biv_kernel_equiv_rat(
            [[Fraction(2)]],
            [[Fraction(2)], [Fraction(0), Fraction(-1)]],
            [[Fraction(6)]],
            [[Fraction(6)], [Fraction(0), Fraction(-3)]],
        )
        == PROBCERT_OK
    )
    assert (
        core.biv_kernel_equiv_rat(
            [[Fraction(1)]],
            [[Fraction(1)], [Fraction(0), Fraction(-1)]],
            [[Fraction(1)]],
            [[Fraction(1)], [Fraction(-1)]],
        )
        == PROBCERT_REJECT
    )
