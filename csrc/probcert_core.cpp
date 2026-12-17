#include "probcert_core.h"

#include <algorithm>
#include <cstdint>
#include <cstring>
#include <immintrin.h>
#ifdef _MSC_VER
#include <intrin.h>
#pragma fp_contract(off)
#else
#pragma STDC FP_CONTRACT OFF
#endif
#include <limits>
#include <vector>

#if defined(_MSC_VER) || (defined(__AVX512F__) && defined(__AVX512DQ__))
#define PROBCERT_COMPILE_AVX512 1
#else
#define PROBCERT_COMPILE_AVX512 0
#endif

namespace {

/* -------------------------------------------------------------------------
 * Exact 128-bit signed integer arithmetic (MSVC x64 intrinsic-backed, 0 UB)
 * ------------------------------------------------------------------------- */
struct I128 {
    uint64_t lo;
    int64_t hi;
};

static inline I128 i128_from_i64(int64_t v) noexcept {
    return I128{static_cast<uint64_t>(v), v < 0 ? -1LL : 0LL};
}

static inline bool i128_is_zero(I128 x) noexcept {
    return x.lo == 0 && x.hi == 0;
}

static inline bool i128_is_neg(I128 x) noexcept {
    return x.hi < 0;
}

static inline bool i128_is_pos(I128 x) noexcept {
    return x.hi > 0 || (x.hi == 0 && x.lo > 0);
}

static inline bool i128_eq(I128 a, I128 b) noexcept {
    return a.lo == b.lo && a.hi == b.hi;
}

static inline bool i128_lt(I128 a, I128 b) noexcept {
    if (a.hi != b.hi) return a.hi < b.hi;
    return a.lo < b.lo;
}

static inline bool i128_add_checked(I128 a, I128 b, I128& out) noexcept {
#ifdef _MSC_VER
    uint64_t lo = 0;
    unsigned char carry = _addcarry_u64(0, a.lo, b.lo, &lo);
    uint64_t ahi_u = static_cast<uint64_t>(a.hi);
    uint64_t bhi_u = static_cast<uint64_t>(b.hi);
    uint64_t hi_u = 0;
    _addcarry_u64(carry, ahi_u, bhi_u, &hi_u);
    int64_t hi = static_cast<int64_t>(hi_u);
#else
    unsigned __int128 ua = (static_cast<unsigned __int128>(static_cast<uint64_t>(a.hi)) << 64) | a.lo;
    unsigned __int128 ub = (static_cast<unsigned __int128>(static_cast<uint64_t>(b.hi)) << 64) | b.lo;
    unsigned __int128 us = ua + ub;
    uint64_t lo = static_cast<uint64_t>(us);
    int64_t hi = static_cast<int64_t>(static_cast<uint64_t>(us >> 64));
#endif
    // Signed overflow iff a.hi and b.hi have same sign and result has opposite sign
    if ((a.hi >= 0 && b.hi >= 0 && hi < 0) || (a.hi < 0 && b.hi < 0 && hi >= 0)) {
        return false;
    }
    out = I128{lo, hi};
    return true;
}

static inline bool i128_neg_checked(I128 a, I128& out) noexcept {
    // Only MIN_I128 (hi == INT64_MIN && lo == 0) overflows negation
    if (a.hi == std::numeric_limits<int64_t>::min() && a.lo == 0) {
        return false;
    }
#ifdef _MSC_VER
    uint64_t lo = ~a.lo;
    uint64_t hi_u = ~static_cast<uint64_t>(a.hi);
    uint64_t lo_res = 0;
    unsigned char c = _addcarry_u64(0, lo, 1ULL, &lo_res);
    uint64_t hi_res = 0;
    _addcarry_u64(c, hi_u, 0ULL, &hi_res);
    out = I128{lo_res, static_cast<int64_t>(hi_res)};
#else
    unsigned __int128 ua = (static_cast<unsigned __int128>(static_cast<uint64_t>(a.hi)) << 64) | a.lo;
    unsigned __int128 neg = ~ua + static_cast<unsigned __int128>(1);
    out = I128{static_cast<uint64_t>(neg), static_cast<int64_t>(static_cast<uint64_t>(neg >> 64))};
#endif
    return true;
}

static inline bool i128_sub_checked(I128 a, I128 b, I128& out) noexcept {
    I128 nb{};
    if (!i128_neg_checked(b, nb)) {
        // b == MIN_I128: a - MIN_I128 = a + 2^127 (valid only when a < 0)
        if (a.hi >= 0) return false;
        uint64_t hi_u = static_cast<uint64_t>(a.hi) + (1ULL << 63);
        out = I128{a.lo, static_cast<int64_t>(hi_u)};
        return true;
    }
    return i128_add_checked(a, nb, out);
}

static inline I128 i128_mul_i64(int64_t a, int64_t b) noexcept {
#ifdef _MSC_VER
    int64_t hi = 0;
    int64_t lo_s = _mul128(a, b, &hi);
    return I128{static_cast<uint64_t>(lo_s), hi};
#else
    __int128 p = static_cast<__int128>(a) * static_cast<__int128>(b);
    unsigned __int128 up = static_cast<unsigned __int128>(p);
    return I128{static_cast<uint64_t>(up), static_cast<int64_t>(static_cast<uint64_t>(up >> 64))};
#endif
}

static inline bool i128_to_i64(I128 x, int64_t& out) noexcept {
    int64_t v = static_cast<int64_t>(x.lo);
    int64_t expected_hi = (v < 0) ? -1LL : 0LL;
    if (x.hi != expected_hi) return false;
    out = v;
    return true;
}

static inline uint64_t u64_gcd(uint64_t a, uint64_t b) noexcept {
    while (b != 0) {
        uint64_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static inline uint64_t i64_abs_u64(int64_t v) noexcept {
    return (v < 0) ? (0ULL - static_cast<uint64_t>(v)) : static_cast<uint64_t>(v);
}

static inline bool i64_mul_checked(int64_t a, int64_t b, int64_t& out) noexcept {
    return i128_to_i64(i128_mul_i64(a, b), out);
}

static inline bool i64_add_checked(int64_t a, int64_t b, int64_t& out) noexcept {
    I128 s{};
    if (!i128_add_checked(i128_from_i64(a), i128_from_i64(b), s)) return false;
    return i128_to_i64(s, out);
}

/* Checked reduced exact rational in int64_t (returns false on overflow or zero den). */
struct Rat64 {
    int64_t num;
    int64_t den; // always > 0
};

static inline bool rat_make(int64_t n, int64_t d, Rat64& out) noexcept {
    if (d == 0) return false;
    if (d < 0) {
        if (d == std::numeric_limits<int64_t>::min() || n == std::numeric_limits<int64_t>::min()) {
            return false;
        }
        n = -n;
        d = -d;
    }
    if (n == 0) {
        out = Rat64{0, 1};
        return true;
    }
    uint64_t g = u64_gcd(i64_abs_u64(n), static_cast<uint64_t>(d));
    out = Rat64{n / static_cast<int64_t>(g), d / static_cast<int64_t>(g)};
    return true;
}

static inline bool rat_mul(Rat64 a, Rat64 b, Rat64& out) noexcept {
    if (a.num == 0 || b.num == 0) {
        out = Rat64{0, 1};
        return true;
    }
    // Cross-cancel before multiplying to maximize exact 64-bit dynamic range!
    uint64_t g1 = u64_gcd(i64_abs_u64(a.num), static_cast<uint64_t>(b.den));
    uint64_t g2 = u64_gcd(i64_abs_u64(b.num), static_cast<uint64_t>(a.den));
    int64_t an = a.num / static_cast<int64_t>(g1);
    int64_t bd = b.den / static_cast<int64_t>(g1);
    int64_t bn = b.num / static_cast<int64_t>(g2);
    int64_t ad = a.den / static_cast<int64_t>(g2);
    int64_t num = 0, den = 0;
    if (!i64_mul_checked(an, bn, num) || !i64_mul_checked(ad, bd, den)) {
        return false;
    }
    return rat_make(num, den, out);
}

static inline bool rat_add(Rat64 a, Rat64 b, Rat64& out) noexcept {
    if (a.num == 0) { out = b; return true; }
    if (b.num == 0) { out = a; return true; }
    uint64_t g = u64_gcd(static_cast<uint64_t>(a.den), static_cast<uint64_t>(b.den));
    int64_t ad_g = a.den / static_cast<int64_t>(g);
    int64_t bd_g = b.den / static_cast<int64_t>(g);
    int64_t den = 0;
    if (!i64_mul_checked(ad_g, b.den, den)) return false;
    I128 t1 = i128_mul_i64(a.num, bd_g);
    I128 t2 = i128_mul_i64(b.num, ad_g);
    I128 sum{};
    if (!i128_add_checked(t1, t2, sum)) return false;
    int64_t num = 0;
    if (!i128_to_i64(sum, num)) return false;
    return rat_make(num, den, out);
}

static inline bool rat_sub(Rat64 a, Rat64 b, Rat64& out) noexcept {
    if (b.num == std::numeric_limits<int64_t>::min()) return false;
    return rat_add(a, Rat64{-b.num, b.den}, out);
}

static inline bool rat_div(Rat64 a, Rat64 b, Rat64& out) noexcept {
    if (b.num == 0) return false;
    Rat64 inv{};
    if (!rat_make(b.den, b.num, inv)) return false;
    return rat_mul(a, inv, out);
}

/* -------------------------------------------------------------------------
 * CPUID detection for AVX-512F + AVX-512DQ (required for _mm512_mullo_epi64)
 * ------------------------------------------------------------------------- */
static bool detect_avx512f_dq() noexcept {
#if defined(_MSC_VER)
    int cpuInfo[4] = {0, 0, 0, 0};
    __cpuid(cpuInfo, 0);
    if (cpuInfo[0] < 7) return false;
    __cpuid(cpuInfo, 1);
    const bool osxsave = (cpuInfo[2] & (1 << 27)) != 0;
    if (!osxsave) return false;
    uint64_t xcr0 = _xgetbv(0);
    // Check XMM (bit 1), YMM (bit 2), opmask (bit 5), ZMM_Hi256 (bit 6), Hi16_ZMM (bit 7)
    if ((xcr0 & 0xE6ULL) != 0xE6ULL) return false;
    __cpuidex(cpuInfo, 7, 0);
    const bool avx512f = (cpuInfo[1] & (1 << 16)) != 0;
    const bool avx512dq = (cpuInfo[1] & (1 << 17)) != 0;
    return avx512f && avx512dq;
#elif PROBCERT_COMPILE_AVX512 && (defined(__GNUC__) || defined(__clang__))
    return __builtin_cpu_supports("avx512f") && __builtin_cpu_supports("avx512dq");
#else
    return false;
#endif
}

static uint64_t max_abs_i64(const int64_t* arr, int32_t n) noexcept {
    uint64_t m = 0;
    for (int32_t i = 0; i < n; ++i) {
        uint64_t v = i64_abs_u64(arr[i]);
        if (v > m) m = v;
    }
    return m;
}

/* Exact safe non-overflow check for AVX-512 64-bit convolution:
 * guarantees every intermediate sum fits strictly within (-2^62, 2^62). */
static bool safe_for_i64_simd_conv(uint64_t maxA, uint64_t maxB, int32_t minLen) noexcept {
    if (maxA == 0 || maxB == 0 || minLen <= 0) return true;
    // Check maxA * maxB * minLen < 2^62 using 128-bit unsigned product
#ifdef _MSC_VER
    uint64_t hi = 0;
    uint64_t lo = _umul128(maxA, maxB, &hi);
    if (hi != 0) return false;
    uint64_t hi2 = 0;
    uint64_t lo2 = _umul128(lo, static_cast<uint64_t>(minLen), &hi2);
    return hi2 == 0 && lo2 < (1ULL << 62);
#else
    unsigned __int128 p1 = static_cast<unsigned __int128>(maxA) * static_cast<unsigned __int128>(maxB);
    if ((p1 >> 64) != 0) return false;
    unsigned __int128 p2 = p1 * static_cast<unsigned __int128>(static_cast<uint64_t>(minLen));
    return (p2 >> 64) == 0 && static_cast<uint64_t>(p2) < (1ULL << 62);
#endif
}

#if PROBCERT_COMPILE_AVX512
/* AVX-512F/DQ 8-wide 64-bit exact polynomial convolution with masked tails. */
static void poly_mul_avx512_fast(
    const int64_t* a, int32_t na,
    const int64_t* b, int32_t nb,
    int64_t* out) noexcept
{
    const int32_t nout = na + nb - 1;
    std::memset(out, 0, static_cast<size_t>(nout) * sizeof(int64_t));
    for (int32_t i = 0; i < na; ++i) {
        const int64_t ai = a[i];
        if (ai == 0) continue;
        const __m512i va = _mm512_set1_epi64(ai);
        int32_t j = 0;
        for (; j + 8 <= nb; j += 8) {
            const __m512i vb = _mm512_loadu_si512(reinterpret_cast<const __m512i*>(b + j));
            const __m512i vprod = _mm512_mullo_epi64(va, vb);
            const __m512i vcur = _mm512_loadu_si512(reinterpret_cast<const __m512i*>(out + i + j));
            const __m512i vsum = _mm512_add_epi64(vcur, vprod);
            _mm512_storeu_si512(reinterpret_cast<__m512i*>(out + i + j), vsum);
        }
        if (j < nb) {
            const int32_t rem = nb - j;
            const __mmask8 mask = static_cast<__mmask8>((1U << rem) - 1U);
            const __m512i vb = _mm512_maskz_loadu_epi64(mask, b + j);
            const __m512i vprod = _mm512_mullo_epi64(va, vb);
            const __m512i vcur = _mm512_maskz_loadu_epi64(mask, out + i + j);
            const __m512i vsum = _mm512_add_epi64(vcur, vprod);
            _mm512_mask_storeu_epi64(out + i + j, mask, vsum);
        }
    }
}
#endif

/* Exact checked 128-bit polynomial convolution fallback (fails closed on int64 overflow). */
static int32_t poly_mul_checked_i128(
    const int64_t* a, int32_t na,
    const int64_t* b, int32_t nb,
    int64_t* out) noexcept
{
    const int32_t nout = na + nb - 1;
    std::vector<I128> acc(static_cast<size_t>(nout), I128{0, 0});
    for (int32_t i = 0; i < na; ++i) {
        if (a[i] == 0) continue;
        for (int32_t j = 0; j < nb; ++j) {
            if (b[j] == 0) continue;
            I128 prod = i128_mul_i64(a[i], b[j]);
            I128 next{};
            if (!i128_add_checked(acc[static_cast<size_t>(i + j)], prod, next)) {
                return PROBCERT_ERR_OVERFLOW;
            }
            acc[static_cast<size_t>(i + j)] = next;
        }
    }
    for (int32_t k = 0; k < nout; ++k) {
        if (!i128_to_i64(acc[static_cast<size_t>(k)], out[k])) {
            return PROBCERT_ERR_OVERFLOW;
        }
    }
    return PROBCERT_OK;
}

/* Vectorized AVX-512 equality comparison of two padded int64 polynomial buffers. */
static bool poly_equal_i64(const int64_t* x, int32_t nx, const int64_t* y, int32_t ny, bool use_avx512) noexcept {
    const int32_t common = (nx < ny) ? nx : ny;
    int32_t i = 0;
#if PROBCERT_COMPILE_AVX512
    if (use_avx512) {
        for (; i + 8 <= common; i += 8) {
            const __m512i vx = _mm512_loadu_si512(reinterpret_cast<const __m512i*>(x + i));
            const __m512i vy = _mm512_loadu_si512(reinterpret_cast<const __m512i*>(y + i));
            if (_mm512_cmpneq_epi64_mask(vx, vy) != 0) return false;
        }
    }
#else
    (void)use_avx512;
#endif
    for (; i < common; ++i) {
        if (x[i] != y[i]) return false;
    }
    for (int32_t k = common; k < nx; ++k) {
        if (x[k] != 0) return false;
    }
    for (int32_t k = common; k < ny; ++k) {
        if (y[k] != 0) return false;
    }
    return true;
}

/* FIPS 180-4 SHA-256 constants & core */
static inline uint32_t rotr32(uint32_t x, uint32_t n) noexcept {
    return (x >> n) | (x << (32U - n));
}

static constexpr uint32_t kSha256K[64] = {
    0x428a2f98U, 0x71374491U, 0xb5c0fbcfU, 0xe9b5dba5U, 0x3956c25bU, 0x59f111f1U, 0x923f82a4U, 0xab1c5ed5U,
    0xd807aa98U, 0x12835b01U, 0x243185beU, 0x550c7dc3U, 0x72be5d74U, 0x80deb1feU, 0x9bdc06a7U, 0xc19bf174U,
    0xe49b69c1U, 0xefbe4786U, 0x0fc19dc6U, 0x240ca1ccU, 0x2de92c6fU, 0x4a7484aaU, 0x5cb0a9dcU, 0x76f988daU,
    0x983e5152U, 0xa831c66dU, 0xb00327c8U, 0xbf597fc7U, 0xc6e00bf3U, 0xd5a79147U, 0x06ca6351U, 0x14292967U,
    0x27b70a85U, 0x2e1b2138U, 0x4d2c6dfcU, 0x53380d13U, 0x650a7354U, 0x766a0abbU, 0x81c2c92eU, 0x92722c85U,
    0xa2bfe8a1U, 0xa81a664bU, 0xc24b8b70U, 0xc76c51a3U, 0xd192e819U, 0xd6990624U, 0xf40e3585U, 0x106aa070U,
    0x19a4c116U, 0x1e376c08U, 0x2748774cU, 0x34b0bcb5U, 0x391c0cb3U, 0x4ed8aa4aU, 0x5b9cca4fU, 0x682e6ff3U,
    0x748f82eeU, 0x78a5636fU, 0x84c87814U, 0x8cc70208U, 0x90befffaU, 0xa4506cebU, 0xbef9a3f7U, 0xc67178f2U
};

static void sha256_compress(uint32_t state[8], const uint8_t block[64]) noexcept {
    uint32_t w[64];
    for (int i = 0; i < 16; ++i) {
        w[i] = (static_cast<uint32_t>(block[i * 4 + 0]) << 24) |
               (static_cast<uint32_t>(block[i * 4 + 1]) << 16) |
               (static_cast<uint32_t>(block[i * 4 + 2]) << 8)  |
               (static_cast<uint32_t>(block[i * 4 + 3]));
    }
    for (int i = 16; i < 64; ++i) {
        uint32_t s0 = rotr32(w[i - 15], 7) ^ rotr32(w[i - 15], 18) ^ (w[i - 15] >> 3);
        uint32_t s1 = rotr32(w[i - 2], 17) ^ rotr32(w[i - 2], 19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint32_t a = state[0], b = state[1], c = state[2], d = state[3];
    uint32_t e = state[4], f = state[5], g = state[6], h = state[7];
    for (int i = 0; i < 64; ++i) {
        uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t temp1 = h + S1 + ch + kSha256K[i] + w[i];
        uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t temp2 = S0 + maj;
        h = g; g = f; f = e; e = d + temp1;
        d = c; c = b; b = a; a = temp1 + temp2;
    }
    state[0] += a; state[1] += b; state[2] += c; state[3] += d;
    state[4] += e; state[5] += f; state[6] += g; state[7] += h;
}

} // namespace

extern "C" {

PROBCERT_API int32_t probcert_abi_version(void) {
    return PROBCERT_ABI_VERSION;
}

PROBCERT_API int32_t probcert_has_avx512f(void) {
    static const int32_t cached = detect_avx512f_dq() ? 1 : 0;
    return cached;
}

PROBCERT_API int32_t probcert_poly_mul_i64(
    const int64_t* a, int32_t na,
    const int64_t* b, int32_t nb,
    int64_t* out)
{
    if (!a || !b || !out || na <= 0 || nb <= 0) {
        return PROBCERT_ERR_INVALID_ARG;
    }
#if PROBCERT_COMPILE_AVX512
    const uint64_t maxA = max_abs_i64(a, na);
    const uint64_t maxB = max_abs_i64(b, nb);
    const int32_t minLen = (na < nb) ? na : nb;
    if (probcert_has_avx512f() && safe_for_i64_simd_conv(maxA, maxB, minLen)) {
        poly_mul_avx512_fast(a, na, b, nb, out);
        return PROBCERT_OK;
    }
#endif
    return poly_mul_checked_i128(a, na, b, nb, out);
}

PROBCERT_API int32_t probcert_bellman_check_i64(
    const int64_t* A, int32_t nA,
    const int64_t* B, int32_t nB,
    const int64_t* P, int32_t nP,
    const int64_t* Q, int32_t nQ)
{
    if (!A || !B || !P || !Q || nA <= 0 || nB <= 0 || nP <= 0 || nQ <= 0) {
        return PROBCERT_ERR_INVALID_ARG;
    }
    const int32_t nL = nA + nP - 1;
    const int32_t nR = nB + nQ - 1;
    int64_t stackL[128];
    int64_t stackR[128];
    std::vector<int64_t> heapL;
    std::vector<int64_t> heapR;
    int64_t* bufL = stackL;
    int64_t* bufR = stackR;
    if (nL > 128) { heapL.resize(static_cast<size_t>(nL)); bufL = heapL.data(); }
    if (nR > 128) { heapR.resize(static_cast<size_t>(nR)); bufR = heapR.data(); }

    int32_t rcL = probcert_poly_mul_i64(A, nA, P, nP, bufL);
    if (rcL != PROBCERT_OK) return rcL;
    int32_t rcR = probcert_poly_mul_i64(B, nB, Q, nQ, bufR);
    if (rcR != PROBCERT_OK) return rcR;

    return poly_equal_i64(bufL, nL, bufR, nR, probcert_has_avx512f() != 0)
        ? PROBCERT_OK : PROBCERT_REJECT;
}

PROBCERT_API int32_t probcert_batch_bellman_check_i64(
    int32_t batch_size, int32_t stride,
    const int64_t* A_batch, const int32_t* nA,
    const int64_t* B_batch, const int32_t* nB,
    const int64_t* P_batch, const int32_t* nP,
    const int64_t* Q_batch, const int32_t* nQ,
    int32_t* out_codes)
{
    if (batch_size < 0 || stride <= 0 || !A_batch || !B_batch || !P_batch || !Q_batch ||
        !nA || !nB || !nP || !nQ || !out_codes) {
        return PROBCERT_ERR_INVALID_ARG;
    }
    for (int32_t i = 0; i < batch_size; ++i) {
        const size_t off = static_cast<size_t>(i) * static_cast<size_t>(stride);
        if (nA[i] <= 0 || nA[i] > stride || nB[i] <= 0 || nB[i] > stride ||
            nP[i] <= 0 || nP[i] > stride || nQ[i] <= 0 || nQ[i] > stride) {
            out_codes[i] = PROBCERT_ERR_INVALID_ARG;
            continue;
        }
        out_codes[i] = probcert_bellman_check_i64(
            A_batch + off, nA[i],
            B_batch + off, nB[i],
            P_batch + off, nP[i],
            Q_batch + off, nQ[i]);
    }
    return PROBCERT_OK;
}

PROBCERT_API int32_t probcert_jury_deg1_i64(int64_t a0, int64_t a1) {
    if (a0 <= 0) return PROBCERT_REJECT;
    I128 x0 = i128_from_i64(a0);
    I128 x1 = i128_from_i64(a1);
    I128 nx1{};
    if (!i128_neg_checked(x1, nx1)) return PROBCERT_ERR_OVERFLOW;
    return (i128_lt(x1, x0) && i128_lt(nx1, x0)) ? PROBCERT_OK : PROBCERT_REJECT;
}

PROBCERT_API int32_t probcert_jury_deg2_i64(int64_t a0, int64_t a1, int64_t a2) {
    if (a0 <= 0) return PROBCERT_REJECT;
    I128 x0 = i128_from_i64(a0);
    I128 x1 = i128_from_i64(a1);
    I128 x2 = i128_from_i64(a2);
    I128 nx2{};
    if (!i128_neg_checked(x2, nx2)) return PROBCERT_ERR_OVERFLOW;
    if (!i128_lt(x2, x0) || !i128_lt(nx2, x0)) return PROBCERT_REJECT;

    I128 s01{}, p1{}, d01{}, pm1{};
    if (!i128_add_checked(x0, x1, s01) || !i128_add_checked(s01, x2, p1) ||
        !i128_sub_checked(x0, x1, d01) || !i128_add_checked(d01, x2, pm1)) {
        return PROBCERT_ERR_OVERFLOW;
    }
    return (i128_is_pos(p1) && i128_is_pos(pm1)) ? PROBCERT_OK : PROBCERT_REJECT;
}

PROBCERT_API int32_t probcert_bezoutian_matrix_i64(
    const int64_t* c, int32_t d,
    int64_t* H_out)
{
    if (!c || !H_out || d <= 0) {
        return PROBCERT_ERR_INVALID_ARG;
    }
    // Check if AVX-512 fast path is overflow-safe for all products c[p]*c[q]
    const uint64_t maxC = max_abs_i64(c, d + 1);
    const bool simd_safe = probcert_has_avx512f() && safe_for_i64_simd_conv(maxC, maxC, 2 * d);
    (void)simd_safe;

    for (int32_t i = 0; i < d; ++i) {
        for (int32_t j = i; j < d; ++j) {
            const int32_t m = i; // since i <= j
            int64_t val = 0;
#if PROBCERT_COMPILE_AVX512
            if (simd_safe && m >= 7) {
                __m512i vsum = _mm512_setzero_si512();
                int32_t k = 0;
                for (; k + 8 <= m + 1; k += 8) {
                    alignas(64) int64_t a1[8], b1[8], a2[8], b2[8];
                    for (int32_t lane = 0; lane < 8; ++lane) {
                        int32_t kk = k + lane;
                        a1[lane] = c[i - kk];
                        b1[lane] = c[j - kk];
                        a2[lane] = c[d - i + kk];
                        b2[lane] = c[d - j + kk];
                    }
                    __m512i va1 = _mm512_load_si512(reinterpret_cast<const __m512i*>(a1));
                    __m512i vb1 = _mm512_load_si512(reinterpret_cast<const __m512i*>(b1));
                    __m512i va2 = _mm512_load_si512(reinterpret_cast<const __m512i*>(a2));
                    __m512i vb2 = _mm512_load_si512(reinterpret_cast<const __m512i*>(b2));
                    __m512i vdiff = _mm512_sub_epi64(_mm512_mullo_epi64(va1, vb1), _mm512_mullo_epi64(va2, vb2));
                    vsum = _mm512_add_epi64(vsum, vdiff);
                }
                alignas(64) int64_t lanes[8];
                _mm512_store_si512(reinterpret_cast<__m512i*>(lanes), vsum);
                for (int lane = 0; lane < 8; ++lane) val += lanes[lane];
                for (; k <= m; ++k) {
                    val += c[i - k] * c[j - k] - c[d - i + k] * c[d - j + k];
                }
            } else
#endif
            {
                I128 acc{0, 0};
                for (int32_t k = 0; k <= m; ++k) {
                    I128 p1 = i128_mul_i64(c[i - k], c[j - k]);
                    I128 p2 = i128_mul_i64(c[d - i + k], c[d - j + k]);
                    I128 diff{};
                    if (!i128_sub_checked(p1, p2, diff)) return PROBCERT_ERR_OVERFLOW;
                    I128 next{};
                    if (!i128_add_checked(acc, diff, next)) return PROBCERT_ERR_OVERFLOW;
                    acc = next;
                }
                if (!i128_to_i64(acc, val)) return PROBCERT_ERR_OVERFLOW;
            }
            H_out[static_cast<size_t>(i) * static_cast<size_t>(d) + static_cast<size_t>(j)] = val;
            H_out[static_cast<size_t>(j) * static_cast<size_t>(d) + static_cast<size_t>(i)] = val;
        }
    }
    return PROBCERT_OK;
}

PROBCERT_API int32_t probcert_check_bezoutian_udut_rat(
    const int64_t* c, int32_t d,
    const int64_t* U_num, const int64_t* U_den,
    const int64_t* D_num, const int64_t* D_den)
{
    if (!c || !U_num || !U_den || !D_num || !D_den || d <= 0) {
        return PROBCERT_ERR_INVALID_ARG;
    }
    std::vector<int64_t> H(static_cast<size_t>(d) * static_cast<size_t>(d), 0);
    int32_t rcH = probcert_bezoutian_matrix_i64(c, d, H.data());
    if (rcH != PROBCERT_OK) return rcH;

    // 1. Verify D[k] > 0 and denominators > 0
    std::vector<Rat64> D(static_cast<size_t>(d));
    for (int32_t k = 0; k < d; ++k) {
        if (D_den[k] <= 0) return PROBCERT_ERR_ZERO_DENOM;
        if (D_num[k] <= 0) return PROBCERT_REJECT;
        if (!rat_make(D_num[k], D_den[k], D[static_cast<size_t>(k)])) return PROBCERT_ERR_OVERFLOW;
    }

    // 2. Verify U is unit upper-triangular
    std::vector<Rat64> U(static_cast<size_t>(d) * static_cast<size_t>(d));
    for (int32_t i = 0; i < d; ++i) {
        for (int32_t j = 0; j < d; ++j) {
            const size_t idx = static_cast<size_t>(i) * static_cast<size_t>(d) + static_cast<size_t>(j);
            if (U_den[idx] <= 0) return PROBCERT_ERR_ZERO_DENOM;
            if (j < i && U_num[idx] != 0) return PROBCERT_REJECT;
            if (j == i && U_num[idx] != U_den[idx]) return PROBCERT_REJECT;
            if (!rat_make(U_num[idx], U_den[idx], U[idx])) return PROBCERT_ERR_OVERFLOW;
        }
    }

    // 3. Verify exact rational identity H[i,j] == sum_{k=max(i,j)}^{d-1} U[i,k] * D[k] * U[j,k]
    for (int32_t i = 0; i < d; ++i) {
        for (int32_t j = i; j < d; ++j) {
            Rat64 acc{0, 1};
            for (int32_t k = j; k < d; ++k) {
                Rat64 uik = U[static_cast<size_t>(i) * static_cast<size_t>(d) + static_cast<size_t>(k)];
                Rat64 ujk = U[static_cast<size_t>(j) * static_cast<size_t>(d) + static_cast<size_t>(k)];
                Rat64 t1{}, term{}, next{};
                if (!rat_mul(uik, D[static_cast<size_t>(k)], t1) ||
                    !rat_mul(t1, ujk, term) ||
                    !rat_add(acc, term, next)) {
                    return PROBCERT_ERR_OVERFLOW;
                }
                acc = next;
            }
            const int64_t hij = H[static_cast<size_t>(i) * static_cast<size_t>(d) + static_cast<size_t>(j)];
            if (acc.den != 1 || acc.num != hij) {
                return PROBCERT_REJECT;
            }
        }
    }
    return PROBCERT_OK;
}

PROBCERT_API int32_t probcert_batch_bezoutian_verify_rat(
    int32_t batch_size, int32_t d,
    const int64_t* c_batch,
    const int64_t* U_num_batch, const int64_t* U_den_batch,
    const int64_t* D_num_batch, const int64_t* D_den_batch,
    int32_t* out_codes)
{
    if (batch_size < 0 || d <= 0 || !c_batch || !U_num_batch || !U_den_batch ||
        !D_num_batch || !D_den_batch || !out_codes) {
        return PROBCERT_ERR_INVALID_ARG;
    }
    const size_t c_stride = static_cast<size_t>(d + 1);
    const size_t u_stride = static_cast<size_t>(d) * static_cast<size_t>(d);
    const size_t d_stride = static_cast<size_t>(d);
    for (int32_t i = 0; i < batch_size; ++i) {
        out_codes[i] = probcert_check_bezoutian_udut_rat(
            c_batch + static_cast<size_t>(i) * c_stride,
            d,
            U_num_batch + static_cast<size_t>(i) * u_stride,
            U_den_batch + static_cast<size_t>(i) * u_stride,
            D_num_batch + static_cast<size_t>(i) * d_stride,
            D_den_batch + static_cast<size_t>(i) * d_stride);
    }
    return PROBCERT_OK;
}

PROBCERT_API int32_t probcert_series_unroll_rat(
    const int64_t* P_num, const int64_t* P_den, int32_t nP,
    const int64_t* Q_num, const int64_t* Q_den, int32_t nQ,
    int32_t N,
    int64_t* out_num, int64_t* out_den)
{
    if (!Q_num || !Q_den || nQ <= 0 || N < 0 || nP < 0) {
        return PROBCERT_ERR_INVALID_ARG;
    }
    if (nP > 0 && (!P_num || !P_den)) return PROBCERT_ERR_INVALID_ARG;
    if (N > 0 && (!out_num || !out_den)) return PROBCERT_ERR_INVALID_ARG;

    std::vector<Rat64> P(static_cast<size_t>(nP));
    for (int32_t i = 0; i < nP; ++i) {
        if (P_den[i] <= 0) return PROBCERT_ERR_ZERO_DENOM;
        if (!rat_make(P_num[i], P_den[i], P[static_cast<size_t>(i)])) return PROBCERT_ERR_OVERFLOW;
    }
    std::vector<Rat64> Q(static_cast<size_t>(nQ));
    for (int32_t i = 0; i < nQ; ++i) {
        if (Q_den[i] <= 0) return PROBCERT_ERR_ZERO_DENOM;
        if (!rat_make(Q_num[i], Q_den[i], Q[static_cast<size_t>(i)])) return PROBCERT_ERR_OVERFLOW;
    }
    if (Q[0].num == 0) return PROBCERT_ERR_ZERO_DENOM;

    std::vector<Rat64> C(static_cast<size_t>(N));
    for (int32_t k = 0; k < N; ++k) {
        Rat64 acc = (k < nP) ? P[static_cast<size_t>(k)] : Rat64{0, 1};
        const int32_t max_j = (k < nQ - 1) ? k : (nQ - 1);
        for (int32_t j = 1; j <= max_j; ++j) {
            Rat64 prod{}, next{};
            if (!rat_mul(Q[static_cast<size_t>(j)], C[static_cast<size_t>(k - j)], prod) ||
                !rat_sub(acc, prod, next)) {
                return PROBCERT_ERR_OVERFLOW;
            }
            acc = next;
        }
        Rat64 ck{};
        if (!rat_div(acc, Q[0], ck)) return PROBCERT_ERR_OVERFLOW;
        C[static_cast<size_t>(k)] = ck;
        out_num[k] = ck.num;
        out_den[k] = ck.den;
    }
    return PROBCERT_OK;
}

PROBCERT_API int32_t probcert_biv_kernel_equiv_i64(
    const int64_t* P1, int32_t u1, int32_t z1,
    const int64_t* Q1, int32_t qu1, int32_t qz1,
    const int64_t* P2, int32_t u2, int32_t z2,
    const int64_t* Q2, int32_t qu2, int32_t qz2)
{
    if (!P1 || !Q1 || !P2 || !Q2 ||
        u1 <= 0 || z1 <= 0 || qu1 <= 0 || qz1 <= 0 ||
        u2 <= 0 || z2 <= 0 || qu2 <= 0 || qz2 <= 0) {
        return PROBCERT_ERR_INVALID_ARG;
    }
    const int32_t outU_L = u1 + qu2 - 1;
    const int32_t outZ_L = z1 + qz2 - 1;
    const int32_t outU_R = u2 + qu1 - 1;
    const int32_t outZ_R = z2 + qz1 - 1;
    const int32_t maxU = (outU_L > outU_R) ? outU_L : outU_R;
    const int32_t maxZ = (outZ_L > outZ_R) ? outZ_L : outZ_R;

    std::vector<int64_t> lhs(static_cast<size_t>(maxU) * static_cast<size_t>(maxZ), 0);
    std::vector<int64_t> rhs(static_cast<size_t>(maxU) * static_cast<size_t>(maxZ), 0);
    std::vector<int64_t> rowProd(static_cast<size_t>(maxZ), 0);

    // LHS = P1 * Q2
    for (int32_t i = 0; i < u1; ++i) {
        const int64_t* p1_row = P1 + static_cast<size_t>(i) * static_cast<size_t>(z1);
        for (int32_t j = 0; j < qu2; ++j) {
            const int64_t* q2_row = Q2 + static_cast<size_t>(j) * static_cast<size_t>(qz2);
            int32_t rc = probcert_poly_mul_i64(p1_row, z1, q2_row, qz2, rowProd.data());
            if (rc != PROBCERT_OK) return rc;
            int64_t* dst = lhs.data() + static_cast<size_t>(i + j) * static_cast<size_t>(maxZ);
            for (int32_t k = 0; k < outZ_L; ++k) {
                if (!i64_add_checked(dst[k], rowProd[static_cast<size_t>(k)], dst[k])) {
                    return PROBCERT_ERR_OVERFLOW;
                }
            }
        }
    }
    // RHS = P2 * Q1
    for (int32_t i = 0; i < u2; ++i) {
        const int64_t* p2_row = P2 + static_cast<size_t>(i) * static_cast<size_t>(z2);
        for (int32_t j = 0; j < qu1; ++j) {
            const int64_t* q1_row = Q1 + static_cast<size_t>(j) * static_cast<size_t>(qz1);
            int32_t rc = probcert_poly_mul_i64(p2_row, z2, q1_row, qz1, rowProd.data());
            if (rc != PROBCERT_OK) return rc;
            int64_t* dst = rhs.data() + static_cast<size_t>(i + j) * static_cast<size_t>(maxZ);
            for (int32_t k = 0; k < outZ_R; ++k) {
                if (!i64_add_checked(dst[k], rowProd[static_cast<size_t>(k)], dst[k])) {
                    return PROBCERT_ERR_OVERFLOW;
                }
            }
        }
    }
    return poly_equal_i64(lhs.data(), maxU * maxZ, rhs.data(), maxU * maxZ, probcert_has_avx512f() != 0)
        ? PROBCERT_OK : PROBCERT_REJECT;
}

PROBCERT_API int32_t probcert_sha256(
    const uint8_t* data, uint64_t len,
    uint8_t out_digest[32])
{
    if ((!data && len > 0) || !out_digest) return PROBCERT_ERR_INVALID_ARG;
    uint32_t state[8] = {
        0x6a09e667U, 0xbb67ae85U, 0x3c6ef372U, 0xa54ff53aU,
        0x510e527fU, 0x9b05688cU, 0x1f83d9abU, 0x5be0cd19U
    };
    uint64_t pos = 0;
    while (pos + 64 <= len) {
        sha256_compress(state, data + pos);
        pos += 64;
    }
    uint8_t tail[128];
    std::memset(tail, 0, sizeof(tail));
    const uint64_t rem = len - pos;
    if (rem > 0) std::memcpy(tail, data + pos, static_cast<size_t>(rem));
    tail[rem] = 0x80;
    const uint64_t padded_len = (rem < 56) ? 64 : 128;
    const uint64_t bit_len = len * 8ULL;
    for (int i = 0; i < 8; ++i) {
        tail[padded_len - 8 + static_cast<uint64_t>(i)] =
            static_cast<uint8_t>((bit_len >> (56 - i * 8)) & 0xFFULL);
    }
    sha256_compress(state, tail);
    if (padded_len == 128) sha256_compress(state, tail + 64);
    for (int i = 0; i < 8; ++i) {
        out_digest[i * 4 + 0] = static_cast<uint8_t>((state[i] >> 24) & 0xFFU);
        out_digest[i * 4 + 1] = static_cast<uint8_t>((state[i] >> 16) & 0xFFU);
        out_digest[i * 4 + 2] = static_cast<uint8_t>((state[i] >> 8) & 0xFFU);
        out_digest[i * 4 + 3] = static_cast<uint8_t>(state[i] & 0xFFU);
    }
    return PROBCERT_OK;
}

} // extern "C"
