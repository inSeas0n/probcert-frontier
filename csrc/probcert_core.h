#ifndef PROBCERT_CORE_H
#define PROBCERT_CORE_H

#include <stdint.h>

#ifdef _WIN32
#define PROBCERT_API __declspec(dllexport)
#else
#define PROBCERT_API __attribute__((visibility("default")))
#endif

#ifdef __cplusplus
extern "C" {
#endif

#define PROBCERT_ABI_VERSION 1

#define PROBCERT_OK              0
#define PROBCERT_REJECT          1
#define PROBCERT_ERR_INVALID_ARG (-1)
#define PROBCERT_ERR_OVERFLOW    (-2)
#define PROBCERT_ERR_ZERO_DENOM  (-3)

PROBCERT_API int32_t probcert_abi_version(void);
PROBCERT_API int32_t probcert_has_avx512f(void);

PROBCERT_API int32_t probcert_poly_mul_i64(
    const int64_t* a, int32_t na,
    const int64_t* b, int32_t nb,
    int64_t* out);

PROBCERT_API int32_t probcert_bellman_check_i64(
    const int64_t* A, int32_t nA,
    const int64_t* B, int32_t nB,
    const int64_t* P, int32_t nP,
    const int64_t* Q, int32_t nQ);

PROBCERT_API int32_t probcert_batch_bellman_check_i64(
    int32_t batch_size, int32_t stride,
    const int64_t* A_batch, const int32_t* nA,
    const int64_t* B_batch, const int32_t* nB,
    const int64_t* P_batch, const int32_t* nP,
    const int64_t* Q_batch, const int32_t* nQ,
    int32_t* out_codes);

PROBCERT_API int32_t probcert_jury_deg1_i64(int64_t a0, int64_t a1);
PROBCERT_API int32_t probcert_jury_deg2_i64(int64_t a0, int64_t a1, int64_t a2);

PROBCERT_API int32_t probcert_bezoutian_matrix_i64(
    const int64_t* c, int32_t d,
    int64_t* H_out);

PROBCERT_API int32_t probcert_check_bezoutian_udut_rat(
    const int64_t* c, int32_t d,
    const int64_t* U_num, const int64_t* U_den,
    const int64_t* D_num, const int64_t* D_den);

PROBCERT_API int32_t probcert_batch_bezoutian_verify_rat(
    int32_t batch_size, int32_t d,
    const int64_t* c_batch,
    const int64_t* U_num_batch, const int64_t* U_den_batch,
    const int64_t* D_num_batch, const int64_t* D_den_batch,
    int32_t* out_codes);

PROBCERT_API int32_t probcert_series_unroll_rat(
    const int64_t* P_num, const int64_t* P_den, int32_t nP,
    const int64_t* Q_num, const int64_t* Q_den, int32_t nQ,
    int32_t N,
    int64_t* out_num, int64_t* out_den);

PROBCERT_API int32_t probcert_biv_kernel_equiv_i64(
    const int64_t* P1, int32_t u1, int32_t z1,
    const int64_t* Q1, int32_t qu1, int32_t qz1,
    const int64_t* P2, int32_t u2, int32_t z2,
    const int64_t* Q2, int32_t qu2, int32_t qz2);

PROBCERT_API int32_t probcert_sha256(
    const uint8_t* data, uint64_t len,
    uint8_t out_digest[32]);

#ifdef __cplusplus
}
#endif

#endif /* PROBCERT_CORE_H */
