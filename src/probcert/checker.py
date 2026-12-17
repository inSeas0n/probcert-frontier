"""Zero-TCB fail-closed deterministic certificate checker mirroring Lean's `checkProbCert`."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any

from probcert.ir import (
    ENVELOPE_SCHEMA_VERSION,
    MAX_MATRIX_DIM,
    ProbCertSchemaError,
    check_exact_keys,
    parse_biv_poly,
    parse_rat_matrix,
    parse_rat_poly,
    parse_strict_bool,
    parse_strict_int,
)
from probcert.native_bridge import (
    PROBCERT_ERR_OVERFLOW,
    PROBCERT_OK,
    PROBCERT_REJECT,
    NativeProbCertCore,
    get_native_core,
)
from probcert.poly import (
    RatPoly,
    biv_eq,
    biv_mul,
    canonical_sha256,
    check_jury_deg1,
    check_jury_deg2,
    dilated_coeffs,
    poly_eq,
    poly_eval,
    poly_mul,
    poly_scale,
    to_frac,
    verify_bezoutian_udut,
)


@dataclass(frozen=True)
class CheckVerdict:
    accepted: bool
    reason: str
    cert_type: str
    sha256: str
    native_status: str = "skipped"


def _char_poly_mat2(M: list[list[Fraction]]) -> RatPoly:
    tr = M[0][0] + M[1][1]
    det = M[0][0] * M[1][1] - M[0][1] * M[1][0]
    return [Fraction(1), -tr, det]


def _char_poly_mat3(M: list[list[Fraction]]) -> RatPoly:
    c1 = M[0][0] + M[1][1] + M[2][2]
    m01 = M[0][0] * M[1][1] - M[0][1] * M[1][0]
    m02 = M[0][0] * M[2][2] - M[0][2] * M[2][0]
    m12 = M[1][1] * M[2][2] - M[1][2] * M[2][1]
    c2 = m01 + m02 + m12
    d0 = M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
    d1 = M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
    d2 = M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
    c3 = d0 - d1 + d2
    return [Fraction(1), -c1, c2, -c3]


def _check_zero_free(
    poly: RatPoly,
    zf: Any,
    native: NativeProbCertCore | None = None,
) -> tuple[bool, str, str]:
    """Verify `ZeroFreeCert` strictly mirroring Lean's `checkZeroFreeCert`."""
    if not isinstance(zf, dict) or "kind" not in zf:
        raise ProbCertSchemaError("ZeroFreeCert must be a JSON object with 'kind'")
    kind = zf["kind"]
    if kind == "jury_deg1":
        check_exact_keys(zf, {"kind", "coeffs"}, ctx="jury_deg1")
        coeffs = parse_rat_poly(zf["coeffs"], "coeffs")
        if len(coeffs) != 2:
            raise ProbCertSchemaError("jury_deg1 requires exactly 2 coefficients")
        if not poly_eq(poly, coeffs):
            return False, "jury_deg1 polynomial mismatch", "skipped"
        ok = check_jury_deg1(coeffs[0], coeffs[1])
        n_stat = "skipped"
        if native is not None:
            rc = native.jury_deg1_rat(coeffs[0], coeffs[1])
            if rc in (PROBCERT_OK, PROBCERT_REJECT):
                n_stat = "agree" if ((rc == PROBCERT_OK) == ok) else "MISMATCH"
                if n_stat == "MISMATCH":
                    return False, "native/python jury_deg1 disagreement", n_stat
            elif rc == PROBCERT_ERR_OVERFLOW:
                n_stat = "overflow_fallback"
        return (ok, "ok" if ok else "jury_deg1 failed (pole inside or on unit circle)", n_stat)

    if kind == "jury_deg2":
        check_exact_keys(zf, {"kind", "coeffs"}, ctx="jury_deg2")
        coeffs = parse_rat_poly(zf["coeffs"], "coeffs")
        if len(coeffs) != 3:
            raise ProbCertSchemaError("jury_deg2 requires exactly 3 coefficients")
        if not poly_eq(poly, coeffs):
            return False, "jury_deg2 polynomial mismatch", "skipped"
        ok = check_jury_deg2(coeffs[0], coeffs[1], coeffs[2])
        n_stat = "skipped"
        if native is not None:
            rc = native.jury_deg2_rat(coeffs[0], coeffs[1], coeffs[2])
            if rc in (PROBCERT_OK, PROBCERT_REJECT):
                n_stat = "agree" if ((rc == PROBCERT_OK) == ok) else "MISMATCH"
                if n_stat == "MISMATCH":
                    return False, "native/python jury_deg2 disagreement", n_stat
            elif rc == PROBCERT_ERR_OVERFLOW:
                n_stat = "overflow_fallback"
        return (ok, "ok" if ok else "jury_deg2 failed (pole inside or on unit circle)", n_stat)

    if kind == "dilated_bezoutian":
        check_exact_keys(zf, {"kind", "degree", "r", "scale", "U", "D"}, ctx="dilated_bezoutian")
        d = parse_strict_int(zf["degree"], "degree")
        if d <= 0 or d > MAX_MATRIX_DIM:
            raise ProbCertSchemaError(f"dilated_bezoutian degree out of range: {d}")
        r = to_frac(zf["r"])
        scale = to_frac(zf["scale"])
        U = parse_rat_matrix(zf["U"], d, d, "U")
        D = parse_rat_poly(zf["D"], "D")
        if len(D) != d:
            raise ProbCertSchemaError(f"D length must equal degree {d}")
        ok = verify_bezoutian_udut(poly, d, r, scale, U, D)
        n_stat = "skipped"
        if native is not None and r > 1 and scale > 0 and len(poly) <= d + 1:
            c_rat = dilated_coeffs(poly, d, r, scale)
            if all(v.denominator == 1 for v in c_rat):
                rc = native.check_bezoutian_udut_rat([v.numerator for v in c_rat], d, U, D)
                if rc in (PROBCERT_OK, PROBCERT_REJECT):
                    n_stat = "agree" if ((rc == PROBCERT_OK) == ok) else "MISMATCH"
                    if n_stat == "MISMATCH":
                        return False, "native/python dilated_bezoutian disagreement", n_stat
                elif rc == PROBCERT_ERR_OVERFLOW:
                    n_stat = "overflow_fallback"
        return (ok, "ok" if ok else "dilated_bezoutian U D U^T verification failed", n_stat)

    if kind == "mul":
        check_exact_keys(zf, {"kind", "p1", "p2", "c1", "c2"}, ctx="mul")
        p1 = parse_rat_poly(zf["p1"], "p1")
        p2 = parse_rat_poly(zf["p2"], "p2")
        if not poly_eq(poly, poly_mul(p1, p2)):
            return False, "factorized mul polynomial product mismatch", "skipped"
        ok1, msg1, ns1 = _check_zero_free(p1, zf["c1"], native)
        if not ok1:
            return False, f"left factor failed: {msg1}", ns1
        ok2, msg2, ns2 = _check_zero_free(p2, zf["c2"], native)
        if not ok2:
            return False, f"right factor failed: {msg2}", ns2
        n_stat = "agree" if ("agree" in (ns1, ns2)) else "skipped"
        return True, "ok", n_stat

    raise ProbCertSchemaError(f"Unknown ZeroFreeCert kind: {kind!r}")


def verify_payload(
    payload: Any,
    use_native: bool = True,
) -> CheckVerdict:
    """Strictly verify a bare ProbCert payload dict (mirrors Lean's `checkProbCert`)."""
    if not isinstance(payload, dict) or "cert_type" not in payload:
        return CheckVerdict(False, "Payload must be a JSON object with 'cert_type'", "unknown", "")

    cert_type = payload["cert_type"]
    if not isinstance(cert_type, str):
        return CheckVerdict(False, "cert_type must be a string", "unknown", "")

    digest = canonical_sha256(payload)
    native = get_native_core(required=False) if use_native else None

    try:
        if cert_type == "fixed_point":
            check_exact_keys(
                payload,
                {"cert_type", "A", "B", "P", "Q", "zf", "require_norm"},
                ctx="fixed_point",
            )
            A = parse_rat_poly(payload["A"], "A")
            B = parse_rat_poly(payload["B"], "B")
            P = parse_rat_poly(payload["P"], "P")
            Q = parse_rat_poly(payload["Q"], "Q")
            require_norm = parse_strict_bool(payload["require_norm"], "require_norm")

            bellman_ok = poly_eq(poly_mul(A, P), poly_mul(B, Q))
            n_stat = "skipped"
            if native is not None:
                rc = native.bellman_check_rat(A, B, P, Q)
                if rc in (PROBCERT_OK, PROBCERT_REJECT):
                    if (rc == PROBCERT_OK) != bellman_ok:
                        return CheckVerdict(False, "native/python Bellman check disagreement", cert_type, digest, "MISMATCH")
                    n_stat = "agree"
                elif rc == PROBCERT_ERR_OVERFLOW:
                    n_stat = "overflow_fallback"
            if not bellman_ok:
                return CheckVerdict(False, "Bellman algebraic residual A*P - B*Q is nonzero", cert_type, digest, n_stat)

            zf_ok, zf_msg, zf_ns = _check_zero_free(Q, payload["zf"], native)
            if zf_ns == "MISMATCH":
                return CheckVerdict(False, zf_msg, cert_type, digest, "MISMATCH")
            if not zf_ok:
                return CheckVerdict(False, f"Denominator unit-disk zero-freeness failed: {zf_msg}", cert_type, digest, zf_ns)

            if require_norm and poly_eval(P, Fraction(1)) != poly_eval(Q, Fraction(1)):
                return CheckVerdict(False, "Normalization failed: P(1) != Q(1)", cert_type, digest, n_stat)
            final_ns = "agree" if ("agree" in (n_stat, zf_ns)) else n_stat
            return CheckVerdict(True, "verified", cert_type, digest, final_ns)

        if cert_type == "kernel_equiv":
            check_exact_keys(payload, {"cert_type", "K1", "K2"}, ctx="kernel_equiv")
            K1 = payload["K1"]
            K2 = payload["K2"]
            check_exact_keys(K1, {"num", "den"}, ctx="K1")
            check_exact_keys(K2, {"num", "den"}, ctx="K2")
            p1 = parse_biv_poly(K1["num"], "K1.num")
            q1 = parse_biv_poly(K1["den"], "K1.den")
            p2 = parse_biv_poly(K2["num"], "K2.num")
            q2 = parse_biv_poly(K2["den"], "K2.den")
            ok = biv_eq(biv_mul(p1, q2), biv_mul(p2, q1))
            n_stat = "skipped"
            if native is not None:
                rc = native.biv_kernel_equiv_rat(p1, q1, p2, q2)
                if rc in (PROBCERT_OK, PROBCERT_REJECT):
                    if (rc == PROBCERT_OK) != ok:
                        return CheckVerdict(False, "native/python kernel_equiv disagreement", cert_type, digest, "MISMATCH")
                    n_stat = "agree"
                elif rc == PROBCERT_ERR_OVERFLOW:
                    n_stat = "overflow_fallback"
            return CheckVerdict(ok, "verified" if ok else "Kernel cross-multiplication P1*Q2 != P2*Q1", cert_type, digest, n_stat)

        if cert_type == "bayes_posterior":
            check_exact_keys(
                payload,
                {"cert_type", "P_obs", "Q_obs", "P_post", "Q_post", "zf_obs", "zf_post"},
                ctx="bayes_posterior",
            )
            P_obs = parse_rat_poly(payload["P_obs"], "P_obs")
            Q_obs = parse_rat_poly(payload["Q_obs"], "Q_obs")
            P_post = parse_rat_poly(payload["P_post"], "P_post")
            Q_post = parse_rat_poly(payload["Q_post"], "Q_post")
            p1 = poly_eval(P_obs, Fraction(1))
            q1 = poly_eval(Q_obs, Fraction(1))
            if p1 * q1 <= 0:
                return CheckVerdict(False, "Bayesian evidence O_obs(1) <= 0 (zero or negative evidence)", cert_type, digest)
            ok_obs, msg_obs, ns_obs = _check_zero_free(Q_obs, payload["zf_obs"], native)
            if not ok_obs:
                return CheckVerdict(False, f"Observed denominator zero-free failed: {msg_obs}", cert_type, digest, ns_obs)
            ok_post, msg_post, ns_post = _check_zero_free(Q_post, payload["zf_post"], native)
            if not ok_post:
                return CheckVerdict(False, f"Posterior denominator zero-free failed: {msg_post}", cert_type, digest, ns_post)
            bayes_num = poly_scale(q1, P_obs)
            bayes_den = poly_scale(p1, Q_obs)
            if not poly_eq(poly_mul(P_post, bayes_den), poly_mul(bayes_num, Q_post)):
                return CheckVerdict(False, "Posterior does not match normalized O_obs(z)/O_obs(1)", cert_type, digest)
            if poly_eval(P_post, Fraction(1)) != poly_eval(Q_post, Fraction(1)):
                return CheckVerdict(False, "Posterior normalization P_post(1) != Q_post(1)", cert_type, digest)
            final_ns = "agree" if ("agree" in (ns_obs, ns_post)) else "skipped"
            return CheckVerdict(True, "verified", cert_type, digest, final_ns)

        if cert_type == "quantum_ofps2":
            check_exact_keys(payload, {"cert_type", "M", "P_out", "require_norm"}, ctx="quantum_ofps2")
            M = parse_rat_matrix(payload["M"], 2, 2, "M")
            P_out = parse_rat_poly(payload["P_out"], "P_out")
            require_norm = parse_strict_bool(payload["require_norm"], "require_norm")
            cp = _char_poly_mat2(M)
            ok = check_jury_deg2(cp[0], cp[1], cp[2])
            n_stat = "skipped"
            if native is not None:
                rc = native.jury_deg2_rat(cp[0], cp[1], cp[2])
                if rc in (PROBCERT_OK, PROBCERT_REJECT):
                    if (rc == PROBCERT_OK) != ok:
                        return CheckVerdict(False, "native/python quantum_ofps2 disagreement", cert_type, digest, "MISMATCH")
                    n_stat = "agree"
                elif rc == PROBCERT_ERR_OVERFLOW:
                    n_stat = "overflow_fallback"
            if not ok:
                return CheckVerdict(False, "det(I - z M) fails unit-disk Jury deg-2 stability", cert_type, digest, n_stat)
            if require_norm and poly_eval(P_out, Fraction(1)) != poly_eval(cp, Fraction(1)):
                return CheckVerdict(False, "Quantum OFPS trace normalization P_out(1) != det(I - M)", cert_type, digest, n_stat)
            return CheckVerdict(True, "verified", cert_type, digest, n_stat)

        if cert_type == "quantum_ofps3":
            check_exact_keys(payload, {"cert_type", "M", "r", "scale", "U", "D"}, ctx="quantum_ofps3")
            M = parse_rat_matrix(payload["M"], 3, 3, "M")
            cp = _char_poly_mat3(M)
            zf_obj = {
                "kind": "dilated_bezoutian",
                "degree": 3,
                "r": payload["r"],
                "scale": payload["scale"],
                "U": payload["U"],
                "D": payload["D"],
            }
            ok, msg, ns = _check_zero_free(cp, zf_obj, native)
            return CheckVerdict(ok, "verified" if ok else f"quantum_ofps3 Bezoutian failed: {msg}", cert_type, digest, ns)

        if cert_type == "exp_tail":
            check_exact_keys(
                payload,
                {"cert_type", "P", "Q", "degree", "r", "scale", "U", "D", "N", "bound"},
                ctx="exp_tail",
            )
            P = parse_rat_poly(payload["P"], "P")
            Q = parse_rat_poly(payload["Q"], "Q")
            d = parse_strict_int(payload["degree"], "degree")
            r = to_frac(payload["r"])
            N = parse_strict_int(payload["N"], "N")
            bound = to_frac(payload["bound"])
            if N < 0:
                return CheckVerdict(False, "Tail threshold N must be nonnegative", cert_type, digest)
            if r <= 1:
                return CheckVerdict(False, "Dilation radius r must satisfy r > 1", cert_type, digest)
            zf_obj = {
                "kind": "dilated_bezoutian",
                "degree": d,
                "r": payload["r"],
                "scale": payload["scale"],
                "U": payload["U"],
                "D": payload["D"],
            }
            ok_zf, msg_zf, ns = _check_zero_free(Q, zf_obj, native)
            if not ok_zf:
                return CheckVerdict(False, f"Tail radius zero-freeness failed: {msg_zf}", cert_type, digest, ns)
            qr = poly_eval(Q, r)
            if qr <= 0:
                return CheckVerdict(False, "Q(r) must be strictly positive at tail radius r", cert_type, digest, ns)
            pr = poly_eval(P, r)
            if pr > bound * qr * (r**N):
                return CheckVerdict(False, "Claimed exponential tail bound is violated: O(r)/r^N > bound", cert_type, digest, ns)
            return CheckVerdict(True, "verified", cert_type, digest, ns)

        return CheckVerdict(False, f"Unknown cert_type: {cert_type!r}", cert_type, digest)

    except (ProbCertSchemaError, ValueError, ZeroDivisionError) as exc:
        return CheckVerdict(False, f"Schema/validation error: {exc}", cert_type, digest)


def verify_envelope(envelope: Any, use_native: bool = True) -> CheckVerdict:
    """Strictly verify a SHA-256-sealed ProbCert certificate envelope (fail-closed)."""
    try:
        check_exact_keys(
            envelope,
            {"schema_version", "payload", "sha256"},
            optional={"metadata"},
            ctx="envelope",
        )
    except ProbCertSchemaError as exc:
        return CheckVerdict(False, f"Envelope schema error: {exc}", "unknown", "")

    if envelope["schema_version"] != ENVELOPE_SCHEMA_VERSION:
        return CheckVerdict(
            False,
            f"Unsupported schema_version {envelope['schema_version']!r}",
            "unknown",
            "",
        )
    claimed_sha = envelope["sha256"]
    if not isinstance(claimed_sha, str) or len(claimed_sha) != 64:
        return CheckVerdict(False, "Envelope sha256 must be a 64-char hex string", "unknown", "")

    payload = envelope["payload"]
    actual_sha = canonical_sha256(payload)
    if claimed_sha != actual_sha:
        return CheckVerdict(
            False,
            f"Envelope SHA-256 tampering detected (claimed={claimed_sha[:12]}..., actual={actual_sha[:12]}...)",
            str(payload.get("cert_type", "unknown")) if isinstance(payload, dict) else "unknown",
            actual_sha,
        )

    native = get_native_core(required=False) if use_native else None
    if native is not None:
        from probcert.poly import canonical_json_bytes

        native_sha = native.sha256_hex(canonical_json_bytes(payload))
        if native_sha != actual_sha:
            return CheckVerdict(False, "Native/Python SHA-256 mismatch", "unknown", actual_sha, "MISMATCH")

    return verify_payload(payload, use_native=use_native)
