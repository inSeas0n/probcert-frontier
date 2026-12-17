"""Synthesizer, oscillating signed-l1, loop kernels, Bayes, quantum OFPS, exp-tail & DRed tests."""

from __future__ import annotations

from fractions import Fraction

from probcert.dred_cache import DAGNode, DRedLoopDAGCache
from probcert.ir import KernelSpec, LoopSpec
from probcert.kernel_equiv import certify_kernel_equivalence, compose_kernel_mixture
from probcert.poly import poly_eval
from probcert.quantum_ofps import certify_quantum_ofps
from probcert.shim import verify_certificate
from probcert.synthesizer import synthesize_bayes_posterior, synthesize_exp_tail, synthesize_fixed_point


def test_synthesizer_oscillating_signed_l1_deg2_deg3_deg4() -> None:
    cases = [
        ("osc_deg2", [Fraction(1), Fraction(-1, 2), Fraction(1, 4)], [Fraction(3, 4)], False),
        ("osc_deg3", [Fraction(1), Fraction(-1, 2), Fraction(3, 8), Fraction(-1, 8)], [Fraction(3, 4)], True),
        (
            "osc_deg4",
            [Fraction(1), Fraction(-1, 2), Fraction(1, 4), Fraction(-1, 8), Fraction(1, 16)],
            [Fraction(11, 16)],
            True,
        ),
    ]
    for name, a_poly, b_poly, pref_bez in cases:
        res = synthesize_fixed_point(
            LoopSpec(name=name, A=a_poly, B=b_poly, require_norm=True, signed=True),
            series_terms=14,
            prefer_bezoutian=pref_bez,
        )
        assert res.success is True, f"{name} failed: {res.reason}"
        assert res.series is not None
        assert any(c < 0 for c in res.series), f"{name} expected negative oscillating Taylor coefficient"
        assert res.envelope is not None
        verdict = verify_certificate(res.envelope, use_native=True)
        assert verdict.accepted is True


def test_synthesizer_rejects_bug1a_and_bug1b_with_counterexamples() -> None:
    # BUG1a: A = [1, -2], B = [0, 3] -> pole at z = 1/2 inside closed unit disk
    r1 = synthesize_fixed_point(
        LoopSpec(name="bug1a", A=[Fraction(1), Fraction(-2)], B=[Fraction(0), Fraction(3)], require_norm=False)
    )
    assert r1.success is False
    assert r1.counterexample is not None

    # BUG1b: A = [1, -1], B = [1] -> pole at z = 1 on unit circle
    r2 = synthesize_fixed_point(
        LoopSpec(name="bug1b", A=[Fraction(1), Fraction(-1)], B=[Fraction(1)], require_norm=False)
    )
    assert r2.success is False
    assert r2.counterexample is not None


def test_loop_kernel_composition_equivalence_and_bug3() -> None:
    # Kernel K(u, z) = 1 / (2 - z) + u*z / (2 - z) -> composed with mixture 1/2 at u=0, 1/2 at u=1
    k = KernelSpec(
        name="simple_kernel",
        num=[[Fraction(1)], [Fraction(0), Fraction(1)]],
        den=[[Fraction(2), Fraction(-1)]],
    )
    p_comp, q_comp = compose_kernel_mixture(k, [(Fraction(1, 2), Fraction(0)), (Fraction(1, 2), Fraction(1))])
    # Expected: (1/2)/(2-z) + (1/2)(1+z)/(2-z) = (1 + z/2)/(2-z) -> at z=1: (3/2)/1 = 3/2
    assert poly_eval(p_comp, Fraction(1)) / poly_eval(q_comp, Fraction(1)) == Fraction(3, 2)

    # BUG3 separation
    k1 = KernelSpec(name="K1", num=[[Fraction(1)]], den=[[Fraction(1)], [Fraction(0), Fraction(-1)]])
    k2 = KernelSpec(name="K2", num=[[Fraction(1)]], den=[[Fraction(1)], [Fraction(-1)]])
    res = certify_kernel_equivalence(k1, k2)
    assert res.equivalent is False
    assert res.counterexample is not None


def test_bayes_posterior_and_bug4_rejection() -> None:
    ok = synthesize_bayes_posterior([Fraction(0), Fraction(0), Fraction(1, 4)], [Fraction(2), Fraction(-1)])
    assert ok.success is True
    assert ok.moments is not None
    assert ok.moments["mean"] == Fraction(3)
    assert ok.envelope is not None
    assert verify_certificate(ok.envelope, use_native=True).accepted is True

    bad = synthesize_bayes_posterior([Fraction(0)], [Fraction(2), Fraction(-1)])
    assert bad.success is False


def test_quantum_ofps_2x2_3x3_and_exp_tail() -> None:
    q2 = certify_quantum_ofps(
        [[Fraction(1, 3), Fraction(1, 5)], [Fraction(-1, 5), Fraction(1, 3)]],
        P_out=[Fraction(109, 225)],
        require_norm=True,
    )
    assert q2.certified is True
    assert q2.envelope is not None
    assert verify_certificate(q2.envelope, use_native=True).accepted is True

    q3 = certify_quantum_ofps(
        [
            [Fraction(1, 2), Fraction(-1, 4), Fraction(1, 8)],
            [Fraction(1), Fraction(0), Fraction(0)],
            [Fraction(0), Fraction(1), Fraction(0)],
        ],
        P_out=[Fraction(5, 8)],
        require_norm=True,
    )
    assert q3.certified is True
    assert q3.envelope is not None
    assert verify_certificate(q3.envelope, use_native=True).accepted is True

    q_bad = certify_quantum_ofps([[Fraction(3, 2), Fraction(0)], [Fraction(0), Fraction(1, 2)]])
    assert q_bad.certified is False

    tail = synthesize_exp_tail([Fraction(1)], [Fraction(2), Fraction(-1)], N=10)
    assert tail.success is True
    assert tail.envelope is not None
    assert verify_certificate(tail.envelope, use_native=True).accepted is True
    bound = Fraction(*tail.envelope["payload"]["bound"])
    assert Fraction(1, 2) ** 10 <= bound


def test_dred_32_node_dag_zero_stale_incremental_recert() -> None:
    dag = DRedLoopDAGCache()
    for b in range(8):
        prev: str | None = None
        for s in range(4):
            nid = f"b{b}_s{s}"
            p = Fraction(1 + ((b + s) % 3), 5)
            dag.add_node(DAGNode(nid, [Fraction(1), -p], [Fraction(1) - p], [prev] if prev else []))
            prev = nid
    certs = dag.certify_all()
    assert len(certs) == 32

    st_leaf = dag.update_node_incremental(
        "b0_s3", [Fraction(1), Fraction(-1, 4)], [Fraction(3, 4)], audit_against_scratch=True
    )
    assert st_leaf.recertified_count == 1
    assert st_leaf.cache_hits == 31
    assert st_leaf.closed_verified is True
    assert st_leaf.stale_count == 0

    st_root = dag.update_node_incremental(
        "b0_s0", [Fraction(1), Fraction(-2, 7)], [Fraction(5, 7)], audit_against_scratch=True
    )
    assert st_root.recertified_count == 4
    assert st_root.cache_hits == 28
    assert st_root.closed_verified is True
    assert st_root.stale_count == 0
