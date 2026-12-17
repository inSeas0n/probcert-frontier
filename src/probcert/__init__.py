"""ProbCert v1.0.0 — Proof-Carrying Exact Probabilistic Loop Kernels & Dilated Bezoutian Certifier."""

from probcert.checker import CheckVerdict, verify_envelope, verify_payload
from probcert.dred_cache import DAGNode, DRedLoopDAGCache, DRedUpdateStats
from probcert.ir import ENVELOPE_SCHEMA_VERSION, KernelSpec, LoopSpec, ProbCertSchemaError
from probcert.kernel_equiv import KernelEquivResult, certify_kernel_equivalence, compose_kernel_mixture
from probcert.quantum_ofps import QuantumOFPSResult, certify_quantum_ofps, char_poly_I_minus_zM
from probcert.shim import (
    certify_posterior,
    certify_quantum_loop,
    infer_exact,
    parse_python_prob_loop,
    verify_certificate,
    verify_equivalence,
)
from probcert.synthesizer import (
    SynthesisResult,
    synthesize_bayes_posterior,
    synthesize_dilated_bezoutian,
    synthesize_exp_tail,
    synthesize_fixed_point,
)
from probcert.verify import verify_4way_golden_parity

__version__ = "1.0.0"

__all__ = [
    "ENVELOPE_SCHEMA_VERSION",
    "CheckVerdict",
    "DAGNode",
    "DRedLoopDAGCache",
    "DRedUpdateStats",
    "KernelEquivResult",
    "KernelSpec",
    "LoopSpec",
    "ProbCertSchemaError",
    "QuantumOFPSResult",
    "SynthesisResult",
    "__version__",
    "certify_kernel_equivalence",
    "certify_posterior",
    "certify_quantum_loop",
    "certify_quantum_ofps",
    "char_poly_I_minus_zM",
    "compose_kernel_mixture",
    "infer_exact",
    "parse_python_prob_loop",
    "synthesize_bayes_posterior",
    "synthesize_dilated_bezoutian",
    "synthesize_exp_tail",
    "synthesize_fixed_point",
    "verify_4way_golden_parity",
    "verify_certificate",
    "verify_envelope",
    "verify_equivalence",
    "verify_payload",
]
