import ProbCert
open ProbCert

/-- NEG-07 (BUG3): Loop kernels agreeing pointwise at `u = 0` (`bug3K1` vs `bug3K2`)
    but diverging at `(1/2, 1/2)` MUST be rejected by `checkKernelEquiv` on kernel elaboration. -/
theorem neg_07_pointwise_only_kernel_equiv :
    checkProbCert (.kernelEquiv bug3K1 bug3K2) = true := by
  decide
