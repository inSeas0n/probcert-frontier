import ProbCert
open ProbCert

/-- NEG-06: Nonzero Bellman algebraic residual (`A*P ≠ B*Q`)
    MUST be rejected by `checkProbCert` on kernel elaboration. -/
theorem neg_06_nonzero_bellman_residual :
    checkProbCert
      (.fixedPoint
        [qOne, ⟨-1, 2, by decide⟩]
        [⟨1, 3, by decide⟩]
        [qOne]
        [qOfInt 2, qOfInt (-1)]
        (.juryDeg1 (qOfInt 2) (qOfInt (-1)))
        true) = true := by
  decide
