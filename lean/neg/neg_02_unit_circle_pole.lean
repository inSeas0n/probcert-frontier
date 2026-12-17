import ProbCert
open ProbCert

/-- NEG-02 (BUG1b): Unit-circle pole `Q(z) = 1 - z` (pole at `z = 1`)
    MUST be rejected by `checkProbCert` on kernel elaboration. -/
theorem neg_02_unit_circle_pole :
    checkProbCert
      (.fixedPoint [qOne, qOfInt (-1)] [qOne] [qOne] [qOne, qOfInt (-1)]
        (.juryDeg1 qOne (qOfInt (-1))) false) = true := by
  decide
