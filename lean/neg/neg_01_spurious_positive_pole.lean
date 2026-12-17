import ProbCert
open ProbCert

/-- NEG-01 (BUG1a): Spurious inside-disk pole `Q(z) = 1 - 2z`
    (pole at `z = 1/2`) MUST be rejected by `checkProbCert` on kernel elaboration. -/
theorem neg_01_spurious_positive_pole :
    checkProbCert
      (.fixedPoint bug1aA bug1aB bug1aPFake bug1aQFake
        (.juryDeg1 qOne (qOfInt (-2))) false) = true := by
  decide
