import ProbCert
open ProbCert

/-- NEG-03: Oscillating deg-2 denominator `Q(z) = 1 - z + 2z^2` (roots at `|z| = 1/sqrt(2) < 1`)
    MUST be rejected by `checkJuryDeg2` / `checkProbCert` on kernel elaboration. -/
theorem neg_03_oscillating_pole_inside :
    checkProbCert
      (.fixedPoint [qOne, qOfInt (-1), qOfInt 2] [qOfInt 2] [qOfInt 2] [qOne, qOfInt (-1), qOfInt 2]
        (.juryDeg2 qOne (qOfInt (-1)) (qOfInt 2)) true) = true := by
  decide
