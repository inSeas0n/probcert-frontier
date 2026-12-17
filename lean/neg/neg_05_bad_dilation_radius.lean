import ProbCert
open ProbCert

/-- NEG-05: Non-dilated radius `r = 1` (violates strict `r > 1` requirement)
    MUST be rejected by `checkDilatedBezoutian` on kernel elaboration. -/
theorem neg_05_bad_dilation_radius :
    checkDilatedBezoutian
      [qOfInt 8, qOfInt (-4), qOfInt 2, qOfInt (-1)]
      3 qOne (qOfInt 8) deg3BezU deg3BezD = true := by
  decide
