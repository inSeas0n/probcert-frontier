import ProbCert
open ProbCert

/-- NEG-04: Corrupted Bezoutian `U D U^T` diagonal (`D_0 = 2358` instead of `2359`)
    MUST be rejected by `checkDilatedBezoutian` on kernel elaboration. -/
theorem neg_04_bad_bezoutian_udut :
    checkDilatedBezoutian
      [qOfInt 8, qOfInt (-4), qOfInt 2, qOfInt (-1)]
      3 ⟨3, 2, by decide⟩ (qOfInt 8) deg3BezU
      [qOfInt 2358, ⟨1474375, 481, by decide⟩, qOfInt 3367] = true := by
  decide
