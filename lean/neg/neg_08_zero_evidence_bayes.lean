import ProbCert
open ProbCert

/-- NEG-08 (BUG4): Zero-evidence Bayesian conditioning (`O_obs(1) = 0`)
    MUST be rejected by `checkProbCert` on kernel elaboration. -/
theorem neg_08_zero_evidence_bayes :
    checkProbCert
      (.bayesPosterior
        [qZero] [qOfInt 2, qOfInt (-1)]
        [qZero] [qOfInt 2, qOfInt (-1)]
        (.juryDeg1 (qOfInt 2) (qOfInt (-1)))
        (.juryDeg1 (qOfInt 2) (qOfInt (-1)))) = true := by
  decide
