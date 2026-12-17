import ProbCert
open ProbCert

/-- NEG-10: Overly tight (false) exponential tail bound (`1/1000 < 128/729 = O(3/2)/(3/2)^6`)
    MUST be rejected by `checkProbCert` on kernel elaboration. -/
theorem neg_10_invalid_exp_tail_bound :
    checkProbCert
      (.expTail [qOne] [qOfInt 2, qOfInt (-1)] 1 ⟨3, 2, by decide⟩ (qOfInt 2)
        [[qOne]] [qOfInt 7] 6 ⟨1, 1000, by decide⟩) = true := by
  decide
