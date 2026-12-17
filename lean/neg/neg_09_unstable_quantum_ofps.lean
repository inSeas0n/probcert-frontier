import ProbCert
open ProbCert

/-- NEG-09: Unstable 2×2 quantum continuation operator (`M = [[3/2, 0], [0, 1/2]]`,
    root at `z = 2/3 < 1`) MUST be rejected by `checkQuantumOFPS2` on kernel elaboration. -/
theorem neg_09_unstable_quantum_ofps :
    checkProbCert
      (.quantumOFPS2
        { m00 := ⟨3, 2, by decide⟩, m01 := qZero, m10 := qZero, m11 := ⟨1, 2, by decide⟩ }
        [qOne] false) = true := by
  decide
