/-
  ProbCert v1.0.0 — Axiom Audit Driver (`VerifyAxioms.lean`)
  Prints the exact axiom dependencies of every public theorem across all 5 modules.
  Gate: 0 sorryAx, 0 Lean.ofReduceBool, 0 Lean.trustCompiler, 0 Classical.choice, 0 custom axioms.
-/

import ProbCert

-- Constructive 0-Classical.choice Decidable Core
#print axioms ProbCert.qOfInt
#print axioms ProbCert.qInv
#print axioms ProbCert.qDiv
#print axioms ProbCert.qReduce
#print axioms ProbCert.checkBellmanResidual
#print axioms ProbCert.checkJuryDeg1
#print axioms ProbCert.checkJuryDeg2
#print axioms ProbCert.checkDilatedBezoutian
#print axioms ProbCert.checkZeroFreeCert
#print axioms ProbCert.checkKernelEquiv
#print axioms ProbCert.checkBayesEvidence
#print axioms ProbCert.checkQuantumOFPS2
#print axioms ProbCert.checkProbCert
#print axioms ProbCert.seriesUnroll
#print axioms ProbCert.evalSeriesReduced
#print axioms ProbCert.evalMomentsReduced
#print axioms ProbCert.checkDRedClosed
#print axioms ProbCert.dredPropagate

-- Module 1: SignedFixedPointsAndL1
#print axioms ProbCert.qEq_reduce
#print axioms ProbCert.polyEval_add
#print axioms ProbCert.polyEval_mul
#print axioms ProbCert.polyEqb_eval_sound
#print axioms ProbCert.bellman_residual_sound
#print axioms ProbCert.signed_l1_contraction_uniqueness
#print axioms ProbCert.signed_l1_exit_uniqueness
#print axioms ProbCert.pc1b_oscillating_signed_negative_coeff
#print axioms ProbCert.bug1a_spurious_positive_pole_witness
#print axioms ProbCert.bug1b_unit_circle_pole_witness

-- Module 2: SchurCohnBezoutianZeroFree
#print axioms ProbCert.qcNormSq_mul
#print axioms ProbCert.qcPolyEval_mul
#print axioms ProbCert.unit_disk_zero_free_mul
#print axioms ProbCert.jury_deg1_unit_disk_zero_free
#print axioms ProbCert.jury_deg2_unit_disk_zero_free
#print axioms ProbCert.schur_cohn_bezoutian_identity
#print axioms ProbCert.bezoutian_udut_quadratic_lower_bound
#print axioms ProbCert.checkDilatedBezoutian_lower_bound
#print axioms ProbCert.checkDilatedBezoutian_unit_disk_zero_free
#print axioms ProbCert.polydisk_diag_dom_zero_free

-- Module 3: LoopKernelsAndEquivalence
#print axioms ProbCert.bivEval_mul
#print axioms ProbCert.bivEvalComplex_mul
#print axioms ProbCert.bivEqb_eval_sound
#print axioms ProbCert.bivEqb_evalComplex_sound
#print axioms ProbCert.composeKernelRat_eval_eq_sum
#print axioms ProbCert.evalMixtureSum_append
#print axioms ProbCert.evalMixtureSum_scale
#print axioms ProbCert.polyEval_substHomogAux
#print axioms ProbCert.kernel_equiv_cross_mul_sound
#print axioms ProbCert.kernel_equiv_complex_sound
#print axioms ProbCert.kernel_equiv_quotient_sound
#print axioms ProbCert.kernel_equiv_all_inputs_sound
#print axioms ProbCert.bug3_pointwise_vs_all_inputs_separation

-- Module 4: BayesianConditioningAndQuantumOFPS
#print axioms ProbCert.checkBayesEvidence_pos
#print axioms ProbCert.bayes_posterior_normalized
#print axioms ProbCert.bayes_posterior_pointwise
#print axioms ProbCert.bug4_zero_evidence_rejection
#print axioms ProbCert.firstMoment_normalized_eq
#print axioms ProbCert.geometric_exact_moments
#print axioms ProbCert.charPolyIminusZ2_eq_det
#print axioms ProbCert.quantum_ofps2_unit_disk_zero_free
#print axioms ProbCert.quantum_ofps3_unit_disk_zero_free
#print axioms ProbCert.quantum_ofps2_concrete_witness
#print axioms ProbCert.exponential_tail_scaled_le
#print axioms ProbCert.exponential_tail_bound_of_pgf_cap
#print axioms ProbCert.pc5_geometric_tail_concrete_witness
#print axioms ProbCert.bug5_pole_radius_witness
#print axioms ProbCert.isDRedClosed_of_decidable
#print axioms ProbCert.dred_incremental_recert_sound
#print axioms ProbCert.checkDRedClosed_sound

-- Module 5: CertificateCheckerAndSoundness
#print axioms ProbCert.checkZeroFreeCert_sound
#print axioms ProbCert.checkProbCert_sound
#print axioms ProbCert.witness_geoHalf_valid
#print axioms ProbCert.witness_oscSignedDeg2_valid
#print axioms ProbCert.witness_oscSignedDeg3Bezoutian_valid
#print axioms ProbCert.witness_kernelEquiv_valid
#print axioms ProbCert.witness_bayesCondGe2_valid
#print axioms ProbCert.witness_quantumOFPS2_valid
#print axioms ProbCert.witness_quantumOFPS3_valid
#print axioms ProbCert.witness_expTailGeoHalf_valid
