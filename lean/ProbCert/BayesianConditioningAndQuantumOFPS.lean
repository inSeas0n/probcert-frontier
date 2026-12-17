/-
  ProbCert v1.0.0 — Module 4: BayesianConditioningAndQuantumOFPS
  Pure Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 Classical.choice, 0 native_decide).

  Formalizes:
  1. PC4a: Exact Bayesian conditioning normalization (`O_obs(1) > 0`), posterior
     rational invariant `O_post(z) = O_obs(z) / O_obs(1)`, zero-evidence rejection
     witness (BUG4), exact rational factorial moments `O'(1)`, `O''(1)`, `Var[X]`,
     and universal symbolic proof of exact geometric moments for all `p ≠ 1`.
  2. PC4b: Classical–quantum homogeneous OFPS `det(I - z M_cont)` unit-disk
     stability for `2×2` matrices (via Jury degree-2) and `3×3` matrices (via
     arbitrary-degree Dilated Schur–Cohn–Bezoutian), with exact complex
     determinant polynomial identity `qcPolyEval (charPolyIminusZ M) z = det(I - z M)`.
  3. PC5: Exact exponential tail bound `Pr[X ≥ N] ≤ O(r) / r^N` for arbitrary
     nonnegative probability mass sequences and any radius `r > 1`, plus pole
     rejection witness (BUG5).
  4. Incremental `DRed` loop-DAG re-certification soundness: proving zero stale
     certificates when dirty-set closure covers all transitively affected loops.
-/

import ProbCert.SignedFixedPointsAndL1
import ProbCert.SchurCohnBezoutianZeroFree
import ProbCert.LoopKernelsAndEquivalence

namespace ProbCert

/-! ## Section 1: PC4a — Exact Bayesian Conditioning & Factorial Moments -/

/-- Decidable evidence positivity check for Bayesian conditioning `O_obs(z) = P(z) / Q(z)`:
    requires `Q(1) ≠ 0` and `P(1) / Q(1) > 0`, i.e., `P(1) * Q(1) > 0`. -/
def checkBayesEvidence (P Qp : RatPoly) : Bool :=
  qLtb qZero (qMul (polyEval P qOne) (polyEval Qp qOne))

/-- Normalized posterior numerator `P_post(z) = Q_obs(1) * P_obs(z)`. -/
def bayesPostNum (P Qp : RatPoly) : RatPoly :=
  polyScale (polyEval Qp qOne) P

/-- Normalized posterior denominator `Q_post(z) = P_obs(1) * Q_obs(z)`. -/
def bayesPostDen (P Qp : RatPoly) : RatPoly :=
  polyScale (polyEval P qOne) Qp

theorem checkBayesEvidence_nonzero (P Qp : RatPoly) (h : checkBayesEvidence P Qp = true) :
    (polyEval P qOne).num ≠ 0 ∧ (polyEval Qp qOne).num ≠ 0 := by
  unfold checkBayesEvidence at h
  rw [qLtb_true_iff] at h
  unfold qLt qZero qOfInt qMul at h
  dsimp only at h
  constructor
  · intro hp
    rw [hp, Int.zero_mul] at h
    omega
  · intro hq
    rw [hq, Int.mul_zero] at h
    omega

theorem checkBayesEvidence_pos (P Qp : RatPoly) (h : checkBayesEvidence P Qp = true) :
    qLt qZero (qDiv (polyEval P qOne) (polyEval Qp qOne) (checkBayesEvidence_nonzero P Qp h).2) := by
  have hmul : qLt qZero (qMul (polyEval P qOne) (polyEval Qp qOne)) := by
    unfold checkBayesEvidence at h
    exact (qLtb_true_iff _ _).mp h
  have hq := (checkBayesEvidence_nonzero P Qp h).2
  unfold qDiv qInv
  unfold qLt qMul qZero qOfInt at hmul ⊢
  dsimp only at hmul ⊢
  split
  · next hpos =>
    dsimp only
    have hq_pos : 0 < (polyEval Qp qOne).num := hpos
    have hp_pos : 0 < (polyEval P qOne).num := by
      by_cases hp : 0 < (polyEval P qOne).num
      · exact hp
      · have hle : (polyEval P qOne).num * (polyEval Qp qOne).num ≤ 0 := by
          have := Int.mul_le_mul_of_nonneg_right (show (polyEval P qOne).num ≤ 0 by omega) (Int.le_of_lt hq_pos)
          simp only [Int.zero_mul] at this
          exact this
        omega
    have h1 : 0 < (polyEval P qOne).num * (polyEval Qp qOne).den := Int.mul_pos hp_pos (polyEval Qp qOne).den_pos
    omega
  · next hnotpos =>
    dsimp only
    have hq_neg : (polyEval Qp qOne).num < 0 := by omega
    have hp_neg : (polyEval P qOne).num < 0 := by
      by_cases hp : (polyEval P qOne).num < 0
      · exact hp
      · have hge : 0 ≤ (polyEval P qOne).num := by omega
        have hle : (polyEval P qOne).num * (polyEval Qp qOne).num ≤ 0 := by
          have := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hq_neg) hge
          simp only [Int.mul_zero] at this
          exact this
        omega
    have h1 : 0 < (-(polyEval P qOne).num) * (polyEval Qp qOne).den :=
      Int.mul_pos (by omega) (polyEval Qp qOne).den_pos
    have h2 : (polyEval P qOne).num * -(polyEval Qp qOne).den =
              -((polyEval P qOne).num * (polyEval Qp qOne).den) := Int.mul_neg _ _
    have h3 : (-(polyEval P qOne).num) * (polyEval Qp qOne).den =
              -((polyEval P qOne).num * (polyEval Qp qOne).den) := Int.neg_mul _ _
    omega

/-- PC4a (Exact Bayesian Posterior Normalization):
    When `O_obs(1) > 0`, the posterior `(P_post, Q_post)` satisfies:
    1. `Q_post(1) ≠ 0`,
    2. `O_post(1) = P_post(1) / Q_post(1) = 1`, and
    3. For every `z : Q` with `Q_obs(z) ≠ 0`, `O_post(z) = O_obs(z) / O_obs(1)`. -/
theorem bayes_posterior_normalized (P Qp : RatPoly) (h : checkBayesEvidence P Qp = true) :
    ∃ (hqPost1 : (polyEval (bayesPostDen P Qp) qOne).num ≠ 0),
      qEq (qDiv (polyEval (bayesPostNum P Qp) qOne)
                (polyEval (bayesPostDen P Qp) qOne) hqPost1) qOne := by
  have hnz := checkBayesEvidence_nonzero P Qp h
  have hden_eq : qEq (polyEval (bayesPostDen P Qp) qOne)
                     (qMul (polyEval P qOne) (polyEval Qp qOne)) :=
    polyEval_scale (polyEval P qOne) Qp qOne
  have hden_nz : (polyEval (bayesPostDen P Qp) qOne).num ≠ 0 :=
    qEq_num_ne_zero (qEq_symm hden_eq) (qMul_ne_zero hnz.1 hnz.2)
  refine ⟨hden_nz, ?_⟩
  have hnum_eq : qEq (polyEval (bayesPostNum P Qp) qOne)
                     (qMul (polyEval Qp qOne) (polyEval P qOne)) :=
    polyEval_scale (polyEval Qp qOne) P qOne
  have hsame : qEq (polyEval (bayesPostNum P Qp) qOne) (polyEval (bayesPostDen P Qp) qOne) :=
    qEq_trans hnum_eq (qEq_trans (qMul_comm _ _) (qEq_symm hden_eq))
  have h1 : qEq (qDiv (polyEval (bayesPostNum P Qp) qOne)
                      (polyEval (bayesPostDen P Qp) qOne) hden_nz)
                (qDiv qOne qOne (by decide)) :=
    (qDiv_eq_iff_cross_mul _ _ qOne qOne hden_nz (by decide)).mpr
      (qEq_trans (qMul_one_right _) (qEq_trans hsame (qEq_symm (qMul_one_left _))))
  exact qEq_trans h1 (by unfold qDiv qInv qOne qOfInt; decide)

theorem bayes_posterior_pointwise (P Qp : RatPoly) (h : checkBayesEvidence P Qp = true)
    (z : Q) (hqz : (polyEval Qp z).num ≠ 0) :
    let hnz := checkBayesEvidence_nonzero P Qp h
    let hPostDenZ : (polyEval (bayesPostDen P Qp) z).num ≠ 0 :=
      qEq_num_ne_zero (qEq_symm (polyEval_scale (polyEval P qOne) Qp z)) (qMul_ne_zero hnz.1 hqz)
    let hEvNz : (qDiv (polyEval P qOne) (polyEval Qp qOne) hnz.2).num ≠ 0 :=
      qMul_ne_zero hnz.1 (by
        unfold qInv; split
        · dsimp only; exact Int.ne_of_gt (polyEval Qp qOne).den_pos
        · dsimp only; have hd := (polyEval Qp qOne).den_pos; omega)
    qEq (qDiv (polyEval (bayesPostNum P Qp) z) (polyEval (bayesPostDen P Qp) z) hPostDenZ)
        (qDiv (qDiv (polyEval P z) (polyEval Qp z) hqz)
              (qDiv (polyEval P qOne) (polyEval Qp qOne) hnz.2) hEvNz) := by
  intro hnz hPostDenZ hEvNz
  have hnum_eq := polyEval_scale (polyEval Qp qOne) P z
  have hden_eq := polyEval_scale (polyEval P qOne) Qp z
  -- Cross-multiply: P_post(z) * (P(1)/Q(1)) = (P(z)/Q(z)) * Q_post(z)
  refine (qDiv_eq_iff_cross_mul _ _ _ _ hPostDenZ hEvNz).mpr ?_
  have lhs : qEq (qMul (polyEval (bayesPostNum P Qp) z)
                       (qDiv (polyEval P qOne) (polyEval Qp qOne) hnz.2))
                 (qMul (polyEval P z) (polyEval P qOne)) := by
    have s1 := qEq_mul_congr hnum_eq (qEq_refl (qDiv (polyEval P qOne) (polyEval Qp qOne) hnz.2))
    have s2 : qEq (qMul (qMul (polyEval Qp qOne) (polyEval P z))
                        (qDiv (polyEval P qOne) (polyEval Qp qOne) hnz.2))
                  (qMul (polyEval P z)
                        (qMul (polyEval Qp qOne) (qDiv (polyEval P qOne) (polyEval Qp qOne) hnz.2))) := by
      refine qEq_trans (qEq_mul_congr (qMul_comm _ _) (qEq_refl _)) ?_
      exact qMul_assoc _ _ _
    have s3 : qEq (qMul (polyEval Qp qOne) (qDiv (polyEval P qOne) (polyEval Qp qOne) hnz.2))
                  (polyEval P qOne) := by
      unfold qDiv
      exact qEq_trans (qEq_mul_congr (qEq_refl _) (qMul_comm _ _))
        (qEq_trans (qEq_symm (qMul_assoc _ _ _))
          (qEq_trans (qEq_mul_congr (qMul_inv_right _ hnz.2) (qEq_refl _)) (qMul_one_left _)))
    exact qEq_trans s1 (qEq_trans s2 (qEq_mul_congr (qEq_refl _) s3))
  have rhs : qEq (qMul (qDiv (polyEval P z) (polyEval Qp z) hqz) (polyEval (bayesPostDen P Qp) z))
                 (qMul (polyEval P z) (polyEval P qOne)) := by
    have s1 := qEq_mul_congr (qEq_refl (qDiv (polyEval P z) (polyEval Qp z) hqz)) hden_eq
    have s2 : qEq (qMul (qDiv (polyEval P z) (polyEval Qp z) hqz)
                        (qMul (polyEval P qOne) (polyEval Qp z)))
                  (qMul (qMul (qDiv (polyEval P z) (polyEval Qp z) hqz) (polyEval Qp z))
                        (polyEval P qOne)) := by
      refine qEq_trans (qEq_mul_congr (qEq_refl _) (qMul_comm _ _)) ?_
      exact qEq_symm (qMul_assoc _ _ _)
    have s3 : qEq (qMul (qDiv (polyEval P z) (polyEval Qp z) hqz) (polyEval Qp z)) (polyEval P z) := by
      unfold qDiv
      exact qEq_trans (qMul_assoc _ _ _)
        (qEq_trans (qEq_mul_congr (qEq_refl _) (qEq_trans (qMul_comm _ _) (qMul_inv_right _ hqz)))
                   (qMul_one_right _))
    exact qEq_trans s1 (qEq_trans s2 (qEq_mul_congr s3 (qEq_refl _)))
  exact qEq_trans lhs (qEq_symm rhs)

/-- BUG4 Concrete Witness: zero-probability observation `O_obs(z) = 0 / (2 - z)`
    is cleanly rejected by `checkBayesEvidence`. -/
theorem bug4_zero_evidence_rejection :
    checkBayesEvidence [qZero] [qOfInt 2, qOfInt (-1)] = false ∧
    qEq (polyEval [qZero] qOne) qZero := by
  exact ⟨by decide, by decide⟩

/-! ### Exact Rational Factorial Moments `O'(1)`, `O''(1)`, and `Var[X]` -/

/-- Exact first moment `E[X] = O'(1) = (P'(1)*Q(1) - P(1)*Q'(1)) / Q(1)^2`. -/
def firstMoment (P Qp : RatPoly) (hq1 : (polyEval Qp qOne).num ≠ 0) : Q :=
  let p1 := polyEval P qOne
  let q1 := polyEval Qp qOne
  let dp1 := polyEval (polyDeriv P) qOne
  let dq1 := polyEval (polyDeriv Qp) qOne
  qDiv (qSub (qMul dp1 q1) (qMul p1 dq1)) (qMul q1 q1) (qMul_ne_zero hq1 hq1)

/-- Exact second factorial moment `E[X(X-1)] = O''(1)` via exact quotient rule. -/
def secondFactorialMoment (P Qp : RatPoly) (hq1 : (polyEval Qp qOne).num ≠ 0) : Q :=
  let p1 := polyEval P qOne
  let q1 := polyEval Qp qOne
  let dp1 := polyEval (polyDeriv P) qOne
  let dq1 := polyEval (polyDeriv Qp) qOne
  let d2p1 := polyEval (polyDeriv (polyDeriv P)) qOne
  let d2q1 := polyEval (polyDeriv (polyDeriv Qp)) qOne
  let num1 := qMul (qSub (qMul d2p1 q1) (qMul p1 d2q1)) q1
  let num2 := qMul (qMul (qOfInt 2) dq1) (qSub (qMul dp1 q1) (qMul p1 dq1))
  let q3 := qMul (qMul q1 q1) q1
  qDiv (qSub num1 num2) q3 (qMul_ne_zero (qMul_ne_zero hq1 hq1) hq1)

/-- Exact variance `Var[X] = O''(1) + O'(1) - (O'(1))^2`. -/
def exactVariance (P Qp : RatPoly) (hq1 : (polyEval Qp qOne).num ≠ 0) : Q :=
  let m1 := firstMoment P Qp hq1
  let m2 := secondFactorialMoment P Qp hq1
  qSub (qAdd m2 m1) (qSq m1)

/-- When `O(1) = 1` (i.e. `P(1) = Q(1)`), `E[X]` simplifies to `(P'(1) - Q'(1)) / Q(1)`. -/
theorem firstMoment_normalized_eq (P Qp : RatPoly) (hq1 : (polyEval Qp qOne).num ≠ 0)
    (hnorm : qEq (polyEval P qOne) (polyEval Qp qOne)) :
    qEq (firstMoment P Qp hq1)
        (qDiv (qSub (polyEval (polyDeriv P) qOne) (polyEval (polyDeriv Qp) qOne))
              (polyEval Qp qOne) hq1) := by
  unfold firstMoment
  refine (qDiv_eq_iff_cross_mul _ _ _ _ (qMul_ne_zero hq1 hq1) hq1).mpr ?_
  let q1 := polyEval Qp qOne
  let dp1 := polyEval (polyDeriv P) qOne
  let dq1 := polyEval (polyDeriv Qp) qOne
  have h1 : qEq (qSub (qMul dp1 q1) (qMul (polyEval P qOne) dq1))
                (qMul (qSub dp1 dq1) q1) := by
    refine qEq_trans (qEq_sub_congr (qEq_refl _) (qEq_trans (qEq_mul_congr hnorm (qEq_refl dq1)) (qMul_comm q1 dq1))) ?_
    exact qEq_symm (qSub_mul dp1 dq1 q1)
  exact qEq_trans (qEq_mul_congr h1 (qEq_refl q1)) (qMul_assoc (qSub dp1 dq1) q1 q1)

/-- Universal Symbolic Geometric Moments Theorem:
    For EVERY rational parameter `p : Q` with `1 - p ≠ 0`, the geometric distribution
    `O(z) = (1 - p) / (1 - p z)` satisfies:
    `E[X] = p / (1 - p)` AND `Var[X] = p / (1 - p)^2`! -/
theorem geometric_exact_moments (p : Q) (h1mp : (qSub qOne p).num ≠ 0) :
    let P : RatPoly := [qSub qOne p]
    let Qp : RatPoly := [qOne, qNeg p]
    let hq1 : (polyEval Qp qOne).num ≠ 0 := by
      have heq : qEq (polyEval [qOne, qNeg p] qOne) (qSub qOne p) := by
        simp only [polyEval]
        have h0 := qEq_trans (qEq_add_congr (qEq_refl (qNeg p)) (qMul_zero_right qOne)) (qAdd_zero_right (qNeg p))
        have h1 := qEq_trans (qEq_mul_congr (qEq_refl qOne) h0) (qMul_one_left (qNeg p))
        exact qEq_add_congr (qEq_refl qOne) h1
      exact qEq_num_ne_zero (qEq_symm heq) h1mp
    qEq (firstMoment P Qp hq1) (qDiv p (qSub qOne p) h1mp) ∧
    qEq (exactVariance P Qp hq1) (qDiv p (qMul (qSub qOne p) (qSub qOne p)) (qMul_ne_zero h1mp h1mp)) := by
  intro P Qp hq1
  have hp1 : qEq (polyEval P qOne) (qSub qOne p) := by
    simp only [P, polyEval]
    exact qEq_trans (qEq_add_congr (qEq_refl _) (qMul_zero_right qOne)) (qAdd_zero_right _)
  have hq1_eq : qEq (polyEval Qp qOne) (qSub qOne p) := by
    simp only [Qp, polyEval]
    have h0 := qEq_trans (qEq_add_congr (qEq_refl (qNeg p)) (qMul_zero_right qOne)) (qAdd_zero_right (qNeg p))
    have h1 := qEq_trans (qEq_mul_congr (qEq_refl qOne) h0) (qMul_one_left (qNeg p))
    exact qEq_add_congr (qEq_refl qOne) h1
  have hdp1 : qEq (polyEval (polyDeriv P) qOne) qZero := by
    simp only [P, polyDeriv, polyDerivAux, polyEval]; exact qEq_refl qZero
  have hdq1 : qEq (polyEval (polyDeriv Qp) qOne) (qNeg p) := by
    simp only [Qp, polyDeriv, polyDerivAux, polyEval]
    have h1 : qEq (qMul (qOfInt 1) (qNeg p)) (qNeg p) := qMul_one_left (qNeg p)
    exact qEq_trans (qEq_add_congr h1 (qMul_zero_right qOne)) (qAdd_zero_right (qNeg p))
  have hd2p1 : qEq (polyEval (polyDeriv (polyDeriv P)) qOne) qZero := by
    simp only [P, polyDeriv, polyDerivAux, polyEval]; exact qEq_refl qZero
  have hd2q1 : qEq (polyEval (polyDeriv (polyDeriv Qp)) qOne) qZero := by
    simp only [Qp, polyDeriv, polyDerivAux, polyEval]; exact qEq_refl qZero
  -- Mean: E[X] = p / (1 - p)
  have hmean : qEq (firstMoment P Qp hq1) (qDiv p (qSub qOne p) h1mp) := by
    have hnorm : qEq (polyEval P qOne) (polyEval Qp qOne) := qEq_trans hp1 (qEq_symm hq1_eq)
    refine qEq_trans (firstMoment_normalized_eq P Qp hq1 hnorm) ?_
    refine (qDiv_eq_iff_cross_mul _ _ _ _ hq1 h1mp).mpr ?_
    have hsub : qEq (qSub (polyEval (polyDeriv P) qOne) (polyEval (polyDeriv Qp) qOne)) p := by
      refine qEq_trans (qEq_sub_congr hdp1 hdq1) ?_
      rw [qSub_eq_add_neg]
      exact qEq_trans (qAdd_zero_left (qNeg (qNeg p))) (qNeg_neg p)
    exact qEq_mul_congr hsub (qEq_symm hq1_eq)
  -- Second factorial moment: O''(1) = 2 p^2 / (1 - p)^2
  have hm2 : qEq (secondFactorialMoment P Qp hq1)
                 (qDiv (qMul (qOfInt 2) (qMul p p))
                       (qMul (qSub qOne p) (qSub qOne p)) (qMul_ne_zero h1mp h1mp)) := by
    unfold secondFactorialMoment
    refine (qDiv_eq_iff_cross_mul _ _ _ _ (qMul_ne_zero (qMul_ne_zero hq1 hq1) hq1)
                                          (qMul_ne_zero h1mp h1mp)).mpr ?_
    let s := qSub qOne p
    have hnum1_zero : qEq (qMul (qSub (qMul (polyEval (polyDeriv (polyDeriv P)) qOne) (polyEval Qp qOne))
                                      (qMul (polyEval P qOne) (polyEval (polyDeriv (polyDeriv Qp)) qOne)))
                                (polyEval Qp qOne)) qZero := by
      have t1 := qEq_trans (qEq_mul_congr hd2p1 (qEq_refl (polyEval Qp qOne))) (qMul_zero_left (polyEval Qp qOne))
      have t2 := qEq_trans (qEq_mul_congr (qEq_refl (polyEval P qOne)) hd2q1) (qMul_zero_right (polyEval P qOne))
      have t3 : qEq (qSub qZero qZero) qZero := by decide
      exact qEq_trans (qEq_mul_congr (qEq_trans (qEq_sub_congr t1 t2) t3) (qEq_refl (polyEval Qp qOne))) (qMul_zero_left (polyEval Qp qOne))
    have hinner : qEq (qSub (qMul (polyEval (polyDeriv P) qOne) (polyEval Qp qOne))
                            (qMul (polyEval P qOne) (polyEval (polyDeriv Qp) qOne)))
                      (qMul s p) := by
      have t1 := qEq_trans (qEq_mul_congr hdp1 (qEq_refl (polyEval Qp qOne))) (qMul_zero_left (polyEval Qp qOne))
      have t2 := qEq_trans (qEq_mul_congr hp1 hdq1) (qNeg_mul_right s p)
      refine qEq_trans (qEq_sub_congr t1 t2) ?_
      rw [qSub_eq_add_neg]
      exact qEq_trans (qAdd_zero_left (qNeg (qNeg (qMul s p)))) (qNeg_neg (qMul s p))
    have hnum2 : qEq (qMul (qMul (qOfInt 2) (polyEval (polyDeriv Qp) qOne))
                           (qSub (qMul (polyEval (polyDeriv P) qOne) (polyEval Qp qOne))
                                 (qMul (polyEval P qOne) (polyEval (polyDeriv Qp) qOne))))
                     (qNeg (qMul (qMul (qOfInt 2) (qMul p p)) s)) := by
      have t1 := qEq_mul_congr (qEq_mul_congr (qEq_refl (qOfInt 2)) hdq1) hinner
      have t2 : qEq (qMul (qOfInt 2) (qNeg p)) (qNeg (qMul (qOfInt 2) p)) := qNeg_mul_right _ _
      have t3 := qEq_trans t1 (qEq_mul_congr t2 (qEq_refl (qMul s p)))
      have t4 := qEq_trans t3 (qNeg_mul_left (qMul (qOfInt 2) p) (qMul s p))
      refine qEq_trans t4 (qEq_neg_congr ?_)
      -- (2 * p) * (s * p) = (2 * (p * p)) * s
      have r1 := qEq_mul_congr (qEq_refl (qMul (qOfInt 2) p)) (qMul_comm s p)
      have r2 := qEq_symm (qMul_assoc (qMul (qOfInt 2) p) p s)
      have r3 := qEq_mul_congr (qMul_assoc (qOfInt 2) p p) (qEq_refl s)
      exact qEq_trans r1 (qEq_trans r2 r3)
    have hnum : qEq (qSub (qMul (qSub (qMul (polyEval (polyDeriv (polyDeriv P)) qOne) (polyEval Qp qOne))
                                      (qMul (polyEval P qOne) (polyEval (polyDeriv (polyDeriv Qp)) qOne)))
                                (polyEval Qp qOne))
                          (qMul (qMul (qOfInt 2) (polyEval (polyDeriv Qp) qOne))
                                (qSub (qMul (polyEval (polyDeriv P) qOne) (polyEval Qp qOne))
                                      (qMul (polyEval P qOne) (polyEval (polyDeriv Qp) qOne)))))
                    (qMul (qMul (qOfInt 2) (qMul p p)) s) := by
      refine qEq_trans (qEq_sub_congr hnum1_zero hnum2) ?_
      rw [qSub_eq_add_neg]
      exact qEq_trans (qAdd_zero_left _) (qNeg_neg _)
    have hq3 : qEq (qMul (qMul (polyEval Qp qOne) (polyEval Qp qOne)) (polyEval Qp qOne))
                   (qMul s (qMul s s)) := by
      have t := qEq_mul_congr (qEq_mul_congr hq1_eq hq1_eq) hq1_eq
      exact qEq_trans t (qMul_assoc s s s)
    refine qEq_trans (qEq_mul_congr hnum (qEq_refl (qMul s s))) ?_
    exact qEq_trans (qMul_assoc (qMul (qOfInt 2) (qMul p p)) s (qMul s s))
                    (qEq_mul_congr (qEq_refl _) (qEq_symm hq3))
  -- Variance: 2 p^2 / s^2 + p / s - p^2 / s^2 = p(p + s) / s^2 = p / s^2
  have hvar : qEq (exactVariance P Qp hq1)
                  (qDiv p (qMul (qSub qOne p) (qSub qOne p)) (qMul_ne_zero h1mp h1mp)) := by
    unfold exactVariance
    let s := qSub qOne p
    have hs2 := qMul_ne_zero h1mp h1mp
    have hsq : qEq (qSq (firstMoment P Qp hq1)) (qDiv (qMul p p) (qMul s s) hs2) := by
      unfold qSq
      exact qEq_trans (qEq_mul_congr hmean hmean) (qDiv_mul p s p s h1mp h1mp)
    have hstep := qEq_sub_congr (qEq_add_congr hm2 hmean) hsq
    refine qEq_trans hstep ?_
    -- Compute (2 p^2 / s^2 + p / s) - p^2 / s^2 = p / s^2
    have hm1_s2 : qEq (qDiv p s h1mp) (qDiv (qMul p s) (qMul s s) hs2) :=
      (qDiv_eq_iff_cross_mul p s (qMul p s) (qMul s s) h1mp hs2).mpr
        (qEq_symm (qMul_assoc p s s))
    have hcommon : qEq (qSub (qAdd (qDiv (qMul (qOfInt 2) (qMul p p)) (qMul s s) hs2)
                                   (qDiv (qMul p s) (qMul s s) hs2))
                             (qDiv (qMul p p) (qMul s s) hs2))
                       (qDiv p (qMul s s) hs2) := by
      -- Factor out qInv (qMul s s) hs2!
      unfold qDiv
      have e1 : qEq (qAdd (qMul (qMul (qOfInt 2) (qMul p p)) (qInv (qMul s s) hs2))
                          (qMul (qMul p s) (qInv (qMul s s) hs2)))
                    (qMul (qAdd (qMul (qOfInt 2) (qMul p p)) (qMul p s)) (qInv (qMul s s) hs2)) :=
        qEq_symm (qAdd_mul _ _ _)
      have e2 : qEq (qSub (qMul (qAdd (qMul (qOfInt 2) (qMul p p)) (qMul p s)) (qInv (qMul s s) hs2))
                          (qMul (qMul p p) (qInv (qMul s s) hs2)))
                    (qMul (qSub (qAdd (qMul (qOfInt 2) (qMul p p)) (qMul p s)) (qMul p p))
                          (qInv (qMul s s) hs2)) :=
        qEq_symm (qSub_mul _ _ _)
      have hnumer : qEq (qSub (qAdd (qMul (qOfInt 2) (qMul p p)) (qMul p s)) (qMul p p)) p := by
        have h2pp : qEq (qMul (qOfInt 2) (qMul p p)) (qAdd (qMul p p) (qMul p p)) := by
          have h11 : qEq (qOfInt 2) (qAdd qOne qOne) := by decide
          exact qEq_trans (qEq_mul_congr h11 (qEq_refl (qMul p p)))
            (qEq_trans (qAdd_mul qOne qOne (qMul p p))
                       (qEq_add_congr (qMul_one_left _) (qMul_one_left _)))
        have hcancel : qEq (qSub (qAdd (qAdd (qMul p p) (qMul p p)) (qMul p s)) (qMul p p))
                           (qAdd (qMul p p) (qMul p s)) := by
          rw [qSub_eq_add_neg]
          have a1 := qAdd_assoc (qMul p p) (qMul p p) (qMul p s)
          have a2 := qEq_add_congr a1 (qEq_refl (qNeg (qMul p p)))
          have a3 := qAdd_comm (qMul p p) (qAdd (qMul p p) (qMul p s))
          have a4 := qEq_add_congr a3 (qEq_refl (qNeg (qMul p p)))
          have a5 := qAdd_assoc (qAdd (qMul p p) (qMul p s)) (qMul p p) (qNeg (qMul p p))
          have a6 := qEq_add_congr (qEq_refl (qAdd (qMul p p) (qMul p s))) (qAdd_neg_self (qMul p p))
          exact qEq_trans a2 (qEq_trans a4 (qEq_trans a5 (qEq_trans a6 (qAdd_zero_right _))))
        have hps : qEq (qAdd (qMul p p) (qMul p s)) p := by
          refine qEq_trans (qEq_symm (qMul_add p p s)) ?_
          have hp_plus_s : qEq (qAdd p s) qOne := by
            dsimp only [s]; rw [qSub_eq_add_neg]
            exact qEq_trans (qAdd_comm p (qAdd qOne (qNeg p)))
              (qEq_trans (qAdd_assoc qOne (qNeg p) p)
                (qEq_trans (qEq_add_congr (qEq_refl qOne)
                              (qEq_trans (qAdd_comm (qNeg p) p) (qAdd_neg_self p)))
                           (qAdd_zero_right qOne)))
          exact qEq_trans (qEq_mul_congr (qEq_refl p) hp_plus_s) (qMul_one_right p)
        exact qEq_trans (qEq_sub_congr (qEq_add_congr h2pp (qEq_refl (qMul p s))) (qEq_refl _))
                        (qEq_trans hcancel hps)
      exact qEq_trans (qEq_sub_congr e1 (qEq_refl _))
                      (qEq_trans e2 (qEq_mul_congr hnumer (qEq_refl _)))
    exact qEq_trans (qEq_sub_congr (qEq_add_congr (qEq_refl _) hm1_s2) (qEq_refl _)) hcommon
  exact ⟨hmean, hvar⟩

/-! ## Section 2: PC4b — Classical–Quantum Homogeneous OFPS (`det(I - z M_cont)`) -/

/-- Exact `2×2` rational matrix representing a 2-mode homogeneous quantum continuation operator. -/
structure Mat2 where
  m00 : Q
  m01 : Q
  m10 : Q
  m11 : Q
  deriving Repr

def tr2 (M : Mat2) : Q := qAdd M.m00 M.m11
def det2 (M : Mat2) : Q := qSub (qMul M.m00 M.m11) (qMul M.m01 M.m10)

/-- Characteristic denominator polynomial `det(I - z M) = 1 - tr(M) z + det(M) z^2`. -/
def charPolyIminusZ2 (M : Mat2) : RatPoly :=
  [qOne, qNeg (tr2 M), det2 M]

/-- Direct complex determinant `det(I - z M)` for `z : QComplex`. -/
def qcDetIminusZ2 (M : Mat2) (z : QComplex) : QComplex :=
  let a := qcSub qcOne (qcScale M.m00 z)
  let b := qcNeg (qcScale M.m01 z)
  let c := qcNeg (qcScale M.m10 z)
  let d := qcSub qcOne (qcScale M.m11 z)
  qcSub (qcMul a d) (qcMul b c)

/-- Helper: `qcSub` congruence & negation rules. -/
theorem qcEq_neg_congr {a b : QComplex} (h : qcEq a b) : qcEq (qcNeg a) (qcNeg b) :=
  ⟨qEq_neg_congr h.1, qEq_neg_congr h.2⟩

theorem qcEq_sub_congr {a1 a2 b1 b2 : QComplex} (ha : qcEq a1 a2) (hb : qcEq b1 b2) :
    qcEq (qcSub a1 b1) (qcSub a2 b2) :=
  ⟨qEq_sub_congr ha.1 hb.1, qEq_sub_congr ha.2 hb.2⟩

/-- Exact algebraic identity: `qcPolyEval (charPolyIminusZ2 M) z = det(I - z M)`
    for EVERY `2×2` matrix `M` and EVERY complex point `z : QComplex`! -/
theorem charPolyIminusZ2_eq_det (M : Mat2) (z : QComplex) :
    qcEq (qcPolyEval (charPolyIminusZ2 M) z) (qcDetIminusZ2 M z) := by
  -- Both sides reduce to pure rational polynomial identities in (m00, m01, m10, m11, z.re, z.im)
  have hL : qcEq (qcPolyEval (charPolyIminusZ2 M) z)
                 (qcAdd qcOne (qcAdd (qcScale (qNeg (tr2 M)) z) (qcScale (det2 M) (qcMul z z)))) := by
    simp only [charPolyIminusZ2, qcPolyEval]
    have h2 : qcEq (qcPolyEval [det2 M] z) (qcOfQ (det2 M)) := by
      simp only [qcPolyEval]
      exact qcEq_trans (qcEq_add_congr (qcEq_refl _) (qcMul_zero_right z)) (qcAdd_zero_right _)
    have h1 : qcEq (qcMul z (qcAdd (qcOfQ (qNeg (tr2 M))) (qcMul z (qcPolyEval [det2 M] z))))
                   (qcAdd (qcScale (qNeg (tr2 M)) z) (qcScale (det2 M) (qcMul z z))) := by
      have s1 := qcEq_mul_congr (qcEq_refl z) (qcEq_add_congr (qcEq_refl (qcOfQ (qNeg (tr2 M)))) (qcEq_mul_congr (qcEq_refl z) h2))
      have s2 := qcMul_add z (qcOfQ (qNeg (tr2 M))) (qcMul z (qcOfQ (det2 M)))
      have t1 : qcEq (qcMul z (qcOfQ (qNeg (tr2 M)))) (qcScale (qNeg (tr2 M)) z) :=
        qcEq_trans (qcMul_comm _ _) (qcOfQ_mul _ _)
      have t2 : qcEq (qcMul z (qcMul z (qcOfQ (det2 M)))) (qcScale (det2 M) (qcMul z z)) :=
        qcEq_trans (qcEq_symm (qcMul_assoc z z (qcOfQ (det2 M))))
          (qcEq_trans (qcMul_comm (qcMul z z) (qcOfQ (det2 M))) (qcOfQ_mul _ _))
      exact qcEq_trans s1 (qcEq_trans s2 (qcEq_add_congr t1 t2))
    exact qcEq_add_congr (qcEq_refl qcOne) h1
  have hR : qcEq (qcDetIminusZ2 M z)
                 (qcAdd qcOne (qcAdd (qcScale (qNeg (tr2 M)) z) (qcScale (det2 M) (qcMul z z)))) := by
    -- Expand (1 - m00 z)(1 - m11 z) - (-m01 z)(-m10 z) directly on Re and Im via pure Q algebra!
    have hscale_mul : ∀ (a b : Q),
        qcEq (qcMul (qcScale a z) (qcScale b z)) (qcScale (qMul a b) (qcMul z z)) := by
      intro a b
      have s1 := qcEq_mul_congr (qcEq_symm (qcOfQ_mul a z)) (qcEq_symm (qcOfQ_mul b z))
      have s2 : qcEq (qcMul (qcMul (qcOfQ a) z) (qcMul (qcOfQ b) z))
                     (qcMul (qcMul (qcOfQ a) (qcOfQ b)) (qcMul z z)) := by
        have p1 := qcMul_assoc (qcOfQ a) z (qcMul (qcOfQ b) z)
        have p2 : qcEq (qcMul z (qcMul (qcOfQ b) z)) (qcMul (qcOfQ b) (qcMul z z)) :=
          qcEq_trans (qcEq_symm (qcMul_assoc z (qcOfQ b) z))
            (qcEq_trans (qcEq_mul_congr (qcMul_comm z (qcOfQ b)) (qcEq_refl z))
                        (qcMul_assoc (qcOfQ b) z z))
        exact qcEq_trans p1 (qcEq_trans (qcEq_mul_congr (qcEq_refl _) p2)
                                        (qcEq_symm (qcMul_assoc _ _ _)))
      have s3 : qcEq (qcMul (qcOfQ a) (qcOfQ b)) (qcOfQ (qMul a b)) := by
        constructor
        · simp only [qcMul, qcOfQ]
          exact qEq_trans (qEq_sub_congr (qEq_refl _) (qMul_zero_right qZero))
            (by rw [qSub_eq_add_neg]; exact qEq_trans (qEq_add_congr (qEq_refl _) (by decide)) (qAdd_zero_right _))
        · simp only [qcMul, qcOfQ]
          exact qEq_trans (qEq_add_congr (qMul_zero_right a) (qMul_zero_left b)) (by decide)
      exact qcEq_trans s1 (qcEq_trans s2 (qcEq_trans (qcEq_mul_congr s3 (qcEq_refl _)) (qcOfQ_mul _ _)))
    have hneg_neg : qcEq (qcMul (qcNeg (qcScale M.m01 z)) (qcNeg (qcScale M.m10 z)))
                         (qcScale (qMul M.m01 M.m10) (qcMul z z)) := by
      have hn : qcEq (qcMul (qcNeg (qcScale M.m01 z)) (qcNeg (qcScale M.m10 z)))
                     (qcMul (qcScale M.m01 z) (qcScale M.m10 z)) := by
        have neg_mul : ∀ (x y : Q), qEq (qMul (qNeg x) (qNeg y)) (qMul x y) := fun x y =>
          qEq_trans (qNeg_mul_left x (qNeg y))
            (qEq_trans (qEq_neg_congr (qNeg_mul_right x y)) (qNeg_neg (qMul x y)))
        constructor
        · simp only [qcMul, qcNeg]
          exact qEq_sub_congr (neg_mul _ _) (neg_mul _ _)
        · simp only [qcMul, qcNeg]
          exact qEq_add_congr (neg_mul _ _) (neg_mul _ _)
      exact qcEq_trans hn (hscale_mul M.m01 M.m10)
    -- Expand (1 - m00 z)(1 - m11 z) = 1 + (-(m00 + m11)) z + (m00*m11) z^2
    have hdiag : qcEq (qcMul (qcSub qcOne (qcScale M.m00 z)) (qcSub qcOne (qcScale M.m11 z)))
                      (qcAdd qcOne (qcAdd (qcScale (qNeg (tr2 M)) z)
                                          (qcScale (qMul M.m00 M.m11) (qcMul z z)))) := by
      have hsub_eq : ∀ x y : QComplex, qcSub x y = qcAdd x (qcNeg y) := fun _ _ => rfl
      have hneg_scale : ∀ (a : Q) (w : QComplex), qcEq (qcNeg (qcScale a w)) (qcScale (qNeg a) w) := by
        intro a w
        exact ⟨qEq_symm (qNeg_mul_left a w.re), qEq_symm (qNeg_mul_left a w.im)⟩
      have ha := qcEq_add_congr (qcEq_refl qcOne) (hneg_scale M.m00 z)
      have hb := qcEq_add_congr (qcEq_refl qcOne) (hneg_scale M.m11 z)
      have e1 : qcEq (qcMul (qcSub qcOne (qcScale M.m00 z)) (qcSub qcOne (qcScale M.m11 z)))
                     (qcMul (qcAdd qcOne (qcScale (qNeg M.m00) z))
                            (qcAdd qcOne (qcScale (qNeg M.m11) z))) := by
        rw [hsub_eq, hsub_eq]
        exact qcEq_mul_congr ha hb
      have e2 := qcAdd_mul qcOne (qcScale (qNeg M.m00) z) (qcAdd qcOne (qcScale (qNeg M.m11) z))
      have t1 := qcMul_one_left (qcAdd qcOne (qcScale (qNeg M.m11) z))
      have t2 := qcMul_add (qcScale (qNeg M.m00) z) qcOne (qcScale (qNeg M.m11) z)
      have t2a := qcMul_one_right (qcScale (qNeg M.m00) z)
      have t2b : qcEq (qcMul (qcScale (qNeg M.m00) z) (qcScale (qNeg M.m11) z))
                      (qcScale (qMul M.m00 M.m11) (qcMul z z)) := by
        have m1 := hscale_mul (qNeg M.m00) (qNeg M.m11)
        have m2 : qEq (qMul (qNeg M.m00) (qNeg M.m11)) (qMul M.m00 M.m11) :=
          qEq_trans (qNeg_mul_left _ _) (qEq_trans (qEq_neg_congr (qNeg_mul_right _ _)) (qNeg_neg _))
        exact qcEq_trans m1 (qcEq_scale_congr m2 (qcEq_refl _))
      have e3 := qcEq_trans (qcEq_trans e1 e2) (qcEq_add_congr t1 (qcEq_trans t2 (qcEq_add_congr t2a t2b)))
      -- Regroup (1 + (-m11)z) + ((-m00)z + (m00*m11)z^2) = 1 + (-(m00+m11))z + (m00*m11)z^2
      have hreg : qcEq (qcAdd (qcAdd qcOne (qcScale (qNeg M.m11) z))
                              (qcAdd (qcScale (qNeg M.m00) z) (qcScale (qMul M.m00 M.m11) (qcMul z z))))
                       (qcAdd qcOne (qcAdd (qcScale (qNeg (tr2 M)) z)
                                           (qcScale (qMul M.m00 M.m11) (qcMul z z)))) := by
        have r1 := qcAdd_assoc qcOne (qcScale (qNeg M.m11) z)
                     (qcAdd (qcScale (qNeg M.m00) z) (qcScale (qMul M.m00 M.m11) (qcMul z z)))
        have r2 := qcEq_symm (qcAdd_assoc (qcScale (qNeg M.m11) z) (qcScale (qNeg M.m00) z)
                     (qcScale (qMul M.m00 M.m11) (qcMul z z)))
        have hsum_tr : qcEq (qcAdd (qcScale (qNeg M.m11) z) (qcScale (qNeg M.m00) z))
                            (qcScale (qNeg (tr2 M)) z) := by
          have hadd_sc : ∀ (a b : Q), qcEq (qcAdd (qcScale a z) (qcScale b z)) (qcScale (qAdd a b) z) :=
            fun a b => ⟨qEq_symm (qAdd_mul a b z.re), qEq_symm (qAdd_mul a b z.im)⟩
          have htr : qEq (qAdd (qNeg M.m11) (qNeg M.m00)) (qNeg (tr2 M)) :=
            qEq_trans (qAdd_comm _ _) (qEq_symm (qNeg_add M.m00 M.m11))
          exact qcEq_trans (hadd_sc _ _) (qcEq_scale_congr htr (qcEq_refl z))
        exact qcEq_trans r1 (qcEq_add_congr (qcEq_refl qcOne)
                (qcEq_trans r2 (qcEq_add_congr hsum_tr (qcEq_refl _))))
      exact qcEq_trans e3 hreg
    -- Now subtract (m01*m10) z^2 from the last term
    unfold qcDetIminusZ2
    have hsub := qcEq_sub_congr hdiag hneg_neg
    refine qcEq_trans hsub ?_
    have hsub_last : ∀ (A B C D : QComplex),
        qcEq (qcSub (qcAdd A (qcAdd B C)) D) (qcAdd A (qcAdd B (qcSub C D))) := by
      intro A B C D
      have s : ∀ (x y : QComplex), qcSub x y = qcAdd x (qcNeg y) := fun _ _ => rfl
      rw [s, s]
      exact qcEq_trans (qcAdd_assoc A (qcAdd B C) (qcNeg D))
                       (qcEq_add_congr (qcEq_refl A) (qcAdd_assoc B C (qcNeg D)))
    have hdet_sc : qcEq (qcSub (qcScale (qMul M.m00 M.m11) (qcMul z z))
                               (qcScale (qMul M.m01 M.m10) (qcMul z z)))
                        (qcScale (det2 M) (qcMul z z)) :=
      ⟨qEq_symm (qSub_mul _ _ _), qEq_symm (qSub_mul _ _ _)⟩
    exact qcEq_trans (hsub_last _ _ _ _)
                     (qcEq_add_congr (qcEq_refl qcOne)
                       (qcEq_add_congr (qcEq_refl _) hdet_sc))
  exact qcEq_trans hL (qcEq_symm hR)

/-- Decidable PC4b stability certificate for 2-mode homogeneous classical–quantum OFPS:
    `det(I - z M_cont)` has zero roots in the closed unit disk `|z| ≤ 1`. -/
def checkQuantumOFPS2 (M : Mat2) : Bool :=
  checkJuryDeg2 qOne (qNeg (tr2 M)) (det2 M)

/-- PC4b Soundness Theorem (`2×2` Classical–Quantum OFPS):
    If `checkQuantumOFPS2 M = true`, then for EVERY complex point `z` in the closed
    unit disk `|z|^2 ≤ 1`, `det(I - z M) ≠ 0` (uniform invertibility of `I - z M_cont`). -/
theorem quantum_ofps2_unit_disk_zero_free (M : Mat2) (h : checkQuantumOFPS2 M = true) :
    ∀ z : QComplex, qLe (qcNormSq z) qOne → qcNeZero (qcDetIminusZ2 M z) := by
  intro z hz hzero
  have hpoly := jury_deg2_unit_disk_zero_free qOne (qNeg (tr2 M)) (det2 M) h z hz
  have heq := charPolyIminusZ2_eq_det M z
  exact hpoly (qcEq_trans heq hzero)

/-- Exact `3×3` rational matrix for 3-mode quantum OFPS (certified via arbitrary-degree
    Dilated Schur–Cohn–Bezoutian from Module 2!). -/
structure Mat3 where
  a00 : Q
  a01 : Q
  a02 : Q
  a10 : Q
  a11 : Q
  a12 : Q
  a20 : Q
  a21 : Q
  a22 : Q
  deriving Repr

/-- Exact `3×3` characteristic denominator polynomial `det(I - z M) = 1 - c1 z + c2 z^2 - c3 z^3`. -/
def charPolyIminusZ3 (M : Mat3) : RatPoly :=
  let c1 := qAdd (qAdd M.a00 M.a11) M.a22
  let m01 := qSub (qMul M.a00 M.a11) (qMul M.a01 M.a10)
  let m02 := qSub (qMul M.a00 M.a22) (qMul M.a02 M.a20)
  let m12 := qSub (qMul M.a11 M.a22) (qMul M.a12 M.a21)
  let c2 := qAdd (qAdd m01 m02) m12
  let d0 := qMul M.a00 (qSub (qMul M.a11 M.a22) (qMul M.a12 M.a21))
  let d1 := qMul M.a01 (qSub (qMul M.a10 M.a22) (qMul M.a12 M.a20))
  let d2 := qMul M.a02 (qSub (qMul M.a10 M.a21) (qMul M.a11 M.a20))
  let c3 := qAdd (qSub d0 d1) d2
  [qOne, qNeg c1, c2, qNeg c3]

/-- PC4b Soundness Theorem (`3×3` Classical–Quantum OFPS via Dilated Bezoutian):
    Any `3×3` quantum continuation operator whose `charPolyIminusZ3 M` passes
    `checkDilatedBezoutian` is guaranteed zero-free on the ENTIRE closed unit disk `|z| ≤ 1`! -/
theorem quantum_ofps3_unit_disk_zero_free (M : Mat3) (r scale : Q)
    (U : List (List Q)) (D : List Q)
    (h : checkDilatedBezoutian (charPolyIminusZ3 M) 3 r scale U D = true) :
    unitDiskZeroFree (charPolyIminusZ3 M) :=
  checkDilatedBezoutian_unit_disk_zero_free (charPolyIminusZ3 M) 3 r scale U D h

/-- Concrete non-commuting 2-mode quantum loop with complex conjugate eigenvalues
    (`M = [[1/2, 1/5], [-1/5, 1/3]]`): certified unit-disk zero-free by kernel `decide`! -/
def quantumWitnessMat2 : Mat2 :=
  { m00 := ⟨1, 2, by decide⟩
  , m01 := ⟨1, 5, by decide⟩
  , m10 := ⟨-1, 5, by decide⟩
  , m11 := ⟨1, 3, by decide⟩ }

theorem quantum_ofps2_concrete_witness :
    checkQuantumOFPS2 quantumWitnessMat2 = true ∧
    (∀ z : QComplex, qLe (qcNormSq z) qOne → qcNeZero (qcDetIminusZ2 quantumWitnessMat2 z)) := by
  have h : checkQuantumOFPS2 quantumWitnessMat2 = true := by decide
  exact ⟨h, quantum_ofps2_unit_disk_zero_free quantumWitnessMat2 h⟩

/-! ## Section 3: PC5 — Exact Exponential Tail Bound (`Pr[X ≥ N] ≤ O(r) / r^N`) -/

theorem qPow_mono_of_gt_one {r : Q} (hr : qLt qOne r) {a b : Nat} (hab : a ≤ b) :
    qLe (qPow r a) (qPow r b) := by
  have hr_pos : qLt qZero r := qLt_trans (by decide : qLt qZero qOne) hr
  induction hab with
  | refl => exact qLe_refl (qPow r a)
  | @step m _ ih =>
    simp only [qPow]
    have hm_pos := qPow_pos hr_pos m
    have h1 := qMul_le_mul_of_nonneg_right (qLe_of_lt hm_pos) (qLe_of_lt hr)
    have h2 : qLe (qPow r m) (qMul r (qPow r m)) :=
      qLe_of_eq_of_le (qEq_symm (qMul_one_left (qPow r m))) h1
    exact qLe_trans ih h2

theorem sumRange_mono (n : Nat) (f g : Nat → Q) (h : ∀ k, k < n → qLe (f k) (g k)) :
    qLe (sumRange n f) (sumRange n g) := by
  induction n with
  | zero => simp only [sumRange]; exact qLe_refl qZero
  | succ m ih =>
    simp only [sumRange]
    exact qAdd_le_add (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h m (Nat.lt_succ_self m))

/-- Finite tail probability `∑_{k=0}^{K-1} (if N ≤ k then f k else 0)`. -/
def tailMass (f : Nat → Q) (N K : Nat) : Q :=
  sumRange K (fun k => if N ≤ k then f k else qZero)

/-- Exact Markov/Chernoff Scaled Sum Lemma:
    For ANY nonnegative probability mass sequence `f`, ANY `r > 1`, and ANY horizon `K`:
    `r^N * (∑_{k=N}^{K-1} f(k)) ≤ ∑_{k=0}^{K-1} f(k) * r^k`. -/
theorem exponential_tail_scaled_le (f : Nat → Q) (hf : ∀ k, qLe qZero (f k))
    (r : Q) (hr : qLt qOne r) (N K : Nat) :
    qLe (qMul (qPow r N) (tailMass f N K))
        (sumRange K (fun k => qMul (f k) (qPow r k))) := by
  unfold tailMass
  have hmul := sumRange_mul_left K (qPow r N) (fun k => if N ≤ k then f k else qZero)
  refine qLe_of_eq_of_le (qEq_symm hmul) ?_
  refine sumRange_mono K _ _ ?_
  intro k _
  have hr_pos : qLt qZero r := qLt_trans (by decide : qLt qZero qOne) hr
  by_cases hNk : N ≤ k
  · simp only [hNk, ↓reduceIte]
    have hpow := qPow_mono_of_gt_one hr hNk
    have hle := qMul_le_mul_of_nonneg_left (hf k) hpow
    exact qLe_of_eq_of_le (qMul_comm (qPow r N) (f k)) hle
  · simp only [hNk, ↓reduceIte]
    have hz : qEq (qMul (qPow r N) qZero) qZero := qMul_zero_right (qPow r N)
    exact qLe_of_eq_of_le hz (qMul_nonneg (hf k) (qLe_of_lt (qPow_pos hr_pos k)))

/-- PC5 (Exact Exponential Tail Bound Theorem):
    If `f` is nonnegative, `r > 1`, and `∑_{k=0}^{K-1} f(k) r^k ≤ O_r`, then
    `Pr[N ≤ X < K] = ∑_{k=N}^{K-1} f(k) ≤ O_r / r^N`! -/
theorem exponential_tail_bound_of_pgf_cap (f : Nat → Q) (hf : ∀ k, qLe qZero (f k))
    (r O_r : Q) (hr : qLt qOne r) (N K : Nat)
    (hcap : qLe (sumRange K (fun k => qMul (f k) (qPow r k))) O_r) :
    let hrN_pos : qLt qZero (qPow r N) := qPow_pos (qLt_trans (by decide : qLt qZero qOne) hr) N
    let hrN_nz : (qPow r N).num ≠ 0 := by
      unfold qLt qZero qOfInt at hrN_pos; dsimp only at hrN_pos; omega
    qLe (tailMass f N K) (qDiv O_r (qPow r N) hrN_nz) := by
  intro hrN_pos hrN_nz
  have hscaled := qLe_trans (exponential_tail_scaled_le f hf r hr N K) hcap
  have hinv_pos : qLe qZero (qInv (qPow r N) hrN_nz) := by
    have hnum_pos : 0 < (qPow r N).num := by
      unfold qLt qZero qOfInt at hrN_pos; dsimp only at hrN_pos; omega
    unfold qLe qZero qOfInt qInv
    simp only [hnum_pos, ↓reduceDIte]
    have hd := (qPow r N).den_pos
    omega
  have h1 := qMul_le_mul_of_nonneg_right hinv_pos hscaled
  have hlhs : qEq (qMul (qMul (qPow r N) (tailMass f N K)) (qInv (qPow r N) hrN_nz))
                  (tailMass f N K) := by
    refine qEq_trans (qEq_mul_congr (qMul_comm _ _) (qEq_refl _)) ?_
    refine qEq_trans (qMul_assoc (tailMass f N K) (qPow r N) (qInv (qPow r N) hrN_nz)) ?_
    exact qEq_trans (qEq_mul_congr (qEq_refl _) (qMul_inv_right (qPow r N) hrN_nz))
                    (qMul_one_right _)
  exact qLe_of_eq_of_le (qEq_symm hlhs) h1

/-- Concrete PC5 Witness: geometric(`1/2`) at `r = 3/2`, `O(3/2) = 2`, `N = 6`:
    `O(3/2) / (3/2)^6 = 128/729`, strictly upper-bounding `Pr[6 ≤ X < 12] = 63/4096`. -/
theorem pc5_geometric_tail_concrete_witness :
    let r : Q := ⟨3, 2, by decide⟩
    let Or : Q := qOfInt 2
    let p6_12 : Q := ⟨63, 4096, by decide⟩
    qLt qOne r ∧ qLe p6_12 (qDiv Or (qPow r 6) (by decide)) := by
  exact ⟨by decide, by decide⟩

/-- BUG5 Concrete Witness: choosing radius `r = 2` for `Q(z) = 2 - z` hits the pole `Q(2) = 0`,
    violating zero-freeness at `r` (so no valid finite exponential tail cap `O(r)` exists). -/
theorem bug5_pole_radius_witness :
    qEq (polyEval [qOfInt 2, qOfInt (-1)] (qOfInt 2)) qZero ∧
    checkJuryDeg1 (qOfInt 2) (qMul (qOfInt (-1)) (qOfInt 2)) = false := by
  exact ⟨by decide, by decide⟩

/-! ## Section 4: Incremental DRed Loop-DAG Re-Certification Soundness -/

/-- Abstract Loop-DAG specification: each node `i` has an immutable dependency list `deps i`
    and a semantic certificate validity predicate `validNode env i` that depends ONLY on
    `env i` and `env j` for `j ∈ deps i` (locality). -/
structure LoopDAG (State : Type) where
  deps : Nat → List Nat
  validNode : (Nat → State) → Nat → Prop
  local_dep : ∀ (env1 env2 : Nat → State) (i : Nat),
    env1 i = env2 i →
    (∀ j, j ∈ deps i → env1 j = env2 j) →
    validNode env1 i → validNode env2 i

/-- A boolean mask `dirty : Nat → Bool` is `DRed`-closed for `envOld ↦ envNew` if:
    1. Every clean node (`dirty i = false`) retains its exact prior state (`envOld i = envNew i`), AND
    2. Whenever a dependency `j ∈ dag.deps i` is dirty, node `i` itself is marked dirty. -/
def isDRedClosed {State : Type} (dag : LoopDAG State)
    (envOld envNew : Nat → State) (dirty : Nat → Bool) : Prop :=
  (∀ i, dirty i = false → envOld i = envNew i) ∧
  (∀ i j, j ∈ dag.deps i → dirty j = true → dirty i = true)

/-- Constructive bridge: when `State` has decidable equality, the standard forward
    dirty-marking condition (`envOld i ≠ envNew i → dirty i = true`) implies `isDRedClosed`. -/
theorem isDRedClosed_of_decidable {State : Type} [DecidableEq State] (dag : LoopDAG State)
    (envOld envNew : Nat → State) (dirty : Nat → Bool)
    (hchg : ∀ i, envOld i ≠ envNew i → dirty i = true)
    (hprop : ∀ i j, j ∈ dag.deps i → dirty j = true → dirty i = true) :
    isDRedClosed dag envOld envNew dirty := by
  refine ⟨?_, hprop⟩
  intro i hclean
  by_cases h : envOld i = envNew i
  · exact h
  · have ht := hchg i h
    rw [hclean] at ht
    cases ht

/-- Incremental `DRed` Loop-DAG Re-Certification Soundness (Zero Stale Certificates):
    If `envOld` was globally certified (`∀ i, dag.validNode envOld i`), `dirty` is
    `DRed`-closed for the edit `envOld ↦ envNew`, and every dirty node is re-certified
    in `envNew` (`∀ i, dirty i = true → dag.validNode envNew i`), then EVERY node in
    the entire DAG is certified in `envNew` without re-checking any clean node! -/
theorem dred_incremental_recert_sound {State : Type} (dag : LoopDAG State)
    (envOld envNew : Nat → State) (dirty : Nat → Bool)
    (hold : ∀ i, dag.validNode envOld i)
    (hclosed : isDRedClosed dag envOld envNew dirty)
    (hrecert : ∀ i, dirty i = true → dag.validNode envNew i) :
    ∀ i, dag.validNode envNew i := by
  intro i
  cases hdi : dirty i with
  | true => exact hrecert i hdi
  | false =>
    have heq_i : envOld i = envNew i := hclosed.1 i hdi
    have heq_deps : ∀ j, j ∈ dag.deps i → envOld j = envNew j := by
      intro j hj
      cases hdj : dirty j with
      | false => exact hclosed.1 j hdj
      | true =>
        have hti := hclosed.2 i j hj hdj
        rw [hdi] at hti
        cases hti
    exact dag.local_dep envOld envNew i heq_i heq_deps (hold i)

/-- Executable fixed-point `DRed` dirty propagation step for an `n`-node Loop-DAG. -/
def dredStep (deps : Nat → List Nat) (dirty : Nat → Bool) (i : Nat) : Bool :=
  dirty i || (deps i).any dirty

/-- Run `k` passes of `DRed` propagation over the DAG. -/
def dredPropagate (deps : Nat → List Nat) : Nat → (Nat → Bool) → (Nat → Bool)
  | 0, dirty => dirty
  | k + 1, dirty => dredPropagate deps k (dredStep deps dirty)

/-- Decidable check that a finite `n`-node mask `dirty` is closed under all edges `j ∈ deps i`. -/
def checkDRedClosed (n : Nat) (deps : Nat → List Nat) (dirty : Nat → Bool) : Bool :=
  allBelow n (fun i =>
    if dirty i then true else !((deps i).any dirty))

theorem checkDRedClosed_sound (n : Nat) (deps : Nat → List Nat) (dirty : Nat → Bool)
    (h : checkDRedClosed n deps dirty = true) :
    ∀ i, i < n → ∀ j, j ∈ deps i → dirty j = true → dirty i = true := by
  intro i hi j hj hdj
  have h1 := allBelow_sound n _ h i hi
  cases hdi : dirty i with
  | true => rfl
  | false =>
    simp only [hdi, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at h1
    have hany : (deps i).any dirty = true := List.any_eq_true.mpr ⟨j, hj, hdj⟩
    rw [hany] at h1
    cases h1

end ProbCert
