/-
  ProbCert v1.0.0 — Module 5: CertificateCheckerAndSoundness
  Pure Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 Classical.choice, 0 native_decide).

  Formalizes:
  1. Composable closed-unit-disk zero-freeness certificate `ZeroFreeCert`
     (Jury Deg-1, Jury Deg-2, arbitrary-degree Dilated Schur–Cohn–Bezoutian,
     and product factorization closure) with sound decidable `checkZeroFreeCert`.
  2. Unified `ProbCert` proof-carrying certificate AST covering all 6 certificate
     families:
       - `fixedPoint`: exact Bellman fixed point + unit-disk zero-free + optional `O(1)=1`
       - `kernelEquiv`: all-inputs second-order rational loop kernel equivalence
       - `bayesPosterior`: exact Bayesian conditioning with `O_obs(1) > 0` & `O_post(1)=1`
       - `quantumOFPS2`: 2×2 classical–quantum homogeneous OFPS `det(I - z M_cont)` stability
       - `quantumOFPS3`: 3×3 classical–quantum homogeneous OFPS via Dilated Bezoutian
       - `expTail`: exact exponential tail certificate `O(r) / r^N ≤ bound` with `r > 1`
  3. Unified constructive decidable checker `checkProbCert : ProbCert → Bool` and
     master soundness theorem `checkProbCert_sound`.
  4. Concrete non-vacuity inhabitation witnesses (all proved via kernel `decide` +
     `checkProbCert_sound`), including the oscillating signed-ℓ¹ deg-2 witness
     (`Q=4-2z+z²`) and deg-3 Dilated Bezoutian witness (`Q=8-4z+2z²-z³`, `r=3/2`).
  5. Shared executable evaluator helpers used by `EmitGoldenVectors.lean`.
-/

import ProbCert.SignedFixedPointsAndL1
import ProbCert.SchurCohnBezoutianZeroFree
import ProbCert.LoopKernelsAndEquivalence
import ProbCert.BayesianConditioningAndQuantumOFPS

namespace ProbCert

/-! ## Section 1: Composable Unit-Disk Zero-Freeness Certificates -/

/-- Proof-carrying certificate witnessing that a rational polynomial `p(z)` has
    zero complex roots in the entire closed unit disk `|z| ≤ 1`. -/
inductive ZeroFreeCert where
  | juryDeg1 (a0 a1 : Q)
  | juryDeg2 (a0 a1 a2 : Q)
  | dilatedBezoutian (d : Nat) (r scale : Q) (U : List (List Q)) (D : List Q)
  | mul (p1 p2 : RatPoly) (c1 c2 : ZeroFreeCert)
  deriving Repr

/-- Decidable verifier for `ZeroFreeCert` (strictly structural recursion). -/
def checkZeroFreeCert (p : RatPoly) : ZeroFreeCert → Bool
  | .juryDeg1 a0 a1 =>
    polyEqb p [a0, a1] && checkJuryDeg1 a0 a1
  | .juryDeg2 a0 a1 a2 =>
    polyEqb p [a0, a1, a2] && checkJuryDeg2 a0 a1 a2
  | .dilatedBezoutian d r scale U D =>
    checkDilatedBezoutian p d r scale U D
  | .mul p1 p2 c1 c2 =>
    polyEqb p (polyMul p1 p2) && checkZeroFreeCert p1 c1 && checkZeroFreeCert p2 c2

/-- Soundness of `checkZeroFreeCert`: every accepted certificate guarantees
    `unitDiskZeroFree p` (`∀ z : QComplex, |z|^2 ≤ 1 → p(z) ≠ 0`). -/
theorem checkZeroFreeCert_sound (p : RatPoly) (cert : ZeroFreeCert)
    (h : checkZeroFreeCert p cert = true) :
    unitDiskZeroFree p := by
  induction cert generalizing p with
  | juryDeg1 a0 a1 =>
    simp only [checkZeroFreeCert, Bool.and_eq_true] at h
    intro z hz hzero
    have heq := qcPolyEqb_eval_sound p [a0, a1] h.1 z
    exact jury_deg1_unit_disk_zero_free a0 a1 h.2 z hz (qcEq_trans (qcEq_symm heq) hzero)
  | juryDeg2 a0 a1 a2 =>
    simp only [checkZeroFreeCert, Bool.and_eq_true] at h
    intro z hz hzero
    have heq := qcPolyEqb_eval_sound p [a0, a1, a2] h.1 z
    exact jury_deg2_unit_disk_zero_free a0 a1 a2 h.2 z hz (qcEq_trans (qcEq_symm heq) hzero)
  | dilatedBezoutian d r scale U D =>
    simp only [checkZeroFreeCert] at h
    exact checkDilatedBezoutian_unit_disk_zero_free p d r scale U D h
  | mul p1 p2 c1 c2 ih1 ih2 =>
    simp only [checkZeroFreeCert, Bool.and_eq_true] at h
    have h1 := ih1 p1 h.1.2
    have h2 := ih2 p2 h.2
    have hmul := unit_disk_zero_free_mul h1 h2
    intro z hz hzero
    have heq := qcPolyEqb_eval_sound p (polyMul p1 p2) h.1.1 z
    exact hmul z hz (qcEq_trans (qcEq_symm heq) hzero)

/-! ## Section 2: Unified `ProbCert` Certificate AST & Decidable Checker -/

/-- Unified proof-carrying certificate covering all 5 ProbCert pillars. -/
inductive ProbCert where
  | fixedPoint
      (A B P Qp : RatPoly)
      (zf : ZeroFreeCert)
      (requireNorm : Bool)
  | kernelEquiv
      (K1 K2 : LoopKernel)
  | bayesPosterior
      (P_obs Q_obs P_post Q_post : RatPoly)
      (zfObs zfPost : ZeroFreeCert)
  | quantumOFPS2
      (M : Mat2)
      (P_out : RatPoly)
      (requireNorm : Bool)
  | quantumOFPS3
      (M : Mat3)
      (r scale : Q)
      (U : List (List Q))
      (D : List Q)
  | expTail
      (P Qp : RatPoly)
      (d : Nat)
      (r scale : Q)
      (U : List (List Q))
      (D : List Q)
      (N : Nat)
      (bound : Q)
  deriving Repr

/-- Unified zero-TCB constructive decidable certificate checker (`0 Classical.choice`). -/
def checkProbCert : ProbCert → Bool
  | .fixedPoint A B P Qp zf requireNorm =>
    checkBellmanResidual A B P Qp &&
    checkZeroFreeCert Qp zf &&
    (if requireNorm then qEqb (polyEval P qOne) (polyEval Qp qOne) else true)
  | .kernelEquiv K1 K2 =>
    checkKernelEquiv K1 K2
  | .bayesPosterior P_obs Q_obs P_post Q_post zfObs zfPost =>
    checkBayesEvidence P_obs Q_obs &&
    checkZeroFreeCert Q_obs zfObs &&
    checkZeroFreeCert Q_post zfPost &&
    polyEqb (polyMul P_post (bayesPostDen P_obs Q_obs))
            (polyMul (bayesPostNum P_obs Q_obs) Q_post) &&
    qEqb (polyEval P_post qOne) (polyEval Q_post qOne)
  | .quantumOFPS2 M P_out requireNorm =>
    checkQuantumOFPS2 M &&
    (if requireNorm then qEqb (polyEval P_out qOne) (polyEval (charPolyIminusZ2 M) qOne) else true)
  | .quantumOFPS3 M r scale U D =>
    checkDilatedBezoutian (charPolyIminusZ3 M) 3 r scale U D
  | .expTail P Qp d r scale U D N bound =>
    qLtb qOne r &&
    checkDilatedBezoutian Qp d r scale U D &&
    qLtb qZero (polyEval Qp r) &&
    qLeb (polyEval P r) (qMul bound (qMul (polyEval Qp r) (qPow r N)))

/-- Semantic specification guaranteed by every accepted `ProbCert` certificate. -/
def probCertSemantics : ProbCert → Prop
  | .fixedPoint A B P Qp _ requireNorm =>
    (∀ z : Q, qEq (qMul (polyEval A z) (polyEval P z)) (qMul (polyEval B z) (polyEval Qp z))) ∧
    unitDiskZeroFree Qp ∧
    (requireNorm = true → qEq (polyEval P qOne) (polyEval Qp qOne))
  | .kernelEquiv K1 K2 =>
    (∀ u z : Q, qEq (qMul (bivEval K1.num u z) (bivEval K2.den u z))
                    (qMul (bivEval K2.num u z) (bivEval K1.den u z))) ∧
    (∀ u z : QComplex, qcEq (qcMul (bivEvalComplex K1.num u z) (bivEvalComplex K2.den u z))
                            (qcMul (bivEvalComplex K2.num u z) (bivEvalComplex K1.den u z)))
  | .bayesPosterior P_obs Q_obs P_post Q_post _ _ =>
    (∃ hq1 : (polyEval Q_obs qOne).num ≠ 0,
      qLt qZero (qDiv (polyEval P_obs qOne) (polyEval Q_obs qOne) hq1)) ∧
    unitDiskZeroFree Q_obs ∧
    unitDiskZeroFree Q_post ∧
    (∀ z : Q, qEq (qMul (polyEval P_post z) (polyEval (bayesPostDen P_obs Q_obs) z))
                  (qMul (polyEval (bayesPostNum P_obs Q_obs) z) (polyEval Q_post z))) ∧
    qEq (polyEval P_post qOne) (polyEval Q_post qOne)
  | .quantumOFPS2 M P_out requireNorm =>
    (∀ z : QComplex, qLe (qcNormSq z) qOne → qcNeZero (qcDetIminusZ2 M z)) ∧
    (requireNorm = true → qEq (polyEval P_out qOne) (polyEval (charPolyIminusZ2 M) qOne))
  | .quantumOFPS3 M _ _ _ _ =>
    unitDiskZeroFree (charPolyIminusZ3 M)
  | .expTail P Qp _ r _ _ _ N bound =>
    qLt qOne r ∧
    unitDiskZeroFree Qp ∧
    (∃ (hqr : (polyEval Qp r).num ≠ 0) (hrN : (qPow r N).num ≠ 0),
      qLe (qDiv (qDiv (polyEval P r) (polyEval Qp r) hqr) (qPow r N) hrN) bound)

/-- Master Soundness Theorem:
    Every certificate accepted by `checkProbCert` satisfies its full mathematical
    `probCertSemantics` guarantee (0 `sorry`, 0 `Classical.choice`, 0 `native_decide`). -/
theorem checkProbCert_sound (c : ProbCert) (h : checkProbCert c = true) :
    probCertSemantics c := by
  cases c with
  | fixedPoint A B P Qp zf requireNorm =>
    simp only [checkProbCert, Bool.and_eq_true] at h
    refine ⟨bellman_residual_sound A B P Qp h.1.1,
            checkZeroFreeCert_sound Qp zf h.1.2, ?_⟩
    intro hr
    have h2 := h.2
    rw [hr] at h2
    exact (qEqb_true_iff _ _).mp h2
  | kernelEquiv K1 K2 =>
    simp only [checkProbCert] at h
    exact ⟨kernel_equiv_cross_mul_sound K1 K2 h, kernel_equiv_complex_sound K1 K2 h⟩
  | bayesPosterior P_obs Q_obs P_post Q_post zfObs zfPost =>
    simp only [checkProbCert, Bool.and_eq_true] at h
    have hEv := h.1.1.1.1
    have hZfObs := h.1.1.1.2
    have hZfPost := h.1.1.2
    have hCross := h.1.2
    have hNorm := h.2
    refine ⟨⟨(checkBayesEvidence_nonzero P_obs Q_obs hEv).2,
              checkBayesEvidence_pos P_obs Q_obs hEv⟩,
            checkZeroFreeCert_sound Q_obs zfObs hZfObs,
            checkZeroFreeCert_sound Q_post zfPost hZfPost,
            ?_, (qEqb_true_iff _ _).mp hNorm⟩
    intro z
    have hp := polyEqb_eval_sound _ _ hCross z
    exact qEq_trans (qEq_symm (polyEval_mul P_post (bayesPostDen P_obs Q_obs) z))
                    (qEq_trans hp (polyEval_mul (bayesPostNum P_obs Q_obs) Q_post z))
  | quantumOFPS2 M P_out requireNorm =>
    simp only [checkProbCert, Bool.and_eq_true] at h
    refine ⟨quantum_ofps2_unit_disk_zero_free M h.1, ?_⟩
    intro hr
    have h2 := h.2
    rw [hr] at h2
    exact (qEqb_true_iff _ _).mp h2
  | quantumOFPS3 M r scale U D =>
    simp only [checkProbCert] at h
    exact quantum_ofps3_unit_disk_zero_free M r scale U D h
  | expTail P Qp d r scale U D N bound =>
    simp only [checkProbCert, Bool.and_eq_true] at h
    have hr : qLt qOne r := (qLtb_true_iff _ _).mp h.1.1.1
    have hzf : unitDiskZeroFree Qp := checkDilatedBezoutian_unit_disk_zero_free Qp d r scale U D h.1.1.2
    have hqr_pos : qLt qZero (polyEval Qp r) := (qLtb_true_iff _ _).mp h.1.2
    have hle : qLe (polyEval P r) (qMul bound (qMul (polyEval Qp r) (qPow r N))) :=
      (qLeb_true_iff _ _).mp h.2
    have hr_pos : qLt qZero r := qLt_trans (by decide : qLt qZero qOne) hr
    have hrN_pos : qLt qZero (qPow r N) := qPow_pos hr_pos N
    have hqr_nz : (polyEval Qp r).num ≠ 0 := by
      unfold qLt qZero qOfInt at hqr_pos; dsimp only at hqr_pos; omega
    have hrN_nz : (qPow r N).num ≠ 0 := by
      unfold qLt qZero qOfInt at hrN_pos; dsimp only at hrN_pos; omega
    refine ⟨hr, hzf, hqr_nz, hrN_nz, ?_⟩
    have hden_pos : qLt qZero (qMul (polyEval Qp r) (qPow r N)) := qMul_pos hqr_pos hrN_pos
    have hden_nz : (qMul (polyEval Qp r) (qPow r N)).num ≠ 0 := qMul_ne_zero hqr_nz hrN_nz
    have hinv_nn : qLe qZero (qInv (qMul (polyEval Qp r) (qPow r N)) hden_nz) := by
      have hn : 0 < (qMul (polyEval Qp r) (qPow r N)).num := by
        unfold qLt qZero qOfInt at hden_pos; dsimp only at hden_pos; omega
      unfold qLe qZero qOfInt qInv
      simp only [hn, ↓reduceDIte]
      have hd := (qMul (polyEval Qp r) (qPow r N)).den_pos
      omega
    have hstep := qMul_le_mul_of_nonneg_right hinv_nn hle
    have hrhs : qEq (qMul (qMul bound (qMul (polyEval Qp r) (qPow r N)))
                          (qInv (qMul (polyEval Qp r) (qPow r N)) hden_nz)) bound :=
      qEq_trans (qMul_assoc _ _ _)
        (qEq_trans (qEq_mul_congr (qEq_refl bound) (qMul_inv_right _ hden_nz))
                   (qMul_one_right bound))
    have hlhs : qEq (qDiv (qDiv (polyEval P r) (polyEval Qp r) hqr_nz) (qPow r N) hrN_nz)
                    (qMul (polyEval P r) (qInv (qMul (polyEval Qp r) (qPow r N)) hden_nz)) := by
      have hdiv_eq : qEq (qDiv (qDiv (polyEval P r) (polyEval Qp r) hqr_nz) (qPow r N) hrN_nz)
                         (qDiv (polyEval P r) (qMul (polyEval Qp r) (qPow r N)) hden_nz) := by
        refine (qDiv_eq_iff_cross_mul _ _ _ _ hrN_nz hden_nz).mpr ?_
        -- (P(r)/Q(r)) * (Q(r) * r^N) = P(r) * r^N
        have s1 : qEq (qMul (qDiv (polyEval P r) (polyEval Qp r) hqr_nz) (qMul (polyEval Qp r) (qPow r N)))
                      (qMul (qMul (qDiv (polyEval P r) (polyEval Qp r) hqr_nz) (polyEval Qp r)) (qPow r N)) :=
          qEq_symm (qMul_assoc _ _ _)
        have s2 : qEq (qMul (qDiv (polyEval P r) (polyEval Qp r) hqr_nz) (polyEval Qp r)) (polyEval P r) := by
          unfold qDiv
          exact qEq_trans (qMul_assoc _ _ _)
            (qEq_trans (qEq_mul_congr (qEq_refl _) (qEq_trans (qMul_comm _ _) (qMul_inv_right _ hqr_nz)))
                       (qMul_one_right _))
        exact qEq_trans s1 (qEq_mul_congr s2 (qEq_refl _))
      exact hdiv_eq
    exact qLe_of_eq_of_le hlhs (qLe_of_le_of_eq hstep hrhs)

/-! ## Section 3: Concrete Non-Vacuity Inhabitation Witnesses -/

/-- Witness 1: Geometric(`1/2`) fixed-point certificate `(1/2) / (1 - z/2) = 1 / (2 - z)`. -/
def certGeoHalf : ProbCert :=
  .fixedPoint
    [qOne, ⟨-1, 2, by decide⟩]
    [⟨1, 2, by decide⟩]
    [qOne]
    [qOfInt 2, qOfInt (-1)]
    (.juryDeg1 (qOfInt 2) (qOfInt (-1)))
    true

theorem witness_geoHalf_valid :
    checkProbCert certGeoHalf = true ∧ probCertSemantics certGeoHalf := by
  have h : checkProbCert certGeoHalf = true := by decide
  exact ⟨h, checkProbCert_sound certGeoHalf h⟩

/-- Witness 2: Oscillating Signed-ℓ¹ Degree-2 Fixed-Point Certificate (beyond positivity baselines!):
    `A(z) = 1 - z/2 + z²/4`, `B(z) = 3/4`, `P(z) = 3`, `Q(z) = 4 - 2z + z²`.
    Has negative Taylor coefficient `c_3 = -3/32 < 0` yet converges in signed ℓ¹ and satisfies `O(1)=1`! -/
def certOscSignedDeg2 : ProbCert :=
  .fixedPoint
    [qOne, ⟨-1, 2, by decide⟩, ⟨1, 4, by decide⟩]
    [⟨3, 4, by decide⟩]
    [qOfInt 3]
    [qOfInt 4, qOfInt (-2), qOne]
    (.juryDeg2 (qOfInt 4) (qOfInt (-2)) qOne)
    true

theorem witness_oscSignedDeg2_valid :
    checkProbCert certOscSignedDeg2 = true ∧ probCertSemantics certOscSignedDeg2 := by
  have h : checkProbCert certOscSignedDeg2 = true := by decide
  exact ⟨h, checkProbCert_sound certOscSignedDeg2 h⟩

/-- Exact Degree-3 Dilated Bezoutian Witness Data for `Q(z) = 8 - 4z + 2z² - z³`
    at `r = 3/2`, `scale = 8` (`Q_dil(w) = 64 - 48w + 36w² - 27w³`):
    `D = [2359, 1474375/481, 3367]`,
    `U = [[1, -12/25, 144/481], [0, 1, -300/481], [0, 0, 1]]`. -/
def deg3BezU : List (List Q) :=
  [ [qOne, ⟨-12, 25, by decide⟩, ⟨144, 481, by decide⟩]
  , [qZero, qOne, ⟨-300, 481, by decide⟩]
  , [qZero, qZero, qOne] ]

def deg3BezD : List Q :=
  [ qOfInt 2359
  , ⟨1474375, 481, by decide⟩
  , qOfInt 3367 ]

/-- Witness 3: Oscillating Signed-ℓ¹ Degree-3 Dilated Schur–Cohn–Bezoutian Fixed-Point Certificate!
    `A(z) = 1 - z/2 + z²/4 - z³/8`, `B(z) = 5/8`, `P(z) = 5`, `Q(z) = 8 - 4z + 2z² - z³`. -/
def certOscSignedDeg3Bezoutian : ProbCert :=
  .fixedPoint
    [qOne, ⟨-1, 2, by decide⟩, ⟨1, 4, by decide⟩, ⟨-1, 8, by decide⟩]
    [⟨5, 8, by decide⟩]
    [qOfInt 5]
    [qOfInt 8, qOfInt (-4), qOfInt 2, qOfInt (-1)]
    (.dilatedBezoutian 3 ⟨3, 2, by decide⟩ (qOfInt 8) deg3BezU deg3BezD)
    true

theorem witness_oscSignedDeg3Bezoutian_valid :
    checkProbCert certOscSignedDeg3Bezoutian = true ∧
    probCertSemantics certOscSignedDeg3Bezoutian := by
  have h : checkProbCert certOscSignedDeg3Bezoutian = true := by decide
  exact ⟨h, checkProbCert_sound certOscSignedDeg3Bezoutian h⟩

/-- Witness 4: Second-Order Loop Kernel Equivalence Certificate (`K1 = (1-z)/(2-z)` vs
    `K2 = (1-z)(1+u)/((2-z)(1+u))` representing refactored identical loop bodies). -/
def certKernelEquivValid : ProbCert :=
  .kernelEquiv
    { num := [[qOne, qOfInt (-1)]]
    , den := [[qOfInt 2, qOfInt (-1)]] }
    { num := [[qOne, qOfInt (-1)], [qOne, qOfInt (-1)]]
    , den := [[qOfInt 2, qOfInt (-1)], [qOfInt 2, qOfInt (-1)]] }

theorem witness_kernelEquiv_valid :
    checkProbCert certKernelEquivValid = true ∧ probCertSemantics certKernelEquivValid := by
  have h : checkProbCert certKernelEquivValid = true := by decide
  exact ⟨h, checkProbCert_sound certKernelEquivValid h⟩

/-- Witness 5: Exact Bayesian Conditioning Posterior Certificate.
    Observed `O_obs(z) = z / (2 - z)` (geometric conditioned on `X ≥ 1`: `P_obs = [0, 1]`,
    `Q_obs = [2, -1]`, wait: `O_obs(1) = 1`, or even better: conditioned on `X ≥ 2`,
    `O_obs(z) = z² / (2(2 - z))` has `O_obs(1) = 1/2 > 0`, posterior `O_post(z) = z² / (2 - z)`). -/
def certBayesCondGe2 : ProbCert :=
  .bayesPosterior
    [qZero, qZero, qOne]
    [qOfInt 4, qOfInt (-2)]
    [qZero, qZero, qOne]
    [qOfInt 2, qOfInt (-1)]
    (.juryDeg1 (qOfInt 4) (qOfInt (-2)))
    (.juryDeg1 (qOfInt 2) (qOfInt (-1)))

theorem witness_bayesCondGe2_valid :
    checkProbCert certBayesCondGe2 = true ∧ probCertSemantics certBayesCondGe2 := by
  have h : checkProbCert certBayesCondGe2 = true := by decide
  exact ⟨h, checkProbCert_sound certBayesCondGe2 h⟩

/-- Witness 6: 2×2 Classical–Quantum Homogeneous OFPS Certificate (non-commuting Kraus loop
    with complex eigenvalues `M = [[1/2, 1/5], [-1/5, 1/3]]`). -/
def certQuantumOFPS2Witness : ProbCert :=
  .quantumOFPS2
    quantumWitnessMat2
    [⟨28, 75, by decide⟩]
    true

theorem witness_quantumOFPS2_valid :
    checkProbCert certQuantumOFPS2Witness = true ∧ probCertSemantics certQuantumOFPS2Witness := by
  have h : checkProbCert certQuantumOFPS2Witness = true := by decide
  exact ⟨h, checkProbCert_sound certQuantumOFPS2Witness h⟩

/-- Witness 7: 3×3 Classical–Quantum Homogeneous OFPS Certificate via Dilated Bezoutian!
    Companion operator `M3 = [[1/2, -1/4, 1/8], [1, 0, 0], [0, 1, 0]]` has
    `det(I - z M3) = 1 - z/2 + z²/4 - z³/8`. With `r = 3/2, scale = 64`,
    the dilated polynomial is identically `64 - 48w + 36w² - 27w³`! -/
def quantumWitnessMat3 : Mat3 :=
  { a00 := ⟨1, 2, by decide⟩, a01 := ⟨-1, 4, by decide⟩, a02 := ⟨1, 8, by decide⟩
  , a10 := qOne,              a11 := qZero,              a12 := qZero
  , a20 := qZero,             a21 := qOne,               a22 := qZero }

def certQuantumOFPS3Witness : ProbCert :=
  .quantumOFPS3 quantumWitnessMat3 ⟨3, 2, by decide⟩ (qOfInt 64) deg3BezU deg3BezD

theorem witness_quantumOFPS3_valid :
    checkProbCert certQuantumOFPS3Witness = true ∧ probCertSemantics certQuantumOFPS3Witness := by
  have h : checkProbCert certQuantumOFPS3Witness = true := by decide
  exact ⟨h, checkProbCert_sound certQuantumOFPS3Witness h⟩

/-- Witness 8: Exact Exponential Tail Bound Certificate via Dilated Bezoutian!
    For `O(z) = 1 / (2 - z)`, `r = 3/2`, `scale = 2`: `Q_dil(w) = 4 - 3w`,
    `H = [[7]]`, `U = [[1]]`, `D = [7]`, `O(3/2) = 2`, `N = 6`, `bound = 128/729`. -/
def certExpTailGeoHalf : ProbCert :=
  .expTail
    [qOne]
    [qOfInt 2, qOfInt (-1)]
    1
    ⟨3, 2, by decide⟩
    (qOfInt 2)
    [[qOne]]
    [qOfInt 7]
    6
    ⟨128, 729, by decide⟩

theorem witness_expTailGeoHalf_valid :
    checkProbCert certExpTailGeoHalf = true ∧ probCertSemantics certExpTailGeoHalf := by
  have h : checkProbCert certExpTailGeoHalf = true := by decide
  exact ⟨h, checkProbCert_sound certExpTailGeoHalf h⟩

/-! ## Section 4: Shared Executable Evaluator Helpers (for Golden Vector Parity) -/

/-- Compute reduced exact series coefficients `[c_0, ..., c_{n-1}]` of `P(z)/Q(z)`. -/
def evalSeriesReduced (P Qp : RatPoly) (n : Nat) : Option (List Q) :=
  match seriesUnroll P Qp n with
  | none => none
  | some cs => some (cs.map qReduce)

/-- Compute reduced exact mean and variance `(E[X], Var[X])` when `Q(1) ≠ 0`. -/
def evalMomentsReduced (P Qp : RatPoly) : Option (Q × Q) :=
  let q1 := polyEval Qp qOne
  if h : q1.num ≠ 0 then
    some (qReduce (firstMoment P Qp h), qReduce (exactVariance P Qp h))
  else
    none

end ProbCert
