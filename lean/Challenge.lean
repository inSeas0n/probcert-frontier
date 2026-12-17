import ProbCert

/-!
# The Theorems of ProbCert, Restated, and Their Axioms (`Challenge.lean`)

`lake build` builds this file. Structured after the Palomar / minimal-import `Challenge.lean`
convention (Pure `Init`-only Lean 4.37.0, `0` Mathlib):
- Each definitional `example` shows by `rfl` how every predicate and operator used by the main
  theorems unfolds into primitive Lean `Init` types (`Int`, `Nat`, `Bool`, `List`, `Prop`).
- Each theorem `example` restates all 28 audited headline theorems across all five ProbCert
  theorem families (`PC1a`–`PC1b`/`BUG1a`–`BUG1b`, `PC2a`–`PC2b`, `PC3a`–`PC3b`/`BUG3`,
  `PC4a`–`PC4b`/`BUG4`, `PC5`/`BUG5`/`DRed`, and unified `ProbCert` master soundness) with
  their full un-abbreviated types.
- Every `#guard_msgs` block fails the build unless every audited theorem matches its exact live
  axiom footprint strictly within `{propext, Classical.choice, Quot.sound}` (`1` zero-axiom,
  `3` `[propext]`-only, `24` `[propext, Classical.choice, Quot.sound]`; `0` `sorryAx`,
  `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` custom axioms).
-/

open ProbCert

namespace ProbCert.Challenge

/-! ## Definitions (Definitional Unfolding Checks) -/

example (n : Int) : qOfInt n = ⟨n, 1, by decide⟩ := rfl
example : qZero = qOfInt 0 := rfl
example : qOne = qOfInt 1 := rfl
example (a b : Q) : qEq a b = (a.num * b.den = b.num * a.den) := rfl
example (a b : Q) : qEqb a b = decide (a.num * b.den = b.num * a.den) := rfl
example (a b : Q) : qLe a b = (a.num * b.den ≤ b.num * a.den) := rfl
example (a b : Q) : qLeb a b = decide (a.num * b.den ≤ b.num * a.den) := rfl
example (a b : Q) : qLt a b = (a.num * b.den < b.num * a.den) := rfl
example (a b : Q) : qLtb a b = decide (a.num * b.den < b.num * a.den) := rfl
example (a : Q) : qNeg a = ⟨-a.num, a.den, a.den_pos⟩ := rfl
example (a b : Q) :
    qAdd a b = ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩ :=
  rfl
example (a b : Q) : qSub a b = qAdd a (qNeg b) := rfl
example (a b : Q) :
    qMul a b = ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩ := rfl
example (a : Q) : qSq a = qMul a a := rfl
example (a : Q) : qAbs a = ⟨Int.ofNat a.num.natAbs, a.den, a.den_pos⟩ := rfl
example (a : Q) : qPow a 0 = qOne := rfl
example (a : Q) (n : Nat) : qPow a (n + 1) = qMul a (qPow a n) := rfl
example (a : Q) (ha : 0 < a.num) : qInvPos a ha = ⟨a.den, a.num, ha⟩ := rfl
example (a b : Q) (hb : b.num ≠ 0) : qDiv a b hb = qMul a (qInv b hb) := rfl

example (z : Q) : polyEval [] z = qZero := rfl
example (c : Q) (cs : RatPoly) (z : Q) :
    polyEval (c :: cs) z = qAdd c (qMul z (polyEval cs z)) := rfl
example (q : RatPoly) : polyAdd [] q = q := rfl
example (a b : Q) (p q : RatPoly) : polyAdd (a :: p) (b :: q) = qAdd a b :: polyAdd p q := rfl
example (q : RatPoly) : polyMul [] q = [] := rfl
example (a : Q) (p q : RatPoly) :
    polyMul (a :: p) q = polyAdd (polyScale a q) (qZero :: polyMul p q) := rfl
example (n : Nat) : polyCoeff [] n = qZero := rfl
example (a : Q) (p : RatPoly) : polyCoeff (a :: p) 0 = a := rfl
example (a : Q) (p : RatPoly) (n : Nat) : polyCoeff (a :: p) (n + 1) = polyCoeff p n := rfl
example (A B P Qp : RatPoly) :
    checkBellmanResidual A B P Qp = polyEqb (polyMul A P) (polyMul B Qp) := rfl

example : qcZero = ⟨qZero, qZero⟩ := rfl
example : qcOne = ⟨qOne, qZero⟩ := rfl
example (a : Q) : qcOfQ a = ⟨a, qZero⟩ := rfl
example (a b : QComplex) : qcAdd a b = ⟨qAdd a.re b.re, qAdd a.im b.im⟩ := rfl
example (a : QComplex) : qcConj a = ⟨a.re, qNeg a.im⟩ := rfl
example (s : Q) (a : QComplex) : qcScale s a = ⟨qMul s a.re, qMul s a.im⟩ := rfl
example (a b : QComplex) :
    qcMul a b = ⟨qSub (qMul a.re b.re) (qMul a.im b.im), qAdd (qMul a.re b.im) (qMul a.im b.re)⟩ :=
  rfl
example (z : QComplex) : qcNormSq z = qAdd (qSq z.re) (qSq z.im) := rfl
example (a b : QComplex) : qcEq a b = (qEq a.re b.re ∧ qEq a.im b.im) := rfl
example (z : QComplex) : qcNeZero z = (¬ qcEq z qcZero) := rfl
example (z : QComplex) : qcPolyEval [] z = qcZero := rfl
example (c : Q) (cs : RatPoly) (z : QComplex) :
    qcPolyEval (c :: cs) z = qcAdd (qcOfQ c) (qcMul z (qcPolyEval cs z)) := rfl
example (p : RatPoly) :
    unitDiskZeroFree p = (∀ z : QComplex, qLe (qcNormSq z) qOne → qcNeZero (qcPolyEval p z)) :=
  rfl

example (a0 a1 : Q) :
    checkJuryDeg1 a0 a1 = (qLtb qZero a0 && qLtb a1 a0 && qLtb (qNeg a1) a0) := rfl
example (a0 a1 a2 : Q) :
    checkJuryDeg2 a0 a1 a2 =
      (qLtb qZero a0 && qLtb a2 a0 && qLtb (qNeg a2) a0 &&
       qLtb qZero (qAdd (qAdd a0 a1) a2) && qLtb qZero (qAdd (qSub a0 a1) a2)) := rfl
example (f : Nat → Q) : sumRange 0 f = qZero := rfl
example (n : Nat) (f : Nat → Q) : sumRange (n + 1) f = qAdd (sumRange n f) (f n) := rfl
example (c : Nat → Q) (d : Nat) (w : QComplex) :
    qcPolyEvalPow c d w = qcSumRange (d + 1) (fun k => qcScale (c k) (qcPow w k)) := rfl
example (c : Nat → Q) (d i j : Nat) :
    bezoutianEntry c d i j =
      sumRange (Nat.min i j + 1) (fun k =>
        qSub (qMul (c (i - k)) (c (j - k))) (qMul (c (d - i + k)) (c (d - j + k)))) := rfl
example (p : RatPoly) (r scale : Q) (k : Nat) :
    dilatedCoeff p r scale k = qMul scale (qMul (polyCoeff p k) (qPow r k)) := rfl
example (p : RatPoly) (d : Nat) (r scale : Q) (U : List (List Q)) (D : List Q) :
    checkDilatedBezoutian p d r scale U D =
      (decide (0 < d) &&
       decide (p.length ≤ d + 1) &&
       qLtb qOne r &&
       qLtb qZero scale &&
       allBelow d (fun k => qLtb qZero (vecGet D k)) &&
       allBelow d (fun i => qEqb (matGet U i i) qOne) &&
       allBelow d (fun i => allBelow i (fun j => qEqb (matGet U i j) qZero)) &&
       allBelow d (fun i => allBelow d (fun j =>
         let ct := dilatedCoeff p r scale
         let hij := bezoutianEntry ct d i j
         let recon := sumRange d (fun k => qMul (qMul (matGet U i k) (vecGet D k)) (matGet U j k))
         qEqb hij recon))) := rfl
example (zs : List QComplex) : evalMultiTerms [] zs = qcZero := rfl
example (c : Q) (exps : List Nat) (rest : List (Q × List Nat)) (zs : List QComplex) :
    evalMultiTerms ((c, exps) :: rest) zs =
      qcAdd (qcScale c (evalMonomial exps zs)) (evalMultiTerms rest zs) := rfl
example : sumAbsTerms [] = qZero := rfl
example (c : Q) (exps : List Nat) (rest : List (Q × List Nat)) :
    sumAbsTerms ((c, exps) :: rest) = qAdd (qAbs c) (sumAbsTerms rest) := rfl

example (u z : Q) : bivEval [] u z = qZero := rfl
example (p : RatPoly) (rest : BivPoly) (u z : Q) :
    bivEval (p :: rest) u z = qAdd (polyEval p z) (qMul u (bivEval rest u z)) := rfl
example (K : LoopKernel) (inputs : List (Q × Q)) (z : Q) :
    kernelDenomsNonzero K inputs z = (∀ p ∈ inputs, (bivEval K.den p.2 z).num ≠ 0) := rfl
example (K1 K2 : LoopKernel) :
    checkKernelEquiv K1 K2 = bivEqb (bivMul K1.num K2.den) (bivMul K2.num K1.den) := rfl

example (P Qp : RatPoly) :
    checkBayesEvidence P Qp = qLtb qZero (qMul (polyEval P qOne) (polyEval Qp qOne)) := rfl
example (P Qp : RatPoly) : bayesPostNum P Qp = polyScale (polyEval Qp qOne) P := rfl
example (P Qp : RatPoly) : bayesPostDen P Qp = polyScale (polyEval P qOne) Qp := rfl
example (M : Mat2) : tr2 M = qAdd M.m00 M.m11 := rfl
example (M : Mat2) : det2 M = qSub (qMul M.m00 M.m11) (qMul M.m01 M.m10) := rfl
example (M : Mat2) : charPolyIminusZ2 M = [qOne, qNeg (tr2 M), det2 M] := rfl
example (M : Mat2) : checkQuantumOFPS2 M = checkJuryDeg2 qOne (qNeg (tr2 M)) (det2 M) := rfl
example (f : Nat → Q) (N K : Nat) :
    tailMass f N K = sumRange K (fun k => if N ≤ k then f k else qZero) := rfl
example {State : Type} (dag : LoopDAG State) (envOld envNew : Nat → State) (dirty : Nat → Bool) :
    isDRedClosed dag envOld envNew dirty =
      ((∀ i, dirty i = false → envOld i = envNew i) ∧
       (∀ i j, j ∈ dag.deps i → dirty j = true → dirty i = true)) := rfl
example (n : Nat) (deps : Nat → List Nat) (dirty : Nat → Bool) :
    checkDRedClosed n deps dirty =
      allBelow n (fun i => if dirty i then true else !((deps i).any dirty)) := rfl

/-! ## Theorem Family PC1: Signed l1 Fixed Points, Oscillating Witness & Pole Refutations -/

example (A B P Qp : RatPoly) (h : checkBellmanResidual A B P Qp = true) (z : Q) :
    qEq (qMul (polyEval A z) (polyEval P z)) (qMul (polyEval B z) (polyEval Qp z)) :=
  bellman_residual_sound A B P Qp h z

example (gamma d exitErr : Q)
    (hg0 : qLe qZero gamma) (hg1 : qLt gamma qOne)
    (hd0 : qLe qZero d) (hcontr : qLe d (qMul gamma d))
    (he0 : qLe qZero exitErr) (hed : qLe exitErr d) :
    qEq d qZero ∧ qEq exitErr qZero :=
  signed_l1_contraction_uniqueness gamma d exitErr hg0 hg1 hd0 hcontr he0 hed

example :
    qEq (qMul (qOfInt 4) oscC0) qOne ∧
    qEq (qAdd (qMul (qOfInt 4) oscC1) (qMul (qOfInt (-2)) oscC0)) qZero ∧
    qEq (qAdd (qMul (qOfInt 4) oscC2) (qAdd (qMul (qOfInt (-2)) oscC1) oscC0)) qZero ∧
    qEq (qAdd (qMul (qOfInt 4) oscC3) (qAdd (qMul (qOfInt (-2)) oscC2) oscC1)) qZero ∧
    qLt oscC3 qZero :=
  pc1b_oscillating_signed_negative_coeff

example :
    checkBellmanResidual bug1aA bug1aB bug1aPFake bug1aQFake = true ∧
    qEq (polyEval bug1aQFake bug1aPole) qZero ∧
    qLt (qSq bug1aPole) qOne :=
  bug1a_spurious_positive_pole_witness

example :
    qEq (polyEval bug1bQUnit qOne) qZero ∧ qEq (qSq qOne) qOne :=
  bug1b_unit_circle_pole_witness

/-! ## Theorem Family PC2: Jury Criteria, Dilated Schur-Cohn-Bezoutian & Polydisk Zero-Freeness -/

example {p q : RatPoly} (hp : unitDiskZeroFree p) (hq : unitDiskZeroFree q) :
    unitDiskZeroFree (polyMul p q) :=
  unit_disk_zero_free_mul hp hq

example (a0 a1 : Q) (h : checkJuryDeg1 a0 a1 = true) :
    unitDiskZeroFree [a0, a1] :=
  jury_deg1_unit_disk_zero_free a0 a1 h

example (a0 a1 a2 : Q) (h : checkJuryDeg2 a0 a1 a2 = true) :
    unitDiskZeroFree [a0, a1, a2] :=
  jury_deg2_unit_disk_zero_free a0 a1 a2 h

example (c : Nat → Q) (d : Nat) (hd : 0 < d) (w : QComplex) :
    qEq (qSub (qcNormSq (qcPolyEvalPow c d w)) (qcNormSq (qcPolyEvalPow (fun k => c (d - k)) d w)))
        (qMul (qSub qOne (qcNormSq w))
          (sumRange d (fun i => sumRange d (fun j =>
            qMul (bezoutianEntry c d i j) (qcMul (qcPow w i) (qcConj (qcPow w j))).re)))) :=
  schur_cohn_bezoutian_identity c d hd w

example (d : Nat) (hd : 0 < d) (H U : Nat → Nat → Q) (D : Nat → Q) (w : QComplex)
    (hrecon : ∀ i j, i < d → j < d →
      qEq (H i j) (sumRange d (fun k => qMul (qMul (U i k) (D k)) (U j k))))
    (hU00 : qEq (U 0 0) qOne)
    (hUcol0 : ∀ i, 0 < i → i < d → qEq (U i 0) qZero)
    (hDpos : ∀ k, k < d → qLt qZero (D k)) :
    qLe (D 0) (sumRange d (fun i => sumRange d (fun j =>
      qMul (H i j) (qcMul (qcPow w i) (qcConj (qcPow w j))).re))) :=
  bezoutian_udut_quadratic_lower_bound d hd H U D w hrecon hU00 hUcol0 hDpos

example (p : RatPoly) (d : Nat) (r scale : Q) (U : List (List Q)) (D : List Q)
    (h : checkDilatedBezoutian p d r scale U D = true)
    (z : QComplex) (hz : qLe (qcNormSq z) qOne) :
    qLt qZero (qMul (qSub qOne (qInvPos (qSq r) (by
      unfold checkDilatedBezoutian at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, qLtb_true_iff] at h
      have hr1 := h.1.1.1.1.1.2
      unfold qLt qOne qOfInt at hr1; dsimp only at hr1
      have hrp : 0 < r.num := by have := r.den_pos; omega
      exact Int.mul_pos hrp hrp))) (vecGet D 0)) ∧
    qLe (qMul (qSub qOne (qInvPos (qSq r) (by
      unfold checkDilatedBezoutian at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, qLtb_true_iff] at h
      have hr1 := h.1.1.1.1.1.2
      unfold qLt qOne qOfInt at hr1; dsimp only at hr1
      have hrp : 0 < r.num := by have := r.den_pos; omega
      exact Int.mul_pos hrp hrp))) (vecGet D 0))
        (qMul (qSq scale) (qcNormSq (qcPolyEval p z))) :=
  checkDilatedBezoutian_lower_bound p d r scale U D h z hz

example (p : RatPoly) (d : Nat) (r scale : Q) (U : List (List Q)) (D : List Q)
    (h : checkDilatedBezoutian p d r scale U D = true) :
    unitDiskZeroFree p :=
  checkDilatedBezoutian_unit_disk_zero_free p d r scale U D h

example (c0 : Q) (tail : List (Q × List Nat)) (zs : List QComplex)
    (hdom : qLt (sumAbsTerms tail) c0)
    (hz : ∀ z ∈ zs, qLe (qcNormSq z) qOne) :
    qcNeZero (qcAdd (qcOfQ c0) (evalMultiTerms tail zs)) :=
  polydisk_diag_dom_zero_free c0 tail zs hdom hz

/-! ## Theorem Family PC3: Second-Order Loop Kernels, All-Inputs Equivalence & Separation -/

example (K : LoopKernel) (inputs : List (Q × Q)) (z : Q)
    (hden : kernelDenomsNonzero K inputs z) :
    qEq (qDiv (polyEval (composeKernelRat K inputs).1 z)
              (polyEval (composeKernelRat K inputs).2 z)
              (composeKernelRat_den_nonzero K inputs z hden))
        (evalMixtureSum K z inputs hden) :=
  composeKernelRat_eval_eq_sum K inputs z hden

example (K1 K2 : LoopKernel)
    (h : checkKernelEquiv K1 K2 = true)
    (inputs : List (Q × Q)) (z : Q)
    (hd1 : kernelDenomsNonzero K1 inputs z) (hd2 : kernelDenomsNonzero K2 inputs z) :
    qEq (qDiv (polyEval (composeKernelRat K1 inputs).1 z)
              (polyEval (composeKernelRat K1 inputs).2 z)
              (composeKernelRat_den_nonzero K1 inputs z hd1))
        (qDiv (polyEval (composeKernelRat K2 inputs).1 z)
              (polyEval (composeKernelRat K2 inputs).2 z)
              (composeKernelRat_den_nonzero K2 inputs z hd2)) :=
  kernel_equiv_all_inputs_sound K1 K2 h inputs z hd1 hd2

example :
    (∀ z : Q,
      qEq (bivEval bug3K1.num qZero z) (bivEval bug3K2.num qZero z) ∧
      qEq (bivEval bug3K1.den qZero z) (bivEval bug3K2.den qZero z)) ∧
    checkKernelEquiv bug3K1 bug3K2 = false ∧
    qLt qZero (bivEval bug3K1.den qHalf qHalf) ∧
    qLt qZero (bivEval bug3K2.den qHalf qHalf) ∧
    ¬ qEq (qMul (bivEval bug3K1.num qHalf qHalf) (bivEval bug3K2.den qHalf qHalf))
          (qMul (bivEval bug3K2.num qHalf qHalf) (bivEval bug3K1.den qHalf qHalf)) :=
  bug3_pointwise_vs_all_inputs_separation

/-! ## Theorem Family PC4: Bayesian Conditioning, Exact Moments & Classical-Quantum OFPS -/

example (P Qp : RatPoly) (h : checkBayesEvidence P Qp = true) :
    ∃ (hqPost1 : (polyEval (bayesPostDen P Qp) qOne).num ≠ 0),
      qEq (qDiv (polyEval (bayesPostNum P Qp) qOne)
                (polyEval (bayesPostDen P Qp) qOne) hqPost1) qOne :=
  bayes_posterior_normalized P Qp h

example (P Qp : RatPoly) (h : checkBayesEvidence P Qp = true)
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
              (qDiv (polyEval P qOne) (polyEval Qp qOne) hnz.2) hEvNz) :=
  bayes_posterior_pointwise P Qp h z hqz

example :
    checkBayesEvidence [qZero] [qOfInt 2, qOfInt (-1)] = false ∧
    qEq (polyEval [qZero] qOne) qZero :=
  bug4_zero_evidence_rejection

example (p : Q) (h1mp : (qSub qOne p).num ≠ 0) :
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
    qEq (exactVariance P Qp hq1) (qDiv p (qMul (qSub qOne p) (qSub qOne p)) (qMul_ne_zero h1mp h1mp)) :=
  geometric_exact_moments p h1mp

example (M : Mat2) (z : QComplex) :
    qcEq (qcPolyEval (charPolyIminusZ2 M) z) (qcDetIminusZ2 M z) :=
  charPolyIminusZ2_eq_det M z

example (M : Mat2) (h : checkQuantumOFPS2 M = true) :
    ∀ z : QComplex, qLe (qcNormSq z) qOne → qcNeZero (qcDetIminusZ2 M z) :=
  quantum_ofps2_unit_disk_zero_free M h

example (M : Mat3) (r scale : Q) (U : List (List Q)) (D : List Q)
    (h : checkDilatedBezoutian (charPolyIminusZ3 M) 3 r scale U D = true) :
    unitDiskZeroFree (charPolyIminusZ3 M) :=
  quantum_ofps3_unit_disk_zero_free M r scale U D h

/-! ## Theorem Family PC5, DRed Incremental Re-Certification & Unified Master Soundness -/

example (f : Nat → Q) (hf : ∀ k, qLe qZero (f k))
    (r O_r : Q) (hr : qLt qOne r) (N K : Nat)
    (hcap : qLe (sumRange K (fun k => qMul (f k) (qPow r k))) O_r) :
    let hrN_pos : qLt qZero (qPow r N) := qPow_pos (qLt_trans (by decide : qLt qZero qOne) hr) N
    let hrN_nz : (qPow r N).num ≠ 0 := by
      unfold qLt qZero qOfInt at hrN_pos; dsimp only at hrN_pos; omega
    qLe (tailMass f N K) (qDiv O_r (qPow r N) hrN_nz) :=
  exponential_tail_bound_of_pgf_cap f hf r O_r hr N K hcap

example :
    qEq (polyEval [qOfInt 2, qOfInt (-1)] (qOfInt 2)) qZero ∧
    checkJuryDeg1 (qOfInt 2) (qMul (qOfInt (-1)) (qOfInt 2)) = false :=
  bug5_pole_radius_witness

example {State : Type} (dag : LoopDAG State)
    (envOld envNew : Nat → State) (dirty : Nat → Bool)
    (hold : ∀ i, dag.validNode envOld i)
    (hclosed : isDRedClosed dag envOld envNew dirty)
    (hrecert : ∀ i, dirty i = true → dag.validNode envNew i) :
    ∀ i, dag.validNode envNew i :=
  dred_incremental_recert_sound dag envOld envNew dirty hold hclosed hrecert

example (n : Nat) (deps : Nat → List Nat) (dirty : Nat → Bool)
    (h : checkDRedClosed n deps dirty = true) :
    ∀ i, i < n → ∀ j, j ∈ deps i → dirty j = true → dirty i = true :=
  checkDRedClosed_sound n deps dirty h

example (c : ProbCert) (h : checkProbCert c = true) :
    probCertSemantics c :=
  checkProbCert_sound c h

/-! ## Strict Exact Axiom Pinning (`⊆ {propext, Classical.choice, Quot.sound}`, `0 sorryAx`) -/

/-- info: 'ProbCert.bellman_residual_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbCert.bellman_residual_sound

/-- info: 'ProbCert.signed_l1_contraction_uniqueness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbCert.signed_l1_contraction_uniqueness

/-- info: 'ProbCert.pc1b_oscillating_signed_negative_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbCert.pc1b_oscillating_signed_negative_coeff

/-- info: 'ProbCert.bug1a_spurious_positive_pole_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbCert.bug1a_spurious_positive_pole_witness

/-- info: 'ProbCert.bug1b_unit_circle_pole_witness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbCert.bug1b_unit_circle_pole_witness

/-- info: 'ProbCert.unit_disk_zero_free_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbCert.unit_disk_zero_free_mul

/-- info: 'ProbCert.jury_deg1_unit_disk_zero_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbCert.jury_deg1_unit_disk_zero_free

/-- info: 'ProbCert.jury_deg2_unit_disk_zero_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbCert.jury_deg2_unit_disk_zero_free

/-- info: 'ProbCert.schur_cohn_bezoutian_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbCert.schur_cohn_bezoutian_identity

/-- info: 'ProbCert.bezoutian_udut_quadratic_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbCert.bezoutian_udut_quadratic_lower_bound

/-- info: 'ProbCert.checkDilatedBezoutian_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbCert.checkDilatedBezoutian_lower_bound

/-- info: 'ProbCert.checkDilatedBezoutian_unit_disk_zero_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbCert.checkDilatedBezoutian_unit_disk_zero_free

/-- info: 'ProbCert.polydisk_diag_dom_zero_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbCert.polydisk_diag_dom_zero_free

/-- info: 'ProbCert.composeKernelRat_eval_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbCert.composeKernelRat_eval_eq_sum

/-- info: 'ProbCert.kernel_equiv_all_inputs_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbCert.kernel_equiv_all_inputs_sound

/-- info: 'ProbCert.bug3_pointwise_vs_all_inputs_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbCert.bug3_pointwise_vs_all_inputs_separation

/-- info: 'ProbCert.bayes_posterior_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbCert.bayes_posterior_normalized

/-- info: 'ProbCert.bayes_posterior_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbCert.bayes_posterior_pointwise

/-- info: 'ProbCert.bug4_zero_evidence_rejection' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbCert.bug4_zero_evidence_rejection

/-- info: 'ProbCert.geometric_exact_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbCert.geometric_exact_moments

/-- info: 'ProbCert.charPolyIminusZ2_eq_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbCert.charPolyIminusZ2_eq_det

/-- info: 'ProbCert.quantum_ofps2_unit_disk_zero_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbCert.quantum_ofps2_unit_disk_zero_free

/-- info: 'ProbCert.quantum_ofps3_unit_disk_zero_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbCert.quantum_ofps3_unit_disk_zero_free

/-- info: 'ProbCert.exponential_tail_bound_of_pgf_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbCert.exponential_tail_bound_of_pgf_cap

/-- info: 'ProbCert.bug5_pole_radius_witness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbCert.bug5_pole_radius_witness

/-- info: 'ProbCert.dred_incremental_recert_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProbCert.dred_incremental_recert_sound

/-- info: 'ProbCert.checkDRedClosed_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbCert.checkDRedClosed_sound

/-- info: 'ProbCert.checkProbCert_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbCert.checkProbCert_sound

end ProbCert.Challenge
