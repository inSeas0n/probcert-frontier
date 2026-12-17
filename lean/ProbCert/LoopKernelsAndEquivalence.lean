/-
  ProbCert v1.0.0 — Module 3: LoopKernelsAndEquivalence
  Pure Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 Classical.choice, 0 native_decide).

  Formalizes:
  1. Bivariate exact rational polynomials `BivPoly` in `(u, z)` with structural
     addition, negation, subtraction, `z`-polynomial scaling, multiplication,
     specialization `u ↦ u₀`, and evaluation homomorphisms over both `Q` and `QComplex`.
  2. Second-order rational loop kernels `K(u, z) = P(u, z) / Q(u, z)`.
  3. PC3a: Exact input-distribution rational composition `composeKernelRat`,
     linearity over input mixtures, weight-scaling equivariance, and exact
     rational pullback composition `f_in(G(z)/H(z)) * M(z)/N(z)`.
  4. PC3b: Decidable cross-multiplication kernel equivalence `checkKernelEquiv`,
     sound over all `(u, z) : Q × Q`, all `(u, z) : QComplex × QComplex`, and
     universally over EVERY finite input distribution `inputs : List (Q × Q)`.
  5. BUG3: Concrete witness separating pointwise equivalence at `u = 0` from
     all-inputs second-order kernel equivalence (`K1(u,z)=1/((2-z)(1-uz))` vs
     `K2(u,z)=1/((2-z)(1-u))` diverging at `(1/2, 1/2)`).
-/

import ProbCert.SignedFixedPointsAndL1
import ProbCert.SchurCohnBezoutianZeroFree

namespace ProbCert

/-! ## Section 1: Auxiliary Exact Rational Division Lemmas -/

theorem qMul_ne_zero {a b : Q} (ha : a.num ≠ 0) (hb : b.num ≠ 0) :
    (qMul a b).num ≠ 0 := by
  unfold qMul; dsimp only
  intro h
  cases Int.mul_eq_zero.mp h with
  | inl h1 => exact ha h1
  | inr h2 => exact hb h2

theorem qEq_num_ne_zero {a b : Q} (heq : qEq a b) (ha : a.num ≠ 0) : b.num ≠ 0 := by
  intro hb
  unfold qEq at heq
  rw [hb, Int.zero_mul] at heq
  cases Int.mul_eq_zero.mp heq with
  | inl h1 => exact ha h1
  | inr h2 =>
    have hd := b.den_pos
    omega

theorem qDiv_eq_iff_cross_mul (a b c d : Q) (hb : b.num ≠ 0) (hd : d.num ≠ 0) :
    qEq (qDiv a b hb) (qDiv c d hd) ↔ qEq (qMul a d) (qMul c b) := by
  constructor
  · intro h
    have h1 := qEq_mul_congr h (qEq_refl (qMul b d))
    have lhs : qEq (qMul (qDiv a b hb) (qMul b d)) (qMul a d) := by
      unfold qDiv
      have t1 : qEq (qMul (qMul a (qInv b hb)) (qMul b d))
                    (qMul a (qMul (qMul (qInv b hb) b) d)) := by
        refine qEq_trans (qMul_assoc a (qInv b hb) (qMul b d)) ?_
        exact qEq_mul_congr (qEq_refl a) (qEq_symm (qMul_assoc (qInv b hb) b d))
      have t2 : qEq (qMul (qInv b hb) b) qOne :=
        qEq_trans (qMul_comm (qInv b hb) b) (qMul_inv_right b hb)
      have t3 : qEq (qMul (qMul (qInv b hb) b) d) d :=
        qEq_trans (qEq_mul_congr t2 (qEq_refl d)) (qMul_one_left d)
      exact qEq_trans t1 (qEq_mul_congr (qEq_refl a) t3)
    have rhs : qEq (qMul (qDiv c d hd) (qMul b d)) (qMul c b) := by
      unfold qDiv
      have t0 : qEq (qMul b d) (qMul d b) := qMul_comm b d
      have t1 : qEq (qMul (qMul c (qInv d hd)) (qMul b d))
                    (qMul c (qMul (qMul (qInv d hd) d) b)) := by
        refine qEq_trans (qEq_mul_congr (qEq_refl _) t0) ?_
        refine qEq_trans (qMul_assoc c (qInv d hd) (qMul d b)) ?_
        exact qEq_mul_congr (qEq_refl c) (qEq_symm (qMul_assoc (qInv d hd) d b))
      have t2 : qEq (qMul (qInv d hd) d) qOne :=
        qEq_trans (qMul_comm (qInv d hd) d) (qMul_inv_right d hd)
      have t3 : qEq (qMul (qMul (qInv d hd) d) b) b :=
        qEq_trans (qEq_mul_congr t2 (qEq_refl b)) (qMul_one_left b)
      exact qEq_trans t1 (qEq_mul_congr (qEq_refl c) t3)
    exact qEq_trans (qEq_symm lhs) (qEq_trans h1 rhs)
  · intro hcross
    have hinvbd : (qMul b d).num ≠ 0 := qMul_ne_zero hb hd
    have h1 := qEq_mul_congr hcross (qEq_refl (qMul (qInv b hb) (qInv d hd)))
    have lhs : qEq (qMul (qMul a d) (qMul (qInv b hb) (qInv d hd))) (qDiv a b hb) := by
      unfold qDiv
      have t1 : qEq (qMul (qMul a d) (qMul (qInv b hb) (qInv d hd)))
                    (qMul (qMul a (qInv b hb)) (qMul d (qInv d hd))) := by
        have s1 := qMul_assoc a d (qMul (qInv b hb) (qInv d hd))
        have s2 : qEq (qMul d (qMul (qInv b hb) (qInv d hd)))
                      (qMul (qInv b hb) (qMul d (qInv d hd))) := by
          refine qEq_trans (qEq_symm (qMul_assoc d (qInv b hb) (qInv d hd))) ?_
          refine qEq_trans (qEq_mul_congr (qMul_comm d (qInv b hb)) (qEq_refl _)) ?_
          exact qMul_assoc (qInv b hb) d (qInv d hd)
        have s3 := qEq_trans s1 (qEq_mul_congr (qEq_refl a) s2)
        exact qEq_trans s3 (qEq_symm (qMul_assoc a (qInv b hb) (qMul d (qInv d hd))))
      exact qEq_trans t1 (qEq_trans (qEq_mul_congr (qEq_refl _) (qMul_inv_right d hd))
                                    (qMul_one_right _))
    have rhs : qEq (qMul (qMul c b) (qMul (qInv b hb) (qInv d hd))) (qDiv c d hd) := by
      unfold qDiv
      have t1 : qEq (qMul (qMul c b) (qMul (qInv b hb) (qInv d hd)))
                    (qMul (qMul c (qInv d hd)) (qMul b (qInv b hb))) := by
        have s1 := qMul_assoc c b (qMul (qInv b hb) (qInv d hd))
        have s2 : qEq (qMul b (qMul (qInv b hb) (qInv d hd)))
                      (qMul (qInv d hd) (qMul b (qInv b hb))) := by
          refine qEq_trans (qEq_symm (qMul_assoc b (qInv b hb) (qInv d hd))) ?_
          exact qMul_comm (qMul b (qInv b hb)) (qInv d hd)
        have s3 := qEq_trans s1 (qEq_mul_congr (qEq_refl c) s2)
        exact qEq_trans s3 (qEq_symm (qMul_assoc c (qInv d hd) (qMul b (qInv b hb))))
      exact qEq_trans t1 (qEq_trans (qEq_mul_congr (qEq_refl _) (qMul_inv_right b hb))
                                    (qMul_one_right _))
    have _ := hinvbd
    exact qEq_trans (qEq_symm lhs) (qEq_trans h1 rhs)

theorem qDiv_add (a b c d : Q) (hb : b.num ≠ 0) (hd : d.num ≠ 0) :
    qEq (qAdd (qDiv a b hb) (qDiv c d hd))
        (qDiv (qAdd (qMul a d) (qMul c b)) (qMul b d) (qMul_ne_zero hb hd)) := by
  have h1 : qEq (qMul (qAdd (qDiv a b hb) (qDiv c d hd)) (qMul b d))
                (qAdd (qMul a d) (qMul c b)) := by
    refine qEq_trans (qAdd_mul (qDiv a b hb) (qDiv c d hd) (qMul b d)) ?_
    have t1 : qEq (qMul (qDiv a b hb) (qMul b d)) (qMul a d) := by
      unfold qDiv
      have s1 := qMul_assoc a (qInv b hb) (qMul b d)
      have s2 := qEq_symm (qMul_assoc (qInv b hb) b d)
      have s3 : qEq (qMul (qMul (qInv b hb) b) d) d :=
        qEq_trans (qEq_mul_congr (qEq_trans (qMul_comm _ _) (qMul_inv_right b hb)) (qEq_refl d))
                  (qMul_one_left d)
      exact qEq_trans s1 (qEq_mul_congr (qEq_refl a) (qEq_trans s2 s3))
    have t2 : qEq (qMul (qDiv c d hd) (qMul b d)) (qMul c b) := by
      unfold qDiv
      have s0 := qEq_mul_congr (qEq_refl (qMul c (qInv d hd))) (qMul_comm b d)
      have s1 := qMul_assoc c (qInv d hd) (qMul d b)
      have s2 := qEq_symm (qMul_assoc (qInv d hd) d b)
      have s3 : qEq (qMul (qMul (qInv d hd) d) b) b :=
        qEq_trans (qEq_mul_congr (qEq_trans (qMul_comm _ _) (qMul_inv_right d hd)) (qEq_refl b))
                  (qMul_one_left b)
      exact qEq_trans s0 (qEq_trans s1 (qEq_mul_congr (qEq_refl c) (qEq_trans s2 s3)))
    exact qEq_add_congr t1 t2
  have hbd := qMul_ne_zero hb hd
  have h2 := qEq_mul_congr h1 (qEq_refl (qInv (qMul b d) hbd))
  have lhs : qEq (qMul (qMul (qAdd (qDiv a b hb) (qDiv c d hd)) (qMul b d))
                       (qInv (qMul b d) hbd))
                 (qAdd (qDiv a b hb) (qDiv c d hd)) :=
    qEq_trans (qMul_assoc _ _ _)
      (qEq_trans (qEq_mul_congr (qEq_refl _) (qMul_inv_right _ hbd)) (qMul_one_right _))
  exact qEq_trans (qEq_symm lhs) h2

theorem qMul_qDiv (s a b : Q) (hb : b.num ≠ 0) :
    qEq (qMul s (qDiv a b hb)) (qDiv (qMul s a) b hb) := by
  unfold qDiv
  exact qEq_symm (qMul_assoc s a (qInv b hb))

theorem qDiv_mul (a b c d : Q) (hb : b.num ≠ 0) (hd : d.num ≠ 0) :
    qEq (qMul (qDiv a b hb) (qDiv c d hd))
        (qDiv (qMul a c) (qMul b d) (qMul_ne_zero hb hd)) := by
  have hbd := qMul_ne_zero hb hd
  have h1 : qEq (qMul (qMul (qDiv a b hb) (qDiv c d hd)) (qMul b d)) (qMul a c) := by
    have s1 : qEq (qMul (qMul (qDiv a b hb) (qDiv c d hd)) (qMul b d))
                  (qMul (qMul (qDiv a b hb) b) (qMul (qDiv c d hd) d)) := by
      have p1 := qMul_assoc (qDiv a b hb) (qDiv c d hd) (qMul b d)
      have p2 : qEq (qMul (qDiv c d hd) (qMul b d)) (qMul b (qMul (qDiv c d hd) d)) := by
        refine qEq_trans (qEq_symm (qMul_assoc (qDiv c d hd) b d)) ?_
        refine qEq_trans (qEq_mul_congr (qMul_comm (qDiv c d hd) b) (qEq_refl d)) ?_
        exact qMul_assoc b (qDiv c d hd) d
      have p3 := qEq_trans p1 (qEq_mul_congr (qEq_refl _) p2)
      exact qEq_trans p3 (qEq_symm (qMul_assoc (qDiv a b hb) b (qMul (qDiv c d hd) d)))
    have hb1 : qEq (qMul (qDiv a b hb) b) a := by
      unfold qDiv
      exact qEq_trans (qMul_assoc a (qInv b hb) b)
        (qEq_trans (qEq_mul_congr (qEq_refl a) (qEq_trans (qMul_comm _ _) (qMul_inv_right b hb)))
                   (qMul_one_right a))
    have hd1 : qEq (qMul (qDiv c d hd) d) c := by
      unfold qDiv
      exact qEq_trans (qMul_assoc c (qInv d hd) d)
        (qEq_trans (qEq_mul_congr (qEq_refl c) (qEq_trans (qMul_comm _ _) (qMul_inv_right d hd)))
                   (qMul_one_right c))
    exact qEq_trans s1 (qEq_mul_congr hb1 hd1)
  have h2 := qEq_mul_congr h1 (qEq_refl (qInv (qMul b d) hbd))
  have lhs : qEq (qMul (qMul (qMul (qDiv a b hb) (qDiv c d hd)) (qMul b d)) (qInv (qMul b d) hbd))
                 (qMul (qDiv a b hb) (qDiv c d hd)) :=
    qEq_trans (qMul_assoc _ _ _)
      (qEq_trans (qEq_mul_congr (qEq_refl _) (qMul_inv_right _ hbd)) (qMul_one_right _))
  exact qEq_trans (qEq_symm lhs) h2

/-! ## Section 2: Bivariate Exact Rational Polynomials `BivPoly` in `(u, z)` -/

/-- Bivariate polynomial `∑_{i=0}^{deg_u} p_i(z) * u^i` in Horner representation. -/
abbrev BivPoly := List RatPoly

def bivEval : BivPoly → Q → Q → Q
  | [], _, _ => qZero
  | p :: rest, u, z => qAdd (polyEval p z) (qMul u (bivEval rest u z))

def bivEvalComplex : BivPoly → QComplex → QComplex → QComplex
  | [], _, _ => qcZero
  | p :: rest, u, z => qcAdd (qcPolyEval p z) (qcMul u (bivEvalComplex rest u z))

def bivAdd : BivPoly → BivPoly → BivPoly
  | [], q => q
  | p :: ps, [] => p :: ps
  | p :: ps, q :: qs => polyAdd p q :: bivAdd ps qs

def bivNeg : BivPoly → BivPoly
  | [] => []
  | p :: ps => polyNeg p :: bivNeg ps

def bivSub (A B : BivPoly) : BivPoly :=
  bivAdd A (bivNeg B)

def bivScalePoly (s : RatPoly) : BivPoly → BivPoly
  | [] => []
  | p :: ps => polyMul s p :: bivScalePoly s ps

def bivMul : BivPoly → BivPoly → BivPoly
  | [], _ => []
  | p :: ps, B => bivAdd (bivScalePoly p B) ([] :: bivMul ps B)

def bivIsZero : BivPoly → Bool
  | [] => true
  | p :: ps => polyIsZero p && bivIsZero ps

def bivEqb : BivPoly → BivPoly → Bool
  | [], B => bivIsZero B
  | p :: ps, [] => polyIsZero p && bivIsZero ps
  | p :: ps, q :: qs => polyEqb p q && bivEqb ps qs

/-- Specialize the input variable `u` to a rational value `u₀`, yielding a `RatPoly` in `z`. -/
def bivEvalAtU : BivPoly → Q → RatPoly
  | [], _ => []
  | p :: rest, u => polyAdd p (polyScale u (bivEvalAtU rest u))

/-! ## Section 3: Bivariate Evaluation Homomorphisms (Rational & Complex) -/

theorem bivEval_add (A B : BivPoly) (u z : Q) :
    qEq (bivEval (bivAdd A B) u z) (qAdd (bivEval A u z) (bivEval B u z)) := by
  induction A generalizing B with
  | nil =>
    simp only [bivAdd, bivEval]
    exact qEq_symm (qAdd_zero_left (bivEval B u z))
  | cons p ps ih =>
    cases B with
    | nil =>
      simp only [bivAdd, bivEval]
      exact qEq_symm (qAdd_zero_right _)
    | cons q qs =>
      simp only [bivAdd, bivEval]
      have h1 := polyEval_add p q z
      have h2 := ih qs
      have h3 := qEq_trans (qEq_mul_congr (qEq_refl u) h2)
                           (qMul_add u (bivEval ps u z) (bivEval qs u z))
      have h4 := qEq_add_congr h1 h3
      have hrearr : qEq (qAdd (qAdd (polyEval p z) (polyEval q z))
                              (qAdd (qMul u (bivEval ps u z)) (qMul u (bivEval qs u z))))
                        (qAdd (qAdd (polyEval p z) (qMul u (bivEval ps u z)))
                              (qAdd (polyEval q z) (qMul u (bivEval qs u z)))) := by
        have a1 := qAdd_assoc (polyEval p z) (polyEval q z)
                     (qAdd (qMul u (bivEval ps u z)) (qMul u (bivEval qs u z)))
        have a2 := qEq_symm (qAdd_assoc (polyEval q z) (qMul u (bivEval ps u z))
                     (qMul u (bivEval qs u z)))
        have a3 := qEq_add_congr (qAdd_comm (polyEval q z) (qMul u (bivEval ps u z)))
                     (qEq_refl (qMul u (bivEval qs u z)))
        have a4 := qAdd_assoc (qMul u (bivEval ps u z)) (polyEval q z) (qMul u (bivEval qs u z))
        have mid := qEq_trans a2 (qEq_trans a3 a4)
        exact qEq_trans (qEq_trans a1 (qEq_add_congr (qEq_refl _) mid))
                        (qEq_symm (qAdd_assoc _ _ _))
      exact qEq_trans h4 hrearr

theorem bivEval_neg (A : BivPoly) (u z : Q) :
    qEq (bivEval (bivNeg A) u z) (qNeg (bivEval A u z)) := by
  induction A with
  | nil => simp only [bivNeg, bivEval]; decide
  | cons p ps ih =>
    simp only [bivNeg, bivEval]
    have h1 := polyEval_neg p z
    have h2 := qEq_trans (qEq_mul_congr (qEq_refl u) ih) (qNeg_mul_right u (bivEval ps u z))
    exact qEq_trans (qEq_add_congr h1 h2) (qEq_symm (qNeg_add _ _))

theorem bivEval_sub (A B : BivPoly) (u z : Q) :
    qEq (bivEval (bivSub A B) u z) (qSub (bivEval A u z) (bivEval B u z)) := by
  unfold bivSub
  exact qEq_trans (bivEval_add A (bivNeg B) u z)
                  (qEq_add_congr (qEq_refl _) (bivEval_neg B u z))

theorem bivEval_scalePoly (s : RatPoly) (B : BivPoly) (u z : Q) :
    qEq (bivEval (bivScalePoly s B) u z) (qMul (polyEval s z) (bivEval B u z)) := by
  induction B with
  | nil =>
    simp only [bivScalePoly, bivEval]
    exact qEq_symm (qMul_zero_right (polyEval s z))
  | cons q qs ih =>
    simp only [bivScalePoly, bivEval]
    have h1 := polyEval_mul s q z
    have h2 : qEq (qMul u (bivEval (bivScalePoly s qs) u z))
                  (qMul (polyEval s z) (qMul u (bivEval qs u z))) := by
      refine qEq_trans (qEq_mul_congr (qEq_refl u) ih) ?_
      refine qEq_trans (qEq_symm (qMul_assoc u (polyEval s z) (bivEval qs u z))) ?_
      refine qEq_trans (qEq_mul_congr (qMul_comm u (polyEval s z)) (qEq_refl _)) ?_
      exact qMul_assoc (polyEval s z) u (bivEval qs u z)
    exact qEq_trans (qEq_add_congr h1 h2) (qEq_symm (qMul_add _ _ _))

theorem bivEval_mul (A B : BivPoly) (u z : Q) :
    qEq (bivEval (bivMul A B) u z) (qMul (bivEval A u z) (bivEval B u z)) := by
  induction A with
  | nil =>
    simp only [bivMul, bivEval]
    exact qEq_symm (qMul_zero_left (bivEval B u z))
  | cons p ps ih =>
    simp only [bivMul]
    have h1 := bivEval_add (bivScalePoly p B) ([] :: bivMul ps B) u z
    have h2 := bivEval_scalePoly p B u z
    have h3 : qEq (bivEval ([] :: bivMul ps B) u z)
                  (qMul (qMul u (bivEval ps u z)) (bivEval B u z)) := by
      simp only [bivEval, polyEval]
      refine qEq_trans (qAdd_zero_left _) ?_
      exact qEq_trans (qEq_mul_congr (qEq_refl u) ih)
                      (qEq_symm (qMul_assoc u (bivEval ps u z) (bivEval B u z)))
    have h4 := qEq_trans h1 (qEq_add_congr h2 h3)
    exact qEq_trans h4 (qEq_symm (qAdd_mul (polyEval p z) (qMul u (bivEval ps u z)) (bivEval B u z)))

theorem bivIsZero_eval_sound (A : BivPoly) (h : bivIsZero A = true) (u z : Q) :
    qEq (bivEval A u z) qZero := by
  induction A with
  | nil => simp only [bivEval]; exact qEq_refl qZero
  | cons p ps ih =>
    simp only [bivIsZero, Bool.and_eq_true] at h
    simp only [bivEval]
    have hp := polyIsZero_eval_sound p h.1 z
    have hps := ih h.2
    have hmul := qEq_trans (qEq_mul_congr (qEq_refl u) hps) (qMul_zero_right u)
    exact qEq_trans (qEq_add_congr hp hmul) (qAdd_zero_left qZero)

theorem bivEqb_eval_sound (A B : BivPoly) (h : bivEqb A B = true) (u z : Q) :
    qEq (bivEval A u z) (bivEval B u z) := by
  induction A generalizing B with
  | nil =>
    simp only [bivEqb] at h
    simp only [bivEval]
    exact qEq_symm (bivIsZero_eval_sound B h u z)
  | cons p ps ih =>
    cases B with
    | nil =>
      simp only [bivEqb, Bool.and_eq_true] at h
      simp only [bivEval]
      have hp := polyIsZero_eval_sound p h.1 z
      have hps := bivIsZero_eval_sound ps h.2 u z
      have hmul := qEq_trans (qEq_mul_congr (qEq_refl u) hps) (qMul_zero_right u)
      exact qEq_trans (qEq_add_congr hp hmul) (qAdd_zero_left qZero)
    | cons q qs =>
      simp only [bivEqb, Bool.and_eq_true] at h
      simp only [bivEval]
      have hp := polyEqb_eval_sound p q h.1 z
      have hps := ih qs h.2
      exact qEq_add_congr hp (qEq_mul_congr (qEq_refl u) hps)

theorem polyEval_bivEvalAtU (A : BivPoly) (u z : Q) :
    qEq (polyEval (bivEvalAtU A u) z) (bivEval A u z) := by
  induction A with
  | nil => simp only [bivEvalAtU, polyEval, bivEval]; exact qEq_refl qZero
  | cons p ps ih =>
    simp only [bivEvalAtU, bivEval]
    refine qEq_trans (polyEval_add p (polyScale u (bivEvalAtU ps u)) z) ?_
    refine qEq_add_congr (qEq_refl (polyEval p z)) ?_
    exact qEq_trans (polyEval_scale u (bivEvalAtU ps u) z)
                    (qEq_mul_congr (qEq_refl u) ih)

/-! ### Complex Bivariate Evaluation Homomorphisms -/

theorem qcPolyIsZero_eval_sound (p : RatPoly) (h : polyIsZero p = true) (z : QComplex) :
    qcEq (qcPolyEval p z) qcZero := by
  induction p with
  | nil => simp only [qcPolyEval]; exact qcEq_refl qcZero
  | cons a rest ih =>
    simp only [polyIsZero, Bool.and_eq_true, qEqb_true_iff] at h
    simp only [qcPolyEval]
    have ha : qcEq (qcOfQ a) qcZero := ⟨h.1, qEq_refl qZero⟩
    have hr := ih h.2
    have hm := qcEq_trans (qcEq_mul_congr (qcEq_refl z) hr) (qcMul_zero_right z)
    exact qcEq_trans (qcEq_add_congr ha hm) (qcAdd_zero_left qcZero)

theorem qcPolyEqb_eval_sound (p q : RatPoly) (h : polyEqb p q = true) (z : QComplex) :
    qcEq (qcPolyEval p z) (qcPolyEval q z) := by
  induction p generalizing q with
  | nil =>
    simp only [polyEqb] at h
    simp only [qcPolyEval]
    exact qcEq_symm (qcPolyIsZero_eval_sound q h z)
  | cons a ps ih =>
    cases q with
    | nil =>
      simp only [polyEqb, Bool.and_eq_true, qEqb_true_iff] at h
      simp only [qcPolyEval]
      have ha : qcEq (qcOfQ a) qcZero := ⟨h.1, qEq_refl qZero⟩
      have hr := qcPolyIsZero_eval_sound ps h.2 z
      have hm := qcEq_trans (qcEq_mul_congr (qcEq_refl z) hr) (qcMul_zero_right z)
      exact qcEq_trans (qcEq_add_congr ha hm) (qcAdd_zero_left qcZero)
    | cons b qs =>
      simp only [polyEqb, Bool.and_eq_true, qEqb_true_iff] at h
      simp only [qcPolyEval]
      have hab : qcEq (qcOfQ a) (qcOfQ b) := ⟨h.1, qEq_refl qZero⟩
      exact qcEq_add_congr hab (qcEq_mul_congr (qcEq_refl z) (ih qs h.2))

theorem bivEvalComplex_add (A B : BivPoly) (u z : QComplex) :
    qcEq (bivEvalComplex (bivAdd A B) u z)
         (qcAdd (bivEvalComplex A u z) (bivEvalComplex B u z)) := by
  induction A generalizing B with
  | nil =>
    simp only [bivAdd, bivEvalComplex]
    exact qcEq_symm (qcAdd_zero_left _)
  | cons p ps ih =>
    cases B with
    | nil =>
      simp only [bivAdd, bivEvalComplex]
      exact qcEq_symm (qcAdd_zero_right _)
    | cons q qs =>
      simp only [bivAdd, bivEvalComplex]
      have h1 := qcPolyEval_add p q z
      have h2 := qcEq_trans (qcEq_mul_congr (qcEq_refl u) (ih qs))
                            (qcMul_add u (bivEvalComplex ps u z) (bivEvalComplex qs u z))
      have h3 := qcEq_add_congr h1 h2
      have hrearr : qcEq (qcAdd (qcAdd (qcPolyEval p z) (qcPolyEval q z))
                                (qcAdd (qcMul u (bivEvalComplex ps u z)) (qcMul u (bivEvalComplex qs u z))))
                         (qcAdd (qcAdd (qcPolyEval p z) (qcMul u (bivEvalComplex ps u z)))
                                (qcAdd (qcPolyEval q z) (qcMul u (bivEvalComplex qs u z)))) := by
        have a1 := qcAdd_assoc (qcPolyEval p z) (qcPolyEval q z)
                     (qcAdd (qcMul u (bivEvalComplex ps u z)) (qcMul u (bivEvalComplex qs u z)))
        have a2 := qcEq_symm (qcAdd_assoc (qcPolyEval q z) (qcMul u (bivEvalComplex ps u z))
                     (qcMul u (bivEvalComplex qs u z)))
        have a3 := qcEq_add_congr (qcAdd_comm (qcPolyEval q z) (qcMul u (bivEvalComplex ps u z)))
                     (qcEq_refl (qcMul u (bivEvalComplex qs u z)))
        have a4 := qcAdd_assoc (qcMul u (bivEvalComplex ps u z)) (qcPolyEval q z)
                     (qcMul u (bivEvalComplex qs u z))
        exact qcEq_trans (qcEq_trans a1 (qcEq_add_congr (qcEq_refl _) (qcEq_trans a2 (qcEq_trans a3 a4))))
                         (qcEq_symm (qcAdd_assoc _ _ _))
      exact qcEq_trans h3 hrearr

theorem bivEvalComplex_scalePoly (s : RatPoly) (B : BivPoly) (u z : QComplex) :
    qcEq (bivEvalComplex (bivScalePoly s B) u z)
         (qcMul (qcPolyEval s z) (bivEvalComplex B u z)) := by
  induction B with
  | nil =>
    simp only [bivScalePoly, bivEvalComplex]
    exact qcEq_symm (qcMul_zero_right _)
  | cons q qs ih =>
    simp only [bivScalePoly, bivEvalComplex]
    have h1 := qcPolyEval_mul s q z
    have h2 : qcEq (qcMul u (bivEvalComplex (bivScalePoly s qs) u z))
                   (qcMul (qcPolyEval s z) (qcMul u (bivEvalComplex qs u z))) := by
      refine qcEq_trans (qcEq_mul_congr (qcEq_refl u) ih) ?_
      refine qcEq_trans (qcEq_symm (qcMul_assoc u (qcPolyEval s z) (bivEvalComplex qs u z))) ?_
      refine qcEq_trans (qcEq_mul_congr (qcMul_comm u (qcPolyEval s z)) (qcEq_refl _)) ?_
      exact qcMul_assoc (qcPolyEval s z) u (bivEvalComplex qs u z)
    exact qcEq_trans (qcEq_add_congr h1 h2) (qcEq_symm (qcMul_add _ _ _))

theorem bivEvalComplex_mul (A B : BivPoly) (u z : QComplex) :
    qcEq (bivEvalComplex (bivMul A B) u z)
         (qcMul (bivEvalComplex A u z) (bivEvalComplex B u z)) := by
  induction A with
  | nil =>
    simp only [bivMul, bivEvalComplex]
    exact qcEq_symm (qcMul_zero_left _)
  | cons p ps ih =>
    simp only [bivMul]
    have h1 := bivEvalComplex_add (bivScalePoly p B) ([] :: bivMul ps B) u z
    have h2 := bivEvalComplex_scalePoly p B u z
    have h3 : qcEq (bivEvalComplex ([] :: bivMul ps B) u z)
                   (qcMul (qcMul u (bivEvalComplex ps u z)) (bivEvalComplex B u z)) := by
      simp only [bivEvalComplex, qcPolyEval]
      refine qcEq_trans (qcAdd_zero_left _) ?_
      exact qcEq_trans (qcEq_mul_congr (qcEq_refl u) ih)
                       (qcEq_symm (qcMul_assoc u (bivEvalComplex ps u z) (bivEvalComplex B u z)))
    have h4 := qcEq_trans h1 (qcEq_add_congr h2 h3)
    exact qcEq_trans h4 (qcEq_symm (qcAdd_mul _ _ _))

theorem bivIsZero_evalComplex_sound (A : BivPoly) (h : bivIsZero A = true) (u z : QComplex) :
    qcEq (bivEvalComplex A u z) qcZero := by
  induction A with
  | nil => simp only [bivEvalComplex]; exact qcEq_refl qcZero
  | cons p ps ih =>
    simp only [bivIsZero, Bool.and_eq_true] at h
    simp only [bivEvalComplex]
    have hp := qcPolyIsZero_eval_sound p h.1 z
    have hps := ih h.2
    have hm := qcEq_trans (qcEq_mul_congr (qcEq_refl u) hps) (qcMul_zero_right u)
    exact qcEq_trans (qcEq_add_congr hp hm) (qcAdd_zero_left qcZero)

theorem bivEqb_evalComplex_sound (A B : BivPoly) (h : bivEqb A B = true) (u z : QComplex) :
    qcEq (bivEvalComplex A u z) (bivEvalComplex B u z) := by
  induction A generalizing B with
  | nil =>
    simp only [bivEqb] at h
    simp only [bivEvalComplex]
    exact qcEq_symm (bivIsZero_evalComplex_sound B h u z)
  | cons p ps ih =>
    cases B with
    | nil =>
      simp only [bivEqb, Bool.and_eq_true] at h
      simp only [bivEvalComplex]
      have hp := qcPolyIsZero_eval_sound p h.1 z
      have hps := bivIsZero_evalComplex_sound ps h.2 u z
      have hm := qcEq_trans (qcEq_mul_congr (qcEq_refl u) hps) (qcMul_zero_right u)
      exact qcEq_trans (qcEq_add_congr hp hm) (qcAdd_zero_left qcZero)
    | cons q qs =>
      simp only [bivEqb, Bool.and_eq_true] at h
      simp only [bivEvalComplex]
      exact qcEq_add_congr (qcPolyEqb_eval_sound p q h.1 z)
                           (qcEq_mul_congr (qcEq_refl u) (ih qs h.2))

/-! ## Section 4: Second-Order Loop Kernels & Exact Input Composition (PC3a) -/

/-- A second-order rational loop kernel `K(u, z) = num(u, z) / den(u, z)`. -/
structure LoopKernel where
  num : BivPoly
  den : BivPoly
  deriving Repr

/-- Exact rational composition of a second-order loop kernel `K(u, z)` with any
    finite weighted input distribution `inputs : List (Q × Q)` of `(weight, u_k)` pairs,
    returning an exact univariate rational generating function `(P_out(z), Q_out(z))`. -/
def composeKernelRat (K : LoopKernel) : List (Q × Q) → RatPoly × RatPoly
  | [] => ([], [qOne])
  | (w, u) :: rest =>
    let p1 := polyScale w (bivEvalAtU K.num u)
    let q1 := bivEvalAtU K.den u
    let pq2 := composeKernelRat K rest
    (polyAdd (polyMul p1 pq2.2) (polyMul pq2.1 q1), polyMul q1 pq2.2)

/-- Scale all weights in an input mixture by a rational factor `c`. -/
def scaleInputWeights (c : Q) : List (Q × Q) → List (Q × Q)
  | [] => []
  | (w, u) :: rest => (qMul c w, u) :: scaleInputWeights c rest

/-- Nonzero-denominator validity of `K` across an input mixture at point `z`. -/
def kernelDenomsNonzero (K : LoopKernel) (inputs : List (Q × Q)) (z : Q) : Prop :=
  ∀ p ∈ inputs, (bivEval K.den p.2 z).num ≠ 0

theorem composeKernelRat_den_nonzero (K : LoopKernel) (inputs : List (Q × Q)) (z : Q)
    (hden : kernelDenomsNonzero K inputs z) :
    (polyEval (composeKernelRat K inputs).2 z).num ≠ 0 := by
  induction inputs with
  | nil =>
    simp only [composeKernelRat, polyEval]
    unfold qAdd qMul qOne qZero qOfInt; dsimp only
    have hd := z.den_pos
    omega
  | cons wu rest ih =>
    rcases wu with ⟨w, u⟩
    simp only [composeKernelRat]
    have h1 : (bivEval K.den u z).num ≠ 0 := hden (w, u) (List.Mem.head rest)
    have h1' : (polyEval (bivEvalAtU K.den u) z).num ≠ 0 :=
      qEq_num_ne_zero (qEq_symm (polyEval_bivEvalAtU K.den u z)) h1
    have hrest : kernelDenomsNonzero K rest z := fun p hp => hden p (List.Mem.tail (w, u) hp)
    have h2 : (polyEval (composeKernelRat K rest).2 z).num ≠ 0 := ih hrest
    have hm := qMul_ne_zero h1' h2
    exact qEq_num_ne_zero (qEq_symm (polyEval_mul (bivEvalAtU K.den u) (composeKernelRat K rest).2 z)) hm

/-- Direct pointwise weighted sum `∑_{(w, u) ∈ inputs} w * (P(u, z) / Q(u, z))`. -/
def evalMixtureSum (K : LoopKernel) (z : Q) :
    (inputs : List (Q × Q)) → kernelDenomsNonzero K inputs z → Q
  | [], _ => qZero
  | (w, u) :: rest, hden =>
    let hu : (bivEval K.den u z).num ≠ 0 := hden (w, u) (List.Mem.head rest)
    let hrest : kernelDenomsNonzero K rest z := fun p hp => hden p (List.Mem.tail (w, u) hp)
    qAdd (qMul w (qDiv (bivEval K.num u z) (bivEval K.den u z) hu))
         (evalMixtureSum K z rest hrest)

/-- PC3a (Exact Input-PGF Kernel Composition):
    The composed rational generating function `composeKernelRat K inputs = (P_out, Q_out)`
    evaluates identically to the exact weighted kernel integral `∑ w_k * K(u_k, z)`. -/
theorem composeKernelRat_eval_eq_sum (K : LoopKernel) (inputs : List (Q × Q)) (z : Q)
    (hden : kernelDenomsNonzero K inputs z) :
    qEq (qDiv (polyEval (composeKernelRat K inputs).1 z)
              (polyEval (composeKernelRat K inputs).2 z)
              (composeKernelRat_den_nonzero K inputs z hden))
        (evalMixtureSum K z inputs hden) := by
  induction inputs with
  | nil =>
    simp only [composeKernelRat, evalMixtureSum]
    have hp : qEq (polyEval [] z) qZero := by simp only [polyEval]; exact qEq_refl qZero
    have hq : qEq (polyEval [qOne] z) qOne := by
      simp only [polyEval]
      exact qEq_trans (qEq_add_congr (qEq_refl qOne) (qMul_zero_right z)) (qAdd_zero_right qOne)
    have hdiv := (qDiv_eq_iff_cross_mul _ _ qZero qOne
      (composeKernelRat_den_nonzero K [] z hden) (by decide)).mpr
      (qEq_trans (qEq_mul_congr hp (qEq_refl qOne))
        (qEq_trans (qMul_zero_left qOne) (qEq_symm (qMul_zero_left _))))
    have h01 : qEq (qDiv qZero qOne (by decide)) qZero := by
      unfold qDiv qInv qZero qOne qOfInt; decide
    exact qEq_trans hdiv h01
  | cons wu rest ih =>
    rcases wu with ⟨w, u⟩
    let hu : (bivEval K.den u z).num ≠ 0 := hden (w, u) (List.Mem.head rest)
    let hrest : kernelDenomsNonzero K rest z := fun p hp => hden p (List.Mem.tail (w, u) hp)
    have ih_eq := ih hrest
    let p1 := polyScale w (bivEvalAtU K.num u)
    let q1 := bivEvalAtU K.den u
    let P2 := (composeKernelRat K rest).1
    let Q2 := (composeKernelRat K rest).2
    have hq1_eq : qEq (polyEval q1 z) (bivEval K.den u z) := polyEval_bivEvalAtU K.den u z
    have hq1_nz : (polyEval q1 z).num ≠ 0 := qEq_num_ne_zero (qEq_symm hq1_eq) hu
    have hQ2_nz : (polyEval Q2 z).num ≠ 0 := composeKernelRat_den_nonzero K rest z hrest
    have hp1_eq : qEq (polyEval p1 z) (qMul w (bivEval K.num u z)) :=
      qEq_trans (polyEval_scale w (bivEvalAtU K.num u) z)
                (qEq_mul_congr (qEq_refl w) (polyEval_bivEvalAtU K.num u z))
    -- Show qDiv (eval p1) (eval q1) = w * qDiv (num(u,z)) (den(u,z))
    have hterm1 : qEq (qDiv (polyEval p1 z) (polyEval q1 z) hq1_nz)
                      (qMul w (qDiv (bivEval K.num u z) (bivEval K.den u z) hu)) := by
      refine qEq_trans ?_ (qEq_symm (qMul_qDiv w (bivEval K.num u z) (bivEval K.den u z) hu))
      exact (qDiv_eq_iff_cross_mul _ _ _ _ hq1_nz hu).mpr
        (qEq_mul_congr hp1_eq (qEq_symm hq1_eq))
    -- Show qDiv (eval (p1*Q2 + P2*q1)) (eval (q1*Q2)) = qDiv (eval p1) (eval q1) + qDiv (eval P2) (eval Q2)
    have hnum_eq : qEq (polyEval (polyAdd (polyMul p1 Q2) (polyMul P2 q1)) z)
                       (qAdd (qMul (polyEval p1 z) (polyEval Q2 z))
                             (qMul (polyEval P2 z) (polyEval q1 z))) :=
      qEq_trans (polyEval_add _ _ z)
                (qEq_add_congr (polyEval_mul p1 Q2 z) (polyEval_mul P2 q1 z))
    have hden_eq : qEq (polyEval (polyMul q1 Q2) z) (qMul (polyEval q1 z) (polyEval Q2 z)) :=
      polyEval_mul q1 Q2 z
    have hsum_step : qEq (qDiv (polyEval (composeKernelRat K ((w, u) :: rest)).1 z)
                               (polyEval (composeKernelRat K ((w, u) :: rest)).2 z)
                               (composeKernelRat_den_nonzero K ((w, u) :: rest) z hden))
                         (qDiv (qAdd (qMul (polyEval p1 z) (polyEval Q2 z))
                                     (qMul (polyEval P2 z) (polyEval q1 z)))
                               (qMul (polyEval q1 z) (polyEval Q2 z))
                               (qMul_ne_zero hq1_nz hQ2_nz)) := by
      exact (qDiv_eq_iff_cross_mul _ _ _ _ _ _).mpr
        (qEq_mul_congr hnum_eq (qEq_symm hden_eq))
    have hadd := qEq_symm (qDiv_add (polyEval p1 z) (polyEval q1 z)
                                    (polyEval P2 z) (polyEval Q2 z) hq1_nz hQ2_nz)
    exact qEq_trans hsum_step (qEq_trans hadd (qEq_add_congr hterm1 ih_eq))

/-- PC3a Linearity over Input Mixtures:
    Composing `xs ++ ys` produces the exact sum of composing `xs` and composing `ys`. -/
theorem evalMixtureSum_append (K : LoopKernel) (z : Q) (xs ys : List (Q × Q))
    (hxy : kernelDenomsNonzero K (xs ++ ys) z)
    (hx : kernelDenomsNonzero K xs z)
    (hy : kernelDenomsNonzero K ys z) :
    qEq (evalMixtureSum K z (xs ++ ys) hxy)
        (qAdd (evalMixtureSum K z xs hx) (evalMixtureSum K z ys hy)) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, evalMixtureSum]
    exact qEq_symm (qAdd_zero_left _)
  | cons wu rest ih =>
    rcases wu with ⟨w, u⟩
    simp only [List.cons_append, evalMixtureSum]
    have ih' := ih (fun p hp => hxy p (List.Mem.tail (w, u) hp))
                   (fun p hp => hx p (List.Mem.tail (w, u) hp))
    have hterm : qEq (qMul w (qDiv (bivEval K.num u z) (bivEval K.den u z)
                                   (hxy (w, u) (List.Mem.head (rest ++ ys)))))
                     (qMul w (qDiv (bivEval K.num u z) (bivEval K.den u z)
                                   (hx (w, u) (List.Mem.head rest)))) := qEq_refl _
    exact qEq_trans (qEq_add_congr hterm ih') (qEq_symm (qAdd_assoc _ _ _))

/-- PC3a Scaling Equivariance:
    Scaling input mixture weights by `c` scales the composed kernel output by `c`. -/
theorem evalMixtureSum_scale (K : LoopKernel) (z c : Q) (xs : List (Q × Q))
    (hxs : kernelDenomsNonzero K xs z)
    (hsc : kernelDenomsNonzero K (scaleInputWeights c xs) z) :
    qEq (evalMixtureSum K z (scaleInputWeights c xs) hsc)
        (qMul c (evalMixtureSum K z xs hxs)) := by
  induction xs with
  | nil =>
    simp only [scaleInputWeights, evalMixtureSum]
    exact qEq_symm (qMul_zero_right c)
  | cons wu rest ih =>
    rcases wu with ⟨w, u⟩
    simp only [scaleInputWeights, evalMixtureSum]
    have h1 : qEq (qMul (qMul c w) (qDiv (bivEval K.num u z) (bivEval K.den u z)
                                         (hsc (qMul c w, u) (List.Mem.head _))))
                  (qMul c (qMul w (qDiv (bivEval K.num u z) (bivEval K.den u z)
                                        (hxs (w, u) (List.Mem.head _))))) :=
      qMul_assoc c w _
    have h2 := ih (fun p hp => hxs p (List.Mem.tail (w, u) hp))
                  (fun p hp => hsc p (List.Mem.tail (qMul c w, u) hp))
    exact qEq_trans (qEq_add_congr h1 h2) (qEq_symm (qMul_add c _ _))

/-- Exact polynomial power `polyPow p n`. -/
def polyPow (p : RatPoly) : Nat → RatPoly
  | 0 => [qOne]
  | n + 1 => polyMul p (polyPow p n)

theorem polyEval_pow (p : RatPoly) (n : Nat) (z : Q) :
    qEq (polyEval (polyPow p n) z) (qPow (polyEval p z) n) := by
  induction n with
  | zero =>
    simp only [polyPow, polyEval, qPow]
    exact qEq_trans (qEq_add_congr (qEq_refl qOne) (qMul_zero_right z)) (qAdd_zero_right qOne)
  | succ k ih =>
    simp only [polyPow, qPow]
    exact qEq_trans (polyEval_mul p (polyPow p k) z) (qEq_mul_congr (qEq_refl _) ih)

/-- Homogenized polynomial substitution: given `A(w)` of length `≤ d + 1` and rational
    substitution `w = G(z) / H(z)`, compute the exact numerator polynomial
    `H(z)^d * A(G(z) / H(z))` as a `RatPoly`! -/
def polySubstHomogAux (G H : RatPoly) : RatPoly → Nat → RatPoly
  | [], _ => []
  | a :: _rest, 0 => [a]
  | a :: rest, k + 1 =>
    polyAdd (polyScale a (polyPow H (k + 1))) (polyMul G (polySubstHomogAux G H rest k))

theorem polyEval_substHomogAux (G H A : RatPoly) (d : Nat) (hlen : A.length ≤ d + 1)
    (z : Q) (hH : (polyEval H z).num ≠ 0) :
    qEq (polyEval (polySubstHomogAux G H A d) z)
        (qMul (qPow (polyEval H z) d)
              (polyEval A (qDiv (polyEval G z) (polyEval H z) hH))) := by
  induction A generalizing d with
  | nil =>
    simp only [polySubstHomogAux, polyEval]
    exact qEq_symm (qMul_zero_right _)
  | cons a rest ih =>
    cases d with
    | zero =>
      cases rest with
      | nil =>
        simp only [polySubstHomogAux, polyEval, qPow]
        have lhs : qEq (qAdd a (qMul z qZero)) a :=
          qEq_trans (qEq_add_congr (qEq_refl a) (qMul_zero_right z)) (qAdd_zero_right a)
        have rhs : qEq (qMul qOne (qAdd a (qMul (qDiv (polyEval G z) (polyEval H z) hH) qZero))) a :=
          qEq_trans (qMul_one_left _)
            (qEq_trans (qEq_add_congr (qEq_refl a) (qMul_zero_right _)) (qAdd_zero_right a))
        exact qEq_trans lhs (qEq_symm rhs)
      | cons _ _ =>
        simp only [List.length] at hlen
        omega
    | succ k =>
      simp only [List.length] at hlen
      have hlen' : rest.length ≤ k + 1 := by omega
      simp only [polySubstHomogAux, polyEval]
      have h1 := polyEval_add (polyScale a (polyPow H (k + 1)))
                              (polyMul G (polySubstHomogAux G H rest k)) z
      have h2 : qEq (polyEval (polyScale a (polyPow H (k + 1))) z)
                    (qMul (qPow (polyEval H z) (k + 1)) a) :=
        qEq_trans (polyEval_scale a (polyPow H (k + 1)) z)
          (qEq_trans (qEq_mul_congr (qEq_refl a) (polyEval_pow H (k + 1) z))
                     (qMul_comm a _))
      have h3 : qEq (polyEval (polyMul G (polySubstHomogAux G H rest k)) z)
                    (qMul (qPow (polyEval H z) (k + 1))
                          (qMul (qDiv (polyEval G z) (polyEval H z) hH)
                                (polyEval rest (qDiv (polyEval G z) (polyEval H z) hH)))) := by
        have m1 := polyEval_mul G (polySubstHomogAux G H rest k) z
        have m2 := ih k hlen'
        have m3 := qEq_trans m1 (qEq_mul_congr (qEq_refl (polyEval G z)) m2)
        -- polyEval G z * (H^k * rest(G/H)) = (H * H^k) * ((G/H) * rest(G/H))
        have hHG : qEq (qMul (polyEval H z) (qDiv (polyEval G z) (polyEval H z) hH))
                       (polyEval G z) := by
          unfold qDiv
          have s1 := qMul_comm (polyEval G z) (qInv (polyEval H z) hH)
          have s2 := qEq_mul_congr (qEq_refl (polyEval H z)) s1
          have s3 := qEq_symm (qMul_assoc (polyEval H z) (qInv (polyEval H z) hH) (polyEval G z))
          have s4 := qEq_mul_congr (qMul_inv_right (polyEval H z) hH) (qEq_refl (polyEval G z))
          exact qEq_trans s2 (qEq_trans s3 (qEq_trans s4 (qMul_one_left _)))
        have rhs_eq : qEq (qMul (qPow (polyEval H z) (k + 1))
                                (qMul (qDiv (polyEval G z) (polyEval H z) hH)
                                      (polyEval rest (qDiv (polyEval G z) (polyEval H z) hH))))
                          (qMul (polyEval G z)
                                (qMul (qPow (polyEval H z) k)
                                      (polyEval rest (qDiv (polyEval G z) (polyEval H z) hH)))) := by
          simp only [qPow]
          let Hval := polyEval H z
          let Hk := qPow Hval k
          let r := qDiv (polyEval G z) Hval hH
          let R := polyEval rest r
          have p1 : qEq (qMul (qMul Hval Hk) (qMul r R)) (qMul (qMul Hval r) (qMul Hk R)) := by
            have s1 := qMul_assoc Hval Hk (qMul r R)
            have s2 : qEq (qMul Hk (qMul r R)) (qMul r (qMul Hk R)) := by
              refine qEq_trans (qEq_symm (qMul_assoc Hk r R)) ?_
              refine qEq_trans (qEq_mul_congr (qMul_comm Hk r) (qEq_refl R)) ?_
              exact qMul_assoc r Hk R
            exact qEq_trans s1 (qEq_trans (qEq_mul_congr (qEq_refl Hval) s2)
                                          (qEq_symm (qMul_assoc Hval r (qMul Hk R))))
          exact qEq_trans p1 (qEq_mul_congr hHG (qEq_refl _))
        exact qEq_trans m3 (qEq_symm rhs_eq)
      exact qEq_trans h1 (qEq_trans (qEq_add_congr h2 h3) (qEq_symm (qMul_add _ _ _)))

/-! ## Section 5: Parameterized Cross-Multiplication Kernel Equivalence (PC3b) -/

/-- Decidable exact rational equivalence checker for two second-order loop kernels:
    `K1(u, z) = K2(u, z)` iff `P1(u, z) * Q2(u, z) = P2(u, z) * Q1(u, z)` identically. -/
def checkKernelEquiv (K1 K2 : LoopKernel) : Bool :=
  bivEqb (bivMul K1.num K2.den) (bivMul K2.num K1.den)

/-- PC3b (Rational Cross-Multiplication Soundness):
    If `checkKernelEquiv K1 K2 = true`, then `P1(u,z)*Q2(u,z) = P2(u,z)*Q1(u,z)`
    for EVERY rational pair `(u, z) : Q × Q`. -/
theorem kernel_equiv_cross_mul_sound (K1 K2 : LoopKernel)
    (h : checkKernelEquiv K1 K2 = true) (u z : Q) :
    qEq (qMul (bivEval K1.num u z) (bivEval K2.den u z))
        (qMul (bivEval K2.num u z) (bivEval K1.den u z)) := by
  unfold checkKernelEquiv at h
  have heq := bivEqb_eval_sound (bivMul K1.num K2.den) (bivMul K2.num K1.den) h u z
  exact qEq_trans (qEq_symm (bivEval_mul K1.num K2.den u z))
                  (qEq_trans heq (bivEval_mul K2.num K1.den u z))

/-- PC3b (Complex Polydisk Cross-Multiplication Soundness):
    If `checkKernelEquiv K1 K2 = true`, then `P1(u,z)*Q2(u,z) = P2(u,z)*Q1(u,z)`
    for EVERY complex pair `(u, z) : QComplex × QComplex` (including the entire closed unit polydisk). -/
theorem kernel_equiv_complex_sound (K1 K2 : LoopKernel)
    (h : checkKernelEquiv K1 K2 = true) (u z : QComplex) :
    qcEq (qcMul (bivEvalComplex K1.num u z) (bivEvalComplex K2.den u z))
         (qcMul (bivEvalComplex K2.num u z) (bivEvalComplex K1.den u z)) := by
  unfold checkKernelEquiv at h
  have heq := bivEqb_evalComplex_sound (bivMul K1.num K2.den) (bivMul K2.num K1.den) h u z
  exact qcEq_trans (qcEq_symm (bivEvalComplex_mul K1.num K2.den u z))
                   (qcEq_trans heq (bivEvalComplex_mul K2.num K1.den u z))

/-- PC3b (Exact Quotient Equivalence):
    Whenever both denominators are nonzero at `(u, z)`, `K1(u, z) = K2(u, z)`. -/
theorem kernel_equiv_quotient_sound (K1 K2 : LoopKernel)
    (h : checkKernelEquiv K1 K2 = true) (u z : Q)
    (hd1 : (bivEval K1.den u z).num ≠ 0) (hd2 : (bivEval K2.den u z).num ≠ 0) :
    qEq (qDiv (bivEval K1.num u z) (bivEval K1.den u z) hd1)
        (qDiv (bivEval K2.num u z) (bivEval K2.den u z) hd2) :=
  (qDiv_eq_iff_cross_mul _ _ _ _ hd1 hd2).mpr (kernel_equiv_cross_mul_sound K1 K2 h u z)

/-- PC3b (Universal All-Inputs Equivalence Preservation):
    If `checkKernelEquiv K1 K2 = true`, then for EVERY finite weighted input distribution
    `inputs : List (Q × Q)` and every `z : Q` where denominators are nonzero,
    the composed output generating functions `composeKernelRat K1 inputs` and
    `composeKernelRat K2 inputs` are identically equal! -/
theorem kernel_equiv_all_inputs_sound (K1 K2 : LoopKernel)
    (h : checkKernelEquiv K1 K2 = true)
    (inputs : List (Q × Q)) (z : Q)
    (hd1 : kernelDenomsNonzero K1 inputs z) (hd2 : kernelDenomsNonzero K2 inputs z) :
    qEq (qDiv (polyEval (composeKernelRat K1 inputs).1 z)
              (polyEval (composeKernelRat K1 inputs).2 z)
              (composeKernelRat_den_nonzero K1 inputs z hd1))
        (qDiv (polyEval (composeKernelRat K2 inputs).1 z)
              (polyEval (composeKernelRat K2 inputs).2 z)
              (composeKernelRat_den_nonzero K2 inputs z hd2)) := by
  refine qEq_trans (composeKernelRat_eval_eq_sum K1 inputs z hd1) ?_
  refine qEq_trans ?_ (qEq_symm (composeKernelRat_eval_eq_sum K2 inputs z hd2))
  induction inputs with
  | nil => simp only [evalMixtureSum]; exact qEq_refl qZero
  | cons wu rest ih =>
    rcases wu with ⟨w, u⟩
    simp only [evalMixtureSum]
    have hterm := qEq_mul_congr (qEq_refl w)
      (kernel_equiv_quotient_sound K1 K2 h u z
        (hd1 (w, u) (List.Mem.head rest)) (hd2 (w, u) (List.Mem.head rest)))
    have hrest := ih (fun p hp => hd1 p (List.Mem.tail (w, u) hp))
                     (fun p hp => hd2 p (List.Mem.tail (w, u) hp))
    exact qEq_add_congr hterm hrest

/-! ## Section 6: BUG3 Concrete Witness (Pointwise-at-0 vs All-Inputs Separation) -/

/-- `K1(u, z) = 1 / ((2 - z)(1 - u z)) = 1 / ((2 - z) + (-2z + z^2) * u)`. -/
def bug3K1 : LoopKernel :=
  { num := [[qOne]]
  , den := [[qOfInt 2, qOfInt (-1)], [qZero, qOfInt (-2), qOne]] }

/-- `K2(u, z) = 1 / ((2 - z)(1 - u)) = 1 / ((2 - z) + (-2 + z) * u)`. -/
def bug3K2 : LoopKernel :=
  { num := [[qOne]]
  , den := [[qOfInt 2, qOfInt (-1)], [qOfInt (-2), qOne]] }

def qHalf : Q := ⟨1, 2, by decide⟩

/-- BUG3 Concrete Witness:
    1. At input `u = 0`, `bug3K1` and `bug3K2` agree identically for ALL `z : Q`
       (both numerators equal `1`, both denominators equal `2 - z`).
    2. Yet `checkKernelEquiv bug3K1 bug3K2 = false`.
    3. At `(u, z) = (1/2, 1/2)`, both denominators are strictly positive (`9/8 > 0` and `3/4 > 0`),
       while `P1(1/2,1/2)*Q2(1/2,1/2) ≠ P2(1/2,1/2)*Q1(1/2,1/2)`! -/
theorem bug3_pointwise_vs_all_inputs_separation :
    (∀ z : Q,
      qEq (bivEval bug3K1.num qZero z) (bivEval bug3K2.num qZero z) ∧
      qEq (bivEval bug3K1.den qZero z) (bivEval bug3K2.den qZero z)) ∧
    checkKernelEquiv bug3K1 bug3K2 = false ∧
    qLt qZero (bivEval bug3K1.den qHalf qHalf) ∧
    qLt qZero (bivEval bug3K2.den qHalf qHalf) ∧
    ¬ qEq (qMul (bivEval bug3K1.num qHalf qHalf) (bivEval bug3K2.den qHalf qHalf))
          (qMul (bivEval bug3K2.num qHalf qHalf) (bivEval bug3K1.den qHalf qHalf)) := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  intro z
  constructor
  · exact qEq_refl _
  · simp only [bug3K1, bug3K2, bivEval]
    have h1 := qEq_add_congr (qEq_refl (polyEval [qOfInt 2, qOfInt (-1)] z))
                             (qMul_zero_left (bivEval [[qZero, qOfInt (-2), qOne]] qZero z))
    have h2 := qEq_add_congr (qEq_refl (polyEval [qOfInt 2, qOfInt (-1)] z))
                             (qMul_zero_left (bivEval [[qOfInt (-2), qOne]] qZero z))
    exact qEq_trans h1 (qEq_symm h2)

end ProbCert
