/-
  ProbCert.SchurCohnBezoutianZeroFree
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorryAx, 0 native_decide, 0 bv_decide, 0 grind, 0 Classical.choice).

  Formalizes:
  1. Exact rational complex pairs QComplex with norm-squared multiplicativity & polynomial evaluation.
  2. Closed-unit-disk zero-freeness predicate unitDiskZeroFree & exact product closure.
  3. Universal Degree-1 & Degree-2 Jury closed-unit-disk zero-freeness (PC2a).
  4. Arbitrary-degree Schur-Cohn-Bezoutian polynomial identity & Dilated U D U^T strict lower bound
     |Q(z)|^2 >= (1 - r^-2) * D_0 / scale^2 > 0 on |z| <= 1 (PC2b).
  5. Multivariate polydisk diagonal-dominance zero-freeness sufficiency.
-/
import ProbCert.SignedFixedPointsAndL1

namespace ProbCert

/-! ### Additional Q Helpers -/

theorem qLt_trans {a b c : Q} (hab : qLt a b) (hbc : qLt b c) : qLt a c :=
  qLt_of_le_of_lt (qLe_of_lt hab) hbc

theorem qEq_imp_le {a b : Q} (h : qEq a b) : qLe a b := qLe_of_eq h

theorem qLt_of_eq_of_lt {a b c : Q} (hab : qEq a b) (hbc : qLt b c) : qLt a c :=
  qLt_of_le_of_lt (qLe_of_eq hab) hbc

theorem qLt_of_lt_of_eq {a b c : Q} (hab : qLt a b) (hbc : qEq b c) : qLt a c :=
  qLt_of_lt_of_le hab (qLe_of_eq hbc)

theorem qLe_of_eq_of_le {a b c : Q} (hab : qEq a b) (hbc : qLe b c) : qLe a c :=
  qLe_trans (qLe_of_eq hab) hbc

theorem qLe_of_le_of_eq {a b c : Q} (hab : qLe a b) (hbc : qEq b c) : qLe a c :=
  qLe_trans hab (qLe_of_eq hbc)

theorem qSub_eq_add_neg (a b : Q) : qSub a b = qAdd a (qNeg b) := rfl

theorem qNeg_neg (a : Q) : qEq (qNeg (qNeg a)) a := by
  unfold qEq qNeg
  dsimp only
  rw [Int.neg_neg]

theorem qNeg_add (a b : Q) : qEq (qNeg (qAdd a b)) (qAdd (qNeg a) (qNeg b)) := by
  unfold qEq qNeg qAdd
  dsimp only
  rw [Int.neg_add, Int.neg_mul, Int.neg_mul]

theorem qNeg_sub (a b : Q) : qEq (qNeg (qSub a b)) (qSub b a) := by
  unfold qSub
  have h1 := qNeg_add a (qNeg b)
  have h2 := qEq_add_congr (qEq_refl (qNeg a)) (qNeg_neg b)
  exact qEq_trans h1 (qEq_trans h2 (qAdd_comm (qNeg a) b))

theorem qMul_sub (a b c : Q) : qEq (qMul a (qSub b c)) (qSub (qMul a b) (qMul a c)) := by
  unfold qSub
  exact qEq_trans (qMul_add a b (qNeg c)) (qEq_add_congr (qEq_refl _) (qNeg_mul_right a c))

theorem qSub_mul (a b c : Q) : qEq (qMul (qSub a b) c) (qSub (qMul a c) (qMul b c)) := by
  unfold qSub
  exact qEq_trans (qAdd_mul a (qNeg b) c) (qEq_add_congr (qEq_refl _) (qNeg_mul_left b c))

theorem qSub_le_sub_of_le_right {a b c : Q} (h : qLe b c) : qLe (qSub a c) (qSub a b) := by
  unfold qSub
  have hneg : qLe (qNeg c) (qNeg b) := by
    unfold qLe qNeg at *
    dsimp only
    rw [Int.neg_mul, Int.neg_mul]
    omega
  exact qAdd_le_add (qLe_refl a) hneg

theorem qLt_sub_pos_iff {a b : Q} : qLt qZero (qSub a b) ↔ qLt b a := by
  unfold qLt qZero qOfInt qSub qAdd qNeg
  dsimp only
  rw [Int.neg_mul, Int.zero_mul, Int.mul_one]
  omega

theorem qLe_sub_nonneg_iff {a b : Q} : qLe qZero (qSub a b) ↔ qLe b a := by
  unfold qLe qZero qOfInt qSub qAdd qNeg
  dsimp only
  rw [Int.neg_mul, Int.zero_mul, Int.mul_one]
  omega

theorem qPow_pos {a : Q} (ha : qLt qZero a) (n : Nat) : qLt qZero (qPow a n) := by
  induction n with
  | zero => simp only [qPow]; decide
  | succ k ih => exact qMul_pos ha ih

theorem qPow_mul_inv {a : Q} (ha : a.num ≠ 0) (n : Nat) :
    qEq (qMul (qPow a n) (qPow (qInv a ha) n)) qOne := by
  induction n with
  | zero => exact qMul_one_right qOne
  | succ k ih =>
    simp only [qPow]
    have c1 := qMul_assoc a (qPow a k) (qMul (qInv a ha) (qPow (qInv a ha) k))
    have c2 := qEq_mul_congr (qEq_refl a) (qEq_symm (qMul_assoc (qPow a k) (qInv a ha) (qPow (qInv a ha) k)))
    have c3 := qEq_mul_congr (qEq_refl a) (qEq_mul_congr (qMul_comm (qPow a k) (qInv a ha)) (qEq_refl (qPow (qInv a ha) k)))
    have c4 := qEq_mul_congr (qEq_refl a) (qMul_assoc (qInv a ha) (qPow a k) (qPow (qInv a ha) k))
    have c5 := qEq_symm (qMul_assoc a (qInv a ha) (qMul (qPow a k) (qPow (qInv a ha) k)))
    have c6 := qEq_mul_congr (qMul_inv_right a ha) ih
    have c7 := qMul_one_right qOne
    exact qEq_trans c1 (qEq_trans c2 (qEq_trans c3 (qEq_trans c4 (qEq_trans c5 (qEq_trans c6 c7)))))

/-! ### Exact Rational Complex Pairs (QComplex) -/

/-- Exact Gaussian rational pair `re + i * im`. -/
structure QComplex where
  re : Q
  im : Q
  deriving Repr

def qcZero : QComplex := ⟨qZero, qZero⟩
def qcOne : QComplex := ⟨qOne, qZero⟩
def qcOfQ (a : Q) : QComplex := ⟨a, qZero⟩

def qcAdd (a b : QComplex) : QComplex := ⟨qAdd a.re b.re, qAdd a.im b.im⟩
def qcNeg (a : QComplex) : QComplex := ⟨qNeg a.re, qNeg a.im⟩
def qcSub (a b : QComplex) : QComplex := qcAdd a (qcNeg b)
def qcConj (a : QComplex) : QComplex := ⟨a.re, qNeg a.im⟩
def qcScale (s : Q) (a : QComplex) : QComplex := ⟨qMul s a.re, qMul s a.im⟩

def qcMul (a b : QComplex) : QComplex :=
  ⟨qSub (qMul a.re b.re) (qMul a.im b.im), qAdd (qMul a.re b.im) (qMul a.im b.re)⟩

def qcPow (z : QComplex) : Nat → QComplex
  | 0 => qcOne
  | n + 1 => qcMul z (qcPow z n)

/-- Exact squared modulus `|z|^2 = re^2 + im^2`. -/
def qcNormSq (z : QComplex) : Q := qAdd (qSq z.re) (qSq z.im)

/-- Semantic equality on QComplex. -/
def qcEq (a b : QComplex) : Prop := qEq a.re b.re ∧ qEq a.im b.im

/-- Non-zero predicate on QComplex. -/
def qcNeZero (z : QComplex) : Prop := ¬ qcEq z qcZero

theorem qcEq_refl (a : QComplex) : qcEq a a := ⟨qEq_refl _, qEq_refl _⟩
theorem qcEq_symm {a b : QComplex} (h : qcEq a b) : qcEq b a := ⟨qEq_symm h.1, qEq_symm h.2⟩
theorem qcEq_trans {a b c : QComplex} (h1 : qcEq a b) (h2 : qcEq b c) : qcEq a c :=
  ⟨qEq_trans h1.1 h2.1, qEq_trans h1.2 h2.2⟩

theorem qcEq_add_congr {a1 a2 b1 b2 : QComplex} (ha : qcEq a1 a2) (hb : qcEq b1 b2) :
    qcEq (qcAdd a1 b1) (qcAdd a2 b2) :=
  ⟨qEq_add_congr ha.1 hb.1, qEq_add_congr ha.2 hb.2⟩

theorem qcEq_scale_congr {s1 s2 : Q} {a1 a2 : QComplex} (hs : qEq s1 s2) (ha : qcEq a1 a2) :
    qcEq (qcScale s1 a1) (qcScale s2 a2) :=
  ⟨qEq_mul_congr hs ha.1, qEq_mul_congr hs ha.2⟩

theorem qcEq_mul_congr {a1 a2 b1 b2 : QComplex} (ha : qcEq a1 a2) (hb : qcEq b1 b2) :
    qcEq (qcMul a1 b1) (qcMul a2 b2) :=
  ⟨qEq_sub_congr (qEq_mul_congr ha.1 hb.1) (qEq_mul_congr ha.2 hb.2),
   qEq_add_congr (qEq_mul_congr ha.1 hb.2) (qEq_mul_congr ha.2 hb.1)⟩

theorem qcEq_conj_congr {a b : QComplex} (h : qcEq a b) : qcEq (qcConj a) (qcConj b) :=
  ⟨h.1, qEq_neg_congr h.2⟩

theorem qcEq_normSq_congr {a b : QComplex} (h : qcEq a b) : qEq (qcNormSq a) (qcNormSq b) :=
  qEq_add_congr (qEq_mul_congr h.1 h.1) (qEq_mul_congr h.2 h.2)

theorem qcNormSq_nonneg (z : QComplex) : qLe qZero (qcNormSq z) :=
  qAdd_nonneg (qSq_nonneg z.re) (qSq_nonneg z.im)

theorem qcNormSq_pos_imp_neZero {z : QComplex} (h : qLt qZero (qcNormSq z)) : qcNeZero z := by
  intro hz
  have h0 : qEq (qcNormSq z) qZero := by
    have h1 := qcEq_normSq_congr hz
    have h2 : qEq (qcNormSq qcZero) qZero := by decide
    exact qEq_trans h1 h2
  have hlt := qLt_of_lt_of_eq h h0
  unfold qLt qZero qOfInt at hlt
  omega

/-- Pure Int Brahmagupta-Fibonacci identity for norm multiplicativity. -/
theorem int_brahmagupta (a b c d : Int) :
    (a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c) =
    (a * a + b * b) * (c * c + d * d) := by
  have h1 : (a * c - b * d) * (a * c - b * d) =
      a * a * (c * c) - 2 * (a * b * c * d) + b * b * (d * d) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : a * c * (a * c) = a * a * (c * c) := by
      rw [Int.mul_assoc a c (a * c), Int.mul_left_comm c a c, ← Int.mul_assoc]
    have e2 : b * d * (b * d) = b * b * (d * d) := by
      rw [Int.mul_assoc b d (b * d), Int.mul_left_comm d b d, ← Int.mul_assoc]
    have e3 : a * c * (b * d) = a * b * c * d := by
      rw [Int.mul_assoc a c (b * d), Int.mul_left_comm c b d, ← Int.mul_assoc, ← Int.mul_assoc]
    have e4 : b * d * (a * c) = a * b * c * d := by
      rw [Int.mul_comm (b * d) (a * c), e3]
    omega
  have h2 : (a * d + b * c) * (a * d + b * c) =
      a * a * (d * d) + 2 * (a * b * c * d) + b * b * (c * c) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have e1 : a * d * (a * d) = a * a * (d * d) := by
      rw [Int.mul_assoc a d (a * d), Int.mul_left_comm d a d, ← Int.mul_assoc]
    have e2 : b * c * (b * c) = b * b * (c * c) := by
      rw [Int.mul_assoc b c (b * c), Int.mul_left_comm c b c, ← Int.mul_assoc]
    have e3 : a * d * (b * c) = a * b * c * d := by
      rw [Int.mul_assoc a d (b * c), Int.mul_left_comm d b c, Int.mul_comm d c, ← Int.mul_assoc, ← Int.mul_assoc]
    have e4 : b * c * (a * d) = a * b * c * d := by
      rw [Int.mul_comm (b * c) (a * d), e3]
    omega
  have h3 : (a * a + b * b) * (c * c + d * d) =
      a * a * (c * c) + a * a * (d * d) + b * b * (c * c) + b * b * (d * d) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  omega

/-- Helper reducing a QComplex to common denominator for clean integer proofs. -/
theorem qcNormSq_mul (a b : QComplex) :
    qEq (qcNormSq (qcMul a b)) (qMul (qcNormSq a) (qcNormSq b)) := by
  -- Use direct Q algebra via common denominators
  let da := a.re.den * a.im.den
  let db := b.re.den * b.im.den
  have hda : 0 < da := Int.mul_pos a.re.den_pos a.im.den_pos
  have hdb : 0 < db := Int.mul_pos b.re.den_pos b.im.den_pos
  let ar : Q := ⟨a.re.num * a.im.den, da, hda⟩
  let ai : Q := ⟨a.im.num * a.re.den, da, hda⟩
  let br : Q := ⟨b.re.num * b.im.den, db, hdb⟩
  let bi : Q := ⟨b.im.num * b.re.den, db, hdb⟩
  have har : qEq a.re ar := by
    unfold qEq; dsimp only [ar, da]
    rw [Int.mul_assoc, Int.mul_comm a.re.den a.im.den, ← Int.mul_assoc]
  have hai : qEq a.im ai := by
    unfold qEq; dsimp only [ai, da]
    rw [Int.mul_assoc]
  have hbr : qEq b.re br := by
    unfold qEq; dsimp only [br, db]
    rw [Int.mul_assoc, Int.mul_comm b.re.den b.im.den, ← Int.mul_assoc]
  have hbi : qEq b.im bi := by
    unfold qEq; dsimp only [bi, db]
    rw [Int.mul_assoc]
  let a' : QComplex := ⟨ar, ai⟩
  let b' : QComplex := ⟨br, bi⟩
  have ha' : qcEq a a' := ⟨har, hai⟩
  have hb' : qcEq b b' := ⟨hbr, hbi⟩
  have h1 := qcEq_normSq_congr (qcEq_mul_congr ha' hb')
  have h2 := qEq_mul_congr (qcEq_normSq_congr ha') (qcEq_normSq_congr hb')
  refine qEq_trans h1 (qEq_trans ?_ (qEq_symm h2))
  -- Now a' has shared denominator da, b' has shared denominator db!
  let A := a.re.num * a.im.den
  let B := a.im.num * a.re.den
  let C := b.re.num * b.im.den
  let D := b.im.num * b.re.den
  have hre : qEq (qcMul a' b').re ⟨A * C - B * D, da * db, Int.mul_pos hda hdb⟩ := by
    unfold qEq qcMul qSub qAdd qNeg qMul
    dsimp only [a', b', ar, ai, br, bi, A, B, C, D]
    rw [Int.neg_mul, ← Int.sub_eq_add_neg, ← Int.sub_mul, Int.mul_assoc]
  have him : qEq (qcMul a' b').im ⟨A * D + B * C, da * db, Int.mul_pos hda hdb⟩ := by
    unfold qEq qcMul qAdd qMul
    dsimp only [a', b', ar, ai, br, bi, A, B, C, D]
    rw [← Int.add_mul, Int.mul_assoc]
  have hna : qEq (qcNormSq a') ⟨A * A + B * B, da * da, Int.mul_pos hda hda⟩ := by
    unfold qEq qcNormSq qAdd qSq qMul
    dsimp only [a', ar, ai, A, B]
    rw [← Int.add_mul, Int.mul_assoc]
  have hnb : qEq (qcNormSq b') ⟨C * C + D * D, db * db, Int.mul_pos hdb hdb⟩ := by
    unfold qEq qcNormSq qAdd qSq qMul
    dsimp only [b', br, bi, C, D]
    rw [← Int.add_mul, Int.mul_assoc]
  have hlhs : qEq (qcNormSq (qcMul a' b'))
      ⟨(A * C - B * D) * (A * C - B * D) + (A * D + B * C) * (A * D + B * C),
       (da * db) * (da * db), Int.mul_pos (Int.mul_pos hda hdb) (Int.mul_pos hda hdb)⟩ := by
    have step := qEq_add_congr (qEq_mul_congr hre hre) (qEq_mul_congr him him)
    refine qEq_trans step ?_
    unfold qEq qAdd qMul
    dsimp only
    rw [← Int.add_mul, Int.mul_assoc]
  have hrhs : qEq (qMul (qcNormSq a') (qcNormSq b'))
      ⟨(A * A + B * B) * (C * C + D * D),
       (da * da) * (db * db), Int.mul_pos (Int.mul_pos hda hda) (Int.mul_pos hdb hdb)⟩ := by
    exact qEq_mul_congr hna hnb
  refine qEq_trans hlhs (qEq_trans ?_ (qEq_symm hrhs))
  unfold qEq
  dsimp only
  rw [int_brahmagupta A B C D]
  congr 1
  simp [Int.mul_comm, Int.mul_left_comm]

theorem qcNormSq_scale (s : Q) (z : QComplex) :
    qEq (qcNormSq (qcScale s z)) (qMul (qSq s) (qcNormSq z)) := by
  have h : qcEq (qcScale s z) (qcMul (qcOfQ s) z) := by
    constructor
    · unfold qcScale qcMul qcOfQ qSub qAdd qNeg qMul qZero qOfInt qEq
      dsimp only
      simp [Int.mul_comm, Int.mul_left_comm]
    · unfold qcScale qcMul qcOfQ qAdd qMul qZero qOfInt qEq
      dsimp only
      simp [Int.mul_comm, Int.mul_left_comm]
  have h1 := qcEq_normSq_congr h
  have h2 := qcNormSq_mul (qcOfQ s) z
  have h3 : qEq (qcNormSq (qcOfQ s)) (qSq s) := by
    unfold qcNormSq qcOfQ qSq qAdd qMul qZero qOfInt qEq
    dsimp only
    simp [Int.mul_comm, Int.mul_left_comm]
  exact qEq_trans h1 (qEq_trans h2 (qEq_mul_congr h3 (qEq_refl _)))

theorem qcNormSq_pow_le_one {z : QComplex} (hz : qLe (qcNormSq z) qOne) (n : Nat) :
    qLe (qcNormSq (qcPow z n)) qOne := by
  induction n with
  | zero => simp only [qcPow]; decide
  | succ k ih =>
    simp only [qcPow]
    have hmul := qcNormSq_mul z (qcPow z k)
    have hle1 := qMul_le_mul_of_nonneg_left (qcNormSq_nonneg z) ih
    have hle2 := qLe_of_le_of_eq hle1 (qMul_one_right (qcNormSq z))
    exact qLe_of_eq_of_le hmul (qLe_trans hle2 hz)

theorem qcEq_zero_of_mul_eq_zero {a b : QComplex} (h : qcEq (qcMul a b) qcZero) :
    qcEq a qcZero ∨ qcEq b qcZero := by
  have hns : qEq (qMul (qcNormSq a) (qcNormSq b)) qZero := by
    have h1 := qcEq_normSq_congr h
    have h2 : qEq (qcNormSq qcZero) qZero := by decide
    exact qEq_trans (qEq_symm (qcNormSq_mul a b)) (qEq_trans h1 h2)
  have hmul0 : (qcNormSq a).num * (qcNormSq b).num = 0 := by
    unfold qEq qMul qZero qOfInt at hns
    dsimp only at hns
    omega
  rcases Int.mul_eq_zero.mp hmul0 with ha0 | hb0
  · left
    have hre0 : a.re.num = 0 ∧ a.im.num = 0 := by
      unfold qcNormSq qAdd qSq qMul at ha0
      dsimp only at ha0
      have h1 : 0 ≤ a.re.num * a.re.num := by
        by_cases hsign : 0 ≤ a.re.num
        · exact Int.mul_nonneg hsign hsign
        · have : (-a.re.num) * (-a.re.num) = a.re.num * a.re.num := Int.neg_mul_neg _ _
          rw [← this]; exact Int.mul_nonneg (by omega) (by omega)
      have h2 : 0 ≤ a.im.num * a.im.num := by
        by_cases hsign : 0 ≤ a.im.num
        · exact Int.mul_nonneg hsign hsign
        · have : (-a.im.num) * (-a.im.num) = a.im.num * a.im.num := Int.neg_mul_neg _ _
          rw [← this]; exact Int.mul_nonneg (by omega) (by omega)
      have hd1 : 0 < a.im.den * a.im.den := Int.mul_pos a.im.den_pos a.im.den_pos
      have hd2 : 0 < a.re.den * a.re.den := Int.mul_pos a.re.den_pos a.re.den_pos
      have ht1 : 0 ≤ (a.re.num * a.re.num) * (a.im.den * a.im.den) := Int.mul_nonneg h1 (Int.le_of_lt hd1)
      have ht2 : 0 ≤ (a.im.num * a.im.num) * (a.re.den * a.re.den) := Int.mul_nonneg h2 (Int.le_of_lt hd2)
      have hz1 : (a.re.num * a.re.num) * (a.im.den * a.im.den) = 0 := by omega
      have hz2 : (a.im.num * a.im.num) * (a.re.den * a.re.den) = 0 := by omega
      rcases Int.mul_eq_zero.mp hz1 with hr | hdd
      · rcases Int.mul_eq_zero.mp hr with hr' | hr'
        · rcases Int.mul_eq_zero.mp hz2 with hi | hdd2
          · rcases Int.mul_eq_zero.mp hi with hi' | hi' <;> exact ⟨hr', hi'⟩
          · omega
        · rcases Int.mul_eq_zero.mp hz2 with hi | hdd2
          · rcases Int.mul_eq_zero.mp hi with hi' | hi' <;> exact ⟨hr', hi'⟩
          · omega
      · omega
    exact ⟨by unfold qEq qcZero qZero qOfInt; dsimp only; rw [hre0.1]; simp,
           by unfold qEq qcZero qZero qOfInt; dsimp only; rw [hre0.2]; simp⟩
  · right
    have hre0 : b.re.num = 0 ∧ b.im.num = 0 := by
      unfold qcNormSq qAdd qSq qMul at hb0
      dsimp only at hb0
      have h1 : 0 ≤ b.re.num * b.re.num := by
        by_cases hsign : 0 ≤ b.re.num
        · exact Int.mul_nonneg hsign hsign
        · have : (-b.re.num) * (-b.re.num) = b.re.num * b.re.num := Int.neg_mul_neg _ _
          rw [← this]; exact Int.mul_nonneg (by omega) (by omega)
      have h2 : 0 ≤ b.im.num * b.im.num := by
        by_cases hsign : 0 ≤ b.im.num
        · exact Int.mul_nonneg hsign hsign
        · have : (-b.im.num) * (-b.im.num) = b.im.num * b.im.num := Int.neg_mul_neg _ _
          rw [← this]; exact Int.mul_nonneg (by omega) (by omega)
      have hd1 : 0 < b.im.den * b.im.den := Int.mul_pos b.im.den_pos b.im.den_pos
      have hd2 : 0 < b.re.den * b.re.den := Int.mul_pos b.re.den_pos b.re.den_pos
      have ht1 : 0 ≤ (b.re.num * b.re.num) * (b.im.den * b.im.den) := Int.mul_nonneg h1 (Int.le_of_lt hd1)
      have ht2 : 0 ≤ (b.im.num * b.im.num) * (b.re.den * b.re.den) := Int.mul_nonneg h2 (Int.le_of_lt hd2)
      have hz1 : (b.re.num * b.re.num) * (b.im.den * b.im.den) = 0 := by omega
      have hz2 : (b.im.num * b.im.num) * (b.re.den * b.re.den) = 0 := by omega
      rcases Int.mul_eq_zero.mp hz1 with hr | hdd
      · rcases Int.mul_eq_zero.mp hr with hr' | hr'
        · rcases Int.mul_eq_zero.mp hz2 with hi | hdd2
          · rcases Int.mul_eq_zero.mp hi with hi' | hi' <;> exact ⟨hr', hi'⟩
          · omega
        · rcases Int.mul_eq_zero.mp hz2 with hi | hdd2
          · rcases Int.mul_eq_zero.mp hi with hi' | hi' <;> exact ⟨hr', hi'⟩
          · omega
      · omega
    exact ⟨by unfold qEq qcZero qZero qOfInt; dsimp only; rw [hre0.1]; simp,
           by unfold qEq qcZero qZero qOfInt; dsimp only; rw [hre0.2]; simp⟩

/-! ### Complex Evaluation of Real-Coefficient RatPoly & Product Closure -/

/-- Horner evaluation of a rational polynomial at `z : QComplex`. -/
def qcPolyEval : RatPoly → QComplex → QComplex
  | [], _ => qcZero
  | c :: cs, z => qcAdd (qcOfQ c) (qcMul z (qcPolyEval cs z))

/-- Closed-unit-disk zero-freeness predicate: `∀ |z| ≤ 1, Q(z) ≠ 0`. -/
def unitDiskZeroFree (p : RatPoly) : Prop :=
  ∀ z : QComplex, qLe (qcNormSq z) qOne → qcNeZero (qcPolyEval p z)

theorem qcAdd_comm (a b : QComplex) : qcEq (qcAdd a b) (qcAdd b a) :=
  ⟨qAdd_comm _ _, qAdd_comm _ _⟩

theorem qcAdd_assoc (a b c : QComplex) : qcEq (qcAdd (qcAdd a b) c) (qcAdd a (qcAdd b c)) :=
  ⟨qAdd_assoc _ _ _, qAdd_assoc _ _ _⟩

theorem qcAdd_zero_left (a : QComplex) : qcEq (qcAdd qcZero a) a :=
  ⟨qAdd_zero_left _, qAdd_zero_left _⟩

theorem qcAdd_zero_right (a : QComplex) : qcEq (qcAdd a qcZero) a :=
  ⟨qAdd_zero_right _, qAdd_zero_right _⟩

theorem qcMul_zero_left (a : QComplex) : qcEq (qcMul qcZero a) qcZero := by
  constructor
  · unfold qcMul qcZero qSub qAdd qNeg qMul qZero qOfInt qEq; dsimp only; simp
  · unfold qcMul qcZero qAdd qMul qZero qOfInt qEq; dsimp only; simp

theorem qcMul_zero_right (a : QComplex) : qcEq (qcMul a qcZero) qcZero := by
  constructor
  · unfold qcMul qcZero qSub qAdd qNeg qMul qZero qOfInt qEq; dsimp only; simp
  · unfold qcMul qcZero qAdd qMul qZero qOfInt qEq; dsimp only; simp

theorem qcMul_one_right (a : QComplex) : qcEq (qcMul a qcOne) a := by
  constructor
  · unfold qcMul qcOne qSub qAdd qNeg qMul qOne qZero qOfInt qEq; dsimp only; simp [Int.mul_comm, Int.mul_left_comm]
  · unfold qcMul qcOne qAdd qMul qOne qZero qOfInt qEq; dsimp only; simp [Int.mul_comm, Int.mul_left_comm]

theorem qcMul_one_left (a : QComplex) : qcEq (qcMul qcOne a) a := by
  constructor
  · unfold qcMul qcOne qSub qAdd qNeg qMul qOne qZero qOfInt qEq; dsimp only; simp [Int.mul_comm, Int.mul_left_comm]
  · unfold qcMul qcOne qAdd qMul qOne qZero qOfInt qEq; dsimp only; simp [Int.mul_comm, Int.mul_left_comm]

theorem qcMul_comm (a b : QComplex) : qcEq (qcMul a b) (qcMul b a) := by
  constructor
  · exact qEq_sub_congr (qMul_comm a.re b.re) (qMul_comm a.im b.im)
  · exact qEq_trans (qEq_add_congr (qMul_comm a.re b.im) (qMul_comm a.im b.re)) (qAdd_comm _ _)

theorem qcMul_add (a b c : QComplex) : qcEq (qcMul a (qcAdd b c)) (qcAdd (qcMul a b) (qcMul a c)) := by
  constructor
  · -- a.re*(b.re+c.re) - a.im*(b.im+c.im) = (a.re*b.re - a.im*b.im) + (a.re*c.re - a.im*c.im)
    unfold qcMul qcAdd
    dsimp only
    have h1 := qEq_sub_congr (qMul_add a.re b.re c.re) (qMul_add a.im b.im c.im)
    refine qEq_trans h1 ?_
    unfold qSub
    have h2 := qEq_add_congr (qEq_refl (qAdd (qMul a.re b.re) (qMul a.re c.re)))
      (qNeg_add (qMul a.im b.im) (qMul a.im c.im))
    refine qEq_trans h2 ?_
    let p1 := qMul a.re b.re
    let p2 := qMul a.re c.re
    let q1 := qNeg (qMul a.im b.im)
    let q2 := qNeg (qMul a.im c.im)
    have r1 := qAdd_assoc p1 p2 (qAdd q1 q2)
    have r2 := qEq_add_congr (qEq_refl p1) (qEq_symm (qAdd_assoc p2 q1 q2))
    have r3 := qEq_add_congr (qEq_refl p1) (qEq_add_congr (qAdd_comm p2 q1) (qEq_refl q2))
    have r4 := qEq_add_congr (qEq_refl p1) (qAdd_assoc q1 p2 q2)
    have r5 := qEq_symm (qAdd_assoc p1 q1 (qAdd p2 q2))
    exact qEq_trans r1 (qEq_trans r2 (qEq_trans r3 (qEq_trans r4 r5)))
  · unfold qcMul qcAdd
    dsimp only
    have h1 := qEq_add_congr (qMul_add a.re b.im c.im) (qMul_add a.im b.re c.re)
    refine qEq_trans h1 ?_
    let p1 := qMul a.re b.im
    let p2 := qMul a.re c.im
    let q1 := qMul a.im b.re
    let q2 := qMul a.im c.re
    have r1 := qAdd_assoc p1 p2 (qAdd q1 q2)
    have r2 := qEq_add_congr (qEq_refl p1) (qEq_symm (qAdd_assoc p2 q1 q2))
    have r3 := qEq_add_congr (qEq_refl p1) (qEq_add_congr (qAdd_comm p2 q1) (qEq_refl q2))
    have r4 := qEq_add_congr (qEq_refl p1) (qAdd_assoc q1 p2 q2)
    have r5 := qEq_symm (qAdd_assoc p1 q1 (qAdd p2 q2))
    exact qEq_trans r1 (qEq_trans r2 (qEq_trans r3 (qEq_trans r4 r5)))

theorem qcAdd_mul (a b c : QComplex) : qcEq (qcMul (qcAdd a b) c) (qcAdd (qcMul a c) (qcMul b c)) :=
  qcEq_trans (qcMul_comm (qcAdd a b) c)
    (qcEq_trans (qcMul_add c a b) (qcEq_add_congr (qcMul_comm c a) (qcMul_comm c b)))

theorem qcMul_assoc (a b c : QComplex) : qcEq (qcMul (qcMul a b) c) (qcMul a (qcMul b c)) := by
  -- Helper: rearrange (x - y) - z = x - (y + z) and similar on Q
  have re_ok : qEq (qcMul (qcMul a b) c).re (qcMul a (qcMul b c)).re := by
    unfold qcMul
    dsimp only
    have l1 := qSub_mul (qMul a.re b.re) (qMul a.im b.im) c.re
    have l2 := qAdd_mul (qMul a.re b.im) (qMul a.im b.re) c.im
    have r1 := qMul_sub a.re (qMul b.re c.re) (qMul b.im c.im)
    have r2 := qMul_add a.im (qMul b.re c.im) (qMul b.im c.re)
    have hl := qEq_sub_congr l1 l2
    have hr := qEq_sub_congr r1 r2
    refine qEq_trans hl (qEq_trans ?_ (qEq_symm hr))
    -- Match the 4 products via qMul_assoc
    have a1 := qMul_assoc a.re b.re c.re
    have a2 := qMul_assoc a.im b.im c.re
    have a3 := qMul_assoc a.re b.im c.im
    have a4 := qMul_assoc a.im b.re c.im
    unfold qSub
    have s1 := qEq_add_congr (qEq_add_congr a1 (qEq_neg_congr a2))
      (qNeg_add (qMul (qMul a.re b.im) c.im) (qMul (qMul a.im b.re) c.im))
    have s2 := qEq_add_congr (qEq_refl (qAdd (qMul a.re (qMul b.re c.re)) (qNeg (qMul a.im (qMul b.im c.re)))))
      (qEq_add_congr (qEq_neg_congr a3) (qEq_neg_congr a4))
    have t1 := qEq_add_congr (qEq_refl (qAdd (qMul a.re (qMul b.re c.re)) (qNeg (qMul a.re (qMul b.im c.im)))))
      (qNeg_add (qMul a.im (qMul b.re c.im)) (qMul a.im (qMul b.im c.re)))
    refine qEq_trans (qEq_trans s1 s2) (qEq_trans ?_ (qEq_symm t1))
    let x1 := qMul a.re (qMul b.re c.re)
    let x2 := qNeg (qMul a.im (qMul b.im c.re))
    let x3 := qNeg (qMul a.re (qMul b.im c.im))
    let x4 := qNeg (qMul a.im (qMul b.re c.im))
    -- Need (x1 + x2) + (x3 + x4) = (x1 + x3) + (x4 + x2)
    have e1 := qAdd_assoc x1 x2 (qAdd x3 x4)
    have e2 := qEq_add_congr (qEq_refl x1) (qEq_symm (qAdd_assoc x2 x3 x4))
    have e3 := qEq_add_congr (qEq_refl x1) (qEq_add_congr (qAdd_comm x2 x3) (qEq_refl x4))
    have e4 := qEq_add_congr (qEq_refl x1) (qAdd_assoc x3 x2 x4)
    have e5 := qEq_add_congr (qEq_refl x1) (qEq_add_congr (qEq_refl x3) (qAdd_comm x2 x4))
    have e6 := qEq_symm (qAdd_assoc x1 x3 (qAdd x4 x2))
    exact qEq_trans e1 (qEq_trans e2 (qEq_trans e3 (qEq_trans e4 (qEq_trans e5 e6))))
  have im_ok : qEq (qcMul (qcMul a b) c).im (qcMul a (qcMul b c)).im := by
    unfold qcMul
    dsimp only
    have l1 := qSub_mul (qMul a.re b.re) (qMul a.im b.im) c.im
    have l2 := qAdd_mul (qMul a.re b.im) (qMul a.im b.re) c.re
    have r1 := qMul_add a.re (qMul b.re c.im) (qMul b.im c.re)
    have r2 := qMul_sub a.im (qMul b.re c.re) (qMul b.im c.im)
    have hl := qEq_add_congr l1 l2
    have hr := qEq_add_congr r1 r2
    refine qEq_trans hl (qEq_trans ?_ (qEq_symm hr))
    have a1 := qMul_assoc a.re b.re c.im
    have a2 := qMul_assoc a.im b.im c.im
    have a3 := qMul_assoc a.re b.im c.re
    have a4 := qMul_assoc a.im b.re c.re
    unfold qSub
    have s1 := qEq_add_congr (qEq_add_congr a1 (qEq_neg_congr a2)) (qEq_add_congr a3 a4)
    refine qEq_trans s1 ?_
    let x1 := qMul a.re (qMul b.re c.im)
    let x2 := qNeg (qMul a.im (qMul b.im c.im))
    let x3 := qMul a.re (qMul b.im c.re)
    let x4 := qMul a.im (qMul b.re c.re)
    have e1 := qAdd_assoc x1 x2 (qAdd x3 x4)
    have e2 := qEq_add_congr (qEq_refl x1) (qEq_symm (qAdd_assoc x2 x3 x4))
    have e3 := qEq_add_congr (qEq_refl x1) (qEq_add_congr (qAdd_comm x2 x3) (qEq_refl x4))
    have e4 := qEq_add_congr (qEq_refl x1) (qAdd_assoc x3 x2 x4)
    have e5 := qEq_add_congr (qEq_refl x1) (qEq_add_congr (qEq_refl x3) (qAdd_comm x2 x4))
    have e6 := qEq_symm (qAdd_assoc x1 x3 (qAdd x4 x2))
    exact qEq_trans e1 (qEq_trans e2 (qEq_trans e3 (qEq_trans e4 (qEq_trans e5 e6))))
  exact ⟨re_ok, im_ok⟩

theorem qcOfQ_mul (s : Q) (z : QComplex) : qcEq (qcMul (qcOfQ s) z) (qcScale s z) := by
  constructor
  · unfold qcMul qcOfQ qcScale qSub qAdd qNeg qMul qZero qOfInt qEq; dsimp only; simp [Int.mul_comm, Int.mul_left_comm]
  · unfold qcMul qcOfQ qcScale qAdd qMul qZero qOfInt qEq; dsimp only; simp [Int.mul_comm, Int.mul_left_comm]

theorem qcPolyEval_add (p q : RatPoly) (z : QComplex) :
    qcEq (qcPolyEval (polyAdd p q) z) (qcAdd (qcPolyEval p z) (qcPolyEval q z)) := by
  induction p generalizing q with
  | nil => exact qcEq_symm (qcAdd_zero_left _)
  | cons a ps ih =>
    cases q with
    | nil => exact qcEq_symm (qcAdd_zero_right _)
    | cons b qs =>
      simp only [polyAdd, qcPolyEval]
      have hih := ih qs
      have h1 := qcEq_mul_congr (qcEq_refl z) hih
      have h2 := qcMul_add z (qcPolyEval ps z) (qcPolyEval qs z)
      have hab : qcEq (qcOfQ (qAdd a b)) (qcAdd (qcOfQ a) (qcOfQ b)) :=
        ⟨qEq_refl _, qEq_symm (qAdd_zero_left qZero)⟩
      have h3 := qcEq_add_congr hab (qcEq_trans h1 h2)
      refine qcEq_trans h3 ?_
      let zp := qcMul z (qcPolyEval ps z)
      let zq := qcMul z (qcPolyEval qs z)
      have r1 := qcAdd_assoc (qcOfQ a) (qcOfQ b) (qcAdd zp zq)
      have r2 := qcEq_add_congr (qcEq_refl (qcOfQ a)) (qcEq_symm (qcAdd_assoc (qcOfQ b) zp zq))
      have r3 := qcEq_add_congr (qcEq_refl (qcOfQ a)) (qcEq_add_congr (qcAdd_comm (qcOfQ b) zp) (qcEq_refl zq))
      have r4 := qcEq_add_congr (qcEq_refl (qcOfQ a)) (qcAdd_assoc zp (qcOfQ b) zq)
      have r5 := qcEq_symm (qcAdd_assoc (qcOfQ a) zp (qcAdd (qcOfQ b) zq))
      exact qcEq_trans r1 (qcEq_trans r2 (qcEq_trans r3 (qcEq_trans r4 r5)))

theorem qcPolyEval_scale (s : Q) (p : RatPoly) (z : QComplex) :
    qcEq (qcPolyEval (polyScale s p) z) (qcMul (qcOfQ s) (qcPolyEval p z)) := by
  induction p with
  | nil => exact qcEq_symm (qcMul_zero_right _)
  | cons a ps ih =>
    simp only [polyScale, qcPolyEval]
    have h0 : qcEq (qcOfQ (qMul s a)) (qcMul (qcOfQ s) (qcOfQ a)) := by
      refine qcEq_trans ?_ (qcEq_symm (qcOfQ_mul s (qcOfQ a)))
      exact ⟨qEq_refl _, qEq_symm (qMul_zero_right s)⟩
    have h1 := qcEq_mul_congr (qcEq_refl z) ih
    have h2 : qcEq (qcMul z (qcMul (qcOfQ s) (qcPolyEval ps z)))
                   (qcMul (qcOfQ s) (qcMul z (qcPolyEval ps z))) := by
      have c1 := qcEq_symm (qcMul_assoc z (qcOfQ s) (qcPolyEval ps z))
      have c2 := qcEq_mul_congr (qcMul_comm z (qcOfQ s)) (qcEq_refl (qcPolyEval ps z))
      have c3 := qcMul_assoc (qcOfQ s) z (qcPolyEval ps z)
      exact qcEq_trans c1 (qcEq_trans c2 c3)
    have h3 := qcEq_add_congr h0 (qcEq_trans h1 h2)
    exact qcEq_trans h3 (qcEq_symm (qcMul_add (qcOfQ s) (qcOfQ a) (qcMul z (qcPolyEval ps z))))

theorem qcPolyEval_mul (p q : RatPoly) (z : QComplex) :
    qcEq (qcPolyEval (polyMul p q) z) (qcMul (qcPolyEval p z) (qcPolyEval q z)) := by
  induction p with
  | nil => exact qcEq_symm (qcMul_zero_left _)
  | cons a ps ih =>
    simp only [polyMul, qcPolyEval]
    have hadd := qcPolyEval_add (polyScale a q) (qZero :: polyMul ps q) z
    have hsc := qcPolyEval_scale a q z
    have hshift : qcEq (qcPolyEval (qZero :: polyMul ps q) z)
                       (qcMul (qcMul z (qcPolyEval ps z)) (qcPolyEval q z)) := by
      simp only [qcPolyEval]
      have hz := qcAdd_zero_left (qcMul z (qcPolyEval (polyMul ps q) z))
      have hm := qcEq_mul_congr (qcEq_refl z) ih
      have ha := qcEq_symm (qcMul_assoc z (qcPolyEval ps z) (qcPolyEval q z))
      exact qcEq_trans hz (qcEq_trans hm ha)
    have hcomb := qcEq_trans hadd (qcEq_add_congr hsc hshift)
    exact qcEq_trans hcomb (qcEq_symm (qcAdd_mul (qcOfQ a) (qcMul z (qcPolyEval ps z)) (qcPolyEval q z)))

/-- Exact Product Closure: if `P` and `Q` are zero-free on `|z| ≤ 1`, so is `P * Q`. -/
theorem unit_disk_zero_free_mul {p q : RatPoly}
    (hp : unitDiskZeroFree p) (hq : unitDiskZeroFree q) :
    unitDiskZeroFree (polyMul p q) := by
  intro z hz hzero
  have hmul : qcEq (qcMul (qcPolyEval p z) (qcPolyEval q z)) qcZero :=
    qcEq_trans (qcEq_symm (qcPolyEval_mul p q z)) hzero
  rcases qcEq_zero_of_mul_eq_zero hmul with hp0 | hq0
  · exact hp z hz hp0
  · exact hq z hz hq0

/-! ### Universal Degree-1 & Degree-2 Jury Closed-Unit-Disk Zero-Freeness (PC2a) -/

/-- Decidable Degree-1 Jury condition for `a_0 + a_1 z` on `|z| ≤ 1`. -/
def checkJuryDeg1 (a0 a1 : Q) : Bool :=
  qLtb qZero a0 && qLtb a1 a0 && qLtb (qNeg a1) a0

/-- Decidable Degree-2 Jury condition for `a_0 + a_1 z + a_2 z^2` on `|z| ≤ 1`. -/
def checkJuryDeg2 (a0 a1 a2 : Q) : Bool :=
  qLtb qZero a0 &&
  qLtb a2 a0 &&
  qLtb (qNeg a2) a0 &&
  qLtb qZero (qAdd (qAdd a0 a1) a2) &&
  qLtb qZero (qAdd (qSub a0 a1) a2)

/-- Pure-Int Degree-1 Jury contradiction core. -/
theorem int_jury_deg1_core (A0 A1 X Y S : Int)
    (hS : 0 < S)
    (hA1_lt : A1 < A0) (hA1_gt : -A1 < A0)
    (hDisk : X * X + Y * Y ≤ S * S)
    (hRe : A0 * S + A1 * X = 0) : False := by
  have hX2 : X * X ≤ S * S := by
    have hY2 : 0 ≤ Y * Y := by
      by_cases hy : 0 ≤ Y
      · exact Int.mul_nonneg hy hy
      · rw [← Int.neg_mul_neg]; exact Int.mul_nonneg (by omega) (by omega)
    omega
  have hsq : (A0 * S) * (A0 * S) = (A1 * X) * (A1 * X) := by
    have heq : A0 * S = -(A1 * X) := by omega
    rw [heq, Int.neg_mul_neg]
  have hA1sq_lt : A1 * A1 < A0 * A0 := by
    have h1 : 0 < A0 - A1 := by omega
    have h2 : 0 < A0 + A1 := by omega
    have h3 : 0 < (A0 - A1) * (A0 + A1) := Int.mul_pos h1 h2
    have h4 : (A0 - A1) * (A0 + A1) = A0 * A0 - A1 * A1 := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm A1 A0]
      omega
    omega
  have hS2 : 0 < S * S := Int.mul_pos hS hS
  have hA1sq_nn : 0 ≤ A1 * A1 := by
    by_cases ha : 0 ≤ A1
    · exact Int.mul_nonneg ha ha
    · rw [← Int.neg_mul_neg]; exact Int.mul_nonneg (by omega) (by omega)
  have hle : (A1 * A1) * (X * X) ≤ (A1 * A1) * (S * S) :=
    Int.mul_le_mul_of_nonneg_left hX2 hA1sq_nn
  have hlt : (A1 * A1) * (S * S) < (A0 * A0) * (S * S) :=
    Int.mul_lt_mul_of_pos_right hA1sq_lt hS2
  have eq1 : (A0 * S) * (A0 * S) = (A0 * A0) * (S * S) := by
    rw [Int.mul_assoc A0 S (A0 * S), Int.mul_left_comm S A0 S, ← Int.mul_assoc]
  have eq2 : (A1 * X) * (A1 * X) = (A1 * A1) * (X * X) := by
    rw [Int.mul_assoc A1 X (A1 * X), Int.mul_left_comm X A1 X, ← Int.mul_assoc]
  omega

/-- Pure-Int Universal Degree-2 Jury closed-unit-disk zero-freeness core (0 Mathlib). -/
theorem int_jury_deg2_core (A0 A1 A2 X Y S : Int)
    (hS : 0 < S)
    (hA0 : 0 < A0) (hA2_lt : A2 < A0) (_hA2_gt : -A2 < A0)
    (hP1 : 0 < A0 + A1 + A2) (hPm1 : 0 < A0 - A1 + A2)
    (hDisk : X * X + Y * Y ≤ S * S)
    (hRe : A0 * (S * S) + A1 * X * S + A2 * (X * X - Y * Y) = 0)
    (hIm : Y * (A1 * S + 2 * A2 * X) = 0) : False := by
  have hS2 : 0 < S * S := Int.mul_pos hS hS
  have hX2_nn : 0 ≤ X * X := by
    by_cases h : 0 ≤ X
    · exact Int.mul_nonneg h h
    · rw [← Int.neg_mul_neg]; exact Int.mul_nonneg (by omega) (by omega)
  have hY2_nn : 0 ≤ Y * Y := by
    by_cases h : 0 ≤ Y
    · exact Int.mul_nonneg h h
    · rw [← Int.neg_mul_neg]; exact Int.mul_nonneg (by omega) (by omega)
  by_cases hY : Y = 0
  · -- Real root case: Y = 0, so X^2 <= S^2 => -S <= X <= S
    subst hY
    have hX2_le : X * X ≤ S * S := by omega
    have hXS_lb : -S ≤ X := by
      by_cases hlt : -S ≤ X
      · exact hlt
      · have hneg : S < -X := by omega
        have h1 : S * S < (-X) * (-X) :=
          Int.lt_trans (Int.mul_lt_mul_of_pos_left hneg hS) (Int.mul_lt_mul_of_pos_right hneg (by omega))
        rw [Int.neg_mul_neg] at h1
        omega
    have hXS_ub : X ≤ S := by
      by_cases hgt : X ≤ S
      · exact hgt
      · have hpos : S < X := by omega
        have h1 : S * S < X * X :=
          Int.lt_trans (Int.mul_lt_mul_of_pos_left hpos hS) (Int.mul_lt_mul_of_pos_right hpos (by omega))
        omega
    have hF : A0 * (S * S) + A1 * X * S + A2 * (X * X) = 0 := by
      have : X * X - 0 * 0 = X * X := by simp
      rw [this] at hRe
      exact hRe
    by_cases hA2_pos : 0 < A2
    · -- A2 > 0: split by vertex position A1 >= 2*A2, A1 <= -2*A2, or |A1| < 2*A2
      by_cases hhi : 2 * A2 ≤ A1
      · -- Vertex <= -1: F >= S^2 * (A0 - A1 + A2) > 0
        have hident : A0 * (S * S) + A1 * X * S + A2 * (X * X) - (S * S) * (A0 - A1 + A2) =
            (X + S) * (A1 * S + A2 * (X - S)) := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_sub]
          have e1 : X * (A1 * S) = A1 * X * S := by simp [Int.mul_comm, Int.mul_left_comm]
          have e2 : S * (A1 * S) = (S * S) * A1 := by simp [Int.mul_comm, Int.mul_left_comm]
          have e3 : X * (A2 * X) = A2 * (X * X) := by simp [Int.mul_left_comm]
          have e4 : X * (A2 * S) = S * (A2 * X) := by simp [Int.mul_comm, Int.mul_left_comm]
          have e5 : S * (A2 * S) = (S * S) * A2 := by simp [Int.mul_comm, Int.mul_left_comm]
          have e6 : (S * S) * A0 = A0 * (S * S) := Int.mul_comm _ _
          omega
        have hfac1 : 0 ≤ X + S := by omega
        have hfac2 : 0 ≤ A1 * S + A2 * (X - S) := by
          have h1 : (2 * A2) * S ≤ A1 * S := Int.mul_le_mul_of_nonneg_right hhi (Int.le_of_lt hS)
          have h2 : A2 * (-2 * S) ≤ A2 * (X - S) := Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hA2_pos)
          have e1 : A2 * (-2 * S) = -(2 * A2 * S) := by
            rw [Int.neg_mul, Int.mul_neg, ← Int.mul_assoc, Int.mul_comm A2 2]
          omega
        have hnn : 0 ≤ (X + S) * (A1 * S + A2 * (X - S)) := Int.mul_nonneg hfac1 hfac2
        have hpos : 0 < (S * S) * (A0 - A1 + A2) := Int.mul_pos hS2 hPm1
        omega
      · by_cases hlo : A1 ≤ -(2 * A2)
        · -- Vertex >= 1: F >= S^2 * (A0 + A1 + A2) > 0
          have hident : A0 * (S * S) + A1 * X * S + A2 * (X * X) - (S * S) * (A0 + A1 + A2) =
              (S - X) * ((-A1) * S - A2 * (X + S)) := by
            rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
            have e0 : (-A1) * S = -(A1 * S) := Int.neg_mul _ _
            rw [e0, Int.mul_neg, Int.mul_neg]
            have e1 : X * (A1 * S) = A1 * X * S := by simp [Int.mul_comm, Int.mul_left_comm]
            have e2 : S * (A1 * S) = (S * S) * A1 := by simp [Int.mul_comm, Int.mul_left_comm]
            have e3 : X * (A2 * X) = A2 * (X * X) := by simp [Int.mul_left_comm]
            have e4 : X * (A2 * S) = S * (A2 * X) := by simp [Int.mul_comm, Int.mul_left_comm]
            have e5 : S * (A2 * S) = (S * S) * A2 := by simp [Int.mul_comm, Int.mul_left_comm]
            have e6 : (S * S) * A0 = A0 * (S * S) := Int.mul_comm _ _
            omega
          have hfac1 : 0 ≤ S - X := by omega
          have hfac2 : 0 ≤ (-A1) * S - A2 * (X + S) := by
            have h1 : (2 * A2) * S ≤ (-A1) * S := Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hS)
            have h2 : A2 * (X + S) ≤ A2 * (2 * S) := Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hA2_pos)
            have e1 : A2 * (2 * S) = (2 * A2) * S := by
              rw [← Int.mul_assoc, Int.mul_comm A2 2]
            omega
          have hnn : 0 ≤ (S - X) * ((-A1) * S - A2 * (X + S)) := Int.mul_nonneg hfac1 hfac2
          have hpos : 0 < (S * S) * (A0 + A1 + A2) := Int.mul_pos hS2 hP1
          omega
        · -- Interior vertex: |A1| < 2*A2 => A1^2 < 4*A2^2 < 4*A0*A2 => 4*A2*F > 0!
          have hident : 4 * A2 * (A0 * (S * S) + A1 * X * S + A2 * (X * X)) =
              (2 * A2 * X + A1 * S) * (2 * A2 * X + A1 * S) + (4 * A0 * A2 - A1 * A1) * (S * S) := by
            rw [Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul]
            have e1 : 4 * A2 * (A0 * (S * S)) = 4 * A0 * A2 * (S * S) := by
              simp only [Int.mul_assoc]
              rw [Int.mul_left_comm A2 A0 (S * S)]
            have e2 : 4 * A2 * (A1 * X * S) = 2 * A2 * X * (A1 * S) + A1 * S * (2 * A2 * X) := by
              have t : 2 * A2 * X * (A1 * S) = 2 * (A2 * (A1 * X * S)) := by
                simp only [Int.mul_assoc]
                rw [Int.mul_left_comm X A1 S]
              have t2 : A1 * S * (2 * A2 * X) = 2 * A2 * X * (A1 * S) := Int.mul_comm _ _
              have t3 : 4 * A2 * (A1 * X * S) = 4 * (A2 * (A1 * X * S)) := Int.mul_assoc _ _ _
              omega
            have e3 : 2 * A2 * X * (2 * A2 * X) = 4 * A2 * (A2 * (X * X)) := by
              calc 2 * A2 * X * (2 * A2 * X)
                  = (2 * A2) * (2 * A2) * (X * X) := by
                    rw [Int.mul_assoc (2 * A2) X (2 * A2 * X), Int.mul_left_comm X (2 * A2) X, ← Int.mul_assoc]
                _ = (4 * A2 * A2) * (X * X) := by
                    have : (2 * A2) * (2 * A2) = 4 * A2 * A2 := by
                      rw [Int.mul_assoc 2 A2 (2 * A2), Int.mul_left_comm A2 2 A2, ← Int.mul_assoc, ← Int.mul_assoc]
                      rfl
                    rw [this]
                _ = 4 * A2 * (A2 * (X * X)) := by rw [Int.mul_assoc (4 * A2) A2 (X * X)]
            have e4 : A1 * S * (A1 * S) = A1 * A1 * (S * S) := by
              rw [Int.mul_assoc A1 S (A1 * S), Int.mul_left_comm S A1 S, ← Int.mul_assoc]
            omega
          have hsq_nn : 0 ≤ (2 * A2 * X + A1 * S) * (2 * A2 * X + A1 * S) := by
            by_cases h : 0 ≤ 2 * A2 * X + A1 * S
            · exact Int.mul_nonneg h h
            · rw [← Int.neg_mul_neg]; exact Int.mul_nonneg (by omega) (by omega)
          have hdisc : 0 < 4 * A0 * A2 - A1 * A1 := by
            have h1 : 0 < 2 * A2 - A1 := by omega
            have h2 : 0 < 2 * A2 + A1 := by omega
            have h3 : 0 < (2 * A2 - A1) * (2 * A2 + A1) := Int.mul_pos h1 h2
            have h4 : (2 * A2 - A1) * (2 * A2 + A1) = 4 * A2 * A2 - A1 * A1 := by
              rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm A1 (2 * A2)]
              have : (2 * A2) * (2 * A2) = 4 * A2 * A2 := by
                rw [Int.mul_assoc 2 A2 (2 * A2), Int.mul_left_comm A2 2 A2, ← Int.mul_assoc, ← Int.mul_assoc]
                rfl
              omega
            have h5 : 4 * A2 * A2 < 4 * A0 * A2 := by
              have ha : 4 * A2 < 4 * A0 := by omega
              exact Int.mul_lt_mul_of_pos_right ha hA2_pos
            omega
          have hpos : 0 < (4 * A0 * A2 - A1 * A1) * (S * S) := Int.mul_pos hdisc hS2
          rw [hF, Int.mul_zero] at hident
          omega
    · -- A2 <= 0: convex combination on [-S, S] gives 2*F > 0!
      have hA2_le : A2 ≤ 0 := by omega
      have hident : 2 * (A0 * (S * S) + A1 * X * S + A2 * (X * X)) =
          (S + X) * S * (A0 + A1 + A2) + (S - X) * S * (A0 - A1 + A2) + (-2 * A2) * (S * S - X * X) := by
        rw [Int.mul_add, Int.mul_add]
        rw [Int.add_mul S X S, Int.sub_mul S X S]
        rw [Int.add_mul (S * S) (X * S), Int.sub_mul (S * S) (X * S)]
        rw [Int.mul_add (S * S), Int.mul_add (S * S), Int.mul_add (X * S), Int.mul_add (X * S)]
        rw [Int.mul_add (S * S), Int.mul_sub (S * S), Int.mul_add (X * S), Int.mul_sub (X * S)]
        rw [Int.mul_sub (-2 * A2) (S * S) (X * X)]
        have e0 : (-2 * A2) * (S * S) = -(2 * ((S * S) * A2)) := by
          rw [Int.neg_mul, Int.neg_mul, Int.mul_assoc 2 A2 (S * S), Int.mul_comm A2 (S * S)]
        have e1 : (-2 * A2) * (X * X) = -(2 * (A2 * (X * X))) := by
          rw [Int.neg_mul, Int.neg_mul, Int.mul_assoc 2 A2 (X * X)]
        have e2 : (S * S) * A0 = A0 * (S * S) := Int.mul_comm _ _
        have e3 : (X * S) * A1 = A1 * X * S := by
          rw [Int.mul_comm (X * S) A1, ← Int.mul_assoc]
        omega
      have ht3 : 0 ≤ (-2 * A2) * (S * S - X * X) :=
        Int.mul_nonneg (by omega) (by omega)
      have hsum_pos : 0 < (S + X) * S * (A0 + A1 + A2) + (S - X) * S * (A0 - A1 + A2) := by
        by_cases hSX : 0 < S + X
        · have h1 : 0 < (S + X) * S * (A0 + A1 + A2) := Int.mul_pos (Int.mul_pos hSX hS) hP1
          have h2 : 0 ≤ (S - X) * S * (A0 - A1 + A2) :=
            Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.le_of_lt hS)) (Int.le_of_lt hPm1)
          omega
        · have hSX2 : 0 < S - X := by omega
          have h1 : 0 ≤ (S + X) * S * (A0 + A1 + A2) :=
            Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.le_of_lt hS)) (Int.le_of_lt hP1)
          have h2 : 0 < (S - X) * S * (A0 - A1 + A2) := Int.mul_pos (Int.mul_pos hSX2 hS) hPm1
          omega
      rw [hF, Int.mul_zero] at hident
      omega
  · -- Complex root case: Y ≠ 0 => A1 * S + 2 * A2 * X = 0 => A0 * S^2 = A2 * (X^2 + Y^2)
    rcases Int.mul_eq_zero.mp hIm with hY0 | hlin
    · exact hY hY0
    · have hsub : A1 * X * S = -(2 * A2 * (X * X)) := by
        have h1 : (A1 * S + 2 * A2 * X) * X = 0 := by rw [hlin, Int.zero_mul]
        rw [Int.add_mul] at h1
        have e1 : A1 * S * X = A1 * X * S := Int.mul_right_comm A1 S X
        have e2 : 2 * A2 * X * X = 2 * A2 * (X * X) := Int.mul_assoc (2 * A2) X X
        omega
      have hbal : A0 * (S * S) = A2 * (X * X + Y * Y) := by
        rw [Int.mul_sub, hsub] at hRe
        rw [Int.mul_add]
        have : 2 * A2 * (X * X) = 2 * (A2 * (X * X)) := Int.mul_assoc 2 A2 (X * X)
        omega
      by_cases hA2_nn : 0 ≤ A2
      · have hle : A2 * (X * X + Y * Y) ≤ A2 * (S * S) :=
          Int.mul_le_mul_of_nonneg_left hDisk hA2_nn
        have hlt : A2 * (S * S) < A0 * (S * S) :=
          Int.mul_lt_mul_of_pos_right hA2_lt hS2
        omega
      · have hle : A2 * (X * X + Y * Y) ≤ 0 := by
          have hneg : 0 ≤ (-A2) * (X * X + Y * Y) :=
            Int.mul_nonneg (by omega) (by omega)
          rw [Int.neg_mul] at hneg
          omega
        have hpos : 0 < A0 * (S * S) := Int.mul_pos hA0 hS2
        omega

/-- PC2a (Universal Degree-1 Jury Closed-Unit-Disk Zero-Freeness). -/
theorem jury_deg1_unit_disk_zero_free (a0 a1 : Q) (h : checkJuryDeg1 a0 a1 = true) :
    unitDiskZeroFree [a0, a1] := by
  unfold checkJuryDeg1 at h
  simp only [Bool.and_eq_true, qLtb_true_iff] at h
  obtain ⟨⟨hA0_q, hA1_lt_q⟩, hA1_gt_q⟩ := h
  intro z hz hzero
  let A0 : Int := a0.num * a1.den
  let A1 : Int := a1.num * a0.den
  let X : Int := z.re.num * z.im.den
  let Y : Int := z.im.num * z.re.den
  let S : Int := z.re.den * z.im.den
  have hS : 0 < S := Int.mul_pos z.re.den_pos z.im.den_pos
  have hA1_lt : A1 < A0 := by unfold qLt at hA1_lt_q; exact hA1_lt_q
  have hA1_gt : -A1 < A0 := by
    unfold qLt qNeg at hA1_gt_q; dsimp only at hA1_gt_q
    rw [Int.neg_mul] at hA1_gt_q; exact hA1_gt_q
  have _ := hA0_q
  have hDisk : X * X + Y * Y ≤ S * S := by
    unfold qLe qcNormSq qAdd qSq qMul qOne qOfInt at hz
    dsimp only at hz
    have e1 : X * X = (z.re.num * z.re.num) * (z.im.den * z.im.den) := by
      dsimp only [X]; rw [Int.mul_assoc, Int.mul_left_comm z.im.den z.re.num z.im.den, ← Int.mul_assoc]
    have e2 : Y * Y = (z.im.num * z.im.num) * (z.re.den * z.re.den) := by
      dsimp only [Y]; rw [Int.mul_assoc, Int.mul_left_comm z.re.den z.im.num z.re.den, ← Int.mul_assoc]
    have e3 : S * S = (z.re.den * z.re.den) * (z.im.den * z.im.den) := by
      dsimp only [S]; rw [Int.mul_assoc, Int.mul_left_comm z.im.den z.re.den z.im.den, ← Int.mul_assoc]
    omega
  -- Extract Re([a0, a1](z)) = 0 => A0 * S + A1 * X = 0
  have hRe_q : qEq (qAdd a0 (qMul a1 z.re)) qZero := by
    have hr := hzero.1
    simp only [qcPolyEval, qcAdd, qcOfQ, qcMul, qcZero] at hr
    have hsimp : qEq (qAdd a0 (qSub (qMul z.re (qAdd a1 (qSub (qMul z.re qZero) (qMul z.im qZero))))
                                    (qMul z.im (qAdd qZero (qAdd (qMul z.re qZero) (qMul z.im qZero))))))
                     (qAdd a0 (qMul a1 z.re)) := by
      have c1 : qEq (qAdd a1 (qSub (qMul z.re qZero) (qMul z.im qZero))) a1 := by
        have hsub0 : qEq (qSub (qMul z.re qZero) (qMul z.im qZero)) qZero :=
          qEq_trans (qEq_sub_congr (qMul_zero_right z.re) (qMul_zero_right z.im)) (by decide)
        exact qEq_trans (qEq_add_congr (qEq_refl a1) hsub0) (qAdd_zero_right a1)
      have c2 : qEq (qAdd qZero (qAdd (qMul z.re qZero) (qMul z.im qZero))) qZero := by
        unfold qEq qAdd qMul qZero qOfInt; dsimp only; simp
      have c3 : qEq (qMul z.re (qAdd a1 (qSub (qMul z.re qZero) (qMul z.im qZero)))) (qMul a1 z.re) :=
        qEq_trans (qEq_mul_congr (qEq_refl z.re) c1) (qMul_comm z.re a1)
      have c4 : qEq (qMul z.im (qAdd qZero (qAdd (qMul z.re qZero) (qMul z.im qZero)))) qZero :=
        qEq_trans (qEq_mul_congr (qEq_refl z.im) c2) (qMul_zero_right z.im)
      have c5 : qEq (qSub (qMul z.re (qAdd a1 (qSub (qMul z.re qZero) (qMul z.im qZero))))
                          (qMul z.im (qAdd qZero (qAdd (qMul z.re qZero) (qMul z.im qZero)))))
                    (qMul a1 z.re) := by
        have step := qEq_sub_congr c3 c4
        refine qEq_trans step ?_
        unfold qSub qEq qAdd qNeg qZero qOfInt; dsimp only; simp [Int.mul_comm]
      exact qEq_add_congr (qEq_refl a0) c5
    exact qEq_trans (qEq_symm hsimp) hr
  have hRe : A0 * S + A1 * X = 0 := by
    unfold qEq qAdd qMul qZero qOfInt at hRe_q
    dsimp only at hRe_q
    have h0 : a0.num * (a1.den * z.re.den) + a1.num * z.re.num * a0.den = 0 := by omega
    have hmul : (A0 * S + A1 * X) = (a0.num * (a1.den * z.re.den) + (a1.num * z.re.num) * a0.den) * z.im.den := by
      dsimp only [A0, A1, X, S]
      rw [Int.add_mul]
      congr 1
      · simp [Int.mul_comm, Int.mul_left_comm]
      · simp [Int.mul_comm, Int.mul_left_comm]
    rw [hmul, h0, Int.zero_mul]
  exact int_jury_deg1_core A0 A1 X Y S hS hA1_lt hA1_gt hDisk hRe

/-- PC2a (Universal Degree-2 Jury Closed-Unit-Disk Zero-Freeness):
    For ALL `a0, a1, a2 : Q`, if `a0 > 0`, `a0 > |a2|`, `a0 + a1 + a2 > 0`, `a0 - a1 + a2 > 0`,
    then `a0 + a1 z + a2 z^2 ≠ 0` for EVERY complex `z` with `|z|^2 ≤ 1`! -/
theorem jury_deg2_unit_disk_zero_free (a0 a1 a2 : Q) (h : checkJuryDeg2 a0 a1 a2 = true) :
    unitDiskZeroFree [a0, a1, a2] := by
  unfold checkJuryDeg2 at h
  simp only [Bool.and_eq_true, qLtb_true_iff] at h
  obtain ⟨⟨⟨⟨hA0_q, hA2_lt_q⟩, hA2_gt_q⟩, hP1_q⟩, hPm1_q⟩ := h
  intro z hz hzero
  -- Clear all denominators cleanly into integers!
  let Da : Int := a0.den * (a1.den * a2.den)
  have hDa : 0 < Da := Int.mul_pos a0.den_pos (Int.mul_pos a1.den_pos a2.den_pos)
  let A0 : Int := a0.num * (a1.den * a2.den)
  let A1 : Int := a1.num * (a0.den * a2.den)
  let A2 : Int := a2.num * (a0.den * a1.den)
  let X : Int := z.re.num * z.im.den
  let Y : Int := z.im.num * z.re.den
  let S : Int := z.re.den * z.im.den
  have hS : 0 < S := Int.mul_pos z.re.den_pos z.im.den_pos
  have ha0_eq : qEq a0 ⟨A0, Da, hDa⟩ := by
    unfold qEq; dsimp only [A0, Da]
    simp [Int.mul_comm, Int.mul_left_comm]
  have ha1_eq : qEq a1 ⟨A1, Da, hDa⟩ := by
    unfold qEq; dsimp only [A1, Da]
    simp [Int.mul_comm, Int.mul_left_comm]
  have ha2_eq : qEq a2 ⟨A2, Da, hDa⟩ := by
    unfold qEq; dsimp only [A2, Da]
    simp [Int.mul_comm, Int.mul_left_comm]
  have hzr_eq : qEq z.re ⟨X, S, hS⟩ := by
    unfold qEq; dsimp only [X, S]
    simp [Int.mul_comm, Int.mul_left_comm]
  have hzi_eq : qEq z.im ⟨Y, S, hS⟩ := by
    unfold qEq; dsimp only [Y, S]
    simp [Int.mul_comm, Int.mul_left_comm]
  -- Transfer all 5 Jury inequalities to integers A0, A1, A2:
  have hA0 : 0 < A0 := by
    have hlt := qLt_of_lt_of_eq hA0_q ha0_eq
    unfold qLt qZero qOfInt at hlt; dsimp only at hlt; omega
  have hA2_lt : A2 < A0 := by
    have hlt := qLt_of_eq_of_lt (qEq_symm ha2_eq) (qLt_of_lt_of_eq hA2_lt_q ha0_eq)
    unfold qLt at hlt; dsimp only at hlt
    exact int_lt_of_mul_pos_right hDa hlt
  have hA2_gt : -A2 < A0 := by
    have hlt := qLt_of_eq_of_lt (qEq_neg_congr (qEq_symm ha2_eq)) (qLt_of_lt_of_eq hA2_gt_q ha0_eq)
    unfold qLt qNeg at hlt; dsimp only at hlt
    exact int_lt_of_mul_pos_right hDa hlt
  have hP1 : 0 < A0 + A1 + A2 := by
    have heq : qEq (qAdd (qAdd a0 a1) a2) ⟨A0 + A1 + A2, Da, hDa⟩ := by
      have s1 := qEq_add_congr (qEq_add_congr ha0_eq ha1_eq) ha2_eq
      refine qEq_trans s1 ?_
      unfold qEq qAdd; dsimp only
      rw [← Int.add_mul A0 A1 Da, Int.mul_assoc (A0 + A1) Da Da, ← Int.add_mul (A0 + A1) A2 (Da * Da),
          Int.mul_assoc (A0 + A1 + A2) (Da * Da) Da, Int.mul_comm (Da * Da) Da]
    have hlt := qLt_of_lt_of_eq hP1_q heq
    unfold qLt qZero qOfInt at hlt; dsimp only at hlt; omega
  have hPm1 : 0 < A0 - A1 + A2 := by
    have heq : qEq (qAdd (qSub a0 a1) a2) ⟨A0 - A1 + A2, Da, hDa⟩ := by
      have s1 := qEq_add_congr (qEq_sub_congr ha0_eq ha1_eq) ha2_eq
      refine qEq_trans s1 ?_
      unfold qEq qSub qAdd qNeg; dsimp only
      rw [Int.neg_mul, ← Int.sub_eq_add_neg, ← Int.sub_mul A0 A1 Da,
          Int.mul_assoc (A0 - A1) Da Da, ← Int.add_mul (A0 - A1) A2 (Da * Da),
          Int.mul_assoc (A0 - A1 + A2) (Da * Da) Da, Int.mul_comm (Da * Da) Da]
    have hlt := qLt_of_lt_of_eq hPm1_q heq
    unfold qLt qZero qOfInt at hlt; dsimp only at hlt; omega
  have hDisk : X * X + Y * Y ≤ S * S := by
    unfold qLe qcNormSq qAdd qSq qMul qOne qOfInt at hz
    dsimp only at hz
    have e1 : X * X = (z.re.num * z.re.num) * (z.im.den * z.im.den) := by
      dsimp only [X]; rw [Int.mul_assoc, Int.mul_left_comm z.im.den z.re.num z.im.den, ← Int.mul_assoc]
    have e2 : Y * Y = (z.im.num * z.im.num) * (z.re.den * z.re.den) := by
      dsimp only [Y]; rw [Int.mul_assoc, Int.mul_left_comm z.re.den z.im.num z.re.den, ← Int.mul_assoc]
    have e3 : S * S = (z.re.den * z.re.den) * (z.im.den * z.im.den) := by
      dsimp only [S]; rw [Int.mul_assoc, Int.mul_left_comm z.im.den z.re.den z.im.den, ← Int.mul_assoc]
    omega
  -- Evaluate Q(z) on common-denominator representation:
  let qa0 : Q := ⟨A0, Da, hDa⟩
  let qa1 : Q := ⟨A1, Da, hDa⟩
  let qa2 : Q := ⟨A2, Da, hDa⟩
  let z' : QComplex := ⟨⟨X, S, hS⟩, ⟨Y, S, hS⟩⟩
  have hz' : qcEq z z' := ⟨hzr_eq, hzi_eq⟩
  have heval_eq : qcEq (qcPolyEval [a0, a1, a2] z) (qcPolyEval [qa0, qa1, qa2] z') := by
    simp only [qcPolyEval]
    refine qcEq_add_congr ⟨ha0_eq, qEq_refl _⟩ (qcEq_mul_congr hz' ?_)
    refine qcEq_add_congr ⟨ha1_eq, qEq_refl _⟩ (qcEq_mul_congr hz' ?_)
    exact qcEq_add_congr ⟨ha2_eq, qEq_refl _⟩ (qcEq_mul_congr hz' (qcEq_refl _))
  have hz'_zero : qcEq (qcPolyEval [qa0, qa1, qa2] z') qcZero :=
    qcEq_trans (qcEq_symm heval_eq) hzero
  -- Simplify qcPolyEval [qa0, qa1, qa2] z' directly to (A0*S^2 + A1*X*S + A2*(X^2-Y^2), Y*(A1*S + 2*A2*X)) / (Da*S^2)
  have hS2 : 0 < S * S := Int.mul_pos hS hS
  have hDaS2 : 0 < Da * (S * S) := Int.mul_pos hDa hS2
  have hpoly_closed : qcEq (qcPolyEval [qa0, qa1, qa2] z')
      ⟨⟨A0 * (S * S) + A1 * X * S + A2 * (X * X - Y * Y), Da * (S * S), hDaS2⟩,
       ⟨Y * (A1 * S + 2 * A2 * X), Da * (S * S), hDaS2⟩⟩ := by
    -- Compute step-by-step from innermost Horner step
    have step1 : qcEq (qcPolyEval [qa2] z') ⟨qa2, qZero⟩ := by
      simp only [qcPolyEval]
      exact qcEq_trans (qcEq_add_congr (qcEq_refl _) (qcMul_zero_right z')) (qcAdd_zero_right _)
    have step2 : qcEq (qcMul z' (qcPolyEval [qa2] z'))
                      ⟨⟨A2 * X, Da * S, Int.mul_pos hDa hS⟩, ⟨A2 * Y, Da * S, Int.mul_pos hDa hS⟩⟩ := by
      refine qcEq_trans (qcEq_mul_congr (qcEq_refl z') step1) ?_
      constructor
      · unfold qcMul qSub qAdd qNeg qMul qZero qOfInt qEq; dsimp only [z', qa2]
        simp [Int.mul_comm, Int.mul_left_comm]
      · unfold qcMul qAdd qMul qZero qOfInt qEq; dsimp only [z', qa2]
        simp [Int.mul_comm, Int.mul_left_comm]
    have step3 : qcEq (qcPolyEval [qa1, qa2] z')
                      ⟨⟨A1 * S + A2 * X, Da * S, Int.mul_pos hDa hS⟩, ⟨A2 * Y, Da * S, Int.mul_pos hDa hS⟩⟩ := by
      simp only [qcPolyEval]
      refine qcEq_trans (qcEq_add_congr (qcEq_refl _) step2) ?_
      constructor
      · unfold qcAdd qcOfQ qAdd qEq; dsimp only [qa1]
        have : A1 * (Da * S) + (A2 * X) * Da = (A1 * S + A2 * X) * Da := by
          rw [Int.add_mul]; simp [Int.mul_comm, Int.mul_left_comm]
        rw [this]; simp [Int.mul_comm, Int.mul_left_comm]
      · unfold qcAdd qcOfQ qAdd qZero qOfInt qEq; dsimp only; simp
    have step4 : qcEq (qcMul z' (qcPolyEval [qa1, qa2] z'))
                      ⟨⟨A1 * X * S + A2 * (X * X - Y * Y), Da * (S * S), hDaS2⟩,
                       ⟨Y * (A1 * S + 2 * A2 * X), Da * (S * S), hDaS2⟩⟩ := by
      refine qcEq_trans (qcEq_mul_congr (qcEq_refl z') step3) ?_
      constructor
      · unfold qcMul qSub qAdd qNeg qMul qEq; dsimp only [z']
        rw [Int.neg_mul, ← Int.sub_eq_add_neg, ← Int.sub_mul]
        have hnum : X * (A1 * S + A2 * X) - Y * (A2 * Y) = A1 * X * S + A2 * (X * X - Y * Y) := by
          rw [Int.mul_add, Int.mul_sub]
          have e1 : X * (A1 * S) = A1 * X * S := by rw [Int.mul_left_comm X A1 S, ← Int.mul_assoc]
          have e2 : X * (A2 * X) = A2 * (X * X) := Int.mul_left_comm X A2 X
          have e3 : Y * (A2 * Y) = A2 * (Y * Y) := Int.mul_left_comm Y A2 Y
          omega
        have hden : S * (Da * S) = Da * (S * S) := Int.mul_left_comm S Da S
        rw [hnum, hden, Int.mul_assoc]
      · unfold qcMul qAdd qMul qEq; dsimp only [z']
        rw [← Int.add_mul]
        have hnum : X * (A2 * Y) + Y * (A1 * S + A2 * X) = Y * (A1 * S + 2 * A2 * X) := by
          rw [Int.mul_add, Int.mul_add]
          have e1 : X * (A2 * Y) = Y * (A2 * X) := by
            simp [Int.mul_comm, Int.mul_left_comm]
          have e2 : Y * (2 * A2 * X) = Y * (A2 * X) + Y * (A2 * X) := by
            have : 2 * A2 * X = A2 * X + A2 * X := by
              rw [Int.mul_assoc 2 A2 X]
              omega
            rw [this, Int.mul_add]
          omega
        have hden : S * (Da * S) = Da * (S * S) := Int.mul_left_comm S Da S
        rw [hnum, hden, Int.mul_assoc]
    simp only [qcPolyEval]
    refine qcEq_trans (qcEq_add_congr (qcEq_refl _) step4) ?_
    constructor
    · unfold qcAdd qcOfQ qAdd qEq; dsimp only [qa0]
      have hnum : A0 * (Da * (S * S)) + (A1 * X * S + A2 * (X * X - Y * Y)) * Da =
                  (A0 * (S * S) + A1 * X * S + A2 * (X * X - Y * Y)) * Da := by
        have e0 : A0 * (Da * (S * S)) = A0 * (S * S) * Da := by
          simp [Int.mul_comm, Int.mul_left_comm]
        rw [e0, ← Int.add_mul, Int.add_assoc]
      rw [hnum, Int.mul_assoc]
    · unfold qcAdd qcOfQ qAdd qZero qOfInt qEq; dsimp only; simp
  have hfinal := qcEq_trans (qcEq_symm hpoly_closed) hz'_zero
  have hRe : A0 * (S * S) + A1 * X * S + A2 * (X * X - Y * Y) = 0 := by
    have hr := hfinal.1
    unfold qEq qcZero qZero qOfInt at hr; dsimp only at hr; omega
  have hIm : Y * (A1 * S + 2 * A2 * X) = 0 := by
    have hi := hfinal.2
    unfold qEq qcZero qZero qOfInt at hi; dsimp only at hi; omega
  exact int_jury_deg2_core A0 A1 A2 X Y S hS hA0 hA2_lt hA2_gt hP1 hPm1 hDisk hRe hIm

/-! ### Finite Sums & Arbitrary-Degree Dilated Schur-Cohn-Bezoutian U D U^T (PC2b) -/

/-- Exact finite rational sum `∑_{k=0}^{n-1} f k`. -/
def sumRange : Nat → (Nat → Q) → Q
  | 0, _ => qZero
  | n + 1, f => qAdd (sumRange n f) (f n)

/-- Exact finite complex sum `∑_{k=0}^{n-1} f k`. -/
def qcSumRange : Nat → (Nat → QComplex) → QComplex
  | 0, _ => qcZero
  | n + 1, f => qcAdd (qcSumRange n f) (f n)

theorem sumRange_congr (n : Nat) (f g : Nat → Q) (h : ∀ k, k < n → qEq (f k) (g k)) :
    qEq (sumRange n f) (sumRange n g) := by
  induction n with
  | zero => exact qEq_refl qZero
  | succ m ih =>
    simp only [sumRange]
    exact qEq_add_congr (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h m (Nat.lt_succ_self m))

theorem sumRange_zero (n : Nat) : qEq (sumRange n (fun _ => qZero)) qZero := by
  induction n with
  | zero => exact qEq_refl qZero
  | succ m ih =>
    simp only [sumRange]
    exact qEq_trans (qEq_add_congr ih (qEq_refl qZero)) (qAdd_zero_right qZero)

theorem sumRange_add (n : Nat) (f g : Nat → Q) :
    qEq (sumRange n (fun k => qAdd (f k) (g k))) (qAdd (sumRange n f) (sumRange n g)) := by
  induction n with
  | zero => exact qEq_symm (qAdd_zero_left qZero)
  | succ m ih =>
    simp only [sumRange]
    have h1 := qEq_add_congr ih (qEq_refl (qAdd (f m) (g m)))
    refine qEq_trans h1 ?_
    let a := sumRange m f
    let b := sumRange m g
    let c := f m
    let d := g m
    have r1 := qAdd_assoc a b (qAdd c d)
    have r2 := qEq_add_congr (qEq_refl a) (qEq_symm (qAdd_assoc b c d))
    have r3 := qEq_add_congr (qEq_refl a) (qEq_add_congr (qAdd_comm b c) (qEq_refl d))
    have r4 := qEq_add_congr (qEq_refl a) (qAdd_assoc c b d)
    have r5 := qEq_symm (qAdd_assoc a c (qAdd b d))
    exact qEq_trans r1 (qEq_trans r2 (qEq_trans r3 (qEq_trans r4 r5)))

theorem sumRange_neg (n : Nat) (f : Nat → Q) :
    qEq (sumRange n (fun k => qNeg (f k))) (qNeg (sumRange n f)) := by
  induction n with
  | zero => simp only [sumRange]; decide
  | succ m ih =>
    simp only [sumRange]
    exact qEq_trans (qEq_add_congr ih (qEq_refl _)) (qEq_symm (qNeg_add _ _))

theorem sumRange_sub (n : Nat) (f g : Nat → Q) :
    qEq (sumRange n (fun k => qSub (f k) (g k))) (qSub (sumRange n f) (sumRange n g)) := by
  unfold qSub
  exact qEq_trans (sumRange_add n f (fun k => qNeg (g k)))
    (qEq_add_congr (qEq_refl _) (sumRange_neg n g))

theorem sumRange_mul_left (n : Nat) (c : Q) (f : Nat → Q) :
    qEq (sumRange n (fun k => qMul c (f k))) (qMul c (sumRange n f)) := by
  induction n with
  | zero => exact qEq_symm (qMul_zero_right c)
  | succ m ih =>
    simp only [sumRange]
    exact qEq_trans (qEq_add_congr ih (qEq_refl _)) (qEq_symm (qMul_add c _ _))

theorem sumRange_mul_right (n : Nat) (f : Nat → Q) (c : Q) :
    qEq (sumRange n (fun k => qMul (f k) c)) (qMul (sumRange n f) c) := by
  induction n with
  | zero => exact qEq_symm (qMul_zero_left c)
  | succ m ih =>
    simp only [sumRange]
    exact qEq_trans (qEq_add_congr ih (qEq_refl _)) (qEq_symm (qAdd_mul _ _ c))

theorem sumRange_swap (m n : Nat) (f : Nat → Nat → Q) :
    qEq (sumRange m (fun i => sumRange n (fun j => f i j)))
        (sumRange n (fun j => sumRange m (fun i => f i j))) := by
  induction m with
  | zero => exact qEq_symm (sumRange_zero n)
  | succ k ih =>
    simp only [sumRange]
    have h1 := qEq_add_congr ih (qEq_refl (sumRange n (fun j => f k j)))
    exact qEq_trans h1 (qEq_symm (sumRange_add n (fun j => sumRange k (fun i => f i j)) (fun j => f k j)))

theorem sumRange_succ_head (n : Nat) (f : Nat → Q) :
    qEq (sumRange (n + 1) f) (qAdd (f 0) (sumRange n (fun k => f (k + 1)))) := by
  induction n with
  | zero =>
    simp only [sumRange]
    exact qEq_trans (qAdd_zero_left (f 0)) (qEq_symm (qAdd_zero_right (f 0)))
  | succ m ih =>
    simp only [sumRange]
    exact qEq_trans (qEq_add_congr ih (qEq_refl (f (m + 1)))) (qAdd_assoc (f 0) _ (f (m + 1)))

theorem sumRange_rev (n : Nat) (f : Nat → Q) :
    qEq (sumRange n (fun k => f (n - 1 - k))) (sumRange n f) := by
  induction n with
  | zero => exact qEq_refl qZero
  | succ m ih =>
    have hhead := sumRange_succ_head m (fun k => f (m - k))
    have htail : qEq (sumRange m (fun k => f (m - (k + 1)))) (sumRange m f) := by
      have hc : qEq (sumRange m (fun k => f (m - (k + 1)))) (sumRange m (fun k => f (m - 1 - k))) :=
        sumRange_congr m _ _ (fun k _ => by
          have : m - (k + 1) = m - 1 - k := by omega
          rw [this]; exact qEq_refl _)
      exact qEq_trans hc ih
    have hstep : qEq (sumRange (m + 1) (fun k => f (m + 1 - 1 - k))) (sumRange (m + 1) (fun k => f (m - k))) :=
      sumRange_congr (m + 1) _ _ (fun k _ => by
        have : m + 1 - 1 - k = m - k := by omega
        rw [this]; exact qEq_refl _)
    have h0 : m - 0 = m := Nat.sub_zero m
    simp only [sumRange]
    refine qEq_trans hstep (qEq_trans hhead ?_)
    rw [h0]
    exact qEq_trans (qEq_add_congr (qEq_refl (f m)) htail) (qAdd_comm (f m) (sumRange m f))

theorem sumRange_nonneg (n : Nat) (f : Nat → Q) (h : ∀ k, k < n → qLe qZero (f k)) :
    qLe qZero (sumRange n f) := by
  induction n with
  | zero => exact qLe_refl qZero
  | succ m ih =>
    simp only [sumRange]
    exact qAdd_nonneg (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h m (Nat.lt_succ_self m))

theorem sumRange_ge_first (n : Nat) (hn : 0 < n) (f : Nat → Q)
    (h : ∀ k, 0 < k → k < n → qLe qZero (f k)) :
    qLe (f 0) (sumRange n f) := by
  cases n with
  | zero => omega
  | succ m =>
    have hhead := sumRange_succ_head m f
    have htail : qLe qZero (sumRange m (fun k => f (k + 1))) :=
      sumRange_nonneg m (fun k => f (k + 1)) (fun k hk => h (k + 1) (Nat.succ_pos k) (Nat.succ_lt_succ hk))
    have hle : qLe (qAdd (f 0) qZero) (qAdd (f 0) (sumRange m (fun k => f (k + 1)))) :=
      qAdd_le_add (qLe_refl (f 0)) htail
    exact qLe_of_eq_of_le (qEq_symm (qAdd_zero_right (f 0))) (qLe_of_le_of_eq hle (qEq_symm hhead))

/-- Real/imaginary projections of `qcSumRange`. -/
theorem qcSumRange_re (n : Nat) (f : Nat → QComplex) :
    qEq (qcSumRange n f).re (sumRange n (fun k => (f k).re)) := by
  induction n with
  | zero => exact qEq_refl qZero
  | succ m ih => simp only [qcSumRange, sumRange, qcAdd]; exact qEq_add_congr ih (qEq_refl _)

theorem qcSumRange_im (n : Nat) (f : Nat → QComplex) :
    qEq (qcSumRange n f).im (sumRange n (fun k => (f k).im)) := by
  induction n with
  | zero => exact qEq_refl qZero
  | succ m ih => simp only [qcSumRange, sumRange, qcAdd]; exact qEq_add_congr ih (qEq_refl _)

theorem qcSumRange_congr (n : Nat) (f g : Nat → QComplex) (h : ∀ k, k < n → qcEq (f k) (g k)) :
    qcEq (qcSumRange n f) (qcSumRange n g) := by
  induction n with
  | zero => exact qcEq_refl qcZero
  | succ m ih =>
    simp only [qcSumRange]
    exact qcEq_add_congr (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h m (Nat.lt_succ_self m))

theorem qcSumRange_mul_left (n : Nat) (z : QComplex) (f : Nat → QComplex) :
    qcEq (qcSumRange n (fun k => qcMul z (f k))) (qcMul z (qcSumRange n f)) := by
  induction n with
  | zero => exact qcEq_symm (qcMul_zero_right z)
  | succ m ih =>
    simp only [qcSumRange]
    exact qcEq_trans (qcEq_add_congr ih (qcEq_refl _)) (qcEq_symm (qcMul_add z _ _))

/-- Key complex real-part Gram identity:
    `|(∑_{i=0}^{n-1} u_i w_i)|^2 = ∑_i ∑_j u_i u_j Re(w_i * conj(w_j))`! -/
theorem qcNormSq_sumRange_scale (n : Nat) (u : Nat → Q) (v : Nat → QComplex) :
    qEq (qcNormSq (qcSumRange n (fun i => qcScale (u i) (v i))))
        (sumRange n (fun i => sumRange n (fun j =>
          qMul (qMul (u i) (u j)) (qcMul (v i) (qcConj (v j))).re))) := by
  let S := qcSumRange n (fun i => qcScale (u i) (v i))
  have hre : qEq S.re (sumRange n (fun i => qMul (u i) (v i).re)) := qcSumRange_re n _
  have him : qEq S.im (sumRange n (fun i => qMul (u i) (v i).im)) := qcSumRange_im n _
  -- Expand S.re * S.re = ∑_i ∑_j (u_i v_i.re) * (u_j v_j.re)
  have hre2 : qEq (qSq S.re)
      (sumRange n (fun i => sumRange n (fun j => qMul (qMul (u i) (u j)) (qMul (v i).re (v j).re)))) := by
    have h1 := qEq_mul_congr hre hre
    refine qEq_trans h1 ?_
    have h2 := qEq_symm (sumRange_mul_right n (fun i => qMul (u i) (v i).re) (sumRange n (fun j => qMul (u j) (v j).re)))
    refine qEq_trans h2 ?_
    refine sumRange_congr n _ _ (fun i _ => ?_)
    have h3 := qEq_symm (sumRange_mul_left n (qMul (u i) (v i).re) (fun j => qMul (u j) (v j).re))
    refine qEq_trans h3 (sumRange_congr n _ _ (fun j _ => ?_))
    have e1 := qMul_assoc (u i) (v i).re (qMul (u j) (v j).re)
    have e2 := qEq_mul_congr (qEq_refl (u i)) (qEq_symm (qMul_assoc (v i).re (u j) (v j).re))
    have e3 := qEq_mul_congr (qEq_refl (u i)) (qEq_mul_congr (qMul_comm (v i).re (u j)) (qEq_refl (v j).re))
    have e4 := qEq_mul_congr (qEq_refl (u i)) (qMul_assoc (u j) (v i).re (v j).re)
    have e5 := qEq_symm (qMul_assoc (u i) (u j) (qMul (v i).re (v j).re))
    exact qEq_trans e1 (qEq_trans e2 (qEq_trans e3 (qEq_trans e4 e5)))
  have him2 : qEq (qSq S.im)
      (sumRange n (fun i => sumRange n (fun j => qMul (qMul (u i) (u j)) (qMul (v i).im (v j).im)))) := by
    have h1 := qEq_mul_congr him him
    refine qEq_trans h1 ?_
    have h2 := qEq_symm (sumRange_mul_right n (fun i => qMul (u i) (v i).im) (sumRange n (fun j => qMul (u j) (v j).im)))
    refine qEq_trans h2 ?_
    refine sumRange_congr n _ _ (fun i _ => ?_)
    have h3 := qEq_symm (sumRange_mul_left n (qMul (u i) (v i).im) (fun j => qMul (u j) (v j).im))
    refine qEq_trans h3 (sumRange_congr n _ _ (fun j _ => ?_))
    have e1 := qMul_assoc (u i) (v i).im (qMul (u j) (v j).im)
    have e2 := qEq_mul_congr (qEq_refl (u i)) (qEq_symm (qMul_assoc (v i).im (u j) (v j).im))
    have e3 := qEq_mul_congr (qEq_refl (u i)) (qEq_mul_congr (qMul_comm (v i).im (u j)) (qEq_refl (v j).im))
    have e4 := qEq_mul_congr (qEq_refl (u i)) (qMul_assoc (u j) (v i).im (v j).im)
    have e5 := qEq_symm (qMul_assoc (u i) (u j) (qMul (v i).im (v j).im))
    exact qEq_trans e1 (qEq_trans e2 (qEq_trans e3 (qEq_trans e4 e5)))
  have hsum := qEq_trans (qEq_add_congr hre2 him2) (qEq_symm (sumRange_add n _ _))
  refine qEq_trans hsum (sumRange_congr n _ _ (fun i _ => ?_))
  refine qEq_trans (qEq_symm (sumRange_add n _ _)) (sumRange_congr n _ _ (fun j _ => ?_))
  refine qEq_trans (qEq_symm (qMul_add (qMul (u i) (u j)) _ _)) (qEq_mul_congr (qEq_refl _) ?_)
  -- v_i.re * v_j.re + v_i.im * v_j.im = (v_i * conj(v_j)).re
  unfold qcMul qcConj qSub qAdd qNeg qMul qEq
  dsimp only
  rw [Int.mul_neg, Int.neg_neg]

/-- Power-sum polynomial evaluation `∑_{k=0}^d c_k w^k`. -/
def qcPolyEvalPow (c : Nat → Q) (d : Nat) (w : QComplex) : QComplex :=
  qcSumRange (d + 1) (fun k => qcScale (c k) (qcPow w k))

theorem qcPolyEval_eq_sumRange (p : RatPoly) (d : Nat) (hlen : p.length ≤ d + 1) (w : QComplex) :
    qcEq (qcPolyEval p w) (qcPolyEvalPow (polyCoeff p) d w) := by
  induction p generalizing d with
  | nil =>
    unfold qcPolyEval qcPolyEvalPow
    have hzero : qcEq (qcSumRange (d + 1) (fun k => qcScale (polyCoeff [] k) (qcPow w k))) qcZero := by
      have : ∀ n, qcEq (qcSumRange n (fun k => qcScale qZero (qcPow w k))) qcZero := by
        intro n
        induction n with
        | zero => exact qcEq_refl qcZero
        | succ m ih =>
          simp only [qcSumRange]
          have h0 : qcEq (qcScale qZero (qcPow w m)) qcZero := ⟨qMul_zero_left _, qMul_zero_left _⟩
          exact qcEq_trans (qcEq_add_congr ih h0) (qcAdd_zero_right qcZero)
      exact this (d + 1)
    exact qcEq_symm hzero
  | cons a ps ih =>
    cases d with
    | zero =>
      cases ps with
      | nil =>
        simp only [qcPolyEval, qcPolyEvalPow, qcSumRange, polyCoeff, qcPow]
        have h1 := qcEq_trans (qcEq_add_congr (qcEq_refl _) (qcMul_zero_right w)) (qcAdd_zero_right (qcOfQ a))
        have h2 : qcEq (qcScale a qcOne) (qcOfQ a) := ⟨qMul_one_right a, qMul_zero_right a⟩
        exact qcEq_trans h1 (qcEq_symm (qcEq_trans (qcAdd_zero_left _) h2))
      | cons _ _ =>
        simp only [List.length] at hlen
        omega
    | succ d' =>
      simp only [List.length] at hlen
      have hih := ih d' (by omega)
      simp only [qcPolyEval, qcPolyEvalPow]
      -- Peel k = 0 from qcSumRange (d' + 2)
      have hpeel : ∀ n (f : Nat → QComplex),
          qcEq (qcSumRange (n + 1) f) (qcAdd (f 0) (qcSumRange n (fun k => f (k + 1)))) := by
        intro n f
        induction n with
        | zero =>
          simp only [qcSumRange]
          exact qcEq_trans (qcAdd_zero_left (f 0)) (qcEq_symm (qcAdd_zero_right (f 0)))
        | succ m ihm =>
          simp only [qcSumRange]
          exact qcEq_trans (qcEq_add_congr ihm (qcEq_refl _)) (qcAdd_assoc (f 0) _ _)
      have hp := hpeel (d' + 1) (fun k => qcScale (polyCoeff (a :: ps) k) (qcPow w k))
      have h0 : qcEq (qcOfQ a) (qcScale (polyCoeff (a :: ps) 0) (qcPow w 0)) := by
        simp only [polyCoeff, qcPow]
        exact ⟨qEq_symm (qMul_one_right a), qEq_symm (qMul_zero_right a)⟩
      have htail : qcEq (qcMul w (qcPolyEval ps w))
                        (qcSumRange (d' + 1) (fun k => qcScale (polyCoeff (a :: ps) (k + 1)) (qcPow w (k + 1)))) := by
        have h1 := qcEq_mul_congr (qcEq_refl w) hih
        unfold qcPolyEvalPow at h1
        have h2 := qcEq_symm (qcSumRange_mul_left (d' + 1) w (fun k => qcScale (polyCoeff ps k) (qcPow w k)))
        refine qcEq_trans h1 (qcEq_trans h2 (qcSumRange_congr (d' + 1) _ _ (fun k _ => ?_)))
        simp only [polyCoeff, qcPow]
        have s1 := qcEq_mul_congr (qcEq_refl w) (qcEq_symm (qcOfQ_mul (polyCoeff ps k) (qcPow w k)))
        have s2 := qcEq_symm (qcMul_assoc w (qcOfQ (polyCoeff ps k)) (qcPow w k))
        have s3 := qcEq_mul_congr (qcMul_comm w (qcOfQ (polyCoeff ps k))) (qcEq_refl (qcPow w k))
        have s4 := qcMul_assoc (qcOfQ (polyCoeff ps k)) w (qcPow w k)
        have s5 := qcOfQ_mul (polyCoeff ps k) (qcMul w (qcPow w k))
        exact qcEq_trans s1 (qcEq_trans s2 (qcEq_trans s3 (qcEq_trans s4 s5)))
      exact qcEq_trans (qcEq_add_congr h0 htail) (qcEq_symm hp)

/-- Exact `d × d` Schur-Cohn-Bezoutian matrix entry `H_Q[i, j]`. -/
def bezoutianEntry (c : Nat → Q) (d i j : Nat) : Q :=
  sumRange (Nat.min i j + 1) (fun k =>
    qSub (qMul (c (i - k)) (c (j - k))) (qMul (c (d - i + k)) (c (d - j + k))))

theorem bezoutianEntry_symm (c : Nat → Q) (d i j : Nat) :
    qEq (bezoutianEntry c d i j) (bezoutianEntry c d j i) := by
  unfold bezoutianEntry
  have hmc : Nat.min i j = Nat.min j i := by
    simp only [Nat.min_def]; split <;> split <;> omega
  rw [hmc]
  exact sumRange_congr (Nat.min j i + 1) _ _ (fun k _ =>
    qEq_sub_congr (qMul_comm _ _) (qMul_comm _ _))

theorem bezoutianEntry_zero_left (c : Nat → Q) (d j : Nat) :
    qEq (bezoutianEntry c d 0 j) (qSub (qMul (c 0) (c j)) (qMul (c d) (c (d - j)))) := by
  unfold bezoutianEntry
  have hmin : Nat.min 0 j = 0 := Nat.zero_min j
  rw [hmin]
  simp only [sumRange, Nat.sub_zero, Nat.add_zero]
  exact qAdd_zero_left _

theorem bezoutianEntry_zero_right (c : Nat → Q) (d i : Nat) :
    qEq (bezoutianEntry c d i 0) (qSub (qMul (c i) (c 0)) (qMul (c (d - i)) (c d))) := by
  have h1 := bezoutianEntry_symm c d i 0
  have h2 := bezoutianEntry_zero_left c d i
  exact qEq_trans h1 (qEq_trans h2 (qEq_sub_congr (qMul_comm _ _) (qMul_comm _ _)))

theorem bezoutianEntry_succ_succ (c : Nat → Q) (d i j : Nat) (hi : i + 1 < d) (hj : j + 1 < d) :
    qEq (qSub (bezoutianEntry c d (i + 1) (j + 1)) (bezoutianEntry c d i j))
        (qSub (qMul (c (i + 1)) (c (j + 1))) (qMul (c (d - (i + 1))) (c (d - (j + 1))))) := by
  unfold bezoutianEntry
  have hmin : Nat.min (i + 1) (j + 1) = Nat.min i j + 1 := Nat.succ_min_succ i j
  rw [hmin]
  have hhead := sumRange_succ_head (Nat.min i j + 1) (fun k =>
    qSub (qMul (c (i + 1 - k)) (c (j + 1 - k))) (qMul (c (d - (i + 1) + k)) (c (d - (j + 1) + k))))
  have htail : qEq (sumRange (Nat.min i j + 1) (fun k =>
      qSub (qMul (c (i + 1 - (k + 1))) (c (j + 1 - (k + 1))))
           (qMul (c (d - (i + 1) + (k + 1))) (c (d - (j + 1) + (k + 1))))))
      (sumRange (Nat.min i j + 1) (fun k =>
      qSub (qMul (c (i - k)) (c (j - k))) (qMul (c (d - i + k)) (c (d - j + k))))) := by
    refine sumRange_congr _ _ _ (fun k _ => ?_)
    have e1 : i + 1 - (k + 1) = i - k := by omega
    have e2 : j + 1 - (k + 1) = j - k := by omega
    have e3 : d - (i + 1) + (k + 1) = d - i + k := by omega
    have e4 : d - (j + 1) + (k + 1) = d - j + k := by omega
    rw [e1, e2, e3, e4]
    exact qEq_refl _
  let t0 := qSub (qMul (c (i + 1)) (c (j + 1))) (qMul (c (d - (i + 1))) (c (d - (j + 1))))
  let S := sumRange (Nat.min i j + 1) (fun k =>
      qSub (qMul (c (i - k)) (c (j - k))) (qMul (c (d - i + k)) (c (d - j + k))))
  have h0eq : qEq (qSub (qMul (c (i + 1 - 0)) (c (j + 1 - 0)))
                        (qMul (c (d - (i + 1) + 0)) (c (d - (j + 1) + 0)))) t0 := by
    simp only [Nat.sub_zero, Nat.add_zero]
    exact qEq_refl t0
  have hcomb : qEq (sumRange (Nat.min i j + 1 + 1) (fun k =>
      qSub (qMul (c (i + 1 - k)) (c (j + 1 - k))) (qMul (c (d - (i + 1) + k)) (c (d - (j + 1) + k)))))
      (qAdd t0 S) :=
    qEq_trans hhead (qEq_add_congr h0eq htail)
  have hsub := qEq_sub_congr hcomb (qEq_refl S)
  refine qEq_trans hsub ?_
  unfold qSub
  exact qEq_trans (qAdd_assoc t0 S (qNeg S))
    (qEq_trans (qEq_add_congr (qEq_refl t0) (qAdd_neg_self S)) (qAdd_zero_right t0))

theorem bezoutianEntry_boundary_right (c : Nat → Q) (d j : Nat) (hj : j < d) :
    qEq (qNeg (bezoutianEntry c d (d - 1) j))
        (qSub (qMul (c d) (c (j + 1))) (qMul (c 0) (c (d - (j + 1))))) := by
  unfold bezoutianEntry
  have hmin : Nat.min (d - 1) j = j := Nat.min_eq_right (by omega)
  rw [hmin]
  -- Define f(m) = c(d - 1 - j + m) * c(m)
  let f : Nat → Q := fun m => qMul (c (d - 1 - j + m)) (c m)
  have hsplit := sumRange_sub (j + 1)
    (fun k => qMul (c (d - 1 - k)) (c (j - k)))
    (fun k => qMul (c (d - (d - 1) + k)) (c (d - j + k)))
  have h1 : qEq (sumRange (j + 1) (fun k => qMul (c (d - 1 - k)) (c (j - k))))
                (sumRange (j + 1) f) := by
    have hc : qEq (sumRange (j + 1) (fun k => qMul (c (d - 1 - k)) (c (j - k))))
                  (sumRange (j + 1) (fun k => f (j + 1 - 1 - k))) :=
      sumRange_congr (j + 1) _ _ (fun k hk => by
        dsimp only [f]
        have e1 : j + 1 - 1 - k = j - k := by omega
        have e2 : d - 1 - j + (j - k) = d - 1 - k := by omega
        rw [e1, e2]; exact qEq_refl _)
    exact qEq_trans hc (sumRange_rev (j + 1) f)
  have h2 : qEq (sumRange (j + 1) (fun k => qMul (c (d - (d - 1) + k)) (c (d - j + k))))
                (sumRange (j + 1) (fun k => f (k + 1))) :=
    sumRange_congr (j + 1) _ _ (fun k _ => by
      dsimp only [f]
      have e1 : d - (d - 1) + k = k + 1 := by omega
      have e2 : d - 1 - j + (k + 1) = d - j + k := by omega
      rw [e1, e2]
      exact qMul_comm _ _)
  -- Telescoping: sumRange (j+1) f - sumRange (j+1) (fun k => f (k+1)) = f 0 - f (j+1)
  have htele : qEq (qSub (sumRange (j + 1) f) (sumRange (j + 1) (fun k => f (k + 1))))
                   (qSub (f 0) (f (j + 1))) := by
    have ha := sumRange_succ_head j f
    have hb : sumRange (j + 1) (fun k => f (k + 1)) =
              qAdd (sumRange j (fun k => f (k + 1))) (f (j + 1)) := rfl
    rw [hb]
    let M := sumRange j (fun k => f (k + 1))
    refine qEq_trans (qEq_sub_congr ha (qEq_refl _)) ?_
    unfold qSub
    have hn := qEq_add_congr (qEq_refl (qAdd (f 0) M)) (qNeg_add M (f (j + 1)))
    refine qEq_trans hn ?_
    have e1 := qAdd_assoc (f 0) M (qAdd (qNeg M) (qNeg (f (j + 1))))
    have e2 := qEq_add_congr (qEq_refl (f 0)) (qEq_symm (qAdd_assoc M (qNeg M) (qNeg (f (j + 1)))))
    have e3 := qEq_add_congr (qEq_refl (f 0)) (qEq_add_congr (qAdd_neg_self M) (qEq_refl (qNeg (f (j + 1)))))
    have e4 := qEq_add_congr (qEq_refl (f 0)) (qAdd_zero_left (qNeg (f (j + 1))))
    exact qEq_trans e1 (qEq_trans e2 (qEq_trans e3 e4))
  have hbez := qEq_trans hsplit (qEq_trans (qEq_sub_congr h1 h2) htele)
  have hneg := qEq_trans (qEq_neg_congr hbez) (qNeg_sub (f 0) (f (j + 1)))
  refine qEq_trans hneg ?_
  dsimp only [f]
  have e1 : d - 1 - j + (j + 1) = d := by omega
  have e2 : d - 1 - j + 0 = d - (j + 1) := by omega
  rw [e1, e2]
  exact qEq_sub_congr (qEq_refl _) (qMul_comm _ _)

theorem bezoutianEntry_boundary_left (c : Nat → Q) (d i : Nat) (hi : i < d) :
    qEq (qNeg (bezoutianEntry c d i (d - 1)))
        (qSub (qMul (c (i + 1)) (c d)) (qMul (c (d - (i + 1))) (c 0))) := by
  have h1 := qEq_neg_congr (bezoutianEntry_symm c d i (d - 1))
  have h2 := bezoutianEntry_boundary_right c d i hi
  exact qEq_trans h1 (qEq_trans h2 (qEq_sub_congr (qMul_comm _ _) (qMul_comm _ _)))

/-- Exact identity: `|w|^2 * Re(w^i conj(w)^j) = Re(w^{i+1} conj(w)^{j+1})`. -/
theorem qc_pow_conj_shift (w : QComplex) (i j : Nat) :
    qEq (qMul (qcNormSq w) (qcMul (qcPow w i) (qcConj (qcPow w j))).re)
        (qcMul (qcPow w (i + 1)) (qcConj (qcPow w (j + 1)))).re := by
  have hconj_mul : ∀ a b : QComplex, qcEq (qcConj (qcMul a b)) (qcMul (qcConj a) (qcConj b)) := by
    intro a b
    constructor
    · unfold qcConj qcMul qSub qAdd qNeg qMul qEq; dsimp only
      rw [Int.neg_mul_neg]
    · unfold qcConj qcMul qAdd qNeg qMul qEq; dsimp only
      rw [Int.neg_add, Int.mul_neg, Int.neg_mul, Int.neg_mul, Int.neg_mul]
  have hw_conj : qcEq (qcMul w (qcConj w)) (qcOfQ (qcNormSq w)) := by
    constructor
    · unfold qcMul qcConj qcOfQ qcNormSq qSub qAdd qNeg qSq qMul qEq; dsimp only
      rw [Int.mul_neg, Int.neg_neg]
    · unfold qcMul qcConj qcOfQ qAdd qNeg qMul qZero qOfInt qEq; dsimp only
      rw [Int.mul_neg, Int.mul_comm w.im.num w.re.num, Int.mul_comm w.im.den w.re.den,
          Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  have h1 : qcEq (qcMul (qcPow w (i + 1)) (qcConj (qcPow w (j + 1))))
                 (qcMul (qcOfQ (qcNormSq w)) (qcMul (qcPow w i) (qcConj (qcPow w j)))) := by
    simp only [qcPow]
    have c1 := qcEq_mul_congr (qcEq_refl (qcMul w (qcPow w i))) (hconj_mul w (qcPow w j))
    have c2 := qcMul_assoc w (qcPow w i) (qcMul (qcConj w) (qcConj (qcPow w j)))
    have c3 := qcEq_mul_congr (qcEq_refl w) (qcEq_symm (qcMul_assoc (qcPow w i) (qcConj w) (qcConj (qcPow w j))))
    have c4 := qcEq_mul_congr (qcEq_refl w) (qcEq_mul_congr (qcMul_comm (qcPow w i) (qcConj w)) (qcEq_refl (qcConj (qcPow w j))))
    have c5 := qcEq_mul_congr (qcEq_refl w) (qcMul_assoc (qcConj w) (qcPow w i) (qcConj (qcPow w j)))
    have c6 := qcEq_symm (qcMul_assoc w (qcConj w) (qcMul (qcPow w i) (qcConj (qcPow w j))))
    have c7 := qcEq_mul_congr hw_conj (qcEq_refl (qcMul (qcPow w i) (qcConj (qcPow w j))))
    exact qcEq_trans c1 (qcEq_trans c2 (qcEq_trans c3 (qcEq_trans c4 (qcEq_trans c5 (qcEq_trans c6 c7)))))
  have h2 := qcEq_trans h1 (qcOfQ_mul (qcNormSq w) (qcMul (qcPow w i) (qcConj (qcPow w j))))
  exact qEq_symm h2.1

/-- 2D Telescoping Grid Identity:
    For any `d ≥ 1` and `H`, `(1 - |w|^2) ∑_{i,j<d} H(i,j) g(i,j)` equals the `(d+1)×(d+1)`
    difference sum whose entries match `c_i c_j - c_{d-i} c_{d-j}`! -/
theorem schur_cohn_bezoutian_identity (c : Nat → Q) (d : Nat) (hd : 0 < d) (w : QComplex) :
    qEq (qSub (qcNormSq (qcPolyEvalPow c d w)) (qcNormSq (qcPolyEvalPow (fun k => c (d - k)) d w)))
        (qMul (qSub qOne (qcNormSq w))
          (sumRange d (fun i => sumRange d (fun j =>
            qMul (bezoutianEntry c d i j) (qcMul (qcPow w i) (qcConj (qcPow w j))).re)))) := by
  let g : Nat → Nat → Q := fun i j => (qcMul (qcPow w i) (qcConj (qcPow w j))).re
  let K : Nat → Nat → Q := fun i j => qSub (qMul (c i) (c j)) (qMul (c (d - i)) (c (d - j)))
  let H : Nat → Nat → Q := fun i j => bezoutianEntry c d i j
  -- Step 1: Express LHS = ∑_{i=0}^d ∑_{j=0}^d K(i, j) * g(i, j)
  have hLHS : qEq (qSub (qcNormSq (qcPolyEvalPow c d w)) (qcNormSq (qcPolyEvalPow (fun k => c (d - k)) d w)))
                  (sumRange (d + 1) (fun i => sumRange (d + 1) (fun j => qMul (K i j) (g i j)))) := by
    have ha := qcNormSq_sumRange_scale (d + 1) c (qcPow w)
    have hb := qcNormSq_sumRange_scale (d + 1) (fun k => c (d - k)) (qcPow w)
    refine qEq_trans (qEq_sub_congr ha hb) ?_
    refine qEq_trans (qEq_symm (sumRange_sub (d + 1) _ _)) (sumRange_congr (d + 1) _ _ (fun i _ => ?_))
    refine qEq_trans (qEq_symm (sumRange_sub (d + 1) _ _)) (sumRange_congr (d + 1) _ _ (fun j _ => ?_))
    exact qEq_symm (qSub_mul (qMul (c i) (c j)) (qMul (c (d - i)) (c (d - j))) (g i j))
  -- Step 2: Expand RHS = ∑_{i<d} ∑_{j<d} H(i,j) g(i,j) - ∑_{i<d} ∑_{j<d} H(i,j) g(i+1,j+1)
  have hRHS : qEq (qMul (qSub qOne (qcNormSq w)) (sumRange d (fun i => sumRange d (fun j => qMul (H i j) (g i j)))))
                  (qSub (sumRange d (fun i => sumRange d (fun j => qMul (H i j) (g i j))))
                        (sumRange d (fun i => sumRange d (fun j => qMul (H i j) (g (i + 1) (j + 1)))))) := by
    have h1 := qSub_mul qOne (qcNormSq w) (sumRange d (fun i => sumRange d (fun j => qMul (H i j) (g i j))))
    have h2 := qMul_one_left (sumRange d (fun i => sumRange d (fun j => qMul (H i j) (g i j))))
    have h3 : qEq (qMul (qcNormSq w) (sumRange d (fun i => sumRange d (fun j => qMul (H i j) (g i j)))))
                  (sumRange d (fun i => sumRange d (fun j => qMul (H i j) (g (i + 1) (j + 1))))) := by
      refine qEq_trans (qEq_symm (sumRange_mul_left d (qcNormSq w) _)) (sumRange_congr d _ _ (fun i _ => ?_))
      refine qEq_trans (qEq_symm (sumRange_mul_left d (qcNormSq w) _)) (sumRange_congr d _ _ (fun j _ => ?_))
      have c1 := qEq_symm (qMul_assoc (qcNormSq w) (H i j) (g i j))
      have c2 := qEq_mul_congr (qMul_comm (qcNormSq w) (H i j)) (qEq_refl (g i j))
      have c3 := qMul_assoc (H i j) (qcNormSq w) (g i j)
      have c4 := qEq_mul_congr (qEq_refl (H i j)) (qc_pow_conj_shift w i j)
      exact qEq_trans c1 (qEq_trans c2 (qEq_trans c3 c4))
    exact qEq_trans h1 (qEq_sub_congr h2 h3)
  -- Step 3: Split ∑_{i=0}^d ∑_{j=0}^d K(i,j) g(i,j) into 4 blocks matching RHS!
  -- Extend H_ext(i, j) := if i < d ∧ j < d then H i j else 0,
  -- and notice K(i, j) = H_ext(i, j) - H_ext_prev(i, j) for ALL 0 ≤ i, j ≤ d!
  let Hext : Nat → Nat → Q := fun i j => if i < d ∧ j < d then H i j else qZero
  let Hprev : Nat → Nat → Q := fun i j => if 0 < i ∧ 0 < j then H (i - 1) (j - 1) else qZero
  have hpoint : ∀ i j, i ≤ d → j ≤ d → qEq (K i j) (qSub (Hext i j) (Hprev i j)) := by
    intro i j hi hj
    cases i with
    | zero =>
      cases j with
      | zero =>
        simp only [Hext, Hprev, hd, and_self, ↓reduceIte, Nat.lt_irrefl]
        have h0 := bezoutianEntry_zero_left c d 0
        have hsub0 : qEq (qSub (H 0 0) qZero) (H 0 0) := by
          unfold qSub qEq qAdd qNeg qZero qOfInt; dsimp only; simp
        have hsubd : d - 0 = d := Nat.sub_zero d
        refine qEq_trans ?_ (qEq_symm hsub0)
        refine qEq_trans ?_ (qEq_symm h0)
        dsimp only [K]; rw [hsubd]; exact qEq_refl _
      | succ j' =>
        by_cases hjlt : j' + 1 < d
        · simp only [Hext, Hprev, hd, hjlt, and_self, ↓reduceIte, Nat.lt_irrefl, false_and]
          have h0 := bezoutianEntry_zero_left c d (j' + 1)
          have hsub0 : qEq (qSub (H 0 (j' + 1)) qZero) (H 0 (j' + 1)) := by
            unfold qSub qEq qAdd qNeg qZero qOfInt; dsimp only; simp
          have hsubd : d - 0 = d := Nat.sub_zero d
          refine qEq_trans ?_ (qEq_symm hsub0)
          refine qEq_trans ?_ (qEq_symm h0)
          dsimp only [K]; rw [hsubd]; exact qEq_refl _
        · have hjd : j' + 1 = d := by omega
          have hjnot : ¬ (j' + 1 < d) := by omega
          simp only [Hext, Hprev, hjnot, and_false, ↓reduceIte]
          -- K(0, d) = c_0 c_d - c_d c_0 = 0!
          dsimp only [K]
          rw [hjd]
          have hsubd : d - 0 = d := Nat.sub_zero d
          have hsubdd : d - d = 0 := Nat.sub_self d
          rw [hsubd, hsubdd]
          have h0 : qEq (qSub (qMul (c 0) (c d)) (qMul (c d) (c 0))) qZero :=
            qEq_trans (qEq_sub_congr (qEq_refl _) (qMul_comm (c d) (c 0))) (qSub_self _)
          have hzsub : qEq qZero (qSub qZero qZero) := by decide
          exact qEq_trans h0 hzsub
    | succ i' =>
      cases j with
      | zero =>
        by_cases hilt : i' + 1 < d
        · simp only [Hext, Hprev, hd, hilt, and_self, ↓reduceIte, Nat.lt_irrefl, and_false]
          have h0 := bezoutianEntry_zero_right c d (i' + 1)
          have hsub0 : qEq (qSub (H (i' + 1) 0) qZero) (H (i' + 1) 0) := by
            unfold qSub qEq qAdd qNeg qZero qOfInt; dsimp only; simp
          have hsubd : d - 0 = d := Nat.sub_zero d
          refine qEq_trans ?_ (qEq_symm hsub0)
          refine qEq_trans ?_ (qEq_symm h0)
          dsimp only [K]; rw [hsubd]; exact qEq_refl _
        · have hid : i' + 1 = d := by omega
          have hinot : ¬ (i' + 1 < d) := by omega
          simp only [Hext, Hprev, hinot, false_and, and_false, Nat.lt_irrefl, ↓reduceIte]
          dsimp only [K]
          rw [hid]
          have hsubd : d - 0 = d := Nat.sub_zero d
          have hsubdd : d - d = 0 := Nat.sub_self d
          rw [hsubd, hsubdd]
          have h0 : qEq (qSub (qMul (c d) (c 0)) (qMul (c 0) (c d))) qZero :=
            qEq_trans (qEq_sub_congr (qEq_refl _) (qMul_comm (c 0) (c d))) (qSub_self _)
          have hzsub : qEq qZero (qSub qZero qZero) := by decide
          exact qEq_trans h0 hzsub
      | succ j' =>
        have hi0 : 0 < i' + 1 := Nat.succ_pos i'
        have hj0 : 0 < j' + 1 := Nat.succ_pos j'
        by_cases hilt : i' + 1 < d
        · by_cases hjlt : j' + 1 < d
          · simp only [Hext, Hprev, hilt, hjlt, hi0, hj0, and_self, ↓reduceIte, Nat.add_sub_cancel]
            exact qEq_symm (bezoutianEntry_succ_succ c d i' j' hilt hjlt)
          · have hjd : j' + 1 = d := by omega
            have hj'eq : j' = d - 1 := by omega
            have hjnot : ¬ (j' + 1 < d) := by omega
            simp only [Hext, Hprev, hjnot, and_false, hi0, hj0, and_self, ↓reduceIte, Nat.add_sub_cancel]
            have h0 : qEq (qSub qZero (H i' j')) (qNeg (H i' j')) := qAdd_zero_left _
            refine qEq_trans ?_ (qEq_symm h0)
            have hb : qEq (qNeg (H i' j')) (qSub (qMul (c (i' + 1)) (c d)) (qMul (c (d - (i' + 1))) (c 0))) := by
              rw [hj'eq]; exact bezoutianEntry_boundary_left c d i' (by omega)
            refine qEq_trans ?_ (qEq_symm hb)
            dsimp only [K]
            rw [hjd, Nat.sub_self d]
            exact qEq_refl _
        · have hid : i' + 1 = d := by omega
          have hi'eq : i' = d - 1 := by omega
          have hinot : ¬ (i' + 1 < d) := by omega
          simp only [Hext, Hprev, hinot, false_and, hi0, hj0, and_self, ↓reduceIte, Nat.add_sub_cancel]
          have h0 : qEq (qSub qZero (H i' j')) (qNeg (H i' j')) := qAdd_zero_left _
          refine qEq_trans ?_ (qEq_symm h0)
          have hb : qEq (qNeg (H i' j')) (qSub (qMul (c d) (c (j' + 1))) (qMul (c 0) (c (d - (j' + 1))))) := by
            rw [hi'eq]; exact bezoutianEntry_boundary_right c d j' (by omega)
          refine qEq_trans ?_ (qEq_symm hb)
          dsimp only [K]
          rw [hid, Nat.sub_self d]
          exact qEq_refl _
  -- Step 4: Sum Hext and Hprev over 0..d and match RHS!
  have hsum_K : qEq (sumRange (d + 1) (fun i => sumRange (d + 1) (fun j => qMul (K i j) (g i j))))
                    (qSub (sumRange (d + 1) (fun i => sumRange (d + 1) (fun j => qMul (Hext i j) (g i j))))
                          (sumRange (d + 1) (fun i => sumRange (d + 1) (fun j => qMul (Hprev i j) (g i j))))) := by
    refine qEq_trans ?_ (sumRange_sub (d + 1) _ _)
    refine sumRange_congr (d + 1) _ _ (fun i hi => ?_)
    refine qEq_trans ?_ (sumRange_sub (d + 1) _ _)
    refine sumRange_congr (d + 1) _ _ (fun j hj => ?_)
    exact qEq_trans (qEq_mul_congr (hpoint i j (Nat.lt_succ_iff.mp hi) (Nat.lt_succ_iff.mp hj)) (qEq_refl _))
      (qSub_mul _ _ _)
  have hsum_Hext : qEq (sumRange (d + 1) (fun i => sumRange (d + 1) (fun j => qMul (Hext i j) (g i j))))
                       (sumRange d (fun i => sumRange d (fun j => qMul (H i j) (g i j)))) := by
    change qEq (qAdd (sumRange d (fun i => sumRange (d + 1) (fun j => qMul (Hext i j) (g i j))))
                     (sumRange (d + 1) (fun j => qMul (Hext d j) (g d j))))
               (sumRange d (fun i => sumRange d (fun j => qMul (H i j) (g i j))))
    have hrow_last : qEq (sumRange (d + 1) (fun j => qMul (Hext d j) (g d j))) qZero := by
      refine qEq_trans (sumRange_congr (d + 1) _ _ (fun j _ => ?_)) (sumRange_zero (d + 1))
      simp only [Hext, Nat.lt_irrefl, false_and, ↓reduceIte]
      exact qMul_zero_left _
    refine qEq_trans (qEq_add_congr ?_ hrow_last) (qAdd_zero_right _)
    refine sumRange_congr d _ _ (fun i hi => ?_)
    change qEq (qAdd (sumRange d (fun j => qMul (Hext i j) (g i j))) (qMul (Hext i d) (g i d)))
               (sumRange d (fun j => qMul (H i j) (g i j)))
    have hcol_last : qEq (qMul (Hext i d) (g i d)) qZero := by
      simp only [Hext, Nat.lt_irrefl, and_false, ↓reduceIte]
      exact qMul_zero_left _
    refine qEq_trans (qEq_add_congr ?_ hcol_last) (qAdd_zero_right _)
    refine sumRange_congr d _ _ (fun j hj => ?_)
    simp only [Hext, hi, hj, and_self, ↓reduceIte]
    exact qEq_refl _
  have hsum_Hprev : qEq (sumRange (d + 1) (fun i => sumRange (d + 1) (fun j => qMul (Hprev i j) (g i j))))
                        (sumRange d (fun i => sumRange d (fun j => qMul (H i j) (g (i + 1) (j + 1))))) := by
    refine qEq_trans (sumRange_succ_head d _) ?_
    have hrow0 : qEq (sumRange (d + 1) (fun j => qMul (Hprev 0 j) (g 0 j))) qZero := by
      refine qEq_trans (sumRange_congr (d + 1) _ _ (fun j _ => ?_)) (sumRange_zero (d + 1))
      simp only [Hprev, Nat.lt_irrefl, false_and, ↓reduceIte]
      exact qMul_zero_left _
    refine qEq_trans (qEq_add_congr hrow0 ?_) (qAdd_zero_left _)
    refine sumRange_congr d _ _ (fun i _ => ?_)
    refine qEq_trans (sumRange_succ_head d _) ?_
    have hcol0 : qEq (qMul (Hprev (i + 1) 0) (g (i + 1) 0)) qZero := by
      simp only [Hprev, Nat.lt_irrefl, and_false, ↓reduceIte]
      exact qMul_zero_left _
    refine qEq_trans (qEq_add_congr hcol0 ?_) (qAdd_zero_left _)
    refine sumRange_congr d _ _ (fun j _ => ?_)
    simp only [Hprev, Nat.succ_pos, and_self, ↓reduceIte, Nat.add_sub_cancel]
    exact qEq_refl _
  exact qEq_trans hLHS (qEq_trans hsum_K (qEq_trans (qEq_sub_congr hsum_Hext hsum_Hprev) (qEq_symm hRHS)))

/-- Arbitrary-degree `U D U^T` quadratic-form factorization and constructive lower bound `≥ D 0`. -/
theorem bezoutian_udut_quadratic_lower_bound
    (d : Nat) (hd : 0 < d) (H U : Nat → Nat → Q) (D : Nat → Q) (w : QComplex)
    (hrecon : ∀ i j, i < d → j < d →
      qEq (H i j) (sumRange d (fun k => qMul (qMul (U i k) (D k)) (U j k))))
    (hU00 : qEq (U 0 0) qOne)
    (hUcol0 : ∀ i, 0 < i → i < d → qEq (U i 0) qZero)
    (hDpos : ∀ k, k < d → qLt qZero (D k)) :
    qLe (D 0) (sumRange d (fun i => sumRange d (fun j =>
      qMul (H i j) (qcMul (qcPow w i) (qcConj (qcPow w j))).re))) := by
  let g : Nat → Nat → Q := fun i j => (qcMul (qcPow w i) (qcConj (qcPow w j))).re
  -- Step 1: Rewrite double sum as ∑_{k<d} D_k * |∑_{i<d} U_{i,k} w^i|^2
  have hfact : qEq (sumRange d (fun i => sumRange d (fun j => qMul (H i j) (g i j))))
                   (sumRange d (fun k => qMul (D k) (qcNormSq (qcSumRange d (fun i => qcScale (U i k) (qcPow w i)))))) := by
    have h1 : qEq (sumRange d (fun i => sumRange d (fun j => qMul (H i j) (g i j))))
                  (sumRange d (fun i => sumRange d (fun j =>
                    sumRange d (fun k => qMul (D k) (qMul (qMul (U i k) (U j k)) (g i j)))))) := by
      refine sumRange_congr d _ _ (fun i hi => sumRange_congr d _ _ (fun j hj => ?_))
      have hr := qEq_mul_congr (hrecon i j hi hj) (qEq_refl (g i j))
      refine qEq_trans hr (qEq_trans (qEq_symm (sumRange_mul_right d _ (g i j)))
        (sumRange_congr d _ _ (fun k _ => ?_)))
      have c1 := qEq_mul_congr (qMul_comm (U i k) (D k)) (qEq_refl (U j k))
      have c2 := qMul_assoc (D k) (U i k) (U j k)
      have c3 := qEq_mul_congr (qEq_trans c1 c2) (qEq_refl (g i j))
      exact qEq_trans c3 (qMul_assoc (D k) (qMul (U i k) (U j k)) (g i j))
    -- Swap sums: ∑_i ∑_j ∑_k = ∑_k ∑_i ∑_j
    have h2 : qEq (sumRange d (fun i => sumRange d (fun j =>
                    sumRange d (fun k => qMul (D k) (qMul (qMul (U i k) (U j k)) (g i j))))))
                  (sumRange d (fun k => sumRange d (fun i => sumRange d (fun j =>
                    qMul (D k) (qMul (qMul (U i k) (U j k)) (g i j)))))) := by
      have s1 := sumRange_congr d _ _ (fun i _ => sumRange_swap d d (fun j k =>
        qMul (D k) (qMul (qMul (U i k) (U j k)) (g i j))))
      have s2 := sumRange_swap d d (fun i k => sumRange d (fun j =>
        qMul (D k) (qMul (qMul (U i k) (U j k)) (g i j))))
      exact qEq_trans s1 s2
    refine qEq_trans h1 (qEq_trans h2 (sumRange_congr d _ _ (fun k _ => ?_)))
    have hpull : qEq (sumRange d (fun i => sumRange d (fun j =>
                      qMul (D k) (qMul (qMul (U i k) (U j k)) (g i j)))))
                     (qMul (D k) (sumRange d (fun i => sumRange d (fun j =>
                      qMul (qMul (U i k) (U j k)) (g i j))))) := by
      refine qEq_trans (sumRange_congr d _ _ (fun i _ => sumRange_mul_left d (D k) _))
        (sumRange_mul_left d (D k) _)
    exact qEq_trans hpull (qEq_mul_congr (qEq_refl (D k))
      (qEq_symm (qcNormSq_sumRange_scale d (fun i => U i k) (qcPow w))))
  -- Step 2: Bound the sum below by the k = 0 term, which equals D 0 * |1|^2 = D 0!
  have hge := sumRange_ge_first d hd
    (fun k => qMul (D k) (qcNormSq (qcSumRange d (fun i => qcScale (U i k) (qcPow w i)))))
    (fun k _ hk => qMul_nonneg (qLe_of_lt (hDpos k hk)) (qcNormSq_nonneg _))
  -- Compute k = 0 vector: ∑_{i<d} U_{i,0} w^i = 1
  have hvec0 : qcEq (qcSumRange d (fun i => qcScale (U i 0) (qcPow w i))) qcOne := by
    cases d with
    | zero => omega
    | succ m =>
      have hpeel : ∀ n (f : Nat → QComplex),
          qcEq (qcSumRange (n + 1) f) (qcAdd (f 0) (qcSumRange n (fun i => f (i + 1)))) := by
        intro n f
        induction n with
        | zero => simp only [qcSumRange]; exact qcEq_trans (qcAdd_zero_left _) (qcEq_symm (qcAdd_zero_right _))
        | succ r ihr => simp only [qcSumRange]; exact qcEq_trans (qcEq_add_congr ihr (qcEq_refl _)) (qcAdd_assoc _ _ _)
      have hp := hpeel m (fun i => qcScale (U i 0) (qcPow w i))
      have ht0 : qcEq (qcScale (U 0 0) (qcPow w 0)) qcOne := by
        simp only [qcPow]
        exact ⟨qEq_trans (qMul_one_right (U 0 0)) hU00, qMul_zero_right (U 0 0)⟩
      have htail : qcEq (qcSumRange m (fun i => qcScale (U (i + 1) 0) (qcPow w (i + 1)))) qcZero := by
        have hzero_sum : ∀ r (f : Nat → QComplex), (∀ i, i < r → qcEq (f i) qcZero) →
            qcEq (qcSumRange r f) qcZero := by
          intro r f hf
          induction r with
          | zero => exact qcEq_refl qcZero
          | succ s ihs =>
            simp only [qcSumRange]
            exact qcEq_trans (qcEq_add_congr (ihs (fun i hi => hf i (Nat.lt_succ_of_lt hi)))
              (hf s (Nat.lt_succ_self s))) (qcAdd_zero_right qcZero)
        refine hzero_sum m _ (fun i hi => ?_)
        have hu0 := hUcol0 (i + 1) (Nat.succ_pos i) (Nat.succ_lt_succ hi)
        exact ⟨qEq_trans (qEq_mul_congr hu0 (qEq_refl _)) (qMul_zero_left _),
               qEq_trans (qEq_mul_congr hu0 (qEq_refl _)) (qMul_zero_left _)⟩
      exact qcEq_trans hp (qcEq_trans (qcEq_add_congr ht0 htail) (qcAdd_zero_right qcOne))
  have hterm0 : qEq (D 0) (qMul (D 0) (qcNormSq (qcSumRange d (fun i => qcScale (U i 0) (qcPow w i))))) := by
    have hn1 : qEq (qcNormSq (qcSumRange d (fun i => qcScale (U i 0) (qcPow w i)))) qOne := by
      exact qEq_trans (qcEq_normSq_congr hvec0) (by decide)
    exact qEq_trans (qEq_symm (qMul_one_right (D 0))) (qEq_mul_congr (qEq_refl (D 0)) (qEq_symm hn1))
  exact qLe_of_eq_of_le hterm0 (qLe_of_le_of_eq hge (qEq_symm hfact))

/-! ### Decidable Arbitrary-Degree Dilated Schur-Cohn-Bezoutian Certificate Checker (PC2b) -/

/-- Exact dilated polynomial coefficients `c_tilde[k] = scale * c[k] * r^k`. -/
def dilatedCoeff (p : RatPoly) (r scale : Q) (k : Nat) : Q :=
  qMul scale (qMul (polyCoeff p k) (qPow r k))

/-- Vector lookup in `List Q` with zero default (pure structural recursion, 0 Classical.choice). -/
def vecGet : List Q → Nat → Q
  | [], _ => qZero
  | x :: _, 0 => x
  | _ :: xs, k + 1 => vecGet xs k

/-- Matrix lookup in `List (List Q)` with zero default (pure structural recursion, 0 Classical.choice). -/
def matGet : List (List Q) → Nat → Nat → Q
  | [], _, _ => qZero
  | row :: _, 0, j => vecGet row j
  | _ :: rows, i + 1, j => matGet rows i j

/-- Structural all-indices check `∀ k < n, pred k = true`. -/
def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, pred => allBelow n pred && pred n

theorem allBelow_sound (n : Nat) (pred : Nat → Bool) (h : allBelow n pred = true) :
    ∀ k, k < n → pred k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ m ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    intro k hk
    by_cases hkm : k = m
    · rw [hkm]; exact h.2
    · exact ih h.1 k (by omega)

/-- Decidable certificate checker for arbitrary-degree dilated Schur-Cohn-Bezoutian `H_{Q_tilde} = U D U^T`.
    Checks:
    1. `d > 0` and `p.length ≤ d + 1`
    2. `r > 1` (strict dilation) and `scale > 0`
    3. `U` is unit upper-triangular (`U[i,i] = 1`, `U[i,j] = 0` for `i > j`)
    4. `D[k] > 0` for all `0 ≤ k < d`
    5. Exact rational matrix identity `H_{Q_tilde}[i,j] = ∑_{k<d} U[i,k] * D[k] * U[j,k]` for all `i, j < d`. -/
def checkDilatedBezoutian (p : RatPoly) (d : Nat) (r scale : Q)
    (U : List (List Q)) (D : List Q) : Bool :=
  decide (0 < d) &&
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
    qEqb hij recon))

/-- PC2b (Arbitrary-Degree Dilated Schur-Cohn-Bezoutian Strict Quantitative Lower Bound):
    If `checkDilatedBezoutian p d r scale U D = true`, then for EVERY `z : QComplex` with `|z|^2 ≤ 1`:
    `scale^2 * |p(z)|^2 ≥ (1 - 1/r^2) * D_0 > 0`! -/
theorem checkDilatedBezoutian_lower_bound
    (p : RatPoly) (d : Nat) (r scale : Q) (U : List (List Q)) (D : List Q)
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
        (qMul (qSq scale) (qcNormSq (qcPolyEval p z))) := by
  unfold checkDilatedBezoutian at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, qLtb_true_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hd, hlen⟩, hr1⟩, hsc0⟩, hDall⟩, hUdiag⟩, hUlow⟩, hHrecon⟩ := h
  have hr_num_pos : 0 < r.num := by
    unfold qLt qOne qOfInt at hr1; dsimp only at hr1
    have := r.den_pos; omega
  have hr2_num_pos : 0 < (qSq r).num := Int.mul_pos hr_num_pos hr_num_pos
  have hr_ne : r.num ≠ 0 := by omega
  let rInv : Q := qInv r hr_ne
  have _ := hsc0
  let w : QComplex := qcScale rInv z
  -- Show |w|^2 <= 1/r^2 < 1
  have hw_norm : qEq (qcNormSq w) (qMul (qInvPos (qSq r) hr2_num_pos) (qcNormSq z)) := by
    have h1 := qcNormSq_scale rInv z
    have h2 : qEq (qSq rInv) (qInvPos (qSq r) hr2_num_pos) := by
      unfold qSq qMul qInvPos qEq rInv qInv
      simp only [hr_num_pos, ↓reduceDIte]
    exact qEq_trans h1 (qEq_mul_congr h2 (qEq_refl _))
  have hr2_gt1 : qLt qOne (qSq r) := by
    unfold qLt qOne qOfInt qSq qMul at *
    dsimp only at *
    have hlt : r.den < r.num := by omega
    have h1 := Int.mul_lt_mul_of_pos_left hlt r.den_pos
    have h2 := Int.mul_lt_mul_of_pos_right hlt hr_num_pos
    have h3 : r.den * r.den < r.num * r.num := Int.lt_trans h1 h2
    omega
  have hinv_pos : qLt qZero (qInvPos (qSq r) hr2_num_pos) := by
    unfold qLt qZero qOfInt qInvPos qSq qMul
    dsimp only
    have hd2 : 0 < r.den * r.den := Int.mul_pos r.den_pos r.den_pos
    omega
  have hinv_lt1 : qLt (qInvPos (qSq r) hr2_num_pos) qOne := by
    unfold qLt qOne qOfInt qInvPos qSq qMul at *
    dsimp only at *
    omega
  have hgap_pos : qLt qZero (qSub qOne (qInvPos (qSq r) hr2_num_pos)) :=
    qLt_sub_pos_iff.mpr hinv_lt1
  have hw_le_inv : qLe (qcNormSq w) (qInvPos (qSq r) hr2_num_pos) := by
    have h1 := qMul_le_mul_of_nonneg_left (qLe_of_lt hinv_pos) hz
    exact qLe_of_eq_of_le hw_norm (qLe_of_le_of_eq h1 (qMul_one_right _))
  have hgap_le : qLe (qSub qOne (qInvPos (qSq r) hr2_num_pos)) (qSub qOne (qcNormSq w)) :=
    qSub_le_sub_of_le_right hw_le_inv
  -- Connect qcPolyEvalPow (dilatedCoeff p r scale) d w == qcScale scale (qcPolyEval p z)
  have hpow_rw : ∀ k, qcEq (qcScale (qPow r k) (qcPow w k)) (qcPow z k) := by
    intro k
    induction k with
    | zero =>
      simp only [qPow, qcPow]
      exact ⟨qMul_one_right qOne, qMul_zero_right qOne⟩
    | succ m ihm =>
      simp only [qPow, qcPow]
      have hsc_mul : ∀ s1 s2 a b, qcEq (qcScale (qMul s1 s2) (qcMul a b))
                                       (qcMul (qcScale s1 a) (qcScale s2 b)) := by
        intro s1 s2 a b
        have e1 := qcEq_symm (qcOfQ_mul (qMul s1 s2) (qcMul a b))
        have e2 : qcEq (qcOfQ (qMul s1 s2)) (qcMul (qcOfQ s1) (qcOfQ s2)) := by
          refine qcEq_trans ?_ (qcEq_symm (qcOfQ_mul s1 (qcOfQ s2)))
          exact ⟨qEq_refl _, qEq_symm (qMul_zero_right s1)⟩
        have e3 := qcEq_mul_congr e2 (qcEq_refl (qcMul a b))
        have e4 := qcMul_assoc (qcOfQ s1) (qcOfQ s2) (qcMul a b)
        have e5 := qcEq_mul_congr (qcEq_refl (qcOfQ s1)) (qcEq_symm (qcMul_assoc (qcOfQ s2) a b))
        have e6 := qcEq_mul_congr (qcEq_refl (qcOfQ s1)) (qcEq_mul_congr (qcMul_comm (qcOfQ s2) a) (qcEq_refl b))
        have e7 := qcEq_mul_congr (qcEq_refl (qcOfQ s1)) (qcMul_assoc a (qcOfQ s2) b)
        have e8 := qcEq_symm (qcMul_assoc (qcOfQ s1) a (qcMul (qcOfQ s2) b))
        have e9 := qcEq_mul_congr (qcOfQ_mul s1 a) (qcOfQ_mul s2 b)
        exact qcEq_trans e1 (qcEq_trans e3 (qcEq_trans e4 (qcEq_trans e5 (qcEq_trans e6 (qcEq_trans e7 (qcEq_trans e8 e9))))))
      have hrw1 : qcEq (qcScale r w) z := by
        dsimp only [w]
        have s1 : qcEq (qcScale r (qcScale rInv z)) (qcScale (qMul r rInv) z) :=
          ⟨qEq_symm (qMul_assoc r rInv z.re), qEq_symm (qMul_assoc r rInv z.im)⟩
        have s2 := qcEq_scale_congr (qMul_inv_right r hr_ne) (qcEq_refl z)
        have s3 : qcEq (qcScale qOne z) z := ⟨qMul_one_left z.re, qMul_one_left z.im⟩
        exact qcEq_trans s1 (qcEq_trans s2 s3)
      exact qcEq_trans (hsc_mul r (qPow r m) w (qcPow w m)) (qcEq_mul_congr hrw1 ihm)
  have hdil_eval : qcEq (qcPolyEvalPow (dilatedCoeff p r scale) d w) (qcScale scale (qcPolyEval p z)) := by
    unfold qcPolyEvalPow
    have h1 : qcEq (qcSumRange (d + 1) (fun k => qcScale (dilatedCoeff p r scale k) (qcPow w k)))
                   (qcSumRange (d + 1) (fun k => qcMul (qcOfQ scale) (qcScale (polyCoeff p k) (qcPow z k)))) := by
      refine qcSumRange_congr (d + 1) _ _ (fun k _ => ?_)
      unfold dilatedCoeff
      have s1 : qcEq (qcScale (qMul scale (qMul (polyCoeff p k) (qPow r k))) (qcPow w k))
                     (qcScale scale (qcScale (polyCoeff p k) (qcScale (qPow r k) (qcPow w k)))) := by
        constructor
        · exact qEq_trans (qMul_assoc scale _ _) (qEq_mul_congr (qEq_refl scale) (qMul_assoc _ _ _))
        · exact qEq_trans (qMul_assoc scale _ _) (qEq_mul_congr (qEq_refl scale) (qMul_assoc _ _ _))
      have s2 := qcEq_scale_congr (qEq_refl scale) (qcEq_scale_congr (qEq_refl (polyCoeff p k)) (hpow_rw k))
      exact qcEq_trans s1 (qcEq_trans s2 (qcEq_symm (qcOfQ_mul scale _)))
    have h2 := qcSumRange_mul_left (d + 1) (qcOfQ scale) (fun k => qcScale (polyCoeff p k) (qcPow z k))
    have h3 := qcEq_mul_congr (qcEq_refl (qcOfQ scale)) (qcEq_symm (qcPolyEval_eq_sumRange p d hlen z))
    exact qcEq_trans h1 (qcEq_trans h2 (qcEq_trans h3 (qcOfQ_mul scale (qcPolyEval p z))))
  -- Apply Bezoutian identity and U D U^T lower bound!
  let ct := dilatedCoeff p r scale
  have hbez := schur_cohn_bezoutian_identity ct d hd w
  have hDpos : ∀ k, k < d → qLt qZero (vecGet D k) := fun k hk =>
    (qLtb_true_iff _ _).mp (allBelow_sound d _ hDall k hk)
  have hU00 : qEq (matGet U 0 0) qOne :=
    (qEqb_true_iff _ _).mp (allBelow_sound d _ hUdiag 0 hd)
  have hUcol0 : ∀ i, 0 < i → i < d → qEq (matGet U i 0) qZero := fun i hi0 hid =>
    (qEqb_true_iff _ _).mp (allBelow_sound i _ (allBelow_sound d _ hUlow i hid) 0 hi0)
  have hrecon : ∀ i j, i < d → j < d →
      qEq (bezoutianEntry ct d i j)
          (sumRange d (fun k => qMul (qMul (matGet U i k) (vecGet D k)) (matGet U j k))) := fun i j hi hj =>
    (qEqb_true_iff _ _).mp (allBelow_sound d _ (allBelow_sound d _ hHrecon i hi) j hj)
  have hquad_lb := bezoutian_udut_quadratic_lower_bound d hd (bezoutianEntry ct d) (matGet U) (vecGet D) w
    hrecon hU00 hUcol0 hDpos
  have hD0_pos : qLt qZero (vecGet D 0) := hDpos 0 hd
  have hlb_pos : qLt qZero (qMul (qSub qOne (qInvPos (qSq r) hr2_num_pos)) (vecGet D 0)) :=
    qMul_pos hgap_pos hD0_pos
  -- Chain inequalities:
  -- (1 - 1/r^2) D_0 <= (1 - |w|^2) D_0 <= (1 - |w|^2) quad = |Q_tilde(w)|^2 - |Q_tilde*(w)|^2 <= |Q_tilde(w)|^2 = scale^2 |p(z)|^2
  have hchain1 := qMul_le_mul_of_nonneg_right (qLe_of_lt hD0_pos) hgap_le
  have hgapw_nn : qLe qZero (qSub qOne (qcNormSq w)) :=
    qLe_trans (qLe_of_lt hgap_pos) hgap_le
  have hchain2 := qMul_le_mul_of_nonneg_left hgapw_nn hquad_lb
  have hchain3 : qLe (qSub (qcNormSq (qcPolyEvalPow ct d w)) (qcNormSq (qcPolyEvalPow (fun k => ct (d - k)) d w)))
                     (qcNormSq (qcPolyEvalPow ct d w)) := by
    have hnn := qcNormSq_nonneg (qcPolyEvalPow (fun k => ct (d - k)) d w)
    have hs := qSub_le_sub_of_le_right (a := qcNormSq (qcPolyEvalPow ct d w)) hnn
    have hsub0 : qEq (qSub (qcNormSq (qcPolyEvalPow ct d w)) qZero) (qcNormSq (qcPolyEvalPow ct d w)) := by
      unfold qSub qEq qAdd qNeg qZero qOfInt; dsimp only; simp
    exact qLe_of_le_of_eq hs hsub0
  have hnorm_eq : qEq (qcNormSq (qcPolyEvalPow ct d w)) (qMul (qSq scale) (qcNormSq (qcPolyEval p z))) :=
    qEq_trans (qcEq_normSq_congr hdil_eval) (qcNormSq_scale scale (qcPolyEval p z))
  have htotal : qLe (qMul (qSub qOne (qInvPos (qSq r) hr2_num_pos)) (vecGet D 0))
                    (qMul (qSq scale) (qcNormSq (qcPolyEval p z))) :=
    qLe_trans hchain1 (qLe_trans hchain2 (qLe_of_eq_of_le (qEq_symm hbez) (qLe_of_le_of_eq hchain3 hnorm_eq)))
  exact ⟨hlb_pos, htotal⟩

/-- PC2b (Arbitrary-Degree Dilated Schur-Cohn-Bezoutian Closed-Unit-Disk Zero-Freeness):
    If `checkDilatedBezoutian p d r scale U D = true`, then `p(z) ≠ 0` for EVERY `|z| ≤ 1`! -/
theorem checkDilatedBezoutian_unit_disk_zero_free
    (p : RatPoly) (d : Nat) (r scale : Q) (U : List (List Q)) (D : List Q)
    (h : checkDilatedBezoutian p d r scale U D = true) :
    unitDiskZeroFree p := by
  intro z hz hzero
  have ⟨hlb_pos, hlb_le⟩ := checkDilatedBezoutian_lower_bound p d r scale U D h z hz
  have h0 : qEq (qMul (qSq scale) (qcNormSq (qcPolyEval p z))) qZero := by
    have h1 := qcEq_normSq_congr hzero
    have h2 : qEq (qcNormSq qcZero) qZero := by decide
    exact qEq_trans (qEq_mul_congr (qEq_refl _) (qEq_trans h1 h2)) (qMul_zero_right _)
  have hlt := qLt_of_lt_of_eq (qLt_of_lt_of_le hlb_pos hlb_le) h0
  unfold qLt qZero qOfInt at hlt
  omega

/-! ### Multivariate Polydisk Diagonal-Dominance Sufficiency -/

/-- Exact rational upper bound `|Re(m)| ≤ 1` whenever `|m|^2 ≤ 1`. -/
theorem qc_re_abs_le_one {m : QComplex} (hm : qLe (qcNormSq m) qOne) :
    qLe (qNeg qOne) m.re ∧ qLe m.re qOne := by
  have hre2 : qLe (qSq m.re) qOne := by
    have him := qSq_nonneg m.im
    have hadd := qAdd_le_add (qLe_refl (qSq m.re)) him
    exact qLe_trans (qLe_of_eq (qEq_symm (qAdd_zero_right (qSq m.re)))) (qLe_trans hadd hm)
  unfold qLe qSq qMul qOne qNeg qOfInt at *
  dsimp only at *
  have hden := m.re.den_pos
  have hsq : m.re.num * m.re.num ≤ m.re.den * m.re.den := by omega
  constructor
  · by_cases hlt : -1 * m.re.den ≤ m.re.num * 1
    · exact hlt
    · have h1 : m.re.den < -m.re.num := by omega
      have h2 : m.re.den * m.re.den < (-m.re.num) * (-m.re.num) :=
        Int.lt_trans (Int.mul_lt_mul_of_pos_left h1 hden) (Int.mul_lt_mul_of_pos_right h1 (by omega))
      rw [Int.neg_mul_neg] at h2
      omega
  · by_cases hgt : m.re.num * 1 ≤ 1 * m.re.den
    · exact hgt
    · have h1 : m.re.den < m.re.num := by omega
      have h2 : m.re.den * m.re.den < m.re.num * m.re.num :=
        Int.lt_trans (Int.mul_lt_mul_of_pos_left h1 hden) (Int.mul_lt_mul_of_pos_right h1 (by omega))
      omega

/-- For real `c` and complex `m` with `|m|^2 ≤ 1`, `-|c| ≤ c * Re(m) ≤ |c|`. -/
theorem q_mul_re_ge_neg_abs (c : Q) {m : QComplex} (hm : qLe (qcNormSq m) qOne) :
    qLe (qNeg (qAbs c)) (qMul c m.re) := by
  have ⟨hlb, hub⟩ := qc_re_abs_le_one hm
  by_cases hc : 0 ≤ c.num
  · have habs : qEq (qAbs c) c := by
      unfold qEq qAbs; dsimp only
      have hna : Int.ofNat c.num.natAbs = c.num := Int.natAbs_of_nonneg hc
      rw [hna]
    have h1 := qMul_le_mul_of_nonneg_left (by unfold qLe qZero qOfInt; dsimp only; omega : qLe qZero c) hlb
    have h2 : qEq (qMul c (qNeg qOne)) (qNeg (qAbs c)) :=
      qEq_trans (qNeg_mul_right c qOne) (qEq_neg_congr (qEq_trans (qMul_one_right c) (qEq_symm habs)))
    exact qLe_of_eq_of_le (qEq_symm h2) h1
  · have habs : qEq (qAbs c) (qNeg c) := by
      unfold qEq qAbs qNeg; dsimp only
      have hna : Int.ofNat c.num.natAbs = -c.num := by
        cases hcn : c.num with
        | ofNat n =>
          rw [hcn] at hc
          exact absurd (Int.natCast_nonneg n) hc
        | negSucc n => rfl
      rw [hna]
    have hcn : qLe qZero (qNeg c) := by unfold qLe qZero qNeg qOfInt; dsimp only; omega
    have h1 := qMul_le_mul_of_nonneg_left hcn hub
    -- (qNeg c) * m.re <= (qNeg c) * 1 => -(c * m.re) <= |c| => -|c| <= c * m.re
    have h2 : qLe (qNeg (qMul c m.re)) (qAbs c) :=
      qLe_of_eq_of_le (qEq_symm (qNeg_mul_left c m.re))
        (qLe_of_le_of_eq h1 (qEq_trans (qMul_one_right (qNeg c)) (qEq_symm habs)))
    unfold qLe qNeg at h2 ⊢
    dsimp only at h2 ⊢
    rw [Int.neg_mul] at h2 ⊢
    omega

/-- Evaluate a multivariate monomial `∏ z_j^{e_j}` on a complex point vector. -/
def evalMonomial (exps : List Nat) (zs : List QComplex) : QComplex :=
  match exps, zs with
  | [], _ => qcOne
  | _, [] => qcOne
  | e :: es, z :: zrest => qcMul (qcPow z e) (evalMonomial es zrest)

theorem evalMonomial_normSq_le_one (exps : List Nat) (zs : List QComplex)
    (hz : ∀ z ∈ zs, qLe (qcNormSq z) qOne) :
    qLe (qcNormSq (evalMonomial exps zs)) qOne := by
  induction exps generalizing zs with
  | nil => simp only [evalMonomial]; decide
  | cons e es ih =>
    cases zs with
    | nil => simp only [evalMonomial]; decide
    | cons z zrest =>
      simp only [evalMonomial]
      have hz1 : qLe (qcNormSq z) qOne := hz z (List.Mem.head zrest)
      have hzrest : ∀ w ∈ zrest, qLe (qcNormSq w) qOne := fun w hw => hz w (List.Mem.tail z hw)
      have hp1 := qcNormSq_pow_le_one hz1 e
      have hp2 := ih zrest hzrest
      have hmul := qcNormSq_mul (qcPow z e) (evalMonomial es zrest)
      have hle1 := qMul_le_mul_of_nonneg_left (qcNormSq_nonneg (qcPow z e)) hp2
      have hle2 := qLe_of_le_of_eq hle1 (qMul_one_right _)
      exact qLe_of_eq_of_le hmul (qLe_trans hle2 hp1)

/-- Evaluate a list of multivariate terms `∑ (c, α) c * z^α`. -/
def evalMultiTerms (terms : List (Q × List Nat)) (zs : List QComplex) : QComplex :=
  match terms with
  | [] => qcZero
  | (c, exps) :: rest => qcAdd (qcScale c (evalMonomial exps zs)) (evalMultiTerms rest zs)

/-- Sum of absolute values of coefficients in a term list. -/
def sumAbsTerms : List (Q × List Nat) → Q
  | [] => qZero
  | (c, _) :: rest => qAdd (qAbs c) (sumAbsTerms rest)

/-- Multivariate Polydisk Diagonal-Dominance Sufficiency:
    If `c_0 > ∑_{(c, α) ∈ tail} |c|`, then `c_0 + ∑ c * z^α ≠ 0` on the ENTIRE closed unit polydisk
    `∀ z ∈ zs, |z|^2 ≤ 1`! -/
theorem polydisk_diag_dom_zero_free
    (c0 : Q) (tail : List (Q × List Nat)) (zs : List QComplex)
    (hdom : qLt (sumAbsTerms tail) c0)
    (hz : ∀ z ∈ zs, qLe (qcNormSq z) qOne) :
    qcNeZero (qcAdd (qcOfQ c0) (evalMultiTerms tail zs)) := by
  have htail_lb_all : ∀ l, qLe (qNeg (sumAbsTerms l)) (evalMultiTerms l zs).re := by
    intro l
    induction l with
    | nil => simp only [sumAbsTerms, evalMultiTerms]; decide
    | cons hd tl ih =>
      rcases hd with ⟨c, exps⟩
      simp only [sumAbsTerms, evalMultiTerms, qcAdd, qcScale]
      have hm := evalMonomial_normSq_le_one exps zs hz
      have h1 := q_mul_re_ge_neg_abs c hm
      have hadd := qAdd_le_add h1 ih
      exact qLe_of_eq_of_le (qNeg_add (qAbs c) (sumAbsTerms tl)) hadd
  have htail_lb := htail_lb_all tail
  have hre_pos : qLt qZero (qcAdd (qcOfQ c0) (evalMultiTerms tail zs)).re := by
    simp only [qcAdd, qcOfQ]
    have h1 := qAdd_le_add (qLe_refl c0) htail_lb
    have hpos : qLt qZero (qAdd c0 (qNeg (sumAbsTerms tail))) :=
      qLt_sub_pos_iff.mpr hdom
    exact qLt_of_lt_of_le hpos h1
  intro hzero
  have hlt := qLt_of_lt_of_eq hre_pos hzero.1
  unfold qLt qcZero qZero qOfInt at hlt
  dsimp only at hlt
  omega

end ProbCert
