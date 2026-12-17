/-
  ProbCert.SignedFixedPointsAndL1
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorryAx, 0 native_decide, 0 bv_decide, 0 grind, 0 Classical.choice).

  Formalizes:
  1. Exact rational arithmetic Q (positive denominator) with constructive field/order laws & GCD reduction.
  2. Exact univariate rational polynomials RatPoly with evaluation homomorphisms and exact equality checking.
  3. Bellman occupation fixed-point residual verification (A * P = B * Q).
  4. Signed l1 contraction & exit-state uniqueness (PC1a).
  5. Concrete oscillating signed-l1 non-positive fixed-point witness Q(z) = 4 - 2z + z^2 with c_3 = -1/32 < 0 (PC1b).
  6. Concrete rejection witnesses for spurious inside-disk pole (BUG1a) and unit-circle pole (BUG1b).
-/

namespace ProbCert

/-- Exact rational number represented by integer numerator and strictly positive integer denominator. -/
structure Q where
  num : Int
  den : Int
  den_pos : 0 < den
  deriving Repr, DecidableEq

/-- Helper to construct a Q from two Ints with a proof of denominator positivity. -/
def mkQ (n d : Int) (hd : 0 < d) : Q := ⟨n, d, hd⟩

/-- Construct a Q from an Int. -/
def qOfInt (n : Int) : Q := ⟨n, 1, by decide⟩

/-- Constant 0 : Q. -/
def qZero : Q := qOfInt 0

/-- Constant 1 : Q. -/
def qOne : Q := qOfInt 1

/-- Construct a Q safely from Int and positive Nat (den + 1). -/
def qOfNatDen (n : Int) (d : Nat) (hd : 0 < d) : Q :=
  ⟨n, Int.ofNat d, Int.ofNat_lt.mpr hd⟩

/-- Semantic rational equality via exact cross-multiplication. -/
def qEq (a b : Q) : Prop := a.num * b.den = b.num * a.den

instance (a b : Q) : Decidable (qEq a b) :=
  inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))

/-- Decidable Boolean test for rational equality. -/
def qEqb (a b : Q) : Bool := decide (a.num * b.den = b.num * a.den)

/-- Semantic rational non-strict inequality. -/
def qLe (a b : Q) : Prop := a.num * b.den ≤ b.num * a.den

instance (a b : Q) : Decidable (qLe a b) :=
  inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))

/-- Decidable Boolean test for rational ≤. -/
def qLeb (a b : Q) : Bool := decide (a.num * b.den ≤ b.num * a.den)

/-- Semantic rational strict inequality. -/
def qLt (a b : Q) : Prop := a.num * b.den < b.num * a.den

instance (a b : Q) : Decidable (qLt a b) :=
  inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))

/-- Decidable Boolean test for rational <. -/
def qLtb (a b : Q) : Bool := decide (a.num * b.den < b.num * a.den)

/-- Negation on Q. -/
def qNeg (a : Q) : Q := ⟨-a.num, a.den, a.den_pos⟩

/-- Addition on Q (unreduced for zero-GCD algebraic proofs). -/
def qAdd (a b : Q) : Q :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

/-- Subtraction on Q. -/
def qSub (a b : Q) : Q := qAdd a (qNeg b)

/-- Multiplication on Q. -/
def qMul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

/-- Square on Q. -/
def qSq (a : Q) : Q := qMul a a

/-- Absolute value on Q. -/
def qAbs (a : Q) : Q :=
  ⟨Int.ofNat a.num.natAbs, a.den, a.den_pos⟩

/-- Natural power on Q. -/
def qPow (a : Q) : Nat → Q
  | 0 => qOne
  | n + 1 => qMul a (qPow a n)

/-- Exact inverse for positive Q. -/
def qInvPos (a : Q) (ha : 0 < a.num) : Q :=
  ⟨a.den, a.num, ha⟩

/-- Exact inverse for nonzero Q (purely constructive, 0 Classical.choice). -/
def qInv (a : Q) (ha : a.num ≠ 0) : Q :=
  if h : 0 < a.num then
    ⟨a.den, a.num, h⟩
  else
    ⟨-a.den, -a.num, by
      cases hn : a.num with
      | ofNat k =>
        cases k with
        | zero => exact absurd hn ha
        | succ m =>
          have hpos : 0 < Int.ofNat (m + 1) := Int.ofNat_lt.mpr (Nat.succ_pos m)
          rw [← hn] at hpos
          exact absurd hpos h
      | negSucc m =>
        exact Int.ofNat_lt.mpr (Nat.succ_pos m)⟩

/-- Exact division by a nonzero Q. -/
def qDiv (a b : Q) (hb : b.num ≠ 0) : Q :=
  qMul a (qInv b hb)

/-- GCD reduction for compact canonical executable output. -/
def qReduce (a : Q) : Q :=
  let g : Nat := Nat.gcd a.num.natAbs a.den.toNat
  if 0 < g then
    let gi : Int := Int.ofNat g
    let d' : Int := a.den / gi
    if hd' : 0 < d' then
      ⟨a.num / gi, d', hd'⟩
    else
      a
  else
    a

/-! ### Reflection & Basic Equivalence Lemmas for Q -/

theorem qEqb_true_iff (a b : Q) : qEqb a b = true ↔ qEq a b := by
  simp [qEqb, qEq]

theorem qLeb_true_iff (a b : Q) : qLeb a b = true ↔ qLe a b := by
  simp [qLeb, qLe]

theorem qLtb_true_iff (a b : Q) : qLtb a b = true ↔ qLt a b := by
  simp [qLtb, qLt]

theorem qEq_refl (a : Q) : qEq a a := rfl

theorem qEq_symm {a b : Q} (h : qEq a b) : qEq b a := h.symm

theorem int_mul_right_cancel {x y c : Int} (hc : 0 < c) (h : x * c = y * c) : x = y := by
  have h0 : (x - y) * c = 0 := by
    rw [Int.sub_mul, h, Int.sub_self]
  rcases Int.mul_eq_zero.mp h0 with hxy | hc0
  · omega
  · omega

theorem int_le_of_mul_pos_right {x y c : Int} (hc : 0 < c) (h : x * c ≤ y * c) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have hlt : y < x := by omega
    have hmul : y * c < x * c := Int.mul_lt_mul_of_pos_right hlt hc
    omega

theorem int_lt_of_mul_pos_right {x y c : Int} (hc : 0 < c) (h : x * c < y * c) : x < y := by
  by_cases hxy : x < y
  · exact hxy
  · have hle : y ≤ x := by omega
    have hmul : y * c ≤ x * c := Int.mul_le_mul_of_nonneg_right hle (by omega)
    omega

theorem qEq_trans {a b c : Q} (hab : qEq a b) (hbc : qEq b c) : qEq a c := by
  unfold qEq at *
  have h1 : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den
        = (a.num * b.den) * c.den := by rw [Int.mul_right_comm]
      _ = (b.num * a.den) * c.den := by rw [hab]
      _ = (b.num * c.den) * a.den := by rw [Int.mul_right_comm]
      _ = (c.num * b.den) * a.den := by rw [hbc]
      _ = (c.num * a.den) * b.den := by rw [Int.mul_right_comm]
  exact int_mul_right_cancel b.den_pos h1

theorem qLe_refl (a : Q) : qLe a a := Int.le_refl _

theorem qLe_of_lt {a b : Q} (h : qLt a b) : qLe a b := by
  unfold qLt qLe at *; omega

theorem qLe_trans {a b c : Q} (hab : qLe a b) (hbc : qLe b c) : qLe a c := by
  unfold qLe at *
  have hc : 0 ≤ c.den := Int.le_of_lt c.den_pos
  have ha : 0 ≤ a.den := Int.le_of_lt a.den_pos
  have h1 : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den :=
    Int.mul_le_mul_of_nonneg_right hab hc
  have h2 : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den :=
    Int.mul_le_mul_of_nonneg_right hbc ha
  have h3 : (a.num * c.den) * b.den ≤ (c.num * a.den) * b.den := by
    have eq1 : (a.num * c.den) * b.den = (a.num * b.den) * c.den := Int.mul_right_comm _ _ _
    have eq2 : (b.num * a.den) * c.den = (b.num * c.den) * a.den := Int.mul_right_comm _ _ _
    have eq3 : (c.num * b.den) * a.den = (c.num * a.den) * b.den := Int.mul_right_comm _ _ _
    omega
  exact int_le_of_mul_pos_right b.den_pos h3

theorem qLt_of_le_of_lt {a b c : Q} (hab : qLe a b) (hbc : qLt b c) : qLt a c := by
  unfold qLe qLt at *
  have hc : 0 ≤ c.den := Int.le_of_lt c.den_pos
  have h1 : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den :=
    Int.mul_le_mul_of_nonneg_right hab hc
  have h2 : (b.num * c.den) * a.den < (c.num * b.den) * a.den :=
    Int.mul_lt_mul_of_pos_right hbc a.den_pos
  have eq1 : (a.num * c.den) * b.den = (a.num * b.den) * c.den := Int.mul_right_comm _ _ _
  have eq2 : (b.num * a.den) * c.den = (b.num * c.den) * a.den := Int.mul_right_comm _ _ _
  have eq3 : (c.num * b.den) * a.den = (c.num * a.den) * b.den := Int.mul_right_comm _ _ _
  exact int_lt_of_mul_pos_right b.den_pos (by omega)

theorem qLt_of_lt_of_le {a b c : Q} (hab : qLt a b) (hbc : qLe b c) : qLt a c := by
  unfold qLe qLt at *
  have ha : 0 ≤ a.den := Int.le_of_lt a.den_pos
  have h1 : (a.num * b.den) * c.den < (b.num * a.den) * c.den :=
    Int.mul_lt_mul_of_pos_right hab c.den_pos
  have h2 : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den :=
    Int.mul_le_mul_of_nonneg_right hbc ha
  have eq1 : (a.num * c.den) * b.den = (a.num * b.den) * c.den := Int.mul_right_comm _ _ _
  have eq2 : (b.num * a.den) * c.den = (b.num * c.den) * a.den := Int.mul_right_comm _ _ _
  have eq3 : (c.num * b.den) * a.den = (c.num * a.den) * b.den := Int.mul_right_comm _ _ _
  exact int_lt_of_mul_pos_right b.den_pos (by omega)

theorem qLe_of_eq {a b : Q} (h : qEq a b) : qLe a b := by
  unfold qEq qLe at *; omega

theorem qLe_antisymm {a b : Q} (h1 : qLe a b) (h2 : qLe b a) : qEq a b := by
  unfold qLe qEq at *; omega

theorem qEq_of_le_zero_of_zero_le {a : Q} (h1 : qLe qZero a) (h2 : qLe a qZero) : qEq a qZero :=
  qLe_antisymm h2 h1

theorem qEq_add_congr {a1 a2 b1 b2 : Q} (ha : qEq a1 a2) (hb : qEq b1 b2) :
    qEq (qAdd a1 b1) (qAdd a2 b2) := by
  unfold qEq qAdd at *
  dsimp only
  calc (a1.num * b1.den + b1.num * a1.den) * (a2.den * b2.den)
      = (a1.num * a2.den) * (b1.den * b2.den) + (b1.num * b2.den) * (a1.den * a2.den) := by
        rw [Int.add_mul]
        congr 1
        · calc (a1.num * b1.den) * (a2.den * b2.den)
              = a1.num * (b1.den * (a2.den * b2.den)) := by rw [Int.mul_assoc]
            _ = a1.num * (a2.den * (b1.den * b2.den)) := by rw [Int.mul_left_comm b1.den a2.den b2.den]
            _ = (a1.num * a2.den) * (b1.den * b2.den) := by rw [← Int.mul_assoc]
        · calc (b1.num * a1.den) * (a2.den * b2.den)
              = (b1.num * a1.den) * (b2.den * a2.den) := by rw [Int.mul_comm a2.den b2.den]
            _ = b1.num * (a1.den * (b2.den * a2.den)) := by rw [Int.mul_assoc]
            _ = b1.num * (b2.den * (a1.den * a2.den)) := by rw [Int.mul_left_comm a1.den b2.den a2.den]
            _ = (b1.num * b2.den) * (a1.den * a2.den) := by rw [← Int.mul_assoc]
    _ = (a2.num * a1.den) * (b1.den * b2.den) + (b2.num * b1.den) * (a1.den * a2.den) := by
        rw [ha, hb]
    _ = (a2.num * b2.den + b2.num * a2.den) * (a1.den * b1.den) := by
        rw [Int.add_mul]
        congr 1
        · calc (a2.num * a1.den) * (b1.den * b2.den)
              = (a2.num * a1.den) * (b2.den * b1.den) := by rw [Int.mul_comm b1.den b2.den]
            _ = a2.num * (a1.den * (b2.den * b1.den)) := by rw [Int.mul_assoc]
            _ = a2.num * (b2.den * (a1.den * b1.den)) := by rw [Int.mul_left_comm a1.den b2.den b1.den]
            _ = (a2.num * b2.den) * (a1.den * b1.den) := by rw [← Int.mul_assoc]
        · calc (b2.num * b1.den) * (a1.den * a2.den)
              = (b2.num * b1.den) * (a2.den * a1.den) := by rw [Int.mul_comm a1.den a2.den]
            _ = b2.num * (b1.den * (a2.den * a1.den)) := by rw [Int.mul_assoc]
            _ = b2.num * (a2.den * (b1.den * a1.den)) := by rw [Int.mul_left_comm b1.den a2.den a1.den]
            _ = (b2.num * a2.den) * (a1.den * b1.den) := by rw [← Int.mul_assoc, Int.mul_comm b1.den a1.den]

theorem qEq_neg_congr {a b : Q} (h : qEq a b) : qEq (qNeg a) (qNeg b) := by
  unfold qEq qNeg at *
  dsimp only
  rw [Int.neg_mul, Int.neg_mul, h]

theorem qEq_sub_congr {a1 a2 b1 b2 : Q} (ha : qEq a1 a2) (hb : qEq b1 b2) :
    qEq (qSub a1 b1) (qSub a2 b2) :=
  qEq_add_congr ha (qEq_neg_congr hb)

theorem qEq_mul_congr {a1 a2 b1 b2 : Q} (ha : qEq a1 a2) (hb : qEq b1 b2) :
    qEq (qMul a1 b1) (qMul a2 b2) := by
  unfold qEq qMul at *
  dsimp only
  calc (a1.num * b1.num) * (a2.den * b2.den)
      = (a1.num * a2.den) * (b1.num * b2.den) := by
        calc (a1.num * b1.num) * (a2.den * b2.den)
            = a1.num * (b1.num * (a2.den * b2.den)) := by rw [Int.mul_assoc]
          _ = a1.num * (a2.den * (b1.num * b2.den)) := by rw [Int.mul_left_comm b1.num a2.den b2.den]
          _ = (a1.num * a2.den) * (b1.num * b2.den) := by rw [← Int.mul_assoc]
    _ = (a2.num * a1.den) * (b2.num * b1.den) := by rw [ha, hb]
    _ = (a2.num * b2.num) * (a1.den * b1.den) := by
        calc (a2.num * a1.den) * (b2.num * b1.den)
            = a2.num * (a1.den * (b2.num * b1.den)) := by rw [Int.mul_assoc]
          _ = a2.num * (b2.num * (a1.den * b1.den)) := by rw [Int.mul_left_comm a1.den b2.num b1.den]
          _ = (a2.num * b2.num) * (a1.den * b1.den) := by rw [← Int.mul_assoc]

theorem qAdd_comm (a b : Q) : qEq (qAdd a b) (qAdd b a) := by
  unfold qEq qAdd
  dsimp only
  rw [Int.add_comm (a.num * b.den) (b.num * a.den), Int.mul_comm b.den a.den]

theorem qAdd_assoc (a b c : Q) : qEq (qAdd (qAdd a b) c) (qAdd a (qAdd b c)) := by
  unfold qEq qAdd
  dsimp only
  rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
  have h1 : (a.num * b.den * c.den) * (a.den * (b.den * c.den)) =
            (a.num * (b.den * c.den)) * (a.den * b.den * c.den) := by
    rw [Int.mul_assoc a.num b.den c.den, Int.mul_assoc a.den b.den c.den]
  have h2 : (b.num * a.den * c.den) * (a.den * (b.den * c.den)) =
            (b.num * c.den * a.den) * (a.den * b.den * c.den) := by
    rw [Int.mul_right_comm b.num a.den c.den, Int.mul_assoc a.den b.den c.den]
  have h3 : (c.num * (a.den * b.den)) * (a.den * (b.den * c.den)) =
            (c.num * b.den * a.den) * (a.den * b.den * c.den) := by
    rw [Int.mul_right_comm c.num b.den a.den, Int.mul_assoc c.num a.den b.den, Int.mul_assoc a.den b.den c.den]
  omega

theorem qAdd_zero_right (a : Q) : qEq (qAdd a qZero) a := by
  unfold qEq qAdd qZero qOfInt
  dsimp only
  simp

theorem qAdd_zero_left (a : Q) : qEq (qAdd qZero a) a :=
  qEq_trans (qAdd_comm qZero a) (qAdd_zero_right a)

theorem qMul_comm (a b : Q) : qEq (qMul a b) (qMul b a) := by
  unfold qEq qMul
  dsimp only
  rw [Int.mul_comm a.num b.num, Int.mul_comm b.den a.den]

theorem qMul_assoc (a b c : Q) : qEq (qMul (qMul a b) c) (qMul a (qMul b c)) := by
  unfold qEq qMul
  dsimp only
  rw [Int.mul_assoc a.num b.num c.num, Int.mul_assoc a.den b.den c.den]

theorem qMul_one_right (a : Q) : qEq (qMul a qOne) a := by
  unfold qEq qMul qOne qOfInt
  dsimp only
  simp

theorem qMul_one_left (a : Q) : qEq (qMul qOne a) a :=
  qEq_trans (qMul_comm qOne a) (qMul_one_right a)

theorem qMul_zero_right (a : Q) : qEq (qMul a qZero) qZero := by
  unfold qEq qMul qZero qOfInt
  dsimp only
  simp

theorem qMul_zero_left (a : Q) : qEq (qMul qZero a) qZero :=
  qEq_trans (qMul_comm qZero a) (qMul_zero_right a)

theorem qMul_add (a b c : Q) : qEq (qMul a (qAdd b c)) (qAdd (qMul a b) (qMul a c)) := by
  unfold qEq qMul qAdd
  dsimp only
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  have h1 : (a.num * (b.num * c.den)) * (a.den * b.den * (a.den * c.den)) =
            (a.num * b.num * (a.den * c.den)) * (a.den * (b.den * c.den)) := by
    calc (a.num * (b.num * c.den)) * (a.den * b.den * (a.den * c.den))
        = (a.num * b.num) * c.den * (a.den * b.den * (a.den * c.den)) := by rw [Int.mul_assoc a.num b.num c.den]
      _ = (a.num * b.num) * (c.den * (a.den * b.den * (a.den * c.den))) := by rw [Int.mul_assoc]
      _ = (a.num * b.num) * ((a.den * c.den) * (a.den * b.den * c.den)) := by
        congr 1
        calc c.den * (a.den * b.den * (a.den * c.den))
            = (a.den * c.den) * (c.den * (a.den * b.den)) := by
              rw [Int.mul_comm (a.den * b.den) (a.den * c.den), Int.mul_left_comm]
          _ = (a.den * c.den) * (a.den * b.den * c.den) := by rw [Int.mul_comm c.den (a.den * b.den)]
      _ = (a.num * b.num * (a.den * c.den)) * (a.den * (b.den * c.den)) := by
        rw [← Int.mul_assoc, Int.mul_assoc a.den b.den c.den]
  have h2 : (a.num * (c.num * b.den)) * (a.den * b.den * (a.den * c.den)) =
            (a.num * c.num * (a.den * b.den)) * (a.den * (b.den * c.den)) := by
    calc (a.num * (c.num * b.den)) * (a.den * b.den * (a.den * c.den))
        = (a.num * c.num) * b.den * (a.den * b.den * (a.den * c.den)) := by rw [Int.mul_assoc a.num c.num b.den]
      _ = (a.num * c.num) * (b.den * (a.den * b.den * (a.den * c.den))) := by rw [Int.mul_assoc]
      _ = (a.num * c.num) * ((a.den * b.den) * (a.den * c.den * b.den)) := by
        congr 1
        calc b.den * (a.den * b.den * (a.den * c.den))
            = (a.den * b.den) * (b.den * (a.den * c.den)) := by rw [Int.mul_left_comm]
          _ = (a.den * b.den) * (a.den * c.den * b.den) := by rw [Int.mul_comm b.den (a.den * c.den)]
      _ = (a.num * c.num * (a.den * b.den)) * (a.den * (b.den * c.den)) := by
        rw [← Int.mul_assoc, Int.mul_assoc a.den c.den b.den, Int.mul_comm c.den b.den]
  omega

theorem qAdd_mul (a b c : Q) : qEq (qMul (qAdd a b) c) (qAdd (qMul a c) (qMul b c)) := by
  exact qEq_trans (qMul_comm (qAdd a b) c)
    (qEq_trans (qMul_add c a b) (qEq_add_congr (qMul_comm c a) (qMul_comm c b)))

theorem qAdd_neg_self (a : Q) : qEq (qAdd a (qNeg a)) qZero := by
  unfold qEq qAdd qNeg qZero qOfInt
  dsimp only
  rw [Int.neg_mul, Int.add_right_neg]
  simp

theorem qSub_self (a : Q) : qEq (qSub a a) qZero := qAdd_neg_self a

theorem qNeg_mul_left (a b : Q) : qEq (qMul (qNeg a) b) (qNeg (qMul a b)) := by
  unfold qEq qMul qNeg
  dsimp only
  rw [Int.neg_mul]

theorem qNeg_mul_right (a b : Q) : qEq (qMul a (qNeg b)) (qNeg (qMul a b)) := by
  unfold qEq qMul qNeg
  dsimp only
  rw [Int.mul_neg]

theorem qSq_nonneg (a : Q) : qLe qZero (qSq a) := by
  unfold qLe qZero qOfInt qSq qMul
  dsimp only
  have h : 0 ≤ a.num * a.num := by
    by_cases hn : 0 ≤ a.num
    · exact Int.mul_nonneg hn hn
    · have hneg : 0 ≤ -a.num := by omega
      have hsq : (-a.num) * (-a.num) = a.num * a.num := by rw [Int.neg_mul_neg]
      rw [← hsq]
      exact Int.mul_nonneg hneg hneg
  omega

theorem qAdd_nonneg {a b : Q} (ha : qLe qZero a) (hb : qLe qZero b) : qLe qZero (qAdd a b) := by
  unfold qLe qZero qOfInt qAdd at *
  dsimp only at *
  have han : 0 ≤ a.num := by omega
  have hbn : 0 ≤ b.num := by omega
  have h1 : 0 ≤ a.num * b.den := Int.mul_nonneg han (Int.le_of_lt b.den_pos)
  have h2 : 0 ≤ b.num * a.den := Int.mul_nonneg hbn (Int.le_of_lt a.den_pos)
  omega

theorem qMul_nonneg {a b : Q} (ha : qLe qZero a) (hb : qLe qZero b) : qLe qZero (qMul a b) := by
  unfold qLe qZero qOfInt qMul at *
  dsimp only at *
  have han : 0 ≤ a.num := by omega
  have hbn : 0 ≤ b.num := by omega
  have h1 : 0 ≤ a.num * b.num := Int.mul_nonneg han hbn
  omega

theorem qMul_pos {a b : Q} (ha : qLt qZero a) (hb : qLt qZero b) : qLt qZero (qMul a b) := by
  unfold qLt qZero qOfInt qMul at *
  dsimp only at *
  have han : 0 < a.num := by omega
  have hbn : 0 < b.num := by omega
  have h1 : 0 < a.num * b.num := Int.mul_pos han hbn
  omega

theorem qAdd_le_add {a b c d : Q} (h1 : qLe a b) (h2 : qLe c d) : qLe (qAdd a c) (qAdd b d) := by
  unfold qLe qAdd at *
  dsimp only
  have h1' : (a.num * b.den) * (c.den * d.den) ≤ (b.num * a.den) * (c.den * d.den) :=
    Int.mul_le_mul_of_nonneg_right h1 (by have := Int.mul_pos c.den_pos d.den_pos; omega)
  have h2' : (c.num * d.den) * (a.den * b.den) ≤ (d.num * c.den) * (a.den * b.den) :=
    Int.mul_le_mul_of_nonneg_right h2 (by have := Int.mul_pos a.den_pos b.den_pos; omega)
  have e1 : (a.num * c.den) * (b.den * d.den) = (a.num * b.den) * (c.den * d.den) := by
    calc (a.num * c.den) * (b.den * d.den)
        = a.num * (c.den * (b.den * d.den)) := by rw [Int.mul_assoc]
      _ = a.num * (b.den * (c.den * d.den)) := by rw [Int.mul_left_comm c.den b.den d.den]
      _ = (a.num * b.den) * (c.den * d.den) := by rw [← Int.mul_assoc]
  have e2 : (c.num * a.den) * (b.den * d.den) = (c.num * d.den) * (a.den * b.den) := by
    calc (c.num * a.den) * (b.den * d.den)
        = (c.num * a.den) * (d.den * b.den) := by rw [Int.mul_comm b.den d.den]
      _ = c.num * (a.den * (d.den * b.den)) := by rw [Int.mul_assoc]
      _ = c.num * (d.den * (a.den * b.den)) := by rw [Int.mul_left_comm a.den d.den b.den]
      _ = (c.num * d.den) * (a.den * b.den) := by rw [← Int.mul_assoc]
  have e3 : (b.num * d.den) * (a.den * c.den) = (b.num * a.den) * (c.den * d.den) := by
    calc (b.num * d.den) * (a.den * c.den)
        = b.num * (d.den * (a.den * c.den)) := by rw [Int.mul_assoc]
      _ = b.num * (a.den * (d.den * c.den)) := by rw [Int.mul_left_comm d.den a.den c.den]
      _ = (b.num * a.den) * (c.den * d.den) := by rw [← Int.mul_assoc, Int.mul_comm d.den c.den]
  have e4 : (d.num * b.den) * (a.den * c.den) = (d.num * c.den) * (a.den * b.den) := by
    calc (d.num * b.den) * (a.den * c.den)
        = (d.num * b.den) * (c.den * a.den) := by rw [Int.mul_comm a.den c.den]
      _ = d.num * (b.den * (c.den * a.den)) := by rw [Int.mul_assoc]
      _ = d.num * (c.den * (b.den * a.den)) := by rw [Int.mul_left_comm b.den c.den a.den]
      _ = (d.num * c.den) * (a.den * b.den) := by rw [← Int.mul_assoc, Int.mul_comm b.den a.den]
  rw [Int.add_mul, Int.add_mul, e1, e2, e3, e4]
  omega

theorem qMul_le_mul_of_nonneg_left {c a b : Q} (hc : qLe qZero c) (hab : qLe a b) :
    qLe (qMul c a) (qMul c b) := by
  unfold qLe qZero qOfInt qMul at *
  dsimp only at *
  have hcn : 0 ≤ c.num := by omega
  have hcd : 0 ≤ c.den := Int.le_of_lt c.den_pos
  have h1 : (c.num * c.den) * (a.num * b.den) ≤ (c.num * c.den) * (b.num * a.den) :=
    Int.mul_le_mul_of_nonneg_left hab (Int.mul_nonneg hcn hcd)
  have e1 : (c.num * a.num) * (c.den * b.den) = (c.num * c.den) * (a.num * b.den) := by
    calc (c.num * a.num) * (c.den * b.den)
        = c.num * (a.num * (c.den * b.den)) := by rw [Int.mul_assoc]
      _ = c.num * (c.den * (a.num * b.den)) := by rw [Int.mul_left_comm a.num c.den b.den]
      _ = (c.num * c.den) * (a.num * b.den) := by rw [← Int.mul_assoc]
  have e2 : (c.num * b.num) * (c.den * a.den) = (c.num * c.den) * (b.num * a.den) := by
    calc (c.num * b.num) * (c.den * a.den)
        = c.num * (b.num * (c.den * a.den)) := by rw [Int.mul_assoc]
      _ = c.num * (c.den * (b.num * a.den)) := by rw [Int.mul_left_comm b.num c.den a.den]
      _ = (c.num * c.den) * (b.num * a.den) := by rw [← Int.mul_assoc]
  omega

theorem qMul_le_mul_of_nonneg_right {c a b : Q} (hc : qLe qZero c) (hab : qLe a b) :
    qLe (qMul a c) (qMul b c) := by
  have h := qMul_le_mul_of_nonneg_left hc hab
  exact qLe_trans (qLe_of_eq (qMul_comm a c)) (qLe_trans h (qLe_of_eq (qMul_comm c b)))

theorem qMul_inv_right (a : Q) (ha : a.num ≠ 0) : qEq (qMul a (qInv a ha)) qOne := by
  unfold qEq qMul qInv qOne qOfInt
  split
  · dsimp only
    rw [Int.mul_one, Int.one_mul, Int.mul_comm]
  · dsimp only
    rw [Int.mul_one, Int.one_mul, Int.mul_neg, Int.mul_neg, Int.mul_comm]

theorem qEq_reduce (a : Q) : qEq (qReduce a) a := by
  unfold qReduce
  dsimp only
  split
  · rename_i hg
    split
    · rename_i _hd'
      unfold qEq
      dsimp only
      have hgn : Nat.gcd a.num.natAbs a.den.toNat ∣ a.num.natAbs := Nat.gcd_dvd_left _ _
      have hgd : Nat.gcd a.num.natAbs a.den.toNat ∣ a.den.toNat := Nat.gcd_dvd_right _ _
      have hdvd_num : Int.ofNat (Nat.gcd a.num.natAbs a.den.toNat) ∣ a.num :=
        Int.ofNat_dvd_left.mpr hgn
      have hdvd_den : Int.ofNat (Nat.gcd a.num.natAbs a.den.toNat) ∣ a.den := by
        have hden_eq : Int.ofNat a.den.toNat = a.den := Int.toNat_of_nonneg (Int.le_of_lt a.den_pos)
        rw [← hden_eq]
        exact Int.ofNat_dvd.mpr hgd
      let gi := Int.ofNat (Nat.gcd a.num.natAbs a.den.toNat)
      have hgi_pos : 0 < gi := Int.ofNat_lt.mpr hg
      have hnum_mul : (a.num / gi) * gi = a.num := by
        rw [Int.mul_comm]
        exact Int.mul_ediv_cancel' hdvd_num
      have hden_mul : (a.den / gi) * gi = a.den := by
        rw [Int.mul_comm]
        exact Int.mul_ediv_cancel' hdvd_den
      have hcalc : ((a.num / gi) * a.den) * gi = (a.num * (a.den / gi)) * gi := by
        calc ((a.num / gi) * a.den) * gi
            = ((a.num / gi) * gi) * a.den := by rw [Int.mul_right_comm]
          _ = a.num * a.den := by rw [hnum_mul]
          _ = a.num * ((a.den / gi) * gi) := by rw [hden_mul]
          _ = (a.num * (a.den / gi)) * gi := by rw [← Int.mul_assoc]
      exact int_mul_right_cancel hgi_pos hcalc
    · exact qEq_refl a
  · exact qEq_refl a

/-! ### Exact Univariate Rational Polynomials (RatPoly) -/

/-- Univariate polynomial with exact rational coefficients `[a_0, a_1, ..., a_d]`. -/
abbrev RatPoly := List Q

/-- Horner evaluation of a rational polynomial at `z : Q`. -/
def polyEval : RatPoly → Q → Q
  | [], _ => qZero
  | c :: cs, z => qAdd c (qMul z (polyEval cs z))

/-- Exact polynomial addition (pure structural recursion on first argument). -/
def polyAdd : RatPoly → RatPoly → RatPoly
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => qAdd a b :: polyAdd p q

/-- Exact polynomial negation. -/
def polyNeg : RatPoly → RatPoly
  | [] => []
  | a :: p => qNeg a :: polyNeg p

/-- Exact polynomial subtraction. -/
def polySub (p q : RatPoly) : RatPoly := polyAdd p (polyNeg q)

/-- Scalar multiplication of a polynomial. -/
def polyScale (s : Q) : RatPoly → RatPoly
  | [] => []
  | a :: p => qMul s a :: polyScale s p

/-- Exact polynomial multiplication (Cauchy convolution). -/
def polyMul : RatPoly → RatPoly → RatPoly
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (qZero :: polyMul p q)

/-- Exact polynomial formal derivative `P'(z)`. -/
def polyDerivAux (k : Nat) : RatPoly → RatPoly
  | [] => []
  | a :: p => qMul (qOfInt (Int.ofNat k)) a :: polyDerivAux (k + 1) p

def polyDeriv : RatPoly → RatPoly
  | [] => []
  | _ :: p => polyDerivAux 1 p

/-- Coefficient lookup with zero padding beyond length. -/
def polyCoeff : RatPoly → Nat → Q
  | [], _ => qZero
  | a :: _, 0 => a
  | _ :: p, n + 1 => polyCoeff p n

/-- Decidable check that all coefficients of a polynomial are zero. -/
def polyIsZero : RatPoly → Bool
  | [] => true
  | a :: p => qEqb a qZero && polyIsZero p

/-- Decidable exact polynomial equality (pure structural recursion, ignoring trailing zeros). -/
def polyEqb : RatPoly → RatPoly → Bool
  | [], q => polyIsZero q
  | a :: p, [] => qEqb a qZero && polyIsZero p
  | a :: p, b :: q => qEqb a b && polyEqb p q

/-- Semantic polynomial equality up to trailing zeros. -/
def polyEq (p q : RatPoly) : Prop :=
  ∀ n : Nat, qEq (polyCoeff p n) (polyCoeff q n)

theorem polyEval_add (p q : RatPoly) (z : Q) :
    qEq (polyEval (polyAdd p q) z) (qAdd (polyEval p z) (polyEval q z)) := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => exact qEq_symm (qAdd_zero_left qZero)
    | cons b qs => exact qEq_symm (qAdd_zero_left (polyEval (b :: qs) z))
  | cons a ps ih =>
    cases q with
    | nil => exact qEq_symm (qAdd_zero_right (polyEval (a :: ps) z))
    | cons b qs =>
      simp only [polyAdd, polyEval]
      have hih := ih qs
      have hmul := qEq_mul_congr (qEq_refl z) hih
      have hdist := qMul_add z (polyEval ps z) (polyEval qs z)
      have hstep1 := qEq_add_congr (qEq_refl (qAdd a b)) (qEq_trans hmul hdist)
      -- Rearrange (a + b) + (z*P + z*Q) = (a + z*P) + (b + z*Q)
      refine qEq_trans hstep1 ?_
      let zp := qMul z (polyEval ps z)
      let zq := qMul z (polyEval qs z)
      have r1 := qAdd_assoc a b (qAdd zp zq)
      have r2 := qEq_add_congr (qEq_refl a) (qEq_symm (qAdd_assoc b zp zq))
      have r3 := qEq_add_congr (qEq_refl a) (qEq_add_congr (qAdd_comm b zp) (qEq_refl zq))
      have r4 := qEq_add_congr (qEq_refl a) (qAdd_assoc zp b zq)
      have r5 := qEq_symm (qAdd_assoc a zp (qAdd b zq))
      exact qEq_trans r1 (qEq_trans r2 (qEq_trans r3 (qEq_trans r4 r5)))

theorem polyEval_neg (p : RatPoly) (z : Q) :
    qEq (polyEval (polyNeg p) z) (qNeg (polyEval p z)) := by
  induction p with
  | nil =>
    unfold polyNeg polyEval qEq qNeg qZero qOfInt
    simp
  | cons a ps ih =>
    simp only [polyNeg, polyEval]
    have h1 := qEq_mul_congr (qEq_refl z) ih
    have h2 := qNeg_mul_right z (polyEval ps z)
    have h3 := qEq_add_congr (qEq_refl (qNeg a)) (qEq_trans h1 h2)
    refine qEq_trans h3 ?_
    unfold qEq qAdd qNeg
    dsimp only
    rw [Int.neg_mul, Int.neg_mul, Int.neg_add]

theorem polyEval_sub (p q : RatPoly) (z : Q) :
    qEq (polyEval (polySub p q) z) (qSub (polyEval p z) (polyEval q z)) := by
  unfold polySub qSub
  exact qEq_trans (polyEval_add p (polyNeg q) z) (qEq_add_congr (qEq_refl _) (polyEval_neg q z))

theorem polyEval_scale (s : Q) (p : RatPoly) (z : Q) :
    qEq (polyEval (polyScale s p) z) (qMul s (polyEval p z)) := by
  induction p with
  | nil =>
    exact qEq_symm (qMul_zero_right s)
  | cons a ps ih =>
    simp only [polyScale, polyEval]
    have h1 := qEq_mul_congr (qEq_refl z) ih
    have h2 : qEq (qMul z (qMul s (polyEval ps z))) (qMul s (qMul z (polyEval ps z))) := by
      have c1 := qEq_symm (qMul_assoc z s (polyEval ps z))
      have c2 := qEq_mul_congr (qMul_comm z s) (qEq_refl (polyEval ps z))
      have c3 := qMul_assoc s z (polyEval ps z)
      exact qEq_trans c1 (qEq_trans c2 c3)
    have h3 := qEq_add_congr (qEq_refl (qMul s a)) (qEq_trans h1 h2)
    exact qEq_trans h3 (qEq_symm (qMul_add s a (qMul z (polyEval ps z))))

theorem polyEval_mul (p q : RatPoly) (z : Q) :
    qEq (polyEval (polyMul p q) z) (qMul (polyEval p z) (polyEval q z)) := by
  induction p with
  | nil =>
    exact qEq_symm (qMul_zero_left (polyEval q z))
  | cons a ps ih =>
    simp only [polyMul, polyEval]
    have hadd := polyEval_add (polyScale a q) (qZero :: polyMul ps q) z
    have hsc := polyEval_scale a q z
    have hshift : qEq (polyEval (qZero :: polyMul ps q) z) (qMul (qMul z (polyEval ps z)) (polyEval q z)) := by
      simp only [polyEval]
      have hz := qAdd_zero_left (qMul z (polyEval (polyMul ps q) z))
      have hm := qEq_mul_congr (qEq_refl z) ih
      have ha := qEq_symm (qMul_assoc z (polyEval ps z) (polyEval q z))
      exact qEq_trans hz (qEq_trans hm ha)
    have hcomb := qEq_trans hadd (qEq_add_congr hsc hshift)
    exact qEq_trans hcomb (qEq_symm (qAdd_mul a (qMul z (polyEval ps z)) (polyEval q z)))

theorem polyIsZero_eval_sound (p : RatPoly) (h : polyIsZero p = true) (z : Q) :
    qEq (polyEval p z) qZero := by
  induction p with
  | nil => exact qEq_refl qZero
  | cons a ps ih =>
    simp only [polyIsZero, Bool.and_eq_true] at h
    have ha : qEq a qZero := (qEqb_true_iff a qZero).mp h.1
    have hps := ih h.2
    simp only [polyEval]
    have hm := qEq_trans (qEq_mul_congr (qEq_refl z) hps) (qMul_zero_right z)
    exact qEq_trans (qEq_add_congr ha hm) (qAdd_zero_left qZero)

theorem polyEqb_eval_sound (p q : RatPoly) (h : polyEqb p q = true) (z : Q) :
    qEq (polyEval p z) (polyEval q z) := by
  induction p generalizing q with
  | nil =>
    simp only [polyEqb] at h
    exact qEq_symm (polyIsZero_eval_sound q h z)
  | cons a ps ihp =>
    cases q with
    | nil =>
      simp only [polyEqb, Bool.and_eq_true] at h
      have ha : qEq a qZero := (qEqb_true_iff a qZero).mp h.1
      have hps := polyIsZero_eval_sound ps h.2 z
      simp only [polyEval]
      have hm := qEq_trans (qEq_mul_congr (qEq_refl z) hps) (qMul_zero_right z)
      exact qEq_trans (qEq_add_congr ha hm) (qAdd_zero_left qZero)
    | cons b qs =>
      simp only [polyEqb, Bool.and_eq_true] at h
      have hab : qEq a b := (qEqb_true_iff a b).mp h.1
      have htail := ihp qs h.2
      simp only [polyEval]
      exact qEq_add_congr hab (qEq_mul_congr (qEq_refl z) htail)

/-! ### Bellman Occupation Residual Checking & Signed l1 Contraction Uniqueness (PC1a) -/

/-- Decidable check that rational candidate `H(z) = P(z)/Q(z)` solves Bellman equation `A(z) H(z) = B(z)`. -/
def checkBellmanResidual (A B P Qp : RatPoly) : Bool :=
  polyEqb (polyMul A P) (polyMul B Qp)

/-- Soundness of exact polynomial Bellman residual checking: `A*P = B*Q` holds pointwise for every `z`. -/
theorem bellman_residual_sound (A B P Qp : RatPoly) (h : checkBellmanResidual A B P Qp = true) (z : Q) :
    qEq (qMul (polyEval A z) (polyEval P z)) (qMul (polyEval B z) (polyEval Qp z)) := by
  have hev := polyEqb_eval_sound (polyMul A P) (polyMul B Qp) h z
  exact qEq_trans (qEq_symm (polyEval_mul A P z)) (qEq_trans hev (polyEval_mul B Qp z))

/-- PC1a (Signed l1 Contraction Uniqueness):
    If `0 ≤ γ < 1`, `d ≥ 0`, `d ≤ γ * d`, and `0 ≤ exitErr ≤ d`, then `d = 0` and `exitErr = 0`. -/
theorem signed_l1_contraction_uniqueness
    (gamma d exitErr : Q)
    (hg0 : qLe qZero gamma) (hg1 : qLt gamma qOne)
    (hd0 : qLe qZero d) (hcontr : qLe d (qMul gamma d))
    (he0 : qLe qZero exitErr) (hed : qLe exitErr d) :
    qEq d qZero ∧ qEq exitErr qZero := by
  have hd_zero : qEq d qZero := by
    unfold qLe qLt qZero qOne qOfInt qMul qEq at *
    dsimp only at *
    have hdn : 0 ≤ d.num := by omega
    have hgn : 0 ≤ gamma.num := by omega
    have hglt : gamma.num < gamma.den := by omega
    have hgap : 0 < gamma.den - gamma.num := by omega
    -- From d.num * (gamma.den * d.den) <= (gamma.num * d.num) * d.den:
    -- (d.num * (gamma.den - gamma.num)) * d.den <= 0
    have hdiff : (d.num * (gamma.den - gamma.num)) * d.den ≤ 0 := by
      have eq1 : (d.num * (gamma.den - gamma.num)) * d.den =
                 d.num * (gamma.den * d.den) - (gamma.num * d.num) * d.den := by
        rw [Int.mul_sub, Int.sub_mul, Int.mul_assoc d.num gamma.den d.den, Int.mul_comm d.num gamma.num]
      omega
    have hprod : d.num * (gamma.den - gamma.num) ≤ 0 := by
      have h0 : 0 * d.den = 0 := Int.zero_mul _
      rw [← h0] at hdiff
      exact int_le_of_mul_pos_right d.den_pos hdiff
    by_cases hdpos : 0 < d.num
    · have hpos := Int.mul_pos hdpos hgap
      omega
    · have hd0' : d.num = 0 := by omega
      rw [hd0']
      simp
  have he_zero : qEq exitErr qZero :=
    qLe_antisymm (qLe_trans hed (qLe_of_eq hd_zero)) he0
  exact ⟨hd_zero, he_zero⟩

/-- Exact signed fixed-point exit-state agreement: any two signed l1 fixed points with
    contractive occupation operator `γ < 1` have identically equal exit distributions. -/
theorem signed_l1_exit_uniqueness
    (gamma normDiff exitDiff : Q)
    (hg0 : qLe qZero gamma) (hg1 : qLt gamma qOne)
    (hd0 : qLe qZero normDiff)
    (hfp : qLe normDiff (qMul gamma normDiff))
    (he0 : qLe qZero exitDiff)
    (hexit : qLe exitDiff normDiff) :
    qEq exitDiff qZero :=
  (signed_l1_contraction_uniqueness gamma normDiff exitDiff hg0 hg1 hd0 hfp he0 hexit).2

/-! ### Exact Power-Series Coefficient Recurrence & Oscillating Signed-l1 Witness (PC1b) -/

/-- Exact rational recurrence unrolling for `P(z) / Q(z)` when `Q(0) ≠ 0`:
    Computes `[c_0, c_1, ..., c_{N-1}]` satisfying `∑_{j=0}^k q_j c_{k-j} = p_k`. -/
def seriesDot (qtail : List Q) (revPrev : List Q) : Q :=
  match qtail, revPrev with
  | [], _ => qZero
  | _, [] => qZero
  | qj :: qs, ck :: cs => qAdd (qMul qj ck) (seriesDot qs cs)

def seriesUnrollAux (p : RatPoly) (q0 : Q) (hq0 : q0.num ≠ 0) (qtail : List Q)
    (k : Nat) (rem : Nat) (revAcc : List Q) : List Q :=
  match rem with
  | 0 => revAcc.reverse
  | r + 1 =>
    let pk := polyCoeff p k
    let rhs := qSub pk (seriesDot qtail revAcc)
    let ck := qReduce (qDiv rhs q0 hq0)
    seriesUnrollAux p q0 hq0 qtail (k + 1) r (ck :: revAcc)

def seriesUnroll (p q : RatPoly) (n : Nat) : Option (List Q) :=
  match q with
  | [] => none
  | q0 :: qtail =>
    if h : q0.num ≠ 0 then
      some (seriesUnrollAux p q0 h qtail 0 n [])
    else
      none

/-- Concrete oscillating signed-l1 denominator `Q_osc(z) = 4 - 2z + z^2` (PC1b). -/
def qOscPoly : RatPoly := [qOfInt 4, qOfInt (-2), qOfInt 1]

/-- Numerator `P_osc(z) = 1`. -/
def pOscPoly : RatPoly := [qOfInt 1]

/-- First 4 Taylor coefficients of `1 / (4 - 2z + z^2)`: `[1/4, 1/8, 0, -1/32]`. -/
def oscC0 : Q := mkQ 1 4 (by omega)
def oscC1 : Q := mkQ 1 8 (by omega)
def oscC2 : Q := qZero
def oscC3 : Q := mkQ (-1) 32 (by omega)

/-- PC1b: `1 / (4 - 2z + z^2)` satisfies the exact linear recurrence AND has strictly negative
    coefficient `c_3 = -1/32 < 0` (proving signed l1 strictly extends nonnegativity!). -/
theorem pc1b_oscillating_signed_negative_coeff :
    qEq (qMul (qOfInt 4) oscC0) qOne ∧
    qEq (qAdd (qMul (qOfInt 4) oscC1) (qMul (qOfInt (-2)) oscC0)) qZero ∧
    qEq (qAdd (qMul (qOfInt 4) oscC2) (qAdd (qMul (qOfInt (-2)) oscC1) oscC0)) qZero ∧
    qEq (qAdd (qMul (qOfInt 4) oscC3) (qAdd (qMul (qOfInt (-2)) oscC2) oscC1)) qZero ∧
    qLt oscC3 qZero := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ### Concrete Spurious-Pole Witnesses (BUG1a & BUG1b) -/

/-- BUG1a: Supercritical random walk (`p = 2/3, q = 1/3`) Bellman operator
    `A(z) = -1/3 + z - (2/3) z^2`, `B(z) = -z + z^2` (claiming fake `h_0 = 1`),
    solved algebraically by `H_fake(z) = 3z / (1 - 2z)` yet having a pole at `z = 1/2`
    strictly inside the closed unit disk `|z| ≤ 1`! -/
def bug1aA : RatPoly := [mkQ (-1) 3 (by omega), qOfInt 1, mkQ (-2) 3 (by omega)]
def bug1aB : RatPoly := [qZero, qOfInt (-1), qOfInt 1]
def bug1aPFake : RatPoly := [qZero, qOfInt 3]
def bug1aQFake : RatPoly := [qOfInt 1, qOfInt (-2)]
def bug1aPole : Q := mkQ 1 2 (by omega)

theorem bug1a_spurious_positive_pole_witness :
    checkBellmanResidual bug1aA bug1aB bug1aPFake bug1aQFake = true ∧
    qEq (polyEval bug1aQFake bug1aPole) qZero ∧
    qLt (qSq bug1aPole) qOne := by
  refine ⟨by decide, by decide, by decide⟩

/-- BUG1b: Unit-circle pole `Q(z) = 1 - z` vanishes at `z = 1` on `|z| = 1`
    (infinite expected runtime despite being analytic on the open unit disk). -/
def bug1bQUnit : RatPoly := [qOfInt 1, qOfInt (-1)]

theorem bug1b_unit_circle_pole_witness :
    qEq (polyEval bug1bQUnit qOne) qZero ∧ qEq (qSq qOne) qOne := by
  exact ⟨by decide, by decide⟩

end ProbCert
