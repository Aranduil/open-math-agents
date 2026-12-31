import OMAStatements.S_oeis_a285835_c2

import Mathlib

-- Proof by chalu72, from commit 878be34 of chalu72/open-math-agents.
-- Adapted to the corrected statement module.

namespace A285835Corrected
open OMA.S_oeis_a285835_c2 PowerSeries

/-- The local rule: bit `c + 2 s` of 107, where `s` is the number of ON neighbours. -/
def nx (c p q r s : Bool) : Bool :=
  Nat.testBit 107 (c.toNat + 2 * (p.toNat + q.toNat + r.toNat + s.toNat))

lemma state_succ (n : ℕ) (x y : ℤ) : cell 107 (n + 1) x y =
    nx (cell 107 n x y) (cell 107 n (x + 1) y) (cell 107 n (x - 1) y) (cell 107 n x (y + 1)) (cell 107 n x (y - 1)) := rfl

/-- Row 0: ON exactly at (0, 0). -/
def s0 (x y : ℤ) : Bool := decide (x = 0 ∧ y = 0)
/-- Row 1: all cells ON except (-1, 0), (0, -1), (0, 1), (1, 0). -/
def s1 (x y : ℤ) : Bool := decide (¬ ((x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = -1) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)))
/-- Row 2: ON exactly at (-1, -1), (-1, 1), (0, 0), (1, -1), (1, 1). -/
def s2 (x y : ℤ) : Bool := decide ((x = -1 ∧ y = -1) ∨ (x = -1 ∧ y = 1) ∨ (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = -1) ∨ (x = 1 ∧ y = 1))
/-- Row 3: all cells ON except (-2, -1), (-2, 1), (-1, -2), (-1, 2), (1, -2), (1, 2), (2, -1), (2, 1). -/
def s3 (x y : ℤ) : Bool := decide (¬ ((x = -2 ∧ y = -1) ∨ (x = -2 ∧ y = 1) ∨ (x = -1 ∧ y = -2) ∨ (x = -1 ∧ y = 2) ∨ (x = 1 ∧ y = -2) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = -1) ∨ (x = 2 ∧ y = 1)))
/-- Row 4: ON exactly at (-2, -2), (-2, 0), (-2, 2), (-1, -1), (-1, 1), (0, -2), (0, 2), (1, -1), (1, 1), (2, -2), (2, 0), (2, 2). -/
def s4 (x y : ℤ) : Bool := decide ((x = -2 ∧ y = -2) ∨ (x = -2 ∧ y = 0) ∨ (x = -2 ∧ y = 2) ∨ (x = -1 ∧ y = -1) ∨ (x = -1 ∧ y = 1) ∨ (x = 0 ∧ y = -2) ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = -1) ∨ (x = 1 ∧ y = 1) ∨ (x = 2 ∧ y = -2) ∨ (x = 2 ∧ y = 0) ∨ (x = 2 ∧ y = 2))
/-- Row 5: all cells ON except (-3, -2), (-3, 0), (-3, 2), (-2, -3), (-2, 3), (0, -3), (0, 3), (2, -3), (2, 3), (3, -2), (3, 0), (3, 2). -/
def s5 (x y : ℤ) : Bool := decide (¬ ((x = -3 ∧ y = -2) ∨ (x = -3 ∧ y = 0) ∨ (x = -3 ∧ y = 2) ∨ (x = -2 ∧ y = -3) ∨ (x = -2 ∧ y = 3) ∨ (x = 0 ∧ y = -3) ∨ (x = 0 ∧ y = 3) ∨ (x = 2 ∧ y = -3) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = -2) ∨ (x = 3 ∧ y = 0) ∨ (x = 3 ∧ y = 2)))
/-- Row 6: ON exactly at (-3, -3), (-3, -1), (-3, 1), (-3, 3), (-2, -2), (-2, 2), (-1, -3), (-1, 3), (1, -3), (1, 3), (2, -2), (2, 2), (3, -3), (3, -1), (3, 1), (3, 3). -/
def s6 (x y : ℤ) : Bool := decide ((x = -3 ∧ y = -3) ∨ (x = -3 ∧ y = -1) ∨ (x = -3 ∧ y = 1) ∨ (x = -3 ∧ y = 3) ∨ (x = -2 ∧ y = -2) ∨ (x = -2 ∧ y = 2) ∨ (x = -1 ∧ y = -3) ∨ (x = -1 ∧ y = 3) ∨ (x = 1 ∧ y = -3) ∨ (x = 1 ∧ y = 3) ∨ (x = 2 ∧ y = -2) ∨ (x = 2 ∧ y = 2) ∨ (x = 3 ∧ y = -3) ∨ (x = 3 ∧ y = -1) ∨ (x = 3 ∧ y = 1) ∨ (x = 3 ∧ y = 3))
/-- Row 7: all cells ON except (-4, -3), (-4, -1), (-4, 1), (-4, 3), (-3, -4), (-3, 0), (-3, 4), (-2, -1), (-2, 1), (-1, -4), (-1, -2), (-1, 2), (-1, 4), (0, -3), (0, 3), (1, -4), (1, -2), (1, 2), (1, 4), (2, -1), (2, 1), (3, -4), (3, 0), (3, 4), (4, -3), (4, -1), (4, 1), (4, 3). -/
def s7 (x y : ℤ) : Bool := decide (¬ ((x = -4 ∧ y = -3) ∨ (x = -4 ∧ y = -1) ∨ (x = -4 ∧ y = 1) ∨ (x = -4 ∧ y = 3) ∨ (x = -3 ∧ y = -4) ∨ (x = -3 ∧ y = 0) ∨ (x = -3 ∧ y = 4) ∨ (x = -2 ∧ y = -1) ∨ (x = -2 ∧ y = 1) ∨ (x = -1 ∧ y = -4) ∨ (x = -1 ∧ y = -2) ∨ (x = -1 ∧ y = 2) ∨ (x = -1 ∧ y = 4) ∨ (x = 0 ∧ y = -3) ∨ (x = 0 ∧ y = 3) ∨ (x = 1 ∧ y = -4) ∨ (x = 1 ∧ y = -2) ∨ (x = 1 ∧ y = 2) ∨ (x = 1 ∧ y = 4) ∨ (x = 2 ∧ y = -1) ∨ (x = 2 ∧ y = 1) ∨ (x = 3 ∧ y = -4) ∨ (x = 3 ∧ y = 0) ∨ (x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = -3) ∨ (x = 4 ∧ y = -1) ∨ (x = 4 ∧ y = 1) ∨ (x = 4 ∧ y = 3)))

lemma far_s0 (x y : ℤ) (h : x ≤ -1 ∨ 1 ≤ x ∨ y ≤ -1 ∨ 1 ≤ y) : s0 x y = false :=
  decide_eq_false (by omega)

lemma far_s1 (x y : ℤ) (h : x ≤ -2 ∨ 2 ≤ x ∨ y ≤ -2 ∨ 2 ≤ y) : s1 x y = true :=
  decide_eq_true (by omega)

lemma far_s2 (x y : ℤ) (h : x ≤ -2 ∨ 2 ≤ x ∨ y ≤ -2 ∨ 2 ≤ y) : s2 x y = false :=
  decide_eq_false (by omega)

lemma far_s3 (x y : ℤ) (h : x ≤ -3 ∨ 3 ≤ x ∨ y ≤ -3 ∨ 3 ≤ y) : s3 x y = true :=
  decide_eq_true (by omega)

lemma far_s4 (x y : ℤ) (h : x ≤ -3 ∨ 3 ≤ x ∨ y ≤ -3 ∨ 3 ≤ y) : s4 x y = false :=
  decide_eq_false (by omega)

lemma far_s5 (x y : ℤ) (h : x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y) : s5 x y = true :=
  decide_eq_true (by omega)

lemma far_s6 (x y : ℤ) (h : x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y) : s6 x y = false :=
  decide_eq_false (by omega)

lemma far_s7 (x y : ℤ) (h : x ≤ -5 ∨ 5 ≤ x ∨ y ≤ -5 ∨ 5 ≤ y) : s7 x y = true :=
  decide_eq_true (by omega)

lemma step_s0 (x y : ℤ) :
    nx (s0 x y) (s0 (x + 1) y) (s0 (x - 1) y) (s0 x (y + 1)) (s0 x (y - 1)) = s1 x y := by
  rcases (by omega : (x ≤ -2 ∨ 2 ≤ x ∨ y ≤ -2 ∨ 2 ≤ y) ∨
      (-1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1)) with h | ⟨h1, h2, h3, h4⟩
  · rw [far_s0 x y (by omega), far_s0 (x + 1) y (by omega), far_s0 (x - 1) y (by omega), far_s0 x (y + 1) (by omega), far_s0 x (y - 1) (by omega),
      far_s1 x y (by omega)]
    decide
  · interval_cases x <;> interval_cases y <;> decide

lemma step_s1 (x y : ℤ) :
    nx (s1 x y) (s1 (x + 1) y) (s1 (x - 1) y) (s1 x (y + 1)) (s1 x (y - 1)) = s2 x y := by
  rcases (by omega : (x ≤ -3 ∨ 3 ≤ x ∨ y ≤ -3 ∨ 3 ≤ y) ∨
      (-2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2)) with h | ⟨h1, h2, h3, h4⟩
  · rw [far_s1 x y (by omega), far_s1 (x + 1) y (by omega), far_s1 (x - 1) y (by omega), far_s1 x (y + 1) (by omega), far_s1 x (y - 1) (by omega),
      far_s2 x y (by omega)]
    decide
  · interval_cases x <;> interval_cases y <;> decide

lemma step_s2 (x y : ℤ) :
    nx (s2 x y) (s2 (x + 1) y) (s2 (x - 1) y) (s2 x (y + 1)) (s2 x (y - 1)) = s3 x y := by
  rcases (by omega : (x ≤ -3 ∨ 3 ≤ x ∨ y ≤ -3 ∨ 3 ≤ y) ∨
      (-2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2)) with h | ⟨h1, h2, h3, h4⟩
  · rw [far_s2 x y (by omega), far_s2 (x + 1) y (by omega), far_s2 (x - 1) y (by omega), far_s2 x (y + 1) (by omega), far_s2 x (y - 1) (by omega),
      far_s3 x y (by omega)]
    decide
  · interval_cases x <;> interval_cases y <;> decide

lemma step_s3 (x y : ℤ) :
    nx (s3 x y) (s3 (x + 1) y) (s3 (x - 1) y) (s3 x (y + 1)) (s3 x (y - 1)) = s4 x y := by
  rcases (by omega : (x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y) ∨
      (-3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3)) with h | ⟨h1, h2, h3, h4⟩
  · rw [far_s3 x y (by omega), far_s3 (x + 1) y (by omega), far_s3 (x - 1) y (by omega), far_s3 x (y + 1) (by omega), far_s3 x (y - 1) (by omega),
      far_s4 x y (by omega)]
    decide
  · interval_cases x <;> interval_cases y <;> decide

lemma step_s4 (x y : ℤ) :
    nx (s4 x y) (s4 (x + 1) y) (s4 (x - 1) y) (s4 x (y + 1)) (s4 x (y - 1)) = s5 x y := by
  rcases (by omega : (x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y) ∨
      (-3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3)) with h | ⟨h1, h2, h3, h4⟩
  · rw [far_s4 x y (by omega), far_s4 (x + 1) y (by omega), far_s4 (x - 1) y (by omega), far_s4 x (y + 1) (by omega), far_s4 x (y - 1) (by omega),
      far_s5 x y (by omega)]
    decide
  · interval_cases x <;> interval_cases y <;> decide

lemma step_s5 (x y : ℤ) :
    nx (s5 x y) (s5 (x + 1) y) (s5 (x - 1) y) (s5 x (y + 1)) (s5 x (y - 1)) = s6 x y := by
  rcases (by omega : (x ≤ -5 ∨ 5 ≤ x ∨ y ≤ -5 ∨ 5 ≤ y) ∨
      (-4 ≤ x ∧ x ≤ 4 ∧ -4 ≤ y ∧ y ≤ 4)) with h | ⟨h1, h2, h3, h4⟩
  · rw [far_s5 x y (by omega), far_s5 (x + 1) y (by omega), far_s5 (x - 1) y (by omega), far_s5 x (y + 1) (by omega), far_s5 x (y - 1) (by omega),
      far_s6 x y (by omega)]
    decide
  · interval_cases x <;> interval_cases y <;> decide

lemma step_s6 (x y : ℤ) :
    nx (s6 x y) (s6 (x + 1) y) (s6 (x - 1) y) (s6 x (y + 1)) (s6 x (y - 1)) = s7 x y := by
  rcases (by omega : (x ≤ -5 ∨ 5 ≤ x ∨ y ≤ -5 ∨ 5 ≤ y) ∨
      (-4 ≤ x ∧ x ≤ 4 ∧ -4 ≤ y ∧ y ≤ 4)) with h | ⟨h1, h2, h3, h4⟩
  · rw [far_s6 x y (by omega), far_s6 (x + 1) y (by omega), far_s6 (x - 1) y (by omega), far_s6 x (y + 1) (by omega), far_s6 x (y - 1) (by omega),
      far_s7 x y (by omega)]
    decide
  · interval_cases x <;> interval_cases y <;> decide

lemma st0 : cell 107 0 = s0 := by
  funext x y
  rfl

lemma st1 : cell 107 1 = s1 := by
  funext x y
  rw [state_succ, st0]
  exact step_s0 x y

lemma st2 : cell 107 2 = s2 := by
  funext x y
  rw [state_succ, st1]
  exact step_s1 x y

lemma st3 : cell 107 3 = s3 := by
  funext x y
  rw [state_succ, st2]
  exact step_s2 x y

lemma st4 : cell 107 4 = s4 := by
  funext x y
  rw [state_succ, st3]
  exact step_s3 x y

lemma st5 : cell 107 5 = s5 := by
  funext x y
  rw [state_succ, st4]
  exact step_s4 x y

lemma st6 : cell 107 6 = s6 := by
  funext x y
  rw [state_succ, st5]
  exact step_s5 x y

lemma st7 : cell 107 7 = s7 := by
  funext x y
  rw [state_succ, st6]
  exact step_s6 x y

/-- Even rows `2k`, `k ≥ 4`: the ON cells are the cells of the square `|x|, |y| ≤ k` with `x + y` even,
except the origin. -/
def PE (k x y : ℤ) : Prop :=
  -k ≤ x ∧ x ≤ k ∧ -k ≤ y ∧ y ≤ k ∧ (x + y) % 2 = 0 ∧ ¬ (x = 0 ∧ y = 0)
/-- Odd rows `2k + 1`, `k ≥ 4`: the OFF cells are the cells with `x + y` odd that lie on the boundary of
the square `|x|, |y| ≤ k + 1`, or inside the square `|x|, |y| ≤ k - 1` but are not adjacent to the origin. -/
def QO (k x y : ℤ) : Prop :=
  (x + y) % 2 = 1 ∧
    ((-k - 1 ≤ x ∧ x ≤ k + 1 ∧ -k - 1 ≤ y ∧ y ≤ k + 1 ∧
        (x = k + 1 ∨ x = -k - 1 ∨ y = k + 1 ∨ y = -k - 1)) ∨
      (-k + 1 ≤ x ∧ x ≤ k - 1 ∧ -k + 1 ≤ y ∧ y ≤ k - 1 ∧
        ¬ (x = 0 ∧ (y = 1 ∨ y = -1)) ∧ ¬ (y = 0 ∧ (x = 1 ∨ x = -1))))
instance (k x y : ℤ) : Decidable (PE k x y) := by unfold PE; infer_instance
instance (k x y : ℤ) : Decidable (QO k x y) := by unfold QO; infer_instance
def sE (k x y : ℤ) : Bool := decide (PE k x y)
def sO (k x y : ℤ) : Bool := decide (¬ QO k x y)

lemma stepEO_0 (k x y : ℤ) (hk : 4 ≤ k) (hx : x ≤ -k - 2) :
    nx (decide (PE k x y)) (decide (PE k (x + 1) y)) (decide (PE k (x - 1) y)) (decide (PE k x (y + 1))) (decide (PE k x (y - 1))) = decide (¬ QO k x y) := by
  have hy : (y ≤ -k - 2 ∨ y = -k - 1 ∨ y = -k ∨ (-k < y ∧ y ≤ -2) ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ (2 ≤ y ∧ y < k) ∨ y = k ∨ y = k + 1 ∨ k + 2 ≤ y) := by omega
  have hp : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
  · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
      decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
    decide

lemma stepEO_1 (k x y : ℤ) (hk : 4 ≤ k) (hx : x = -k - 1) :
    nx (decide (PE k x y)) (decide (PE k (x + 1) y)) (decide (PE k (x - 1) y)) (decide (PE k x (y + 1))) (decide (PE k x (y - 1))) = decide (¬ QO k x y) := by
  have hy : (y ≤ -k - 2 ∨ y = -k - 1 ∨ y = k + 1 ∨ k + 2 ≤ y) ∨ (y = -k ∨ y = k) ∨ ((-k < y ∧ y ≤ -2) ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ (2 ≤ y ∧ y < k)) := by omega
  have hp : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
  rcases hy with hy | hy | hy
  · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
      decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
    decide
  · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
      decide_eq_true (show PE k (x + 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
      decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega)]
    decide
  · rcases hp with hp | hp
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_true (show PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega)]
      decide

lemma stepEO_2 (k x y : ℤ) (hk : 4 ≤ k) (hx : x = -k) :
    nx (decide (PE k x y)) (decide (PE k (x + 1) y)) (decide (PE k (x - 1) y)) (decide (PE k x (y + 1))) (decide (PE k x (y - 1))) = decide (¬ QO k x y) := by
  have hy : (y ≤ -k - 2 ∨ k + 2 ≤ y) ∨ y = -k - 1 ∨ (y = -k ∨ y = k) ∨ ((-k < y ∧ y ≤ -2) ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ (2 ≤ y ∧ y < k)) ∨ y = k + 1 := by omega
  have hp : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
  rcases hy with hy | hy | hy | hy | hy
  · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
      decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
    decide
  · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
      decide_eq_true (show PE k x (y + 1) by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
      decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega)]
    decide
  · rw [decide_eq_true (show PE k x y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
      decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
    decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_true (show PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_true (show PE k x (y + 1) by unfold PE; omega),
        decide_eq_true (show PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
  · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
      decide_eq_true (show PE k x (y - 1) by unfold PE; omega),
      decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega)]
    decide

lemma stepEO_3 (k x y : ℤ) (hk : 4 ≤ k) (hx : -k < x ∧ x ≤ -2) :
    nx (decide (PE k x y)) (decide (PE k (x + 1) y)) (decide (PE k (x - 1) y)) (decide (PE k x (y + 1))) (decide (PE k x (y - 1))) = decide (¬ QO k x y) := by
  have hy : (y ≤ -k - 2 ∨ k + 2 ≤ y) ∨ y = -k - 1 ∨ y = -k ∨ ((-k < y ∧ y ≤ -2) ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ (2 ≤ y ∧ y < k)) ∨ y = k ∨ y = k + 1 := by omega
  have hp : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
  rcases hy with hy | hy | hy | hy | hy | hy
  · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
      decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
    decide
  · rcases hp with hp | hp
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_true (show PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_true (show PE k (x + 1) y by unfold PE; omega),
        decide_eq_true (show PE k (x - 1) y by unfold PE; omega),
        decide_eq_true (show PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_true (show PE k (x + 1) y by unfold PE; omega),
        decide_eq_true (show PE k (x - 1) y by unfold PE; omega),
        decide_eq_true (show PE k x (y + 1) by unfold PE; omega),
        decide_eq_true (show PE k x (y - 1) by unfold PE; omega),
        decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_true (show PE k (x + 1) y by unfold PE; omega),
        decide_eq_true (show PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_true (show PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_true (show PE k x (y - 1) by unfold PE; omega),
        decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega)]
      decide

lemma stepEO_4 (k x y : ℤ) (hk : 4 ≤ k) (hx : x = -1) :
    nx (decide (PE k x y)) (decide (PE k (x + 1) y)) (decide (PE k (x - 1) y)) (decide (PE k x (y + 1))) (decide (PE k x (y - 1))) = decide (¬ QO k x y) := by
  have hy : (y ≤ -k - 2 ∨ k + 2 ≤ y) ∨ y = -k - 1 ∨ y = -k ∨ ((-k < y ∧ y ≤ -2) ∨ (2 ≤ y ∧ y < k)) ∨ (y = -1 ∨ y = 1) ∨ y = 0 ∨ y = k ∨ y = k + 1 := by omega
  have hp : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
  rcases hy with hy | hy | hy | hy | hy | hy | hy | hy
  · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
      decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
    decide
  · rcases hp with hp | hp
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_true (show PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_true (show PE k (x + 1) y by unfold PE; omega),
        decide_eq_true (show PE k (x - 1) y by unfold PE; omega),
        decide_eq_true (show PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_true (show PE k (x + 1) y by unfold PE; omega),
        decide_eq_true (show PE k (x - 1) y by unfold PE; omega),
        decide_eq_true (show PE k x (y + 1) by unfold PE; omega),
        decide_eq_true (show PE k x (y - 1) by unfold PE; omega),
        decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega)]
      decide
  · rw [decide_eq_true (show PE k x y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
      decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
    decide
  · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
      decide_eq_true (show PE k (x - 1) y by unfold PE; omega),
      decide_eq_true (show PE k x (y + 1) by unfold PE; omega),
      decide_eq_true (show PE k x (y - 1) by unfold PE; omega),
      decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
    decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_true (show PE k (x + 1) y by unfold PE; omega),
        decide_eq_true (show PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_true (show PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_true (show PE k x (y - 1) by unfold PE; omega),
        decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega)]
      decide

lemma stepEO_5 (k x y : ℤ) (hk : 4 ≤ k) (hx : x = 0) :
    nx (decide (PE k x y)) (decide (PE k (x + 1) y)) (decide (PE k (x - 1) y)) (decide (PE k x (y + 1))) (decide (PE k x (y - 1))) = decide (¬ QO k x y) := by
  have hy : (y ≤ -k - 2 ∨ y = 0 ∨ k + 2 ≤ y) ∨ y = -k - 1 ∨ y = -k ∨ ((-k < y ∧ y ≤ -2) ∨ (2 ≤ y ∧ y < k)) ∨ y = -1 ∨ y = 1 ∨ y = k ∨ y = k + 1 := by omega
  have hp : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
  rcases hy with hy | hy | hy | hy | hy | hy | hy | hy
  · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
      decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
    decide
  · rcases hp with hp | hp
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_true (show PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_true (show PE k (x + 1) y by unfold PE; omega),
        decide_eq_true (show PE k (x - 1) y by unfold PE; omega),
        decide_eq_true (show PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_true (show PE k (x + 1) y by unfold PE; omega),
        decide_eq_true (show PE k (x - 1) y by unfold PE; omega),
        decide_eq_true (show PE k x (y + 1) by unfold PE; omega),
        decide_eq_true (show PE k x (y - 1) by unfold PE; omega),
        decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega)]
      decide
  · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
      decide_eq_true (show PE k (x + 1) y by unfold PE; omega),
      decide_eq_true (show PE k (x - 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
      decide_eq_true (show PE k x (y - 1) by unfold PE; omega),
      decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
    decide
  · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
      decide_eq_true (show PE k (x + 1) y by unfold PE; omega),
      decide_eq_true (show PE k (x - 1) y by unfold PE; omega),
      decide_eq_true (show PE k x (y + 1) by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
      decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
    decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_true (show PE k (x + 1) y by unfold PE; omega),
        decide_eq_true (show PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_true (show PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_true (show PE k x (y - 1) by unfold PE; omega),
        decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega)]
      decide

lemma stepEO_6 (k x y : ℤ) (hk : 4 ≤ k) (hx : x = 1) :
    nx (decide (PE k x y)) (decide (PE k (x + 1) y)) (decide (PE k (x - 1) y)) (decide (PE k x (y + 1))) (decide (PE k x (y - 1))) = decide (¬ QO k x y) := by
  have hy : (y ≤ -k - 2 ∨ k + 2 ≤ y) ∨ y = -k - 1 ∨ y = -k ∨ ((-k < y ∧ y ≤ -2) ∨ (2 ≤ y ∧ y < k)) ∨ (y = -1 ∨ y = 1) ∨ y = 0 ∨ y = k ∨ y = k + 1 := by omega
  have hp : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
  rcases hy with hy | hy | hy | hy | hy | hy | hy | hy
  · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
      decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
    decide
  · rcases hp with hp | hp
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_true (show PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_true (show PE k (x + 1) y by unfold PE; omega),
        decide_eq_true (show PE k (x - 1) y by unfold PE; omega),
        decide_eq_true (show PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_true (show PE k (x + 1) y by unfold PE; omega),
        decide_eq_true (show PE k (x - 1) y by unfold PE; omega),
        decide_eq_true (show PE k x (y + 1) by unfold PE; omega),
        decide_eq_true (show PE k x (y - 1) by unfold PE; omega),
        decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega)]
      decide
  · rw [decide_eq_true (show PE k x y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
      decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
    decide
  · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
      decide_eq_true (show PE k (x + 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
      decide_eq_true (show PE k x (y + 1) by unfold PE; omega),
      decide_eq_true (show PE k x (y - 1) by unfold PE; omega),
      decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
    decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_true (show PE k (x + 1) y by unfold PE; omega),
        decide_eq_true (show PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_true (show PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_true (show PE k x (y - 1) by unfold PE; omega),
        decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega)]
      decide

lemma stepEO_7 (k x y : ℤ) (hk : 4 ≤ k) (hx : 2 ≤ x ∧ x < k) :
    nx (decide (PE k x y)) (decide (PE k (x + 1) y)) (decide (PE k (x - 1) y)) (decide (PE k x (y + 1))) (decide (PE k x (y - 1))) = decide (¬ QO k x y) := by
  have hy : (y ≤ -k - 2 ∨ k + 2 ≤ y) ∨ y = -k - 1 ∨ y = -k ∨ ((-k < y ∧ y ≤ -2) ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ (2 ≤ y ∧ y < k)) ∨ y = k ∨ y = k + 1 := by omega
  have hp : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
  rcases hy with hy | hy | hy | hy | hy | hy
  · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
      decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
    decide
  · rcases hp with hp | hp
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_true (show PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_true (show PE k (x + 1) y by unfold PE; omega),
        decide_eq_true (show PE k (x - 1) y by unfold PE; omega),
        decide_eq_true (show PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_true (show PE k (x + 1) y by unfold PE; omega),
        decide_eq_true (show PE k (x - 1) y by unfold PE; omega),
        decide_eq_true (show PE k x (y + 1) by unfold PE; omega),
        decide_eq_true (show PE k x (y - 1) by unfold PE; omega),
        decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_true (show PE k (x + 1) y by unfold PE; omega),
        decide_eq_true (show PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_true (show PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_true (show PE k x (y - 1) by unfold PE; omega),
        decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega)]
      decide

lemma stepEO_8 (k x y : ℤ) (hk : 4 ≤ k) (hx : x = k) :
    nx (decide (PE k x y)) (decide (PE k (x + 1) y)) (decide (PE k (x - 1) y)) (decide (PE k x (y + 1))) (decide (PE k x (y - 1))) = decide (¬ QO k x y) := by
  have hy : (y ≤ -k - 2 ∨ k + 2 ≤ y) ∨ y = -k - 1 ∨ (y = -k ∨ y = k) ∨ ((-k < y ∧ y ≤ -2) ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ (2 ≤ y ∧ y < k)) ∨ y = k + 1 := by omega
  have hp : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
  rcases hy with hy | hy | hy | hy | hy
  · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
      decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
    decide
  · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
      decide_eq_true (show PE k x (y + 1) by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
      decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega)]
    decide
  · rw [decide_eq_true (show PE k x y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
      decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
    decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_true (show PE k (x - 1) y by unfold PE; omega),
        decide_eq_true (show PE k x (y + 1) by unfold PE; omega),
        decide_eq_true (show PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
  · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
      decide_eq_true (show PE k x (y - 1) by unfold PE; omega),
      decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega)]
    decide

lemma stepEO_9 (k x y : ℤ) (hk : 4 ≤ k) (hx : x = k + 1) :
    nx (decide (PE k x y)) (decide (PE k (x + 1) y)) (decide (PE k (x - 1) y)) (decide (PE k x (y + 1))) (decide (PE k x (y - 1))) = decide (¬ QO k x y) := by
  have hy : (y ≤ -k - 2 ∨ y = -k - 1 ∨ y = k + 1 ∨ k + 2 ≤ y) ∨ (y = -k ∨ y = k) ∨ ((-k < y ∧ y ≤ -2) ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ (2 ≤ y ∧ y < k)) := by omega
  have hp : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
  rcases hy with hy | hy | hy
  · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
      decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
    decide
  · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
      decide_eq_true (show PE k (x - 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
      decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega)]
    decide
  · rcases hp with hp | hp
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
      decide
    · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
        decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
        decide_eq_true (show PE k (x - 1) y by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
        decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
        decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega)]
      decide

lemma stepEO_10 (k x y : ℤ) (hk : 4 ≤ k) (hx : k + 2 ≤ x) :
    nx (decide (PE k x y)) (decide (PE k (x + 1) y)) (decide (PE k (x - 1) y)) (decide (PE k x (y + 1))) (decide (PE k x (y - 1))) = decide (¬ QO k x y) := by
  have hy : (y ≤ -k - 2 ∨ y = -k - 1 ∨ y = -k ∨ (-k < y ∧ y ≤ -2) ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ (2 ≤ y ∧ y < k) ∨ y = k ∨ y = k + 1 ∨ k + 2 ≤ y) := by omega
  have hp : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
  · rw [decide_eq_false (show ¬ PE k x y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x + 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k (x - 1) y by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y + 1) by unfold PE; omega),
      decide_eq_false (show ¬ PE k x (y - 1) by unfold PE; omega),
      decide_eq_true (show ¬ QO k x y by unfold QO; omega)]
    decide

lemma stepEO (k x y : ℤ) (hk : 4 ≤ k) :
    nx (sE k x y) (sE k (x + 1) y) (sE k (x - 1) y) (sE k x (y + 1)) (sE k x (y - 1)) = sO k x y := by
  have hx : x ≤ -k - 2 ∨ x = -k - 1 ∨ x = -k ∨ (-k < x ∧ x ≤ -2) ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x < k) ∨ x = k ∨ x = k + 1 ∨ k + 2 ≤ x := by omega
  rcases hx with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx
  · exact stepEO_0 k x y hk hx
  · exact stepEO_1 k x y hk hx
  · exact stepEO_2 k x y hk hx
  · exact stepEO_3 k x y hk hx
  · exact stepEO_4 k x y hk hx
  · exact stepEO_5 k x y hk hx
  · exact stepEO_6 k x y hk hx
  · exact stepEO_7 k x y hk hx
  · exact stepEO_8 k x y hk hx
  · exact stepEO_9 k x y hk hx
  · exact stepEO_10 k x y hk hx

lemma stepOE_0 (k x y : ℤ) (hk : 4 ≤ k) (hx : x ≤ -k - 3) :
    nx (decide (¬ QO k x y)) (decide (¬ QO k (x + 1) y)) (decide (¬ QO k (x - 1) y)) (decide (¬ QO k x (y + 1))) (decide (¬ QO k x (y - 1))) = decide (PE (k + 1) x y) := by
  have hy : (y ≤ -k - 3 ∨ y = -k - 2 ∨ y = -k - 1 ∨ y = -k ∨ y = -k + 1 ∨ (-k + 2 ≤ y ∧ y ≤ -3) ∨ y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ (3 ≤ y ∧ y ≤ k - 2) ∨ y = k - 1 ∨ y = k ∨ y = k + 1 ∨ y = k + 2 ∨ k + 3 ≤ y) := by omega
  have hp : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
    decide

lemma stepOE_1 (k x y : ℤ) (hk : 4 ≤ k) (hx : x = -k - 2) :
    nx (decide (¬ QO k x y)) (decide (¬ QO k (x + 1) y)) (decide (¬ QO k (x - 1) y)) (decide (¬ QO k x (y + 1))) (decide (¬ QO k x (y - 1))) = decide (PE (k + 1) x y) := by
  have hy : (y ≤ -k - 3 ∨ y = -k - 2 ∨ y = -k - 1 ∨ y = -k + 1 ∨ y = k - 1 ∨ y = k + 1 ∨ y = k + 2 ∨ k + 3 ≤ y) ∨ (y = -k ∨ y = k) ∨ ((-k + 2 ≤ y ∧ y ≤ -3) ∨ y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ (3 ≤ y ∧ y ≤ k - 2)) := by omega
  have hp : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
  rcases hy with hy | hy | hy
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
    decide
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
    decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide

lemma stepOE_2 (k x y : ℤ) (hk : 4 ≤ k) (hx : x = -k - 1) :
    nx (decide (¬ QO k x y)) (decide (¬ QO k (x + 1) y)) (decide (¬ QO k (x - 1) y)) (decide (¬ QO k x (y + 1))) (decide (¬ QO k x (y - 1))) = decide (PE (k + 1) x y) := by
  have hy : (y ≤ -k - 3 ∨ y = -k - 2 ∨ y = k + 2 ∨ k + 3 ≤ y) ∨ y = -k - 1 ∨ (y = -k ∨ y = k) ∨ (y = -k + 1 ∨ y = k - 1) ∨ ((-k + 2 ≤ y ∧ y ≤ -3) ∨ y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ (3 ≤ y ∧ y ≤ k - 2)) ∨ y = k + 1 := by omega
  have hp : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
  rcases hy with hy | hy | hy | hy | hy | hy
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
    decide
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
    decide
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
    decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
    decide

lemma stepOE_3 (k x y : ℤ) (hk : 4 ≤ k) (hx : x = -k) :
    nx (decide (¬ QO k x y)) (decide (¬ QO k (x + 1) y)) (decide (¬ QO k (x - 1) y)) (decide (¬ QO k x (y + 1))) (decide (¬ QO k x (y - 1))) = decide (PE (k + 1) x y) := by
  have hy : (y ≤ -k - 3 ∨ y = -k + 1 ∨ y = k - 1 ∨ k + 3 ≤ y) ∨ y = -k - 2 ∨ (y = -k - 1 ∨ y = k + 1) ∨ y = -k ∨ ((-k + 2 ≤ y ∧ y ≤ -3) ∨ y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ (3 ≤ y ∧ y ≤ k - 2)) ∨ y = k ∨ y = k + 2 := by omega
  have hp : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
  rcases hy with hy | hy | hy | hy | hy | hy | hy
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
    decide
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
    decide
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
    decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
    decide
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
    decide

lemma stepOE_4 (k x y : ℤ) (hk : 4 ≤ k) (hx : x = -k + 1) :
    nx (decide (¬ QO k x y)) (decide (¬ QO k (x + 1) y)) (decide (¬ QO k (x - 1) y)) (decide (¬ QO k x (y + 1))) (decide (¬ QO k x (y - 1))) = decide (PE (k + 1) x y) := by
  have hy : (y ≤ -k - 3 ∨ y = -k - 2 ∨ y = -k ∨ y = k ∨ y = k + 2 ∨ k + 3 ≤ y) ∨ (y = -k - 1 ∨ y = k + 1) ∨ y = -k + 1 ∨ ((-k + 2 ≤ y ∧ y ≤ -3) ∨ y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ (3 ≤ y ∧ y ≤ k - 2)) ∨ y = k - 1 := by omega
  have hp : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
  rcases hy with hy | hy | hy | hy | hy
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
    decide
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
    decide
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
    decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
    decide

lemma stepOE_5 (k x y : ℤ) (hk : 4 ≤ k) (hx : -k + 2 ≤ x ∧ x ≤ -3) :
    nx (decide (¬ QO k x y)) (decide (¬ QO k (x + 1) y)) (decide (¬ QO k (x - 1) y)) (decide (¬ QO k x (y + 1))) (decide (¬ QO k x (y - 1))) = decide (PE (k + 1) x y) := by
  have hy : (y ≤ -k - 3 ∨ k + 3 ≤ y) ∨ y = -k - 2 ∨ (y = -k - 1 ∨ y = k + 1) ∨ (y = -k ∨ y = k) ∨ y = -k + 1 ∨ ((-k + 2 ≤ y ∧ y ≤ -3) ∨ y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ (3 ≤ y ∧ y ≤ k - 2)) ∨ y = k - 1 ∨ y = k + 2 := by omega
  have hp : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
  rcases hy with hy | hy | hy | hy | hy | hy | hy | hy
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
    decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide

lemma stepOE_6 (k x y : ℤ) (hk : 4 ≤ k) (hx : x = -2) :
    nx (decide (¬ QO k x y)) (decide (¬ QO k (x + 1) y)) (decide (¬ QO k (x - 1) y)) (decide (¬ QO k x (y + 1))) (decide (¬ QO k x (y - 1))) = decide (PE (k + 1) x y) := by
  have hy : (y ≤ -k - 3 ∨ k + 3 ≤ y) ∨ y = -k - 2 ∨ (y = -k - 1 ∨ y = k + 1) ∨ (y = -k ∨ y = k) ∨ y = -k + 1 ∨ ((-k + 2 ≤ y ∧ y ≤ -3) ∨ (3 ≤ y ∧ y ≤ k - 2)) ∨ (y = -2 ∨ y = 2) ∨ (y = -1 ∨ y = 1) ∨ y = 0 ∨ y = k - 1 ∨ y = k + 2 := by omega
  have hp : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
  rcases hy with hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
    decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
    decide
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
    decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide

lemma stepOE_7 (k x y : ℤ) (hk : 4 ≤ k) (hx : x = -1) :
    nx (decide (¬ QO k x y)) (decide (¬ QO k (x + 1) y)) (decide (¬ QO k (x - 1) y)) (decide (¬ QO k x (y + 1))) (decide (¬ QO k x (y - 1))) = decide (PE (k + 1) x y) := by
  have hy : (y ≤ -k - 3 ∨ y = 0 ∨ k + 3 ≤ y) ∨ y = -k - 2 ∨ (y = -k - 1 ∨ y = k + 1) ∨ (y = -k ∨ y = k) ∨ y = -k + 1 ∨ ((-k + 2 ≤ y ∧ y ≤ -3) ∨ (3 ≤ y ∧ y ≤ k - 2)) ∨ (y = -2 ∨ y = 2) ∨ y = -1 ∨ y = 1 ∨ y = k - 1 ∨ y = k + 2 := by omega
  have hp : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
  rcases hy with hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
    decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
    decide
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
    decide
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
    decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide

lemma stepOE_8 (k x y : ℤ) (hk : 4 ≤ k) (hx : x = 0) :
    nx (decide (¬ QO k x y)) (decide (¬ QO k (x + 1) y)) (decide (¬ QO k (x - 1) y)) (decide (¬ QO k x (y + 1))) (decide (¬ QO k x (y - 1))) = decide (PE (k + 1) x y) := by
  have hy : (y ≤ -k - 3 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ k + 3 ≤ y) ∨ y = -k - 2 ∨ (y = -k - 1 ∨ y = k + 1) ∨ (y = -k ∨ y = k) ∨ y = -k + 1 ∨ ((-k + 2 ≤ y ∧ y ≤ -3) ∨ (3 ≤ y ∧ y ≤ k - 2)) ∨ y = -2 ∨ y = 2 ∨ y = k - 1 ∨ y = k + 2 := by omega
  have hp : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
  rcases hy with hy | hy | hy | hy | hy | hy | hy | hy | hy | hy
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
    decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
    decide
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
    decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide

lemma stepOE_9 (k x y : ℤ) (hk : 4 ≤ k) (hx : x = 1) :
    nx (decide (¬ QO k x y)) (decide (¬ QO k (x + 1) y)) (decide (¬ QO k (x - 1) y)) (decide (¬ QO k x (y + 1))) (decide (¬ QO k x (y - 1))) = decide (PE (k + 1) x y) := by
  have hy : (y ≤ -k - 3 ∨ y = 0 ∨ k + 3 ≤ y) ∨ y = -k - 2 ∨ (y = -k - 1 ∨ y = k + 1) ∨ (y = -k ∨ y = k) ∨ y = -k + 1 ∨ ((-k + 2 ≤ y ∧ y ≤ -3) ∨ (3 ≤ y ∧ y ≤ k - 2)) ∨ (y = -2 ∨ y = 2) ∨ y = -1 ∨ y = 1 ∨ y = k - 1 ∨ y = k + 2 := by omega
  have hp : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
  rcases hy with hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
    decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
    decide
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
    decide
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
    decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide

lemma stepOE_10 (k x y : ℤ) (hk : 4 ≤ k) (hx : x = 2) :
    nx (decide (¬ QO k x y)) (decide (¬ QO k (x + 1) y)) (decide (¬ QO k (x - 1) y)) (decide (¬ QO k x (y + 1))) (decide (¬ QO k x (y - 1))) = decide (PE (k + 1) x y) := by
  have hy : (y ≤ -k - 3 ∨ k + 3 ≤ y) ∨ y = -k - 2 ∨ (y = -k - 1 ∨ y = k + 1) ∨ (y = -k ∨ y = k) ∨ y = -k + 1 ∨ ((-k + 2 ≤ y ∧ y ≤ -3) ∨ (3 ≤ y ∧ y ≤ k - 2)) ∨ (y = -2 ∨ y = 2) ∨ (y = -1 ∨ y = 1) ∨ y = 0 ∨ y = k - 1 ∨ y = k + 2 := by omega
  have hp : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
  rcases hy with hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
    decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
    decide
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
    decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide

lemma stepOE_11 (k x y : ℤ) (hk : 4 ≤ k) (hx : 3 ≤ x ∧ x ≤ k - 2) :
    nx (decide (¬ QO k x y)) (decide (¬ QO k (x + 1) y)) (decide (¬ QO k (x - 1) y)) (decide (¬ QO k x (y + 1))) (decide (¬ QO k x (y - 1))) = decide (PE (k + 1) x y) := by
  have hy : (y ≤ -k - 3 ∨ k + 3 ≤ y) ∨ y = -k - 2 ∨ (y = -k - 1 ∨ y = k + 1) ∨ (y = -k ∨ y = k) ∨ y = -k + 1 ∨ ((-k + 2 ≤ y ∧ y ≤ -3) ∨ y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ (3 ≤ y ∧ y ≤ k - 2)) ∨ y = k - 1 ∨ y = k + 2 := by omega
  have hp : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
  rcases hy with hy | hy | hy | hy | hy | hy | hy | hy
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
    decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide

lemma stepOE_12 (k x y : ℤ) (hk : 4 ≤ k) (hx : x = k - 1) :
    nx (decide (¬ QO k x y)) (decide (¬ QO k (x + 1) y)) (decide (¬ QO k (x - 1) y)) (decide (¬ QO k x (y + 1))) (decide (¬ QO k x (y - 1))) = decide (PE (k + 1) x y) := by
  have hy : (y ≤ -k - 3 ∨ y = -k - 2 ∨ y = -k ∨ y = k ∨ y = k + 2 ∨ k + 3 ≤ y) ∨ (y = -k - 1 ∨ y = k + 1) ∨ y = -k + 1 ∨ ((-k + 2 ≤ y ∧ y ≤ -3) ∨ y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ (3 ≤ y ∧ y ≤ k - 2)) ∨ y = k - 1 := by omega
  have hp : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
  rcases hy with hy | hy | hy | hy | hy
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
    decide
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
    decide
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
    decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
    decide

lemma stepOE_13 (k x y : ℤ) (hk : 4 ≤ k) (hx : x = k) :
    nx (decide (¬ QO k x y)) (decide (¬ QO k (x + 1) y)) (decide (¬ QO k (x - 1) y)) (decide (¬ QO k x (y + 1))) (decide (¬ QO k x (y - 1))) = decide (PE (k + 1) x y) := by
  have hy : (y ≤ -k - 3 ∨ y = -k + 1 ∨ y = k - 1 ∨ k + 3 ≤ y) ∨ y = -k - 2 ∨ (y = -k - 1 ∨ y = k + 1) ∨ y = -k ∨ ((-k + 2 ≤ y ∧ y ≤ -3) ∨ y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ (3 ≤ y ∧ y ≤ k - 2)) ∨ y = k ∨ y = k + 2 := by omega
  have hp : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
  rcases hy with hy | hy | hy | hy | hy | hy | hy
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
    decide
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
    decide
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
    decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
    decide
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
    decide

lemma stepOE_14 (k x y : ℤ) (hk : 4 ≤ k) (hx : x = k + 1) :
    nx (decide (¬ QO k x y)) (decide (¬ QO k (x + 1) y)) (decide (¬ QO k (x - 1) y)) (decide (¬ QO k x (y + 1))) (decide (¬ QO k x (y - 1))) = decide (PE (k + 1) x y) := by
  have hy : (y ≤ -k - 3 ∨ y = -k - 2 ∨ y = k + 2 ∨ k + 3 ≤ y) ∨ y = -k - 1 ∨ (y = -k ∨ y = k) ∨ (y = -k + 1 ∨ y = k - 1) ∨ ((-k + 2 ≤ y ∧ y ≤ -3) ∨ y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ (3 ≤ y ∧ y ≤ k - 2)) ∨ y = k + 1 := by omega
  have hp : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
  rcases hy with hy | hy | hy | hy | hy | hy
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
    decide
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
    decide
  · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
    decide
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
    decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_false (show ¬ ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_true (show PE (k + 1) x y by unfold PE; omega)]
    decide

lemma stepOE_15 (k x y : ℤ) (hk : 4 ≤ k) (hx : x = k + 2) :
    nx (decide (¬ QO k x y)) (decide (¬ QO k (x + 1) y)) (decide (¬ QO k (x - 1) y)) (decide (¬ QO k x (y + 1))) (decide (¬ QO k x (y - 1))) = decide (PE (k + 1) x y) := by
  have hy : (y ≤ -k - 3 ∨ y = -k - 2 ∨ y = -k - 1 ∨ y = -k + 1 ∨ y = k - 1 ∨ y = k + 1 ∨ y = k + 2 ∨ k + 3 ≤ y) ∨ (y = -k ∨ y = k) ∨ ((-k + 2 ≤ y ∧ y ≤ -3) ∨ y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ (3 ≤ y ∧ y ≤ k - 2)) := by omega
  have hp : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
  rcases hy with hy | hy | hy
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
    decide
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
    decide
  · rcases hp with hp | hp
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_false (show ¬ ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide
    · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
        decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
        decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
      decide

lemma stepOE_16 (k x y : ℤ) (hk : 4 ≤ k) (hx : k + 3 ≤ x) :
    nx (decide (¬ QO k x y)) (decide (¬ QO k (x + 1) y)) (decide (¬ QO k (x - 1) y)) (decide (¬ QO k x (y + 1))) (decide (¬ QO k x (y - 1))) = decide (PE (k + 1) x y) := by
  have hy : (y ≤ -k - 3 ∨ y = -k - 2 ∨ y = -k - 1 ∨ y = -k ∨ y = -k + 1 ∨ (-k + 2 ≤ y ∧ y ≤ -3) ∨ y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ (3 ≤ y ∧ y ≤ k - 2) ∨ y = k - 1 ∨ y = k ∨ y = k + 1 ∨ y = k + 2 ∨ k + 3 ≤ y) := by omega
  have hp : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
  · rw [decide_eq_true (show ¬ QO k x y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x + 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k (x - 1) y by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y + 1) by unfold QO; omega),
      decide_eq_true (show ¬ QO k x (y - 1) by unfold QO; omega),
      decide_eq_false (show ¬ PE (k + 1) x y by unfold PE; omega)]
    decide

lemma stepOE (k x y : ℤ) (hk : 4 ≤ k) :
    nx (sO k x y) (sO k (x + 1) y) (sO k (x - 1) y) (sO k x (y + 1)) (sO k x (y - 1)) = sE (k + 1) x y := by
  have hx : x ≤ -k - 3 ∨ x = -k - 2 ∨ x = -k - 1 ∨ x = -k ∨ x = -k + 1 ∨ (-k + 2 ≤ x ∧ x ≤ -3) ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ (3 ≤ x ∧ x ≤ k - 2) ∨ x = k - 1 ∨ x = k ∨ x = k + 1 ∨ x = k + 2 ∨ k + 3 ≤ x := by omega
  rcases hx with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx
  · exact stepOE_0 k x y hk hx
  · exact stepOE_1 k x y hk hx
  · exact stepOE_2 k x y hk hx
  · exact stepOE_3 k x y hk hx
  · exact stepOE_4 k x y hk hx
  · exact stepOE_5 k x y hk hx
  · exact stepOE_6 k x y hk hx
  · exact stepOE_7 k x y hk hx
  · exact stepOE_8 k x y hk hx
  · exact stepOE_9 k x y hk hx
  · exact stepOE_10 k x y hk hx
  · exact stepOE_11 k x y hk hx
  · exact stepOE_12 k x y hk hx
  · exact stepOE_13 k x y hk hx
  · exact stepOE_14 k x y hk hx
  · exact stepOE_15 k x y hk hx
  · exact stepOE_16 k x y hk hx

/-- Row 8 is the first row of the growing pattern. -/
lemma step_s7_E (x y : ℤ) :
    nx (s7 x y) (s7 (x + 1) y) (s7 (x - 1) y) (s7 x (y + 1)) (s7 x (y - 1)) = sE 4 x y := by
  rcases (by omega : (x ≤ -6 ∨ 6 ≤ x ∨ y ≤ -6 ∨ 6 ≤ y) ∨
      (-5 ≤ x ∧ x ≤ 5 ∧ -5 ≤ y ∧ y ≤ 5)) with h | ⟨h1, h2, h3, h4⟩
  · rw [far_s7 x y (by omega), far_s7 (x + 1) y (by omega), far_s7 (x - 1) y (by omega), far_s7 x (y + 1) (by omega), far_s7 x (y - 1) (by omega),
      show sE 4 x y = false from decide_eq_false (by unfold PE; omega)]
    decide
  · interval_cases x <;> interval_cases y <;> decide

lemma st8 (x y : ℤ) : cell 107 8 x y = sE 4 x y := by
  rw [state_succ, st7]
  exact step_s7_E x y

/-- From row 8 on: the checkerboard square grows by one cell every two rows. -/
lemma rows (j : ℕ) : (∀ x y : ℤ, cell 107 (2 * j + 8) x y = sE ((j : ℤ) + 4) x y) ∧
    (∀ x y : ℤ, cell 107 (2 * j + 8 + 1) x y = sO ((j : ℤ) + 4) x y) := by
  induction j with
  | zero =>
    have hE : ∀ x y : ℤ, cell 107 (2 * 0 + 8) x y = sE (((0 : ℕ) : ℤ) + 4) x y := by
      intro x y
      show cell 107 8 x y = _
      rw [st8]
      norm_num
    refine ⟨hE, ?_⟩
    intro x y
    rw [state_succ, hE, hE, hE, hE, hE]
    exact stepEO _ x y (by norm_num)
  | succ j ih =>
    have hE : ∀ x y : ℤ, cell 107 (2 * (j + 1) + 8) x y = sE (((j + 1 : ℕ) : ℤ) + 4) x y := by
      intro x y
      have e : 2 * (j + 1) + 8 = (2 * j + 8 + 1) + 1 := by ring
      rw [e, state_succ, ih.2, ih.2, ih.2, ih.2, ih.2]
      have e2 : ((j + 1 : ℕ) : ℤ) + 4 = ((j : ℤ) + 4) + 1 := by push_cast; ring
      rw [e2]
      exact stepOE _ x y (by omega)
    refine ⟨hE, ?_⟩
    intro x y
    rw [state_succ, hE, hE, hE, hE, hE]
    exact stepEO _ x y (by push_cast; omega)

lemma geo (N : ℕ) : ∑ k ∈ Finset.range N, 2 ^ k + 1 = 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

lemma geo_rev (n : ℕ) : ∑ i ∈ Finset.range (n + 1), 2 ^ (n - i) + 1 = 2 ^ (n + 1) := by
  have h : ∑ i ∈ Finset.range (n + 1), 2 ^ (n - i) = ∑ k ∈ Finset.range (n + 1), 2 ^ k := by
    rw [← Finset.sum_range_reflect (fun k => 2 ^ k) (n + 1)]
    rfl
  rw [h]
  exact geo (n + 1)

/-- The same digit sum in the natural numbers. -/
def dN (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), if cell 107 n k k then 2 ^ (n - k) else 0

lemma a_eq (n : ℕ) : a n = (dN n : ℤ) := by
  unfold a dN
  push_cast
  rfl

/-- The digit at place `i` (from the left) of the `n + 1`-digit string `01...10...0` with `J` ones. -/
def seg (n J i : ℕ) : ℕ := if 1 ≤ i ∧ i ≤ J then 2 ^ (n - i) else 0

lemma segA (n J m : ℕ) (h : m ≤ J) (hn : m ≤ n) :
    ∑ i ∈ Finset.range (m + 1), seg n J i + 2 ^ (n - m) = 2 ^ n := by
  induction m with
  | zero => simp [seg]
  | succ m ih =>
    have e : seg n J (m + 1) = 2 ^ (n - (m + 1)) := by
      unfold seg
      rw [if_pos ⟨by omega, h⟩]
    have h2 := ih (by omega) (by omega)
    have e2 : 2 ^ (n - m) = 2 * 2 ^ (n - (m + 1)) := by
      have x : n - m = (n - (m + 1)) + 1 := by omega
      rw [x, pow_succ]
      ring
    rw [Finset.sum_range_succ, e]
    omega

lemma segB (n J d : ℕ) (hn : J ≤ n) :
    ∑ i ∈ Finset.range (J + d + 1), seg n J i + 2 ^ (n - J) = 2 ^ n := by
  induction d with
  | zero => exact segA n J J le_rfl hn
  | succ d ih =>
    have e : J + (d + 1) + 1 = (J + d + 1) + 1 := by ring
    have e2 : seg n J (J + d + 1) = 0 := by
      unfold seg
      rw [if_neg (by omega)]
    rw [e, Finset.sum_range_succ, e2, add_zero]
    exact ih

/-- Even rows from row 8 on: on the diagonal exactly the cells `(c, c)` with `1 ≤ |c| ≤ n / 2` are ON. -/
lemma diagE (j i : ℕ) : cell 107 (2 * j + 8) (i : ℤ) (i : ℤ) = decide (1 ≤ i ∧ i ≤ j + 4) := by
  rw [(rows j).1]
  unfold sE
  rw [decide_eq_decide]
  unfold PE
  omega

/-- Odd rows from row 9 on: the whole diagonal is ON. -/
lemma diagO (j i : ℕ) : cell 107 (2 * j + 8 + 1) (i : ℤ) (i : ℤ) = true := by
  rw [(rows j).2]
  unfold sO
  exact decide_eq_true (by unfold QO; omega)

lemma dE (j : ℕ) : dN (2 * j + 8) + 2 ^ (j + 4) = 2 ^ (2 * j + 8) := by
  unfold dN
  have e : ∀ i ∈ Finset.range (2 * j + 8 + 1),
      (if cell 107 (2 * j + 8) (i : ℤ) (i : ℤ) then 2 ^ (2 * j + 8 - i) else 0) = seg (2 * j + 8) (j + 4) i := by
    intro i _
    rw [diagE j i]
    show _ = if 1 ≤ i ∧ i ≤ j + 4 then 2 ^ (2 * j + 8 - i) else 0
    by_cases hc : 1 ≤ i ∧ i ≤ j + 4
    · rw [if_pos (decide_eq_true hc), if_pos hc]
    · rw [if_neg (fun hh => hc (of_decide_eq_true hh)), if_neg hc]
  rw [Finset.sum_congr rfl e]
  have h := segB (2 * j + 8) (j + 4) (j + 4) (by omega)
  have x : j + 4 + (j + 4) + 1 = 2 * j + 8 + 1 := by ring
  have x2 : 2 * j + 8 - (j + 4) = j + 4 := by omega
  rw [x, x2] at h
  exact h

lemma dO (j : ℕ) : dN (2 * j + 8 + 1) + 1 = 2 ^ (2 * j + 8 + 1 + 1) := by
  unfold dN
  have e : ∀ i ∈ Finset.range (2 * j + 8 + 1 + 1),
      (if cell 107 (2 * j + 8 + 1) (i : ℤ) (i : ℤ) then 2 ^ (2 * j + 8 + 1 - i) else 0) = 2 ^ (2 * j + 8 + 1 - i) := by
    intro i _
    rw [diagO j i, if_pos (rfl : true = true)]
  rw [Finset.sum_congr rfl e]
  exact geo_rev (2 * j + 8 + 1)

lemma d0 : dN 0 = 1 := by decide
lemma d1 : dN 1 = 3 := by
  unfold dN
  rw [st1]
  decide
lemma d2 : dN 2 = 6 := by
  unfold dN
  rw [st2]
  decide
lemma d3 : dN 3 = 15 := by
  unfold dN
  rw [st3]
  decide
lemma d4 : dN 4 = 12 := by
  unfold dN
  rw [st4]
  decide
lemma d5 : dN 5 = 63 := by
  unfold dN
  rw [st5]
  decide
lemma d6 : dN 6 = 24 := by
  unfold dN
  rw [st6]
  decide
lemma d7 : dN 7 = 255 := by
  unfold dN
  rw [st7]
  decide
lemma d8 : dN 8 = 240 := by
  have h := dE 0
  norm_num at h
  omega
lemma d9 : dN 9 = 1023 := by
  have h := dO 0
  norm_num at h
  omega
lemma d10 : dN 10 = 992 := by
  have h := dE 1
  norm_num at h
  omega
lemma d11 : dN 11 = 4095 := by
  have h := dO 1
  norm_num at h
  omega
lemma d12 : dN 12 = 4032 := by
  have h := dE 2
  norm_num at h
  omega
lemma a0 : a 0 = 1 := by
  rw [a_eq, d0]
  norm_num
lemma a1 : a 1 = 3 := by
  rw [a_eq, d1]
  norm_num
lemma a2 : a 2 = 6 := by
  rw [a_eq, d2]
  norm_num
lemma a3 : a 3 = 15 := by
  rw [a_eq, d3]
  norm_num
lemma a4 : a 4 = 12 := by
  rw [a_eq, d4]
  norm_num
lemma a5 : a 5 = 63 := by
  rw [a_eq, d5]
  norm_num
lemma a6 : a 6 = 24 := by
  rw [a_eq, d6]
  norm_num
lemma a7 : a 7 = 255 := by
  rw [a_eq, d7]
  norm_num
lemma a8 : a 8 = 240 := by
  rw [a_eq, d8]
  norm_num
lemma a9 : a 9 = 1023 := by
  rw [a_eq, d9]
  norm_num
lemma a10 : a 10 = 992 := by
  rw [a_eq, d10]
  norm_num
lemma a11 : a 11 = 4095 := by
  rw [a_eq, d11]
  norm_num
lemma a12 : a 12 = 4032 := by
  rw [a_eq, d12]
  norm_num

/-- The odd rows from row 7 on. -/
lemma dO' (j : ℕ) : dN (2 * j + 7) + 1 = 2 ^ (2 * j + 8) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · show dN 7 + 1 = 2 ^ 8
    rw [d7]
    norm_num
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact dO i

lemma rec_big (m : ℕ) : a (m + 13) = 7 * a (m + 11) - 14 * a (m + 9) + 8 * a (m + 7) := by
  rw [a_eq, a_eq, a_eq, a_eq]
  rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
  · have h1 : dN (2 * i + 13) + 1 = 64 * 2 ^ (2 * i + 8) := by
      have h := dO' (i + 3)
      have z : 2 * (i + 3) + 7 = 2 * i + 13 := by ring
      have e : 2 ^ (2 * (i + 3) + 8) = 64 * 2 ^ (2 * i + 8) := by ring
      rw [z, e] at h
      exact h
    have h2 : dN (2 * i + 11) + 1 = 16 * 2 ^ (2 * i + 8) := by
      have h := dO' (i + 2)
      have z : 2 * (i + 2) + 7 = 2 * i + 11 := by ring
      have e : 2 ^ (2 * (i + 2) + 8) = 16 * 2 ^ (2 * i + 8) := by ring
      rw [z, e] at h
      exact h
    have h3 : dN (2 * i + 9) + 1 = 4 * 2 ^ (2 * i + 8) := by
      have h := dO' (i + 1)
      have z : 2 * (i + 1) + 7 = 2 * i + 9 := by ring
      have e : 2 ^ (2 * (i + 1) + 8) = 4 * 2 ^ (2 * i + 8) := by ring
      rw [z, e] at h
      exact h
    have h4 : dN (2 * i + 7) + 1 = 2 ^ (2 * i + 8) := dO' i
    omega
  · have h1 : dN (2 * i + 1 + 13) + 8 * 2 ^ (i + 4) = 64 * 2 ^ (2 * i + 8) := by
      have h := dE (i + 3)
      have z : 2 * (i + 3) + 8 = 2 * i + 1 + 13 := by ring
      have e : 2 ^ (i + 3 + 4) = 8 * 2 ^ (i + 4) := by ring
      have e' : 2 ^ (2 * i + 1 + 13) = 64 * 2 ^ (2 * i + 8) := by ring
      rw [z, e, e'] at h
      exact h
    have h2 : dN (2 * i + 1 + 11) + 4 * 2 ^ (i + 4) = 16 * 2 ^ (2 * i + 8) := by
      have h := dE (i + 2)
      have z : 2 * (i + 2) + 8 = 2 * i + 1 + 11 := by ring
      have e : 2 ^ (i + 2 + 4) = 4 * 2 ^ (i + 4) := by ring
      have e' : 2 ^ (2 * i + 1 + 11) = 16 * 2 ^ (2 * i + 8) := by ring
      rw [z, e, e'] at h
      exact h
    have h3 : dN (2 * i + 1 + 9) + 2 * 2 ^ (i + 4) = 4 * 2 ^ (2 * i + 8) := by
      have h := dE (i + 1)
      have z : 2 * (i + 1) + 8 = 2 * i + 1 + 9 := by ring
      have e : 2 ^ (i + 1 + 4) = 2 * 2 ^ (i + 4) := by ring
      have e' : 2 ^ (2 * i + 1 + 9) = 4 * 2 ^ (2 * i + 8) := by ring
      rw [z, e, e'] at h
      exact h
    have h4 : dN (2 * i + 1 + 7) + 2 ^ (i + 4) = 2 ^ (2 * i + 8) := by
      have h := dE i
      have z : 2 * i + 8 = 2 * i + 1 + 7 := by ring
      rw [z] at h
      have e' : 2 ^ (2 * i + 1 + 7) = 2 ^ (2 * i + 8) := by ring
      rw [e'] at h
      exact h
    omega

end A285835Corrected

open OMA.S_oeis_a285835_c2 A285835Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a285835_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c) :=
      fun c _ => (map_ofNat C c).symm
    have h1 : ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 2 * X ^ 2) : ℚ⟦X⟧) =
        1 - C 7 * X ^ 2 + C 14 * X ^ 4 - C 8 * X ^ 6 := by
      rw [← hC 7, ← hC 14, ← hC 8]
      ring
    have h2 : (1 + 3 * X - X ^ 2 - 6 * X ^ 3 - 16 * X ^ 4 + 16 * X ^ 6 + 192 * X ^ 8 - 448 * X ^ 10 + 256 * X ^ 12 : ℚ⟦X⟧) =
        1 + C 3 * X ^ 1 - X ^ 2 - C 6 * X ^ 3 - C 16 * X ^ 4 + C 16 * X ^ 6 + C 192 * X ^ 8 - C 448 * X ^ 10 + C 256 * X ^ 12 := by
      rw [← hC 3, ← hC 6, ← hC 16, ← hC 192, ← hC 448, ← hC 256]
      ring
    rw [h1, h2, mul_sub, mul_add, mul_sub, mul_one,
      mul_left_comm (mk (fun n => (a n : ℚ))) (C 7) (X ^ 2),
      mul_left_comm (mk (fun n => (a n : ℚ))) (C 14) (X ^ 4),
      mul_left_comm (mk (fun n => (a n : ℚ))) (C 8) (X ^ 6)]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_C, coeff_X_pow,
      coeff_mk]
    rcases Nat.lt_or_ge n 13 with h | h
    · interval_cases n <;> norm_num [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
      have e1 : m + 13 - 2 = m + 11 := by omega
      have e2 : m + 13 - 4 = m + 9 := by omega
      have e3 : m + 13 - 6 = m + 7 := by omega
      have hr := rec_big m
      have hq : ((a (m + 13) : ℤ) : ℚ) = ((7 * a (m + 11) - 14 * a (m + 9) + 8 * a (m + 7) : ℤ) : ℚ) := by rw [hr]
      push_cast at hq
      simp only [e1, e2, e3]
      simp
      linarith
  · intro n hn he
    obtain ⟨c, rfl⟩ := he
    obtain ⟨j, rfl⟩ : ∃ j, c = j + 4 := ⟨c - 4, by omega⟩
    have z : j + 4 + (j + 4) = 2 * j + 8 := by ring
    have x : (2 * j + 8) / 2 = j + 4 := by omega
    rw [z, x, a_eq]
    have h := dE j
    have hq : ((dN (2 * j + 8) + 2 ^ (j + 4) : ℕ) : ℚ) = ((2 ^ (2 * j + 8) : ℕ) : ℚ) := by rw [h]
    push_cast at hq ⊢
    linarith
  · intro n hn ho
    obtain ⟨c, rfl⟩ := ho
    obtain ⟨j, rfl⟩ : ∃ j, c = j + 3 := ⟨c - 3, by omega⟩
    have z : 2 * (j + 3) + 1 = 2 * j + 7 := by ring
    rw [z, a_eq]
    have h := dO' j
    have hq : ((dN (2 * j + 7) + 1 : ℕ) : ℚ) = ((2 ^ (2 * j + 8) : ℕ) : ℚ) := by rw [h]
    push_cast at hq ⊢
    linarith
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
    have e1 : m + 13 - 2 = m + 11 := by omega
    have e2 : m + 13 - 4 = m + 9 := by omega
    have e3 : m + 13 - 6 = m + 7 := by omega
    rw [e1, e2, e3]
    exact_mod_cast rec_big m
