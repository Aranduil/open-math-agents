import OMAStatements.S_oeis_a282871_c2

import Mathlib

-- Adapted from chalu72, commit 4b92714, under Apache-2.0.
-- Updated statement references for the corrected edition.
-- Source: https://github.com/chalu72/open-math-agents/blob/4b92714/proofs/oeis-a282871.lean


namespace A282871Corrected
open OMA.S_oeis_a282871_c2 PowerSeries

/-- The local rule: bit `c + 2 s` of 617, where `s` is the number of ON neighbours. -/
def nx (c l r d u : Bool) : Bool :=
  Nat.testBit 617 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

lemma q_succ (n : ℕ) (x y : ℤ) : state (n + 1) x y =
    nx (state n x y) (state n (x - 1) y) (state n (x + 1) y) (state n x (y - 1))
      (state n x (y + 1)) := rfl

lemma q_zero (x y : ℤ) : state 0 x y = decide (x = 0 ∧ y = 0) := rfl

/-- Light cone: from step 1 on, every cell outside the diamond `|x| + |y| ≤ n` is ON. -/
lemma q_far0 (n : ℕ) : ∀ x y : ℤ,
    (((n + 1 : ℕ) : ℤ) < x + y ∨ ((n + 1 : ℕ) : ℤ) < x - y ∨ ((n + 1 : ℕ) : ℤ) < y - x ∨
      ((n + 1 : ℕ) : ℤ) < -x - y) → state (n + 1) x y = true := by
  induction n with
  | zero =>
    intro x y h
    rw [q_succ, q_zero, q_zero, q_zero, q_zero, q_zero,
      decide_eq_false (show ¬ (x = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ (x - 1 = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ (x + 1 = 0 ∧ y = 0) by omega),
      decide_eq_false (show ¬ (x = 0 ∧ y - 1 = 0) by omega),
      decide_eq_false (show ¬ (x = 0 ∧ y + 1 = 0) by omega)]
    decide
  | succ n ih =>
    intro x y h
    rw [q_succ, ih x y (by omega), ih (x - 1) y (by omega), ih (x + 1) y (by omega),
      ih x (y - 1) (by omega), ih x (y + 1) (by omega)]
    decide

lemma q_far (t : ℕ) (ht : 1 ≤ t) : ∀ x y : ℤ,
    ((t : ℤ) < x + y ∨ (t : ℤ) < x - y ∨ (t : ℤ) < y - x ∨ (t : ℤ) < -x - y) →
    state t x y = true := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  exact q_far0 n

/-- The pattern is symmetric under the reflection `y ↦ -y`. -/
lemma q_symY (n : ℕ) : ∀ x y : ℤ, state n x (-y) = state n x y := by
  induction n with
  | zero =>
    intro x y
    rw [q_zero, q_zero, decide_eq_decide]
    omega
  | succ n ih =>
    intro x y
    have h1 : state n x (-y - 1) = state n x (y + 1) := by
      rw [show -y - 1 = -(y + 1) by ring]
      exact ih x (y + 1)
    have h2 : state n x (-y + 1) = state n x (y - 1) := by
      rw [show -y + 1 = -(y - 1) by ring]
      exact ih x (y - 1)
    rw [q_succ, q_succ, ih x y, ih (x - 1) y, ih (x + 1) y, h1, h2]
    unfold nx
    congr 1
    omega

/-- The pattern is symmetric under the reflection `x ↦ -x`. -/
lemma q_symX (n : ℕ) : ∀ x y : ℤ, state n (-x) y = state n x y := by
  induction n with
  | zero =>
    intro x y
    rw [q_zero, q_zero, decide_eq_decide]
    omega
  | succ n ih =>
    intro x y
    have h1 : state n (-x - 1) y = state n (x + 1) y := by
      rw [show -x - 1 = -(x + 1) by ring]
      exact ih (x + 1) y
    have h2 : state n (-x + 1) y = state n (x - 1) y := by
      rw [show -x + 1 = -(x - 1) by ring]
      exact ih (x - 1) y
    rw [q_succ, q_succ, ih x y, ih x (y - 1), ih x (y + 1), h1, h2]
    unfold nx
    congr 1
    omega

/-- The pattern is symmetric under the transposition `x ↔ y`. -/
lemma q_symT (n : ℕ) : ∀ x y : ℤ, state n y x = state n x y := by
  induction n with
  | zero =>
    intro x y
    rw [q_zero, q_zero, decide_eq_decide]
    omega
  | succ n ih =>
    intro x y
    rw [q_succ, q_succ, ih x y, ih x (y - 1), ih x (y + 1), ih (x - 1) y, ih (x + 1) y]
    unfold nx
    congr 1
    omega

/-- One step at an axis cell: the two vertical neighbours are equal. -/
lemma q_loc0 (t : ℕ) (x : ℤ) (c l r u : Bool) (hc : state t x 0 = c)
    (hl : state t (x - 1) 0 = l) (hr : state t (x + 1) 0 = r) (hu : state t x 1 = u) :
    state (t + 1) x 0 = nx c l r u u := by
  have h : state t x (0 - 1) = state t x (0 + 1) := by
    rw [show (0 : ℤ) - 1 = -(0 + 1) by norm_num]
    exact q_symY t x (0 + 1)
  rw [q_succ, h, show (0 : ℤ) + 1 = 1 by norm_num, hc, hl, hr, hu]

/-- One step at a cell of the row `y = 1`. -/
lemma q_loc1 (t : ℕ) (x : ℤ) (c l r d u : Bool) (hc : state t x 1 = c)
    (hl : state t (x - 1) 1 = l) (hr : state t (x + 1) 1 = r) (hd : state t x 0 = d)
    (hu : state t x 2 = u) : state (t + 1) x 1 = nx c l r d u := by
  rw [q_succ, show (1 : ℤ) - 1 = 0 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num, hc, hl, hr,
    hd, hu]

/-- One step at a cell of the row `y = 2`. -/
lemma q_loc2 (t : ℕ) (x : ℤ) (c l r d u : Bool) (hc : state t x 2 = c)
    (hl : state t (x - 1) 2 = l) (hr : state t (x + 1) 2 = r) (hd : state t x 1 = d)
    (hu : state t x 3 = u) : state (t + 1) x 2 = nx c l r d u := by
  rw [q_succ, show (2 : ℤ) - 1 = 1 by norm_num, show (2 : ℤ) + 1 = 3 by norm_num, hc, hl, hr,
    hd, hu]

/-- One step at a cell of the row `y = 3`. -/
lemma q_loc3 (t : ℕ) (x : ℤ) (c l r d u : Bool) (hc : state t x 3 = c)
    (hl : state t (x - 1) 3 = l) (hr : state t (x + 1) 3 = r) (hd : state t x 2 = d)
    (hu : state t x 4 = u) : state (t + 1) x 3 = nx c l r d u := by
  rw [q_succ, show (3 : ℤ) - 1 = 2 by norm_num, show (3 : ℤ) + 1 = 4 by norm_num, hc, hl, hr,
    hd, hu]

/-- The tip at times `t ≡ 0 (mod 4)`, `t ≥ 7`; `k:v` stands for the cell `(t - k, y)`. row 0: 5:ON, 4:ON, 3:ON, 2:ON, 1:ON, 0:OFF; row 1: 3:OFF, 2:ON, 1:ON; row 2: 2:ON. -/
def Tip0 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = true)

/-- The tip at times `t ≡ 1 (mod 4)`, `t ≥ 7`; `k:v` stands for the cell `(t - k, y)`. row 0: 5:ON, 4:ON, 3:ON, 2:OFF, 1:OFF, 0:OFF; row 1: 3:OFF, 2:ON, 1:OFF; row 2: 2:ON. -/
def Tip1 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = true)

/-- The tip at times `t ≡ 2 (mod 4)`, `t ≥ 7`; `k:v` stands for the cell `(t - k, y)`. row 0: 5:ON, 4:ON, 3:ON, 2:ON, 1:ON, 0:OFF; row 1: 3:ON, 2:ON, 1:ON; row 2: 2:OFF. -/
def Tip2 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = false)

/-- The tip at times `t ≡ 3 (mod 4)`, `t ≥ 7`; `k:v` stands for the cell `(t - k, y)`. row 0: 5:ON, 4:ON, 3:ON, 2:OFF, 1:OFF, 0:OFF; row 1: 3:OFF, 2:ON, 1:OFF; row 2: 2:OFF. -/
def Tip3 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = false)

/-- The four cells at the origin. -/
def Org (t : ℕ) : Prop :=
  state t 0 0 = false ∧ state t 1 0 = true ∧ state t 2 0 = true ∧ state t 1 1 = false

/-- The axis between the origin and the tip is ON. -/
def Inner (t : ℕ) : Prop := ∀ x : ℤ, 3 ≤ x → x + 6 ≤ (t : ℤ) → state t x 0 = true

/-- The tip at `t ≡ 0` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip0 (t : ℕ) (ht : 1 ≤ t) (H : Tip0 t) : Tip1 (t + 1) := by
  unfold Tip0 at H
  unfold Tip1
  obtain ⟨h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_3, h1_2, h1_1, h2_2⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_4 _ (by omega)) (h0_5 _ (by omega)) (h0_3 _ (by omega)) rfl]
    generalize state t x 1 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_3 _ (by omega)) (h0_4 _ (by omega)) (h0_2 _ (by omega)) (h1_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_2 _ (by omega)) (h0_3 _ (by omega)) (h0_1 _ (by omega)) (h1_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_1 _ (by omega)) (h0_2 _ (by omega)) (h0_0 _ (by omega)) (h1_1 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_0 _ (by omega)) (h0_1 _ (by omega)) (q_far t ht _ _ (by omega)) (q_far t ht _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_far t ht _ _ (by omega)) (h0_0 _ (by omega)) (q_far t ht _ _ (by omega)) (q_far t ht _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_2 _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_1 _ (by omega)) (h1_2 _ (by omega)) (q_far t ht _ _ (by omega)) (h0_1 _ (by omega)) (q_far t ht _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t ht _ _ (by omega)) (h1_1 _ (by omega)) (q_far t ht _ _ (by omega)) (h0_0 _ (by omega)) (q_far t ht _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_far t ht _ _ (by omega)) (h2_2 _ (by omega)) (q_far t ht _ _ (by omega)) (h1_1 _ (by omega)) (q_far t ht _ _ (by omega))]
    decide

/-- The tip at `t ≡ 1` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip1 (t : ℕ) (ht : 1 ≤ t) (H : Tip1 t) : Tip2 (t + 1) := by
  unfold Tip1 at H
  unfold Tip2
  obtain ⟨h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_3, h1_2, h1_1, h2_2⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_4 _ (by omega)) (h0_5 _ (by omega)) (h0_3 _ (by omega)) rfl]
    generalize state t x 1 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_3 _ (by omega)) (h0_4 _ (by omega)) (h0_2 _ (by omega)) (h1_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_2 _ (by omega)) (h0_3 _ (by omega)) (h0_1 _ (by omega)) (h1_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_1 _ (by omega)) (h0_2 _ (by omega)) (h0_0 _ (by omega)) (h1_1 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_0 _ (by omega)) (h0_1 _ (by omega)) (q_far t ht _ _ (by omega)) (q_far t ht _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_far t ht _ _ (by omega)) (h0_0 _ (by omega)) (q_far t ht _ _ (by omega)) (q_far t ht _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_2 _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_1 _ (by omega)) (h1_2 _ (by omega)) (q_far t ht _ _ (by omega)) (h0_1 _ (by omega)) (q_far t ht _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t ht _ _ (by omega)) (h1_1 _ (by omega)) (q_far t ht _ _ (by omega)) (h0_0 _ (by omega)) (q_far t ht _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_far t ht _ _ (by omega)) (h2_2 _ (by omega)) (q_far t ht _ _ (by omega)) (h1_1 _ (by omega)) (q_far t ht _ _ (by omega))]
    decide

/-- The tip at `t ≡ 2` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip2 (t : ℕ) (ht : 1 ≤ t) (H : Tip2 t) : Tip3 (t + 1) := by
  unfold Tip2 at H
  unfold Tip3
  obtain ⟨h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_3, h1_2, h1_1, h2_2⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_4 _ (by omega)) (h0_5 _ (by omega)) (h0_3 _ (by omega)) rfl]
    generalize state t x 1 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_3 _ (by omega)) (h0_4 _ (by omega)) (h0_2 _ (by omega)) (h1_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_2 _ (by omega)) (h0_3 _ (by omega)) (h0_1 _ (by omega)) (h1_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_1 _ (by omega)) (h0_2 _ (by omega)) (h0_0 _ (by omega)) (h1_1 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_0 _ (by omega)) (h0_1 _ (by omega)) (q_far t ht _ _ (by omega)) (q_far t ht _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_far t ht _ _ (by omega)) (h0_0 _ (by omega)) (q_far t ht _ _ (by omega)) (q_far t ht _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_2 _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_1 _ (by omega)) (h1_2 _ (by omega)) (q_far t ht _ _ (by omega)) (h0_1 _ (by omega)) (q_far t ht _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t ht _ _ (by omega)) (h1_1 _ (by omega)) (q_far t ht _ _ (by omega)) (h0_0 _ (by omega)) (q_far t ht _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_far t ht _ _ (by omega)) (h2_2 _ (by omega)) (q_far t ht _ _ (by omega)) (h1_1 _ (by omega)) (q_far t ht _ _ (by omega))]
    decide

/-- The tip at `t ≡ 3` forces the tip at `t + 1`, whatever the cells outside of it are. -/
lemma q_tip3 (t : ℕ) (ht : 1 ≤ t) (H : Tip3 t) : Tip0 (t + 1) := by
  unfold Tip3 at H
  unfold Tip0
  obtain ⟨h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_3, h1_2, h1_1, h2_2⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_4 _ (by omega)) (h0_5 _ (by omega)) (h0_3 _ (by omega)) rfl]
    generalize state t x 1 = u0
    cases u0 <;> decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_3 _ (by omega)) (h0_4 _ (by omega)) (h0_2 _ (by omega)) (h1_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_2 _ (by omega)) (h0_3 _ (by omega)) (h0_1 _ (by omega)) (h1_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_1 _ (by omega)) (h0_2 _ (by omega)) (h0_0 _ (by omega)) (h1_1 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_0 _ (by omega)) (h0_1 _ (by omega)) (q_far t ht _ _ (by omega)) (q_far t ht _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_far t ht _ _ (by omega)) (h0_0 _ (by omega)) (q_far t ht _ _ (by omega)) (q_far t ht _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_2 _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_1 _ (by omega)) (h1_2 _ (by omega)) (q_far t ht _ _ (by omega)) (h0_1 _ (by omega)) (q_far t ht _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t ht _ _ (by omega)) (h1_1 _ (by omega)) (q_far t ht _ _ (by omega)) (h0_0 _ (by omega)) (q_far t ht _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_far t ht _ _ (by omega)) (h2_2 _ (by omega)) (q_far t ht _ _ (by omega)) (h1_1 _ (by omega)) (q_far t ht _ _ (by omega))]
    decide

/-- The four cells at the origin are preserved as long as the cell `(3, 0)` is ON. -/
lemma q_org (t : ℕ) (H : Org t) (h3 : state t 3 0 = true) : Org (t + 1) := by
  unfold Org at H
  unfold Org
  obtain ⟨h00, h10, h20, h11⟩ := H
  have h01 : state t 0 1 = true := by
    rw [q_symT t 1 0]
    exact h10
  refine ⟨?_, ?_, ?_, ?_⟩
  · have a1 : state t (0 - 1) 0 = true := by
      rw [show (0 : ℤ) - 1 = -1 by norm_num, q_symX t 1 0]
      exact h10
    have a2 : state t (0 + 1) 0 = true := by
      rw [show (0 : ℤ) + 1 = 1 by norm_num]
      exact h10
    rw [q_loc0 t 0 _ _ _ _ h00 a1 a2 h01]
    decide
  · have a1 : state t (1 - 1) 0 = false := by
      rw [show (1 : ℤ) - 1 = 0 by norm_num]
      exact h00
    have a2 : state t (1 + 1) 0 = true := by
      rw [show (1 : ℤ) + 1 = 2 by norm_num]
      exact h20
    rw [q_loc0 t 1 _ _ _ _ h10 a1 a2 h11]
    decide
  · have a1 : state t (2 - 1) 0 = true := by
      rw [show (2 : ℤ) - 1 = 1 by norm_num]
      exact h10
    have a2 : state t (2 + 1) 0 = true := by
      rw [show (2 : ℤ) + 1 = 3 by norm_num]
      exact h3
    rw [q_loc0 t 2 _ _ _ _ h20 a1 a2 rfl]
    generalize state t 2 1 = u
    cases u <;> decide
  · have a1 : state t (1 - 1) 1 = true := by
      rw [show (1 : ℤ) - 1 = 0 by norm_num]
      exact h01
    have a2 : state t (1 + 1) 1 = state t 2 1 := by
      rw [show (1 : ℤ) + 1 = 2 by norm_num]
    rw [q_loc1 t 1 _ _ _ _ _ h11 a1 a2 h10 (q_symT t 2 1)]
    generalize state t 2 1 = u
    cases u <;> decide

lemma q_A (t : ℕ) (h5 : ∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true)
    (h4 : ∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) (hI : Inner t) :
    ∀ z : ℤ, 3 ≤ z → z + 4 ≤ (t : ℤ) → state t z 0 = true := by
  intro z hz0 hz
  rcases (by omega : z + 6 ≤ (t : ℤ) ∨ z = (t : ℤ) - 5 ∨ z = (t : ℤ) - 4) with h | h | h
  · exact hI z hz0 h
  · exact h5 z h
  · exact h4 z h

/-- The inner axis stays ON: an ON cell with two ON horizontal neighbours stays ON, because its two
vertical neighbours are equal. -/
lemma q_inner (t : ℕ) (h5 : ∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true)
    (h4 : ∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) (h2 : state t 2 0 = true)
    (hI : Inner t) : Inner (t + 1) := by
  intro x hx0 hx
  have A := q_A t h5 h4 hI
  have hc := A x hx0 (by omega)
  have hr := A (x + 1) (by omega) (by omega)
  have hl : state t (x - 1) 0 = true := by
    rcases (by omega : x = 3 ∨ 4 ≤ x) with h | h
    · subst h
      rw [show (3 : ℤ) - 1 = 2 by norm_num]
      exact h2
    · exact A (x - 1) (by omega) (by omega)
  rw [q_loc0 t x _ _ _ _ hc hl hr rfl]
  generalize state t x 1 = u
  cases u <;> decide

lemma q_full0 (t : ℕ) (ht : 7 ≤ t) (H : Tip0 t ∧ Org t ∧ Inner t) :
    Tip1 (t + 1) ∧ Org (t + 1) ∧ Inner (t + 1) := by
  obtain ⟨H, hO, hI⟩ := H
  have hT := q_tip0 t (by omega) H
  unfold Tip0 at H
  obtain ⟨h0_5, h0_4, -, -, -, -, -, -, -, -⟩ := H
  have hO' := q_org t hO (q_A t h0_5 h0_4 hI 3 (by norm_num) (by omega))
  unfold Org at hO
  exact ⟨hT, hO', q_inner t h0_5 h0_4 hO.2.2.1 hI⟩

lemma q_full1 (t : ℕ) (ht : 7 ≤ t) (H : Tip1 t ∧ Org t ∧ Inner t) :
    Tip2 (t + 1) ∧ Org (t + 1) ∧ Inner (t + 1) := by
  obtain ⟨H, hO, hI⟩ := H
  have hT := q_tip1 t (by omega) H
  unfold Tip1 at H
  obtain ⟨h0_5, h0_4, -, -, -, -, -, -, -, -⟩ := H
  have hO' := q_org t hO (q_A t h0_5 h0_4 hI 3 (by norm_num) (by omega))
  unfold Org at hO
  exact ⟨hT, hO', q_inner t h0_5 h0_4 hO.2.2.1 hI⟩

lemma q_full2 (t : ℕ) (ht : 7 ≤ t) (H : Tip2 t ∧ Org t ∧ Inner t) :
    Tip3 (t + 1) ∧ Org (t + 1) ∧ Inner (t + 1) := by
  obtain ⟨H, hO, hI⟩ := H
  have hT := q_tip2 t (by omega) H
  unfold Tip2 at H
  obtain ⟨h0_5, h0_4, -, -, -, -, -, -, -, -⟩ := H
  have hO' := q_org t hO (q_A t h0_5 h0_4 hI 3 (by norm_num) (by omega))
  unfold Org at hO
  exact ⟨hT, hO', q_inner t h0_5 h0_4 hO.2.2.1 hI⟩

lemma q_full3 (t : ℕ) (ht : 7 ≤ t) (H : Tip3 t ∧ Org t ∧ Inner t) :
    Tip0 (t + 1) ∧ Org (t + 1) ∧ Inner (t + 1) := by
  obtain ⟨H, hO, hI⟩ := H
  have hT := q_tip3 t (by omega) H
  unfold Tip3 at H
  obtain ⟨h0_5, h0_4, -, -, -, -, -, -, -, -⟩ := H
  have hO' := q_org t hO (q_A t h0_5 h0_4 hI 3 (by norm_num) (by omega))
  unfold Org at hO
  exact ⟨hT, hO', q_inner t h0_5 h0_4 hO.2.2.1 hI⟩

/-- Cells known at time 4; `k:v` stands for the cell `(t - k, y)`. row 0: 7:ON, 6:ON, 5:ON, 4:OFF, 3:ON, 2:ON, 1:ON, 0:OFF; row 1: 6:ON, 5:OFF, 4:ON, 3:OFF, 2:ON, 1:ON; row 2: 5:ON, 4:ON, 3:ON, 2:ON; row 3: 4:ON, 3:ON. -/
def E4 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 3 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 3 = true)

/-- Cells known at time 5; `k:v` stands for the cell `(t - k, y)`. row 0: 7:ON, 6:ON, 5:OFF, 4:ON, 3:ON, 2:OFF, 1:OFF, 0:OFF; row 1: 6:OFF, 5:ON, 4:OFF, 3:OFF, 2:ON, 1:OFF; row 2: 5:ON, 4:OFF, 3:ON, 2:ON; row 3: 4:ON. -/
def E5 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 2 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 3 = true)

/-- Cells known at time 6; `k:v` stands for the cell `(t - k, y)`. row 0: 7:ON, 6:OFF, 5:ON, 4:ON, 3:ON, 2:ON, 1:ON, 0:OFF; row 1: 6:ON, 5:OFF, 4:ON, 3:ON, 2:ON, 1:ON; row 2: 5:ON, 2:OFF. -/
def E6 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 2 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = false)

/-- Cells known at time 7; `k:v` stands for the cell `(t - k, y)`. row 0: 7:OFF, 6:ON, 5:ON, 4:ON, 3:ON, 2:OFF, 1:OFF, 0:OFF; row 1: 6:OFF, 3:OFF, 2:ON, 1:OFF; row 2: 2:OFF. -/
def E7 (t : ℕ) : Prop :=
  (∀ x : ℤ, x = (t : ℤ) - 7 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 5 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 4 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 0 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 0 → state t x 0 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 6 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 3 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 1 = true) ∧
  (∀ x : ℤ, x = (t : ℤ) - 1 → state t x 1 = false) ∧
  (∀ x : ℤ, x = (t : ℤ) - 2 → state t x 2 = false)

/-- The cells at time 4, computed from the definition. -/
lemma q_b4_h0_7 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 7 → state 4 x 0 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h0_6 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 6 → state 4 x 0 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h0_5 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 5 → state 4 x 0 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h0_4 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 4 → state 4 x 0 = false := by
  intro x hx
  subst hx
  decide
lemma q_b4_h0_3 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 3 → state 4 x 0 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h0_2 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 2 → state 4 x 0 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h0_1 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 1 → state 4 x 0 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h0_0 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 0 → state 4 x 0 = false := by
  intro x hx
  subst hx
  decide
lemma q_b4_h1_6 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 6 → state 4 x 1 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h1_5 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 5 → state 4 x 1 = false := by
  intro x hx
  subst hx
  decide
lemma q_b4_h1_4 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 4 → state 4 x 1 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h1_3 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 3 → state 4 x 1 = false := by
  intro x hx
  subst hx
  decide
lemma q_b4_h1_2 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 2 → state 4 x 1 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h1_1 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 1 → state 4 x 1 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h2_5 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 5 → state 4 x 2 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h2_4 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 4 → state 4 x 2 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h2_3 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 3 → state 4 x 2 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h2_2 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 2 → state 4 x 2 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h3_4 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 4 → state 4 x 3 = true := by
  intro x hx
  subst hx
  decide
lemma q_b4_h3_3 : ∀ x : ℤ, x = ((4 : ℕ) : ℤ) - 3 → state 4 x 3 = true := by
  intro x hx
  subst hx
  decide

lemma q_E4 : E4 4 := by
  unfold E4
  exact ⟨q_b4_h0_7, q_b4_h0_6, q_b4_h0_5, q_b4_h0_4, q_b4_h0_3, q_b4_h0_2, q_b4_h0_1, q_b4_h0_0, q_b4_h1_6, q_b4_h1_5, q_b4_h1_4, q_b4_h1_3, q_b4_h1_2, q_b4_h1_1, q_b4_h2_5, q_b4_h2_4, q_b4_h2_3, q_b4_h2_2, q_b4_h3_4, q_b4_h3_3⟩

lemma q_e4 (t : ℕ) (ht : t = 4) (H : E4 t) : E5 (t + 1) := by
  unfold E4 at H
  unfold E5
  obtain ⟨h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_5, h2_4, h2_3, h2_2, h3_4, h3_3⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_6 _ (by omega)) (h0_7 _ (by omega)) (h0_5 _ (by omega)) (h1_6 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_5 _ (by omega)) (h0_6 _ (by omega)) (h0_4 _ (by omega)) (h1_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_4 _ (by omega)) (h0_5 _ (by omega)) (h0_3 _ (by omega)) (h1_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_3 _ (by omega)) (h0_4 _ (by omega)) (h0_2 _ (by omega)) (h1_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_2 _ (by omega)) (h0_3 _ (by omega)) (h0_1 _ (by omega)) (h1_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_1 _ (by omega)) (h0_2 _ (by omega)) (h0_0 _ (by omega)) (h1_1 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_0 _ (by omega)) (h0_1 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h0_0 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_5 _ (by omega)) (h1_6 _ (by omega)) (h1_4 _ (by omega)) (h0_5 _ (by omega)) (h2_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_4 _ (by omega)) (h1_5 _ (by omega)) (h1_3 _ (by omega)) (h0_4 _ (by omega)) (h2_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_3 _ (by omega)) (h1_4 _ (by omega)) (h1_2 _ (by omega)) (h0_3 _ (by omega)) (h2_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_2 _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_1 _ (by omega)) (h1_2 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h0_1 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h1_1 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h0_0 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_4 _ (by omega)) (h2_5 _ (by omega)) (h2_3 _ (by omega)) (h1_4 _ (by omega)) (h3_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_3 _ (by omega)) (h2_4 _ (by omega)) (h2_2 _ (by omega)) (h1_3 _ (by omega)) (h3_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_2 _ (by omega)) (h2_3 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h1_2 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h2_2 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h1_1 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc3 t x _ _ _ _ _ (h3_3 _ (by omega)) (h3_4 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h2_3 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide

lemma q_E5 : E5 5 := q_e4 4 rfl q_E4

lemma q_e5 (t : ℕ) (ht : t = 5) (H : E5 t) : E6 (t + 1) := by
  unfold E5 at H
  unfold E6
  obtain ⟨h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_5, h2_4, h2_3, h2_2, h3_4⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_6 _ (by omega)) (h0_7 _ (by omega)) (h0_5 _ (by omega)) (h1_6 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_5 _ (by omega)) (h0_6 _ (by omega)) (h0_4 _ (by omega)) (h1_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_4 _ (by omega)) (h0_5 _ (by omega)) (h0_3 _ (by omega)) (h1_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_3 _ (by omega)) (h0_4 _ (by omega)) (h0_2 _ (by omega)) (h1_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_2 _ (by omega)) (h0_3 _ (by omega)) (h0_1 _ (by omega)) (h1_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_1 _ (by omega)) (h0_2 _ (by omega)) (h0_0 _ (by omega)) (h1_1 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_0 _ (by omega)) (h0_1 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h0_0 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_5 _ (by omega)) (h1_6 _ (by omega)) (h1_4 _ (by omega)) (h0_5 _ (by omega)) (h2_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_4 _ (by omega)) (h1_5 _ (by omega)) (h1_3 _ (by omega)) (h0_4 _ (by omega)) (h2_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_3 _ (by omega)) (h1_4 _ (by omega)) (h1_2 _ (by omega)) (h0_3 _ (by omega)) (h2_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_2 _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_1 _ (by omega)) (h1_2 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h0_1 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h1_1 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h0_0 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (h2_4 _ (by omega)) (h2_5 _ (by omega)) (h2_3 _ (by omega)) (h1_4 _ (by omega)) (h3_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h2_2 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h1_1 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide

lemma q_E6 : E6 6 := q_e5 5 rfl q_E5

lemma q_e6 (t : ℕ) (ht : t = 6) (H : E6 t) : E7 (t + 1) := by
  unfold E6 at H
  unfold E7
  obtain ⟨h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_6, h1_5, h1_4, h1_3, h1_2, h1_1, h2_5, h2_2⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_6 _ (by omega)) (h0_7 _ (by omega)) (h0_5 _ (by omega)) (h1_6 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_5 _ (by omega)) (h0_6 _ (by omega)) (h0_4 _ (by omega)) (h1_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_4 _ (by omega)) (h0_5 _ (by omega)) (h0_3 _ (by omega)) (h1_4 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_3 _ (by omega)) (h0_4 _ (by omega)) (h0_2 _ (by omega)) (h1_3 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_2 _ (by omega)) (h0_3 _ (by omega)) (h0_1 _ (by omega)) (h1_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_1 _ (by omega)) (h0_2 _ (by omega)) (h0_0 _ (by omega)) (h1_1 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (h0_0 _ (by omega)) (h0_1 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc0 t x _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h0_0 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_5 _ (by omega)) (h1_6 _ (by omega)) (h1_4 _ (by omega)) (h0_5 _ (by omega)) (h2_5 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_2 _ (by omega)) (h1_3 _ (by omega)) (h1_1 _ (by omega)) (h0_2 _ (by omega)) (h2_2 _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (h1_1 _ (by omega)) (h1_2 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h0_1 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc1 t x _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h1_1 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h0_0 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide
  · intro x hx
    rw [q_loc2 t x _ _ _ _ _ (q_far t (by omega) _ _ (by omega)) (h2_2 _ (by omega)) (q_far t (by omega) _ _ (by omega)) (h1_1 _ (by omega)) (q_far t (by omega) _ _ (by omega))]
    decide

lemma q_E7 : E7 7 := q_e6 6 rfl q_E6

/-- The invariant at time 7. -/
lemma q_base7 : Tip3 7 ∧ Org 7 ∧ Inner 7 := by
  have H := q_E7
  unfold E7 at H
  obtain ⟨h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_6, h1_3, h1_2, h1_1, h2_2⟩ := H
  refine ⟨?_, ?_, ?_⟩
  · unfold Tip3
    exact ⟨h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, h1_3, h1_2, h1_1, h2_2⟩
  · unfold Org
    exact ⟨h0_7 0 (by omega), h0_6 1 (by omega), h0_5 2 (by omega), h1_6 1 (by omega)⟩
  · intro x h3 h6
    exfalso
    omega

/-- The invariant holds from time 7 on. -/
lemma q_inv (j : ℕ) : (Tip3 (4 * j + 7) ∧ Org (4 * j + 7) ∧ Inner (4 * j + 7)) ∧
    (Tip0 (4 * j + 8) ∧ Org (4 * j + 8) ∧ Inner (4 * j + 8)) ∧
    (Tip1 (4 * j + 9) ∧ Org (4 * j + 9) ∧ Inner (4 * j + 9)) ∧
    (Tip2 (4 * j + 10) ∧ Org (4 * j + 10) ∧ Inner (4 * j + 10)) := by
  induction j with
  | zero =>
    have A3 : Tip3 7 ∧ Org 7 ∧ Inner 7 := q_base7
    have A0 : Tip0 8 ∧ Org 8 ∧ Inner 8 := q_full3 7 (by norm_num) A3
    have A1 : Tip1 9 ∧ Org 9 ∧ Inner 9 := q_full0 8 (by norm_num) A0
    have A2 : Tip2 10 ∧ Org 10 ∧ Inner 10 := q_full1 9 (by norm_num) A1
    exact ⟨A3, A0, A1, A2⟩
  | succ j ih =>
    have A3 := q_full2 _ (by omega) ih.2.2.2
    have A0 := q_full3 _ (by omega) A3
    have A1 := q_full0 _ (by omega) A0
    have A2 := q_full1 _ (by omega) A1
    have e0 : 4 * (j + 1) + 7 = 4 * j + 10 + 1 := by ring
    have e1 : 4 * (j + 1) + 8 = 4 * j + 10 + 1 + 1 := by ring
    have e2 : 4 * (j + 1) + 9 = 4 * j + 10 + 1 + 1 + 1 := by ring
    have e3 : 4 * (j + 1) + 10 = 4 * j + 10 + 1 + 1 + 1 + 1 := by ring
    rw [e0, e1, e2, e3]
    exact ⟨A3, A0, A1, A2⟩

/-- The axis at odd times: ON on `[1, t - 3]`; the origin and the cells `t - 2`, `t - 1`, `t` are OFF. -/
def AxO (t : ℕ) : Prop :=
  (∀ x : ℤ, 1 ≤ x → x ≤ (t : ℤ) → x ≠ (t : ℤ) - 0 → x ≠ (t : ℤ) - 1 → x ≠ (t : ℤ) - 2 → state t x 0 = true) ∧
  (∀ x : ℤ, x = 0 ∨ x = (t : ℤ) - 0 ∨ x = (t : ℤ) - 1 ∨ x = (t : ℤ) - 2 → state t x 0 = false)

/-- The axis at even times: ON on `[1, t - 1]`; the origin and the cell `t` are OFF. -/
def AxE (t : ℕ) : Prop :=
  (∀ x : ℤ, 1 ≤ x → x ≤ (t : ℤ) → x ≠ (t : ℤ) - 0 → state t x 0 = true) ∧
  (∀ x : ℤ, x = 0 ∨ x = (t : ℤ) - 0 → state t x 0 = false)

lemma q_ax0 (t : ℕ) (H : Tip0 t ∧ Org t ∧ Inner t) : AxE t := by
  obtain ⟨H, hO, hI⟩ := H
  unfold Tip0 at H
  unfold Org at hO
  obtain ⟨h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -⟩ := H
  obtain ⟨h00, h10, h20, -⟩ := hO
  unfold AxE
  refine ⟨?_, ?_⟩
  · intro x h1 h2 hne0
    rcases (by omega : x = 1 ∨ x = 2 ∨ (3 ≤ x ∧ x + 6 ≤ (t : ℤ)) ∨ x = (t : ℤ) - 5 ∨ x = (t : ℤ) - 4 ∨ x = (t : ℤ) - 3 ∨ x = (t : ℤ) - 2 ∨ x = (t : ℤ) - 1) with h | h | h | h | h | h | h | h
    · subst h
      exact h10
    · subst h
      exact h20
    · exact hI x h.1 h.2
    · exact h0_5 x h
    · exact h0_4 x h
    · exact h0_3 x h
    · exact h0_2 x h
    · exact h0_1 x h
  · intro x h
    rcases h with h | h
    · subst h
      exact h00
    · exact h0_0 x h

lemma q_ax1 (t : ℕ) (H : Tip1 t ∧ Org t ∧ Inner t) : AxO t := by
  obtain ⟨H, hO, hI⟩ := H
  unfold Tip1 at H
  unfold Org at hO
  obtain ⟨h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -⟩ := H
  obtain ⟨h00, h10, h20, -⟩ := hO
  unfold AxO
  refine ⟨?_, ?_⟩
  · intro x h1 h2 hne0 hne1 hne2
    rcases (by omega : x = 1 ∨ x = 2 ∨ (3 ≤ x ∧ x + 6 ≤ (t : ℤ)) ∨ x = (t : ℤ) - 5 ∨ x = (t : ℤ) - 4 ∨ x = (t : ℤ) - 3) with h | h | h | h | h | h
    · subst h
      exact h10
    · subst h
      exact h20
    · exact hI x h.1 h.2
    · exact h0_5 x h
    · exact h0_4 x h
    · exact h0_3 x h
  · intro x h
    rcases h with h | h | h | h
    · subst h
      exact h00
    · exact h0_0 x h
    · exact h0_1 x h
    · exact h0_2 x h

lemma q_ax2 (t : ℕ) (H : Tip2 t ∧ Org t ∧ Inner t) : AxE t := by
  obtain ⟨H, hO, hI⟩ := H
  unfold Tip2 at H
  unfold Org at hO
  obtain ⟨h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -⟩ := H
  obtain ⟨h00, h10, h20, -⟩ := hO
  unfold AxE
  refine ⟨?_, ?_⟩
  · intro x h1 h2 hne0
    rcases (by omega : x = 1 ∨ x = 2 ∨ (3 ≤ x ∧ x + 6 ≤ (t : ℤ)) ∨ x = (t : ℤ) - 5 ∨ x = (t : ℤ) - 4 ∨ x = (t : ℤ) - 3 ∨ x = (t : ℤ) - 2 ∨ x = (t : ℤ) - 1) with h | h | h | h | h | h | h | h
    · subst h
      exact h10
    · subst h
      exact h20
    · exact hI x h.1 h.2
    · exact h0_5 x h
    · exact h0_4 x h
    · exact h0_3 x h
    · exact h0_2 x h
    · exact h0_1 x h
  · intro x h
    rcases h with h | h
    · subst h
      exact h00
    · exact h0_0 x h

lemma q_ax3 (t : ℕ) (H : Tip3 t ∧ Org t ∧ Inner t) : AxO t := by
  obtain ⟨H, hO, hI⟩ := H
  unfold Tip3 at H
  unfold Org at hO
  obtain ⟨h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -⟩ := H
  obtain ⟨h00, h10, h20, -⟩ := hO
  unfold AxO
  refine ⟨?_, ?_⟩
  · intro x h1 h2 hne0 hne1 hne2
    rcases (by omega : x = 1 ∨ x = 2 ∨ (3 ≤ x ∧ x + 6 ≤ (t : ℤ)) ∨ x = (t : ℤ) - 5 ∨ x = (t : ℤ) - 4 ∨ x = (t : ℤ) - 3) with h | h | h | h | h | h
    · subst h
      exact h10
    · subst h
      exact h20
    · exact hI x h.1 h.2
    · exact h0_5 x h
    · exact h0_4 x h
    · exact h0_3 x h
  · intro x h
    rcases h with h | h | h | h
    · subst h
      exact h00
    · exact h0_0 x h
    · exact h0_1 x h
    · exact h0_2 x h

lemma q_ax_4 : AxE 4 := by
  have H := q_E4
  unfold E4 at H
  obtain ⟨-, -, -, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  unfold AxE
  refine ⟨?_, ?_⟩
  · intro x h1 h2 hne0
    rcases (by omega : x = ((4 : ℕ) : ℤ) - 3 ∨ x = ((4 : ℕ) : ℤ) - 2 ∨ x = ((4 : ℕ) : ℤ) - 1) with h | h | h
    · exact h0_3 x h
    · exact h0_2 x h
    · exact h0_1 x h
  · intro x h
    rcases h with h | h
    · exact h0_4 x (by omega)
    · exact h0_0 x h

lemma q_ax_5 : AxO 5 := by
  have H := q_E5
  unfold E5 at H
  obtain ⟨-, -, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -, -, -, -⟩ := H
  unfold AxO
  refine ⟨?_, ?_⟩
  · intro x h1 h2 hne0 hne1 hne2
    rcases (by omega : x = ((5 : ℕ) : ℤ) - 4 ∨ x = ((5 : ℕ) : ℤ) - 3) with h | h
    · exact h0_4 x h
    · exact h0_3 x h
  · intro x h
    rcases h with h | h | h | h
    · exact h0_5 x (by omega)
    · exact h0_0 x h
    · exact h0_1 x h
    · exact h0_2 x h

lemma q_ax_6 : AxE 6 := by
  have H := q_E6
  unfold E6 at H
  obtain ⟨-, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, -, -, -, -, -, -, -, -⟩ := H
  unfold AxE
  refine ⟨?_, ?_⟩
  · intro x h1 h2 hne0
    rcases (by omega : x = ((6 : ℕ) : ℤ) - 5 ∨ x = ((6 : ℕ) : ℤ) - 4 ∨ x = ((6 : ℕ) : ℤ) - 3 ∨ x = ((6 : ℕ) : ℤ) - 2 ∨ x = ((6 : ℕ) : ℤ) - 1) with h | h | h | h | h
    · exact h0_5 x h
    · exact h0_4 x h
    · exact h0_3 x h
    · exact h0_2 x h
    · exact h0_1 x h
  · intro x h
    rcases h with h | h
    · exact h0_6 x (by omega)
    · exact h0_0 x h

/-- The axis from time 4 on. -/
lemma q_axO (i : ℕ) : AxO (2 * i + 5) := by
  obtain ⟨j, rfl | rfl | rfl⟩ : ∃ j, i = 0 ∨ i = 2 * j + 1 ∨ i = 2 * j + 2 := ⟨(i - 1) / 2, by omega⟩
  · exact q_ax_5
  · have e : 2 * (2 * j + 1) + 5 = 4 * j + 7 := by ring
    rw [e]
    exact q_ax3 _ (q_inv j).1
  · have e : 2 * (2 * j + 2) + 5 = 4 * j + 9 := by ring
    rw [e]
    exact q_ax1 _ (q_inv j).2.2.1

lemma q_axE (i : ℕ) : AxE (2 * i + 4) := by
  obtain ⟨j, rfl | rfl | rfl | rfl⟩ : ∃ j, i = 0 ∨ i = 1 ∨ i = 2 * j + 2 ∨ i = 2 * j + 3 :=
    ⟨(i - 2) / 2, by omega⟩
  · exact q_ax_4
  · exact q_ax_6
  · have e : 2 * (2 * j + 2) + 4 = 4 * j + 8 := by ring
    rw [e]
    exact q_ax0 _ (q_inv j).2.1
  · have e : 2 * (2 * j + 3) + 4 = 4 * j + 10 := by ring
    rw [e]
    exact q_ax2 _ (q_inv j).2.2.2

lemma q_geo (N : ℕ) : 9 * ∑ k ∈ Finset.range N, 10 ^ k + 1 = 10 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

lemma q_geo_rev (n : ℕ) : 9 * ∑ i ∈ Finset.range (n + 1), 10 ^ (n - i) + 1 = 10 ^ (n + 1) := by
  have h : ∑ i ∈ Finset.range (n + 1), 10 ^ (n - i) = ∑ k ∈ Finset.range (n + 1), 10 ^ k := by
    rw [← Finset.sum_range_reflect (fun k => 10 ^ k) (n + 1)]
    rfl
  rw [h]
  exact q_geo (n + 1)

lemma q_only_on (n c : ℕ) (hc : c ≤ n) :
    ∑ i ∈ Finset.range (n + 1), (if i = c then 10 ^ (n - i) else 0) = 10 ^ (n - c) := by
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]

/-- The digit sum (the same expression as the sequence of the statement). -/
def dN (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (state n ((i : ℤ) - (n : ℤ)) 0).toNat * 10 ^ (n - i)

lemma a_eq (n : ℕ) : a n = dN n := rfl

/-- The digit sum at odd times: a string of ones with 4 zeros. -/
lemma q_dO (n : ℕ) (hn : 4 ≤ n) (H : AxO n) :
    9 * dN n + 9 * 10 ^ n + 9 * 10 ^ (n - 1) + 9 * 10 ^ (n - 2) + 9 + 1 = 10 ^ (n + 1) := by
  unfold AxO at H
  obtain ⟨hon, hoff⟩ := H
  unfold dN
  have e : ∀ i ∈ Finset.range (n + 1),
      (state n ((i : ℤ) - (n : ℤ)) 0).toNat * 10 ^ (n - i) +
        ((if i = n then 10 ^ (n - i) else 0) + (if i = 0 then 10 ^ (n - i) else 0) + (if i = 1 then 10 ^ (n - i) else 0) + (if i = 2 then 10 ^ (n - i) else 0)) = 10 ^ (n - i) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    have hs : state n ((i : ℤ) - (n : ℤ)) 0 = state n ((n : ℤ) - (i : ℤ)) 0 := by
      rw [show (i : ℤ) - (n : ℤ) = -((n : ℤ) - (i : ℤ)) by ring]
      exact q_symX n _ 0
    rw [hs]
    by_cases h1 : i = n
    · rw [hoff ((n : ℤ) - (i : ℤ)) (by omega), if_pos h1, if_neg (show ¬ i = 0 by omega), if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega)]
      simp
    · by_cases h2 : i = 0
      · rw [hoff ((n : ℤ) - (i : ℤ)) (by omega), if_neg h1, if_pos h2, if_neg (show ¬ i = 1 by omega), if_neg (show ¬ i = 2 by omega)]
        simp
      · by_cases h3 : i = 1
        · rw [hoff ((n : ℤ) - (i : ℤ)) (by omega), if_neg h1, if_neg h2, if_pos h3, if_neg (show ¬ i = 2 by omega)]
          simp
        · by_cases h4 : i = 2
          · rw [hoff ((n : ℤ) - (i : ℤ)) (by omega), if_neg h1, if_neg h2, if_neg h3, if_pos h4]
            simp
          · rw [hon ((n : ℤ) - (i : ℤ)) (by omega) (by omega) (by omega) (by omega) (by omega), if_neg h1, if_neg h2, if_neg h3, if_neg h4]
            simp
  have s : ∑ i ∈ Finset.range (n + 1), ((state n ((i : ℤ) - (n : ℤ)) 0).toNat * 10 ^ (n - i) +
        ((if i = n then 10 ^ (n - i) else 0) + (if i = 0 then 10 ^ (n - i) else 0) + (if i = 1 then 10 ^ (n - i) else 0) + (if i = 2 then 10 ^ (n - i) else 0))) =
      ∑ i ∈ Finset.range (n + 1), 10 ^ (n - i) := Finset.sum_congr rfl e
  simp only [Finset.sum_add_distrib] at s
  rw [q_only_on n n (by omega), q_only_on n 0 (by omega), q_only_on n 1 (by omega), q_only_on n 2 (by omega)] at s
  rw [Nat.sub_self, Nat.sub_zero] at s
  have g := q_geo_rev n
  rw [← g, ← s]
  ring

/-- The digit sum at even times: a string of ones with 2 zeros. -/
lemma q_dE (n : ℕ) (hn : 4 ≤ n) (H : AxE n) :
    9 * dN n + 9 * 10 ^ n + 9 + 1 = 10 ^ (n + 1) := by
  unfold AxE at H
  obtain ⟨hon, hoff⟩ := H
  unfold dN
  have e : ∀ i ∈ Finset.range (n + 1),
      (state n ((i : ℤ) - (n : ℤ)) 0).toNat * 10 ^ (n - i) +
        ((if i = n then 10 ^ (n - i) else 0) + (if i = 0 then 10 ^ (n - i) else 0)) = 10 ^ (n - i) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    have hs : state n ((i : ℤ) - (n : ℤ)) 0 = state n ((n : ℤ) - (i : ℤ)) 0 := by
      rw [show (i : ℤ) - (n : ℤ) = -((n : ℤ) - (i : ℤ)) by ring]
      exact q_symX n _ 0
    rw [hs]
    by_cases h1 : i = n
    · rw [hoff ((n : ℤ) - (i : ℤ)) (by omega), if_pos h1, if_neg (show ¬ i = 0 by omega)]
      simp
    · by_cases h2 : i = 0
      · rw [hoff ((n : ℤ) - (i : ℤ)) (by omega), if_neg h1, if_pos h2]
        simp
      · rw [hon ((n : ℤ) - (i : ℤ)) (by omega) (by omega) (by omega), if_neg h1, if_neg h2]
        simp
  have s : ∑ i ∈ Finset.range (n + 1), ((state n ((i : ℤ) - (n : ℤ)) 0).toNat * 10 ^ (n - i) +
        ((if i = n then 10 ^ (n - i) else 0) + (if i = 0 then 10 ^ (n - i) else 0))) =
      ∑ i ∈ Finset.range (n + 1), 10 ^ (n - i) := Finset.sum_congr rfl e
  simp only [Finset.sum_add_distrib] at s
  rw [q_only_on n n (by omega), q_only_on n 0 (by omega)] at s
  rw [Nat.sub_self, Nat.sub_zero] at s
  have g := q_geo_rev n
  rw [← g, ← s]
  ring

lemma q_vO (i : ℕ) : 9 * dN (2 * i + 5) + 9 * 10 ^ (2 * i + 5) + 9 * 10 ^ (2 * i + 4) + 9 * 10 ^ (2 * i + 3) + 9 + 1 = 10 ^ (2 * i + 5 + 1) := by
  have h := q_dO (2 * i + 5) (by omega) (q_axO i)
  rw [show 2 * i + 5 - 1 = 2 * i + 4 by omega] at h
  rw [show 2 * i + 5 - 2 = 2 * i + 3 by omega] at h
  exact h

lemma q_vE (i : ℕ) : 9 * dN (2 * i + 4) + 9 * 10 ^ (2 * i + 4) + 9 + 1 = 10 ^ (2 * i + 4 + 1) := by
  have h := q_dE (2 * i + 4) (by omega) (q_axE i)
  exact h

lemma q_d_0 : dN 0 = 1 := by decide
lemma q_d_1 : dN 1 = 0 := by decide
lemma q_d_2 : dN 2 = 11 := by decide
lemma q_d_3 : dN 3 = 1 := by decide
lemma q_d_4 : dN 4 = 1110 := by
  have key : ∀ i : ℕ, i = 0 → dN (2 * i + 4) = 1110 := by
    intro i hi
    have h := q_vE i
    have e0 : (10 : ℕ) ^ (2 * i + 4) = 10000 := by
      subst hi
      norm_num
    have e1 : (10 : ℕ) ^ (2 * i + 4 + 1) = 100000 := by
      subst hi
      norm_num
    rw [e0, e1] at h
    generalize dN (2 * i + 4) = d at h ⊢
    omega
  exact key 0 rfl
lemma q_d_5 : dN 5 = 110 := by
  have key : ∀ i : ℕ, i = 0 → dN (2 * i + 5) = 110 := by
    intro i hi
    have h := q_vO i
    have e0 : (10 : ℕ) ^ (2 * i + 5) = 100000 := by
      subst hi
      norm_num
    have e1 : (10 : ℕ) ^ (2 * i + 4) = 10000 := by
      subst hi
      norm_num
    have e2 : (10 : ℕ) ^ (2 * i + 3) = 1000 := by
      subst hi
      norm_num
    have e3 : (10 : ℕ) ^ (2 * i + 5 + 1) = 1000000 := by
      subst hi
      norm_num
    rw [e0, e1, e2, e3] at h
    generalize dN (2 * i + 5) = d at h ⊢
    omega
  exact key 0 rfl
lemma q_d_6 : dN 6 = 111110 := by
  have key : ∀ i : ℕ, i = 1 → dN (2 * i + 4) = 111110 := by
    intro i hi
    have h := q_vE i
    have e0 : (10 : ℕ) ^ (2 * i + 4) = 1000000 := by
      subst hi
      norm_num
    have e1 : (10 : ℕ) ^ (2 * i + 4 + 1) = 10000000 := by
      subst hi
      norm_num
    rw [e0, e1] at h
    generalize dN (2 * i + 4) = d at h ⊢
    omega
  exact key 1 rfl
lemma q_a0 : a 0 = 1 := q_d_0
lemma q_a1 : a 1 = 0 := q_d_1
lemma q_a2 : a 2 = 11 := q_d_2
lemma q_a3 : a 3 = 1 := q_d_3
lemma q_a4 : a 4 = 1110 := q_d_4
lemma q_a5 : a 5 = 110 := q_d_5
lemma q_a6 : a 6 = 111110 := q_d_6

/-- The recurrence, from index 7 on. -/
lemma q_rec (m : ℕ) : (a (m + 7) : ℤ) = a (m + 6) + 100 * a (m + 5) - 100 * a (m + 4) := by
  rw [a_eq, a_eq, a_eq, a_eq]
  obtain ⟨i, rfl | rfl⟩ : ∃ i, m = 2 * i ∨ m = 2 * i + 1 := ⟨m / 2, by omega⟩
  · have h7 : 9 * dN (2 * i + 7) + 9 * 10 ^ (2 * (i + 1) + 5) + 9 * 10 ^ (2 * (i + 1) + 4) + 9 * 10 ^ (2 * (i + 1) + 3) + 9 + 1 = 10 ^ (2 * (i + 1) + 5 + 1) := q_vO (i + 1)
    rw [show (10 : ℕ) ^ (2 * (i + 1) + 5) = 10000000 * 10 ^ (2 * i) by ring, show (10 : ℕ) ^ (2 * (i + 1) + 4) = 1000000 * 10 ^ (2 * i) by ring, show (10 : ℕ) ^ (2 * (i + 1) + 3) = 100000 * 10 ^ (2 * i) by ring, show (10 : ℕ) ^ (2 * (i + 1) + 5 + 1) = 100000000 * 10 ^ (2 * i) by ring] at h7
    have h6 : 9 * dN (2 * i + 6) + 9 * 10 ^ (2 * (i + 1) + 4) + 9 + 1 = 10 ^ (2 * (i + 1) + 4 + 1) := q_vE (i + 1)
    rw [show (10 : ℕ) ^ (2 * (i + 1) + 4) = 1000000 * 10 ^ (2 * i) by ring, show (10 : ℕ) ^ (2 * (i + 1) + 4 + 1) = 10000000 * 10 ^ (2 * i) by ring] at h6
    have h5 : 9 * dN (2 * i + 5) + 9 * 10 ^ (2 * i + 5) + 9 * 10 ^ (2 * i + 4) + 9 * 10 ^ (2 * i + 3) + 9 + 1 = 10 ^ (2 * i + 5 + 1) := q_vO i
    rw [show (10 : ℕ) ^ (2 * i + 5) = 100000 * 10 ^ (2 * i) by ring, show (10 : ℕ) ^ (2 * i + 4) = 10000 * 10 ^ (2 * i) by ring, show (10 : ℕ) ^ (2 * i + 3) = 1000 * 10 ^ (2 * i) by ring, show (10 : ℕ) ^ (2 * i + 5 + 1) = 1000000 * 10 ^ (2 * i) by ring] at h5
    have h4 : 9 * dN (2 * i + 4) + 9 * 10 ^ (2 * i + 4) + 9 + 1 = 10 ^ (2 * i + 4 + 1) := q_vE i
    rw [show (10 : ℕ) ^ (2 * i + 4) = 10000 * 10 ^ (2 * i) by ring, show (10 : ℕ) ^ (2 * i + 4 + 1) = 100000 * 10 ^ (2 * i) by ring] at h4
    generalize (10 : ℕ) ^ (2 * i) = P at h7 h6 h5 h4
    generalize dN (2 * i + 7) = d7 at h7 ⊢
    generalize dN (2 * i + 6) = d6 at h6 ⊢
    generalize dN (2 * i + 5) = d5 at h5 ⊢
    generalize dN (2 * i + 4) = d4 at h4 ⊢
    omega
  · have h7 : 9 * dN (2 * i + 1 + 7) + 9 * 10 ^ (2 * (i + 2) + 4) + 9 + 1 = 10 ^ (2 * (i + 2) + 4 + 1) := q_vE (i + 2)
    rw [show (10 : ℕ) ^ (2 * (i + 2) + 4) = 100000000 * 10 ^ (2 * i) by ring, show (10 : ℕ) ^ (2 * (i + 2) + 4 + 1) = 1000000000 * 10 ^ (2 * i) by ring] at h7
    have h6 : 9 * dN (2 * i + 1 + 6) + 9 * 10 ^ (2 * (i + 1) + 5) + 9 * 10 ^ (2 * (i + 1) + 4) + 9 * 10 ^ (2 * (i + 1) + 3) + 9 + 1 = 10 ^ (2 * (i + 1) + 5 + 1) := q_vO (i + 1)
    rw [show (10 : ℕ) ^ (2 * (i + 1) + 5) = 10000000 * 10 ^ (2 * i) by ring, show (10 : ℕ) ^ (2 * (i + 1) + 4) = 1000000 * 10 ^ (2 * i) by ring, show (10 : ℕ) ^ (2 * (i + 1) + 3) = 100000 * 10 ^ (2 * i) by ring, show (10 : ℕ) ^ (2 * (i + 1) + 5 + 1) = 100000000 * 10 ^ (2 * i) by ring] at h6
    have h5 : 9 * dN (2 * i + 1 + 5) + 9 * 10 ^ (2 * (i + 1) + 4) + 9 + 1 = 10 ^ (2 * (i + 1) + 4 + 1) := q_vE (i + 1)
    rw [show (10 : ℕ) ^ (2 * (i + 1) + 4) = 1000000 * 10 ^ (2 * i) by ring, show (10 : ℕ) ^ (2 * (i + 1) + 4 + 1) = 10000000 * 10 ^ (2 * i) by ring] at h5
    have h4 : 9 * dN (2 * i + 1 + 4) + 9 * 10 ^ (2 * i + 5) + 9 * 10 ^ (2 * i + 4) + 9 * 10 ^ (2 * i + 3) + 9 + 1 = 10 ^ (2 * i + 5 + 1) := q_vO i
    rw [show (10 : ℕ) ^ (2 * i + 5) = 100000 * 10 ^ (2 * i) by ring, show (10 : ℕ) ^ (2 * i + 4) = 10000 * 10 ^ (2 * i) by ring, show (10 : ℕ) ^ (2 * i + 3) = 1000 * 10 ^ (2 * i) by ring, show (10 : ℕ) ^ (2 * i + 5 + 1) = 1000000 * 10 ^ (2 * i) by ring] at h4
    generalize (10 : ℕ) ^ (2 * i) = P at h7 h6 h5 h4
    generalize dN (2 * i + 1 + 7) = d7 at h7 ⊢
    generalize dN (2 * i + 1 + 6) = d6 at h6 ⊢
    generalize dN (2 * i + 1 + 5) = d5 at h5 ⊢
    generalize dN (2 * i + 1 + 4) = d4 at h4 ⊢
    omega

end A282871Corrected

open OMA.S_oeis_a282871_c2 A282871Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a282871_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · have el : ∀ S : PowerSeries ℤ, S * ((1 - X) * (1 - 10 * X) * (1 + 10 * X) : PowerSeries ℤ) =
        C (1 : ℤ) * (S * X ^ 0) + C (-1 : ℤ) * (S * X ^ 1) + C (-100 : ℤ) * (S * X ^ 2) + C (100 : ℤ) * (S * X ^ 3) := by
      intro S
      simp only [map_neg, map_one, map_ofNat]
      ring
    have er : (1 - X - 89 * X ^ 2 + 90 * X ^ 3 + 9 * X ^ 4 + 100 * X ^ 6 : PowerSeries ℤ) =
        C (1 : ℤ) * X ^ 0 + C (-1 : ℤ) * X ^ 1 + C (-89 : ℤ) * X ^ 2 + C (90 : ℤ) * X ^ 3 + C (9 : ℤ) * X ^ 4 + C (100 : ℤ) * X ^ 6 := by
      simp only [map_neg, map_one, map_ofNat]
      ring
    rw [el, er]
    ext n
    simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
    rcases Nat.lt_or_ge n 7 with h | h
    · interval_cases n <;> norm_num [q_a0, q_a1, q_a2, q_a3, q_a4, q_a5, q_a6]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
      have e1 : m + 7 - 1 = m + 6 := by omega
      have e2 : m + 7 - 2 = m + 5 := by omega
      have e3 : m + 7 - 3 = m + 4 := by omega
      have e4 : m + 7 - 4 = m + 3 := by omega
      have e6 : m + 7 - 6 = m + 1 := by omega
      simp only [e1, e2, e3, e4, e6]
      have hr := q_rec m
      norm_num [coeff_C]
      linarith
  · intro n hn
    obtain ⟨i, rfl | rfl⟩ : ∃ i, n = 2 * i + 4 ∨ n = 2 * i + 5 := ⟨(n - 4) / 2, by omega⟩
    · have h := q_vE i
      have H : (9 : ℤ) * (dN (2 * i + 4) : ℤ) + 9 * 10 ^ (2 * i + 4) + 9 + 1 = 10 ^ (2 * i + 4 + 1) := by exact_mod_cast h
      have p1 : (10 : ℤ) ^ (2 * i + 4 + 1) = 10 * (10 : ℤ) ^ (2 * i + 4) := by ring
      have hneg : (-10 : ℤ) ^ (2 * i + 4) = (10 : ℤ) ^ (2 * i + 4) := Even.neg_pow ⟨i + 2, by ring⟩ 10
      have key : -2000 + 99 * (-10 : ℤ) ^ (2 * i + 4) + 101 * 10 ^ (2 * i + 4) = 1800 * (dN (2 * i + 4) : ℤ) := by
        rw [hneg]
        linarith
      rw [a_eq, key, Int.mul_ediv_cancel_left _ (by norm_num)]
    · have h := q_vO i
      have H : (9 : ℤ) * (dN (2 * i + 5) : ℤ) + 9 * 10 ^ (2 * i + 5) + 9 * 10 ^ (2 * i + 4) + 9 * 10 ^ (2 * i + 3) + 9 + 1 = 10 ^ (2 * i + 5 + 1) := by exact_mod_cast h
      have p0 : (10 : ℤ) ^ (2 * i + 5) = 100 * (10 : ℤ) ^ (2 * i + 3) := by ring
      have p1 : (10 : ℤ) ^ (2 * i + 4) = 10 * (10 : ℤ) ^ (2 * i + 3) := by ring
      have p3 : (10 : ℤ) ^ (2 * i + 5 + 1) = 1000 * (10 : ℤ) ^ (2 * i + 3) := by ring
      have hneg : (-10 : ℤ) ^ (2 * i + 5) = -(10 : ℤ) ^ (2 * i + 5) := Odd.neg_pow ⟨i + 2, by ring⟩ 10
      have key : -2000 + 99 * (-10 : ℤ) ^ (2 * i + 5) + 101 * 10 ^ (2 * i + 5) = 1800 * (dN (2 * i + 5) : ℤ) := by
        rw [hneg]
        linarith
      rw [a_eq, key, Int.mul_ediv_cancel_left _ (by norm_num)]
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    have e1 : m + 7 - 1 = m + 6 := by omega
    have e2 : m + 7 - 2 = m + 5 := by omega
    have e3 : m + 7 - 3 = m + 4 := by omega
    rw [e1, e2, e3]
    exact q_rec m

