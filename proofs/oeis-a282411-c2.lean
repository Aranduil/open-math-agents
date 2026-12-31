import OMAStatements.S_oeis_a282411_c2

import Mathlib

/-!
OEIS A282411 (2D Rule 467, the x-axis read in base 10)
Adapted from the Apache-2.0 proof by chalu72, commit 5757589de4ee93279753a2a2492a7801227008f5.
The imports and theorem reference now use the corrected statement module.

The whole plane is not described. Two general facts are used: the light cone (outside the diamond
`|x| + |y| ≤ n` every cell has the background value) and the symmetry `y ↦ -y`, which makes the
two vertical neighbours of an axis cell equal. With them the axis is shown to be ON on `[-n, n]`
at even stages `n ≥ 2` and OFF at odd stages, which gives the closed forms, the recurrence for
`n > 5` and the generating function. The same argument for Rule 209 gives Mathar's equality.
-/

namespace A282411Corrected
open OMA.S_oeis_a282411_c2 PowerSeries

/-- The local rule: bit `c + 2 s` of 467, where `s` is the number of ON neighbours. -/
def q467_nx (c l r d u : Bool) : Bool :=
  Nat.testBit 467 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

lemma q467_succ (n : ℕ) (x y : ℤ) : state 467 (n + 1) x y =
    q467_nx (state 467 n x y) (state 467 n (x - 1) y) (state 467 n (x + 1) y) (state 467 n x (y - 1))
      (state 467 n x (y + 1)) := rfl

lemma q467_zero (x y : ℤ) : state 467 0 x y = decide (x = 0 ∧ y = 0) := rfl

/-- Light cone: outside the diamond `|x| + |y| ≤ n` every cell has the background value,
which is OFF at even and ON at odd stages. -/
lemma q467_far (n : ℕ) : ∀ x y : ℤ,
    ((n : ℤ) < x + y ∨ (n : ℤ) < x - y ∨ (n : ℤ) < y - x ∨ (n : ℤ) < -x - y) →
    state 467 n x y = decide (n % 2 = 1) := by
  induction n with
  | zero =>
    intro x y h
    have h1 : decide (x = 0 ∧ y = 0) = false := decide_eq_false (by omega)
    have h2 : decide (0 % 2 = 1) = false := by decide
    rw [q467_zero, h1, h2]
  | succ n ih =>
    intro x y h
    rw [q467_succ, ih x y (by omega), ih (x - 1) y (by omega), ih (x + 1) y (by omega),
      ih x (y - 1) (by omega), ih x (y + 1) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h0
    · have e1 : decide (n % 2 = 1) = false := decide_eq_false (by omega)
      have e2 : decide ((n + 1) % 2 = 1) = true := decide_eq_true (by omega)
      rw [e1, e2]
      decide
    · have e1 : decide (n % 2 = 1) = true := decide_eq_true (by omega)
      have e2 : decide ((n + 1) % 2 = 1) = false := decide_eq_false (by omega)
      rw [e1, e2]
      decide

/-- The pattern is symmetric under the reflection `y ↦ -y`. -/
lemma q467_sym (n : ℕ) : ∀ x y : ℤ, state 467 n x (-y) = state 467 n x y := by
  induction n with
  | zero =>
    intro x y
    rw [q467_zero, q467_zero, decide_eq_decide]
    omega
  | succ n ih =>
    intro x y
    have h1 : state 467 n x (-y - 1) = state 467 n x (y + 1) := by
      rw [show -y - 1 = -(y + 1) by ring]
      exact ih x (y + 1)
    have h2 : state 467 n x (-y + 1) = state 467 n x (y - 1) := by
      rw [show -y + 1 = -(y - 1) by ring]
      exact ih x (y - 1)
    rw [q467_succ, q467_succ, ih x y, ih (x - 1) y, ih (x + 1) y, h1, h2]
    unfold q467_nx
    congr 1
    omega

/-- On the x-axis the two vertical neighbours are equal. -/
lemma q467_ax (n : ℕ) (x : ℤ) : state 467 (n + 1) x 0 =
    q467_nx (state 467 n x 0) (state 467 n (x - 1) 0) (state 467 n (x + 1) 0) (state 467 n x 1) (state 467 n x 1) := by
  have h : state 467 n x (0 - 1) = state 467 n x (0 + 1) := by
    rw [show (0 : ℤ) - 1 = -(0 + 1) by norm_num]
    exact q467_sym n x (0 + 1)
  rw [q467_succ, h, show (0 : ℤ) + 1 = 1 by norm_num]

lemma q467_row2 (x : ℤ) : state 467 2 x 0 = decide (-((2 * 0 + 2 : ℕ) : ℤ) ≤ x ∧ x ≤ ((2 * 0 + 2 : ℕ) : ℤ)) := by
  rcases (by omega : (x < -2 ∨ 2 < x) ∨ (-2 ≤ x ∧ x ≤ 2)) with h | ⟨h1, h2⟩
  · have ht : decide (-((2 * 0 + 2 : ℕ) : ℤ) ≤ x ∧ x ≤ ((2 * 0 + 2 : ℕ) : ℤ)) = false :=
      decide_eq_false (by omega)
    have h2 : decide (2 % 2 = 1) = false := by decide
    rw [q467_far 2 x 0 (by omega), ht, h2]
  · interval_cases x <;> decide

/-- A full even row (ON exactly on `[-n, n]`) is followed by an empty row (OFF exactly on `[-n-1, n+1]`). -/
lemma q467_EO (n : ℕ) (hn : n % 2 = 0) (h1n : 1 ≤ n)
    (h : ∀ x : ℤ, state 467 n x 0 = decide (-(n : ℤ) ≤ x ∧ x ≤ (n : ℤ))) :
    ∀ x : ℤ, state 467 (n + 1) x 0 = decide (x < -((n + 1 : ℕ) : ℤ) ∨ ((n + 1 : ℕ) : ℤ) < x) := by
  intro x
  rcases (by omega : (x < -((n : ℤ) + 1) ∨ (n : ℤ) + 1 < x) ∨ x = -((n : ℤ) + 1) ∨ x = -(n : ℤ) ∨
      (-(n : ℤ) < x ∧ x < (n : ℤ)) ∨ x = (n : ℤ) ∨ x = (n : ℤ) + 1) with hx | hx | hx | hx | hx | hx
  · have ht : decide (x < -((n + 1 : ℕ) : ℤ) ∨ ((n + 1 : ℕ) : ℤ) < x) = true :=
      decide_eq_true (by omega)
    have hb : decide ((n + 1) % 2 = 1) = true := decide_eq_true (by omega)
    rw [q467_far (n + 1) x 0 (by omega), ht, hb]
  · -- x = -((n : ℤ) + 1)
    have hc : state 467 n (x) 0 = false := by
      rw [h (x)]
      exact decide_eq_false (by omega)
    have hl : state 467 n (x - 1) 0 = false := by
      rw [h (x - 1)]
      exact decide_eq_false (by omega)
    have hr : state 467 n (x + 1) 0 = true := by
      rw [h (x + 1)]
      exact decide_eq_true (by omega)
    have ht : decide (x < -((n + 1 : ℕ) : ℤ) ∨ ((n + 1 : ℕ) : ℤ) < x) = false :=
      decide_eq_false (by omega)
    have hu : state 467 n x 1 = false := by
      rw [q467_far n x 1 (by omega)]
      exact decide_eq_false (by omega)
    rw [q467_ax, hc, hl, hr, hu, ht]
    decide
  · -- x = -(n : ℤ)
    have hc : state 467 n (x) 0 = true := by
      rw [h (x)]
      exact decide_eq_true (by omega)
    have hl : state 467 n (x - 1) 0 = false := by
      rw [h (x - 1)]
      exact decide_eq_false (by omega)
    have hr : state 467 n (x + 1) 0 = true := by
      rw [h (x + 1)]
      exact decide_eq_true (by omega)
    have ht : decide (x < -((n + 1 : ℕ) : ℤ) ∨ ((n + 1 : ℕ) : ℤ) < x) = false :=
      decide_eq_false (by omega)
    have hu : state 467 n x 1 = false := by
      rw [q467_far n x 1 (by omega)]
      exact decide_eq_false (by omega)
    rw [q467_ax, hc, hl, hr, hu, ht]
    decide
  · -- (-(n : ℤ) < x ∧ x < (n : ℤ))
    have hc : state 467 n (x) 0 = true := by
      rw [h (x)]
      exact decide_eq_true (by omega)
    have hl : state 467 n (x - 1) 0 = true := by
      rw [h (x - 1)]
      exact decide_eq_true (by omega)
    have hr : state 467 n (x + 1) 0 = true := by
      rw [h (x + 1)]
      exact decide_eq_true (by omega)
    have ht : decide (x < -((n + 1 : ℕ) : ℤ) ∨ ((n + 1 : ℕ) : ℤ) < x) = false :=
      decide_eq_false (by omega)
    rw [q467_ax, hc, hl, hr, ht]
    generalize state 467 n x 1 = u
    cases u <;> decide
  · -- x = (n : ℤ)
    have hc : state 467 n (x) 0 = true := by
      rw [h (x)]
      exact decide_eq_true (by omega)
    have hl : state 467 n (x - 1) 0 = true := by
      rw [h (x - 1)]
      exact decide_eq_true (by omega)
    have hr : state 467 n (x + 1) 0 = false := by
      rw [h (x + 1)]
      exact decide_eq_false (by omega)
    have ht : decide (x < -((n + 1 : ℕ) : ℤ) ∨ ((n + 1 : ℕ) : ℤ) < x) = false :=
      decide_eq_false (by omega)
    have hu : state 467 n x 1 = false := by
      rw [q467_far n x 1 (by omega)]
      exact decide_eq_false (by omega)
    rw [q467_ax, hc, hl, hr, hu, ht]
    decide
  · -- x = (n : ℤ) + 1
    have hc : state 467 n (x) 0 = false := by
      rw [h (x)]
      exact decide_eq_false (by omega)
    have hl : state 467 n (x - 1) 0 = true := by
      rw [h (x - 1)]
      exact decide_eq_true (by omega)
    have hr : state 467 n (x + 1) 0 = false := by
      rw [h (x + 1)]
      exact decide_eq_false (by omega)
    have ht : decide (x < -((n + 1 : ℕ) : ℤ) ∨ ((n + 1 : ℕ) : ℤ) < x) = false :=
      decide_eq_false (by omega)
    have hu : state 467 n x 1 = false := by
      rw [q467_far n x 1 (by omega)]
      exact decide_eq_false (by omega)
    rw [q467_ax, hc, hl, hr, hu, ht]
    decide

/-- An empty odd row (OFF exactly on `[-n, n]`) is followed by a full row (ON exactly on `[-n-1, n+1]`). -/
lemma q467_OE (n : ℕ) (hn : n % 2 = 1) (_h1n : 1 ≤ n)
    (h : ∀ x : ℤ, state 467 n x 0 = decide (x < -(n : ℤ) ∨ (n : ℤ) < x)) :
    ∀ x : ℤ, state 467 (n + 1) x 0 = decide (-((n + 1 : ℕ) : ℤ) ≤ x ∧ x ≤ ((n + 1 : ℕ) : ℤ)) := by
  intro x
  rcases (by omega : (x < -((n : ℤ) + 1) ∨ (n : ℤ) + 1 < x) ∨ x = -((n : ℤ) + 1) ∨ x = -(n : ℤ) ∨
      (-(n : ℤ) < x ∧ x < (n : ℤ)) ∨ x = (n : ℤ) ∨ x = (n : ℤ) + 1) with hx | hx | hx | hx | hx | hx
  · have ht : decide (-((n + 1 : ℕ) : ℤ) ≤ x ∧ x ≤ ((n + 1 : ℕ) : ℤ)) = false :=
      decide_eq_false (by omega)
    have hb : decide ((n + 1) % 2 = 1) = false := decide_eq_false (by omega)
    rw [q467_far (n + 1) x 0 (by omega), ht, hb]
  · -- x = -((n : ℤ) + 1)
    have hc : state 467 n (x) 0 = true := by
      rw [h (x)]
      exact decide_eq_true (by omega)
    have hl : state 467 n (x - 1) 0 = true := by
      rw [h (x - 1)]
      exact decide_eq_true (by omega)
    have hr : state 467 n (x + 1) 0 = false := by
      rw [h (x + 1)]
      exact decide_eq_false (by omega)
    have ht : decide (-((n + 1 : ℕ) : ℤ) ≤ x ∧ x ≤ ((n + 1 : ℕ) : ℤ)) = true :=
      decide_eq_true (by omega)
    have hu : state 467 n x 1 = true := by
      rw [q467_far n x 1 (by omega)]
      exact decide_eq_true (by omega)
    rw [q467_ax, hc, hl, hr, hu, ht]
    decide
  · -- x = -(n : ℤ)
    have hc : state 467 n (x) 0 = false := by
      rw [h (x)]
      exact decide_eq_false (by omega)
    have hl : state 467 n (x - 1) 0 = true := by
      rw [h (x - 1)]
      exact decide_eq_true (by omega)
    have hr : state 467 n (x + 1) 0 = false := by
      rw [h (x + 1)]
      exact decide_eq_false (by omega)
    have ht : decide (-((n + 1 : ℕ) : ℤ) ≤ x ∧ x ≤ ((n + 1 : ℕ) : ℤ)) = true :=
      decide_eq_true (by omega)
    have hu : state 467 n x 1 = true := by
      rw [q467_far n x 1 (by omega)]
      exact decide_eq_true (by omega)
    rw [q467_ax, hc, hl, hr, hu, ht]
    decide
  · -- (-(n : ℤ) < x ∧ x < (n : ℤ))
    have hc : state 467 n (x) 0 = false := by
      rw [h (x)]
      exact decide_eq_false (by omega)
    have hl : state 467 n (x - 1) 0 = false := by
      rw [h (x - 1)]
      exact decide_eq_false (by omega)
    have hr : state 467 n (x + 1) 0 = false := by
      rw [h (x + 1)]
      exact decide_eq_false (by omega)
    have ht : decide (-((n + 1 : ℕ) : ℤ) ≤ x ∧ x ≤ ((n + 1 : ℕ) : ℤ)) = true :=
      decide_eq_true (by omega)
    rw [q467_ax, hc, hl, hr, ht]
    generalize state 467 n x 1 = u
    cases u <;> decide
  · -- x = (n : ℤ)
    have hc : state 467 n (x) 0 = false := by
      rw [h (x)]
      exact decide_eq_false (by omega)
    have hl : state 467 n (x - 1) 0 = false := by
      rw [h (x - 1)]
      exact decide_eq_false (by omega)
    have hr : state 467 n (x + 1) 0 = true := by
      rw [h (x + 1)]
      exact decide_eq_true (by omega)
    have ht : decide (-((n + 1 : ℕ) : ℤ) ≤ x ∧ x ≤ ((n + 1 : ℕ) : ℤ)) = true :=
      decide_eq_true (by omega)
    have hu : state 467 n x 1 = true := by
      rw [q467_far n x 1 (by omega)]
      exact decide_eq_true (by omega)
    rw [q467_ax, hc, hl, hr, hu, ht]
    decide
  · -- x = (n : ℤ) + 1
    have hc : state 467 n (x) 0 = true := by
      rw [h (x)]
      exact decide_eq_true (by omega)
    have hl : state 467 n (x - 1) 0 = false := by
      rw [h (x - 1)]
      exact decide_eq_false (by omega)
    have hr : state 467 n (x + 1) 0 = true := by
      rw [h (x + 1)]
      exact decide_eq_true (by omega)
    have ht : decide (-((n + 1 : ℕ) : ℤ) ≤ x ∧ x ≤ ((n + 1 : ℕ) : ℤ)) = true :=
      decide_eq_true (by omega)
    have hu : state 467 n x 1 = true := by
      rw [q467_far n x 1 (by omega)]
      exact decide_eq_true (by omega)
    rw [q467_ax, hc, hl, hr, hu, ht]
    decide

/-- The x-axis from stage 2 on: full at even stages, empty at odd stages. -/
lemma q467_rows (j : ℕ) :
    (∀ x : ℤ, state 467 (2 * j + 2) x 0 =
      decide (-((2 * j + 2 : ℕ) : ℤ) ≤ x ∧ x ≤ ((2 * j + 2 : ℕ) : ℤ))) ∧
    (∀ x : ℤ, state 467 (2 * j + 2 + 1) x 0 =
      decide (x < -((2 * j + 2 + 1 : ℕ) : ℤ) ∨ ((2 * j + 2 + 1 : ℕ) : ℤ) < x)) := by
  induction j with
  | zero =>
    have hA : ∀ x : ℤ, state 467 (2 * 0 + 2) x 0 =
        decide (-((2 * 0 + 2 : ℕ) : ℤ) ≤ x ∧ x ≤ ((2 * 0 + 2 : ℕ) : ℤ)) := q467_row2
    exact ⟨hA, q467_EO (2 * 0 + 2) (by norm_num) (by norm_num) hA⟩
  | succ j ih =>
    have hA : ∀ x : ℤ, state 467 (2 * (j + 1) + 2) x 0 =
        decide (-((2 * (j + 1) + 2 : ℕ) : ℤ) ≤ x ∧ x ≤ ((2 * (j + 1) + 2 : ℕ) : ℤ)) := by
      have e : 2 * (j + 1) + 2 = 2 * j + 2 + 1 + 1 := by ring
      rw [e]
      exact q467_OE (2 * j + 2 + 1) (by omega) (by omega) ih.2
    exact ⟨hA, q467_EO (2 * (j + 1) + 2) (by omega) (by omega) hA⟩

/-- The local rule: bit `c + 2 s` of 209, where `s` is the number of ON neighbours. -/
def q209_nx (c l r d u : Bool) : Bool :=
  Nat.testBit 209 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

lemma q209_succ (n : ℕ) (x y : ℤ) : state 209 (n + 1) x y =
    q209_nx (state 209 n x y) (state 209 n (x - 1) y) (state 209 n (x + 1) y) (state 209 n x (y - 1))
      (state 209 n x (y + 1)) := rfl

lemma q209_zero (x y : ℤ) : state 209 0 x y = decide (x = 0 ∧ y = 0) := rfl

/-- Light cone: outside the diamond `|x| + |y| ≤ n` every cell has the background value,
which is OFF at even and ON at odd stages. -/
lemma q209_far (n : ℕ) : ∀ x y : ℤ,
    ((n : ℤ) < x + y ∨ (n : ℤ) < x - y ∨ (n : ℤ) < y - x ∨ (n : ℤ) < -x - y) →
    state 209 n x y = decide (n % 2 = 1) := by
  induction n with
  | zero =>
    intro x y h
    have h1 : decide (x = 0 ∧ y = 0) = false := decide_eq_false (by omega)
    have h2 : decide (0 % 2 = 1) = false := by decide
    rw [q209_zero, h1, h2]
  | succ n ih =>
    intro x y h
    rw [q209_succ, ih x y (by omega), ih (x - 1) y (by omega), ih (x + 1) y (by omega),
      ih x (y - 1) (by omega), ih x (y + 1) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h0
    · have e1 : decide (n % 2 = 1) = false := decide_eq_false (by omega)
      have e2 : decide ((n + 1) % 2 = 1) = true := decide_eq_true (by omega)
      rw [e1, e2]
      decide
    · have e1 : decide (n % 2 = 1) = true := decide_eq_true (by omega)
      have e2 : decide ((n + 1) % 2 = 1) = false := decide_eq_false (by omega)
      rw [e1, e2]
      decide

/-- The pattern is symmetric under the reflection `y ↦ -y`. -/
lemma q209_sym (n : ℕ) : ∀ x y : ℤ, state 209 n x (-y) = state 209 n x y := by
  induction n with
  | zero =>
    intro x y
    rw [q209_zero, q209_zero, decide_eq_decide]
    omega
  | succ n ih =>
    intro x y
    have h1 : state 209 n x (-y - 1) = state 209 n x (y + 1) := by
      rw [show -y - 1 = -(y + 1) by ring]
      exact ih x (y + 1)
    have h2 : state 209 n x (-y + 1) = state 209 n x (y - 1) := by
      rw [show -y + 1 = -(y - 1) by ring]
      exact ih x (y - 1)
    rw [q209_succ, q209_succ, ih x y, ih (x - 1) y, ih (x + 1) y, h1, h2]
    unfold q209_nx
    congr 1
    omega

/-- On the x-axis the two vertical neighbours are equal. -/
lemma q209_ax (n : ℕ) (x : ℤ) : state 209 (n + 1) x 0 =
    q209_nx (state 209 n x 0) (state 209 n (x - 1) 0) (state 209 n (x + 1) 0) (state 209 n x 1) (state 209 n x 1) := by
  have h : state 209 n x (0 - 1) = state 209 n x (0 + 1) := by
    rw [show (0 : ℤ) - 1 = -(0 + 1) by norm_num]
    exact q209_sym n x (0 + 1)
  rw [q209_succ, h, show (0 : ℤ) + 1 = 1 by norm_num]

lemma q209_row2 (x : ℤ) : state 209 2 x 0 = decide (-((2 * 0 + 2 : ℕ) : ℤ) ≤ x ∧ x ≤ ((2 * 0 + 2 : ℕ) : ℤ)) := by
  rcases (by omega : (x < -2 ∨ 2 < x) ∨ (-2 ≤ x ∧ x ≤ 2)) with h | ⟨h1, h2⟩
  · have ht : decide (-((2 * 0 + 2 : ℕ) : ℤ) ≤ x ∧ x ≤ ((2 * 0 + 2 : ℕ) : ℤ)) = false :=
      decide_eq_false (by omega)
    have h2 : decide (2 % 2 = 1) = false := by decide
    rw [q209_far 2 x 0 (by omega), ht, h2]
  · interval_cases x <;> decide

/-- A full even row (ON exactly on `[-n, n]`) is followed by an empty row (OFF exactly on `[-n-1, n+1]`). -/
lemma q209_EO (n : ℕ) (hn : n % 2 = 0) (h1n : 1 ≤ n)
    (h : ∀ x : ℤ, state 209 n x 0 = decide (-(n : ℤ) ≤ x ∧ x ≤ (n : ℤ))) :
    ∀ x : ℤ, state 209 (n + 1) x 0 = decide (x < -((n + 1 : ℕ) : ℤ) ∨ ((n + 1 : ℕ) : ℤ) < x) := by
  intro x
  rcases (by omega : (x < -((n : ℤ) + 1) ∨ (n : ℤ) + 1 < x) ∨ x = -((n : ℤ) + 1) ∨ x = -(n : ℤ) ∨
      (-(n : ℤ) < x ∧ x < (n : ℤ)) ∨ x = (n : ℤ) ∨ x = (n : ℤ) + 1) with hx | hx | hx | hx | hx | hx
  · have ht : decide (x < -((n + 1 : ℕ) : ℤ) ∨ ((n + 1 : ℕ) : ℤ) < x) = true :=
      decide_eq_true (by omega)
    have hb : decide ((n + 1) % 2 = 1) = true := decide_eq_true (by omega)
    rw [q209_far (n + 1) x 0 (by omega), ht, hb]
  · -- x = -((n : ℤ) + 1)
    have hc : state 209 n (x) 0 = false := by
      rw [h (x)]
      exact decide_eq_false (by omega)
    have hl : state 209 n (x - 1) 0 = false := by
      rw [h (x - 1)]
      exact decide_eq_false (by omega)
    have hr : state 209 n (x + 1) 0 = true := by
      rw [h (x + 1)]
      exact decide_eq_true (by omega)
    have ht : decide (x < -((n + 1 : ℕ) : ℤ) ∨ ((n + 1 : ℕ) : ℤ) < x) = false :=
      decide_eq_false (by omega)
    have hu : state 209 n x 1 = false := by
      rw [q209_far n x 1 (by omega)]
      exact decide_eq_false (by omega)
    rw [q209_ax, hc, hl, hr, hu, ht]
    decide
  · -- x = -(n : ℤ)
    have hc : state 209 n (x) 0 = true := by
      rw [h (x)]
      exact decide_eq_true (by omega)
    have hl : state 209 n (x - 1) 0 = false := by
      rw [h (x - 1)]
      exact decide_eq_false (by omega)
    have hr : state 209 n (x + 1) 0 = true := by
      rw [h (x + 1)]
      exact decide_eq_true (by omega)
    have ht : decide (x < -((n + 1 : ℕ) : ℤ) ∨ ((n + 1 : ℕ) : ℤ) < x) = false :=
      decide_eq_false (by omega)
    have hu : state 209 n x 1 = false := by
      rw [q209_far n x 1 (by omega)]
      exact decide_eq_false (by omega)
    rw [q209_ax, hc, hl, hr, hu, ht]
    decide
  · -- (-(n : ℤ) < x ∧ x < (n : ℤ))
    have hc : state 209 n (x) 0 = true := by
      rw [h (x)]
      exact decide_eq_true (by omega)
    have hl : state 209 n (x - 1) 0 = true := by
      rw [h (x - 1)]
      exact decide_eq_true (by omega)
    have hr : state 209 n (x + 1) 0 = true := by
      rw [h (x + 1)]
      exact decide_eq_true (by omega)
    have ht : decide (x < -((n + 1 : ℕ) : ℤ) ∨ ((n + 1 : ℕ) : ℤ) < x) = false :=
      decide_eq_false (by omega)
    rw [q209_ax, hc, hl, hr, ht]
    generalize state 209 n x 1 = u
    cases u <;> decide
  · -- x = (n : ℤ)
    have hc : state 209 n (x) 0 = true := by
      rw [h (x)]
      exact decide_eq_true (by omega)
    have hl : state 209 n (x - 1) 0 = true := by
      rw [h (x - 1)]
      exact decide_eq_true (by omega)
    have hr : state 209 n (x + 1) 0 = false := by
      rw [h (x + 1)]
      exact decide_eq_false (by omega)
    have ht : decide (x < -((n + 1 : ℕ) : ℤ) ∨ ((n + 1 : ℕ) : ℤ) < x) = false :=
      decide_eq_false (by omega)
    have hu : state 209 n x 1 = false := by
      rw [q209_far n x 1 (by omega)]
      exact decide_eq_false (by omega)
    rw [q209_ax, hc, hl, hr, hu, ht]
    decide
  · -- x = (n : ℤ) + 1
    have hc : state 209 n (x) 0 = false := by
      rw [h (x)]
      exact decide_eq_false (by omega)
    have hl : state 209 n (x - 1) 0 = true := by
      rw [h (x - 1)]
      exact decide_eq_true (by omega)
    have hr : state 209 n (x + 1) 0 = false := by
      rw [h (x + 1)]
      exact decide_eq_false (by omega)
    have ht : decide (x < -((n + 1 : ℕ) : ℤ) ∨ ((n + 1 : ℕ) : ℤ) < x) = false :=
      decide_eq_false (by omega)
    have hu : state 209 n x 1 = false := by
      rw [q209_far n x 1 (by omega)]
      exact decide_eq_false (by omega)
    rw [q209_ax, hc, hl, hr, hu, ht]
    decide

/-- An empty odd row (OFF exactly on `[-n, n]`) is followed by a full row (ON exactly on `[-n-1, n+1]`). -/
lemma q209_OE (n : ℕ) (hn : n % 2 = 1) (_h1n : 1 ≤ n)
    (h : ∀ x : ℤ, state 209 n x 0 = decide (x < -(n : ℤ) ∨ (n : ℤ) < x)) :
    ∀ x : ℤ, state 209 (n + 1) x 0 = decide (-((n + 1 : ℕ) : ℤ) ≤ x ∧ x ≤ ((n + 1 : ℕ) : ℤ)) := by
  intro x
  rcases (by omega : (x < -((n : ℤ) + 1) ∨ (n : ℤ) + 1 < x) ∨ x = -((n : ℤ) + 1) ∨ x = -(n : ℤ) ∨
      (-(n : ℤ) < x ∧ x < (n : ℤ)) ∨ x = (n : ℤ) ∨ x = (n : ℤ) + 1) with hx | hx | hx | hx | hx | hx
  · have ht : decide (-((n + 1 : ℕ) : ℤ) ≤ x ∧ x ≤ ((n + 1 : ℕ) : ℤ)) = false :=
      decide_eq_false (by omega)
    have hb : decide ((n + 1) % 2 = 1) = false := decide_eq_false (by omega)
    rw [q209_far (n + 1) x 0 (by omega), ht, hb]
  · -- x = -((n : ℤ) + 1)
    have hc : state 209 n (x) 0 = true := by
      rw [h (x)]
      exact decide_eq_true (by omega)
    have hl : state 209 n (x - 1) 0 = true := by
      rw [h (x - 1)]
      exact decide_eq_true (by omega)
    have hr : state 209 n (x + 1) 0 = false := by
      rw [h (x + 1)]
      exact decide_eq_false (by omega)
    have ht : decide (-((n + 1 : ℕ) : ℤ) ≤ x ∧ x ≤ ((n + 1 : ℕ) : ℤ)) = true :=
      decide_eq_true (by omega)
    have hu : state 209 n x 1 = true := by
      rw [q209_far n x 1 (by omega)]
      exact decide_eq_true (by omega)
    rw [q209_ax, hc, hl, hr, hu, ht]
    decide
  · -- x = -(n : ℤ)
    have hc : state 209 n (x) 0 = false := by
      rw [h (x)]
      exact decide_eq_false (by omega)
    have hl : state 209 n (x - 1) 0 = true := by
      rw [h (x - 1)]
      exact decide_eq_true (by omega)
    have hr : state 209 n (x + 1) 0 = false := by
      rw [h (x + 1)]
      exact decide_eq_false (by omega)
    have ht : decide (-((n + 1 : ℕ) : ℤ) ≤ x ∧ x ≤ ((n + 1 : ℕ) : ℤ)) = true :=
      decide_eq_true (by omega)
    have hu : state 209 n x 1 = true := by
      rw [q209_far n x 1 (by omega)]
      exact decide_eq_true (by omega)
    rw [q209_ax, hc, hl, hr, hu, ht]
    decide
  · -- (-(n : ℤ) < x ∧ x < (n : ℤ))
    have hc : state 209 n (x) 0 = false := by
      rw [h (x)]
      exact decide_eq_false (by omega)
    have hl : state 209 n (x - 1) 0 = false := by
      rw [h (x - 1)]
      exact decide_eq_false (by omega)
    have hr : state 209 n (x + 1) 0 = false := by
      rw [h (x + 1)]
      exact decide_eq_false (by omega)
    have ht : decide (-((n + 1 : ℕ) : ℤ) ≤ x ∧ x ≤ ((n + 1 : ℕ) : ℤ)) = true :=
      decide_eq_true (by omega)
    rw [q209_ax, hc, hl, hr, ht]
    generalize state 209 n x 1 = u
    cases u <;> decide
  · -- x = (n : ℤ)
    have hc : state 209 n (x) 0 = false := by
      rw [h (x)]
      exact decide_eq_false (by omega)
    have hl : state 209 n (x - 1) 0 = false := by
      rw [h (x - 1)]
      exact decide_eq_false (by omega)
    have hr : state 209 n (x + 1) 0 = true := by
      rw [h (x + 1)]
      exact decide_eq_true (by omega)
    have ht : decide (-((n + 1 : ℕ) : ℤ) ≤ x ∧ x ≤ ((n + 1 : ℕ) : ℤ)) = true :=
      decide_eq_true (by omega)
    have hu : state 209 n x 1 = true := by
      rw [q209_far n x 1 (by omega)]
      exact decide_eq_true (by omega)
    rw [q209_ax, hc, hl, hr, hu, ht]
    decide
  · -- x = (n : ℤ) + 1
    have hc : state 209 n (x) 0 = true := by
      rw [h (x)]
      exact decide_eq_true (by omega)
    have hl : state 209 n (x - 1) 0 = false := by
      rw [h (x - 1)]
      exact decide_eq_false (by omega)
    have hr : state 209 n (x + 1) 0 = true := by
      rw [h (x + 1)]
      exact decide_eq_true (by omega)
    have ht : decide (-((n + 1 : ℕ) : ℤ) ≤ x ∧ x ≤ ((n + 1 : ℕ) : ℤ)) = true :=
      decide_eq_true (by omega)
    have hu : state 209 n x 1 = true := by
      rw [q209_far n x 1 (by omega)]
      exact decide_eq_true (by omega)
    rw [q209_ax, hc, hl, hr, hu, ht]
    decide

/-- The x-axis from stage 2 on: full at even stages, empty at odd stages. -/
lemma q209_rows (j : ℕ) :
    (∀ x : ℤ, state 209 (2 * j + 2) x 0 =
      decide (-((2 * j + 2 : ℕ) : ℤ) ≤ x ∧ x ≤ ((2 * j + 2 : ℕ) : ℤ))) ∧
    (∀ x : ℤ, state 209 (2 * j + 2 + 1) x 0 =
      decide (x < -((2 * j + 2 + 1 : ℕ) : ℤ) ∨ ((2 * j + 2 + 1 : ℕ) : ℤ) < x)) := by
  induction j with
  | zero =>
    have hA : ∀ x : ℤ, state 209 (2 * 0 + 2) x 0 =
        decide (-((2 * 0 + 2 : ℕ) : ℤ) ≤ x ∧ x ≤ ((2 * 0 + 2 : ℕ) : ℤ)) := q209_row2
    exact ⟨hA, q209_EO (2 * 0 + 2) (by norm_num) (by norm_num) hA⟩
  | succ j ih =>
    have hA : ∀ x : ℤ, state 209 (2 * (j + 1) + 2) x 0 =
        decide (-((2 * (j + 1) + 2 : ℕ) : ℤ) ≤ x ∧ x ≤ ((2 * (j + 1) + 2 : ℕ) : ℤ)) := by
      have e : 2 * (j + 1) + 2 = 2 * j + 2 + 1 + 1 := by ring
      rw [e]
      exact q209_OE (2 * j + 2 + 1) (by omega) (by omega) ih.2
    exact ⟨hA, q209_EO (2 * (j + 1) + 2) (by omega) (by omega) hA⟩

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

/-- Even stages from 2 on: all `n + 1` digits are 1. -/
lemma q_aE (j : ℕ) : 9 * a (2 * j + 2) + 1 = 10 ^ (2 * j + 2 + 1) := by
  unfold a xaxisLeft10
  have e : ∀ i ∈ Finset.range (2 * j + 2 + 1),
      (state 467 (2 * j + 2) ((i : ℤ) - ((2 * j + 2 : ℕ) : ℤ)) 0).toNat * 10 ^ (2 * j + 2 - i) = 10 ^ (2 * j + 2 - i) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    have hs : state 467 (2 * j + 2) ((i : ℤ) - ((2 * j + 2 : ℕ) : ℤ)) 0 = true := by
      rw [(q467_rows j).1]
      exact decide_eq_true (by omega)
    rw [hs]
    simp
  rw [Finset.sum_congr rfl e]
  exact q_geo_rev (2 * j + 2)

/-- Odd stages from 3 on: all digits are 0. -/
lemma q_aO (j : ℕ) : a (2 * j + 2 + 1) = 0 := by
  unfold a xaxisLeft10
  apply Finset.sum_eq_zero
  intro i hi
  have h := Finset.mem_range.mp hi
  have hs : state 467 (2 * j + 2 + 1) ((i : ℤ) - ((2 * j + 2 + 1 : ℕ) : ℤ)) 0 = false := by
    rw [(q467_rows j).2]
    exact decide_eq_false (by omega)
  rw [hs]
  simp

lemma q_a0 : a 0 = 1 := by decide
lemma q_a1 : a 1 = 1 := by decide
lemma q_a2 : a 2 = 111 := by
  have h := q_aE 0
  norm_num at h
  omega
lemma q_a3 : a 3 = 0 := q_aO 0
lemma q_a4 : a 4 = 11111 := by
  have h : 9 * a 4 + 1 = 10 ^ (2 * 1 + 2 + 1) := q_aE 1
  norm_num at h
  omega
lemma q_a5 : a 5 = 0 := q_aO 1

/-- Even stages from 2 on: all `n + 1` digits are 1. -/
lemma q_bE (j : ℕ) : 9 * A279118 (2 * j + 2) + 1 = 10 ^ (2 * j + 2 + 1) := by
  unfold A279118 xaxisLeft10
  have e : ∀ i ∈ Finset.range (2 * j + 2 + 1),
      (state 209 (2 * j + 2) ((i : ℤ) - ((2 * j + 2 : ℕ) : ℤ)) 0).toNat * 10 ^ (2 * j + 2 - i) = 10 ^ (2 * j + 2 - i) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    have hs : state 209 (2 * j + 2) ((i : ℤ) - ((2 * j + 2 : ℕ) : ℤ)) 0 = true := by
      rw [(q209_rows j).1]
      exact decide_eq_true (by omega)
    rw [hs]
    simp
  rw [Finset.sum_congr rfl e]
  exact q_geo_rev (2 * j + 2)

/-- Odd stages from 3 on: all digits are 0. -/
lemma q_bO (j : ℕ) : A279118 (2 * j + 2 + 1) = 0 := by
  unfold A279118 xaxisLeft10
  apply Finset.sum_eq_zero
  intro i hi
  have h := Finset.mem_range.mp hi
  have hs : state 209 (2 * j + 2 + 1) ((i : ℤ) - ((2 * j + 2 + 1 : ℕ) : ℤ)) 0 = false := by
    rw [(q209_rows j).2]
    exact decide_eq_false (by omega)
  rw [hs]
  simp

lemma q_b0 : A279118 0 = 1 := by decide
lemma q_b1 : A279118 1 = 0 := by decide
lemma q_b2 : A279118 2 = 111 := by
  have h := q_bE 0
  norm_num at h
  omega
lemma q_b3 : A279118 3 = 0 := q_bO 0
lemma q_b4 : A279118 4 = 11111 := by
  have h : 9 * A279118 4 + 1 = 10 ^ (2 * 1 + 2 + 1) := q_bE 1
  norm_num at h
  omega
lemma q_b5 : A279118 5 = 0 := q_bO 1

lemma q_rec (m : ℕ) : (a (m + 6) : ℤ) = 101 * a (m + 4) - 100 * a (m + 2) := by
  rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
  · have h1 : 9 * a (2 * i + 6) + 1 = 10 ^ (2 * (i + 2) + 2 + 1) := q_aE (i + 2)
    have h2 : 9 * a (2 * i + 4) + 1 = 10 ^ (2 * (i + 1) + 2 + 1) := q_aE (i + 1)
    have h3 : 9 * a (2 * i + 2) + 1 = 10 ^ (2 * i + 2 + 1) := q_aE i
    have e1 : (10 : ℕ) ^ (2 * (i + 2) + 2 + 1) = 10000 * 10 ^ (2 * i + 2 + 1) := by ring
    have e2 : (10 : ℕ) ^ (2 * (i + 1) + 2 + 1) = 100 * 10 ^ (2 * i + 2 + 1) := by ring
    rw [e1] at h1
    rw [e2] at h2
    omega
  · have h1 : a (2 * i + 1 + 6) = 0 := q_aO (i + 2)
    have h2 : a (2 * i + 1 + 4) = 0 := q_aO (i + 1)
    have h3 : a (2 * i + 1 + 2) = 0 := q_aO i
    rw [h1, h2, h3]
    norm_num

end A282411Corrected

open OMA.S_oeis_a282411_c2 A282411Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a282411_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · have h := q_aE j
      have hz : (10 : ℤ) ^ (1 + (2 * j + 2)) = 9 * (a (2 * j + 2) : ℤ) + 1 := by
        rw [show 1 + (2 * j + 2) = 2 * j + 2 + 1 by ring]
        exact_mod_cast h.symm
      have p1 : (-1 : ℤ) ^ (2 * j + 2) = 1 := Even.neg_one_pow ⟨j + 1, by ring⟩
      rw [hz, p1]
      omega
    · have h : a (2 * j + 1 + 2) = 0 := q_aO j
      have p1 : (-1 : ℤ) ^ (2 * j + 1 + 2) = -1 := Odd.neg_one_pow ⟨j + 1, by ring⟩
      rw [h, p1]
      norm_num
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have e1 : m + 6 - 2 = m + 4 := by omega
    have e2 : m + 6 - 4 = m + 2 := by omega
    rw [e1, e2]
    exact q_rec m
  · have hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : ℤ⟦X⟧) = C (OfNat.ofNat c) :=
      fun c _ => (map_ofNat C c).symm
    have h1 : ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) : ℤ⟦X⟧) =
        1 - C 101 * X ^ 2 + C 100 * X ^ 4 := by
      rw [← hC 101, ← hC 100]
      ring
    have h2 : (1 + X + 10 * X ^ 2 - 101 * X ^ 3 + 100 * X ^ 5 : ℤ⟦X⟧) =
        1 + X ^ 1 + C 10 * X ^ 2 - C 101 * X ^ 3 + C 100 * X ^ 5 := by
      rw [← hC 10, ← hC 101, ← hC 100]
      ring
    rw [h1, h2, mul_add, mul_sub, mul_one,
      mul_left_comm (mk fun n => (a n : ℤ)) (C 101) (X ^ 2),
      mul_left_comm (mk fun n => (a n : ℤ)) (C 100) (X ^ 4)]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_C, coeff_X_pow,
      coeff_mk]
    rcases Nat.lt_or_ge n 6 with h | h
    · interval_cases n <;> simp [q_a0, q_a1, q_a2, q_a3, q_a4, q_a5]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      have e1 : m + 6 - 2 = m + 4 := by omega
      have e2 : m + 6 - 4 = m + 2 := by omega
      simp only [e1, e2]
      have hr := q_rec m
      simp
      linarith
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · have h1 := q_aE j
      have h2 := q_bE j
      omega
    · have h1 : a (2 * j + 1 + 2) = 0 := q_aO j
      rw [h1]
      exact (q_bO j).symm

