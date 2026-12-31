import OMAStatements.S_oeis_a279498_c2

import Mathlib

/-!
 OEIS A279498 (2D Rule 161, x-axis): g.f. and recurrence for n > 10
Original proof by chalu72, Apache-2.0, commit c51ec85 on branch a279498-corrected.
Source: https://github.com/chalu72/open-math-agents/commit/c51ec85
Adapted to the renamed corrected statement.

The whole octant is given by an explicit computable formula (wave, stripes, interface, special rows); the local rule is
checked on finite boxes by `decide` after shift invariances, and induction on time gives the pattern.
-/

namespace A279498Corrected
open OMA.S_oeis_a279498_c2 PowerSeries

/-- The local rule: bit `c + 2 s` of 161, where `s` is the number of ON neighbours. -/
def nx (c l r d u : Bool) : Bool :=
  Nat.testBit 161 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

lemma q_succ (n : ℕ) (x y : ℤ) : state (n + 1) x y =
    nx (state n x y) (state n (x - 1) y) (state n (x + 1) y) (state n x (y - 1))
      (state n x (y + 1)) := rfl

lemma q_zero (x y : ℤ) : state 0 x y = decide (x = 0 ∧ y = 0) := rfl

/-- Outside the light cone the cells blink: OFF at even times, ON at odd times. -/
lemma q_bg (n : ℕ) : ∀ x y : ℤ,
    ((n : ℤ) < x + y ∨ (n : ℤ) < x - y ∨ (n : ℤ) < y - x ∨ (n : ℤ) < -x - y) →
    state n x y = decide (n % 2 = 1) := by
  induction n with
  | zero =>
    intro x y h
    rw [q_zero, decide_eq_decide]
    omega
  | succ n ih =>
    intro x y h
    rw [q_succ, ih x y (by omega), ih (x - 1) y (by omega), ih (x + 1) y (by omega),
      ih x (y - 1) (by omega), ih x (y + 1) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
    · rw [decide_eq_false (show ¬ n % 2 = 1 by omega), decide_eq_true (show (n + 1) % 2 = 1 by omega)]
      decide
    · rw [decide_eq_true h2, decide_eq_false (show ¬ (n + 1) % 2 = 1 by omega)]
      decide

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

/-- The pattern is symmetric under the reflection in the diagonal. -/
lemma q_symD (n : ℕ) : ∀ x y : ℤ, state n y x = state n x y := by
  induction n with
  | zero =>
    intro x y
    rw [q_zero, q_zero, decide_eq_decide]
    omega
  | succ n ih =>
    intro x y
    have h1 : state n (y - 1) x = state n x (y - 1) := ih x (y - 1)
    have h2 : state n (y + 1) x = state n x (y + 1) := ih x (y + 1)
    have h3 : state n y (x - 1) = state n (x - 1) y := ih (x - 1) y
    have h4 : state n y (x + 1) = state n (x + 1) y := ih (x + 1) y
    rw [q_succ, q_succ, ih x y, h1, h2, h3, h4]
    unfold nx
    congr 1
    omega

/-- The offset of the interface between the wave and the stripes. -/
def qcc (s : ℕ) : ℕ := if s % 4 < 2 then 3 else 1

lemma qcc_le (s : ℕ) : qcc s ≤ 3 := by
  unfold qcc
  split_ifs <;> omega

lemma qcc_ge (s : ℕ) : 1 ≤ qcc s := by
  unfold qcc
  split_ifs <;> omega

/-- The wave along the edge of the light cone: period 4 in time, period 12 in the distance from the edge. -/
def qW (τ r : ℕ) : Bool :=
  decide ((τ = 0 ∧ (r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 6 ∨ r = 8)) ∨
    (τ = 1 ∧ (r = 0 ∨ r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 11)) ∨
    (τ = 2 ∧ (r = 0 ∨ r = 2 ∨ r = 8 ∨ r = 9 ∨ r = 10)) ∨
    (τ = 3 ∧ (r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 9 ∨ r = 11)))

/-- The pattern in the octant `0 ≤ y ≤ x`: `qF t j y` is the cell `(t + 2 - j, y)` at time `t`. -/
def qF (t j y : ℕ) : Bool :=
  if j < y + 2 then decide (t % 2 = 1)
  else if y = 0 then decide (t % 2 = 0 ∧ (j % 2 = 0 ∨ j = 5 ∨ (j = 7 ∧ t % 4 = 0)))
  else if y = 1 then decide ((t % 2 = 0 ∧ (j = 3 ∨ j = 5 ∨ (t % 4 = 0 ∧ (j = 6 ∨ j = 7)))) ∨
    (t % 2 = 1 ∧ j % 2 = 0 ∧ ((t % 4 = 1 ∧ 6 ≤ j) ∨ (t % 4 = 3 ∧ 8 ≤ j))))
  else if y = 2 ∧ t % 4 = 3 ∧ j = 12 then true
  else if j ≤ 4 * y + qcc (y + t) then
    (if j = y + 2 then decide (t % 2 = 0) else if j = y + 3 then false
     else qW (t % 4) ((j - y - 2) % 12))
  else decide ((t + j + y) % 4 = 2)

lemma qF_gen (t j y : ℕ) (hy : 3 ≤ y) (hj : y + 4 ≤ j) : qF t j y =
    if j ≤ 4 * y + qcc (y + t) then qW (t % 4) ((j - y - 2) % 12) else decide ((t + j + y) % 4 = 2) := by
  unfold qF
  rw [if_neg (show ¬ j < y + 2 by omega), if_neg (show ¬ y = 0 by omega), if_neg (show ¬ y = 1 by omega),
    if_neg (show ¬ (y = 2 ∧ t % 4 = 3 ∧ j = 12) by omega)]
  by_cases h : j ≤ 4 * y + qcc (y + t)
  · rw [if_pos h, if_pos h, if_neg (show ¬ j = y + 2 by omega), if_neg (show ¬ j = y + 3 by omega)]
  · rw [if_neg h, if_neg h]

lemma qF_wave (t j y : ℕ) (hy : 2 ≤ y) (hj : j ≤ 4 * y + qcc (y + t)) : qF t j y =
    if j < y + 2 then decide (t % 2 = 1) else if j = y + 2 then decide (t % 2 = 0)
    else if j = y + 3 then false else qW (t % 4) ((j - y - 2) % 12) := by
  have hc := qcc_le (y + t)
  unfold qF
  by_cases h0 : j < y + 2
  · rw [if_pos h0, if_pos h0]
  · rw [if_neg h0, if_neg h0, if_neg (show ¬ y = 0 by omega), if_neg (show ¬ y = 1 by omega),
      if_neg (show ¬ (y = 2 ∧ t % 4 = 3 ∧ j = 12) by omega), if_pos hj]

/-- Shift invariance of the formula: 16 cells along the row and 4 rows up. -/
lemma qF_s16 (t j y : ℕ) (hy : 3 ≤ y) (hj : y + 4 ≤ j) : qF t (j + 16) (y + 4) = qF t j y := by
  rw [qF_gen t (j + 16) (y + 4) (by omega) (by omega), qF_gen t j y hy hj]
  have e1 : qcc (y + 4 + t) = qcc (y + t) := by
    unfold qcc
    rw [show (y + 4 + t) % 4 = (y + t) % 4 by omega]
  have e2 : (j + 16 - (y + 4) - 2) % 12 = (j - y - 2) % 12 := by omega
  have e3 : (t + (j + 16) + (y + 4)) % 4 = (t + j + y) % 4 := by omega
  rw [e1, e2, e3]
  by_cases h : j ≤ 4 * y + qcc (y + t)
  · rw [if_pos h, if_pos (show j + 16 ≤ 4 * (y + 4) + qcc (y + t) by omega)]
  · rw [if_neg h, if_neg (show ¬ j + 16 ≤ 4 * (y + 4) + qcc (y + t) by omega)]

/-- Shift invariance in the wave zone: along the diagonal. -/
lemma qF_s11 (t j y : ℕ) (hy : 2 ≤ y) (hj : j ≤ 4 * y + qcc (y + t)) :
    qF t (j + 1) (y + 1) = qF t j y := by
  have h1 := qcc_ge (y + 1 + t)
  have h2 := qcc_le (y + t)
  rw [qF_wave t (j + 1) (y + 1) (by omega) (by omega), qF_wave t j y hy hj,
    show (j + 1 - (y + 1) - 2) % 12 = (j - y - 2) % 12 by omega]
  by_cases a : j < y + 2
  · rw [if_pos a, if_pos (show j + 1 < y + 1 + 2 by omega)]
  · rw [if_neg a, if_neg (show ¬ j + 1 < y + 1 + 2 by omega)]
    by_cases b : j = y + 2
    · rw [if_pos b, if_pos (show j + 1 = y + 1 + 2 by omega)]
    · rw [if_neg b, if_neg (show ¬ j + 1 = y + 1 + 2 by omega)]
      by_cases c : j = y + 3
      · rw [if_pos c, if_pos (show j + 1 = y + 1 + 3 by omega)]
      · rw [if_neg c, if_neg (show ¬ j + 1 = y + 1 + 3 by omega)]

/-- Shift invariance behind the interface: 4 cells along the row. -/
lemma qF_s4 (t j y : ℕ) (h1 : 4 * y + 5 ≤ j) (h2 : 8 ≤ j) : qF t (j + 4) y = qF t j y := by
  have hc := qcc_le (y + t)
  unfold qF
  rw [if_neg (show ¬ j + 4 < y + 2 by omega), if_neg (show ¬ j < y + 2 by omega)]
  by_cases a : y = 0
  · rw [if_pos a, if_pos a, decide_eq_decide]
    omega
  · rw [if_neg a, if_neg a]
    by_cases b : y = 1
    · rw [if_pos b, if_pos b, decide_eq_decide]
      omega
    · rw [if_neg b, if_neg b, if_neg (show ¬ (y = 2 ∧ t % 4 = 3 ∧ j + 4 = 12) by omega),
        if_neg (show ¬ (y = 2 ∧ t % 4 = 3 ∧ j = 12) by omega),
        if_neg (show ¬ j + 4 ≤ 4 * y + qcc (y + t) by omega),
        if_neg (show ¬ j ≤ 4 * y + qcc (y + t) by omega), decide_eq_decide]
      omega

/-- The formula has period 4 in time. -/
lemma qF_st (t j y : ℕ) : qF (t + 4) j y = qF t j y := by
  have e1 : (t + 4) % 2 = t % 2 := by omega
  have e2 : (t + 4) % 4 = t % 4 := by omega
  have e3 : qcc (y + (t + 4)) = qcc (y + t) := by
    unfold qcc
    rw [show (y + (t + 4)) % 4 = (y + t) % 4 by omega]
  have e4 : (t + 4 + j + y) % 4 = (t + j + y) % 4 := by omega
  unfold qF
  rw [e1, e2, e3, e4]

/-- `p k` holds for all `k < n`. -/
def qall (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => p n && qall p n

lemma qall_ok (p : ℕ → Bool) (n : ℕ) (h : qall p n = true) : ∀ k : ℕ, k < n → p k = true := by
  induction n with
  | zero =>
    intro k hk
    omega
  | succ n ih =>
    intro k hk
    have h' : (p n && qall p n) = true := h
    rw [Bool.and_eq_true] at h'
    rcases (by omega : k = n ∨ k < n) with h2 | h2
    · rw [h2]
      exact h'.1
    · exact ih h'.2 k h2

/-- The local rule at a cell inside the octant. -/
def qi (t j y : ℕ) : Bool :=
  qF (t + 1) (j + 1) y == nx (qF t j y) (qF t (j + 1) y) (qF t (j - 1) y) (qF t j (y - 1)) (qF t j (y + 1))

lemma qi_s16 (t j y : ℕ) (hy : 4 ≤ y) (hj : y + 5 ≤ j) : qi t (j + 16) (y + 4) = qi t j y := by
  unfold qi
  rw [show j + 16 + 1 = j + 1 + 16 by omega, show j + 16 - 1 = j - 1 + 16 by omega,
    show y + 4 - 1 = y - 1 + 4 by omega, show y + 4 + 1 = y + 1 + 4 by omega,
    qF_s16 (t + 1) (j + 1) y (by omega) (by omega), qF_s16 t j y (by omega) (by omega),
    qF_s16 t (j + 1) y (by omega) (by omega), qF_s16 t (j - 1) y (by omega) (by omega),
    qF_s16 t j (y - 1) (by omega) (by omega), qF_s16 t j (y + 1) (by omega) (by omega)]

lemma qi_s11 (t j y : ℕ) (hy : 3 ≤ y) (hj : j + 3 ≤ 4 * y) (h1 : 1 ≤ j) : qi t (j + 1) (y + 1) = qi t j y := by
  have c1 := qcc_ge (y + (t + 1))
  have c2 := qcc_ge (y + t)
  have c3 := qcc_ge (y - 1 + t)
  have c4 := qcc_ge (y + 1 + t)
  unfold qi
  rw [show j + 1 - 1 = j - 1 + 1 by omega, show y + 1 - 1 = y - 1 + 1 by omega,
    qF_s11 (t + 1) (j + 1) y (by omega) (by omega), qF_s11 t j y (by omega) (by omega),
    qF_s11 t (j + 1) y (by omega) (by omega), qF_s11 t (j - 1) y (by omega) (by omega),
    qF_s11 t j (y - 1) (by omega) (by omega), qF_s11 t j (y + 1) (by omega) (by omega)]

lemma qi_s4 (t j y : ℕ) (hj : 4 * y + 9 ≤ j) : qi t (j + 4) y = qi t j y := by
  unfold qi
  rw [show j + 4 + 1 = j + 1 + 4 by omega, show j + 4 - 1 = j - 1 + 4 by omega,
    qF_s4 (t + 1) (j + 1) y (by omega) (by omega), qF_s4 t j y (by omega) (by omega),
    qF_s4 t (j + 1) y (by omega) (by omega), qF_s4 t (j - 1) y (by omega) (by omega),
    qF_s4 t j (y - 1) (by omega) (by omega), qF_s4 t j (y + 1) (by omega) (by omega)]

lemma qi_st (t j y : ℕ) : qi (t + 4) j y = qi t j y := by
  unfold qi
  rw [show t + 4 + 1 = t + 1 + 4 by omega, qF_st (t + 1) (j + 1) y, qF_st t j y, qF_st t (j + 1) y,
    qF_st t (j - 1) y, qF_st t j (y - 1), qF_st t j (y + 1)]

def qi_b (t : ℕ) : Bool :=
  qall (fun y => qall (fun j => (!decide (1 ≤ y ∧ y + 1 ≤ j)) || qi t j y) 41) 8

lemma qi_b0 : qi_b 0 = true := by decide

lemma qi_b1 : qi_b 1 = true := by decide

lemma qi_b2 : qi_b 2 = true := by decide

lemma qi_b3 : qi_b 3 = true := by decide

lemma qi_box (t j y : ℕ) (ht : t < 4) (hb0 : j < 41) (hb1 : y < 8) (hc : 1 ≤ y ∧ y + 1 ≤ j) : qi t j y = true := by
  have hall : qi_b t = true := by
    interval_cases t
    · exact qi_b0
    · exact qi_b1
    · exact qi_b2
    · exact qi_b3
  unfold qi_b at hall
  have h0 : qall (fun j => (!decide (1 ≤ y ∧ y + 1 ≤ j)) || qi t j y) 41 = true := qall_ok _ _ hall y hb1
  have h1 : ((!decide (1 ≤ y ∧ y + 1 ≤ j)) || qi t j y) = true := qall_ok _ _ h0 j hb0
  rw [decide_eq_true hc] at h1
  exact h1

/-- The formula satisfies the local rule at every cell off the axis (any cell that is not outside the light cone). -/
lemma qi_all : ∀ n t j y : ℕ, t + j + y = n → 1 ≤ y → y + 1 ≤ j → qi t j y = true := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t j y hn hy hj
    by_cases c0 : 4 ≤ t
    · obtain ⟨t0, rfl⟩ : ∃ t0, t = t0 + 4 := ⟨t - 4, by omega⟩
      rw [qi_st]
      exact ih _ (by omega) t0 j y rfl hy hj
    by_cases c1 : 8 ≤ y ∧ y + 17 ≤ j
    · obtain ⟨j0, rfl⟩ : ∃ j0, j = j0 + 16 := ⟨j - 16, by omega⟩
      obtain ⟨y0, rfl⟩ : ∃ y0, y = y0 + 4 := ⟨y - 4, by omega⟩
      rw [qi_s16 t j0 y0 (by omega) (by omega)]
      exact ih _ (by omega) t j0 y0 rfl (by omega) (by omega)
    by_cases c2 : 4 ≤ y ∧ j + 6 ≤ 4 * y
    · obtain ⟨j0, rfl⟩ : ∃ j0, j = j0 + 1 := ⟨j - 1, by omega⟩
      obtain ⟨y0, rfl⟩ : ∃ y0, y = y0 + 1 := ⟨y - 1, by omega⟩
      rw [qi_s11 t j0 y0 (by omega) (by omega) (by omega)]
      exact ih _ (by omega) t j0 y0 rfl (by omega) (by omega)
    by_cases c3 : 4 * y + 13 ≤ j
    · obtain ⟨j0, rfl⟩ : ∃ j0, j = j0 + 4 := ⟨j - 4, by omega⟩
      rw [qi_s4 t j0 y (by omega)]
      exact ih _ (by omega) t j0 y rfl (by omega) (by omega)
    exact qi_box t j y (by omega) (by omega) (by omega) ⟨hy, hj⟩

/-- The local rule at a cell of the axis (the two vertical neighbours are equal). -/
def qa (t j : ℕ) : Bool :=
  qF (t + 1) (j + 1) 0 == nx (qF t j 0) (qF t (j + 1) 0) (qF t (j - 1) 0) (qF t j 1) (qF t j 1)

lemma qa_s4 (t j : ℕ) (hj : 9 ≤ j) : qa t (j + 4) = qa t j := by
  unfold qa
  rw [show j + 4 + 1 = j + 1 + 4 by omega, show j + 4 - 1 = j - 1 + 4 by omega,
    qF_s4 (t + 1) (j + 1) 0 (by omega) (by omega), qF_s4 t j 0 (by omega) (by omega),
    qF_s4 t (j + 1) 0 (by omega) (by omega), qF_s4 t (j - 1) 0 (by omega) (by omega),
    qF_s4 t j 1 (by omega) (by omega)]

lemma qa_st (t j : ℕ) : qa (t + 4) j = qa t j := by
  unfold qa
  rw [show t + 4 + 1 = t + 1 + 4 by omega, qF_st (t + 1) (j + 1) 0, qF_st t j 0, qF_st t (j + 1) 0,
    qF_st t (j - 1) 0, qF_st t j 1]

def qa_b (t : ℕ) : Bool :=
  qall (fun j => (!decide (1 ≤ j)) || qa t j) 14

lemma qa_b0 : qa_b 0 = true := by decide

lemma qa_b1 : qa_b 1 = true := by decide

lemma qa_b2 : qa_b 2 = true := by decide

lemma qa_b3 : qa_b 3 = true := by decide

lemma qa_box (t j : ℕ) (ht : t < 4) (hb0 : j < 14) (hc : 1 ≤ j) : qa t j = true := by
  have hall : qa_b t = true := by
    interval_cases t
    · exact qa_b0
    · exact qa_b1
    · exact qa_b2
    · exact qa_b3
  unfold qa_b at hall
  have h1 : ((!decide (1 ≤ j)) || qa t j) = true := qall_ok _ _ hall j hb0
  rw [decide_eq_true hc] at h1
  exact h1

lemma qa_all : ∀ n t j : ℕ, t + j = n → 1 ≤ j → qa t j = true := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t j hn hj
    by_cases c0 : 4 ≤ t
    · obtain ⟨t0, rfl⟩ : ∃ t0, t = t0 + 4 := ⟨t - 4, by omega⟩
      rw [qa_st]
      exact ih _ (by omega) t0 j rfl hj
    by_cases c3 : 14 ≤ j
    · obtain ⟨j0, rfl⟩ : ∃ j0, j = j0 + 4 := ⟨j - 4, by omega⟩
      rw [qa_s4 t j0 (by omega)]
      exact ih _ (by omega) t j0 rfl (by omega)
    exact qa_box t j (by omega) (by omega) hj

/-- The local rule at a cell of the diagonal `x = y` (the neighbours beyond the diagonal are mirror images). -/
def qd (t j y : ℕ) : Bool :=
  qF (t + 1) (j + 1) y == nx (qF t j y) (qF t j (y - 1)) (qF t (j - 1) y) (qF t j (y - 1)) (qF t (j - 1) y)

lemma qd_s16 (t j y : ℕ) (hy : 4 ≤ y) (hj : y + 5 ≤ j) : qd t (j + 16) (y + 4) = qd t j y := by
  unfold qd
  rw [show j + 16 + 1 = j + 1 + 16 by omega, show j + 16 - 1 = j - 1 + 16 by omega,
    show y + 4 - 1 = y - 1 + 4 by omega,
    qF_s16 (t + 1) (j + 1) y (by omega) (by omega), qF_s16 t j y (by omega) (by omega),
    qF_s16 t (j - 1) y (by omega) (by omega), qF_s16 t j (y - 1) (by omega) (by omega)]

lemma qd_s11 (t j y : ℕ) (hy : 3 ≤ y) (hj : j + 3 ≤ 4 * y) (h1 : 1 ≤ j) : qd t (j + 1) (y + 1) = qd t j y := by
  have c1 := qcc_ge (y + (t + 1))
  have c2 := qcc_ge (y + t)
  have c3 := qcc_ge (y - 1 + t)
  unfold qd
  rw [show j + 1 - 1 = j - 1 + 1 by omega, show y + 1 - 1 = y - 1 + 1 by omega,
    qF_s11 (t + 1) (j + 1) y (by omega) (by omega), qF_s11 t j y (by omega) (by omega),
    qF_s11 t (j - 1) y (by omega) (by omega), qF_s11 t j (y - 1) (by omega) (by omega)]

lemma qd_s4 (t j y : ℕ) (hj : 4 * y + 6 ≤ j) (h2 : 9 ≤ j) : qd t (j + 4) y = qd t j y := by
  unfold qd
  rw [show j + 4 + 1 = j + 1 + 4 by omega, show j + 4 - 1 = j - 1 + 4 by omega,
    qF_s4 (t + 1) (j + 1) y (by omega) (by omega), qF_s4 t j y (by omega) (by omega),
    qF_s4 t (j - 1) y (by omega) (by omega), qF_s4 t j (y - 1) (by omega) (by omega)]

lemma qd_st (t j y : ℕ) : qd (t + 4) j y = qd t j y := by
  unfold qd
  rw [show t + 4 + 1 = t + 1 + 4 by omega, qF_st (t + 1) (j + 1) y, qF_st t j y,
    qF_st t (j - 1) y, qF_st t j (y - 1)]

def qd_b (t : ℕ) : Bool :=
  qall (fun y => qall (fun j => (!decide (1 ≤ y ∧ y + 1 ≤ j ∧ (t + 2) % 4 = (j + y) % 4)) || qd t j y) 45) 9

lemma qd_b0 : qd_b 0 = true := by decide

lemma qd_b1 : qd_b 1 = true := by decide

lemma qd_b2 : qd_b 2 = true := by decide

lemma qd_b3 : qd_b 3 = true := by decide

lemma qd_box (t j y : ℕ) (ht : t < 4) (hb0 : j < 45) (hb1 : y < 9) (hc : 1 ≤ y ∧ y + 1 ≤ j ∧ (t + 2) % 4 = (j + y) % 4) : qd t j y = true := by
  have hall : qd_b t = true := by
    interval_cases t
    · exact qd_b0
    · exact qd_b1
    · exact qd_b2
    · exact qd_b3
  unfold qd_b at hall
  have h0 : qall (fun j => (!decide (1 ≤ y ∧ y + 1 ≤ j ∧ (t + 2) % 4 = (j + y) % 4)) || qd t j y) 45 = true := qall_ok _ _ hall y hb1
  have h1 : ((!decide (1 ≤ y ∧ y + 1 ≤ j ∧ (t + 2) % 4 = (j + y) % 4)) || qd t j y) = true := qall_ok _ _ h0 j hb0
  rw [decide_eq_true hc] at h1
  exact h1

lemma qd_all : ∀ n t j y : ℕ, t + j + y = n → 1 ≤ y → y + 1 ≤ j → (t + 2) % 4 = (j + y) % 4 →
    qd t j y = true := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t j y hn hy hj hm
    by_cases c0 : 4 ≤ t
    · obtain ⟨t0, rfl⟩ : ∃ t0, t = t0 + 4 := ⟨t - 4, by omega⟩
      rw [qd_st]
      exact ih _ (by omega) t0 j y rfl hy hj (by omega)
    by_cases c1 : 8 ≤ y ∧ y + 17 ≤ j
    · obtain ⟨j0, rfl⟩ : ∃ j0, j = j0 + 16 := ⟨j - 16, by omega⟩
      obtain ⟨y0, rfl⟩ : ∃ y0, y = y0 + 4 := ⟨y - 4, by omega⟩
      rw [qd_s16 t j0 y0 (by omega) (by omega)]
      exact ih _ (by omega) t j0 y0 rfl (by omega) (by omega) (by omega)
    by_cases c2 : 5 ≤ y ∧ j + 9 ≤ 4 * y
    · obtain ⟨j0, rfl⟩ : ∃ j0, j = j0 + 1 + 1 := ⟨j - 2, by omega⟩
      obtain ⟨y0, rfl⟩ : ∃ y0, y = y0 + 1 + 1 := ⟨y - 2, by omega⟩
      rw [qd_s11 t (j0 + 1) (y0 + 1) (by omega) (by omega) (by omega),
        qd_s11 t j0 y0 (by omega) (by omega) (by omega)]
      exact ih _ (by omega) t j0 y0 rfl (by omega) (by omega) (by omega)
    by_cases c3 : 4 * y + 13 ≤ j
    · obtain ⟨j0, rfl⟩ : ∃ j0, j = j0 + 4 := ⟨j - 4, by omega⟩
      rw [qd_s4 t j0 y (by omega) (by omega)]
      exact ih _ (by omega) t j0 y rfl (by omega) (by omega) (by omega)
    exact qd_box t j y (by omega) (by omega) (by omega) ⟨hy, hj, hm⟩

/-- The local rule at the origin (the four neighbours are equal). -/
def qo (t j : ℕ) : Bool :=
  qF (t + 1) (j + 1) 0 ==
    nx (qF t j 0) (qF t (j - 1) 0) (qF t (j - 1) 0) (qF t (j - 1) 0) (qF t (j - 1) 0)

lemma qo_s4 (t j : ℕ) (hj : 9 ≤ j) : qo t (j + 4) = qo t j := by
  unfold qo
  rw [show j + 4 + 1 = j + 1 + 4 by omega, show j + 4 - 1 = j - 1 + 4 by omega,
    qF_s4 (t + 1) (j + 1) 0 (by omega) (by omega), qF_s4 t j 0 (by omega) (by omega),
    qF_s4 t (j - 1) 0 (by omega) (by omega)]

lemma qo_st (t j : ℕ) : qo (t + 4) j = qo t j := by
  unfold qo
  rw [show t + 4 + 1 = t + 1 + 4 by omega, qF_st (t + 1) (j + 1) 0, qF_st t j 0, qF_st t (j - 1) 0]

def qo_b (t : ℕ) : Bool :=
  qall (fun j => (!decide (2 ≤ j ∧ (t + 2) % 4 = j % 4)) || qo t j) 13

lemma qo_b0 : qo_b 0 = true := by decide

lemma qo_b1 : qo_b 1 = true := by decide

lemma qo_b2 : qo_b 2 = true := by decide

lemma qo_b3 : qo_b 3 = true := by decide

lemma qo_box (t j : ℕ) (ht : t < 4) (hb0 : j < 13) (hc : 2 ≤ j ∧ (t + 2) % 4 = j % 4) : qo t j = true := by
  have hall : qo_b t = true := by
    interval_cases t
    · exact qo_b0
    · exact qo_b1
    · exact qo_b2
    · exact qo_b3
  unfold qo_b at hall
  have h1 : ((!decide (2 ≤ j ∧ (t + 2) % 4 = j % 4)) || qo t j) = true := qall_ok _ _ hall j hb0
  rw [decide_eq_true hc] at h1
  exact h1

lemma qo_all : ∀ n t j : ℕ, t + j = n → 2 ≤ j → (t + 2) % 4 = j % 4 → qo t j = true := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t j hn hj hm
    by_cases c0 : 4 ≤ t
    · obtain ⟨t0, rfl⟩ : ∃ t0, t = t0 + 4 := ⟨t - 4, by omega⟩
      rw [qo_st]
      exact ih _ (by omega) t0 j rfl hj (by omega)
    by_cases c3 : 13 ≤ j
    · obtain ⟨j0, rfl⟩ : ∃ j0, j = j0 + 4 := ⟨j - 4, by omega⟩
      rw [qo_s4 t j0 (by omega)]
      exact ih _ (by omega) t j0 rfl (by omega) (by omega)
    exact qo_box t j (by omega) (by omega) ⟨hj, hm⟩

/-- The whole octant `0 ≤ y ≤ x ≤ t + 2`: the cell `(t + 2 - j, y)` at time `t` is `qF t j y`. -/
lemma q_oct (t : ℕ) : ∀ j y : ℕ, j + y ≤ t + 2 →
    state t ((t : ℤ) + 2 - (j : ℤ)) (y : ℤ) = qF t j y := by
  induction t with
  | zero =>
    intro j y h
    rw [q_zero]
    have hj : j < 3 := by omega
    have hy : y < 3 := by omega
    interval_cases j <;> interval_cases y <;> first | omega | decide
  | succ t ih =>
    intro j' y h
    by_cases hout : j' < y + 2
    · have hb := q_bg (t + 1) (((t + 1 : ℕ) : ℤ) + 2 - (j' : ℤ)) (y : ℤ) (by push_cast; omega)
      rw [hb]
      unfold qF
      rw [if_pos hout]
    obtain ⟨j, rfl⟩ : ∃ j, j' = j + 1 := ⟨j' - 1, by omega⟩
    have e0 : ((t + 1 : ℕ) : ℤ) + 2 - ((j + 1 : ℕ) : ℤ) = (t : ℤ) + 2 - (j : ℤ) := by push_cast; ring
    have hc : state t ((t : ℤ) + 2 - (j : ℤ)) (y : ℤ) = qF t j y := ih j y (by omega)
    have hr : state t ((t : ℤ) + 2 - (j : ℤ) + 1) (y : ℤ) = qF t (j - 1) y := by
      rw [show (t : ℤ) + 2 - (j : ℤ) + 1 = (t : ℤ) + 2 - ((j - 1 : ℕ) : ℤ) by omega]
      exact ih (j - 1) y (by omega)
    rw [e0, q_succ, hc, hr]
    by_cases hy : y = 0
    · subst hy
      have hu : ∀ X : ℤ, state t X (((0 : ℕ) : ℤ) + 1) = state t X ((1 : ℕ) : ℤ) := by
        intro X
        rw [show ((0 : ℕ) : ℤ) + 1 = ((1 : ℕ) : ℤ) by norm_num]
      have hd : ∀ X : ℤ, state t X (((0 : ℕ) : ℤ) - 1) = state t X ((1 : ℕ) : ℤ) := by
        intro X
        rw [show ((0 : ℕ) : ℤ) - 1 = -((1 : ℕ) : ℤ) by norm_num]
        exact q_symY t X _
      rw [hu, hd]
      by_cases hx : j < t + 2
      · have hl : state t ((t : ℤ) + 2 - (j : ℤ) - 1) ((0 : ℕ) : ℤ) = qF t (j + 1) 0 := by
          rw [show (t : ℤ) + 2 - (j : ℤ) - 1 = (t : ℤ) + 2 - ((j + 1 : ℕ) : ℤ) by omega]
          exact ih (j + 1) 0 (by omega)
        have hv : state t ((t : ℤ) + 2 - (j : ℤ)) ((1 : ℕ) : ℤ) = qF t j 1 := ih j 1 (by omega)
        rw [hl, hv]
        exact (eq_of_beq (qa_all _ t j rfl (by omega))).symm
      · have hj : j = t + 2 := by omega
        have hl : state t ((t : ℤ) + 2 - (j : ℤ) - 1) ((0 : ℕ) : ℤ) = qF t (j - 1) 0 := by
          rw [show (t : ℤ) + 2 - (j : ℤ) - 1 = -((t : ℤ) + 2 - ((j - 1 : ℕ) : ℤ)) by omega, q_symX]
          exact ih (j - 1) 0 (by omega)
        have hv : state t ((t : ℤ) + 2 - (j : ℤ)) ((1 : ℕ) : ℤ) = qF t (j - 1) 0 := by
          rw [show (t : ℤ) + 2 - (j : ℤ) = ((0 : ℕ) : ℤ) by omega,
            show ((1 : ℕ) : ℤ) = (t : ℤ) + 2 - ((j - 1 : ℕ) : ℤ) by omega, q_symD]
          exact ih (j - 1) 0 (by omega)
        rw [hl, hv]
        exact (eq_of_beq (qo_all _ t j rfl (by omega) (by omega))).symm
    · have hD : (y : ℤ) - 1 = ((y - 1 : ℕ) : ℤ) := by omega
      have hU : (y : ℤ) + 1 = ((y + 1 : ℕ) : ℤ) := by omega
      have hd : state t ((t : ℤ) + 2 - (j : ℤ)) ((y : ℤ) - 1) = qF t j (y - 1) := by
        rw [hD]
        exact ih j (y - 1) (by omega)
      rw [hd]
      by_cases hx : j + y < t + 2
      · have hl : state t ((t : ℤ) + 2 - (j : ℤ) - 1) (y : ℤ) = qF t (j + 1) y := by
          rw [show (t : ℤ) + 2 - (j : ℤ) - 1 = (t : ℤ) + 2 - ((j + 1 : ℕ) : ℤ) by omega]
          exact ih (j + 1) y (by omega)
        have hu : state t ((t : ℤ) + 2 - (j : ℤ)) ((y : ℤ) + 1) = qF t j (y + 1) := by
          rw [hU]
          exact ih j (y + 1) (by omega)
        rw [hl, hu]
        exact (eq_of_beq (qi_all _ t j y rfl (by omega) (by omega))).symm
      · have hj : j + y = t + 2 := by omega
        have hl : state t ((t : ℤ) + 2 - (j : ℤ) - 1) (y : ℤ) = qF t j (y - 1) := by
          rw [show (t : ℤ) + 2 - (j : ℤ) - 1 = ((y - 1 : ℕ) : ℤ) by omega,
            show (y : ℤ) = (t : ℤ) + 2 - (j : ℤ) by omega, q_symD]
          exact ih j (y - 1) (by omega)
        have hu : state t ((t : ℤ) + 2 - (j : ℤ)) ((y : ℤ) + 1) = qF t (j - 1) y := by
          rw [show (y : ℤ) + 1 = (t : ℤ) + 2 - ((j - 1 : ℕ) : ℤ) by omega,
            show (t : ℤ) + 2 - (j : ℤ) = (y : ℤ) by omega, q_symD]
          exact ih (j - 1) y (by omega)
        rw [hl, hu]
        exact (eq_of_beq (qd_all _ t j y rfl (by omega) (by omega) (by omega))).symm

/-- The digits of the axis, counted from the edge: `cR n k` is the cell `(n - k, 0)` at time `n`. -/
def cR (n k : ℕ) : ℕ := (qF n (k + 2) 0).toNat

lemma q_ax (n i : ℕ) (hi : i ≤ n) : state n (i : ℤ) 0 = qF n (n - i + 2) 0 := by
  have h := q_oct n (n - i + 2) 0 (by omega)
  rw [show (n : ℤ) + 2 - ((n - i + 2 : ℕ) : ℤ) = (i : ℤ) by omega, Nat.cast_zero] at h
  exact h

lemma q_axv (t j : ℕ) (hj : 2 ≤ j) : qF t j 0 =
    decide (t % 2 = 0 ∧ (j % 2 = 0 ∨ j = 5 ∨ (j = 7 ∧ t % 4 = 0))) := by
  unfold qF
  rw [if_neg (show ¬ j < 0 + 2 by omega), if_pos (show (0 : ℕ) = 0 from rfl)]

lemma q_c1 (n k : ℕ) (h : n % 2 = 0 ∧ ((k + 2) % 2 = 0 ∨ k + 2 = 5 ∨ (k + 2 = 7 ∧ n % 4 = 0))) : cR n k = 1 := by
  unfold cR
  rw [q_axv n (k + 2) (by omega), decide_eq_true h]
  rfl

lemma q_c0 (n k : ℕ) (h : ¬ (n % 2 = 0 ∧ ((k + 2) % 2 = 0 ∨ k + 2 = 5 ∨ (k + 2 = 7 ∧ n % 4 = 0)))) : cR n k = 0 := by
  unfold cR
  rw [q_axv n (k + 2) (by omega), decide_eq_false h]
  rfl

/-- The value of the digit string `g 0, ..., g (n - 1)` (most significant first). -/
def Dq (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 10 * Dq g n + g n

/-- The digit sum as a natural number. -/
def aN (n : ℕ) : ℕ := Dq (cR n) (n + 1)

lemma q_link (g : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), g i * 10 ^ (n - i) = Dq g (n + 1) := by
  induction n with
  | zero => simp [Dq]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have e : ∀ i ∈ Finset.range (n + 1), g i * 10 ^ (n + 1 - i) = 10 * (g i * 10 ^ (n - i)) := by
      intro i hi
      have h := Finset.mem_range.mp hi
      rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, ih]
    simp only [Nat.sub_self, pow_zero, mul_one, Dq]

lemma q_sumN (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (state n ((j : ℤ) - (n : ℤ)) 0).toNat * 10 ^ (n - j) = aN n := by
  have e : ∀ k ∈ Finset.range (n + 1),
      (state n ((k : ℤ) - (n : ℤ)) 0).toNat * 10 ^ (n - k) = cR n k * 10 ^ (n - k) := by
    intro k hk
    have h := Finset.mem_range.mp hk
    have hs : state n ((k : ℤ) - (n : ℤ)) 0 = qF n (k + 2) 0 := by
      rw [show (k : ℤ) - (n : ℤ) = -((n - k : ℕ) : ℤ) by omega, q_symX, q_ax n (n - k) (by omega),
        show n - (n - k) + 2 = k + 2 by omega]
    rw [hs]
    rfl
  rw [Finset.sum_congr rfl e]
  exact q_link (cR n) n

lemma q_congr (g h : ℕ → ℕ) (m : ℕ) (H : ∀ i, i < m → g i = h i) : Dq g m = Dq h m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 := ih (fun i hi => H i (by omega))
    have h2 := H m (by omega)
    show 10 * Dq g m + g m = 10 * Dq h m + h m
    rw [h1, h2]

lemma q_a_eq (n : ℕ) : a n = ((aN n : ℕ) : ℤ) := by
  rw [← q_sumN]
  unfold a
  push_cast
  rfl

lemma q_five (g : ℕ → ℕ) (m : ℕ) : Dq g (m + 4 + 1) =
    10 * (10 * (10 * (10 * Dq g (m + 1) + g (m + 1)) + g (m + 2)) + g (m + 3)) + g (m + 4) := rfl

lemma q_keep (n : ℕ) : Dq (cR (n + 4)) (n + 1) = Dq (cR n) (n + 1) := by
  apply q_congr
  intro i hi
  unfold cR
  rw [qF_st]

/-- Four steps later, even time: two new ON cells. -/
lemma q_R4E (n : ℕ) (hn : 5 ≤ n) (he : n % 2 = 0) : aN (n + 4) = 10000 * aN n + 101 := by
  unfold aN
  rw [q_five, q_keep, q_c0 (n + 4) (n + 1) (by omega), q_c1 (n + 4) (n + 2) (by omega),
    q_c0 (n + 4) (n + 3) (by omega), q_c1 (n + 4) (n + 4) (by omega)]
  ring

/-- Four steps later, odd time: the axis is empty. -/
lemma q_R4O (n : ℕ) (he : n % 2 = 1) : aN (n + 4) = 10000 * aN n := by
  unfold aN
  rw [q_five, q_keep, q_c0 (n + 4) (n + 1) (by omega), q_c0 (n + 4) (n + 2) (by omega),
    q_c0 (n + 4) (n + 3) (by omega), q_c0 (n + 4) (n + 4) (by omega)]
  ring

lemma q_v0 : aN 0 = 1 := by decide
lemma q_v1 : aN 1 = 0 := by decide
lemma q_v2 : aN 2 = 101 := by decide
lemma q_v3 : aN 3 = 0 := by decide
lemma q_v4 : aN 4 = 10111 := by decide
lemma q_v5 : aN 5 = 0 := by decide
lemma q_v6 : aN 6 = 1011101 := by decide
lemma q_v7 : aN 7 = 0 := by decide
lemma q_v8 : aN 8 = 101111101 := by decide
lemma q_v9 : aN 9 = 0 := by decide
lemma q_v10 : aN 10 = 10111010101 := by decide
lemma q_z0 : a 0 = 1 := by
  rw [q_a_eq, q_v0]
  norm_num
lemma q_z1 : a 1 = 0 := by
  rw [q_a_eq, q_v1]
  norm_num
lemma q_z2 : a 2 = 101 := by
  rw [q_a_eq, q_v2]
  norm_num
lemma q_z3 : a 3 = 0 := by
  rw [q_a_eq, q_v3]
  norm_num
lemma q_z4 : a 4 = 10111 := by
  rw [q_a_eq, q_v4]
  norm_num
lemma q_z5 : a 5 = 0 := by
  rw [q_a_eq, q_v5]
  norm_num
lemma q_z6 : a 6 = 1011101 := by
  rw [q_a_eq, q_v6]
  norm_num
lemma q_z7 : a 7 = 0 := by
  rw [q_a_eq, q_v7]
  norm_num
lemma q_z8 : a 8 = 101111101 := by
  rw [q_a_eq, q_v8]
  norm_num
lemma q_z9 : a 9 = 0 := by
  rw [q_a_eq, q_v9]
  norm_num
lemma q_z10 : a 10 = 10111010101 := by
  rw [q_a_eq, q_v10]
  norm_num

/-- The recurrence, from index 11 on. -/
lemma q_rec (m : ℕ) : a (m + 11) = a (m + 9) + 10000 * a (m + 7) - 10000 * a (m + 5) := by
  rw [q_a_eq, q_a_eq, q_a_eq, q_a_eq]
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · have h1 : aN (m + 11) = 10000 * aN (m + 7) := q_R4O (m + 7) (by omega)
    have h2 : aN (m + 9) = 10000 * aN (m + 5) := q_R4O (m + 5) (by omega)
    omega
  · have h1 : aN (m + 11) = 10000 * aN (m + 7) + 101 := q_R4E (m + 7) (by omega) (by omega)
    have h2 : aN (m + 9) = 10000 * aN (m + 5) + 101 := q_R4E (m + 5) (by omega) (by omega)
    omega

lemma q_el (S : PowerSeries ℤ) : S * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 + 100 * X ^ 2) : PowerSeries ℤ) =
    C (1 : ℤ) * (S * X ^ 0) + C (-1 : ℤ) * (S * X ^ 2) + C (-10000 : ℤ) * (S * X ^ 4) + C (10000 : ℤ) * (S * X ^ 6) := by
  simp only [map_neg, map_one, map_ofNat]
  ring

lemma q_er : (1 + 100 * X ^ 2 + 10 * X ^ 4 + 990 * X ^ 6 - 1000 * X ^ 10 : PowerSeries ℤ) =
    C (1 : ℤ) * X ^ 0 + C (100 : ℤ) * X ^ 2 + C (10 : ℤ) * X ^ 4 + C (990 : ℤ) * X ^ 6 + C (-1000 : ℤ) * X ^ 10 := by
  simp only [map_neg, map_one, map_ofNat]
  ring

lemma q_gf_lo0 (g : ℕ → ℤ) (a0 : g 0 = 1) (a1 : g 1 = 0) (a2 : g 2 = 101) (a3 : g 3 = 0)
    (n : ℕ) (h1 : 0 ≤ n) (h2 : n < 4) :
    coeff n (C (1 : ℤ) * (PowerSeries.mk g * X ^ 0) + C (-1 : ℤ) * (PowerSeries.mk g * X ^ 2) + C (-10000 : ℤ) * (PowerSeries.mk g * X ^ 4) + C (10000 : ℤ) * (PowerSeries.mk g * X ^ 6)) =
    coeff n (C (1 : ℤ) * X ^ 0 + C (100 : ℤ) * X ^ 2 + C (10 : ℤ) * X ^ 4 + C (990 : ℤ) * X ^ 6 + C (-1000 : ℤ) * X ^ 10 : PowerSeries ℤ) := by
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
  interval_cases n <;> norm_num [a0, a1, a2, a3]

lemma q_gf_lo1 (g : ℕ → ℤ) (a0 : g 0 = 1) (a1 : g 1 = 0) (a2 : g 2 = 101) (a3 : g 3 = 0) (a4 : g 4 = 10111) (a5 : g 5 = 0) (a6 : g 6 = 1011101) (a7 : g 7 = 0)
    (n : ℕ) (h1 : 4 ≤ n) (h2 : n < 8) :
    coeff n (C (1 : ℤ) * (PowerSeries.mk g * X ^ 0) + C (-1 : ℤ) * (PowerSeries.mk g * X ^ 2) + C (-10000 : ℤ) * (PowerSeries.mk g * X ^ 4) + C (10000 : ℤ) * (PowerSeries.mk g * X ^ 6)) =
    coeff n (C (1 : ℤ) * X ^ 0 + C (100 : ℤ) * X ^ 2 + C (10 : ℤ) * X ^ 4 + C (990 : ℤ) * X ^ 6 + C (-1000 : ℤ) * X ^ 10 : PowerSeries ℤ) := by
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
  interval_cases n <;> norm_num [a0, a1, a2, a3, a4, a5, a6, a7]

lemma q_gf_lo2 (g : ℕ → ℤ) (a2 : g 2 = 101) (a3 : g 3 = 0) (a4 : g 4 = 10111) (a5 : g 5 = 0) (a6 : g 6 = 1011101) (a7 : g 7 = 0) (a8 : g 8 = 101111101) (a9 : g 9 = 0) (a10 : g 10 = 10111010101)
    (n : ℕ) (h1 : 8 ≤ n) (h2 : n < 11) :
    coeff n (C (1 : ℤ) * (PowerSeries.mk g * X ^ 0) + C (-1 : ℤ) * (PowerSeries.mk g * X ^ 2) + C (-10000 : ℤ) * (PowerSeries.mk g * X ^ 4) + C (10000 : ℤ) * (PowerSeries.mk g * X ^ 6)) =
    coeff n (C (1 : ℤ) * X ^ 0 + C (100 : ℤ) * X ^ 2 + C (10 : ℤ) * X ^ 4 + C (990 : ℤ) * X ^ 6 + C (-1000 : ℤ) * X ^ 10 : PowerSeries ℤ) := by
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
  interval_cases n <;> norm_num [a2, a3, a4, a5, a6, a7, a8, a9, a10]

lemma q_gf_hiL (g : ℕ → ℤ)
    (hrec : ∀ m : ℕ, g (m + 11) = g (m + 9) + 10000 * g (m + 7) - 10000 * g (m + 5)) (m : ℕ) :
    coeff (m + 11) (C (1 : ℤ) * (PowerSeries.mk g * X ^ 0) + C (-1 : ℤ) * (PowerSeries.mk g * X ^ 2) + C (-10000 : ℤ) * (PowerSeries.mk g * X ^ 4) + C (10000 : ℤ) * (PowerSeries.mk g * X ^ 6)) = 0 := by
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
  have e2 : m + 11 - 2 = m + 9 := by omega
  have e4 : m + 11 - 4 = m + 7 := by omega
  have e6 : m + 11 - 6 = m + 5 := by omega
  simp only [e2, e4, e6]
  have hr := hrec m
  norm_num
  linarith

lemma q_gf_hiR (m : ℕ) :
    coeff (m + 11) (C (1 : ℤ) * X ^ 0 + C (100 : ℤ) * X ^ 2 + C (10 : ℤ) * X ^ 4 + C (990 : ℤ) * X ^ 6 + C (-1000 : ℤ) * X ^ 10 : PowerSeries ℤ) = 0 := by
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C]
  have e2 : m + 11 - 2 = m + 9 := by omega
  have e4 : m + 11 - 4 = m + 7 := by omega
  have e6 : m + 11 - 6 = m + 5 := by omega
  have e10 : m + 11 - 10 = m + 1 := by omega
  simp only [e2, e4, e6, e10]
  norm_num [coeff_C]

lemma q_gf_hi (g : ℕ → ℤ)
    (hrec : ∀ m : ℕ, g (m + 11) = g (m + 9) + 10000 * g (m + 7) - 10000 * g (m + 5)) (m : ℕ) :
    coeff (m + 11) (C (1 : ℤ) * (PowerSeries.mk g * X ^ 0) + C (-1 : ℤ) * (PowerSeries.mk g * X ^ 2) + C (-10000 : ℤ) * (PowerSeries.mk g * X ^ 4) + C (10000 : ℤ) * (PowerSeries.mk g * X ^ 6)) =
    coeff (m + 11) (C (1 : ℤ) * X ^ 0 + C (100 : ℤ) * X ^ 2 + C (10 : ℤ) * X ^ 4 + C (990 : ℤ) * X ^ 6 + C (-1000 : ℤ) * X ^ 10 : PowerSeries ℤ) := by
  rw [q_gf_hiL g hrec m, q_gf_hiR m]

/-- The generating function of any integer sequence with these first values and this recurrence. -/
lemma q_gf (g : ℕ → ℤ) (a0 : g 0 = 1) (a1 : g 1 = 0) (a2 : g 2 = 101) (a3 : g 3 = 0) (a4 : g 4 = 10111) (a5 : g 5 = 0) (a6 : g 6 = 1011101) (a7 : g 7 = 0) (a8 : g 8 = 101111101) (a9 : g 9 = 0) (a10 : g 10 = 10111010101)
    (hrec : ∀ m : ℕ, g (m + 11) = g (m + 9) + 10000 * g (m + 7) - 10000 * g (m + 5)) :
    PowerSeries.mk g * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 + 100 * X ^ 2)) =
      (1 + 100 * X ^ 2 + 10 * X ^ 4 + 990 * X ^ 6 - 1000 * X ^ 10 : PowerSeries ℤ) := by
  rw [q_el, q_er]
  ext n
  rcases (by omega : n < 4 ∨ (4 ≤ n ∧ n < 8) ∨ (8 ≤ n ∧ n < 11) ∨ 11 ≤ n) with h | h | h | h
  · exact q_gf_lo0 g a0 a1 a2 a3 n (by omega) (by omega)
  · exact q_gf_lo1 g a0 a1 a2 a3 a4 a5 a6 a7 n (by omega) (by omega)
  · exact q_gf_lo2 g a2 a3 a4 a5 a6 a7 a8 a9 a10 n (by omega) (by omega)
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
    exact q_gf_hi g hrec m

end A279498Corrected

open OMA.S_oeis_a279498_c2 A279498Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a279498_c2.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
    have e2 : m + 11 - 2 = m + 9 := by omega
    have e4 : m + 11 - 4 = m + 7 := by omega
    have e6 : m + 11 - 6 = m + 5 := by omega
    rw [e2, e4, e6]
    exact q_rec m
  · exact q_gf a q_z0 q_z1 q_z2 q_z3 q_z4 q_z5 q_z6 q_z7 q_z8 q_z9 q_z10 q_rec

