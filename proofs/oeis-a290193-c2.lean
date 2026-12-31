import OMAStatements.S_oeis_a290193_c2

import Mathlib

/-!
Adapted from chalu72, a290193-corrected, commit fc481f2ea0, proof of the corrected statement.

After one step the plane is ON except a period-2 blinker in the 3 x 3 block at the origin. The
diagonal digits give the closed forms, the recurrence and the generating function.
-/

namespace A290193Corrected
open OMA.S_oeis_a290193_c2 PowerSeries

/-- The local rule: bit `c + 2 s` of 705, where `s` is the number of ON neighbours. -/
def r705nx (c l r d u : Bool) : Bool :=
  Nat.testBit 705 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

lemma r705_succ (n : ℕ) (x y : ℤ) : state (n + 1) x y =
    r705nx (state n x y) (state n (x - 1) y) (state n (x + 1) y) (state n x (y - 1))
      (state n x (y + 1)) := rfl

/-- Row 0: ON exactly at the origin. -/
def r705s0 (x y : ℤ) : Bool := decide (x = 0 ∧ y = 0)
/-- Row 1: everything ON except the plus of 5 cells. -/
def r705s1 (x y : ℤ) : Bool := decide (¬ ((x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = -1) ∨ (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)))
/-- Row 2: everything ON except the four diagonal neighbours of the origin. -/
def r705s2 (x y : ℤ) : Bool := decide (¬ ((x = -1 ∧ y = -1) ∨ (x = -1 ∧ y = 1) ∨ (x = 1 ∧ y = -1) ∨ (x = 1 ∧ y = 1)))
/-- Odd rows from 3 on: everything ON except the ring of 8 cells around the origin. -/
def r705sO (x y : ℤ) : Bool := decide (¬ ((x = -1 ∧ y = -1) ∨ (x = -1 ∧ y = 0) ∨ (x = -1 ∧ y = 1) ∨ (x = 0 ∧ y = -1) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = -1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 1)))
/-- Even rows from 4 on: everything ON except the 3 x 3 block at the origin. -/
def r705sE (x y : ℤ) : Bool := decide (¬ ((x = -1 ∧ y = -1) ∨ (x = -1 ∧ y = 0) ∨ (x = -1 ∧ y = 1) ∨ (x = 0 ∧ y = -1) ∨ (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = -1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 1)))

lemma r705far_s0 (x y : ℤ) (h : x ≤ -3 ∨ 3 ≤ x ∨ y ≤ -3 ∨ 3 ≤ y) : r705s0 x y = false :=
  decide_eq_false (by omega)

lemma r705far_s1 (x y : ℤ) (h : x ≤ -3 ∨ 3 ≤ x ∨ y ≤ -3 ∨ 3 ≤ y) : r705s1 x y = true :=
  decide_eq_true (by omega)

lemma r705far_s2 (x y : ℤ) (h : x ≤ -3 ∨ 3 ≤ x ∨ y ≤ -3 ∨ 3 ≤ y) : r705s2 x y = true :=
  decide_eq_true (by omega)

lemma r705far_sO (x y : ℤ) (h : x ≤ -3 ∨ 3 ≤ x ∨ y ≤ -3 ∨ 3 ≤ y) : r705sO x y = true :=
  decide_eq_true (by omega)

lemma r705far_sE (x y : ℤ) (h : x ≤ -3 ∨ 3 ≤ x ∨ y ≤ -3 ∨ 3 ≤ y) : r705sE x y = true :=
  decide_eq_true (by omega)

lemma r705step_s0_s1 (x y : ℤ) :
    r705nx (r705s0 x y) (r705s0 (x - 1) y) (r705s0 (x + 1) y) (r705s0 x (y - 1))
      (r705s0 x (y + 1)) = r705s1 x y := by
  rcases (by omega : (x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y) ∨
      (-3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3)) with h | ⟨h1, h2, h3, h4⟩
  · rw [r705far_s0 x y (by omega), r705far_s0 (x - 1) y (by omega),
      r705far_s0 (x + 1) y (by omega), r705far_s0 x (y - 1) (by omega),
      r705far_s0 x (y + 1) (by omega), r705far_s1 x y (by omega)]
    decide
  · interval_cases x <;> interval_cases y <;> decide

lemma r705step_s1_s2 (x y : ℤ) :
    r705nx (r705s1 x y) (r705s1 (x - 1) y) (r705s1 (x + 1) y) (r705s1 x (y - 1))
      (r705s1 x (y + 1)) = r705s2 x y := by
  rcases (by omega : (x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y) ∨
      (-3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3)) with h | ⟨h1, h2, h3, h4⟩
  · rw [r705far_s1 x y (by omega), r705far_s1 (x - 1) y (by omega),
      r705far_s1 (x + 1) y (by omega), r705far_s1 x (y - 1) (by omega),
      r705far_s1 x (y + 1) (by omega), r705far_s2 x y (by omega)]
    decide
  · interval_cases x <;> interval_cases y <;> decide

lemma r705step_s2_sO (x y : ℤ) :
    r705nx (r705s2 x y) (r705s2 (x - 1) y) (r705s2 (x + 1) y) (r705s2 x (y - 1))
      (r705s2 x (y + 1)) = r705sO x y := by
  rcases (by omega : (x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y) ∨
      (-3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3)) with h | ⟨h1, h2, h3, h4⟩
  · rw [r705far_s2 x y (by omega), r705far_s2 (x - 1) y (by omega),
      r705far_s2 (x + 1) y (by omega), r705far_s2 x (y - 1) (by omega),
      r705far_s2 x (y + 1) (by omega), r705far_sO x y (by omega)]
    decide
  · interval_cases x <;> interval_cases y <;> decide

lemma r705step_sO_sE (x y : ℤ) :
    r705nx (r705sO x y) (r705sO (x - 1) y) (r705sO (x + 1) y) (r705sO x (y - 1))
      (r705sO x (y + 1)) = r705sE x y := by
  rcases (by omega : (x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y) ∨
      (-3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3)) with h | ⟨h1, h2, h3, h4⟩
  · rw [r705far_sO x y (by omega), r705far_sO (x - 1) y (by omega),
      r705far_sO (x + 1) y (by omega), r705far_sO x (y - 1) (by omega),
      r705far_sO x (y + 1) (by omega), r705far_sE x y (by omega)]
    decide
  · interval_cases x <;> interval_cases y <;> decide

lemma r705step_sE_sO (x y : ℤ) :
    r705nx (r705sE x y) (r705sE (x - 1) y) (r705sE (x + 1) y) (r705sE x (y - 1))
      (r705sE x (y + 1)) = r705sO x y := by
  rcases (by omega : (x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y) ∨
      (-3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3)) with h | ⟨h1, h2, h3, h4⟩
  · rw [r705far_sE x y (by omega), r705far_sE (x - 1) y (by omega),
      r705far_sE (x + 1) y (by omega), r705far_sE x (y - 1) (by omega),
      r705far_sE x (y + 1) (by omega), r705far_sO x y (by omega)]
    decide
  · interval_cases x <;> interval_cases y <;> decide

lemma r705st0 : state 0 = r705s0 := by
  funext x y
  rfl

lemma r705st1 : state 1 = r705s1 := by
  funext x y
  rw [r705_succ, r705st0]
  exact r705step_s0_s1 x y

lemma r705st2 : state 2 = r705s2 := by
  funext x y
  rw [r705_succ, r705st1]
  exact r705step_s1_s2 x y

lemma r705st3 : state 3 = r705sO := by
  funext x y
  rw [r705_succ, r705st2]
  exact r705step_s2_sO x y

/-- From row 3 on the pattern is a blinker of period 2. -/
lemma r705rows (j : ℕ) : state (2 * j + 3) = r705sO ∧ state (2 * j + 4) = r705sE := by
  induction j with
  | zero =>
    have hO : state (2 * 0 + 3) = r705sO := r705st3
    refine ⟨hO, ?_⟩
    funext x y
    have e : 2 * 0 + 4 = (2 * 0 + 3) + 1 := by ring
    rw [e, r705_succ, hO]
    exact r705step_sO_sE x y
  | succ j ih =>
    have hO : state (2 * (j + 1) + 3) = r705sO := by
      funext x y
      have e : 2 * (j + 1) + 3 = (2 * j + 4) + 1 := by ring
      rw [e, r705_succ, ih.2]
      exact r705step_sE_sO x y
    refine ⟨hO, ?_⟩
    funext x y
    have e : 2 * (j + 1) + 4 = (2 * (j + 1) + 3) + 1 := by ring
    rw [e, r705_succ, hO]
    exact r705step_sO_sE x y

lemma r705diagO (i : ℕ) : r705sO (i : ℤ) (i : ℤ) = decide (¬ (i = 1)) := by
  unfold r705sO
  rw [decide_eq_decide]
  omega

lemma r705diagE (i : ℕ) : r705sE (i : ℤ) (i : ℤ) = decide (¬ (i = 0 ∨ i = 1)) := by
  unfold r705sE
  rw [decide_eq_decide]
  omega

/-- The digit sum (the same as `a`, under a name that cannot clash). -/
def r705dN (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (state n (i : ℤ) (i : ℤ)).toNat * 10 ^ (n - i)

lemma r705a_eq (n : ℕ) : a n = r705dN n := rfl

lemma r705geo (N : ℕ) : 9 * ∑ k ∈ Finset.range N, 10 ^ k + 1 = 10 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

lemma r705geo_rev (n : ℕ) :
    9 * ∑ i ∈ Finset.range (n + 1), 10 ^ (n - i) + 1 = 10 ^ (n + 1) := by
  have h : ∑ i ∈ Finset.range (n + 1), 10 ^ (n - i) = ∑ k ∈ Finset.range (n + 1), 10 ^ k := by
    rw [← Finset.sum_range_reflect (fun k => 10 ^ k) (n + 1)]
    rfl
  rw [h]
  exact r705geo (n + 1)

/-- A digit string with a single 1, at place `c`. -/
lemma r705only_on (n c : ℕ) (hc : c ≤ n) :
    ∑ i ∈ Finset.range (n + 1), (if i = c then 10 ^ (n - i) else 0) = 10 ^ (n - c) := by
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]

/-- A digit string with exactly two 1s, at the places `c` and `d`. -/
lemma r705two_on (n c d : ℕ) (hc : c ≤ n) (hd : d ≤ n) (hcd : c ≠ d) :
    ∑ i ∈ Finset.range (n + 1), (if i = c ∨ i = d then 10 ^ (n - i) else 0) =
      10 ^ (n - c) + 10 ^ (n - d) := by
  have h : ∀ i ∈ Finset.range (n + 1), (if i = c ∨ i = d then 10 ^ (n - i) else 0) =
      (if i = c then 10 ^ (n - i) else 0) + (if i = d then 10 ^ (n - i) else 0) := by
    intro i _
    by_cases h1 : i = c
    · have h2 : ¬ i = d := fun hh => hcd (h1.symm.trans hh)
      rw [if_pos (Or.inl h1), if_pos h1, if_neg h2, add_zero]
    · by_cases h2 : i = d
      · rw [if_pos (Or.inr h2), if_neg h1, if_pos h2, zero_add]
      · rw [if_neg (by tauto), if_neg h1, if_neg h2]
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, r705only_on n c hc, r705only_on n d hd]

/-- A digit string of 1s with a single 0, at place `c`. -/
lemma r705all_but (n c : ℕ) (hc : c ≤ n) :
    9 * ∑ i ∈ Finset.range (n + 1), (if i = c then 0 else 10 ^ (n - i)) +
      9 * 10 ^ (n - c) + 1 = 10 ^ (n + 1) := by
  have h : ∑ i ∈ Finset.range (n + 1), (if i = c then 0 else 10 ^ (n - i)) +
      ∑ i ∈ Finset.range (n + 1), (if i = c then 10 ^ (n - i) else 0) =
      ∑ i ∈ Finset.range (n + 1), 10 ^ (n - i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  rw [r705only_on n c hc] at h
  have h2 := r705geo_rev n
  omega

/-- A digit string of 1s with exactly two 0s, at the places `c` and `d`. -/
lemma r705all_but_two (n c d : ℕ) (hc : c ≤ n) (hd : d ≤ n) (hcd : c ≠ d) :
    9 * ∑ i ∈ Finset.range (n + 1), (if i = c ∨ i = d then 0 else 10 ^ (n - i)) +
      9 * 10 ^ (n - c) + 9 * 10 ^ (n - d) + 1 = 10 ^ (n + 1) := by
  have h : ∑ i ∈ Finset.range (n + 1), (if i = c ∨ i = d then 0 else 10 ^ (n - i)) +
      ∑ i ∈ Finset.range (n + 1), (if i = c ∨ i = d then 10 ^ (n - i) else 0) =
      ∑ i ∈ Finset.range (n + 1), 10 ^ (n - i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  rw [r705two_on n c d hc hd hcd] at h
  have h2 := r705geo_rev n
  omega

/-- Odd rows from 3 on: the diagonal reads 1, 0, 1, 1, ..., 1. -/
lemma r705dO (j : ℕ) : 9 * r705dN (2 * j + 3) + 1 = 9100 * 100 ^ j := by
  unfold r705dN
  rw [(r705rows j).1]
  have e : ∀ i ∈ Finset.range (2 * j + 3 + 1),
      (r705sO (i : ℤ) (i : ℤ)).toNat * 10 ^ (2 * j + 3 - i) =
        (if i = 1 then 0 else 10 ^ (2 * j + 3 - i)) := by
    intro i _
    rw [r705diagO]
    by_cases hc : i = 1
    · rw [if_pos hc, decide_eq_false (not_not.mpr hc)]
      simp
    · rw [if_neg hc, decide_eq_true hc]
      simp
  rw [Finset.sum_congr rfl e]
  have h := r705all_but (2 * j + 3) 1 (by omega)
  have e1 : (10 : ℕ) ^ (2 * j + 3 - 1) = 100 * 100 ^ j := by
    rw [show 2 * j + 3 - 1 = 2 * j + 2 by omega, pow_add, pow_mul]
    norm_num
    ring
  have e2 : (10 : ℕ) ^ (2 * j + 3 + 1) = 10000 * 100 ^ j := by
    rw [show 2 * j + 3 + 1 = 2 * j + 4 by omega, pow_add, pow_mul]
    norm_num
    ring
  rw [e1, e2] at h
  omega

/-- Even rows from 4 on: the diagonal reads 0, 0, 1, 1, ..., 1. -/
lemma r705dE (j : ℕ) : 9 * r705dN (2 * j + 4) + 1 = 1000 * 100 ^ j := by
  unfold r705dN
  rw [(r705rows j).2]
  have e : ∀ i ∈ Finset.range (2 * j + 4 + 1),
      (r705sE (i : ℤ) (i : ℤ)).toNat * 10 ^ (2 * j + 4 - i) =
        (if i = 0 ∨ i = 1 then 0 else 10 ^ (2 * j + 4 - i)) := by
    intro i _
    rw [r705diagE]
    by_cases hc : i = 0 ∨ i = 1
    · rw [if_pos hc, decide_eq_false (not_not.mpr hc)]
      simp
    · rw [if_neg hc, decide_eq_true hc]
      simp
  rw [Finset.sum_congr rfl e]
  have h := r705all_but_two (2 * j + 4) 0 1 (by omega) (by omega) (by omega)
  have e0 : (10 : ℕ) ^ (2 * j + 4 - 0) = 10000 * 100 ^ j := by
    rw [show 2 * j + 4 - 0 = 2 * j + 4 by omega, pow_add, pow_mul]
    norm_num
    ring
  have e1 : (10 : ℕ) ^ (2 * j + 4 - 1) = 1000 * 100 ^ j := by
    rw [show 2 * j + 4 - 1 = 2 * j + 3 by omega, pow_add, pow_mul]
    norm_num
    ring
  have e2 : (10 : ℕ) ^ (2 * j + 4 + 1) = 100000 * 100 ^ j := by
    rw [show 2 * j + 4 + 1 = 2 * j + 5 by omega, pow_add, pow_mul]
    norm_num
    ring
  rw [e0, e1, e2] at h
  omega

lemma r705d0 : r705dN 0 = 1 := by
  unfold r705dN
  rw [r705st0]
  decide

lemma r705d1 : r705dN 1 = 1 := by
  unfold r705dN
  rw [r705st1]
  decide

lemma r705d2 : r705dN 2 = 101 := by
  unfold r705dN
  rw [r705st2]
  decide

lemma r705d3 : r705dN 3 = 1011 := by
  have h := r705dO 0
  rw [pow_zero] at h
  have e : 2 * 0 + 3 = 3 := by norm_num
  rw [e] at h
  omega

lemma r705d4 : r705dN 4 = 111 := by
  have h := r705dE 0
  rw [pow_zero] at h
  have e : 2 * 0 + 4 = 4 := by norm_num
  rw [e] at h
  omega

lemma r705d5 : r705dN 5 = 101111 := by
  have h := r705dO 1
  rw [pow_one] at h
  have e : 2 * 1 + 3 = 5 := by norm_num
  rw [e] at h
  omega

/-- The linear recurrence, in a form without subtraction. -/
lemma r705rec (m : ℕ) :
    r705dN (m + 6) + 100 * r705dN (m + 3) = r705dN (m + 5) + 100 * r705dN (m + 4) := by
  rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
  · have h1 := r705dE (j + 1)
    have h2 := r705dO (j + 1)
    have h3 := r705dE j
    have h4 := r705dO j
    rw [show 2 * (j + 1) + 4 = 2 * j + 6 by ring, pow_succ] at h1
    rw [show 2 * (j + 1) + 3 = 2 * j + 5 by ring, pow_succ] at h2
    omega
  · have h1 := r705dO (j + 2)
    have h2 := r705dE (j + 1)
    have h3 := r705dO (j + 1)
    have h4 := r705dE j
    rw [show 2 * (j + 2) + 3 = 2 * j + 1 + 6 by ring, pow_succ, pow_succ] at h1
    rw [show 2 * (j + 1) + 4 = 2 * j + 1 + 5 by ring, pow_succ] at h2
    rw [show 2 * (j + 1) + 3 = 2 * j + 1 + 4 by ring, pow_succ] at h3
    rw [show 2 * j + 4 = 2 * j + 1 + 3 by ring] at h4
    omega

lemma r705a0 : ((a 0 : ℕ) : ℤ) = 1 := by rw [r705a_eq, r705d0]; rfl
lemma r705a1 : ((a 1 : ℕ) : ℤ) = 1 := by rw [r705a_eq, r705d1]; rfl
lemma r705a2 : ((a 2 : ℕ) : ℤ) = 101 := by rw [r705a_eq, r705d2]; rfl
lemma r705a3 : ((a 3 : ℕ) : ℤ) = 1011 := by rw [r705a_eq, r705d3]; rfl
lemma r705a4 : ((a 4 : ℕ) : ℤ) = 111 := by rw [r705a_eq, r705d4]; rfl
lemma r705a5 : ((a 5 : ℕ) : ℤ) = 101111 := by rw [r705a_eq, r705d5]; rfl

lemma r705arec (m : ℕ) : ((a (m + 6) : ℕ) : ℤ) =
    ((a (m + 5) : ℕ) : ℤ) + 100 * ((a (m + 4) : ℕ) : ℤ) - 100 * ((a (m + 3) : ℕ) : ℤ) := by
  have h := r705rec m
  rw [r705a_eq, r705a_eq, r705a_eq, r705a_eq]
  have h2 : ((r705dN (m + 6) : ℕ) : ℤ) + 100 * ((r705dN (m + 3) : ℕ) : ℤ) =
      ((r705dN (m + 5) : ℕ) : ℤ) + 100 * ((r705dN (m + 4) : ℕ) : ℤ) := by
    exact_mod_cast h
  linarith

lemma r705bd_odd (m : ℕ) : toBinaryDecimal (2 * m + 1) = 1 + 10 * toBinaryDecimal m := by
  unfold toBinaryDecimal
  rw [Nat.digits_def' (by norm_num) (by omega), Nat.ofDigits_cons]
  have e1 : (2 * m + 1) % 2 = 1 := by omega
  have e2 : (2 * m + 1) / 2 = m := by omega
  rw [e1, e2]

/-- The binary form of `2 ^ k - 1` is a string of `k` ones. -/
lemma r705bd_ones (k : ℕ) : 9 * toBinaryDecimal (2 ^ k - 1) + 1 = 10 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
    have e : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      rw [pow_succ]
      omega
    rw [e, r705bd_odd, pow_succ]
    omega

/-- The binary form of `3 * 2 ^ k - 1` is 1, 0 followed by `k` ones. -/
lemma r705bd_three (k : ℕ) : 9 * toBinaryDecimal (3 * 2 ^ k - 1) + 1 = 91 * 10 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
    have e : 3 * 2 ^ (k + 1) - 1 = 2 * (3 * 2 ^ k - 1) + 1 := by
      rw [pow_succ]
      omega
    rw [e, r705bd_odd, pow_succ]
    omega

end A290193Corrected

open OMA.S_oeis_a290193_c2 A290193Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a290193_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn hp
    obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 3 := ⟨(n - 3) / 2, by omega⟩
    have e : 2 * j + 3 - 1 = 2 * j + 2 := by omega
    have hb := r705bd_three (2 * j + 2)
    have ha := r705dO j
    have e2 : (10 : ℕ) ^ (2 * j + 2) = 100 * 100 ^ j := by
      rw [pow_add, pow_mul]
      norm_num
      ring
    rw [e, r705a_eq]
    rw [e2] at hb
    omega
  · intro n hn hp
    obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 4 := ⟨(n - 4) / 2, by omega⟩
    have e : 2 * j + 4 - 1 = 2 * j + 3 := by omega
    have hb := r705bd_ones (2 * j + 3)
    have ha := r705dE j
    have e2 : (10 : ℕ) ^ (2 * j + 3) = 1000 * 100 ^ j := by
      rw [pow_add, pow_mul]
      norm_num
      ring
    rw [e, r705a_eq]
    rw [e2] at hb
    omega
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have e1 : m + 6 - 1 = m + 5 := by omega
    have e2 : m + 6 - 2 = m + 4 := by omega
    have e3 : m + 6 - 3 = m + 3 := by omega
    rw [e1, e2, e3]
    exact r705arec m
  · have el : ∀ S : PowerSeries ℤ, S * ((X - 1) * (10 * X - 1) * (10 * X + 1) : PowerSeries ℤ) =
        C (1 : ℤ) * (S * X ^ 0) + C (-1 : ℤ) * (S * X ^ 1) + C (-100 : ℤ) * (S * X ^ 2) +
          C (100 : ℤ) * (S * X ^ 3) := by
      intro S
      simp only [map_neg, map_one, map_ofNat]
      ring
    have er : (10000 * X ^ 5 - 10900 * X ^ 4 + 910 * X ^ 3 + 1 : PowerSeries ℤ) =
        C (10000 : ℤ) * X ^ 5 + C (-10900 : ℤ) * X ^ 4 + C (910 : ℤ) * X ^ 3 + C (1 : ℤ) * X ^ 0 := by
      simp only [map_neg, map_one, map_ofNat]
      ring
    rw [el, er]
    ext n
    simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
    rcases Nat.lt_or_ge n 6 with h | h
    · interval_cases n <;> norm_num [r705a0, r705a1, r705a2, r705a3, r705a4, r705a5]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      have e1 : m + 6 - 1 = m + 5 := by omega
      have e2 : m + 6 - 2 = m + 4 := by omega
      have e3 : m + 6 - 3 = m + 3 := by omega
      have e4 : m + 6 - 4 = m + 2 := by omega
      have e5 : m + 6 - 5 = m + 1 := by omega
      simp only [e1, e2, e3, e4, e5]
      have hr := r705arec m
      norm_num [coeff_C]
      linarith
