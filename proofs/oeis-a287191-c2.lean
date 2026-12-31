import OMAStatements.S_oeis_a287191_c2

import Mathlib

/-!
Adapted from chalu72, commit 6fb4e72, under Apache-2.0. Updated the statement namespace for this edition.

The rows of the automaton are described explicitly: `st1`, `st2` and, from row 3 on, a pattern of
period 2 (`rows`): the odd rows are ON except at the origin and its four neighbours, the even
rows are ON exactly at the thirteen cells with `|x| + |y| ≤ 2`. So on the diagonal the even rows
have exactly the first two cells ON (`a n = 11 * 10 ^ (n - 1)`) and the odd rows exactly the first
cell OFF (`9 a n + 1 = 10 ^ n`). `dN` is the digit sum in the natural numbers (`a_eq`).
-/

namespace A287191Corrected
open OMA.S_oeis_a287191_c2 PowerSeries

/-- The local rule: bit `c + 2 s` of 253, where `s` is the number of ON neighbours. -/
def nx (c l r d u : Bool) : Bool :=
  Nat.testBit 253 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

lemma state_succ (n : ℕ) (x y : ℤ) : state 253 (n + 1) x y =
    nx (state 253 n x y) (state 253 n (x - 1) y) (state 253 n (x + 1) y) (state 253 n x (y - 1))
      (state 253 n x (y + 1)) := rfl

/-- Row 0: ON exactly at (0, 0). -/
def s0 (x y : ℤ) : Bool := decide (x = 0 ∧ y = 0)
/-- Row 1: all cells ON except (0, 0). -/
def s1 (x y : ℤ) : Bool := decide (¬ ((x = 0 ∧ y = 0)))
/-- Row 2: ON exactly at (-1, 0), (0, -1), (0, 1), (1, 0). -/
def s2 (x y : ℤ) : Bool := decide ((x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = -1) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0))
/-- Rows `3 + 2j`: all cells ON except (-1, 0), (0, -1), (0, 0), (0, 1), (1, 0). -/
def sA (x y : ℤ) : Bool := decide (¬ ((x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = -1) ∨ (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)))
/-- Rows `4 + 2j`: ON exactly at (-2, 0), (-1, -1), (-1, 0), (-1, 1), (0, -2), (0, -1), (0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (1, 1), (2, 0). -/
def sB (x y : ℤ) : Bool := decide ((x = -2 ∧ y = 0) ∨ (x = -1 ∧ y = -1) ∨ (x = -1 ∧ y = 0) ∨ (x = -1 ∧ y = 1) ∨ (x = 0 ∧ y = -2) ∨ (x = 0 ∧ y = -1) ∨ (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = -1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 1) ∨ (x = 2 ∧ y = 0))

lemma far_s0 (x y : ℤ) (h : x ≤ -3 ∨ 3 ≤ x ∨ y ≤ -3 ∨ 3 ≤ y) : s0 x y = false :=
  decide_eq_false (by omega)

lemma far_s1 (x y : ℤ) (h : x ≤ -3 ∨ 3 ≤ x ∨ y ≤ -3 ∨ 3 ≤ y) : s1 x y = true :=
  decide_eq_true (by omega)

lemma far_s2 (x y : ℤ) (h : x ≤ -3 ∨ 3 ≤ x ∨ y ≤ -3 ∨ 3 ≤ y) : s2 x y = false :=
  decide_eq_false (by omega)

lemma far_sA (x y : ℤ) (h : x ≤ -3 ∨ 3 ≤ x ∨ y ≤ -3 ∨ 3 ≤ y) : sA x y = true :=
  decide_eq_true (by omega)

lemma far_sB (x y : ℤ) (h : x ≤ -3 ∨ 3 ≤ x ∨ y ≤ -3 ∨ 3 ≤ y) : sB x y = false :=
  decide_eq_false (by omega)

lemma step_s0_s1 (x y : ℤ) :
    nx (s0 x y) (s0 (x - 1) y) (s0 (x + 1) y) (s0 x (y - 1)) (s0 x (y + 1)) = s1 x y := by
  rcases (by omega : (x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y) ∨
      (-3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3)) with h | ⟨h1, h2, h3, h4⟩
  · rw [far_s0 x y (by omega), far_s0 (x - 1) y (by omega), far_s0 (x + 1) y (by omega),
      far_s0 x (y - 1) (by omega), far_s0 x (y + 1) (by omega), far_s1 x y (by omega)]
    decide
  · interval_cases x <;> interval_cases y <;> decide

lemma step_s1_s2 (x y : ℤ) :
    nx (s1 x y) (s1 (x - 1) y) (s1 (x + 1) y) (s1 x (y - 1)) (s1 x (y + 1)) = s2 x y := by
  rcases (by omega : (x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y) ∨
      (-3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3)) with h | ⟨h1, h2, h3, h4⟩
  · rw [far_s1 x y (by omega), far_s1 (x - 1) y (by omega), far_s1 (x + 1) y (by omega),
      far_s1 x (y - 1) (by omega), far_s1 x (y + 1) (by omega), far_s2 x y (by omega)]
    decide
  · interval_cases x <;> interval_cases y <;> decide

lemma step_s2_sA (x y : ℤ) :
    nx (s2 x y) (s2 (x - 1) y) (s2 (x + 1) y) (s2 x (y - 1)) (s2 x (y + 1)) = sA x y := by
  rcases (by omega : (x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y) ∨
      (-3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3)) with h | ⟨h1, h2, h3, h4⟩
  · rw [far_s2 x y (by omega), far_s2 (x - 1) y (by omega), far_s2 (x + 1) y (by omega),
      far_s2 x (y - 1) (by omega), far_s2 x (y + 1) (by omega), far_sA x y (by omega)]
    decide
  · interval_cases x <;> interval_cases y <;> decide

lemma step_sA_sB (x y : ℤ) :
    nx (sA x y) (sA (x - 1) y) (sA (x + 1) y) (sA x (y - 1)) (sA x (y + 1)) = sB x y := by
  rcases (by omega : (x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y) ∨
      (-3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3)) with h | ⟨h1, h2, h3, h4⟩
  · rw [far_sA x y (by omega), far_sA (x - 1) y (by omega), far_sA (x + 1) y (by omega),
      far_sA x (y - 1) (by omega), far_sA x (y + 1) (by omega), far_sB x y (by omega)]
    decide
  · interval_cases x <;> interval_cases y <;> decide

lemma step_sB_sA (x y : ℤ) :
    nx (sB x y) (sB (x - 1) y) (sB (x + 1) y) (sB x (y - 1)) (sB x (y + 1)) = sA x y := by
  rcases (by omega : (x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y) ∨
      (-3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3)) with h | ⟨h1, h2, h3, h4⟩
  · rw [far_sB x y (by omega), far_sB (x - 1) y (by omega), far_sB (x + 1) y (by omega),
      far_sB x (y - 1) (by omega), far_sB x (y + 1) (by omega), far_sA x y (by omega)]
    decide
  · interval_cases x <;> interval_cases y <;> decide

lemma st0 : state 253 0 = s0 := by
  funext x y
  rfl

lemma st1 : state 253 1 = s1 := by
  funext x y
  rw [state_succ, st0]
  exact step_s0_s1 x y

lemma st2 : state 253 2 = s2 := by
  funext x y
  rw [state_succ, st1]
  exact step_s1_s2 x y

lemma st3 : state 253 3 = sA := by
  funext x y
  rw [state_succ, st2]
  exact step_s2_sA x y

/-- From row 3 on the pattern has period 2. -/
lemma rows (j : ℕ) : state 253 (2 * j + 3) = sA ∧ state 253 (2 * j + 3 + 1) = sB := by
  induction j with
  | zero =>
    have hA : state 253 (2 * 0 + 3) = sA := st3
    refine ⟨hA, ?_⟩
    funext x y
    rw [state_succ, hA]
    exact step_sA_sB x y
  | succ j ih =>
    have hA : state 253 (2 * (j + 1) + 3) = sA := by
      funext x y
      have e : 2 * (j + 1) + 3 = (2 * j + 3 + 1) + 1 := by ring
      rw [e, state_succ, ih.2]
      exact step_sB_sA x y
    refine ⟨hA, ?_⟩
    funext x y
    rw [state_succ, hA]
    exact step_sA_sB x y

lemma geo (N : ℕ) : 9 * ∑ k ∈ Finset.range N, 10 ^ k + 1 = 10 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

lemma geo_rev (n : ℕ) : 9 * ∑ i ∈ Finset.range (n + 1), 10 ^ (n - i) + 1 = 10 ^ (n + 1) := by
  have h : ∑ i ∈ Finset.range (n + 1), 10 ^ (n - i) = ∑ k ∈ Finset.range (n + 1), 10 ^ k := by
    rw [← Finset.sum_range_reflect (fun k => 10 ^ k) (n + 1)]
    rfl
  rw [h]
  exact geo (n + 1)

/-- A digit string with a single 1, at place `c`. -/
lemma only_on (n c : ℕ) (hc : c ≤ n) :
    ∑ i ∈ Finset.range (n + 1), (if i = c then 10 ^ (n - i) else 0) = 10 ^ (n - c) := by
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]

/-- A digit string with exactly two 1s, at the places `c` and `d`. -/
lemma two_on (n c d : ℕ) (hc : c ≤ n) (hd : d ≤ n) (hcd : c ≠ d) :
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
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, only_on n c hc, only_on n d hd]

/-- A digit string of 1s with a single 0, at place `c`. -/
lemma all_but (n c : ℕ) (hc : c ≤ n) :
    9 * ∑ i ∈ Finset.range (n + 1), (if i = c then 0 else 10 ^ (n - i)) + 9 * 10 ^ (n - c) + 1 =
      10 ^ (n + 1) := by
  have h : ∑ i ∈ Finset.range (n + 1), (if i = c then 0 else 10 ^ (n - i)) +
      ∑ i ∈ Finset.range (n + 1), (if i = c then 10 ^ (n - i) else 0) =
      ∑ i ∈ Finset.range (n + 1), 10 ^ (n - i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  rw [only_on n c hc] at h
  have h2 := geo_rev n
  omega

/-- A digit string of 1s with exactly two 0s, at the places `c` and `d`. -/
lemma all_but_two (n c d : ℕ) (hc : c ≤ n) (hd : d ≤ n) (hcd : c ≠ d) :
    9 * ∑ i ∈ Finset.range (n + 1), (if i = c ∨ i = d then 0 else 10 ^ (n - i)) +
      9 * 10 ^ (n - c) + 9 * 10 ^ (n - d) + 1 = 10 ^ (n + 1) := by
  have h : ∑ i ∈ Finset.range (n + 1), (if i = c ∨ i = d then 0 else 10 ^ (n - i)) +
      ∑ i ∈ Finset.range (n + 1), (if i = c ∨ i = d then 10 ^ (n - i) else 0) =
      ∑ i ∈ Finset.range (n + 1), 10 ^ (n - i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  rw [two_on n c d hc hd hcd] at h
  have h2 := geo_rev n
  omega

/-- The same digit sum in the natural numbers. -/
def dN (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (state 253 n (i : ℤ) (i : ℤ)).toNat * 10 ^ (n - i)

lemma a_eq (n : ℕ) : a n = (dN n : ℤ) := by
  unfold a digits dN
  push_cast
  rfl

/-- Even rows from row 4 on. -/
lemma dN_even (j : ℕ) : dN (2 * j + 3 + 1) = 11 * 10 ^ (2 * j + 3) := by
  unfold dN
  rw [(rows j).2]
  have e : ∀ i ∈ Finset.range (2 * j + 3 + 1 + 1),
      ((sB ((i : ℤ)) ((i : ℤ))).toNat) * 10 ^ (2 * j + 3 + 1 - i) = (if i = 0 ∨ i = 1 then 10 ^ (2 * j + 3 + 1 - i) else 0) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    have hd : sB ((i : ℤ)) ((i : ℤ)) = decide (i = 0 ∨ i = 1) := by
      unfold sB
      rw [decide_eq_decide]
      omega
    rw [hd]
    by_cases hc : i = 0 ∨ i = 1
    · rw [if_pos hc, decide_eq_true hc]
      simp
    · rw [if_neg hc, decide_eq_false hc]
      simp
  rw [Finset.sum_congr rfl e, two_on _ 0 1 (Nat.zero_le _) (by omega) (by omega)]
  have x2 : 2 * j + 3 + 1 - 1 = 2 * j + 3 := by omega
  rw [Nat.sub_zero, x2]
  ring

/-- Odd rows from row 3 on: only the origin is OFF on the diagonal. -/
lemma dN_odd (j : ℕ) : 9 * dN (2 * j + 3) + 1 = 10 ^ (2 * j + 3) := by
  unfold dN
  rw [(rows j).1]
  have e : ∀ i ∈ Finset.range (2 * j + 3 + 1),
      ((sA ((i : ℤ)) ((i : ℤ))).toNat) * 10 ^ (2 * j + 3 - i) = (if i = 0 then 0 else 10 ^ (2 * j + 3 - i)) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    have hd : sA ((i : ℤ)) ((i : ℤ)) = decide (¬ (i = 0)) := by
      unfold sA
      rw [decide_eq_decide]
      omega
    rw [hd]
    by_cases hc : i = 0
    · rw [if_pos hc, decide_eq_false (not_not.mpr hc)]
      simp
    · rw [if_neg hc, decide_eq_true hc]
      simp
  rw [Finset.sum_congr rfl e]
  have h := all_but (2 * j + 3) 0 (Nat.zero_le _)
  simp only [Nat.sub_zero] at h
  have e2 : 10 ^ (2 * j + 3 + 1) = 10 * 10 ^ (2 * j + 3) := by ring
  rw [e2] at h
  omega

lemma d0 : dN 0 = 1 := by decide
lemma d1 : dN 1 = 1 := by
  unfold dN
  rw [st1]
  decide
lemma d2 : dN 2 = 0 := by
  unfold dN
  rw [st2]
  decide
lemma d3 : dN 3 = 111 := by
  have h := dN_odd 0
  norm_num at h
  omega
lemma d4 : dN 4 = 11000 := by
  have h := dN_even 0
  norm_num at h
  exact h
lemma d5 : dN 5 = 11111 := by
  have h := dN_odd 1
  norm_num at h
  omega
lemma d6 : dN 6 = 1100000 := by
  have h := dN_even 1
  norm_num at h
  exact h

lemma a0 : a 0 = 1 := by
  rw [a_eq, d0]
  norm_num
lemma a1 : a 1 = 1 := by
  rw [a_eq, d1]
  norm_num
lemma a2 : a 2 = 0 := by
  rw [a_eq, d2]
  norm_num
lemma a3 : a 3 = 111 := by
  rw [a_eq, d3]
  norm_num
lemma a4 : a 4 = 11000 := by
  rw [a_eq, d4]
  norm_num
lemma a5 : a 5 = 11111 := by
  rw [a_eq, d5]
  norm_num
lemma a6 : a 6 = 1100000 := by
  rw [a_eq, d6]
  norm_num

lemma rec_big (m : ℕ) : a (m + 7) = 101 * a (m + 5) - 100 * a (m + 3) := by
  rw [a_eq, a_eq, a_eq]
  rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
  · have h1 : 9 * dN (2 * i + 7) + 1 = 10 ^ (2 * (i + 2) + 3) := dN_odd (i + 2)
    have h2 : 9 * dN (2 * i + 5) + 1 = 10 ^ (2 * (i + 1) + 3) := dN_odd (i + 1)
    have h3 : 9 * dN (2 * i + 3) + 1 = 10 ^ (2 * i + 3) := dN_odd i
    have e1 : (10 : ℕ) ^ (2 * (i + 2) + 3) = 10000 * 10 ^ (2 * i + 3) := by ring
    have e2 : (10 : ℕ) ^ (2 * (i + 1) + 3) = 100 * 10 ^ (2 * i + 3) := by ring
    rw [e1] at h1
    rw [e2] at h2
    omega
  · have h1 : dN (2 * i + 1 + 7) = 11 * 10 ^ (2 * (i + 2) + 3) := dN_even (i + 2)
    have h2 : dN (2 * i + 1 + 5) = 11 * 10 ^ (2 * (i + 1) + 3) := dN_even (i + 1)
    have h3 : dN (2 * i + 1 + 3) = 11 * 10 ^ (2 * i + 3) := dN_even i
    rw [h1, h2, h3]
    push_cast
    ring

end A287191Corrected

open OMA.S_oeis_a287191_c2 A287191Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a287191_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · have hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : ℤ⟦X⟧) = C (OfNat.ofNat c) :=
      fun c _ => (map_ofNat C c).symm
    have h1 : ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) : ℤ⟦X⟧) =
        1 - C 101 * X ^ 2 + C 100 * X ^ 4 := by
      rw [← hC 101, ← hC 100]
      ring
    have h2 : (1 + X - 101 * X ^ 2 + 10 * X ^ 3 + 11100 * X ^ 4 - 11000 * X ^ 6 : ℤ⟦X⟧) =
        1 + X ^ 1 - C 101 * X ^ 2 + C 10 * X ^ 3 + C 11100 * X ^ 4 - C 11000 * X ^ 6 := by
      rw [← hC 101, ← hC 10, ← hC 11100, ← hC 11000]
      ring
    rw [h1, h2, mul_add, mul_sub, mul_one,
      mul_left_comm (mk a) (C 101) (X ^ 2), mul_left_comm (mk a) (C 100) (X ^ 4)]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_C, coeff_X_pow,
      coeff_mk]
    rcases Nat.lt_or_ge n 7 with h | h
    · interval_cases n <;> simp [a0, a1, a2, a3, a4, a5, a6]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
      have e1 : m + 7 - 2 = m + 5 := by omega
      have e2 : m + 7 - 4 = m + 3 := by omega
      simp only [e1, e2]
      have hr := rec_big m
      simp
      linarith
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · have h := dN_odd j
      have hq : ((9 * dN (2 * j + 3) + 1 : ℕ) : ℚ) = ((10 ^ (2 * j + 3) : ℕ) : ℚ) := by rw [h]
      have p1 : (-10 : ℚ) ^ (2 * j + 3) = -(10 ^ (2 * j + 3)) := by
        rw [show (-10 : ℚ) = (-1) * 10 by norm_num, mul_pow, Odd.neg_one_pow ⟨j + 1, by ring⟩]
        ring
      have p2 : (-1 : ℚ) ^ (2 * j + 3) = -1 := Odd.neg_one_pow ⟨j + 1, by ring⟩
      rw [a_eq, p1, p2]
      push_cast at hq ⊢
      linarith
    · have h : dN (2 * j + 1 + 3) = 11 * 10 ^ (2 * j + 3) := dN_even j
      have p1 : (-10 : ℚ) ^ (2 * j + 1 + 3) = 10 ^ (2 * j + 1 + 3) := by
        rw [show (-10 : ℚ) = (-1) * 10 by norm_num, mul_pow, Even.neg_one_pow ⟨j + 2, by ring⟩]
        ring
      have p2 : (-1 : ℚ) ^ (2 * j + 1 + 3) = 1 := Even.neg_one_pow ⟨j + 2, by ring⟩
      rw [a_eq, h, p1, p2]
      push_cast
      ring
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    have e1 : m + 7 - 2 = m + 5 := by omega
    have e2 : m + 7 - 4 = m + 3 := by omega
    rw [e1, e2]
    exact rec_big m

