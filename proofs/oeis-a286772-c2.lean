import OMAStatements.S_oeis_a286772_c2

open OMA.S_oeis_a286772_c2
open PowerSeries

namespace Cycle221

def bg : ℕ → Bool
  | 0 => false
  | t + 1 => !bg t

theorem far (t : ℕ) (x y : ℤ)
    (h : x < -(t : ℤ) ∨ (t : ℤ) < x ∨ y < -(t : ℤ) ∨ (t : ℤ) < y) :
    state t x y = bg t := by
  induction t generalizing x y with
  | zero =>
    have hn : ¬ (x = 0 ∧ y = 0) := by omega
    simp [state, bg, hn]
  | succ t ih =>
    rw [state, ih x y (by omega), ih (x-1) y (by omega),
      ih (x+1) y (by omega), ih x (y-1) (by omega), ih x (y+1) (by omega), bg]
    cases bg t <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cycle : state 5 = state 3 := by
  have inside : ∀ i j : Fin 11,
      state 5 ((i.val : ℤ)-5) ((j.val : ℤ)-5) =
      state 3 ((i.val : ℤ)-5) ((j.val : ℤ)-5) := by decide
  funext x y
  by_cases h : x < -5 ∨ 5 < x ∨ y < -5 ∨ 5 < y
  · rw [far 5 x y (by omega), far 3 x y (by omega)]
    rfl
  · let i : Fin 11 := ⟨(x+5).toNat, by omega⟩
    let j : Fin 11 := ⟨(y+5).toNat, by omega⟩
    have hi : (i.val : ℤ)-5 = x := by
      change (((x+5).toNat : ℕ) : ℤ)-5 = x
      omega
    have hj : (j.val : ℤ)-5 = y := by
      change (((y+5).toNat : ℕ) : ℤ)-5 = y
      omega
    simpa only [hi, hj] using inside i j

theorem period (n : ℕ) (hn : 3 ≤ n) : state (n+2) = state n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 2
    · subst n
      exact cycle
    · have e := ih (by omega)
      funext x y
      change state ((n+2)+1) x y = state (n+1) x y
      conv_lhs => rw [state]
      conv_rhs => rw [state]
      rw [e]

theorem stages (n : ℕ) (hn : 3 ≤ n) :
    state n = if n % 2 = 1 then state 3 else state 4 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h3 : n = 3
    · subst n
      rfl
    by_cases h4 : n = 4
    · subst n
      rfl
    have e := period (n-2) (by omega)
    rw [show n-2+2 = n by omega] at e
    rw [e, ih (n-2) (by omega) (by omega), show (n-2)%2 = n%2 by omega]

theorem diag3 (x : ℤ) (hx : 0 ≤ x) : state 3 x x = decide (x ≠ 0) := by
  by_cases ht : 3 < x
  · rw [far 3 x x (by omega), decide_eq_true (by omega)]
    rfl
  · interval_cases x <;> decide

theorem diag4 (x : ℤ) (hx : 0 ≤ x) : state 4 x x = decide (x = 0) := by
  by_cases ht : 4 < x
  · rw [far 4 x x (by omega), decide_eq_false (by omega)]
    rfl
  · interval_cases x <;> decide

theorem geom (n : ℕ) : (∑ k ∈ Finset.range n, 2 ^ (n-k)) + 2 = 2 ^ (n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have he : (∑ k ∈ Finset.range n, 2 ^ (n+1-(k+1))) =
        ∑ k ∈ Finset.range n, 2 ^ (n-k) := by
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      omega
    rw [he, Nat.sub_zero, pow_succ]
    omega

theorem value (n : ℕ) (hn : 3 ≤ n) :
    (a n : ℤ) = if n % 2 = 1 then (2 : ℤ) ^ (n+1) - 2 else 1 := by
  unfold a
  rw [Finset.sum_range_succ, stages n hn]
  by_cases ho : n % 2 = 1
  · simp only [if_pos ho]
    have hz : state 3 0 0 = false := by decide
    simp only [sub_self, hz, Bool.false_eq_true, if_false, zero_mul, add_zero]
    have he : (∑ k ∈ Finset.range n,
        (if state 3 ((n : ℤ)-(k : ℤ)) ((n : ℤ)-(k : ℤ)) then 1 else 0) * 2^(n-k)) =
        ∑ k ∈ Finset.range n, 2^(n-k) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hl := Finset.mem_range.mp hk
      simp [diag3 _ (by omega : 0 ≤ (n : ℤ) - (k : ℤ)),
        show (n : ℤ)-(k : ℤ) ≠ 0 by omega]
    rw [he]
    apply eq_sub_iff_add_eq.mpr
    exact_mod_cast geom n
  · simp only [if_neg ho]
    simp only [sub_self]
    rw [show (∑ k ∈ Finset.range n,
        (if state 4 ((n : ℤ)-(k : ℤ)) ((n : ℤ)-(k : ℤ)) then 1 else 0) * 2^(n-k)) = 0 by
      apply Finset.sum_eq_zero
      intro k hk
      have hl := Finset.mem_range.mp hk
      simp [diag4 _ (by omega : 0 ≤ (n : ℤ) - (k : ℤ)),
        show (n : ℤ)-(k : ℤ) ≠ 0 by omega]]
    simp [diag4]

theorem recur (n : ℕ) (h : 6 < n) :
    (a n : ℤ) = 5 * a (n-2) - 4 * a (n-4) := by
  rw [value n (by omega), value (n-2) (by omega), value (n-4) (by omega),
    show (n-2)%2 = n%2 by omega, show (n-4)%2 = n%2 by omega]
  split_ifs
  · rw [show n+1 = (n-4+1)+4 by omega, show n-2+1 = (n-4+1)+2 by omega,
      pow_add, pow_add]
    ring
  · norm_num

end Cycle221

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_oeis_a286772_c2.main := by
  refine ⟨Cycle221.recur, ?_⟩
  let A := mk (fun n => (a n : ℤ))
  change A * _ = _
  have hd : ((1-X)*(1+X)*(1-2*X)*(1+2*X) : PowerSeries ℤ) =
      1 - (C 5 * X^2) + (C 4 * X^4) := by simp; ring
  have hn : (1 + 2 * X - 5 * X ^ 2 + 4 * X ^ 3 + 5 * X ^ 4 - 4 * X ^ 6 :
      PowerSeries ℤ) =
      1 + C 2 * X ^ 1 - C 5 * X ^ 2 + C 4 * X ^ 3 + C 5 * X ^ 4 - C 4 * X ^ 6 := by
    simp
  rw [hd, hn, mul_add, mul_sub, mul_one, ← mul_assoc, ← mul_assoc]
  apply PowerSeries.ext
  intro n
  simp only [map_add, map_sub, coeff_one, coeff_C_mul_X_pow, coeff_mul_X_pow',
    coeff_mul_C, coeff_mk, coeff_C, A]
  by_cases h : 6 < n
  · simp only [if_pos (show 2 ≤ n by omega), if_pos (show 4 ≤ n by omega),
      if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega),
      if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 3 by omega),
      if_neg (show n ≠ 4 by omega), if_neg (show n ≠ 6 by omega)]
    have hr := Cycle221.recur n h
    omega
  · interval_cases n <;> norm_num [coeff_C] <;> decide
