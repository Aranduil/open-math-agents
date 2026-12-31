import OMAStatements.S_oeis_a267877_c2

open OMA.S_oeis_a267877_c2
open PowerSeries

namespace OMA.P_oeis_a267877_c2

lemma outside (t : ℕ) (i : ℤ) (h : i < -(↑(t + 1) : ℤ) ∨ (↑(t + 1) : ℤ) < i) :
    state (t + 1) i = true := by
  induction t generalizing i with
  | zero =>
    have hl : i - 1 ≠ 0 := by omega
    have hc : i ≠ 0 := by omega
    have hr : i + 1 ≠ 0 := by omega
    simp only [state, decide_eq_false_iff_not.mpr hl, decide_eq_false_iff_not.mpr hc,
      decide_eq_false_iff_not.mpr hr]
    rfl
  | succ t ih =>
    rw [state, ih (i - 1) (by omega), ih i (by omega), ih (i + 1) (by omega)]
    rfl

lemma full (n : ℕ) (hn : 4 ≤ n) (i : ℤ) : state n i = true := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k generalizing i with
  | zero =>
    change state 4 i = true
    by_cases h : i < -4 ∨ 4 < i
    · exact outside 3 i h
    · have hl : -4 ≤ i := by omega
      have hr : i ≤ 4 := by omega
      interval_cases i <;> decide +kernel
  | succ k ih =>
    change state ((4 + k) + 1) i = true
    rw [state, ih (i - 1), ih i, ih (i + 1)]
    rfl

lemma geom (m : ℕ) : (∑ k ∈ Finset.range m, (2 : ℕ) ^ k) + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

lemma a_formula (n : ℕ) (hn : 4 ≤ n) : (a n : ℤ) = 2 ^ (2 * n + 1) - 1 := by
  have h : a n + 1 = 2 ^ (2 * n + 1) := by
    simp only [a, full n hn, if_true]
    have hr := Finset.sum_range_reflect (fun k => (2 : ℕ) ^ k) (2 * n + 1)
    simp only [Nat.add_sub_cancel] at hr
    rw [hr]
    exact geom _
  have hz : (a n : ℤ) + 1 = 2 ^ (2 * n + 1) := by exact_mod_cast h
  omega

lemma recurrence (n : ℕ) (h : 5 < n) :
    (a n : ℤ) = 5 * a (n - 1) - 4 * a (n - 2) := by
  rw [a_formula n (by omega), a_formula (n - 1) (by omega), a_formula (n - 2) (by omega)]
  have h₁ : 2 * n + 1 = (2 * (n - 2) + 1) + 4 := by omega
  have h₂ : 2 * (n - 1) + 1 = (2 * (n - 2) + 1) + 2 := by omega
  rw [h₁, h₂, pow_add, pow_add]
  ring

lemma generating :
    mk (fun n => (a n : ℤ)) * ((1 - X) * (1 - 4 * X)) =
      (1 - 5 * X + 25 * X ^ 2 + 14 * X ^ 3 - 32 * X ^ 5 : PowerSeries ℤ) := by
  let F : PowerSeries ℤ := mk (fun n => (a n : ℤ))
  change F * ((1 - X) * (1 - 4 * X)) = _
  rw [show F * ((1 - X) * (1 - 4 * X)) =
    F - C (5 : ℤ) * (F * X ^ 1) + C (4 : ℤ) * (F * X ^ 2) by simp; ring]
  rw [show (1 - 5 * X + 25 * X ^ 2 + 14 * X ^ 3 - 32 * X ^ 5 : PowerSeries ℤ) =
    1 - C (5 : ℤ) * X + C (25 : ℤ) * X ^ 2 + C (14 : ℤ) * X ^ 3 -
      C (32 : ℤ) * X ^ 5 by simp]
  apply PowerSeries.ext
  intro n
  simp only [map_add, map_sub, coeff_C_mul_X_pow]
  simp only [coeff_C_mul, coeff_mul_X_pow', F, coeff_mk,
    coeff_one, coeff_X, coeff_X_pow]
  by_cases hn : 5 < n
  · rw [if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega)]
    have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have h2 : n ≠ 2 := by omega
    have h3 : n ≠ 3 := by omega
    have h5 : n ≠ 5 := by omega
    simp only [h0, h1, h2, h3, h5, if_false, mul_zero, sub_zero, add_zero]
    linarith [recurrence n hn]
  · have h0 : (a 0 : ℤ) = 1 := by decide +kernel
    have h1 : (a 1 : ℤ) = 0 := by decide +kernel
    have h2 : (a 2 : ℤ) = 21 := by decide +kernel
    have h3 : (a 3 : ℤ) = 119 := by decide +kernel
    have h4 : (a 4 : ℤ) = 511 := by decide +kernel
    have h5 : (a 5 : ℤ) = 2047 := by decide +kernel
    have hn' : n ≤ 5 := by omega
    interval_cases n <;> norm_num [h0, h1, h2, h3, h4, h5]

end OMA.P_oeis_a267877_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a267877_c2.main :=
  ⟨OMA.P_oeis_a267877_c2.recurrence, OMA.P_oeis_a267877_c2.generating⟩
