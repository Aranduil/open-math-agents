import OMAStatements.S_oeis_a267876_c2

open OMA.S_oeis_a267876_c2

namespace OMA.P_oeis_a267876_c2

lemma outside (t : ℕ) (i : ℤ) (hi : i < -(t : ℤ) ∨ (t : ℤ) < i) :
    state t i = decide (t ≠ 0) := by
  induction t generalizing i with
  | zero =>
    rw [state]
    have h : i ≠ 0 := by omega
    simp [h]
  | succ t ih =>
    rw [state, ih (i - 1) (by omega), ih i (by omega), ih (i + 1) (by omega)]
    cases t <;> simp <;> rfl

lemma all_on (n : ℕ) (hn : 4 ≤ n) (i : ℤ) : state n i = true := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m generalizing i with
  | zero =>
    change state 4 i = true
    by_cases h : i < -4 ∨ 4 < i
    · exact outside 4 i h
    · have hl : -4 ≤ i := by omega
      have hr : i ≤ 4 := by omega
      interval_cases i <;> decide +kernel
  | succ m ih =>
    change state (4 + m + 1) i = true
    rw [state, ih, ih, ih]
    rfl

lemma digits (n : ℕ) (hn : 4 ≤ n) :
    (a n : ℤ) = ∑ k ∈ Finset.range (2 * n + 1), (10 : ℤ) ^ k := by
  unfold a
  simp only [all_on n hn, if_true, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]
  exact Finset.sum_range_reflect (fun k => (10 : ℤ) ^ k) (2 * n + 1)

lemma append_two (n : ℕ) (hn : 4 ≤ n) : (a (n + 1) : ℤ) = 100 * a n + 11 := by
  rw [digits (n + 1) (by omega), digits n hn,
    show 2 * (n + 1) + 1 = (2 * n + 1 + 1) + 1 by omega]
  rw [Finset.sum_range_succ' (fun k => (10 : ℤ) ^ k),
    Finset.sum_range_succ' (fun k => (10 : ℤ) ^ (k + 1))]
  simp only [pow_succ, pow_zero, ← Finset.sum_mul]
  ring

lemma recurrence (n : ℕ) (hn : 5 < n) :
    (a n : ℤ) = 101 * a (n - 1) - 100 * a (n - 2) := by
  have h₁ := append_two (n - 1) (by omega)
  have h₂ := append_two (n - 2) (by omega)
  rw [show n - 1 + 1 = n by omega] at h₁
  rw [show n - 2 + 1 = n - 1 by omega] at h₂
  linarith

lemma value₀ : a 0 = 1 := by decide +kernel
lemma value₁ : a 1 = 0 := by decide +kernel
lemma value₂ : a 2 = 10101 := by decide +kernel
lemma value₃ : a 3 = 1110111 := by decide +kernel
lemma value₄ : a 4 = 111111111 := by decide +kernel
lemma value₅ : a 5 = 11111111111 := by decide +kernel

open PowerSeries

lemma series :
    mk (fun n => (a n : ℤ)) * ((1 - X) * (1 - 100 * X)) =
      (1 - 101 * X + 10201 * X ^ 2 + 89910 * X ^ 3 - 100000 * X ^ 5 : PowerSeries ℤ) := by
  let A := mk (fun n => (a n : ℤ))
  change A * _ = _
  rw [show A * ((1 - X) * (1 - 100 * X)) =
      A - C 101 * (A * X ^ 1) + C 100 * (A * X ^ 2) by
        simp <;> ring]
  have h₁ : (101 : PowerSeries ℤ) = C 101 := by simp
  have h₂ : (10201 : PowerSeries ℤ) = C 10201 := by simp
  have h₃ : (89910 : PowerSeries ℤ) = C 89910 := by simp
  have h₅ : (100000 : PowerSeries ℤ) = C 100000 := by simp
  rw [h₁, h₂, h₃, h₅]
  apply PowerSeries.ext
  intro n
  simp only [map_add, map_sub, coeff_C_mul_X_pow]
  simp only [coeff_C_mul, coeff_mul_X_pow', coeff_X,
    coeff_one, A, coeff_mk]
  by_cases hn : n ≤ 5
  · interval_cases n <;> norm_num [value₀, value₁, value₂, value₃, value₄, value₅]
  · have h := recurrence n (by omega)
    simp only [if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega),
      if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega),
      if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 3 by omega),
      if_neg (show n ≠ 5 by omega), mul_zero, sub_zero, add_zero]
    linarith

end OMA.P_oeis_a267876_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a267876_c2.main :=
  ⟨OMA.P_oeis_a267876_c2.recurrence, OMA.P_oeis_a267876_c2.series⟩
