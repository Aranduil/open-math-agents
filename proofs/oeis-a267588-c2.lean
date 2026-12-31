import OMAStatements.S_oeis_a267588_c2

open OMA.S_oeis_a267588_c2
open PowerSeries

namespace OMA.P_oeis_a267588_c2

lemma rule_right (l : Bool) : rule l true true = true := by
  cases l <;> decide

lemma tail_step {n : ℕ} {b : ℤ} (h : ∀ i : ℤ, b ≤ i → row n i = true) :
    ∀ i : ℤ, b ≤ i → row (n+1) i = true := by
  intro i hi
  rw [row, h i hi, h (i+1) (by omega)]
  exact rule_right _

lemma tail_one (n : ℕ) : ∀ i : ℤ, 2 ≤ i → row (n+1) i = true := by
  induction n with
  | zero =>
    intro i hi
    have hl : i - 1 ≠ 0 := by omega
    have hc : i ≠ 0 := by omega
    have hr : i + 1 ≠ 0 := by omega
    simpa [row, hl, hc, hr] using (show rule false false false = true by decide)
  | succ n ih => exact tail_step ih

lemma tail_five (n : ℕ) : ∀ i : ℤ, 0 ≤ i → row (n+5) i = true := by
  induction n with
  | zero =>
    intro i hi
    by_cases h : 2 ≤ i
    · exact tail_one 4 i h
    · have h' : i = 0 ∨ i = 1 := by omega
      rcases h' with rfl | rfl <;> decide +kernel
  | succ n ih => exact tail_step ih

lemma center (n : ℕ) (h : 5 ≤ n) : row n 0 = true := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm]
  exact tail_five k 0 (by omega)

lemma append_digit (n : ℕ) :
    a (n+1) = 10 * a n + (if row (n+1) 0 then 1 else 0) := by
  unfold a
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  have h : n + 1 - t = n - t + 1 := by
    have := Finset.mem_range.mp ht
    omega
  rw [h, pow_succ']
  split <;> simp_all

lemma append_one (n : ℕ) (h : 5 ≤ n+1) : (a (n+1) : ℤ) = 10 * (a n : ℤ) + 1 := by
  have ha : a (n+1) = 10 * a n + 1 := by
    simpa only [center _ h, if_true] using append_digit n
  exact_mod_cast ha

lemma recurrence (n : ℕ) (h : 5 < n) :
    (a n : ℤ) = 11 * (a (n-1) : ℤ) - 10 * (a (n-2) : ℤ) := by
  have h₁ := append_one (n-1) (by omega)
  have h₂ := append_one (n-2) (by omega)
  rw [show n-1+1 = n by omega] at h₁
  rw [show n-2+1 = n-1 by omega] at h₂
  linarith

lemma initial :
    a 0 = 1 ∧ a 1 = 10 ∧ a 2 = 101 ∧ a 3 = 1010 ∧ a 4 = 10100 ∧ a 5 = 101001 := by
  decide +kernel

lemma series :
    mk (fun n => (a n : ℤ)) * ((1 - X) * (1 - 10 * X)) =
      1 - X + X ^ 2 - X ^ 3 + X ^ 5 := by
  let f := mk (fun n => (a n : ℤ))
  change f * ((1 - X) * (1 - 10 * X)) = _
  have expand : f * ((1 - X) * (1 - 10 * X)) =
      f - (f * X) * C (11 : ℤ) + (f * X ^ 2) * C (10 : ℤ) := by
    simp only [map_ofNat]
    ring
  rw [expand]
  apply PowerSeries.ext
  intro n
  have shift :
      coeff n (f * X) = if 1 ≤ n then coeff (n-1) f else 0 := by
    simpa only [pow_one] using coeff_mul_X_pow' f 1 n
  simp only [map_add, map_sub, coeff_mul_C, shift, coeff_mul_X_pow', coeff_one,
    coeff_X, coeff_X_pow, f, coeff_mk]
  by_cases hn : 5 < n
  · simp only [if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega),
      if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega),
      if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 3 by omega),
      if_neg (show n ≠ 5 by omega)]
    linarith [recurrence n hn]
  · obtain ⟨h0, h1, h2, h3, h4, h5⟩ := initial
    interval_cases n <;> norm_num [h0, h1, h2, h3, h4, h5]

end OMA.P_oeis_a267588_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a267588_c2.main :=
  ⟨OMA.P_oeis_a267588_c2.recurrence, OMA.P_oeis_a267588_c2.series⟩
