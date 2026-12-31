import OMAStatements.S_oeis_a267882_c2

open OMA.S_oeis_a267882_c2 PowerSeries

namespace OMA.P_oeis_a267882_c2

lemma outside (n : ℕ) (i : ℤ) (h : i < -((n + 1 : ℕ) : ℤ) ∨ ((n + 1 : ℕ) : ℤ) < i) :
    row (n + 1) i = true := by
  induction n generalizing i with
  | zero =>
    simp only [Nat.zero_add, Nat.cast_one] at h
    rw [row]
    have hl : i - 1 ≠ 0 := by omega
    have hc : i ≠ 0 := by omega
    have hr : i + 1 ≠ 0 := by omega
    simp only [row, hl, hc, hr, decide_false]
    decide
  | succ n ih =>
    rw [row, ih (i - 1) (by omega), ih i (by omega), ih (i + 1) (by omega)]
    decide

lemma full (n : ℕ) (i : ℤ) : row (n + 4) i = true := by
  induction n generalizing i with
  | zero =>
    by_cases h : i < -4 ∨ 4 < i
    · exact outside 3 i (by exact h)
    · have ⟨hlo, hhi⟩ : -4 ≤ i ∧ i ≤ 4 := by omega
      interval_cases i <;> decide +kernel
  | succ n ih =>
    change row ((n + 4) + 1) i = true
    rw [row, ih, ih, ih]
    decide

lemma on_full (n : ℕ) : on (n + 4) = 2 * (n + 4) + 1 := by
  simp [on, full]

lemma a0 : a 0 = 1 := by decide +kernel
lemma a1 : a 1 = 1 := by decide +kernel
lemma a2 : a 2 = 4 := by decide +kernel
lemma a3 : a 3 = 10 := by decide +kernel
lemma a4 : a 4 = 19 := by decide +kernel
lemma a5 : a 5 = 30 := by decide +kernel

lemma quadratic (n : ℕ) :
    (a (n + 3) : ℤ) = ((n + 3 : ℕ) : ℤ)^2 + 2 * ((n + 3 : ℕ) : ℤ) - 5 := by
  induction n with
  | zero => norm_num [a3]
  | succ n ih =>
    have hs : a (n + 4) = a (n + 3) + on (n + 4) := by
      unfold a
      exact Finset.sum_range_succ _ _
    change (a (n + 4) : ℤ) = ((n + 4 : ℕ) : ℤ)^2 + 2 * ((n + 4 : ℕ) : ℤ) - 5
    rw [hs, Nat.cast_add, ih, on_full]
    push_cast
    ring

lemma recur (n : ℕ) (h : 5 < n) :
    (a n : ℤ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 6 := ⟨n - 6, by omega⟩
  change (a ((k + 3) + 3) : ℤ) =
    3 * a ((k + 2) + 3) - 3 * a ((k + 1) + 3) + a (k + 3)
  simp only [quadratic, Nat.cast_add, Nat.cast_ofNat]
  ring

lemma ogf :
    PowerSeries.mk (fun n => (a n : ℤ)) * (1 - X) ^ 3 = 1 - 2 * X + 4 * X ^ 2 - X ^ 5 := by
  let F := PowerSeries.mk (fun n => (a n : ℤ))
  change F * (1 - X) ^ 3 = _
  calc
    _ = F - C 3 * (F * X ^ 1) + C 3 * (F * X ^ 2) - F * X ^ 3 := by simp; ring
    _ = 1 - C 2 * X ^ 1 + C 4 * X ^ 2 - X ^ 5 := by
      apply PowerSeries.ext
      intro n
      simp only [map_sub, map_add, coeff_C_mul_X_pow]
      simp only [coeff_C_mul, coeff_mul_X_pow', coeff_X_pow,
        coeff_one, F, coeff_mk]
      by_cases hn : 5 < n
      · have h0 : n ≠ 0 := by omega
        have h1 : n ≠ 1 := by omega
        have h2 : n ≠ 2 := by omega
        have h5 : n ≠ 5 := by omega
        simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h5,
          if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega),
          if_pos (show 3 ≤ n by omega)]
        linarith [recur n hn]
      · interval_cases n <;> norm_num [a0, a1, a2, a3, a4, a5]
    _ = _ := by simp

lemma egf :
    PowerSeries.mk (fun n => (a n : ℚ) / (Nat.factorial n : ℚ)) =
      PowerSeries.exp ℚ * (X ^ 2 + 3 * X - 5) + C (1 / 2 : ℚ) * X ^ 2 + 3 * X + 6 := by
  symm
  calc
    _ = PowerSeries.exp ℚ * X ^ 2 + C 3 * (PowerSeries.exp ℚ * X ^ 1) -
        C 5 * PowerSeries.exp ℚ + C (1 / 2 : ℚ) * X ^ 2 + C 3 * X ^ 1 + C 6 := by
      simp only [map_ofNat, pow_one]
      ring
    _ = _ := by
      apply PowerSeries.ext
      intro n
      simp only [map_add, map_sub, coeff_C_mul_X_pow]
      simp only [coeff_mul_X_pow', coeff_C_mul, coeff_exp,
        Algebra.algebraMap_self, RingHom.id_apply, coeff_X_pow, coeff_C, coeff_mk]
      by_cases hn : n < 3
      · interval_cases n <;> norm_num [a0, a1, a2, Nat.factorial]
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 3 := ⟨n - 3, by omega⟩
        have hq : (a (k + 3) : ℚ) =
            ((k + 3 : ℕ) : ℚ)^2 + 2 * ((k + 3 : ℕ) : ℚ) - 5 := by
          exact_mod_cast quadratic k
        simp only [if_pos (show 1 ≤ k + 3 by omega), if_pos (show 2 ≤ k + 3 by omega),
          if_neg (show k + 3 ≠ 0 by omega), if_neg (show k + 3 ≠ 1 by omega),
          if_neg (show k + 3 ≠ 2 by omega), hq]
        change 1 / ((k + 1).factorial : ℚ) + 3 * (1 / ((k + 2).factorial : ℚ)) -
          5 * (1 / ((k + 3).factorial : ℚ)) + 0 + 0 + 0 =
            (((k + 3 : ℕ) : ℚ)^2 + 2 * ((k + 3 : ℕ) : ℚ) - 5) /
              ((k + 3).factorial : ℚ)
        rw [show (k + 3).factorial = (k + 3) * (k + 2).factorial from Nat.factorial_succ _,
          show (k + 2).factorial = (k + 2) * (k + 1).factorial from Nat.factorial_succ _]
        push_cast
        have hf : ((k + 1).factorial : ℚ) ≠ 0 := by positivity
        have h2 : (k : ℚ) + 2 ≠ 0 := by positivity
        have h3 : (k : ℚ) + 3 ≠ 0 := by positivity
        field_simp
        <;> ring

end OMA.P_oeis_a267882_c2

open OMA.P_oeis_a267882_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a267882_c2.main :=
  ⟨recur, ogf, egf⟩
