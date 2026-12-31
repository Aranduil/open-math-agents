import OMAStatements.S_oeis_a287469

namespace OMA.S_oeis_a287469
open PowerSeries Finset

private def lit (n x y : ℤ) : Bool :=
  decide (x + y ≤ n ∧ x - y ≤ n ∧ y - x ≤ n ∧ -x - y ≤ n ∧ (x + y - n) % 2 = 0)

private lemma state_eq (n : ℕ) (x y : ℤ) : state n x y = lit n x y := by
  induction n generalizing x y with
  | zero => simp only [state, lit, Nat.cast_zero, decide_eq_decide]; omega
  | succ n ih =>
    simp only [state, Nat.cast_succ]
    rw [show state n = lit n from funext fun x => funext (ih x)]
    unfold step
    cases h0 : lit n x y <;> cases h1 : lit n (x - 1) y <;> cases h2 : lit n (x + 1) y <;>
      cases h3 : lit n x (y - 1) <;> cases h4 : lit n x (y + 1) <;>
      simp only [lit, decide_eq_true_eq, decide_eq_false_iff_not, Bool.toNat_true,
        Bool.toNat_false, Nat.testBit_eq_decide_div_mod_eq] at h0 h1 h2 h3 h4 ⊢ <;>
      norm_num <;> omega

private lemma diag (n i : ℕ) : state n (i : ℤ) (i : ℤ) = decide (i ≤ n / 2 ∧ n % 2 = 0) := by
  rw [state_eq]; simp only [lit, decide_eq_decide]; omega

private lemma even_scaled (n : ℕ) (hn : n % 2 = 0) : 9 * (a n : ℤ) = 10 ^ (n + 1) - 10 ^ (n / 2) := by
  have geo : ∀ k ≤ n + 1, 9 * (∑ i ∈ range k, (10 : ℤ) ^ (n - i)) = 10 ^ (n + 1) - 10 ^ (n + 1 - k) := fun k => by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk; rw [sum_range_succ, mul_add, ih (by omega),
        show n + 1 - k = n - k + 1 by omega, show n + 1 - (k + 1) = n - k by omega, pow_succ]; ring
  unfold a; push_cast
  rw [← sum_subset (range_mono (Nat.succ_le_succ (Nat.div_le_self n 2))) fun i _ hi => by
    simp only [mem_range] at hi; simp [diag, show ¬ i ≤ n / 2 by omega]]
  rw [sum_congr rfl (g := fun i => (10 : ℤ) ^ (n - i)) fun i hi => by
    simp only [mem_range] at hi; simp [diag, hn, show i ≤ n / 2 by omega],
    geo _ (by omega), show n + 1 - (n / 2 + 1) = n / 2 by omega]

private lemma odd_value (n : ℕ) (hn : n % 2 = 1) : a n = 0 := by simp [a, diag, hn]

private lemma recurrence (n : ℕ) (hn : 3 < n) : (a n : ℤ) = 110 * a (n - 2) - 1000 * a (n - 4) := by
  by_cases h : n % 2 = 0
  · have h0 := even_scaled n h; have h2 := even_scaled (n - 2) (by omega); have h4 := even_scaled (n - 4) (by omega)
    rw [show n + 1 = (n - 4 + 1) + 4 by omega, show n / 2 = (n - 4) / 2 + 2 by omega, pow_add, pow_add] at h0
    rw [show n - 2 + 1 = (n - 4 + 1) + 2 by omega, show (n - 2) / 2 = (n - 4) / 2 + 1 by omega, pow_add, pow_add] at h2
    simp only [pow_succ] at h0 h2 h4; norm_num at h0 h2 h4; linarith only [h0, h2, h4]
  · simp [odd_value n (by omega), odd_value (n - 2) (by omega), odd_value (n - 4) (by omega)]

theorem sol : type_of% @OMA.S_oeis_a287469.main := by
  refine ⟨?_, fun n hn => by have := even_scaled n hn; omega, odd_value, recurrence⟩
  let F : ℤ⟦X⟧ := mk fun n => (a n : ℤ)
  change F * _ = _
  rw [show F * ((1 - 10 * X) * (1 + 10 * X) * (1 - 10 * X ^ 2)) = F - C 110 * (X ^ 2 * F) + C 1000 * (X ^ 4 * F) by
    simp only [map_ofNat]; ring]
  ext n; simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_one, F, coeff_mk]
  by_cases hn : 3 < n
  · simp (disch := omega) only [if_pos, if_neg]; linarith [recurrence n hn]
  · have h0 := even_scaled 0 (by decide); have h2 := even_scaled 2 (by decide)
    norm_num at h0 h2
    interval_cases n <;> norm_num [odd_value 1 (by decide), odd_value 3 (by decide)] <;> omega

end OMA.S_oeis_a287469

theorem OMA.solution : type_of% @OMA.S_oeis_a287469.main := OMA.S_oeis_a287469.sol
