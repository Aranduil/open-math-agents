import OMAReductions.R_oeis_a084162_R2_H1_R1_H2_R1

-- Credit: @pedestrian6
-- Source: https://oeis.org/A084162
-- The intervals (r, r + 48] for these seven primes cover all integers
-- in (300, 600]. A uniform logarithmic bound suffices on the whole range.

private lemma cover (p : ℕ) (lo : 300 < p) (hi : p ≤ 600) :
    ∃ r : ℕ, r.Prime ∧ r % 4 = 1 ∧ r < p ∧ p ≤ r + 48 := by
  by_cases h₁ : p ≤ 337
  · exact ⟨293, by norm_num, by decide, by omega, by omega⟩
  by_cases h₂ : p ≤ 373
  · exact ⟨337, by norm_num, by decide, by omega, by omega⟩
  by_cases h₃ : p ≤ 421
  · exact ⟨373, by norm_num, by decide, by omega, by omega⟩
  by_cases h₄ : p ≤ 461
  · exact ⟨421, by norm_num, by decide, by omega, by omega⟩
  by_cases h₅ : p ≤ 509
  · exact ⟨461, by norm_num, by decide, by omega, by omega⟩
  by_cases h₆ : p ≤ 557
  · exact ⟨509, by norm_num, by decide, by omega, by omega⟩
  exact ⟨557, by norm_num, by decide, by omega, by omega⟩

theorem OMA.solution : OMA.R_oeis_a084162_R2_H1_R1_H2_R1.H1 := by
  intro p lo hi _ _
  obtain ⟨r, hr, hmod, hlt, hgap⟩ := cover p lo hi
  refine ⟨r, hr, Or.inr hmod, hlt, ?_⟩
  have hp : (300 : ℝ) < p := by exact_mod_cast lo
  have hlog : 5 < Real.log p := by
    apply (Real.lt_log_iff_exp_lt (by linarith : (0 : ℝ) < p)).mpr
    calc
      Real.exp 5 = Real.exp 1 ^ 5 := by norm_num [← Real.exp_nat_mul]
      _ < (3 : ℝ) ^ 5 := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos _).le (by decide)
      _ < p := by linarith
  have hbound : (p : ℝ) ≤ r + 48 := by exact_mod_cast hgap
  nlinarith [sq_nonneg (Real.log p - 5)]
