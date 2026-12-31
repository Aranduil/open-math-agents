import OMAReductions.R_oeis_a379061_R1

open Filter

theorem OMA.solution : OMA.R_oeis_a379061_R1.H1 := by
  rintro ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hinv : 1 / ((m : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hm_pos]
      have : 1 < ((m : ℝ) + 1) * ε := by
        have := (div_lt_iff₀ hε).mp hm
        linarith
      linarith
    filter_upwards [h1 m, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hreal : ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) ≤ ((m : ℝ) + 2) * (n : ℝ) := by
      exact_mod_cast hn
    have hdiv : (OMA.S_oeis_a379061.a n : ℝ) / (n : ℝ) ≤ ((m : ℝ) + 2) / ((m : ℝ) + 1) := by
      rw [div_le_div_iff₀ hn_pos hm_pos]
      linarith
    have hsplit : ((m : ℝ) + 2) / ((m : ℝ) + 1) = 1 + 1 / ((m : ℝ) + 1) := by
      field_simp [hm_pos.ne']
      ring
    linarith
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hinv : 1 / ((m : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hm_pos]
      have := (div_lt_iff₀ hε).mp hm
      linarith
    refine ((h2 m).and_eventually (eventually_ge_atTop 1)).mono fun n ⟨hn, hn1⟩ => ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hreal : (m : ℝ) * (n : ℝ) ≤ ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) := by
      exact_mod_cast hn
    have hdiv : (m : ℝ) / ((m : ℝ) + 1) ≤ (OMA.S_oeis_a379061.a n : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ hm_pos hn_pos]
      linarith
    have hsplit : (m : ℝ) / ((m : ℝ) + 1) = 1 - 1 / ((m : ℝ) + 1) := by
      field_simp [hm_pos.ne']
      ring
    linarith
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hinv : 1 / ((m : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hm_pos]
      have := (div_lt_iff₀ hε).mp hm
      linarith
    filter_upwards [h3 m, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hreal : -(((m : ℝ) + 2) * (n : ℝ)) ≤ ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) := by
      exact_mod_cast hn
    have hdiv : -((m : ℝ) + 2) / ((m : ℝ) + 1) ≤ (OMA.S_oeis_a379061.a n : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ hm_pos hn_pos]
      linarith
    have hsplit : -((m : ℝ) + 2) / ((m : ℝ) + 1) = -1 - 1 / ((m : ℝ) + 1) := by
      field_simp [hm_pos.ne']
      ring
    linarith
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hinv : 1 / ((m : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hm_pos]
      have := (div_lt_iff₀ hε).mp hm
      linarith
    refine ((h4 m).and_eventually (eventually_ge_atTop 1)).mono fun n ⟨hn, hn1⟩ => ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hreal : ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) ≤ -((m : ℝ) * (n : ℝ)) := by
      exact_mod_cast hn
    have hdiv : (OMA.S_oeis_a379061.a n : ℝ) / (n : ℝ) ≤ -(m : ℝ) / ((m : ℝ) + 1) := by
      rw [div_le_div_iff₀ hn_pos hm_pos]
      linarith
    have hsplit : -(m : ℝ) / ((m : ℝ) + 1) = -1 + 1 / ((m : ℝ) + 1) := by
      field_simp [hm_pos.ne']
      ring
    linarith
