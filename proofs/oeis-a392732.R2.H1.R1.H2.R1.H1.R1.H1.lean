import OMAReductions.R_oeis_a392732_R2_H1_R1_H2_R1_H1_R1

-- Step oeis-a392732.R2.H1.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a392732.R2.H1.R1.H2.R1.H1.R1
-- Credit: @sashaMSU

-- Nine intervals suffice. The gap bound is attained after 131 and 191.
set_option maxHeartbeats 800000 in
theorem OMA.germain_window (N : ℕ) (hN : N < 293) :
    ∃ q : ℕ, N < q ∧ q ≤ N + 42 ∧ q.Prime ∧ (2 * q + 1).Prime := by
  by_cases h41 : N < 41
  · exact ⟨41, h41, by omega, by norm_num, by norm_num⟩
  by_cases h83 : N < 83
  · exact ⟨83, h83, by omega, by norm_num, by norm_num⟩
  by_cases h113 : N < 113
  · exact ⟨113, h113, by omega, by norm_num, by norm_num⟩
  by_cases h131 : N < 131
  · exact ⟨131, h131, by omega, by norm_num, by norm_num⟩
  by_cases h173 : N < 173
  · exact ⟨173, h173, by omega, by norm_num, by norm_num⟩
  by_cases h191 : N < 191
  · exact ⟨191, h191, by omega, by norm_num, by norm_num⟩
  by_cases h233 : N < 233
  · exact ⟨233, h233, by omega, by norm_num, by norm_num⟩
  by_cases h251 : N < 251
  · exact ⟨251, h251, by omega, by norm_num, by norm_num⟩
  exact ⟨293, hN, by omega, by norm_num, by norm_num⟩

theorem OMA.solution : OMA.R_oeis_a392732_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro N hN
  obtain ⟨q, hq, _, hp, hp'⟩ := OMA.germain_window N (by omega)
  exact ⟨q, hq, hp, hp'⟩
