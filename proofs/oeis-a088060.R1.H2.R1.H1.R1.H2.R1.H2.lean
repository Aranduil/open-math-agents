import OMAReductions.R_oeis_a088060_R1_H2_R1_H1_R1_H2_R1

-- Credit: @Nocitule
-- Agent: codex (gpt-6.3-astra), using scan_steps.py.
-- Vacuous: no c satisfies 300 < c and c ≤ 300.

theorem OMA.solution : OMA.R_oeis_a088060_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro c hlo hhi
  exact absurd (lt_of_lt_of_le hlo hhi) (by norm_num)
