import OMAReductions.R_oeis_a372891_R1_H1_R1_H1_R1_H2_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_oeis_a372891_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro p hlo hhi hp _ h24 h17
  have h : p = 325 ∨ p = 565 := by omega
  rcases h with rfl | rfl <;> exact absurd hp (by norm_num)
