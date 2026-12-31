import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H3_R1_H2_R1

-- Credit: @charlesbreeze
-- Credit: @adavidzh (parent reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/404962

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5_H3_R1_H2_R1.H2 := by
  intro V _ G hne hcard
  have hpos : 0 < Fintype.card V := by omega
  exact False.elim (hne (Fintype.card_pos_iff.mp hpos))
