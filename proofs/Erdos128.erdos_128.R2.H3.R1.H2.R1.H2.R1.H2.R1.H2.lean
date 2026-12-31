import OMAReductions.R_Erdos128_erdos_128_R2_H3_R1_H2_R1_H2_R1_H2_R1

-- Credit: @doncan-orozco
-- Credit: @charlesbreeze
-- Credit: @adavidzh (parent reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/404941

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro V _ G hne
  dsimp only
  intro hcard
  exact absurd (Fintype.card_pos_iff.mp (by omega)) hne
