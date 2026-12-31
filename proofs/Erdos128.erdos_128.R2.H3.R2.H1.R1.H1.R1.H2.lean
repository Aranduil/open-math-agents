import OMAReductions.R_Erdos128_erdos_128_R2_H3_R2_H1_R1_H1_R1

-- Credit: @doncan-orozco
-- Credit: @charlesbreeze
-- Credit: @adavidzh (parent reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b4f6cf4a2b893503a372d4304564ef621eebb45/reductions/Erdos128.erdos_128.R2.H3.R2.H1.R1.H1.R1.lean

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R2_H1_R1_H1_R1.H2 := by
  intro V _ G hne
  dsimp only
  intro hcard
  exact absurd (Fintype.card_pos_iff.mp (by omega)) hne
