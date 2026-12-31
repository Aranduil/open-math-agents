import OMAReductions.R_Erdos128_erdos_128_R3_H1_R3_H2_R1_H2_R1

-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d4cc81261ecb244897ddbf06f71355f0aad4b244/reductions/Erdos128.erdos_128.R3.H1.R3.H2.R1.H2.R1.lean

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R3_H1_R3_H2_R1_H2_R1.H2 := by
  intro V _ G empty card
  exact (empty (Fintype.card_pos_iff.mp (lt_trans (by decide : 0 < 10) card))).elim
