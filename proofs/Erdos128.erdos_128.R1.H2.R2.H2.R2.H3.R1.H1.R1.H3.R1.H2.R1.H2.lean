import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1_H3_R1_H2_R1

-- Step Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H1.R1.H3.R1.H2.R1.H2: hypothesis H2 of reduction Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H1.R1.H3.R1.H2.R1
-- Credit: @thatoneguy006

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro V _ G empty n N d e eW _ card
  exact (empty (Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 22) card))).elim
