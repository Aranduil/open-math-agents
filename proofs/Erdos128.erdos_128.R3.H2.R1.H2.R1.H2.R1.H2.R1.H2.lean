import OMAReductions.R_Erdos128_erdos_128_R3_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos128.erdos_128.R3.H2.R1.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos128.erdos_128.R3.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @thatoneguy006

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R3_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro V _ G hempty hcard
  have hpos : 0 < Fintype.card V := lt_trans (by decide : 0 < 10) hcard
  exact (hempty (Fintype.card_pos_iff.mp hpos)).elim
