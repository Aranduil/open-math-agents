import OMAReductions.R_Erdos568_erdos_568_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos568.erdos_568.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos568.erdos_568.R2.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @thatoneguy006

theorem OMA.solution : OMA.R_Erdos568_erdos_568_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro V _ G _ a hempty _ hcard
  have hpos : 0 < Fintype.card V := lt_of_lt_of_le (by decide : 0 < 3) hcard
  exact (hempty (Fintype.card_pos_iff.mp hpos)).elim
