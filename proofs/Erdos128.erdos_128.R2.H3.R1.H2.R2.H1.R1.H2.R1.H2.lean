import OMAReductions.R_Erdos128_erdos_128_R2_H3_R1_H2_R2_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro V _ _ hne hcard
  exact False.elim (hne (Fintype.card_pos_iff.mp (by omega)))
