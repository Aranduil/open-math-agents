import OMAReductions.R_Erdos30_erdos_30_R3_H1_R3_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R3_H1_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro η hNeg hNotNeg
  exact False.elim (hNotNeg hNeg)
