import OMAReductions.R_Erdos660_erdos_660_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos660_erdos_660_R3_H2_R1.H1 := by
  intro ε hNeg hNotNeg
  exact False.elim (hNotNeg hNeg)
