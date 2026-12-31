import OMAReductions.R_Erdos120_erdos_120_R1_H2_R1_H1_R1_H2_R1_H3_R1

theorem OMA.solution : OMA.R_Erdos120_erdos_120_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro v hni hpos hdec
  exact False.elim (hni (strictAnti_nat_of_succ_lt (fun n => by linarith [hpos (n + 1), hdec n])).injective)
