import OMAReductions.R_oeis_a002383_R1_H1_R1_H3_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a002383_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro p _ _ _ _ _ hle _ hge
  exfalso
  omega
