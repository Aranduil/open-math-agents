import OMAReductions.R_oeis_a005385_R2_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a005385_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro p r _ hp hbig
  norm_num at hbig
  omega
