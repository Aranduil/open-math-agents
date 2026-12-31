import OMAReductions.R_oeis_a067126_R1_H2_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a067126_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a b _ ha hbig
  norm_num at hbig
  omega
