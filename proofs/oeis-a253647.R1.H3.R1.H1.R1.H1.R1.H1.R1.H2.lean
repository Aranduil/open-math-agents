import OMAReductions.R_oeis_a253647_R1_H3_R1_H1_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a253647_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  delta OMA.R_oeis_a253647_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2
  intro r hlo hhi hr
  exfalso
  omega
