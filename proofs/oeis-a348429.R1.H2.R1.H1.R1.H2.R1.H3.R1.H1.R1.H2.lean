import OMAReductions.R_oeis_a348429_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a348429_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a348429_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2
  intros
  exfalso
  first | omega | linarith
