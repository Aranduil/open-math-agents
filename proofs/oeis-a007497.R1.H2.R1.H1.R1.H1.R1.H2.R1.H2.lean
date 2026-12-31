import OMAReductions.R_oeis_a007497_R1_H2_R1_H1_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a007497_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a007497_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2
  intro x hlo hhi
  exfalso
  omega
