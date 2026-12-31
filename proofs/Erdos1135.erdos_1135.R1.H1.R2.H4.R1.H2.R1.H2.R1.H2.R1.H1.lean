import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R2_H4_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R2_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hEven hOdd
  exact False.elim (hOdd hEven)
