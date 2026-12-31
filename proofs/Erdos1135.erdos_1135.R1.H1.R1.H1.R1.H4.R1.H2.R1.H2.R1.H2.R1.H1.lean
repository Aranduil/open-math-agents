import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hEven hNotEven
  exact False.elim (hNotEven hEven)
