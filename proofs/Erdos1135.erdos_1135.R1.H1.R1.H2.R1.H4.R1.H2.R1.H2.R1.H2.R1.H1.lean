import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution :
    OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hle h27 hmem
  rw [Nat.mod_eq_of_lt (by omega)] at hmem
  have hgt : 1204 < n := by
    clear hlo hle h27
    revert hmem n
    decide
  omega
