import OMAReductions.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H4_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H4_R1_H1_R1_H1_R1.H2 := by
  intro a s hlo hhi hdvd hcop
  have hq1 : 8 ≤ (a + 1) / 20 := by omega
  have hq2 : (a + 1) / 20 ≤ 15 := by omega
  generalize (a + 1) / 20 = q at hq1 hq2 hcop
  interval_cases q <;> norm_num at hcop
