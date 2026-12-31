import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1_H1_R1_H2_R1_H3_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R2.H3.R1.H1.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R2.H3.R1.H1.R1.H2.R1.H3.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1_H1_R1_H2_R1_H3_R1.H1
  intro n hle hunit S hS hSbound hprod hcard h3 h5 h7 h19 h31 h223 h607
  have hnpos : 0 < n := hunit.2
  have hle607 : 607 ≤ n := Nat.le_of_dvd hnpos h607
  omega
