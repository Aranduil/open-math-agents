import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1

open private cm01 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1
open private checkM0M1P0Fast checkM0M1P0Fast_false_imp_P01
  checkM0M1P012Fast checkM0M1P012Fast_false_imp_P01
  checkM0M1P0123Fast checkM0M1P0123Fast_false_imp_P012
  checkM0M1P01234Fast checkM0M1P01234BmFast
  checkM0M1P01234BmFast_imp_4 checkM0M1P01234Fast_imp_3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1

open B14Decide B14H4Help

private theorem h_5_0_1_0_q0_p0 : checkM0M1P01234Fast 6 5 0 1 0 0 0 = false := by decide +kernel
private theorem h_5_0_1_0_q0_p1 : checkM0M1P01234Fast 6 5 0 1 0 0 1 = false := by decide +kernel
private theorem h_5_0_1_0_q0_p2 : checkM0M1P01234Fast 6 5 0 1 0 0 2 = false := by decide +kernel
private theorem h_5_0_1_0_q0_p3 : checkM0M1P01234Fast 6 5 0 1 0 0 3 = false := by decide +kernel
private theorem h_5_0_1_0_q1_p0 : checkM0M1P01234Fast 6 5 0 1 0 1 0 = false := by decide +kernel
private theorem h_5_0_1_0_q1_p1 : checkM0M1P01234Fast 6 5 0 1 0 1 1 = false := by decide +kernel
private theorem h_5_0_1_0_q1_p2 : checkM0M1P01234Fast 6 5 0 1 0 1 2 = false := by decide +kernel
private theorem h_5_0_1_0_q1_p3 : checkM0M1P01234Fast 6 5 0 1 0 1 3 = false := by decide +kernel
private theorem h_5_0_1_0_q2_p0 : checkM0M1P01234Fast 6 5 0 1 0 2 0 = false := by decide +kernel
private theorem h_5_0_1_0_q2_p1 : checkM0M1P01234Fast 6 5 0 1 0 2 1 = false := by decide +kernel
private theorem h_5_0_1_0_q2_p2 : checkM0M1P01234Fast 6 5 0 1 0 2 2 = false := by decide +kernel
private theorem h_5_0_1_0_q2_p3 : checkM0M1P01234Fast 6 5 0 1 0 2 3 = false := by decide +kernel
private theorem h_5_0_1_0_q3_p0 : checkM0M1P01234Fast 6 5 0 1 0 3 0 = false := by decide +kernel
private theorem h_5_0_1_0_q3_p1 : checkM0M1P01234Fast 6 5 0 1 0 3 1 = false := by decide +kernel
private theorem h_5_0_1_0_q3_p2 : checkM0M1P01234Fast 6 5 0 1 0 3 2 = false := by decide +kernel
private theorem h_5_0_1_0_q3_p3 : checkM0M1P01234Fast 6 5 0 1 0 3 3 = false := by decide +kernel
private theorem h_5_0_1_0 : checkM0M1P012Fast 6 5 0 1 0 = false := checkM0M1P0123Fast_false_imp_P012 (checkM0M1P01234Fast_imp_3 h_5_0_1_0_q0_p0 h_5_0_1_0_q0_p1 h_5_0_1_0_q0_p2 h_5_0_1_0_q0_p3) (checkM0M1P01234Fast_imp_3 h_5_0_1_0_q1_p0 h_5_0_1_0_q1_p1 h_5_0_1_0_q1_p2 h_5_0_1_0_q1_p3) (checkM0M1P01234Fast_imp_3 h_5_0_1_0_q2_p0 h_5_0_1_0_q2_p1 h_5_0_1_0_q2_p2 h_5_0_1_0_q2_p3) (checkM0M1P01234Fast_imp_3 h_5_0_1_0_q3_p0 h_5_0_1_0_q3_p1 h_5_0_1_0_q3_p2 h_5_0_1_0_q3_p3)
private theorem h_5_0_1_1 : checkM0M1P012Fast 6 5 0 1 1 = false := by decide +kernel
private theorem h_5_0_1_2 : checkM0M1P012Fast 6 5 0 1 2 = false := by decide +kernel
private theorem h_5_0_1_3 : checkM0M1P012Fast 6 5 0 1 3 = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 :=
  checkM0M1P012Fast_false_imp_P01 h_5_0_1_0 h_5_0_1_1 h_5_0_1_2 h_5_0_1_3
