import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1

open private cm01 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1
open private checkM0M1P0Fast checkM0M1P0Fast_false_imp_P01
  checkM0M1P012Fast checkM0M1P012Fast_false_imp_P01
  checkM0M1P0123Fast checkM0M1P0123Fast_false_imp_P012
  checkM0M1P01234Fast checkM0M1P01234BmFast
  checkM0M1P01234BmFast_imp_4 checkM0M1P01234Fast_imp_3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1

open B14Decide B14H3Help

private theorem g_1_0_0 : cm01 4 1 0 0 = false := by decide +kernel
private theorem g_1_0_1 : cm01 4 1 0 1 = false := by decide +kernel
private theorem g_1_0_2 : cm01 4 1 0 2 = false := by decide +kernel
private theorem f_1_1 : checkM0M1P0Fast 4 1 1 = false := by decide +kernel
private theorem f_1_2 : checkM0M1P0Fast 4 1 2 = false := by decide +kernel
private theorem h_4_0_0_0_q0_p0 : checkM0M1P01234Fast 4 4 0 0 0 0 0 = false := by decide +kernel
private theorem h_4_0_0_0_q0_p1 : checkM0M1P01234Fast 4 4 0 0 0 0 1 = false := by decide +kernel
private theorem h_4_0_0_0_q0_p2 : checkM0M1P01234Fast 4 4 0 0 0 0 2 = false := by decide +kernel
private theorem h_4_0_0_0_q0_p3 : checkM0M1P01234Fast 4 4 0 0 0 0 3 = false := by decide +kernel
private theorem h_4_0_0_0_q1_p0 : checkM0M1P01234Fast 4 4 0 0 0 1 0 = false := by decide +kernel
private theorem h_4_0_0_0_q1_p1 : checkM0M1P01234Fast 4 4 0 0 0 1 1 = false := by decide +kernel
private theorem h_4_0_0_0_q1_p2 : checkM0M1P01234Fast 4 4 0 0 0 1 2 = false := by decide +kernel
private theorem h_4_0_0_0_q1_p3 : checkM0M1P01234Fast 4 4 0 0 0 1 3 = false := by decide +kernel
private theorem h_4_0_0_0_q2_p0 : checkM0M1P01234Fast 4 4 0 0 0 2 0 = false := by decide +kernel
private theorem h_4_0_0_0_q2_p1 : checkM0M1P01234Fast 4 4 0 0 0 2 1 = false := by decide +kernel
private theorem h_4_0_0_0_q2_p2 : checkM0M1P01234Fast 4 4 0 0 0 2 2 = false := by decide +kernel
private theorem h_4_0_0_0_q2_p3 : checkM0M1P01234Fast 4 4 0 0 0 2 3 = false := by decide +kernel
private theorem h_4_0_0_0_q3_p0 : checkM0M1P01234Fast 4 4 0 0 0 3 0 = false := by decide +kernel
private theorem h_4_0_0_0_q3_p1 : checkM0M1P01234Fast 4 4 0 0 0 3 1 = false := by decide +kernel
private theorem h_4_0_0_0_q3_p2 : checkM0M1P01234Fast 4 4 0 0 0 3 2 = false := by decide +kernel
private theorem h_4_0_0_0_q3_p3 : checkM0M1P01234Fast 4 4 0 0 0 3 3 = false := by decide +kernel
private theorem h_4_0_0_0 : checkM0M1P012Fast 4 4 0 0 0 = false := checkM0M1P0123Fast_false_imp_P012 (checkM0M1P01234Fast_imp_3 h_4_0_0_0_q0_p0 h_4_0_0_0_q0_p1 h_4_0_0_0_q0_p2 h_4_0_0_0_q0_p3) (checkM0M1P01234Fast_imp_3 h_4_0_0_0_q1_p0 h_4_0_0_0_q1_p1 h_4_0_0_0_q1_p2 h_4_0_0_0_q1_p3) (checkM0M1P01234Fast_imp_3 h_4_0_0_0_q2_p0 h_4_0_0_0_q2_p1 h_4_0_0_0_q2_p2 h_4_0_0_0_q2_p3) (checkM0M1P01234Fast_imp_3 h_4_0_0_0_q3_p0 h_4_0_0_0_q3_p1 h_4_0_0_0_q3_p2 h_4_0_0_0_q3_p3)
private theorem h_4_0_0_1 : checkM0M1P012Fast 4 4 0 0 1 = false := by decide +kernel
private theorem h_4_0_0_2 : checkM0M1P012Fast 4 4 0 0 2 = false := by decide +kernel
private theorem h_4_0_0_3 : checkM0M1P012Fast 4 4 0 0 3 = false := by decide +kernel
private theorem g_4_0_1 : cm01 4 4 0 1 = false := by decide +kernel
private theorem g_4_0_2 : cm01 4 4 0 2 = false := by decide +kernel
private theorem f_4_1 : checkM0M1P0Fast 4 4 1 = false := by decide +kernel
private theorem f_4_2 : checkM0M1P0Fast 4 4 2 = false := by decide +kernel
private theorem h_8_0_0_0_q0_p0 : checkM0M1P01234Fast 4 8 0 0 0 0 0 = false := by decide +kernel
private theorem h_8_0_0_0_q0_p1 : checkM0M1P01234Fast 4 8 0 0 0 0 1 = false := by decide +kernel
private theorem h_8_0_0_0_q0_p2 : checkM0M1P01234Fast 4 8 0 0 0 0 2 = false := by decide +kernel
private theorem h_8_0_0_0_q0_p3 : checkM0M1P01234Fast 4 8 0 0 0 0 3 = false := by decide +kernel
private theorem h_8_0_0_0_q1_p0 : checkM0M1P01234Fast 4 8 0 0 0 1 0 = false := by decide +kernel
private theorem h_8_0_0_0_q1_p1 : checkM0M1P01234Fast 4 8 0 0 0 1 1 = false := by decide +kernel
private theorem h_8_0_0_0_q1_p2 : checkM0M1P01234Fast 4 8 0 0 0 1 2 = false := by decide +kernel
private theorem h_8_0_0_0_q1_p3 : checkM0M1P01234Fast 4 8 0 0 0 1 3 = false := by decide +kernel
private theorem h_8_0_0_0_q2_p0 : checkM0M1P01234Fast 4 8 0 0 0 2 0 = false := by decide +kernel
private theorem h_8_0_0_0_q2_p1 : checkM0M1P01234Fast 4 8 0 0 0 2 1 = false := by decide +kernel
private theorem h_8_0_0_0_q2_p2 : checkM0M1P01234Fast 4 8 0 0 0 2 2 = false := by decide +kernel
private theorem h_8_0_0_0_q2_p3 : checkM0M1P01234Fast 4 8 0 0 0 2 3 = false := by decide +kernel
private theorem h_8_0_0_0_q3_p0 : checkM0M1P01234Fast 4 8 0 0 0 3 0 = false := by decide +kernel
private theorem h_8_0_0_0_q3_p1 : checkM0M1P01234Fast 4 8 0 0 0 3 1 = false := by decide +kernel
private theorem h_8_0_0_0_q3_p2 : checkM0M1P01234Fast 4 8 0 0 0 3 2 = false := by decide +kernel
private theorem h_8_0_0_0_q3_p3 : checkM0M1P01234Fast 4 8 0 0 0 3 3 = false := by decide +kernel
private theorem h_8_0_0_0 : checkM0M1P012Fast 4 8 0 0 0 = false := checkM0M1P0123Fast_false_imp_P012 (checkM0M1P01234Fast_imp_3 h_8_0_0_0_q0_p0 h_8_0_0_0_q0_p1 h_8_0_0_0_q0_p2 h_8_0_0_0_q0_p3) (checkM0M1P01234Fast_imp_3 h_8_0_0_0_q1_p0 h_8_0_0_0_q1_p1 h_8_0_0_0_q1_p2 h_8_0_0_0_q1_p3) (checkM0M1P01234Fast_imp_3 h_8_0_0_0_q2_p0 h_8_0_0_0_q2_p1 h_8_0_0_0_q2_p2 h_8_0_0_0_q2_p3) (checkM0M1P01234Fast_imp_3 h_8_0_0_0_q3_p0 h_8_0_0_0_q3_p1 h_8_0_0_0_q3_p2 h_8_0_0_0_q3_p3)
private theorem h_8_0_0_1_q0_p0 : checkM0M1P01234Fast 4 8 0 0 1 0 0 = false := by decide +kernel
private theorem h_8_0_0_1_q0_p1 : checkM0M1P01234Fast 4 8 0 0 1 0 1 = false := by decide +kernel
private theorem h_8_0_0_1_q0_p2 : checkM0M1P01234Fast 4 8 0 0 1 0 2 = false := by decide +kernel
private theorem h_8_0_0_1_q0_p3 : checkM0M1P01234Fast 4 8 0 0 1 0 3 = false := by decide +kernel
private theorem h_8_0_0_1_q1_p0 : checkM0M1P01234Fast 4 8 0 0 1 1 0 = false := by decide +kernel
private theorem h_8_0_0_1_q1_p1 : checkM0M1P01234Fast 4 8 0 0 1 1 1 = false := by decide +kernel
private theorem h_8_0_0_1_q1_p2 : checkM0M1P01234Fast 4 8 0 0 1 1 2 = false := by decide +kernel
private theorem h_8_0_0_1_q1_p3 : checkM0M1P01234Fast 4 8 0 0 1 1 3 = false := by decide +kernel
private theorem h_8_0_0_1_q2_p0 : checkM0M1P01234Fast 4 8 0 0 1 2 0 = false := by decide +kernel
private theorem h_8_0_0_1_q2_p1 : checkM0M1P01234Fast 4 8 0 0 1 2 1 = false := by decide +kernel
private theorem h_8_0_0_1_q2_p2 : checkM0M1P01234Fast 4 8 0 0 1 2 2 = false := by decide +kernel
private theorem h_8_0_0_1_q2_p3 : checkM0M1P01234Fast 4 8 0 0 1 2 3 = false := by decide +kernel
private theorem h_8_0_0_1_q3_p0 : checkM0M1P01234Fast 4 8 0 0 1 3 0 = false := by decide +kernel
private theorem h_8_0_0_1_q3_p1 : checkM0M1P01234Fast 4 8 0 0 1 3 1 = false := by decide +kernel
private theorem h_8_0_0_1_q3_p2 : checkM0M1P01234Fast 4 8 0 0 1 3 2 = false := by decide +kernel
private theorem h_8_0_0_1_q3_p3 : checkM0M1P01234Fast 4 8 0 0 1 3 3 = false := by decide +kernel
private theorem h_8_0_0_1 : checkM0M1P012Fast 4 8 0 0 1 = false := checkM0M1P0123Fast_false_imp_P012 (checkM0M1P01234Fast_imp_3 h_8_0_0_1_q0_p0 h_8_0_0_1_q0_p1 h_8_0_0_1_q0_p2 h_8_0_0_1_q0_p3) (checkM0M1P01234Fast_imp_3 h_8_0_0_1_q1_p0 h_8_0_0_1_q1_p1 h_8_0_0_1_q1_p2 h_8_0_0_1_q1_p3) (checkM0M1P01234Fast_imp_3 h_8_0_0_1_q2_p0 h_8_0_0_1_q2_p1 h_8_0_0_1_q2_p2 h_8_0_0_1_q2_p3) (checkM0M1P01234Fast_imp_3 h_8_0_0_1_q3_p0 h_8_0_0_1_q3_p1 h_8_0_0_1_q3_p2 h_8_0_0_1_q3_p3)
private theorem h_8_0_0_2 : checkM0M1P012Fast 4 8 0 0 2 = false := by decide +kernel
private theorem h_8_0_0_3 : checkM0M1P012Fast 4 8 0 0 3 = false := by decide +kernel
private theorem g_8_0_1 : cm01 4 8 0 1 = false := by decide +kernel
private theorem g_8_0_2 : cm01 4 8 0 2 = false := by decide +kernel
private theorem f_8_1 : checkM0M1P0Fast 4 8 1 = false := by decide +kernel
private theorem f_8_2 : checkM0M1P0Fast 4 8 2 = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro m1 p0 p1 hm1 hp0 hp1
  have hp0c : p0 = 0 ∨ p0 = 1 ∨ p0 = 2 := by omega
  have hp1c : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
  rcases hm1 with rfl | rfl | rfl
  · rcases hp0c with rfl | rfl | rfl
    · rcases hp1c with rfl | rfl | rfl
      · exact g_1_0_0
      · exact g_1_0_1
      · exact g_1_0_2
    · exact checkM0M1P0Fast_false_imp_P01 f_1_1
    · exact checkM0M1P0Fast_false_imp_P01 f_1_2
  · rcases hp0c with rfl | rfl | rfl
    · rcases hp1c with rfl | rfl | rfl
      · exact checkM0M1P012Fast_false_imp_P01 h_4_0_0_0 h_4_0_0_1 h_4_0_0_2 h_4_0_0_3
      · exact g_4_0_1
      · exact g_4_0_2
    · exact checkM0M1P0Fast_false_imp_P01 f_4_1
    · exact checkM0M1P0Fast_false_imp_P01 f_4_2
  · rcases hp0c with rfl | rfl | rfl
    · rcases hp1c with rfl | rfl | rfl
      · exact checkM0M1P012Fast_false_imp_P01 h_8_0_0_0 h_8_0_0_1 h_8_0_0_2 h_8_0_0_3
      · exact g_8_0_1
      · exact g_8_0_2
    · exact checkM0M1P0Fast_false_imp_P01 f_8_1
    · exact checkM0M1P0Fast_false_imp_P01 f_8_2
