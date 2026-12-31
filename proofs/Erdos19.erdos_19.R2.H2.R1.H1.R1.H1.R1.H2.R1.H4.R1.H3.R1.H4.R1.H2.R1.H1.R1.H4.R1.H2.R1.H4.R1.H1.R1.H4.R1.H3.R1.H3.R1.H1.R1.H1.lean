import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1

open private cm01 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1
open private checkM0M1P0Fast checkM0M1P0Fast_false_imp_P01
  checkM0M1P012Fast checkM0M1P012Fast_false_imp_P01
  checkM0M1P0123Fast checkM0M1P0123Fast_false_imp_P012
  checkM0M1P01234Fast checkM0M1P01234BmFast
  checkM0M1P01234BmFast_imp_4 checkM0M1P01234Fast_imp_3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1

open B14Decide B14H4Help

private theorem k_5_0_0_0_0_p0_b0 : checkM0M1P01234BmFast 6 5 0 0 0 0 0 0 = false := by decide +kernel
private theorem k_5_0_0_0_0_p0_b1 : checkM0M1P01234BmFast 6 5 0 0 0 0 0 1 = false := by decide +kernel
private theorem k_5_0_0_0_0_p0_b2 : checkM0M1P01234BmFast 6 5 0 0 0 0 0 2 = false := by decide +kernel
private theorem k_5_0_0_0_0_p0_b3 : checkM0M1P01234BmFast 6 5 0 0 0 0 0 3 = false := by decide +kernel
private theorem k_5_0_0_0_0_p1_b0 : checkM0M1P01234BmFast 6 5 0 0 0 0 1 0 = false := by decide +kernel
private theorem k_5_0_0_0_0_p1_b1 : checkM0M1P01234BmFast 6 5 0 0 0 0 1 1 = false := by decide +kernel
private theorem k_5_0_0_0_0_p1_b2 : checkM0M1P01234BmFast 6 5 0 0 0 0 1 2 = false := by decide +kernel
private theorem k_5_0_0_0_0_p1_b3 : checkM0M1P01234BmFast 6 5 0 0 0 0 1 3 = false := by decide +kernel
private theorem k_5_0_0_0_0_p2_b0 : checkM0M1P01234BmFast 6 5 0 0 0 0 2 0 = false := by decide +kernel
private theorem k_5_0_0_0_0_p2_b1 : checkM0M1P01234BmFast 6 5 0 0 0 0 2 1 = false := by decide +kernel
private theorem k_5_0_0_0_0_p2_b2 : checkM0M1P01234BmFast 6 5 0 0 0 0 2 2 = false := by decide +kernel
private theorem k_5_0_0_0_0_p2_b3 : checkM0M1P01234BmFast 6 5 0 0 0 0 2 3 = false := by decide +kernel
private theorem k_5_0_0_0_0_p3_b0 : checkM0M1P01234BmFast 6 5 0 0 0 0 3 0 = false := by decide +kernel
private theorem k_5_0_0_0_0_p3_b1 : checkM0M1P01234BmFast 6 5 0 0 0 0 3 1 = false := by decide +kernel
private theorem k_5_0_0_0_0_p3_b2 : checkM0M1P01234BmFast 6 5 0 0 0 0 3 2 = false := by decide +kernel
private theorem k_5_0_0_0_0_p3_b3 : checkM0M1P01234BmFast 6 5 0 0 0 0 3 3 = false := by decide +kernel
private theorem k_5_0_0_0_0 : checkM0M1P0123Fast 6 5 0 0 0 0 = false := checkM0M1P01234Fast_imp_3 (checkM0M1P01234BmFast_imp_4 k_5_0_0_0_0_p0_b0 k_5_0_0_0_0_p0_b1 k_5_0_0_0_0_p0_b2 k_5_0_0_0_0_p0_b3) (checkM0M1P01234BmFast_imp_4 k_5_0_0_0_0_p1_b0 k_5_0_0_0_0_p1_b1 k_5_0_0_0_0_p1_b2 k_5_0_0_0_0_p1_b3) (checkM0M1P01234BmFast_imp_4 k_5_0_0_0_0_p2_b0 k_5_0_0_0_0_p2_b1 k_5_0_0_0_0_p2_b2 k_5_0_0_0_0_p2_b3) (checkM0M1P01234BmFast_imp_4 k_5_0_0_0_0_p3_b0 k_5_0_0_0_0_p3_b1 k_5_0_0_0_0_p3_b2 k_5_0_0_0_0_p3_b3)
private theorem k_5_0_0_0_1_p0_b0 : checkM0M1P01234BmFast 6 5 0 0 0 1 0 0 = false := by decide +kernel
private theorem k_5_0_0_0_1_p0_b1 : checkM0M1P01234BmFast 6 5 0 0 0 1 0 1 = false := by decide +kernel
private theorem k_5_0_0_0_1_p0_b2 : checkM0M1P01234BmFast 6 5 0 0 0 1 0 2 = false := by decide +kernel
private theorem k_5_0_0_0_1_p0_b3 : checkM0M1P01234BmFast 6 5 0 0 0 1 0 3 = false := by decide +kernel
private theorem k_5_0_0_0_1_p1_b0 : checkM0M1P01234BmFast 6 5 0 0 0 1 1 0 = false := by decide +kernel
private theorem k_5_0_0_0_1_p1_b1 : checkM0M1P01234BmFast 6 5 0 0 0 1 1 1 = false := by decide +kernel
private theorem k_5_0_0_0_1_p1_b2 : checkM0M1P01234BmFast 6 5 0 0 0 1 1 2 = false := by decide +kernel
private theorem k_5_0_0_0_1_p1_b3 : checkM0M1P01234BmFast 6 5 0 0 0 1 1 3 = false := by decide +kernel
private theorem k_5_0_0_0_1_p2_b0 : checkM0M1P01234BmFast 6 5 0 0 0 1 2 0 = false := by decide +kernel
private theorem k_5_0_0_0_1_p2_b1 : checkM0M1P01234BmFast 6 5 0 0 0 1 2 1 = false := by decide +kernel
private theorem k_5_0_0_0_1_p2_b2 : checkM0M1P01234BmFast 6 5 0 0 0 1 2 2 = false := by decide +kernel
private theorem k_5_0_0_0_1_p2_b3 : checkM0M1P01234BmFast 6 5 0 0 0 1 2 3 = false := by decide +kernel
private theorem k_5_0_0_0_1_p3_b0 : checkM0M1P01234BmFast 6 5 0 0 0 1 3 0 = false := by decide +kernel
private theorem k_5_0_0_0_1_p3_b1 : checkM0M1P01234BmFast 6 5 0 0 0 1 3 1 = false := by decide +kernel
private theorem k_5_0_0_0_1_p3_b2 : checkM0M1P01234BmFast 6 5 0 0 0 1 3 2 = false := by decide +kernel
private theorem k_5_0_0_0_1_p3_b3 : checkM0M1P01234BmFast 6 5 0 0 0 1 3 3 = false := by decide +kernel
private theorem k_5_0_0_0_1 : checkM0M1P0123Fast 6 5 0 0 0 1 = false := checkM0M1P01234Fast_imp_3 (checkM0M1P01234BmFast_imp_4 k_5_0_0_0_1_p0_b0 k_5_0_0_0_1_p0_b1 k_5_0_0_0_1_p0_b2 k_5_0_0_0_1_p0_b3) (checkM0M1P01234BmFast_imp_4 k_5_0_0_0_1_p1_b0 k_5_0_0_0_1_p1_b1 k_5_0_0_0_1_p1_b2 k_5_0_0_0_1_p1_b3) (checkM0M1P01234BmFast_imp_4 k_5_0_0_0_1_p2_b0 k_5_0_0_0_1_p2_b1 k_5_0_0_0_1_p2_b2 k_5_0_0_0_1_p2_b3) (checkM0M1P01234BmFast_imp_4 k_5_0_0_0_1_p3_b0 k_5_0_0_0_1_p3_b1 k_5_0_0_0_1_p3_b2 k_5_0_0_0_1_p3_b3)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 :=
  ⟨k_5_0_0_0_0, k_5_0_0_0_1⟩
