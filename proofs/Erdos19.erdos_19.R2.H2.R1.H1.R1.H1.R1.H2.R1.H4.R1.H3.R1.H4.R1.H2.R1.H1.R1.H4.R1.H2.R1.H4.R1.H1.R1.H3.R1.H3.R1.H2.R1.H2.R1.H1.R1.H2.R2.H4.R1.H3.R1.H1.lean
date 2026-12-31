import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H3_R1

/-! Verify or split nine-block potential windows via pure-GMP checkFast. -/

open private C00NineProof_NinePotentialEnumerate.checkFast C00NineProof_NinePotentialEnumerate.allRawCores C00NineProof_NinePotentialEnumerate.checkWindow
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NinePotentialEnumerate (checkFast allRawCores checkWindow checkFast_implies_window checkFast_of_range)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_0 : checkFast 4 0 0 1 0 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_11 : checkFast 4 0 0 1 11 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_22 : checkFast 4 0 0 1 22 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_33 : checkFast 4 0 0 1 33 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_44 : checkFast 4 0 0 1 44 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_1_0 : checkFast 4 0 1 1 0 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_1_11 : checkFast 4 0 1 1 11 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_1_22 : checkFast 4 0 1 1 22 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_1_33 : checkFast 4 0 1 1 33 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_1_44 : checkFast 4 0 1 1 44 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_2_0 : checkFast 4 0 2 1 0 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_2_11 : checkFast 4 0 2 1 11 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_2_22 : checkFast 4 0 2 1 22 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_2_33 : checkFast 4 0 2 1 33 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_2_44 : checkFast 4 0 2 1 44 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_3_0 : checkFast 4 0 3 1 0 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_3_11 : checkFast 4 0 3 1 11 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_3_22 : checkFast 4 0 3 1 22 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_3_33 : checkFast 4 0 3 1 33 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_3_44 : checkFast 4 0 3 1 44 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_4_0 : checkFast 4 0 4 1 0 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_4_11 : checkFast 4 0 4 1 11 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_4_22 : checkFast 4 0 4 1 22 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_4_33 : checkFast 4 0 4 1 33 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_4_44 : checkFast 4 0 4 1 44 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_5_0 : checkFast 4 0 5 1 0 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_5_11 : checkFast 4 0 5 1 11 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_5_22 : checkFast 4 0 5 1 22 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_5_33 : checkFast 4 0 5 1 33 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_5_44 : checkFast 4 0 5 1 44 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_6_0 : checkFast 4 0 6 1 0 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_6_11 : checkFast 4 0 6 1 11 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_6_22 : checkFast 4 0 6 1 22 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_6_33 : checkFast 4 0 6 1 33 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_6_44 : checkFast 4 0 6 1 44 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_7_0 : checkFast 4 0 7 1 0 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_7_11 : checkFast 4 0 7 1 11 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_7_22 : checkFast 4 0 7 1 22 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_7_33 : checkFast 4 0 7 1 33 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_7_44 : checkFast 4 0 7 1 44 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_8_0 : checkFast 4 0 8 1 0 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_8_11 : checkFast 4 0 8 1 11 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_8_22 : checkFast 4 0 8 1 22 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_8_33 : checkFast 4 0 8 1 33 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_8_44 : checkFast 4 0 8 1 44 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_9_0 : checkFast 4 0 9 1 0 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_9_11 : checkFast 4 0 9 1 11 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_9_22 : checkFast 4 0 9 1 22 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_9_33 : checkFast 4 0 9 1 33 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_9_44 : checkFast 4 0 9 1 44 11 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H3_R1.H1 := by
  intro b hb0 hb1 hbLen i hi55
  by_cases hb_0 : b = 0
  · subst hb_0
    by_cases ht_0 : i < 11
    · exact checkFast_of_range c_0_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_11 : i < 22
    · exact checkFast_of_range c_0_11 (by omega) (by omega) hbLen (by omega) ht_11 hi55
    by_cases ht_22 : i < 33
    · exact checkFast_of_range c_0_22 (by omega) (by omega) hbLen (by omega) ht_22 hi55
    by_cases ht_33 : i < 44
    · exact checkFast_of_range c_0_33 (by omega) (by omega) hbLen (by omega) ht_33 hi55
    exact checkFast_of_range c_0_44 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_1 : b = 1
  · subst hb_1
    by_cases ht_0 : i < 11
    · exact checkFast_of_range c_1_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_11 : i < 22
    · exact checkFast_of_range c_1_11 (by omega) (by omega) hbLen (by omega) ht_11 hi55
    by_cases ht_22 : i < 33
    · exact checkFast_of_range c_1_22 (by omega) (by omega) hbLen (by omega) ht_22 hi55
    by_cases ht_33 : i < 44
    · exact checkFast_of_range c_1_33 (by omega) (by omega) hbLen (by omega) ht_33 hi55
    exact checkFast_of_range c_1_44 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_2 : b = 2
  · subst hb_2
    by_cases ht_0 : i < 11
    · exact checkFast_of_range c_2_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_11 : i < 22
    · exact checkFast_of_range c_2_11 (by omega) (by omega) hbLen (by omega) ht_11 hi55
    by_cases ht_22 : i < 33
    · exact checkFast_of_range c_2_22 (by omega) (by omega) hbLen (by omega) ht_22 hi55
    by_cases ht_33 : i < 44
    · exact checkFast_of_range c_2_33 (by omega) (by omega) hbLen (by omega) ht_33 hi55
    exact checkFast_of_range c_2_44 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_3 : b = 3
  · subst hb_3
    by_cases ht_0 : i < 11
    · exact checkFast_of_range c_3_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_11 : i < 22
    · exact checkFast_of_range c_3_11 (by omega) (by omega) hbLen (by omega) ht_11 hi55
    by_cases ht_22 : i < 33
    · exact checkFast_of_range c_3_22 (by omega) (by omega) hbLen (by omega) ht_22 hi55
    by_cases ht_33 : i < 44
    · exact checkFast_of_range c_3_33 (by omega) (by omega) hbLen (by omega) ht_33 hi55
    exact checkFast_of_range c_3_44 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_4 : b = 4
  · subst hb_4
    by_cases ht_0 : i < 11
    · exact checkFast_of_range c_4_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_11 : i < 22
    · exact checkFast_of_range c_4_11 (by omega) (by omega) hbLen (by omega) ht_11 hi55
    by_cases ht_22 : i < 33
    · exact checkFast_of_range c_4_22 (by omega) (by omega) hbLen (by omega) ht_22 hi55
    by_cases ht_33 : i < 44
    · exact checkFast_of_range c_4_33 (by omega) (by omega) hbLen (by omega) ht_33 hi55
    exact checkFast_of_range c_4_44 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_5 : b = 5
  · subst hb_5
    by_cases ht_0 : i < 11
    · exact checkFast_of_range c_5_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_11 : i < 22
    · exact checkFast_of_range c_5_11 (by omega) (by omega) hbLen (by omega) ht_11 hi55
    by_cases ht_22 : i < 33
    · exact checkFast_of_range c_5_22 (by omega) (by omega) hbLen (by omega) ht_22 hi55
    by_cases ht_33 : i < 44
    · exact checkFast_of_range c_5_33 (by omega) (by omega) hbLen (by omega) ht_33 hi55
    exact checkFast_of_range c_5_44 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_6 : b = 6
  · subst hb_6
    by_cases ht_0 : i < 11
    · exact checkFast_of_range c_6_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_11 : i < 22
    · exact checkFast_of_range c_6_11 (by omega) (by omega) hbLen (by omega) ht_11 hi55
    by_cases ht_22 : i < 33
    · exact checkFast_of_range c_6_22 (by omega) (by omega) hbLen (by omega) ht_22 hi55
    by_cases ht_33 : i < 44
    · exact checkFast_of_range c_6_33 (by omega) (by omega) hbLen (by omega) ht_33 hi55
    exact checkFast_of_range c_6_44 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_7 : b = 7
  · subst hb_7
    by_cases ht_0 : i < 11
    · exact checkFast_of_range c_7_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_11 : i < 22
    · exact checkFast_of_range c_7_11 (by omega) (by omega) hbLen (by omega) ht_11 hi55
    by_cases ht_22 : i < 33
    · exact checkFast_of_range c_7_22 (by omega) (by omega) hbLen (by omega) ht_22 hi55
    by_cases ht_33 : i < 44
    · exact checkFast_of_range c_7_33 (by omega) (by omega) hbLen (by omega) ht_33 hi55
    exact checkFast_of_range c_7_44 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_8 : b = 8
  · subst hb_8
    by_cases ht_0 : i < 11
    · exact checkFast_of_range c_8_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_11 : i < 22
    · exact checkFast_of_range c_8_11 (by omega) (by omega) hbLen (by omega) ht_11 hi55
    by_cases ht_22 : i < 33
    · exact checkFast_of_range c_8_22 (by omega) (by omega) hbLen (by omega) ht_22 hi55
    by_cases ht_33 : i < 44
    · exact checkFast_of_range c_8_33 (by omega) (by omega) hbLen (by omega) ht_33 hi55
    exact checkFast_of_range c_8_44 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  have hb_9 : b = 9 := by omega
  subst hb_9
  by_cases ht_0 : i < 11
  · exact checkFast_of_range c_9_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
  by_cases ht_11 : i < 22
  · exact checkFast_of_range c_9_11 (by omega) (by omega) hbLen (by omega) ht_11 hi55
  by_cases ht_22 : i < 33
  · exact checkFast_of_range c_9_22 (by omega) (by omega) hbLen (by omega) ht_22 hi55
  by_cases ht_33 : i < 44
  · exact checkFast_of_range c_9_33 (by omega) (by omega) hbLen (by omega) ht_33 hi55
  exact checkFast_of_range c_9_44 (by omega) (by omega) hbLen (by omega) (by omega) hi55
