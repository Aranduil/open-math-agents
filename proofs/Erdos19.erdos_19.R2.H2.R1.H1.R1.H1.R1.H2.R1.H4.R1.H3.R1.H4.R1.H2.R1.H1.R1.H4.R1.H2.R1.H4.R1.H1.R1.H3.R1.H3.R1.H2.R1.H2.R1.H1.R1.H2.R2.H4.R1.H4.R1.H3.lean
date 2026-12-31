import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H4_R1

/-! Verify or split nine-block potential windows via pure-GMP checkFast. -/

open private C00NineProof_NinePotentialEnumerate.checkFast C00NineProof_NinePotentialEnumerate.allRawCores C00NineProof_NinePotentialEnumerate.checkWindow
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NinePotentialEnumerate (checkFast allRawCores checkWindow checkFast_implies_window checkFast_of_range)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_18_0 : checkFast 4 1 18 1 0 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_18_11 : checkFast 4 1 18 1 11 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_18_22 : checkFast 4 1 18 1 22 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_18_33 : checkFast 4 1 18 1 33 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_18_44 : checkFast 4 1 18 1 44 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_19_0 : checkFast 4 1 19 1 0 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_19_11 : checkFast 4 1 19 1 11 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_19_22 : checkFast 4 1 19 1 22 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_19_33 : checkFast 4 1 19 1 33 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_19_44 : checkFast 4 1 19 1 44 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_20_0 : checkFast 4 1 20 1 0 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_20_11 : checkFast 4 1 20 1 11 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_20_22 : checkFast 4 1 20 1 22 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_20_33 : checkFast 4 1 20 1 33 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_20_44 : checkFast 4 1 20 1 44 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_21_0 : checkFast 4 1 21 1 0 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_21_11 : checkFast 4 1 21 1 11 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_21_22 : checkFast 4 1 21 1 22 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_21_33 : checkFast 4 1 21 1 33 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_21_44 : checkFast 4 1 21 1 44 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_22_0 : checkFast 4 1 22 1 0 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_22_11 : checkFast 4 1 22 1 11 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_22_22 : checkFast 4 1 22 1 22 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_22_33 : checkFast 4 1 22 1 33 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_22_44 : checkFast 4 1 22 1 44 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_23_0 : checkFast 4 1 23 1 0 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_23_11 : checkFast 4 1 23 1 11 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_23_22 : checkFast 4 1 23 1 22 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_23_33 : checkFast 4 1 23 1 33 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_23_44 : checkFast 4 1 23 1 44 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_24_0 : checkFast 4 1 24 1 0 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_24_11 : checkFast 4 1 24 1 11 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_24_22 : checkFast 4 1 24 1 22 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_24_33 : checkFast 4 1 24 1 33 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_24_44 : checkFast 4 1 24 1 44 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_25_0 : checkFast 4 1 25 1 0 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_25_11 : checkFast 4 1 25 1 11 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_25_22 : checkFast 4 1 25 1 22 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_25_33 : checkFast 4 1 25 1 33 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_25_44 : checkFast 4 1 25 1 44 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_26_0 : checkFast 4 1 26 1 0 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_26_11 : checkFast 4 1 26 1 11 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_26_22 : checkFast 4 1 26 1 22 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_26_33 : checkFast 4 1 26 1 33 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_26_44 : checkFast 4 1 26 1 44 11 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H4_R1.H3 := by
  intro b hb0 hb1 hbLen i hi55
  by_cases hb_18 : b = 18
  · subst hb_18
    by_cases ht_0 : i < 11
    · exact checkFast_of_range c_18_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_11 : i < 22
    · exact checkFast_of_range c_18_11 (by omega) (by omega) hbLen (by omega) ht_11 hi55
    by_cases ht_22 : i < 33
    · exact checkFast_of_range c_18_22 (by omega) (by omega) hbLen (by omega) ht_22 hi55
    by_cases ht_33 : i < 44
    · exact checkFast_of_range c_18_33 (by omega) (by omega) hbLen (by omega) ht_33 hi55
    exact checkFast_of_range c_18_44 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_19 : b = 19
  · subst hb_19
    by_cases ht_0 : i < 11
    · exact checkFast_of_range c_19_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_11 : i < 22
    · exact checkFast_of_range c_19_11 (by omega) (by omega) hbLen (by omega) ht_11 hi55
    by_cases ht_22 : i < 33
    · exact checkFast_of_range c_19_22 (by omega) (by omega) hbLen (by omega) ht_22 hi55
    by_cases ht_33 : i < 44
    · exact checkFast_of_range c_19_33 (by omega) (by omega) hbLen (by omega) ht_33 hi55
    exact checkFast_of_range c_19_44 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_20 : b = 20
  · subst hb_20
    by_cases ht_0 : i < 11
    · exact checkFast_of_range c_20_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_11 : i < 22
    · exact checkFast_of_range c_20_11 (by omega) (by omega) hbLen (by omega) ht_11 hi55
    by_cases ht_22 : i < 33
    · exact checkFast_of_range c_20_22 (by omega) (by omega) hbLen (by omega) ht_22 hi55
    by_cases ht_33 : i < 44
    · exact checkFast_of_range c_20_33 (by omega) (by omega) hbLen (by omega) ht_33 hi55
    exact checkFast_of_range c_20_44 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_21 : b = 21
  · subst hb_21
    by_cases ht_0 : i < 11
    · exact checkFast_of_range c_21_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_11 : i < 22
    · exact checkFast_of_range c_21_11 (by omega) (by omega) hbLen (by omega) ht_11 hi55
    by_cases ht_22 : i < 33
    · exact checkFast_of_range c_21_22 (by omega) (by omega) hbLen (by omega) ht_22 hi55
    by_cases ht_33 : i < 44
    · exact checkFast_of_range c_21_33 (by omega) (by omega) hbLen (by omega) ht_33 hi55
    exact checkFast_of_range c_21_44 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_22 : b = 22
  · subst hb_22
    by_cases ht_0 : i < 11
    · exact checkFast_of_range c_22_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_11 : i < 22
    · exact checkFast_of_range c_22_11 (by omega) (by omega) hbLen (by omega) ht_11 hi55
    by_cases ht_22 : i < 33
    · exact checkFast_of_range c_22_22 (by omega) (by omega) hbLen (by omega) ht_22 hi55
    by_cases ht_33 : i < 44
    · exact checkFast_of_range c_22_33 (by omega) (by omega) hbLen (by omega) ht_33 hi55
    exact checkFast_of_range c_22_44 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_23 : b = 23
  · subst hb_23
    by_cases ht_0 : i < 11
    · exact checkFast_of_range c_23_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_11 : i < 22
    · exact checkFast_of_range c_23_11 (by omega) (by omega) hbLen (by omega) ht_11 hi55
    by_cases ht_22 : i < 33
    · exact checkFast_of_range c_23_22 (by omega) (by omega) hbLen (by omega) ht_22 hi55
    by_cases ht_33 : i < 44
    · exact checkFast_of_range c_23_33 (by omega) (by omega) hbLen (by omega) ht_33 hi55
    exact checkFast_of_range c_23_44 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_24 : b = 24
  · subst hb_24
    by_cases ht_0 : i < 11
    · exact checkFast_of_range c_24_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_11 : i < 22
    · exact checkFast_of_range c_24_11 (by omega) (by omega) hbLen (by omega) ht_11 hi55
    by_cases ht_22 : i < 33
    · exact checkFast_of_range c_24_22 (by omega) (by omega) hbLen (by omega) ht_22 hi55
    by_cases ht_33 : i < 44
    · exact checkFast_of_range c_24_33 (by omega) (by omega) hbLen (by omega) ht_33 hi55
    exact checkFast_of_range c_24_44 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_25 : b = 25
  · subst hb_25
    by_cases ht_0 : i < 11
    · exact checkFast_of_range c_25_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_11 : i < 22
    · exact checkFast_of_range c_25_11 (by omega) (by omega) hbLen (by omega) ht_11 hi55
    by_cases ht_22 : i < 33
    · exact checkFast_of_range c_25_22 (by omega) (by omega) hbLen (by omega) ht_22 hi55
    by_cases ht_33 : i < 44
    · exact checkFast_of_range c_25_33 (by omega) (by omega) hbLen (by omega) ht_33 hi55
    exact checkFast_of_range c_25_44 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  have hb_26 : b = 26 := by omega
  subst hb_26
  by_cases ht_0 : i < 11
  · exact checkFast_of_range c_26_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
  by_cases ht_11 : i < 22
  · exact checkFast_of_range c_26_11 (by omega) (by omega) hbLen (by omega) ht_11 hi55
  by_cases ht_22 : i < 33
  · exact checkFast_of_range c_26_22 (by omega) (by omega) hbLen (by omega) ht_22 hi55
  by_cases ht_33 : i < 44
  · exact checkFast_of_range c_26_33 (by omega) (by omega) hbLen (by omega) ht_33 hi55
  exact checkFast_of_range c_26_44 (by omega) (by omega) hbLen (by omega) (by omega) hi55
