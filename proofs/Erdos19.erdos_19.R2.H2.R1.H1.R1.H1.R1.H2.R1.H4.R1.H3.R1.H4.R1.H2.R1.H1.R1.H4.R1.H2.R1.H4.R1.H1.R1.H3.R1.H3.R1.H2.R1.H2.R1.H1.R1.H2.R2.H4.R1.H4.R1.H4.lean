import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H4_R1

/-! Verify or split nine-block potential windows via pure-GMP checkFast. -/

open private C00NineProof_NinePotentialEnumerate.checkFast C00NineProof_NinePotentialEnumerate.allRawCores C00NineProof_NinePotentialEnumerate.checkWindow
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NinePotentialEnumerate (checkFast allRawCores checkWindow checkFast_implies_window checkFast_of_range)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_27_0 : checkFast 4 1 27 1 0 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_27_11 : checkFast 4 1 27 1 11 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_27_22 : checkFast 4 1 27 1 22 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_27_33 : checkFast 4 1 27 1 33 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_27_44 : checkFast 4 1 27 1 44 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_28_0 : checkFast 4 1 28 1 0 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_28_11 : checkFast 4 1 28 1 11 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_28_22 : checkFast 4 1 28 1 22 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_28_33 : checkFast 4 1 28 1 33 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_28_44 : checkFast 4 1 28 1 44 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_29_0 : checkFast 4 1 29 1 0 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_29_11 : checkFast 4 1 29 1 11 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_29_22 : checkFast 4 1 29 1 22 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_29_33 : checkFast 4 1 29 1 33 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_29_44 : checkFast 4 1 29 1 44 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_30_0 : checkFast 4 1 30 1 0 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_30_11 : checkFast 4 1 30 1 11 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_30_22 : checkFast 4 1 30 1 22 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_30_33 : checkFast 4 1 30 1 33 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_30_44 : checkFast 4 1 30 1 44 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_31_0 : checkFast 4 1 31 1 0 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_31_11 : checkFast 4 1 31 1 11 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_31_22 : checkFast 4 1 31 1 22 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_31_33 : checkFast 4 1 31 1 33 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_31_44 : checkFast 4 1 31 1 44 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_32_0 : checkFast 4 1 32 1 0 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_32_11 : checkFast 4 1 32 1 11 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_32_22 : checkFast 4 1 32 1 22 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_32_33 : checkFast 4 1 32 1 33 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_32_44 : checkFast 4 1 32 1 44 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_33_0 : checkFast 4 1 33 1 0 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_33_11 : checkFast 4 1 33 1 11 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_33_22 : checkFast 4 1 33 1 22 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_33_33 : checkFast 4 1 33 1 33 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_33_44 : checkFast 4 1 33 1 44 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_34_0 : checkFast 4 1 34 1 0 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_34_11 : checkFast 4 1 34 1 11 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_34_22 : checkFast 4 1 34 1 22 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_34_33 : checkFast 4 1 34 1 33 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_34_44 : checkFast 4 1 34 1 44 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_35_0 : checkFast 4 1 35 1 0 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_35_11 : checkFast 4 1 35 1 11 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_35_22 : checkFast 4 1 35 1 22 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_35_33 : checkFast 4 1 35 1 33 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_35_44 : checkFast 4 1 35 1 44 11 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H4_R1.H4 := by
  intro b hb0 hb1 hbLen i hi55
  by_cases hb_27 : b = 27
  · subst hb_27
    by_cases ht_0 : i < 11
    · exact checkFast_of_range c_27_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_11 : i < 22
    · exact checkFast_of_range c_27_11 (by omega) (by omega) hbLen (by omega) ht_11 hi55
    by_cases ht_22 : i < 33
    · exact checkFast_of_range c_27_22 (by omega) (by omega) hbLen (by omega) ht_22 hi55
    by_cases ht_33 : i < 44
    · exact checkFast_of_range c_27_33 (by omega) (by omega) hbLen (by omega) ht_33 hi55
    exact checkFast_of_range c_27_44 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_28 : b = 28
  · subst hb_28
    by_cases ht_0 : i < 11
    · exact checkFast_of_range c_28_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_11 : i < 22
    · exact checkFast_of_range c_28_11 (by omega) (by omega) hbLen (by omega) ht_11 hi55
    by_cases ht_22 : i < 33
    · exact checkFast_of_range c_28_22 (by omega) (by omega) hbLen (by omega) ht_22 hi55
    by_cases ht_33 : i < 44
    · exact checkFast_of_range c_28_33 (by omega) (by omega) hbLen (by omega) ht_33 hi55
    exact checkFast_of_range c_28_44 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_29 : b = 29
  · subst hb_29
    by_cases ht_0 : i < 11
    · exact checkFast_of_range c_29_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_11 : i < 22
    · exact checkFast_of_range c_29_11 (by omega) (by omega) hbLen (by omega) ht_11 hi55
    by_cases ht_22 : i < 33
    · exact checkFast_of_range c_29_22 (by omega) (by omega) hbLen (by omega) ht_22 hi55
    by_cases ht_33 : i < 44
    · exact checkFast_of_range c_29_33 (by omega) (by omega) hbLen (by omega) ht_33 hi55
    exact checkFast_of_range c_29_44 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_30 : b = 30
  · subst hb_30
    by_cases ht_0 : i < 11
    · exact checkFast_of_range c_30_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_11 : i < 22
    · exact checkFast_of_range c_30_11 (by omega) (by omega) hbLen (by omega) ht_11 hi55
    by_cases ht_22 : i < 33
    · exact checkFast_of_range c_30_22 (by omega) (by omega) hbLen (by omega) ht_22 hi55
    by_cases ht_33 : i < 44
    · exact checkFast_of_range c_30_33 (by omega) (by omega) hbLen (by omega) ht_33 hi55
    exact checkFast_of_range c_30_44 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_31 : b = 31
  · subst hb_31
    by_cases ht_0 : i < 11
    · exact checkFast_of_range c_31_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_11 : i < 22
    · exact checkFast_of_range c_31_11 (by omega) (by omega) hbLen (by omega) ht_11 hi55
    by_cases ht_22 : i < 33
    · exact checkFast_of_range c_31_22 (by omega) (by omega) hbLen (by omega) ht_22 hi55
    by_cases ht_33 : i < 44
    · exact checkFast_of_range c_31_33 (by omega) (by omega) hbLen (by omega) ht_33 hi55
    exact checkFast_of_range c_31_44 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_32 : b = 32
  · subst hb_32
    by_cases ht_0 : i < 11
    · exact checkFast_of_range c_32_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_11 : i < 22
    · exact checkFast_of_range c_32_11 (by omega) (by omega) hbLen (by omega) ht_11 hi55
    by_cases ht_22 : i < 33
    · exact checkFast_of_range c_32_22 (by omega) (by omega) hbLen (by omega) ht_22 hi55
    by_cases ht_33 : i < 44
    · exact checkFast_of_range c_32_33 (by omega) (by omega) hbLen (by omega) ht_33 hi55
    exact checkFast_of_range c_32_44 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_33 : b = 33
  · subst hb_33
    by_cases ht_0 : i < 11
    · exact checkFast_of_range c_33_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_11 : i < 22
    · exact checkFast_of_range c_33_11 (by omega) (by omega) hbLen (by omega) ht_11 hi55
    by_cases ht_22 : i < 33
    · exact checkFast_of_range c_33_22 (by omega) (by omega) hbLen (by omega) ht_22 hi55
    by_cases ht_33 : i < 44
    · exact checkFast_of_range c_33_33 (by omega) (by omega) hbLen (by omega) ht_33 hi55
    exact checkFast_of_range c_33_44 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_34 : b = 34
  · subst hb_34
    by_cases ht_0 : i < 11
    · exact checkFast_of_range c_34_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_11 : i < 22
    · exact checkFast_of_range c_34_11 (by omega) (by omega) hbLen (by omega) ht_11 hi55
    by_cases ht_22 : i < 33
    · exact checkFast_of_range c_34_22 (by omega) (by omega) hbLen (by omega) ht_22 hi55
    by_cases ht_33 : i < 44
    · exact checkFast_of_range c_34_33 (by omega) (by omega) hbLen (by omega) ht_33 hi55
    exact checkFast_of_range c_34_44 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  have hb_35 : b = 35 := by omega
  subst hb_35
  by_cases ht_0 : i < 11
  · exact checkFast_of_range c_35_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
  by_cases ht_11 : i < 22
  · exact checkFast_of_range c_35_11 (by omega) (by omega) hbLen (by omega) ht_11 hi55
  by_cases ht_22 : i < 33
  · exact checkFast_of_range c_35_22 (by omega) (by omega) hbLen (by omega) ht_22 hi55
  by_cases ht_33 : i < 44
  · exact checkFast_of_range c_35_33 (by omega) (by omega) hbLen (by omega) ht_33 hi55
  exact checkFast_of_range c_35_44 (by omega) (by omega) hbLen (by omega) (by omega) hi55
