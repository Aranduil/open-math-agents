import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1

/-! Verify or split nine-block potential windows via pure-GMP checkFast. -/

open private C00NineProof_NinePotentialEnumerate.checkFast C00NineProof_NinePotentialEnumerate.allRawCores C00NineProof_NinePotentialEnumerate.checkWindow
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NinePotentialEnumerate (checkFast allRawCores checkWindow checkFast_implies_window checkFast_of_range)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_7_0 : checkFast 3 1 7 1 0 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_7_5 : checkFast 3 1 7 1 5 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_7_10 : checkFast 3 1 7 1 10 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_7_15 : checkFast 3 1 7 1 15 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_7_20 : checkFast 3 1 7 1 20 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_7_25 : checkFast 3 1 7 1 25 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_7_30 : checkFast 3 1 7 1 30 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_7_35 : checkFast 3 1 7 1 35 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_7_40 : checkFast 3 1 7 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_7_45 : checkFast 3 1 7 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_7_50 : checkFast 3 1 7 1 50 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_8_0 : checkFast 3 1 8 1 0 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_8_5 : checkFast 3 1 8 1 5 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_8_10 : checkFast 3 1 8 1 10 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_8_15 : checkFast 3 1 8 1 15 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_8_20 : checkFast 3 1 8 1 20 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_8_25 : checkFast 3 1 8 1 25 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_8_30 : checkFast 3 1 8 1 30 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_8_35 : checkFast 3 1 8 1 35 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_8_40 : checkFast 3 1 8 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_8_45 : checkFast 3 1 8 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_8_50 : checkFast 3 1 8 1 50 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_9_0 : checkFast 3 1 9 1 0 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_9_5 : checkFast 3 1 9 1 5 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_9_10 : checkFast 3 1 9 1 10 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_9_15 : checkFast 3 1 9 1 15 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_9_20 : checkFast 3 1 9 1 20 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_9_25 : checkFast 3 1 9 1 25 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_9_30 : checkFast 3 1 9 1 30 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_9_35 : checkFast 3 1 9 1 35 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_9_40 : checkFast 3 1 9 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_9_45 : checkFast 3 1 9 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_9_50 : checkFast 3 1 9 1 50 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_10_0 : checkFast 3 1 10 1 0 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_10_5 : checkFast 3 1 10 1 5 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_10_10 : checkFast 3 1 10 1 10 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_10_15 : checkFast 3 1 10 1 15 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_10_20 : checkFast 3 1 10 1 20 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_10_25 : checkFast 3 1 10 1 25 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_10_30 : checkFast 3 1 10 1 30 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_10_35 : checkFast 3 1 10 1 35 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_10_40 : checkFast 3 1 10 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_10_45 : checkFast 3 1 10 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_10_50 : checkFast 3 1 10 1 50 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_11_0 : checkFast 3 1 11 1 0 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_11_5 : checkFast 3 1 11 1 5 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_11_10 : checkFast 3 1 11 1 10 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_11_15 : checkFast 3 1 11 1 15 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_11_20 : checkFast 3 1 11 1 20 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_11_25 : checkFast 3 1 11 1 25 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_11_30 : checkFast 3 1 11 1 30 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_11_35 : checkFast 3 1 11 1 35 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_11_40 : checkFast 3 1 11 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_11_45 : checkFast 3 1 11 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_11_50 : checkFast 3 1 11 1 50 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_12_0 : checkFast 3 1 12 1 0 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_12_5 : checkFast 3 1 12 1 5 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_12_10 : checkFast 3 1 12 1 10 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_12_15 : checkFast 3 1 12 1 15 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_12_20 : checkFast 3 1 12 1 20 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_12_25 : checkFast 3 1 12 1 25 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_12_30 : checkFast 3 1 12 1 30 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_12_35 : checkFast 3 1 12 1 35 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_12_40 : checkFast 3 1 12 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_12_45 : checkFast 3 1 12 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_12_50 : checkFast 3 1 12 1 50 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_13_0 : checkFast 3 1 13 1 0 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_13_5 : checkFast 3 1 13 1 5 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_13_10 : checkFast 3 1 13 1 10 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_13_15 : checkFast 3 1 13 1 15 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_13_20 : checkFast 3 1 13 1 20 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_13_25 : checkFast 3 1 13 1 25 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_13_30 : checkFast 3 1 13 1 30 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_13_35 : checkFast 3 1 13 1 35 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_13_40 : checkFast 3 1 13 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_13_45 : checkFast 3 1 13 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_13_50 : checkFast 3 1 13 1 50 5 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1.H2 := by
  intro b hb0 hb1 hbLen i hi55
  by_cases hb_7 : b = 7
  · subst hb_7
    by_cases ht_0 : i < 5
    · exact checkFast_of_range c_7_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_5 : i < 10
    · exact checkFast_of_range c_7_5 (by omega) (by omega) hbLen (by omega) ht_5 hi55
    by_cases ht_10 : i < 15
    · exact checkFast_of_range c_7_10 (by omega) (by omega) hbLen (by omega) ht_10 hi55
    by_cases ht_15 : i < 20
    · exact checkFast_of_range c_7_15 (by omega) (by omega) hbLen (by omega) ht_15 hi55
    by_cases ht_20 : i < 25
    · exact checkFast_of_range c_7_20 (by omega) (by omega) hbLen (by omega) ht_20 hi55
    by_cases ht_25 : i < 30
    · exact checkFast_of_range c_7_25 (by omega) (by omega) hbLen (by omega) ht_25 hi55
    by_cases ht_30 : i < 35
    · exact checkFast_of_range c_7_30 (by omega) (by omega) hbLen (by omega) ht_30 hi55
    by_cases ht_35 : i < 40
    · exact checkFast_of_range c_7_35 (by omega) (by omega) hbLen (by omega) ht_35 hi55
    by_cases ht_40 : i < 45
    · exact checkFast_of_range c_7_40 (by omega) (by omega) hbLen (by omega) ht_40 hi55
    by_cases ht_45 : i < 50
    · exact checkFast_of_range c_7_45 (by omega) (by omega) hbLen (by omega) ht_45 hi55
    exact checkFast_of_range c_7_50 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_8 : b = 8
  · subst hb_8
    by_cases ht_0 : i < 5
    · exact checkFast_of_range c_8_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_5 : i < 10
    · exact checkFast_of_range c_8_5 (by omega) (by omega) hbLen (by omega) ht_5 hi55
    by_cases ht_10 : i < 15
    · exact checkFast_of_range c_8_10 (by omega) (by omega) hbLen (by omega) ht_10 hi55
    by_cases ht_15 : i < 20
    · exact checkFast_of_range c_8_15 (by omega) (by omega) hbLen (by omega) ht_15 hi55
    by_cases ht_20 : i < 25
    · exact checkFast_of_range c_8_20 (by omega) (by omega) hbLen (by omega) ht_20 hi55
    by_cases ht_25 : i < 30
    · exact checkFast_of_range c_8_25 (by omega) (by omega) hbLen (by omega) ht_25 hi55
    by_cases ht_30 : i < 35
    · exact checkFast_of_range c_8_30 (by omega) (by omega) hbLen (by omega) ht_30 hi55
    by_cases ht_35 : i < 40
    · exact checkFast_of_range c_8_35 (by omega) (by omega) hbLen (by omega) ht_35 hi55
    by_cases ht_40 : i < 45
    · exact checkFast_of_range c_8_40 (by omega) (by omega) hbLen (by omega) ht_40 hi55
    by_cases ht_45 : i < 50
    · exact checkFast_of_range c_8_45 (by omega) (by omega) hbLen (by omega) ht_45 hi55
    exact checkFast_of_range c_8_50 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_9 : b = 9
  · subst hb_9
    by_cases ht_0 : i < 5
    · exact checkFast_of_range c_9_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_5 : i < 10
    · exact checkFast_of_range c_9_5 (by omega) (by omega) hbLen (by omega) ht_5 hi55
    by_cases ht_10 : i < 15
    · exact checkFast_of_range c_9_10 (by omega) (by omega) hbLen (by omega) ht_10 hi55
    by_cases ht_15 : i < 20
    · exact checkFast_of_range c_9_15 (by omega) (by omega) hbLen (by omega) ht_15 hi55
    by_cases ht_20 : i < 25
    · exact checkFast_of_range c_9_20 (by omega) (by omega) hbLen (by omega) ht_20 hi55
    by_cases ht_25 : i < 30
    · exact checkFast_of_range c_9_25 (by omega) (by omega) hbLen (by omega) ht_25 hi55
    by_cases ht_30 : i < 35
    · exact checkFast_of_range c_9_30 (by omega) (by omega) hbLen (by omega) ht_30 hi55
    by_cases ht_35 : i < 40
    · exact checkFast_of_range c_9_35 (by omega) (by omega) hbLen (by omega) ht_35 hi55
    by_cases ht_40 : i < 45
    · exact checkFast_of_range c_9_40 (by omega) (by omega) hbLen (by omega) ht_40 hi55
    by_cases ht_45 : i < 50
    · exact checkFast_of_range c_9_45 (by omega) (by omega) hbLen (by omega) ht_45 hi55
    exact checkFast_of_range c_9_50 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_10 : b = 10
  · subst hb_10
    by_cases ht_0 : i < 5
    · exact checkFast_of_range c_10_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_5 : i < 10
    · exact checkFast_of_range c_10_5 (by omega) (by omega) hbLen (by omega) ht_5 hi55
    by_cases ht_10 : i < 15
    · exact checkFast_of_range c_10_10 (by omega) (by omega) hbLen (by omega) ht_10 hi55
    by_cases ht_15 : i < 20
    · exact checkFast_of_range c_10_15 (by omega) (by omega) hbLen (by omega) ht_15 hi55
    by_cases ht_20 : i < 25
    · exact checkFast_of_range c_10_20 (by omega) (by omega) hbLen (by omega) ht_20 hi55
    by_cases ht_25 : i < 30
    · exact checkFast_of_range c_10_25 (by omega) (by omega) hbLen (by omega) ht_25 hi55
    by_cases ht_30 : i < 35
    · exact checkFast_of_range c_10_30 (by omega) (by omega) hbLen (by omega) ht_30 hi55
    by_cases ht_35 : i < 40
    · exact checkFast_of_range c_10_35 (by omega) (by omega) hbLen (by omega) ht_35 hi55
    by_cases ht_40 : i < 45
    · exact checkFast_of_range c_10_40 (by omega) (by omega) hbLen (by omega) ht_40 hi55
    by_cases ht_45 : i < 50
    · exact checkFast_of_range c_10_45 (by omega) (by omega) hbLen (by omega) ht_45 hi55
    exact checkFast_of_range c_10_50 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_11 : b = 11
  · subst hb_11
    by_cases ht_0 : i < 5
    · exact checkFast_of_range c_11_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_5 : i < 10
    · exact checkFast_of_range c_11_5 (by omega) (by omega) hbLen (by omega) ht_5 hi55
    by_cases ht_10 : i < 15
    · exact checkFast_of_range c_11_10 (by omega) (by omega) hbLen (by omega) ht_10 hi55
    by_cases ht_15 : i < 20
    · exact checkFast_of_range c_11_15 (by omega) (by omega) hbLen (by omega) ht_15 hi55
    by_cases ht_20 : i < 25
    · exact checkFast_of_range c_11_20 (by omega) (by omega) hbLen (by omega) ht_20 hi55
    by_cases ht_25 : i < 30
    · exact checkFast_of_range c_11_25 (by omega) (by omega) hbLen (by omega) ht_25 hi55
    by_cases ht_30 : i < 35
    · exact checkFast_of_range c_11_30 (by omega) (by omega) hbLen (by omega) ht_30 hi55
    by_cases ht_35 : i < 40
    · exact checkFast_of_range c_11_35 (by omega) (by omega) hbLen (by omega) ht_35 hi55
    by_cases ht_40 : i < 45
    · exact checkFast_of_range c_11_40 (by omega) (by omega) hbLen (by omega) ht_40 hi55
    by_cases ht_45 : i < 50
    · exact checkFast_of_range c_11_45 (by omega) (by omega) hbLen (by omega) ht_45 hi55
    exact checkFast_of_range c_11_50 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_12 : b = 12
  · subst hb_12
    by_cases ht_0 : i < 5
    · exact checkFast_of_range c_12_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_5 : i < 10
    · exact checkFast_of_range c_12_5 (by omega) (by omega) hbLen (by omega) ht_5 hi55
    by_cases ht_10 : i < 15
    · exact checkFast_of_range c_12_10 (by omega) (by omega) hbLen (by omega) ht_10 hi55
    by_cases ht_15 : i < 20
    · exact checkFast_of_range c_12_15 (by omega) (by omega) hbLen (by omega) ht_15 hi55
    by_cases ht_20 : i < 25
    · exact checkFast_of_range c_12_20 (by omega) (by omega) hbLen (by omega) ht_20 hi55
    by_cases ht_25 : i < 30
    · exact checkFast_of_range c_12_25 (by omega) (by omega) hbLen (by omega) ht_25 hi55
    by_cases ht_30 : i < 35
    · exact checkFast_of_range c_12_30 (by omega) (by omega) hbLen (by omega) ht_30 hi55
    by_cases ht_35 : i < 40
    · exact checkFast_of_range c_12_35 (by omega) (by omega) hbLen (by omega) ht_35 hi55
    by_cases ht_40 : i < 45
    · exact checkFast_of_range c_12_40 (by omega) (by omega) hbLen (by omega) ht_40 hi55
    by_cases ht_45 : i < 50
    · exact checkFast_of_range c_12_45 (by omega) (by omega) hbLen (by omega) ht_45 hi55
    exact checkFast_of_range c_12_50 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  have hb_13 : b = 13 := by omega
  subst hb_13
  by_cases ht_0 : i < 5
  · exact checkFast_of_range c_13_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
  by_cases ht_5 : i < 10
  · exact checkFast_of_range c_13_5 (by omega) (by omega) hbLen (by omega) ht_5 hi55
  by_cases ht_10 : i < 15
  · exact checkFast_of_range c_13_10 (by omega) (by omega) hbLen (by omega) ht_10 hi55
  by_cases ht_15 : i < 20
  · exact checkFast_of_range c_13_15 (by omega) (by omega) hbLen (by omega) ht_15 hi55
  by_cases ht_20 : i < 25
  · exact checkFast_of_range c_13_20 (by omega) (by omega) hbLen (by omega) ht_20 hi55
  by_cases ht_25 : i < 30
  · exact checkFast_of_range c_13_25 (by omega) (by omega) hbLen (by omega) ht_25 hi55
  by_cases ht_30 : i < 35
  · exact checkFast_of_range c_13_30 (by omega) (by omega) hbLen (by omega) ht_30 hi55
  by_cases ht_35 : i < 40
  · exact checkFast_of_range c_13_35 (by omega) (by omega) hbLen (by omega) ht_35 hi55
  by_cases ht_40 : i < 45
  · exact checkFast_of_range c_13_40 (by omega) (by omega) hbLen (by omega) ht_40 hi55
  by_cases ht_45 : i < 50
  · exact checkFast_of_range c_13_45 (by omega) (by omega) hbLen (by omega) ht_45 hi55
  exact checkFast_of_range c_13_50 (by omega) (by omega) hbLen (by omega) (by omega) hi55
