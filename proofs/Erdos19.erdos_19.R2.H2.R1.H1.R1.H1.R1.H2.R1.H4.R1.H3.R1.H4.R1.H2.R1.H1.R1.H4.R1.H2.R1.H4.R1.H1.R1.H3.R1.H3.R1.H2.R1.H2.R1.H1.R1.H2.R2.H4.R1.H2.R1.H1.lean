import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1

/-! Verify or split nine-block potential windows via pure-GMP checkFast. -/

open private C00NineProof_NinePotentialEnumerate.checkFast C00NineProof_NinePotentialEnumerate.allRawCores C00NineProof_NinePotentialEnumerate.checkWindow
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NinePotentialEnumerate (checkFast allRawCores checkWindow checkFast_implies_window checkFast_of_range)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_0 : checkFast 3 1 0 1 0 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_5 : checkFast 3 1 0 1 5 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_10 : checkFast 3 1 0 1 10 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_15 : checkFast 3 1 0 1 15 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_20 : checkFast 3 1 0 1 20 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_25 : checkFast 3 1 0 1 25 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_30 : checkFast 3 1 0 1 30 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_35 : checkFast 3 1 0 1 35 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_40 : checkFast 3 1 0 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_45 : checkFast 3 1 0 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_50 : checkFast 3 1 0 1 50 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_1_0 : checkFast 3 1 1 1 0 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_1_5 : checkFast 3 1 1 1 5 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_1_10 : checkFast 3 1 1 1 10 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_1_15 : checkFast 3 1 1 1 15 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_1_20 : checkFast 3 1 1 1 20 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_1_25 : checkFast 3 1 1 1 25 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_1_30 : checkFast 3 1 1 1 30 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_1_35 : checkFast 3 1 1 1 35 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_1_40 : checkFast 3 1 1 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_1_45 : checkFast 3 1 1 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_1_50 : checkFast 3 1 1 1 50 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_2_0 : checkFast 3 1 2 1 0 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_2_5 : checkFast 3 1 2 1 5 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_2_10 : checkFast 3 1 2 1 10 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_2_15 : checkFast 3 1 2 1 15 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_2_20 : checkFast 3 1 2 1 20 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_2_25 : checkFast 3 1 2 1 25 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_2_30 : checkFast 3 1 2 1 30 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_2_35 : checkFast 3 1 2 1 35 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_2_40 : checkFast 3 1 2 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_2_45 : checkFast 3 1 2 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_2_50 : checkFast 3 1 2 1 50 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_3_0 : checkFast 3 1 3 1 0 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_3_5 : checkFast 3 1 3 1 5 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_3_10 : checkFast 3 1 3 1 10 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_3_15 : checkFast 3 1 3 1 15 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_3_20 : checkFast 3 1 3 1 20 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_3_25 : checkFast 3 1 3 1 25 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_3_30 : checkFast 3 1 3 1 30 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_3_35 : checkFast 3 1 3 1 35 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_3_40 : checkFast 3 1 3 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_3_45 : checkFast 3 1 3 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_3_50 : checkFast 3 1 3 1 50 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_4_0 : checkFast 3 1 4 1 0 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_4_5 : checkFast 3 1 4 1 5 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_4_10 : checkFast 3 1 4 1 10 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_4_15 : checkFast 3 1 4 1 15 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_4_20 : checkFast 3 1 4 1 20 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_4_25 : checkFast 3 1 4 1 25 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_4_30 : checkFast 3 1 4 1 30 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_4_35 : checkFast 3 1 4 1 35 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_4_40 : checkFast 3 1 4 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_4_45 : checkFast 3 1 4 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_4_50 : checkFast 3 1 4 1 50 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_5_0 : checkFast 3 1 5 1 0 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_5_5 : checkFast 3 1 5 1 5 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_5_10 : checkFast 3 1 5 1 10 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_5_15 : checkFast 3 1 5 1 15 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_5_20 : checkFast 3 1 5 1 20 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_5_25 : checkFast 3 1 5 1 25 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_5_30 : checkFast 3 1 5 1 30 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_5_35 : checkFast 3 1 5 1 35 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_5_40 : checkFast 3 1 5 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_5_45 : checkFast 3 1 5 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_5_50 : checkFast 3 1 5 1 50 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_6_0 : checkFast 3 1 6 1 0 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_6_5 : checkFast 3 1 6 1 5 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_6_10 : checkFast 3 1 6 1 10 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_6_15 : checkFast 3 1 6 1 15 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_6_20 : checkFast 3 1 6 1 20 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_6_25 : checkFast 3 1 6 1 25 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_6_30 : checkFast 3 1 6 1 30 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_6_35 : checkFast 3 1 6 1 35 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_6_40 : checkFast 3 1 6 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_6_45 : checkFast 3 1 6 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_6_50 : checkFast 3 1 6 1 50 5 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1.H1 := by
  intro b hb0 hb1 hbLen i hi55
  by_cases hb_0 : b = 0
  · subst hb_0
    by_cases ht_0 : i < 5
    · exact checkFast_of_range c_0_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_5 : i < 10
    · exact checkFast_of_range c_0_5 (by omega) (by omega) hbLen (by omega) ht_5 hi55
    by_cases ht_10 : i < 15
    · exact checkFast_of_range c_0_10 (by omega) (by omega) hbLen (by omega) ht_10 hi55
    by_cases ht_15 : i < 20
    · exact checkFast_of_range c_0_15 (by omega) (by omega) hbLen (by omega) ht_15 hi55
    by_cases ht_20 : i < 25
    · exact checkFast_of_range c_0_20 (by omega) (by omega) hbLen (by omega) ht_20 hi55
    by_cases ht_25 : i < 30
    · exact checkFast_of_range c_0_25 (by omega) (by omega) hbLen (by omega) ht_25 hi55
    by_cases ht_30 : i < 35
    · exact checkFast_of_range c_0_30 (by omega) (by omega) hbLen (by omega) ht_30 hi55
    by_cases ht_35 : i < 40
    · exact checkFast_of_range c_0_35 (by omega) (by omega) hbLen (by omega) ht_35 hi55
    by_cases ht_40 : i < 45
    · exact checkFast_of_range c_0_40 (by omega) (by omega) hbLen (by omega) ht_40 hi55
    by_cases ht_45 : i < 50
    · exact checkFast_of_range c_0_45 (by omega) (by omega) hbLen (by omega) ht_45 hi55
    exact checkFast_of_range c_0_50 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_1 : b = 1
  · subst hb_1
    by_cases ht_0 : i < 5
    · exact checkFast_of_range c_1_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_5 : i < 10
    · exact checkFast_of_range c_1_5 (by omega) (by omega) hbLen (by omega) ht_5 hi55
    by_cases ht_10 : i < 15
    · exact checkFast_of_range c_1_10 (by omega) (by omega) hbLen (by omega) ht_10 hi55
    by_cases ht_15 : i < 20
    · exact checkFast_of_range c_1_15 (by omega) (by omega) hbLen (by omega) ht_15 hi55
    by_cases ht_20 : i < 25
    · exact checkFast_of_range c_1_20 (by omega) (by omega) hbLen (by omega) ht_20 hi55
    by_cases ht_25 : i < 30
    · exact checkFast_of_range c_1_25 (by omega) (by omega) hbLen (by omega) ht_25 hi55
    by_cases ht_30 : i < 35
    · exact checkFast_of_range c_1_30 (by omega) (by omega) hbLen (by omega) ht_30 hi55
    by_cases ht_35 : i < 40
    · exact checkFast_of_range c_1_35 (by omega) (by omega) hbLen (by omega) ht_35 hi55
    by_cases ht_40 : i < 45
    · exact checkFast_of_range c_1_40 (by omega) (by omega) hbLen (by omega) ht_40 hi55
    by_cases ht_45 : i < 50
    · exact checkFast_of_range c_1_45 (by omega) (by omega) hbLen (by omega) ht_45 hi55
    exact checkFast_of_range c_1_50 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_2 : b = 2
  · subst hb_2
    by_cases ht_0 : i < 5
    · exact checkFast_of_range c_2_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_5 : i < 10
    · exact checkFast_of_range c_2_5 (by omega) (by omega) hbLen (by omega) ht_5 hi55
    by_cases ht_10 : i < 15
    · exact checkFast_of_range c_2_10 (by omega) (by omega) hbLen (by omega) ht_10 hi55
    by_cases ht_15 : i < 20
    · exact checkFast_of_range c_2_15 (by omega) (by omega) hbLen (by omega) ht_15 hi55
    by_cases ht_20 : i < 25
    · exact checkFast_of_range c_2_20 (by omega) (by omega) hbLen (by omega) ht_20 hi55
    by_cases ht_25 : i < 30
    · exact checkFast_of_range c_2_25 (by omega) (by omega) hbLen (by omega) ht_25 hi55
    by_cases ht_30 : i < 35
    · exact checkFast_of_range c_2_30 (by omega) (by omega) hbLen (by omega) ht_30 hi55
    by_cases ht_35 : i < 40
    · exact checkFast_of_range c_2_35 (by omega) (by omega) hbLen (by omega) ht_35 hi55
    by_cases ht_40 : i < 45
    · exact checkFast_of_range c_2_40 (by omega) (by omega) hbLen (by omega) ht_40 hi55
    by_cases ht_45 : i < 50
    · exact checkFast_of_range c_2_45 (by omega) (by omega) hbLen (by omega) ht_45 hi55
    exact checkFast_of_range c_2_50 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_3 : b = 3
  · subst hb_3
    by_cases ht_0 : i < 5
    · exact checkFast_of_range c_3_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_5 : i < 10
    · exact checkFast_of_range c_3_5 (by omega) (by omega) hbLen (by omega) ht_5 hi55
    by_cases ht_10 : i < 15
    · exact checkFast_of_range c_3_10 (by omega) (by omega) hbLen (by omega) ht_10 hi55
    by_cases ht_15 : i < 20
    · exact checkFast_of_range c_3_15 (by omega) (by omega) hbLen (by omega) ht_15 hi55
    by_cases ht_20 : i < 25
    · exact checkFast_of_range c_3_20 (by omega) (by omega) hbLen (by omega) ht_20 hi55
    by_cases ht_25 : i < 30
    · exact checkFast_of_range c_3_25 (by omega) (by omega) hbLen (by omega) ht_25 hi55
    by_cases ht_30 : i < 35
    · exact checkFast_of_range c_3_30 (by omega) (by omega) hbLen (by omega) ht_30 hi55
    by_cases ht_35 : i < 40
    · exact checkFast_of_range c_3_35 (by omega) (by omega) hbLen (by omega) ht_35 hi55
    by_cases ht_40 : i < 45
    · exact checkFast_of_range c_3_40 (by omega) (by omega) hbLen (by omega) ht_40 hi55
    by_cases ht_45 : i < 50
    · exact checkFast_of_range c_3_45 (by omega) (by omega) hbLen (by omega) ht_45 hi55
    exact checkFast_of_range c_3_50 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_4 : b = 4
  · subst hb_4
    by_cases ht_0 : i < 5
    · exact checkFast_of_range c_4_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_5 : i < 10
    · exact checkFast_of_range c_4_5 (by omega) (by omega) hbLen (by omega) ht_5 hi55
    by_cases ht_10 : i < 15
    · exact checkFast_of_range c_4_10 (by omega) (by omega) hbLen (by omega) ht_10 hi55
    by_cases ht_15 : i < 20
    · exact checkFast_of_range c_4_15 (by omega) (by omega) hbLen (by omega) ht_15 hi55
    by_cases ht_20 : i < 25
    · exact checkFast_of_range c_4_20 (by omega) (by omega) hbLen (by omega) ht_20 hi55
    by_cases ht_25 : i < 30
    · exact checkFast_of_range c_4_25 (by omega) (by omega) hbLen (by omega) ht_25 hi55
    by_cases ht_30 : i < 35
    · exact checkFast_of_range c_4_30 (by omega) (by omega) hbLen (by omega) ht_30 hi55
    by_cases ht_35 : i < 40
    · exact checkFast_of_range c_4_35 (by omega) (by omega) hbLen (by omega) ht_35 hi55
    by_cases ht_40 : i < 45
    · exact checkFast_of_range c_4_40 (by omega) (by omega) hbLen (by omega) ht_40 hi55
    by_cases ht_45 : i < 50
    · exact checkFast_of_range c_4_45 (by omega) (by omega) hbLen (by omega) ht_45 hi55
    exact checkFast_of_range c_4_50 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_5 : b = 5
  · subst hb_5
    by_cases ht_0 : i < 5
    · exact checkFast_of_range c_5_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_5 : i < 10
    · exact checkFast_of_range c_5_5 (by omega) (by omega) hbLen (by omega) ht_5 hi55
    by_cases ht_10 : i < 15
    · exact checkFast_of_range c_5_10 (by omega) (by omega) hbLen (by omega) ht_10 hi55
    by_cases ht_15 : i < 20
    · exact checkFast_of_range c_5_15 (by omega) (by omega) hbLen (by omega) ht_15 hi55
    by_cases ht_20 : i < 25
    · exact checkFast_of_range c_5_20 (by omega) (by omega) hbLen (by omega) ht_20 hi55
    by_cases ht_25 : i < 30
    · exact checkFast_of_range c_5_25 (by omega) (by omega) hbLen (by omega) ht_25 hi55
    by_cases ht_30 : i < 35
    · exact checkFast_of_range c_5_30 (by omega) (by omega) hbLen (by omega) ht_30 hi55
    by_cases ht_35 : i < 40
    · exact checkFast_of_range c_5_35 (by omega) (by omega) hbLen (by omega) ht_35 hi55
    by_cases ht_40 : i < 45
    · exact checkFast_of_range c_5_40 (by omega) (by omega) hbLen (by omega) ht_40 hi55
    by_cases ht_45 : i < 50
    · exact checkFast_of_range c_5_45 (by omega) (by omega) hbLen (by omega) ht_45 hi55
    exact checkFast_of_range c_5_50 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  have hb_6 : b = 6 := by omega
  subst hb_6
  by_cases ht_0 : i < 5
  · exact checkFast_of_range c_6_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
  by_cases ht_5 : i < 10
  · exact checkFast_of_range c_6_5 (by omega) (by omega) hbLen (by omega) ht_5 hi55
  by_cases ht_10 : i < 15
  · exact checkFast_of_range c_6_10 (by omega) (by omega) hbLen (by omega) ht_10 hi55
  by_cases ht_15 : i < 20
  · exact checkFast_of_range c_6_15 (by omega) (by omega) hbLen (by omega) ht_15 hi55
  by_cases ht_20 : i < 25
  · exact checkFast_of_range c_6_20 (by omega) (by omega) hbLen (by omega) ht_20 hi55
  by_cases ht_25 : i < 30
  · exact checkFast_of_range c_6_25 (by omega) (by omega) hbLen (by omega) ht_25 hi55
  by_cases ht_30 : i < 35
  · exact checkFast_of_range c_6_30 (by omega) (by omega) hbLen (by omega) ht_30 hi55
  by_cases ht_35 : i < 40
  · exact checkFast_of_range c_6_35 (by omega) (by omega) hbLen (by omega) ht_35 hi55
  by_cases ht_40 : i < 45
  · exact checkFast_of_range c_6_40 (by omega) (by omega) hbLen (by omega) ht_40 hi55
  by_cases ht_45 : i < 50
  · exact checkFast_of_range c_6_45 (by omega) (by omega) hbLen (by omega) ht_45 hi55
  exact checkFast_of_range c_6_50 (by omega) (by omega) hbLen (by omega) (by omega) hi55
