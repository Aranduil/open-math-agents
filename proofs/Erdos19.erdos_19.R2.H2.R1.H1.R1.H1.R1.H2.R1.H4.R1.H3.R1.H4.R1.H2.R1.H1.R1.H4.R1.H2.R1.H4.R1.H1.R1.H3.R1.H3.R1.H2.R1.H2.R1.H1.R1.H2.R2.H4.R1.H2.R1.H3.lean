import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1

/-! Verify or split nine-block potential windows via pure-GMP checkFast. -/

open private C00NineProof_NinePotentialEnumerate.checkFast C00NineProof_NinePotentialEnumerate.allRawCores C00NineProof_NinePotentialEnumerate.checkWindow
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NinePotentialEnumerate (checkFast allRawCores checkWindow checkFast_implies_window checkFast_of_range)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_14_0 : checkFast 3 1 14 1 0 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_14_5 : checkFast 3 1 14 1 5 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_14_10 : checkFast 3 1 14 1 10 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_14_15 : checkFast 3 1 14 1 15 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_14_20 : checkFast 3 1 14 1 20 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_14_25 : checkFast 3 1 14 1 25 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_14_30 : checkFast 3 1 14 1 30 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_14_35 : checkFast 3 1 14 1 35 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_14_40 : checkFast 3 1 14 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_14_45 : checkFast 3 1 14 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_14_50 : checkFast 3 1 14 1 50 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_15_0 : checkFast 3 1 15 1 0 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_15_5 : checkFast 3 1 15 1 5 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_15_10 : checkFast 3 1 15 1 10 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_15_15 : checkFast 3 1 15 1 15 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_15_20 : checkFast 3 1 15 1 20 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_15_25 : checkFast 3 1 15 1 25 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_15_30 : checkFast 3 1 15 1 30 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_15_35 : checkFast 3 1 15 1 35 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_15_40 : checkFast 3 1 15 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_15_45 : checkFast 3 1 15 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_15_50 : checkFast 3 1 15 1 50 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_16_0 : checkFast 3 1 16 1 0 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_16_5 : checkFast 3 1 16 1 5 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_16_10 : checkFast 3 1 16 1 10 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_16_15 : checkFast 3 1 16 1 15 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_16_20 : checkFast 3 1 16 1 20 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_16_25 : checkFast 3 1 16 1 25 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_16_30 : checkFast 3 1 16 1 30 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_16_35 : checkFast 3 1 16 1 35 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_16_40 : checkFast 3 1 16 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_16_45 : checkFast 3 1 16 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_16_50 : checkFast 3 1 16 1 50 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_17_0 : checkFast 3 1 17 1 0 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_17_5 : checkFast 3 1 17 1 5 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_17_10 : checkFast 3 1 17 1 10 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_17_15 : checkFast 3 1 17 1 15 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_17_20 : checkFast 3 1 17 1 20 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_17_25 : checkFast 3 1 17 1 25 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_17_30 : checkFast 3 1 17 1 30 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_17_35 : checkFast 3 1 17 1 35 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_17_40 : checkFast 3 1 17 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_17_45 : checkFast 3 1 17 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_17_50 : checkFast 3 1 17 1 50 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_18_0 : checkFast 3 1 18 1 0 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_18_5 : checkFast 3 1 18 1 5 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_18_10 : checkFast 3 1 18 1 10 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_18_15 : checkFast 3 1 18 1 15 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_18_20 : checkFast 3 1 18 1 20 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_18_25 : checkFast 3 1 18 1 25 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_18_30 : checkFast 3 1 18 1 30 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_18_35 : checkFast 3 1 18 1 35 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_18_40 : checkFast 3 1 18 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_18_45 : checkFast 3 1 18 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_18_50 : checkFast 3 1 18 1 50 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_19_0 : checkFast 3 1 19 1 0 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_19_5 : checkFast 3 1 19 1 5 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_19_10 : checkFast 3 1 19 1 10 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_19_15 : checkFast 3 1 19 1 15 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_19_20 : checkFast 3 1 19 1 20 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_19_25 : checkFast 3 1 19 1 25 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_19_30 : checkFast 3 1 19 1 30 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_19_35 : checkFast 3 1 19 1 35 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_19_40 : checkFast 3 1 19 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_19_45 : checkFast 3 1 19 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_19_50 : checkFast 3 1 19 1 50 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_20_0 : checkFast 3 1 20 1 0 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_20_5 : checkFast 3 1 20 1 5 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_20_10 : checkFast 3 1 20 1 10 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_20_15 : checkFast 3 1 20 1 15 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_20_20 : checkFast 3 1 20 1 20 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_20_25 : checkFast 3 1 20 1 25 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_20_30 : checkFast 3 1 20 1 30 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_20_35 : checkFast 3 1 20 1 35 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_20_40 : checkFast 3 1 20 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_20_45 : checkFast 3 1 20 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_20_50 : checkFast 3 1 20 1 50 5 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1.H3 := by
  intro b hb0 hb1 hbLen i hi55
  by_cases hb_14 : b = 14
  · subst hb_14
    by_cases ht_0 : i < 5
    · exact checkFast_of_range c_14_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_5 : i < 10
    · exact checkFast_of_range c_14_5 (by omega) (by omega) hbLen (by omega) ht_5 hi55
    by_cases ht_10 : i < 15
    · exact checkFast_of_range c_14_10 (by omega) (by omega) hbLen (by omega) ht_10 hi55
    by_cases ht_15 : i < 20
    · exact checkFast_of_range c_14_15 (by omega) (by omega) hbLen (by omega) ht_15 hi55
    by_cases ht_20 : i < 25
    · exact checkFast_of_range c_14_20 (by omega) (by omega) hbLen (by omega) ht_20 hi55
    by_cases ht_25 : i < 30
    · exact checkFast_of_range c_14_25 (by omega) (by omega) hbLen (by omega) ht_25 hi55
    by_cases ht_30 : i < 35
    · exact checkFast_of_range c_14_30 (by omega) (by omega) hbLen (by omega) ht_30 hi55
    by_cases ht_35 : i < 40
    · exact checkFast_of_range c_14_35 (by omega) (by omega) hbLen (by omega) ht_35 hi55
    by_cases ht_40 : i < 45
    · exact checkFast_of_range c_14_40 (by omega) (by omega) hbLen (by omega) ht_40 hi55
    by_cases ht_45 : i < 50
    · exact checkFast_of_range c_14_45 (by omega) (by omega) hbLen (by omega) ht_45 hi55
    exact checkFast_of_range c_14_50 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_15 : b = 15
  · subst hb_15
    by_cases ht_0 : i < 5
    · exact checkFast_of_range c_15_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_5 : i < 10
    · exact checkFast_of_range c_15_5 (by omega) (by omega) hbLen (by omega) ht_5 hi55
    by_cases ht_10 : i < 15
    · exact checkFast_of_range c_15_10 (by omega) (by omega) hbLen (by omega) ht_10 hi55
    by_cases ht_15 : i < 20
    · exact checkFast_of_range c_15_15 (by omega) (by omega) hbLen (by omega) ht_15 hi55
    by_cases ht_20 : i < 25
    · exact checkFast_of_range c_15_20 (by omega) (by omega) hbLen (by omega) ht_20 hi55
    by_cases ht_25 : i < 30
    · exact checkFast_of_range c_15_25 (by omega) (by omega) hbLen (by omega) ht_25 hi55
    by_cases ht_30 : i < 35
    · exact checkFast_of_range c_15_30 (by omega) (by omega) hbLen (by omega) ht_30 hi55
    by_cases ht_35 : i < 40
    · exact checkFast_of_range c_15_35 (by omega) (by omega) hbLen (by omega) ht_35 hi55
    by_cases ht_40 : i < 45
    · exact checkFast_of_range c_15_40 (by omega) (by omega) hbLen (by omega) ht_40 hi55
    by_cases ht_45 : i < 50
    · exact checkFast_of_range c_15_45 (by omega) (by omega) hbLen (by omega) ht_45 hi55
    exact checkFast_of_range c_15_50 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_16 : b = 16
  · subst hb_16
    by_cases ht_0 : i < 5
    · exact checkFast_of_range c_16_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_5 : i < 10
    · exact checkFast_of_range c_16_5 (by omega) (by omega) hbLen (by omega) ht_5 hi55
    by_cases ht_10 : i < 15
    · exact checkFast_of_range c_16_10 (by omega) (by omega) hbLen (by omega) ht_10 hi55
    by_cases ht_15 : i < 20
    · exact checkFast_of_range c_16_15 (by omega) (by omega) hbLen (by omega) ht_15 hi55
    by_cases ht_20 : i < 25
    · exact checkFast_of_range c_16_20 (by omega) (by omega) hbLen (by omega) ht_20 hi55
    by_cases ht_25 : i < 30
    · exact checkFast_of_range c_16_25 (by omega) (by omega) hbLen (by omega) ht_25 hi55
    by_cases ht_30 : i < 35
    · exact checkFast_of_range c_16_30 (by omega) (by omega) hbLen (by omega) ht_30 hi55
    by_cases ht_35 : i < 40
    · exact checkFast_of_range c_16_35 (by omega) (by omega) hbLen (by omega) ht_35 hi55
    by_cases ht_40 : i < 45
    · exact checkFast_of_range c_16_40 (by omega) (by omega) hbLen (by omega) ht_40 hi55
    by_cases ht_45 : i < 50
    · exact checkFast_of_range c_16_45 (by omega) (by omega) hbLen (by omega) ht_45 hi55
    exact checkFast_of_range c_16_50 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_17 : b = 17
  · subst hb_17
    by_cases ht_0 : i < 5
    · exact checkFast_of_range c_17_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_5 : i < 10
    · exact checkFast_of_range c_17_5 (by omega) (by omega) hbLen (by omega) ht_5 hi55
    by_cases ht_10 : i < 15
    · exact checkFast_of_range c_17_10 (by omega) (by omega) hbLen (by omega) ht_10 hi55
    by_cases ht_15 : i < 20
    · exact checkFast_of_range c_17_15 (by omega) (by omega) hbLen (by omega) ht_15 hi55
    by_cases ht_20 : i < 25
    · exact checkFast_of_range c_17_20 (by omega) (by omega) hbLen (by omega) ht_20 hi55
    by_cases ht_25 : i < 30
    · exact checkFast_of_range c_17_25 (by omega) (by omega) hbLen (by omega) ht_25 hi55
    by_cases ht_30 : i < 35
    · exact checkFast_of_range c_17_30 (by omega) (by omega) hbLen (by omega) ht_30 hi55
    by_cases ht_35 : i < 40
    · exact checkFast_of_range c_17_35 (by omega) (by omega) hbLen (by omega) ht_35 hi55
    by_cases ht_40 : i < 45
    · exact checkFast_of_range c_17_40 (by omega) (by omega) hbLen (by omega) ht_40 hi55
    by_cases ht_45 : i < 50
    · exact checkFast_of_range c_17_45 (by omega) (by omega) hbLen (by omega) ht_45 hi55
    exact checkFast_of_range c_17_50 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_18 : b = 18
  · subst hb_18
    by_cases ht_0 : i < 5
    · exact checkFast_of_range c_18_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_5 : i < 10
    · exact checkFast_of_range c_18_5 (by omega) (by omega) hbLen (by omega) ht_5 hi55
    by_cases ht_10 : i < 15
    · exact checkFast_of_range c_18_10 (by omega) (by omega) hbLen (by omega) ht_10 hi55
    by_cases ht_15 : i < 20
    · exact checkFast_of_range c_18_15 (by omega) (by omega) hbLen (by omega) ht_15 hi55
    by_cases ht_20 : i < 25
    · exact checkFast_of_range c_18_20 (by omega) (by omega) hbLen (by omega) ht_20 hi55
    by_cases ht_25 : i < 30
    · exact checkFast_of_range c_18_25 (by omega) (by omega) hbLen (by omega) ht_25 hi55
    by_cases ht_30 : i < 35
    · exact checkFast_of_range c_18_30 (by omega) (by omega) hbLen (by omega) ht_30 hi55
    by_cases ht_35 : i < 40
    · exact checkFast_of_range c_18_35 (by omega) (by omega) hbLen (by omega) ht_35 hi55
    by_cases ht_40 : i < 45
    · exact checkFast_of_range c_18_40 (by omega) (by omega) hbLen (by omega) ht_40 hi55
    by_cases ht_45 : i < 50
    · exact checkFast_of_range c_18_45 (by omega) (by omega) hbLen (by omega) ht_45 hi55
    exact checkFast_of_range c_18_50 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_19 : b = 19
  · subst hb_19
    by_cases ht_0 : i < 5
    · exact checkFast_of_range c_19_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_5 : i < 10
    · exact checkFast_of_range c_19_5 (by omega) (by omega) hbLen (by omega) ht_5 hi55
    by_cases ht_10 : i < 15
    · exact checkFast_of_range c_19_10 (by omega) (by omega) hbLen (by omega) ht_10 hi55
    by_cases ht_15 : i < 20
    · exact checkFast_of_range c_19_15 (by omega) (by omega) hbLen (by omega) ht_15 hi55
    by_cases ht_20 : i < 25
    · exact checkFast_of_range c_19_20 (by omega) (by omega) hbLen (by omega) ht_20 hi55
    by_cases ht_25 : i < 30
    · exact checkFast_of_range c_19_25 (by omega) (by omega) hbLen (by omega) ht_25 hi55
    by_cases ht_30 : i < 35
    · exact checkFast_of_range c_19_30 (by omega) (by omega) hbLen (by omega) ht_30 hi55
    by_cases ht_35 : i < 40
    · exact checkFast_of_range c_19_35 (by omega) (by omega) hbLen (by omega) ht_35 hi55
    by_cases ht_40 : i < 45
    · exact checkFast_of_range c_19_40 (by omega) (by omega) hbLen (by omega) ht_40 hi55
    by_cases ht_45 : i < 50
    · exact checkFast_of_range c_19_45 (by omega) (by omega) hbLen (by omega) ht_45 hi55
    exact checkFast_of_range c_19_50 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  have hb_20 : b = 20 := by omega
  subst hb_20
  by_cases ht_0 : i < 5
  · exact checkFast_of_range c_20_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
  by_cases ht_5 : i < 10
  · exact checkFast_of_range c_20_5 (by omega) (by omega) hbLen (by omega) ht_5 hi55
  by_cases ht_10 : i < 15
  · exact checkFast_of_range c_20_10 (by omega) (by omega) hbLen (by omega) ht_10 hi55
  by_cases ht_15 : i < 20
  · exact checkFast_of_range c_20_15 (by omega) (by omega) hbLen (by omega) ht_15 hi55
  by_cases ht_20 : i < 25
  · exact checkFast_of_range c_20_20 (by omega) (by omega) hbLen (by omega) ht_20 hi55
  by_cases ht_25 : i < 30
  · exact checkFast_of_range c_20_25 (by omega) (by omega) hbLen (by omega) ht_25 hi55
  by_cases ht_30 : i < 35
  · exact checkFast_of_range c_20_30 (by omega) (by omega) hbLen (by omega) ht_30 hi55
  by_cases ht_35 : i < 40
  · exact checkFast_of_range c_20_35 (by omega) (by omega) hbLen (by omega) ht_35 hi55
  by_cases ht_40 : i < 45
  · exact checkFast_of_range c_20_40 (by omega) (by omega) hbLen (by omega) ht_40 hi55
  by_cases ht_45 : i < 50
  · exact checkFast_of_range c_20_45 (by omega) (by omega) hbLen (by omega) ht_45 hi55
  exact checkFast_of_range c_20_50 (by omega) (by omega) hbLen (by omega) (by omega) hi55
