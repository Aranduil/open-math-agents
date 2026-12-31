import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H2_R1

/-! Verify or split nine-block potential windows via pure-GMP checkFast. -/

open private C00NineProof_NinePotentialEnumerate.checkFast C00NineProof_NinePotentialEnumerate.allRawCores C00NineProof_NinePotentialEnumerate.checkWindow
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NinePotentialEnumerate (checkFast allRawCores checkWindow checkFast_implies_window checkFast_of_range)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_0 : checkFast 1 1 0 1 0 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_5 : checkFast 1 1 0 1 5 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_10 : checkFast 1 1 0 1 10 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_15 : checkFast 1 1 0 1 15 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_20 : checkFast 1 1 0 1 20 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_25 : checkFast 1 1 0 1 25 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_30 : checkFast 1 1 0 1 30 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_35 : checkFast 1 1 0 1 35 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_40 : checkFast 1 1 0 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_45 : checkFast 1 1 0 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_50 : checkFast 1 1 0 1 50 5 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H2_R1.H3 := by
  intro b hb0 hb1 hbLen i hi55
  have hb_0 : b = 0 := by omega
  subst hb_0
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
