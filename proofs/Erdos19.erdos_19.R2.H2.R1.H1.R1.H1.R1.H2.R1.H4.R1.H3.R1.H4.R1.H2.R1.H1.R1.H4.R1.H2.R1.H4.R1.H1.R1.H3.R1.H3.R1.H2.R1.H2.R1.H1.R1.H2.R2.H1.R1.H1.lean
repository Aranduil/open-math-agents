import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1

/-! Verify or split nine-block potential windows via pure-GMP checkFast. -/

open private C00NineProof_NinePotentialEnumerate.checkFast C00NineProof_NinePotentialEnumerate.allRawCores C00NineProof_NinePotentialEnumerate.checkWindow
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NinePotentialEnumerate (checkFast allRawCores checkWindow checkFast_implies_window checkFast_of_range)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c0_0 : checkFast 0 0 0 1 0 1 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c0_1 : checkFast 0 0 0 1 1 1 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c0_2 : checkFast 0 0 0 1 2 1 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c0_3 : checkFast 0 0 0 1 3 1 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c0_4 : checkFast 0 0 0 1 4 1 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c0_5 : checkFast 0 0 0 1 5 1 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c0_6 : checkFast 0 0 0 1 6 1 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c0_7 : checkFast 0 0 0 1 7 1 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c0_8 : checkFast 0 0 0 1 8 1 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c0_9 : checkFast 0 0 0 1 9 1 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c0_10 : checkFast 0 0 0 1 10 1 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c0_11 : checkFast 0 0 0 1 11 1 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c0_12 : checkFast 0 0 0 1 12 1 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c0_13 : checkFast 0 0 0 1 13 1 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1.H1 := by
  intro i hi0 hi1
  by_cases h_0 : i = 0
  · subst h_0; exact c0_0
  by_cases h_1 : i = 1
  · subst h_1; exact c0_1
  by_cases h_2 : i = 2
  · subst h_2; exact c0_2
  by_cases h_3 : i = 3
  · subst h_3; exact c0_3
  by_cases h_4 : i = 4
  · subst h_4; exact c0_4
  by_cases h_5 : i = 5
  · subst h_5; exact c0_5
  by_cases h_6 : i = 6
  · subst h_6; exact c0_6
  by_cases h_7 : i = 7
  · subst h_7; exact c0_7
  by_cases h_8 : i = 8
  · subst h_8; exact c0_8
  by_cases h_9 : i = 9
  · subst h_9; exact c0_9
  by_cases h_10 : i = 10
  · subst h_10; exact c0_10
  by_cases h_11 : i = 11
  · subst h_11; exact c0_11
  by_cases h_12 : i = 12
  · subst h_12; exact c0_12
  have h_13 : i = 13 := by omega
  subst h_13; exact c0_13
