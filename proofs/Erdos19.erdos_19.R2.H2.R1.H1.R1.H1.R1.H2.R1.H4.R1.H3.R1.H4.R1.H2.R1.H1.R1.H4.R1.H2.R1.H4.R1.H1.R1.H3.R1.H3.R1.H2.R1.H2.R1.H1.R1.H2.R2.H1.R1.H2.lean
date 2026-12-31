import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1

/-! Verify or split nine-block potential windows via pure-GMP checkFast. -/

open private C00NineProof_NinePotentialEnumerate.checkFast C00NineProof_NinePotentialEnumerate.allRawCores C00NineProof_NinePotentialEnumerate.checkWindow
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NinePotentialEnumerate (checkFast allRawCores checkWindow checkFast_implies_window checkFast_of_range)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c0_14 : checkFast 0 0 0 1 14 1 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c0_15 : checkFast 0 0 0 1 15 1 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c0_16 : checkFast 0 0 0 1 16 1 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c0_17 : checkFast 0 0 0 1 17 1 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c0_18 : checkFast 0 0 0 1 18 1 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c0_19 : checkFast 0 0 0 1 19 1 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c0_20 : checkFast 0 0 0 1 20 1 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c0_21 : checkFast 0 0 0 1 21 1 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c0_22 : checkFast 0 0 0 1 22 1 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c0_23 : checkFast 0 0 0 1 23 1 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c0_24 : checkFast 0 0 0 1 24 1 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c0_25 : checkFast 0 0 0 1 25 1 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c0_26 : checkFast 0 0 0 1 26 1 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c0_27 : checkFast 0 0 0 1 27 1 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1.H2 := by
  intro i hi0 hi1
  by_cases h_14 : i = 14
  · subst h_14; exact c0_14
  by_cases h_15 : i = 15
  · subst h_15; exact c0_15
  by_cases h_16 : i = 16
  · subst h_16; exact c0_16
  by_cases h_17 : i = 17
  · subst h_17; exact c0_17
  by_cases h_18 : i = 18
  · subst h_18; exact c0_18
  by_cases h_19 : i = 19
  · subst h_19; exact c0_19
  by_cases h_20 : i = 20
  · subst h_20; exact c0_20
  by_cases h_21 : i = 21
  · subst h_21; exact c0_21
  by_cases h_22 : i = 22
  · subst h_22; exact c0_22
  by_cases h_23 : i = 23
  · subst h_23; exact c0_23
  by_cases h_24 : i = 24
  · subst h_24; exact c0_24
  by_cases h_25 : i = 25
  · subst h_25; exact c0_25
  by_cases h_26 : i = 26
  · subst h_26; exact c0_26
  have h_27 : i = 27 := by omega
  subst h_27; exact c0_27
