import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H4_R1

/-! Verify potential windows by kernel evaluation. -/

open private C00NineProof_NinePotentialEnumerate.checkFast C00NineProof_NinePotentialEnumerate.allRawCores
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NinePotentialEnumerate (checkFast allRawCores checkFast_of_range)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_48 : checkFast 0 0 0 1 48 1 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_49 : checkFast 0 0 0 1 49 1 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_50 : checkFast 0 0 0 1 50 1 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_51 : checkFast 0 0 0 1 51 1 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_52 : checkFast 0 0 0 1 52 1 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_53 : checkFast 0 0 0 1 53 1 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_54 : checkFast 0 0 0 1 54 1 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H4_R1.H2 := by
  intro i hi0 hi1
  by_cases e48 : i = 48
  · subst e48; exact c_0_48
  by_cases e49 : i = 49
  · subst e49; exact c_0_49
  by_cases e50 : i = 50
  · subst e50; exact c_0_50
  by_cases e51 : i = 51
  · subst e51; exact c_0_51
  by_cases e52 : i = 52
  · subst e52; exact c_0_52
  by_cases e53 : i = 53
  · subst e53; exact c_0_53
  have e54 : i = 54 := by omega
  subst e54; exact c_0_54
