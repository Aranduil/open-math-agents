import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H3_R1_H2_R1

/-! Verify potential windows by kernel evaluation. -/

open private C00NineProof_NinePotentialEnumerate.checkFast C00NineProof_NinePotentialEnumerate.allRawCores
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NinePotentialEnumerate (checkFast allRawCores checkFast_of_range)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_7_40 : checkFast 2 0 7 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_7_45 : checkFast 2 0 7 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_7_50 : checkFast 2 0 7 1 50 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_8_40 : checkFast 2 0 8 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_8_45 : checkFast 2 0 8 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_8_50 : checkFast 2 0 8 1 50 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_9_40 : checkFast 2 0 9 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_9_45 : checkFast 2 0 9 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_9_50 : checkFast 2 0 9 1 50 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_10_40 : checkFast 2 0 10 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_10_45 : checkFast 2 0 10 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_10_50 : checkFast 2 0 10 1 50 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_11_40 : checkFast 2 0 11 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_11_45 : checkFast 2 0 11 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_11_50 : checkFast 2 0 11 1 50 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_12_40 : checkFast 2 0 12 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_12_45 : checkFast 2 0 12 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_12_50 : checkFast 2 0 12 1 50 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_13_40 : checkFast 2 0 13 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_13_45 : checkFast 2 0 13 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_13_50 : checkFast 2 0 13 1 50 5 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H3_R1_H2_R1.H3 := by
  intro b hb0 hb1 hbL i hi0 hi1
  by_cases e7 : b = 7
  · subst e7
    by_cases t40 : i < 45
    · exact checkFast_of_range c_7_40 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t45 : i < 50
    · exact checkFast_of_range c_7_45 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    exact checkFast_of_range c_7_50 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases e8 : b = 8
  · subst e8
    by_cases t40 : i < 45
    · exact checkFast_of_range c_8_40 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t45 : i < 50
    · exact checkFast_of_range c_8_45 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    exact checkFast_of_range c_8_50 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases e9 : b = 9
  · subst e9
    by_cases t40 : i < 45
    · exact checkFast_of_range c_9_40 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t45 : i < 50
    · exact checkFast_of_range c_9_45 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    exact checkFast_of_range c_9_50 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases e10 : b = 10
  · subst e10
    by_cases t40 : i < 45
    · exact checkFast_of_range c_10_40 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t45 : i < 50
    · exact checkFast_of_range c_10_45 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    exact checkFast_of_range c_10_50 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases e11 : b = 11
  · subst e11
    by_cases t40 : i < 45
    · exact checkFast_of_range c_11_40 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t45 : i < 50
    · exact checkFast_of_range c_11_45 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    exact checkFast_of_range c_11_50 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases e12 : b = 12
  · subst e12
    by_cases t40 : i < 45
    · exact checkFast_of_range c_12_40 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t45 : i < 50
    · exact checkFast_of_range c_12_45 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    exact checkFast_of_range c_12_50 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  have e13 : b = 13 := by omega
  subst e13
  by_cases t40 : i < 45
  · exact checkFast_of_range c_13_40 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases t45 : i < 50
  · exact checkFast_of_range c_13_45 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  exact checkFast_of_range c_13_50 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
