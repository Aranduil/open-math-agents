import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H3_R1_H3_R1

/-! Verify potential windows by kernel evaluation. -/

open private C00NineProof_NinePotentialEnumerate.checkFast C00NineProof_NinePotentialEnumerate.allRawCores
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NinePotentialEnumerate (checkFast allRawCores checkFast_of_range)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_14_40 : checkFast 2 0 14 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_14_45 : checkFast 2 0 14 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_14_50 : checkFast 2 0 14 1 50 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_15_40 : checkFast 2 0 15 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_15_45 : checkFast 2 0 15 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_15_50 : checkFast 2 0 15 1 50 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_16_40 : checkFast 2 0 16 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_16_45 : checkFast 2 0 16 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_16_50 : checkFast 2 0 16 1 50 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_17_40 : checkFast 2 0 17 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_17_45 : checkFast 2 0 17 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_17_50 : checkFast 2 0 17 1 50 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_18_40 : checkFast 2 0 18 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_18_45 : checkFast 2 0 18 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_18_50 : checkFast 2 0 18 1 50 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_19_40 : checkFast 2 0 19 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_19_45 : checkFast 2 0 19 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_19_50 : checkFast 2 0 19 1 50 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_20_40 : checkFast 2 0 20 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_20_45 : checkFast 2 0 20 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_20_50 : checkFast 2 0 20 1 50 5 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H3_R1_H3_R1.H3 := by
  intro b hb0 hb1 hbL i hi0 hi1
  by_cases e14 : b = 14
  · subst e14
    by_cases t40 : i < 45
    · exact checkFast_of_range c_14_40 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t45 : i < 50
    · exact checkFast_of_range c_14_45 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    exact checkFast_of_range c_14_50 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases e15 : b = 15
  · subst e15
    by_cases t40 : i < 45
    · exact checkFast_of_range c_15_40 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t45 : i < 50
    · exact checkFast_of_range c_15_45 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    exact checkFast_of_range c_15_50 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases e16 : b = 16
  · subst e16
    by_cases t40 : i < 45
    · exact checkFast_of_range c_16_40 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t45 : i < 50
    · exact checkFast_of_range c_16_45 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    exact checkFast_of_range c_16_50 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases e17 : b = 17
  · subst e17
    by_cases t40 : i < 45
    · exact checkFast_of_range c_17_40 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t45 : i < 50
    · exact checkFast_of_range c_17_45 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    exact checkFast_of_range c_17_50 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases e18 : b = 18
  · subst e18
    by_cases t40 : i < 45
    · exact checkFast_of_range c_18_40 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t45 : i < 50
    · exact checkFast_of_range c_18_45 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    exact checkFast_of_range c_18_50 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases e19 : b = 19
  · subst e19
    by_cases t40 : i < 45
    · exact checkFast_of_range c_19_40 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t45 : i < 50
    · exact checkFast_of_range c_19_45 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    exact checkFast_of_range c_19_50 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  have e20 : b = 20 := by omega
  subst e20
  by_cases t40 : i < 45
  · exact checkFast_of_range c_20_40 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases t45 : i < 50
  · exact checkFast_of_range c_20_45 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  exact checkFast_of_range c_20_50 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
