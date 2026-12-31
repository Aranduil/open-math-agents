import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H3_R1_H1_R1

/-! Verify potential windows by kernel evaluation. -/

open private C00NineProof_NinePotentialEnumerate.checkFast C00NineProof_NinePotentialEnumerate.allRawCores
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NinePotentialEnumerate (checkFast allRawCores checkFast_of_range)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_40 : checkFast 2 0 0 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_45 : checkFast 2 0 0 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_50 : checkFast 2 0 0 1 50 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_1_40 : checkFast 2 0 1 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_1_45 : checkFast 2 0 1 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_1_50 : checkFast 2 0 1 1 50 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_2_40 : checkFast 2 0 2 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_2_45 : checkFast 2 0 2 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_2_50 : checkFast 2 0 2 1 50 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_3_40 : checkFast 2 0 3 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_3_45 : checkFast 2 0 3 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_3_50 : checkFast 2 0 3 1 50 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_4_40 : checkFast 2 0 4 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_4_45 : checkFast 2 0 4 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_4_50 : checkFast 2 0 4 1 50 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_5_40 : checkFast 2 0 5 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_5_45 : checkFast 2 0 5 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_5_50 : checkFast 2 0 5 1 50 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_6_40 : checkFast 2 0 6 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_6_45 : checkFast 2 0 6 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_6_50 : checkFast 2 0 6 1 50 5 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H3_R1_H1_R1.H3 := by
  intro b hb0 hb1 hbL i hi0 hi1
  by_cases e0 : b = 0
  · subst e0
    by_cases t40 : i < 45
    · exact checkFast_of_range c_0_40 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t45 : i < 50
    · exact checkFast_of_range c_0_45 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    exact checkFast_of_range c_0_50 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases e1 : b = 1
  · subst e1
    by_cases t40 : i < 45
    · exact checkFast_of_range c_1_40 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t45 : i < 50
    · exact checkFast_of_range c_1_45 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    exact checkFast_of_range c_1_50 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases e2 : b = 2
  · subst e2
    by_cases t40 : i < 45
    · exact checkFast_of_range c_2_40 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t45 : i < 50
    · exact checkFast_of_range c_2_45 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    exact checkFast_of_range c_2_50 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases e3 : b = 3
  · subst e3
    by_cases t40 : i < 45
    · exact checkFast_of_range c_3_40 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t45 : i < 50
    · exact checkFast_of_range c_3_45 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    exact checkFast_of_range c_3_50 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases e4 : b = 4
  · subst e4
    by_cases t40 : i < 45
    · exact checkFast_of_range c_4_40 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t45 : i < 50
    · exact checkFast_of_range c_4_45 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    exact checkFast_of_range c_4_50 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases e5 : b = 5
  · subst e5
    by_cases t40 : i < 45
    · exact checkFast_of_range c_5_40 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t45 : i < 50
    · exact checkFast_of_range c_5_45 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    exact checkFast_of_range c_5_50 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  have e6 : b = 6 := by omega
  subst e6
  by_cases t40 : i < 45
  · exact checkFast_of_range c_6_40 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases t45 : i < 50
  · exact checkFast_of_range c_6_45 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  exact checkFast_of_range c_6_50 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
