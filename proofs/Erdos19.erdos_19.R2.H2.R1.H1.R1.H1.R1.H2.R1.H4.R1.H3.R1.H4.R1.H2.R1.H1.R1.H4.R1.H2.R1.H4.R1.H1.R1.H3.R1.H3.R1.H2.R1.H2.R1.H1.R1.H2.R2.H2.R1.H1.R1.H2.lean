import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H2_R1_H1_R1

/-! Verify potential windows by kernel evaluation. -/

open private C00NineProof_NinePotentialEnumerate.checkFast C00NineProof_NinePotentialEnumerate.allRawCores
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NinePotentialEnumerate (checkFast allRawCores checkFast_of_range)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_20 : checkFast 1 0 0 1 20 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_25 : checkFast 1 0 0 1 25 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_30 : checkFast 1 0 0 1 30 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_35 : checkFast 1 0 0 1 35 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_1_20 : checkFast 1 0 1 1 20 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_1_25 : checkFast 1 0 1 1 25 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_1_30 : checkFast 1 0 1 1 30 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_1_35 : checkFast 1 0 1 1 35 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_2_20 : checkFast 1 0 2 1 20 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_2_25 : checkFast 1 0 2 1 25 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_2_30 : checkFast 1 0 2 1 30 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_2_35 : checkFast 1 0 2 1 35 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_3_20 : checkFast 1 0 3 1 20 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_3_25 : checkFast 1 0 3 1 25 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_3_30 : checkFast 1 0 3 1 30 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_3_35 : checkFast 1 0 3 1 35 5 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H2_R1_H1_R1.H2 := by
  intro b hb0 hb1 hbL i hi0 hi1
  by_cases e0 : b = 0
  · subst e0
    by_cases t20 : i < 25
    · exact checkFast_of_range c_0_20 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t25 : i < 30
    · exact checkFast_of_range c_0_25 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t30 : i < 35
    · exact checkFast_of_range c_0_30 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    exact checkFast_of_range c_0_35 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases e1 : b = 1
  · subst e1
    by_cases t20 : i < 25
    · exact checkFast_of_range c_1_20 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t25 : i < 30
    · exact checkFast_of_range c_1_25 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t30 : i < 35
    · exact checkFast_of_range c_1_30 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    exact checkFast_of_range c_1_35 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases e2 : b = 2
  · subst e2
    by_cases t20 : i < 25
    · exact checkFast_of_range c_2_20 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t25 : i < 30
    · exact checkFast_of_range c_2_25 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t30 : i < 35
    · exact checkFast_of_range c_2_30 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    exact checkFast_of_range c_2_35 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  have e3 : b = 3 := by omega
  subst e3
  by_cases t20 : i < 25
  · exact checkFast_of_range c_3_20 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases t25 : i < 30
  · exact checkFast_of_range c_3_25 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases t30 : i < 35
  · exact checkFast_of_range c_3_30 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  exact checkFast_of_range c_3_35 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
