import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H2_R1_H1_R1

/-! Verify potential windows by kernel evaluation. -/

open private C00NineProof_NinePotentialEnumerate.checkFast C00NineProof_NinePotentialEnumerate.allRawCores
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NinePotentialEnumerate (checkFast allRawCores checkFast_of_range)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_0 : checkFast 1 0 0 1 0 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_5 : checkFast 1 0 0 1 5 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_10 : checkFast 1 0 0 1 10 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_15 : checkFast 1 0 0 1 15 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_1_0 : checkFast 1 0 1 1 0 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_1_5 : checkFast 1 0 1 1 5 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_1_10 : checkFast 1 0 1 1 10 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_1_15 : checkFast 1 0 1 1 15 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_2_0 : checkFast 1 0 2 1 0 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_2_5 : checkFast 1 0 2 1 5 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_2_10 : checkFast 1 0 2 1 10 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_2_15 : checkFast 1 0 2 1 15 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_3_0 : checkFast 1 0 3 1 0 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_3_5 : checkFast 1 0 3 1 5 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_3_10 : checkFast 1 0 3 1 10 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_3_15 : checkFast 1 0 3 1 15 5 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H2_R1_H1_R1.H1 := by
  intro b hb0 hb1 hbL i hi0 hi1
  by_cases e0 : b = 0
  · subst e0
    by_cases t0 : i < 5
    · exact checkFast_of_range c_0_0 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t5 : i < 10
    · exact checkFast_of_range c_0_5 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t10 : i < 15
    · exact checkFast_of_range c_0_10 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    exact checkFast_of_range c_0_15 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases e1 : b = 1
  · subst e1
    by_cases t0 : i < 5
    · exact checkFast_of_range c_1_0 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t5 : i < 10
    · exact checkFast_of_range c_1_5 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t10 : i < 15
    · exact checkFast_of_range c_1_10 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    exact checkFast_of_range c_1_15 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases e2 : b = 2
  · subst e2
    by_cases t0 : i < 5
    · exact checkFast_of_range c_2_0 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t5 : i < 10
    · exact checkFast_of_range c_2_5 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t10 : i < 15
    · exact checkFast_of_range c_2_10 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    exact checkFast_of_range c_2_15 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  have e3 : b = 3 := by omega
  subst e3
  by_cases t0 : i < 5
  · exact checkFast_of_range c_3_0 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases t5 : i < 10
  · exact checkFast_of_range c_3_5 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases t10 : i < 15
  · exact checkFast_of_range c_3_10 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  exact checkFast_of_range c_3_15 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
