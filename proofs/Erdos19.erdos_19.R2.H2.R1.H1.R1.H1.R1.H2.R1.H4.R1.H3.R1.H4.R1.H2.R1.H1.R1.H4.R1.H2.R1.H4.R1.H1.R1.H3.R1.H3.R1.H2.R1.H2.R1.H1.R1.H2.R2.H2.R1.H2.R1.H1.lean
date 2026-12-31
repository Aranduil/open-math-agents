import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1

/-! Verify potential windows by kernel evaluation. -/

open private C00NineProof_NinePotentialEnumerate.checkFast C00NineProof_NinePotentialEnumerate.allRawCores
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NinePotentialEnumerate (checkFast allRawCores checkFast_of_range)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_4_0 : checkFast 1 0 4 1 0 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_4_5 : checkFast 1 0 4 1 5 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_4_10 : checkFast 1 0 4 1 10 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_4_15 : checkFast 1 0 4 1 15 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_5_0 : checkFast 1 0 5 1 0 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_5_5 : checkFast 1 0 5 1 5 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_5_10 : checkFast 1 0 5 1 10 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_5_15 : checkFast 1 0 5 1 15 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_6_0 : checkFast 1 0 6 1 0 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_6_5 : checkFast 1 0 6 1 5 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_6_10 : checkFast 1 0 6 1 10 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_6_15 : checkFast 1 0 6 1 15 5 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro b hb0 hb1 hbL i hi0 hi1
  by_cases e4 : b = 4
  · subst e4
    by_cases t0 : i < 5
    · exact checkFast_of_range c_4_0 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t5 : i < 10
    · exact checkFast_of_range c_4_5 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t10 : i < 15
    · exact checkFast_of_range c_4_10 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    exact checkFast_of_range c_4_15 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases e5 : b = 5
  · subst e5
    by_cases t0 : i < 5
    · exact checkFast_of_range c_5_0 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t5 : i < 10
    · exact checkFast_of_range c_5_5 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t10 : i < 15
    · exact checkFast_of_range c_5_10 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    exact checkFast_of_range c_5_15 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  have e6 : b = 6 := by omega
  subst e6
  by_cases t0 : i < 5
  · exact checkFast_of_range c_6_0 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases t5 : i < 10
  · exact checkFast_of_range c_6_5 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases t10 : i < 15
  · exact checkFast_of_range c_6_10 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  exact checkFast_of_range c_6_15 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
