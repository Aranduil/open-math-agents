import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1

/-! Verify potential windows by kernel evaluation. -/

open private C00NineProof_NinePotentialEnumerate.checkFast C00NineProof_NinePotentialEnumerate.allRawCores
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NinePotentialEnumerate (checkFast allRawCores checkFast_of_range)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_4_20 : checkFast 1 0 4 1 20 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_4_25 : checkFast 1 0 4 1 25 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_4_30 : checkFast 1 0 4 1 30 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_4_35 : checkFast 1 0 4 1 35 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_5_20 : checkFast 1 0 5 1 20 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_5_25 : checkFast 1 0 5 1 25 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_5_30 : checkFast 1 0 5 1 30 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_5_35 : checkFast 1 0 5 1 35 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_6_20 : checkFast 1 0 6 1 20 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_6_25 : checkFast 1 0 6 1 25 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_6_30 : checkFast 1 0 6 1 30 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_6_35 : checkFast 1 0 6 1 35 5 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro b hb0 hb1 hbL i hi0 hi1
  by_cases e4 : b = 4
  · subst e4
    by_cases t20 : i < 25
    · exact checkFast_of_range c_4_20 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t25 : i < 30
    · exact checkFast_of_range c_4_25 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t30 : i < 35
    · exact checkFast_of_range c_4_30 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    exact checkFast_of_range c_4_35 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases e5 : b = 5
  · subst e5
    by_cases t20 : i < 25
    · exact checkFast_of_range c_5_20 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t25 : i < 30
    · exact checkFast_of_range c_5_25 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t30 : i < 35
    · exact checkFast_of_range c_5_30 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    exact checkFast_of_range c_5_35 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  have e6 : b = 6 := by omega
  subst e6
  by_cases t20 : i < 25
  · exact checkFast_of_range c_6_20 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases t25 : i < 30
  · exact checkFast_of_range c_6_25 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases t30 : i < 35
  · exact checkFast_of_range c_6_30 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  exact checkFast_of_range c_6_35 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
