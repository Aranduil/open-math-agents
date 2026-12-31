import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1

/-! Verify potential windows by kernel evaluation. -/

open private C00NineProof_NinePotentialEnumerate.checkFast C00NineProof_NinePotentialEnumerate.allRawCores
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NinePotentialEnumerate (checkFast allRawCores checkFast_of_range)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_4_40 : checkFast 1 0 4 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_4_45 : checkFast 1 0 4 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_4_50 : checkFast 1 0 4 1 50 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_5_40 : checkFast 1 0 5 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_5_45 : checkFast 1 0 5 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_5_50 : checkFast 1 0 5 1 50 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_6_40 : checkFast 1 0 6 1 40 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_6_45 : checkFast 1 0 6 1 45 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_6_50 : checkFast 1 0 6 1 50 5 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1.H3 := by
  intro b hb0 hb1 hbL i hi0 hi1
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
