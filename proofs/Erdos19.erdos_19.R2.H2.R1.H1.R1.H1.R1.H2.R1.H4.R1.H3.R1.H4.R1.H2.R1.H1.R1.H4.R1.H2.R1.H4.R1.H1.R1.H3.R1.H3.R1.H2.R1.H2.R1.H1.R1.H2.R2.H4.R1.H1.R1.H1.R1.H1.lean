import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H1_R1_H1_R1

/-! Verify potential windows by kernel evaluation. -/

open private C00NineProof_NinePotentialEnumerate.checkFast C00NineProof_NinePotentialEnumerate.allRawCores
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NinePotentialEnumerate (checkFast allRawCores checkFast_of_range)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_0 : checkFast 3 0 0 1 0 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_5 : checkFast 3 0 0 1 5 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_10 : checkFast 3 0 0 1 10 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_15 : checkFast 3 0 0 1 15 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_20 : checkFast 3 0 0 1 20 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_0_25 : checkFast 3 0 0 1 25 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_1_0 : checkFast 3 0 1 1 0 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_1_5 : checkFast 3 0 1 1 5 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_1_10 : checkFast 3 0 1 1 10 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_1_15 : checkFast 3 0 1 1 15 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_1_20 : checkFast 3 0 1 1 20 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_1_25 : checkFast 3 0 1 1 25 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_2_0 : checkFast 3 0 2 1 0 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_2_5 : checkFast 3 0 2 1 5 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_2_10 : checkFast 3 0 2 1 10 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_2_15 : checkFast 3 0 2 1 15 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_2_20 : checkFast 3 0 2 1 20 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_2_25 : checkFast 3 0 2 1 25 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_3_0 : checkFast 3 0 3 1 0 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_3_5 : checkFast 3 0 3 1 5 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_3_10 : checkFast 3 0 3 1 10 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_3_15 : checkFast 3 0 3 1 15 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_3_20 : checkFast 3 0 3 1 20 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_3_25 : checkFast 3 0 3 1 25 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_4_0 : checkFast 3 0 4 1 0 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_4_5 : checkFast 3 0 4 1 5 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_4_10 : checkFast 3 0 4 1 10 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_4_15 : checkFast 3 0 4 1 15 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_4_20 : checkFast 3 0 4 1 20 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_4_25 : checkFast 3 0 4 1 25 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_5_0 : checkFast 3 0 5 1 0 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_5_5 : checkFast 3 0 5 1 5 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_5_10 : checkFast 3 0 5 1 10 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_5_15 : checkFast 3 0 5 1 15 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_5_20 : checkFast 3 0 5 1 20 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_5_25 : checkFast 3 0 5 1 25 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_6_0 : checkFast 3 0 6 1 0 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_6_5 : checkFast 3 0 6 1 5 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_6_10 : checkFast 3 0 6 1 10 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_6_15 : checkFast 3 0 6 1 15 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_6_20 : checkFast 3 0 6 1 20 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_6_25 : checkFast 3 0 6 1 25 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_7_0 : checkFast 3 0 7 1 0 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_7_5 : checkFast 3 0 7 1 5 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_7_10 : checkFast 3 0 7 1 10 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_7_15 : checkFast 3 0 7 1 15 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_7_20 : checkFast 3 0 7 1 20 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_7_25 : checkFast 3 0 7 1 25 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_8_0 : checkFast 3 0 8 1 0 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_8_5 : checkFast 3 0 8 1 5 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_8_10 : checkFast 3 0 8 1 10 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_8_15 : checkFast 3 0 8 1 15 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_8_20 : checkFast 3 0 8 1 20 5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_8_25 : checkFast 3 0 8 1 25 5 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H1_R1_H1_R1.H1 := by
  intro b hb0 hb1 hbL i hi0 hi1
  by_cases e0 : b = 0
  · subst e0
    by_cases t0 : i < 5
    · exact checkFast_of_range c_0_0 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t5 : i < 10
    · exact checkFast_of_range c_0_5 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t10 : i < 15
    · exact checkFast_of_range c_0_10 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t15 : i < 20
    · exact checkFast_of_range c_0_15 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t20 : i < 25
    · exact checkFast_of_range c_0_20 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    exact checkFast_of_range c_0_25 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases e1 : b = 1
  · subst e1
    by_cases t0 : i < 5
    · exact checkFast_of_range c_1_0 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t5 : i < 10
    · exact checkFast_of_range c_1_5 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t10 : i < 15
    · exact checkFast_of_range c_1_10 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t15 : i < 20
    · exact checkFast_of_range c_1_15 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t20 : i < 25
    · exact checkFast_of_range c_1_20 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    exact checkFast_of_range c_1_25 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases e2 : b = 2
  · subst e2
    by_cases t0 : i < 5
    · exact checkFast_of_range c_2_0 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t5 : i < 10
    · exact checkFast_of_range c_2_5 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t10 : i < 15
    · exact checkFast_of_range c_2_10 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t15 : i < 20
    · exact checkFast_of_range c_2_15 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t20 : i < 25
    · exact checkFast_of_range c_2_20 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    exact checkFast_of_range c_2_25 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases e3 : b = 3
  · subst e3
    by_cases t0 : i < 5
    · exact checkFast_of_range c_3_0 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t5 : i < 10
    · exact checkFast_of_range c_3_5 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t10 : i < 15
    · exact checkFast_of_range c_3_10 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t15 : i < 20
    · exact checkFast_of_range c_3_15 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t20 : i < 25
    · exact checkFast_of_range c_3_20 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    exact checkFast_of_range c_3_25 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases e4 : b = 4
  · subst e4
    by_cases t0 : i < 5
    · exact checkFast_of_range c_4_0 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t5 : i < 10
    · exact checkFast_of_range c_4_5 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t10 : i < 15
    · exact checkFast_of_range c_4_10 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t15 : i < 20
    · exact checkFast_of_range c_4_15 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t20 : i < 25
    · exact checkFast_of_range c_4_20 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    exact checkFast_of_range c_4_25 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases e5 : b = 5
  · subst e5
    by_cases t0 : i < 5
    · exact checkFast_of_range c_5_0 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t5 : i < 10
    · exact checkFast_of_range c_5_5 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t10 : i < 15
    · exact checkFast_of_range c_5_10 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t15 : i < 20
    · exact checkFast_of_range c_5_15 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t20 : i < 25
    · exact checkFast_of_range c_5_20 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    exact checkFast_of_range c_5_25 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases e6 : b = 6
  · subst e6
    by_cases t0 : i < 5
    · exact checkFast_of_range c_6_0 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t5 : i < 10
    · exact checkFast_of_range c_6_5 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t10 : i < 15
    · exact checkFast_of_range c_6_10 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t15 : i < 20
    · exact checkFast_of_range c_6_15 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t20 : i < 25
    · exact checkFast_of_range c_6_20 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    exact checkFast_of_range c_6_25 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases e7 : b = 7
  · subst e7
    by_cases t0 : i < 5
    · exact checkFast_of_range c_7_0 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t5 : i < 10
    · exact checkFast_of_range c_7_5 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t10 : i < 15
    · exact checkFast_of_range c_7_10 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t15 : i < 20
    · exact checkFast_of_range c_7_15 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    by_cases t20 : i < 25
    · exact checkFast_of_range c_7_20 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
    exact checkFast_of_range c_7_25 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  have e8 : b = 8 := by omega
  subst e8
  by_cases t0 : i < 5
  · exact checkFast_of_range c_8_0 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases t5 : i < 10
  · exact checkFast_of_range c_8_5 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases t10 : i < 15
  · exact checkFast_of_range c_8_10 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases t15 : i < 20
  · exact checkFast_of_range c_8_15 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  by_cases t20 : i < 25
  · exact checkFast_of_range c_8_20 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
  exact checkFast_of_range c_8_25 (by omega) (by omega) hbL (by omega) (by omega) (by omega)
