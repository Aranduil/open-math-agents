import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-! Kernel checks for one large-block count in C00 H1. -/

open C00H1CachedGeometry (sound_window appendWindows repeatWindows)
open private C00H1QuadGeometryCheck.checkCase C00H1FastGeometry.eligibleSingletons
  C00H1CachedGeometry.fastWindow from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
open C00H1QuadGeometryCheck (checkCase)
open C00H1FastGeometry (eligibleSingletons)
open C00H1CachedGeometry (fastWindow)

private theorem q1_m12_s3_0_1_length : (eligibleSingletons false true 1 3).length ≤ 24 := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem q1_m12_s3_0_1_0_6 : fastWindow false true 1 3 [2, 2, 2] 0 6 = true := by
  apply repeatWindows 0 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem q1_m12_s3_0_1_6_6 : fastWindow false true 1 3 [2, 2, 2] 6 6 = true := by
  apply repeatWindows 6 6
  intro i
  fin_cases i <;> decide +kernel

private theorem q1_m12_s3_0_1_0_12 : fastWindow false true 1 3 [2, 2, 2] 0 12 = true :=
  appendWindows (start := 0) (n := 6) (m := 6) q1_m12_s3_0_1_0_6 q1_m12_s3_0_1_6_6

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem q1_m12_s3_0_1_12_6 : fastWindow false true 1 3 [2, 2, 2] 12 6 = true := by
  apply repeatWindows 12 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem q1_m12_s3_0_1_18_6 : fastWindow false true 1 3 [2, 2, 2] 18 6 = true := by
  apply repeatWindows 18 6
  intro i
  fin_cases i <;> decide +kernel

private theorem q1_m12_s3_0_1_12_12 : fastWindow false true 1 3 [2, 2, 2] 12 12 = true :=
  appendWindows (start := 12) (n := 6) (m := 6) q1_m12_s3_0_1_12_6 q1_m12_s3_0_1_18_6

private theorem q1_m12_s3_0_1_0_24 : fastWindow false true 1 3 [2, 2, 2] 0 24 = true :=
  appendWindows (start := 0) (n := 12) (m := 12) q1_m12_s3_0_1_0_12 q1_m12_s3_0_1_12_12

private theorem q1_m12_s3_0_1 : checkCase false true 1 3 [2, 2, 2] = true :=
  sound_window q1_m12_s3_0_1_length q1_m12_s3_0_1_0_24

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := q1_m12_s3_0_1
