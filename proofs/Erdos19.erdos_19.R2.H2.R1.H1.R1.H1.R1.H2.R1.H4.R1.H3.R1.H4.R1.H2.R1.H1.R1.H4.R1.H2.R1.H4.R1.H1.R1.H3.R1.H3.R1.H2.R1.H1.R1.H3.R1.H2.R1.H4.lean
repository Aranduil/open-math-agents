import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1

/-! Kernel checks for one large-block count in C00 H1. -/

open C00H1CachedGeometry (sound_window appendWindows repeatWindows)
open private C00H1QuadGeometryCheck.checkCase C00H1FastGeometry.eligibleSingletons
  C00H1CachedGeometry.fastWindow from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
open C00H1QuadGeometryCheck (checkCase)
open C00H1FastGeometry (eligibleSingletons)
open C00H1CachedGeometry (fastWindow)

private theorem q2_m12_s3_1_1_length : (eligibleSingletons true true 2 3).length ≤ 45 := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem q2_m12_s3_1_1_0_6 : fastWindow true true 2 3 [2, 2, 2] 0 6 = true := by
  apply repeatWindows 0 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem q2_m12_s3_1_1_6_6 : fastWindow true true 2 3 [2, 2, 2] 6 6 = true := by
  apply repeatWindows 6 6
  intro i
  fin_cases i <;> decide +kernel

private theorem q2_m12_s3_1_1_0_12 : fastWindow true true 2 3 [2, 2, 2] 0 12 = true :=
  appendWindows (start := 0) (n := 6) (m := 6) q2_m12_s3_1_1_0_6 q2_m12_s3_1_1_6_6

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem q2_m12_s3_1_1_12_6 : fastWindow true true 2 3 [2, 2, 2] 12 6 = true := by
  apply repeatWindows 12 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem q2_m12_s3_1_1_18_5 : fastWindow true true 2 3 [2, 2, 2] 18 5 = true := by
  apply repeatWindows 18 5
  intro i
  fin_cases i <;> decide +kernel

private theorem q2_m12_s3_1_1_12_11 : fastWindow true true 2 3 [2, 2, 2] 12 11 = true :=
  appendWindows (start := 12) (n := 6) (m := 5) q2_m12_s3_1_1_12_6 q2_m12_s3_1_1_18_5

private theorem q2_m12_s3_1_1_0_23 : fastWindow true true 2 3 [2, 2, 2] 0 23 = true :=
  appendWindows (start := 0) (n := 12) (m := 11) q2_m12_s3_1_1_0_12 q2_m12_s3_1_1_12_11

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem q2_m12_s3_1_1_23_6 : fastWindow true true 2 3 [2, 2, 2] 23 6 = true := by
  apply repeatWindows 23 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem q2_m12_s3_1_1_29_5 : fastWindow true true 2 3 [2, 2, 2] 29 5 = true := by
  apply repeatWindows 29 5
  intro i
  fin_cases i <;> decide +kernel

private theorem q2_m12_s3_1_1_23_11 : fastWindow true true 2 3 [2, 2, 2] 23 11 = true :=
  appendWindows (start := 23) (n := 6) (m := 5) q2_m12_s3_1_1_23_6 q2_m12_s3_1_1_29_5

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem q2_m12_s3_1_1_34_6 : fastWindow true true 2 3 [2, 2, 2] 34 6 = true := by
  apply repeatWindows 34 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem q2_m12_s3_1_1_40_5 : fastWindow true true 2 3 [2, 2, 2] 40 5 = true := by
  apply repeatWindows 40 5
  intro i
  fin_cases i <;> decide +kernel

private theorem q2_m12_s3_1_1_34_11 : fastWindow true true 2 3 [2, 2, 2] 34 11 = true :=
  appendWindows (start := 34) (n := 6) (m := 5) q2_m12_s3_1_1_34_6 q2_m12_s3_1_1_40_5

private theorem q2_m12_s3_1_1_23_22 : fastWindow true true 2 3 [2, 2, 2] 23 22 = true :=
  appendWindows (start := 23) (n := 11) (m := 11) q2_m12_s3_1_1_23_11 q2_m12_s3_1_1_34_11

private theorem q2_m12_s3_1_1_0_45 : fastWindow true true 2 3 [2, 2, 2] 0 45 = true :=
  appendWindows (start := 0) (n := 23) (m := 22) q2_m12_s3_1_1_0_23 q2_m12_s3_1_1_23_22

private theorem q2_m12_s3_1_1 : checkCase true true 2 3 [2, 2, 2] = true :=
  sound_window q2_m12_s3_1_1_length q2_m12_s3_1_1_0_45

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H4 := q2_m12_s3_1_1
