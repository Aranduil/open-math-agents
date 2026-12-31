import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1

/-! Kernel checks for one large-block count in C00 H1. -/

open C00H1CachedGeometry (sound_window appendWindows repeatWindows)
open private C00H1QuadGeometryCheck.checkCase C00H1FastGeometry.eligibleSingletons
  C00H1CachedGeometry.fastWindow from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
open C00H1QuadGeometryCheck (checkCase)
open C00H1FastGeometry (eligibleSingletons)
open C00H1CachedGeometry (fastWindow)

private theorem q2_m11_0_1_length : (eligibleSingletons false true 2 4).length ≤ 42 := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem q2_m11_0_1_0_6 : fastWindow false true 2 4 [2, 2] 0 6 = true := by
  apply repeatWindows 0 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem q2_m11_0_1_6_5 : fastWindow false true 2 4 [2, 2] 6 5 = true := by
  apply repeatWindows 6 5
  intro i
  fin_cases i <;> decide +kernel

private theorem q2_m11_0_1_0_11 : fastWindow false true 2 4 [2, 2] 0 11 = true :=
  appendWindows (start := 0) (n := 6) (m := 5) q2_m11_0_1_0_6 q2_m11_0_1_6_5

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem q2_m11_0_1_11_5 : fastWindow false true 2 4 [2, 2] 11 5 = true := by
  apply repeatWindows 11 5
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem q2_m11_0_1_16_5 : fastWindow false true 2 4 [2, 2] 16 5 = true := by
  apply repeatWindows 16 5
  intro i
  fin_cases i <;> decide +kernel

private theorem q2_m11_0_1_11_10 : fastWindow false true 2 4 [2, 2] 11 10 = true :=
  appendWindows (start := 11) (n := 5) (m := 5) q2_m11_0_1_11_5 q2_m11_0_1_16_5

private theorem q2_m11_0_1_0_21 : fastWindow false true 2 4 [2, 2] 0 21 = true :=
  appendWindows (start := 0) (n := 11) (m := 10) q2_m11_0_1_0_11 q2_m11_0_1_11_10

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem q2_m11_0_1_21_6 : fastWindow false true 2 4 [2, 2] 21 6 = true := by
  apply repeatWindows 21 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem q2_m11_0_1_27_5 : fastWindow false true 2 4 [2, 2] 27 5 = true := by
  apply repeatWindows 27 5
  intro i
  fin_cases i <;> decide +kernel

private theorem q2_m11_0_1_21_11 : fastWindow false true 2 4 [2, 2] 21 11 = true :=
  appendWindows (start := 21) (n := 6) (m := 5) q2_m11_0_1_21_6 q2_m11_0_1_27_5

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem q2_m11_0_1_32_5 : fastWindow false true 2 4 [2, 2] 32 5 = true := by
  apply repeatWindows 32 5
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem q2_m11_0_1_37_5 : fastWindow false true 2 4 [2, 2] 37 5 = true := by
  apply repeatWindows 37 5
  intro i
  fin_cases i <;> decide +kernel

private theorem q2_m11_0_1_32_10 : fastWindow false true 2 4 [2, 2] 32 10 = true :=
  appendWindows (start := 32) (n := 5) (m := 5) q2_m11_0_1_32_5 q2_m11_0_1_37_5

private theorem q2_m11_0_1_21_21 : fastWindow false true 2 4 [2, 2] 21 21 = true :=
  appendWindows (start := 21) (n := 11) (m := 10) q2_m11_0_1_21_11 q2_m11_0_1_32_10

private theorem q2_m11_0_1_0_42 : fastWindow false true 2 4 [2, 2] 0 42 = true :=
  appendWindows (start := 0) (n := 21) (m := 21) q2_m11_0_1_0_21 q2_m11_0_1_21_21

private theorem q2_m11_0_1 : checkCase false true 2 4 [2, 2] = true :=
  sound_window q2_m11_0_1_length q2_m11_0_1_0_42

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := q2_m11_0_1
