import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1

/-! Kernel checks for one large-block count in C00 H1. -/

open C00H1CachedGeometry (sound_window appendWindows repeatWindows)
open private C00H1QuadGeometryCheck.checkCase C00H1FastGeometry.eligibleSingletons
  C00H1CachedGeometry.fastWindow from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
open C00H1QuadGeometryCheck (checkCase)
open C00H1FastGeometry (eligibleSingletons)
open C00H1CachedGeometry (fastWindow)

private theorem q1_m11_0_0_length : (eligibleSingletons false false 1 4).length ≤ 40 := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem q1_m11_0_0_0_5 : fastWindow false false 1 4 [2, 2] 0 5 = true := by
  apply repeatWindows 0 5
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem q1_m11_0_0_5_5 : fastWindow false false 1 4 [2, 2] 5 5 = true := by
  apply repeatWindows 5 5
  intro i
  fin_cases i <;> decide +kernel

private theorem q1_m11_0_0_0_10 : fastWindow false false 1 4 [2, 2] 0 10 = true :=
  appendWindows (start := 0) (n := 5) (m := 5) q1_m11_0_0_0_5 q1_m11_0_0_5_5

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem q1_m11_0_0_10_5 : fastWindow false false 1 4 [2, 2] 10 5 = true := by
  apply repeatWindows 10 5
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem q1_m11_0_0_15_5 : fastWindow false false 1 4 [2, 2] 15 5 = true := by
  apply repeatWindows 15 5
  intro i
  fin_cases i <;> decide +kernel

private theorem q1_m11_0_0_10_10 : fastWindow false false 1 4 [2, 2] 10 10 = true :=
  appendWindows (start := 10) (n := 5) (m := 5) q1_m11_0_0_10_5 q1_m11_0_0_15_5

private theorem q1_m11_0_0_0_20 : fastWindow false false 1 4 [2, 2] 0 20 = true :=
  appendWindows (start := 0) (n := 10) (m := 10) q1_m11_0_0_0_10 q1_m11_0_0_10_10

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem q1_m11_0_0_20_5 : fastWindow false false 1 4 [2, 2] 20 5 = true := by
  apply repeatWindows 20 5
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem q1_m11_0_0_25_5 : fastWindow false false 1 4 [2, 2] 25 5 = true := by
  apply repeatWindows 25 5
  intro i
  fin_cases i <;> decide +kernel

private theorem q1_m11_0_0_20_10 : fastWindow false false 1 4 [2, 2] 20 10 = true :=
  appendWindows (start := 20) (n := 5) (m := 5) q1_m11_0_0_20_5 q1_m11_0_0_25_5

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem q1_m11_0_0_30_5 : fastWindow false false 1 4 [2, 2] 30 5 = true := by
  apply repeatWindows 30 5
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem q1_m11_0_0_35_5 : fastWindow false false 1 4 [2, 2] 35 5 = true := by
  apply repeatWindows 35 5
  intro i
  fin_cases i <;> decide +kernel

private theorem q1_m11_0_0_30_10 : fastWindow false false 1 4 [2, 2] 30 10 = true :=
  appendWindows (start := 30) (n := 5) (m := 5) q1_m11_0_0_30_5 q1_m11_0_0_35_5

private theorem q1_m11_0_0_20_20 : fastWindow false false 1 4 [2, 2] 20 20 = true :=
  appendWindows (start := 20) (n := 10) (m := 10) q1_m11_0_0_20_10 q1_m11_0_0_30_10

private theorem q1_m11_0_0_0_40 : fastWindow false false 1 4 [2, 2] 0 40 = true :=
  appendWindows (start := 0) (n := 20) (m := 20) q1_m11_0_0_0_20 q1_m11_0_0_20_20

private theorem q1_m11_0_0 : checkCase false false 1 4 [2, 2] = true :=
  sound_window q1_m11_0_0_length q1_m11_0_0_0_40

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := q1_m11_0_0
