import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1

/-! Kernel checks for one large-block count in C00 H1. -/

open C00H1CachedGeometry (sound_window appendWindows repeatWindows)
open private C00H1QuadGeometryCheck.checkCase C00H1FastGeometry.eligibleSingletons
  C00H1CachedGeometry.fastWindow from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
open C00H1QuadGeometryCheck (checkCase)
open C00H1FastGeometry (eligibleSingletons)
open C00H1CachedGeometry (fastWindow)

private theorem q2_m11_1_1_length : (eligibleSingletons true true 2 4).length ≤ 15 := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem q2_m11_1_1_0_8 : fastWindow true true 2 4 [2, 2] 0 8 = true := by
  apply repeatWindows 0 8
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem q2_m11_1_1_8_7 : fastWindow true true 2 4 [2, 2] 8 7 = true := by
  apply repeatWindows 8 7
  intro i
  fin_cases i <;> decide +kernel

private theorem q2_m11_1_1_0_15 : fastWindow true true 2 4 [2, 2] 0 15 = true :=
  appendWindows (start := 0) (n := 8) (m := 7) q2_m11_1_1_0_8 q2_m11_1_1_8_7

private theorem q2_m11_1_1 : checkCase true true 2 4 [2, 2] = true :=
  sound_window q2_m11_1_1_length q2_m11_1_1_0_15

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H4 := q2_m11_1_1
