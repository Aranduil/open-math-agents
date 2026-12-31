import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
import Mathlib

/-! Split one finite certificate window into two halves. -/

open C00H1CachedGeometry (sound_window appendWindows repeatWindows)
open private C00H1QuadGeometryCheck.checkCase C00H1FastGeometry.eligibleSingletons
  C00H1CachedGeometry.fastWindow from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
open C00H1QuadGeometryCheck (checkCase)
open C00H1FastGeometry (eligibleSingletons)
open C00H1CachedGeometry (fastWindow)

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1

def H1 : Prop := fastWindow false false 2 3 [2, 2, 2] 155 25 = true
def H2 : Prop := fastWindow false false 2 3 [2, 2, 2] 180 26 = true

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2
  exact appendWindows (start := 155) (n := 25) (m := 26) h1 h2

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1

namespace Child0

/-! Check one window of the finite certificate. -/

open C00H1CachedGeometry (sound_window appendWindows repeatWindows)
open private C00H1QuadGeometryCheck.checkCase C00H1FastGeometry.eligibleSingletons
  C00H1CachedGeometry.fastWindow from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
open C00H1QuadGeometryCheck (checkCase)
open C00H1FastGeometry (eligibleSingletons)
open C00H1CachedGeometry (fastWindow)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
theorem result : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
  change fastWindow false false 2 3 [2, 2, 2] 155 25 = true
  apply repeatWindows 155 25
  intro i
  fin_cases i <;> decide +kernel

end Child0

namespace Child1

/-! Check one window of the finite certificate. -/

open C00H1CachedGeometry (sound_window appendWindows repeatWindows)
open private C00H1QuadGeometryCheck.checkCase C00H1FastGeometry.eligibleSingletons
  C00H1CachedGeometry.fastWindow from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
open C00H1QuadGeometryCheck (checkCase)
open C00H1FastGeometry (eligibleSingletons)
open C00H1CachedGeometry (fastWindow)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
theorem result : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
  change fastWindow false false 2 3 [2, 2, 2] 180 26 = true
  apply repeatWindows 180 26
  intro i
  fin_cases i <;> decide +kernel

end Child1

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 :=
  OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.main Child0.result Child1.result
