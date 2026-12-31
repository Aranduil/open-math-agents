import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1

/-! Combine four adjacent certificate windows. -/

open C00H1CachedGeometry (sound_window appendWindows repeatWindows)
open private C00H1QuadGeometryCheck.checkCase C00H1FastGeometry.eligibleSingletons
  C00H1CachedGeometry.fastWindow from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
open C00H1QuadGeometryCheck (checkCase)
open C00H1FastGeometry (eligibleSingletons)
open C00H1CachedGeometry (fastWindow)

private theorem q2_m12_s3_1_0_length : (eligibleSingletons true false 2 3).length ≤ 120 := by
  decide +kernel

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1

def H1 : Prop := fastWindow true false 2 3 [2, 2, 2] 0 30 = true
def H2 : Prop := fastWindow true false 2 3 [2, 2, 2] 30 30 = true
def H3 : Prop := fastWindow true false 2 3 [2, 2, 2] 60 30 = true
def H4 : Prop := fastWindow true false 2 3 [2, 2, 2] 90 30 = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  have q2_m12_s3_1_0_0_60 : fastWindow true false 2 3 [2, 2, 2] 0 60 = true := appendWindows (start := 0) (n := 30) (m := 30) h1 h2
  have q2_m12_s3_1_0_60_60 : fastWindow true false 2 3 [2, 2, 2] 60 60 = true := appendWindows (start := 60) (n := 30) (m := 30) h3 h4
  have q2_m12_s3_1_0_0_120 : fastWindow true false 2 3 [2, 2, 2] 0 120 = true := appendWindows (start := 0) (n := 60) (m := 60) q2_m12_s3_1_0_0_60 q2_m12_s3_1_0_60_60
  exact sound_window q2_m12_s3_1_0_length q2_m12_s3_1_0_0_120

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
