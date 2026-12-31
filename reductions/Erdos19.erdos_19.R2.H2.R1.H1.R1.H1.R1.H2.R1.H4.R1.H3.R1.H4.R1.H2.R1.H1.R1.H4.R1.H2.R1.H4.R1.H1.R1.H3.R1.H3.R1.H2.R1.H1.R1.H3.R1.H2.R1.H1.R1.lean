import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1

/-! Combine four adjacent certificate windows. -/

open C00H1CachedGeometry (sound_window appendWindows repeatWindows)
open private C00H1QuadGeometryCheck.checkCase C00H1FastGeometry.eligibleSingletons
  C00H1CachedGeometry.fastWindow from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
open C00H1QuadGeometryCheck (checkCase)
open C00H1FastGeometry (eligibleSingletons)
open C00H1CachedGeometry (fastWindow)

private theorem q2_m12_s3_0_0_length : (eligibleSingletons false false 2 3).length ≤ 206 := by
  decide +kernel

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1

def H1 : Prop := fastWindow false false 2 3 [2, 2, 2] 0 52 = true
def H2 : Prop := fastWindow false false 2 3 [2, 2, 2] 52 51 = true
def H3 : Prop := fastWindow false false 2 3 [2, 2, 2] 103 52 = true
def H4 : Prop := fastWindow false false 2 3 [2, 2, 2] 155 51 = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  have q2_m12_s3_0_0_0_103 : fastWindow false false 2 3 [2, 2, 2] 0 103 = true := appendWindows (start := 0) (n := 52) (m := 51) h1 h2
  have q2_m12_s3_0_0_103_103 : fastWindow false false 2 3 [2, 2, 2] 103 103 = true := appendWindows (start := 103) (n := 52) (m := 51) h3 h4
  have q2_m12_s3_0_0_0_206 : fastWindow false false 2 3 [2, 2, 2] 0 206 = true := appendWindows (start := 0) (n := 103) (m := 103) q2_m12_s3_0_0_0_103 q2_m12_s3_0_0_103_103
  exact sound_window q2_m12_s3_0_0_length q2_m12_s3_0_0_0_206

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
