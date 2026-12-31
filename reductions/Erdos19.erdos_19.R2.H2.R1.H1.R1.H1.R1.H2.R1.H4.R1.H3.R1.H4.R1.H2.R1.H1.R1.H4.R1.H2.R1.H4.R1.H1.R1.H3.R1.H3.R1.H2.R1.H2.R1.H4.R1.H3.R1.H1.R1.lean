import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1

/-! Split or verify finite three-block certificate windows. -/

open C00OtherThreeProof_OtherThreeCached (appendWindows repeatWindows)
open private C00OtherThreeProof_OtherThreeKernel.singletonRows C00OtherThreeProof_OtherThreeCached.window from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
open C00OtherThreeProof_OtherThreeKernel (singletonRows)
open C00OtherThreeProof_OtherThreeCached (window)

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1

def H1 : Prop := window false false false 3 2 [2, 2, 2] 0 130 = true
def H2 : Prop := window false false false 3 2 [2, 2, 2] 130 128 = true
def H3 : Prop := window false false true 3 2 [2, 2, 2] 0 150 = true ∧ window false true false 3 2 [2, 2, 2] 0 150 = true ∧ window false true true 3 2 [2, 2, 2] 0 84 = true
def H4 : Prop := window true false false 3 2 [2, 2, 2] 0 150 = true ∧ window true false true 3 2 [2, 2, 2] 0 84 = true ∧ window true true false 3 2 [2, 2, 2] 0 84 = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 a b c h
  cases a <;> cases b <;> cases c
  · exact ⟨258, by decide +kernel, appendWindows (start := 0) (n := 130) (k := 128) h1 h2⟩
  · exact ⟨150, by decide +kernel, h3.1⟩
  · exact ⟨150, by decide +kernel, h3.2.1⟩
  · exact ⟨84, by decide +kernel, h3.2.2⟩
  · exact ⟨150, by decide +kernel, h4.1⟩
  · exact ⟨84, by decide +kernel, h4.2.1⟩
  · exact ⟨84, by decide +kernel, h4.2.2⟩
  · simp at h

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
