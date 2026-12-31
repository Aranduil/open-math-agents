import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1

/-! Split or verify finite three-block certificate windows. -/

open C00OtherThreeProof_OtherThreeCached (appendWindows repeatWindows)
open private C00OtherThreeProof_OtherThreeKernel.singletonRows C00OtherThreeProof_OtherThreeCached.window from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
open C00OtherThreeProof_OtherThreeKernel (singletonRows)
open C00OtherThreeProof_OtherThreeCached (window)

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1

def H1 : Prop := window false false false 3 1 [2, 2, 2] 0 75 = true
def H2 : Prop := window false false false 3 1 [2, 2, 2] 75 75 = true
def H3 : Prop := window false false true 3 1 [2, 2, 2] 0 50 = true ∧ window false true false 3 1 [2, 2, 2] 0 25 = true
def H4 : Prop := window false true false 3 1 [2, 2, 2] 25 25 = true ∧ window true false false 3 1 [2, 2, 2] 0 50 = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 a b c h
  cases a <;> cases b <;> cases c
  · exact ⟨150, by decide +kernel, appendWindows (start := 0) (n := 75) (k := 75) h1 h2⟩
  · exact ⟨50, by decide +kernel, h3.1⟩
  · exact ⟨50, by decide +kernel, appendWindows (start := 0) (n := 25) (k := 25) h3.2 h4.1⟩
  · exact ⟨0, by decide +kernel, rfl⟩
  · exact ⟨50, by decide +kernel, h4.2⟩
  · exact ⟨0, by decide +kernel, rfl⟩
  · exact ⟨0, by decide +kernel, rfl⟩
  · simp at h

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
