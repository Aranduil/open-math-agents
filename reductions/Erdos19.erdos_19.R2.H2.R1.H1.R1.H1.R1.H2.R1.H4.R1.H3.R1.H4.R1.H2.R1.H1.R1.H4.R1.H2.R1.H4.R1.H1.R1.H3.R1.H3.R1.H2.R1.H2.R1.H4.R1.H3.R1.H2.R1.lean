import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1

/-! Split or verify finite three-block certificate windows. -/

open C00OtherThreeProof_OtherThreeCached (appendWindows repeatWindows)
open private C00OtherThreeProof_OtherThreeKernel.singletonRows C00OtherThreeProof_OtherThreeCached.window from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
open C00OtherThreeProof_OtherThreeKernel (singletonRows)
open C00OtherThreeProof_OtherThreeCached (window)

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1

def H1 : Prop := window false false false 4 2 [2, 3] 0 124 = true
def H2 : Prop := window false false false 4 2 [2, 3] 124 124 = true
def H3 : Prop := window false false true 4 2 [2, 3] 0 48 = true ∧ window false true false 4 2 [2, 3] 0 48 = true ∧ window false true true 4 2 [2, 3] 0 24 = true
def H4 : Prop := window true false false 4 2 [2, 3] 0 48 = true ∧ window true false true 4 2 [2, 3] 0 24 = true ∧ window true true false 4 2 [2, 3] 0 24 = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 a b c h
  cases a <;> cases b <;> cases c
  · exact ⟨248, by decide +kernel, appendWindows (start := 0) (n := 124) (k := 124) h1 h2⟩
  · exact ⟨48, by decide +kernel, h3.1⟩
  · exact ⟨48, by decide +kernel, h3.2.1⟩
  · exact ⟨24, by decide +kernel, h3.2.2⟩
  · exact ⟨48, by decide +kernel, h4.1⟩
  · exact ⟨24, by decide +kernel, h4.2.1⟩
  · exact ⟨24, by decide +kernel, h4.2.2⟩
  · simp at h

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1
