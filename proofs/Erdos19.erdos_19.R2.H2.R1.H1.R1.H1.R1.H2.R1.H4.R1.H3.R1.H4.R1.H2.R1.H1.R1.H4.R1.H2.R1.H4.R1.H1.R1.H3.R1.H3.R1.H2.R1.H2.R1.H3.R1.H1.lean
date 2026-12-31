import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1

/-! Verify the normalized three-block color class certificate. -/

open C00OtherThreeProof_OtherThreeCached (appendWindows repeatWindows)
open private C00OtherThreeProof_OtherThreeKernel.singletonRows C00OtherThreeProof_OtherThreeCached.window from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
open C00OtherThreeProof_OtherThreeKernel (singletonRows)
open C00OtherThreeProof_OtherThreeCached (window)

private theorem q1_s5_000_count : (singletonRows false false false 5 1).length ≤ 0 := by decide +kernel

private theorem q1_s5_000_0_0 : window false false false 5 1 [2] 0 0 = true := rfl

private theorem q1_s5_001_count : (singletonRows false false true 5 1).length ≤ 0 := by decide +kernel

private theorem q1_s5_001_0_0 : window false false true 5 1 [2] 0 0 = true := rfl

private theorem q1_s5_010_count : (singletonRows false true false 5 1).length ≤ 0 := by decide +kernel

private theorem q1_s5_010_0_0 : window false true false 5 1 [2] 0 0 = true := rfl

private theorem q1_s5_011_count : (singletonRows false true true 5 1).length ≤ 0 := by decide +kernel

private theorem q1_s5_011_0_0 : window false true true 5 1 [2] 0 0 = true := rfl

private theorem q1_s5_100_count : (singletonRows true false false 5 1).length ≤ 0 := by decide +kernel

private theorem q1_s5_100_0_0 : window true false false 5 1 [2] 0 0 = true := rfl

private theorem q1_s5_101_count : (singletonRows true false true 5 1).length ≤ 0 := by decide +kernel

private theorem q1_s5_101_0_0 : window true false true 5 1 [2] 0 0 = true := rfl

private theorem q1_s5_110_count : (singletonRows true true false 5 1).length ≤ 0 := by decide +kernel

private theorem q1_s5_110_0_0 : window true true false 5 1 [2] 0 0 = true := rfl

private theorem q1_s5 (a b c : Bool) (h : !(a && b && c) = true) : ∃ n,
    (singletonRows a b c 5 1).length ≤ n ∧ window a b c 5 1 [2] 0 n = true := by
  cases a <;> cases b <;> cases c
  · exact ⟨0, q1_s5_000_count, q1_s5_000_0_0⟩
  · exact ⟨0, q1_s5_001_count, q1_s5_001_0_0⟩
  · exact ⟨0, q1_s5_010_count, q1_s5_010_0_0⟩
  · exact ⟨0, q1_s5_011_count, q1_s5_011_0_0⟩
  · exact ⟨0, q1_s5_100_count, q1_s5_100_0_0⟩
  · exact ⟨0, q1_s5_101_count, q1_s5_101_0_0⟩
  · exact ⟨0, q1_s5_110_count, q1_s5_110_0_0⟩
  · exact False.elim (by simp at h)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := q1_s5
