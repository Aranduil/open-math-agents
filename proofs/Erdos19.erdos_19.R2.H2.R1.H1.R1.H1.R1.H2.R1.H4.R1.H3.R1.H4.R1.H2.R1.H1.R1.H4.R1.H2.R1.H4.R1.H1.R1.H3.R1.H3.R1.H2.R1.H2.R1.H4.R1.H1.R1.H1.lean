import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1

/-! Verify finite three-block certificate window. -/

open C00OtherThreeProof_OtherThreeCached (appendWindows repeatWindows)
open private C00OtherThreeProof_OtherThreeKernel.singletonRows C00OtherThreeProof_OtherThreeCached.window from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
open C00OtherThreeProof_OtherThreeKernel (singletonRows)
open C00OtherThreeProof_OtherThreeCached (window)

private theorem cnt_000 : (singletonRows false false false 5 2).length ≤ 0 := by decide +kernel

private theorem win_000_0_0 : window false false false 5 2 [2] 0 0 = true := rfl

private theorem cnt_001 : (singletonRows false false true 5 2).length ≤ 0 := by decide +kernel

private theorem win_001_0_0 : window false false true 5 2 [2] 0 0 = true := rfl

private theorem cnt_010 : (singletonRows false true false 5 2).length ≤ 0 := by decide +kernel

private theorem win_010_0_0 : window false true false 5 2 [2] 0 0 = true := rfl

private theorem cnt_011 : (singletonRows false true true 5 2).length ≤ 0 := by decide +kernel

private theorem win_011_0_0 : window false true true 5 2 [2] 0 0 = true := rfl

private theorem cnt_100 : (singletonRows true false false 5 2).length ≤ 0 := by decide +kernel

private theorem win_100_0_0 : window true false false 5 2 [2] 0 0 = true := rfl

private theorem cnt_101 : (singletonRows true false true 5 2).length ≤ 0 := by decide +kernel

private theorem win_101_0_0 : window true false true 5 2 [2] 0 0 = true := rfl

private theorem cnt_110 : (singletonRows true true false 5 2).length ≤ 0 := by decide +kernel

private theorem win_110_0_0 : window true true false 5 2 [2] 0 0 = true := rfl

private theorem check_all (a b c : Bool) (h : !(a && b && c) = true) : ∃ n,
    (singletonRows a b c 5 2).length ≤ n ∧ window a b c 5 2 [2] 0 n = true := by
  cases a <;> cases b <;> cases c
  · exact ⟨0, cnt_000, win_000_0_0⟩
  · exact ⟨0, cnt_001, win_001_0_0⟩
  · exact ⟨0, cnt_010, win_010_0_0⟩
  · exact ⟨0, cnt_011, win_011_0_0⟩
  · exact ⟨0, cnt_100, win_100_0_0⟩
  · exact ⟨0, cnt_101, win_101_0_0⟩
  · exact ⟨0, cnt_110, win_110_0_0⟩
  · exact False.elim (by simp at h)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := check_all
