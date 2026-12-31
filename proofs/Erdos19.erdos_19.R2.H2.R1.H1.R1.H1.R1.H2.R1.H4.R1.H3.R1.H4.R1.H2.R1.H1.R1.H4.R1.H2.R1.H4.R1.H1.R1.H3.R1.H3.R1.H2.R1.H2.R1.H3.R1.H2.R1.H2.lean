import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-! Verify finite three-block certificate window. -/

open C00OtherThreeProof_OtherThreeCached (appendWindows repeatWindows)
open private C00OtherThreeProof_OtherThreeKernel.singletonRows C00OtherThreeProof_OtherThreeCached.window from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
open C00OtherThreeProof_OtherThreeKernel (singletonRows)
open C00OtherThreeProof_OtherThreeCached (window)

private theorem cnt_100 : (singletonRows true false false 4 1).length ≤ 12 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem win_100_0_6 : window true false false 4 1 [2, 2] 0 6 = true := by
  apply repeatWindows 0 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem win_100_6_6 : window true false false 4 1 [2, 2] 6 6 = true := by
  apply repeatWindows 6 6
  intro i
  fin_cases i <;> decide +kernel

private theorem win_100_0_12 : window true false false 4 1 [2, 2] 0 12 = true :=
  appendWindows (start := 0) (n := 6) (k := 6) win_100_0_6 win_100_6_6

private theorem cnt_101 : (singletonRows true false true 4 1).length ≤ 0 := by decide +kernel

private theorem win_101_0_0 : window true false true 4 1 [2, 2] 0 0 = true := rfl

private theorem cnt_110 : (singletonRows true true false 4 1).length ≤ 0 := by decide +kernel

private theorem win_110_0_0 : window true true false 4 1 [2, 2] 0 0 = true := rfl

private theorem check_all (b c : Bool) (h : !(true && b && c) = true) : ∃ n,
    (singletonRows true b c 4 1).length ≤ n ∧ window true b c 4 1 [2, 2] 0 n = true := by
  cases b <;> cases c
  · exact ⟨12, cnt_100, win_100_0_12⟩
  · exact ⟨0, cnt_101, win_101_0_0⟩
  · exact ⟨0, cnt_110, win_110_0_0⟩
  · exact False.elim (by simp at h)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := check_all
