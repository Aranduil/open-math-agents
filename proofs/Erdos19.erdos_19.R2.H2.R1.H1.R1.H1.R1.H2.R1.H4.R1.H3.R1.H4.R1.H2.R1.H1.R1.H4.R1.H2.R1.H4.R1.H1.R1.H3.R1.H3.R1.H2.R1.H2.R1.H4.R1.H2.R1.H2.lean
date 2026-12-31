import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1

/-! Verify finite three-block certificate window. -/

open C00OtherThreeProof_OtherThreeCached (appendWindows repeatWindows)
open private C00OtherThreeProof_OtherThreeKernel.singletonRows C00OtherThreeProof_OtherThreeCached.window from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
open C00OtherThreeProof_OtherThreeKernel (singletonRows)
open C00OtherThreeProof_OtherThreeCached (window)

private theorem cnt_100 : (singletonRows true false false 4 2).length ≤ 48 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem win_100_0_6 : window true false false 4 2 [2, 2] 0 6 = true := by
  apply repeatWindows 0 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem win_100_6_6 : window true false false 4 2 [2, 2] 6 6 = true := by
  apply repeatWindows 6 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem win_100_12_6 : window true false false 4 2 [2, 2] 12 6 = true := by
  apply repeatWindows 12 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem win_100_18_6 : window true false false 4 2 [2, 2] 18 6 = true := by
  apply repeatWindows 18 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem win_100_24_6 : window true false false 4 2 [2, 2] 24 6 = true := by
  apply repeatWindows 24 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem win_100_30_6 : window true false false 4 2 [2, 2] 30 6 = true := by
  apply repeatWindows 30 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem win_100_36_6 : window true false false 4 2 [2, 2] 36 6 = true := by
  apply repeatWindows 36 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem win_100_42_6 : window true false false 4 2 [2, 2] 42 6 = true := by
  apply repeatWindows 42 6
  intro i
  fin_cases i <;> decide +kernel

private theorem win_100_0_12 : window true false false 4 2 [2, 2] 0 12 = true :=
  appendWindows (start := 0) (n := 6) (k := 6) win_100_0_6 win_100_6_6

private theorem win_100_12_12 : window true false false 4 2 [2, 2] 12 12 = true :=
  appendWindows (start := 12) (n := 6) (k := 6) win_100_12_6 win_100_18_6

private theorem win_100_24_12 : window true false false 4 2 [2, 2] 24 12 = true :=
  appendWindows (start := 24) (n := 6) (k := 6) win_100_24_6 win_100_30_6

private theorem win_100_36_12 : window true false false 4 2 [2, 2] 36 12 = true :=
  appendWindows (start := 36) (n := 6) (k := 6) win_100_36_6 win_100_42_6

private theorem win_100_0_24 : window true false false 4 2 [2, 2] 0 24 = true :=
  appendWindows (start := 0) (n := 12) (k := 12) win_100_0_12 win_100_12_12

private theorem win_100_24_24 : window true false false 4 2 [2, 2] 24 24 = true :=
  appendWindows (start := 24) (n := 12) (k := 12) win_100_24_12 win_100_36_12

private theorem win_100_0_48 : window true false false 4 2 [2, 2] 0 48 = true :=
  appendWindows (start := 0) (n := 24) (k := 24) win_100_0_24 win_100_24_24

private theorem cnt_101 : (singletonRows true false true 4 2).length ≤ 24 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem win_101_0_6 : window true false true 4 2 [2, 2] 0 6 = true := by
  apply repeatWindows 0 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem win_101_6_6 : window true false true 4 2 [2, 2] 6 6 = true := by
  apply repeatWindows 6 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem win_101_12_6 : window true false true 4 2 [2, 2] 12 6 = true := by
  apply repeatWindows 12 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem win_101_18_6 : window true false true 4 2 [2, 2] 18 6 = true := by
  apply repeatWindows 18 6
  intro i
  fin_cases i <;> decide +kernel

private theorem win_101_0_12 : window true false true 4 2 [2, 2] 0 12 = true :=
  appendWindows (start := 0) (n := 6) (k := 6) win_101_0_6 win_101_6_6

private theorem win_101_12_12 : window true false true 4 2 [2, 2] 12 12 = true :=
  appendWindows (start := 12) (n := 6) (k := 6) win_101_12_6 win_101_18_6

private theorem win_101_0_24 : window true false true 4 2 [2, 2] 0 24 = true :=
  appendWindows (start := 0) (n := 12) (k := 12) win_101_0_12 win_101_12_12

private theorem cnt_110 : (singletonRows true true false 4 2).length ≤ 24 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem win_110_0_6 : window true true false 4 2 [2, 2] 0 6 = true := by
  apply repeatWindows 0 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem win_110_6_6 : window true true false 4 2 [2, 2] 6 6 = true := by
  apply repeatWindows 6 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem win_110_12_6 : window true true false 4 2 [2, 2] 12 6 = true := by
  apply repeatWindows 12 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem win_110_18_6 : window true true false 4 2 [2, 2] 18 6 = true := by
  apply repeatWindows 18 6
  intro i
  fin_cases i <;> decide +kernel

private theorem win_110_0_12 : window true true false 4 2 [2, 2] 0 12 = true :=
  appendWindows (start := 0) (n := 6) (k := 6) win_110_0_6 win_110_6_6

private theorem win_110_12_12 : window true true false 4 2 [2, 2] 12 12 = true :=
  appendWindows (start := 12) (n := 6) (k := 6) win_110_12_6 win_110_18_6

private theorem win_110_0_24 : window true true false 4 2 [2, 2] 0 24 = true :=
  appendWindows (start := 0) (n := 12) (k := 12) win_110_0_12 win_110_12_12

private theorem check_all (b c : Bool) (h : !(true && b && c) = true) : ∃ n,
    (singletonRows true b c 4 2).length ≤ n ∧ window true b c 4 2 [2, 2] 0 n = true := by
  cases b <;> cases c
  · exact ⟨48, cnt_100, win_100_0_48⟩
  · exact ⟨24, cnt_101, win_101_0_24⟩
  · exact ⟨24, cnt_110, win_110_0_24⟩
  · exact False.elim (by simp at h)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := check_all
