import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1

/-! Verify finite three-block certificate window. -/

open C00OtherThreeProof_OtherThreeCached (appendWindows repeatWindows)
open private C00OtherThreeProof_OtherThreeKernel.singletonRows C00OtherThreeProof_OtherThreeCached.window from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
open C00OtherThreeProof_OtherThreeKernel (singletonRows)
open C00OtherThreeProof_OtherThreeCached (window)

private theorem cnt_000 : (singletonRows false false false 4 1).length ≤ 56 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem win_000_0_6 : window false false false 4 1 [2, 3] 0 6 = true := by
  apply repeatWindows 0 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem win_000_6_6 : window false false false 4 1 [2, 3] 6 6 = true := by
  apply repeatWindows 6 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem win_000_12_6 : window false false false 4 1 [2, 3] 12 6 = true := by
  apply repeatWindows 12 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem win_000_18_6 : window false false false 4 1 [2, 3] 18 6 = true := by
  apply repeatWindows 18 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem win_000_24_6 : window false false false 4 1 [2, 3] 24 6 = true := by
  apply repeatWindows 24 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem win_000_30_6 : window false false false 4 1 [2, 3] 30 6 = true := by
  apply repeatWindows 30 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem win_000_36_6 : window false false false 4 1 [2, 3] 36 6 = true := by
  apply repeatWindows 36 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem win_000_42_6 : window false false false 4 1 [2, 3] 42 6 = true := by
  apply repeatWindows 42 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem win_000_48_6 : window false false false 4 1 [2, 3] 48 6 = true := by
  apply repeatWindows 48 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem win_000_54_2 : window false false false 4 1 [2, 3] 54 2 = true := by
  apply repeatWindows 54 2
  intro i
  fin_cases i <;> decide +kernel

private theorem win_000_0_12 : window false false false 4 1 [2, 3] 0 12 = true :=
  appendWindows (start := 0) (n := 6) (k := 6) win_000_0_6 win_000_6_6

private theorem win_000_12_12 : window false false false 4 1 [2, 3] 12 12 = true :=
  appendWindows (start := 12) (n := 6) (k := 6) win_000_12_6 win_000_18_6

private theorem win_000_24_12 : window false false false 4 1 [2, 3] 24 12 = true :=
  appendWindows (start := 24) (n := 6) (k := 6) win_000_24_6 win_000_30_6

private theorem win_000_36_12 : window false false false 4 1 [2, 3] 36 12 = true :=
  appendWindows (start := 36) (n := 6) (k := 6) win_000_36_6 win_000_42_6

private theorem win_000_48_8 : window false false false 4 1 [2, 3] 48 8 = true :=
  appendWindows (start := 48) (n := 6) (k := 2) win_000_48_6 win_000_54_2

private theorem win_000_0_24 : window false false false 4 1 [2, 3] 0 24 = true :=
  appendWindows (start := 0) (n := 12) (k := 12) win_000_0_12 win_000_12_12

private theorem win_000_24_24 : window false false false 4 1 [2, 3] 24 24 = true :=
  appendWindows (start := 24) (n := 12) (k := 12) win_000_24_12 win_000_36_12

private theorem win_000_0_48 : window false false false 4 1 [2, 3] 0 48 = true :=
  appendWindows (start := 0) (n := 24) (k := 24) win_000_0_24 win_000_24_24

private theorem win_000_0_56 : window false false false 4 1 [2, 3] 0 56 = true :=
  appendWindows (start := 0) (n := 48) (k := 8) win_000_0_48 win_000_48_8

private theorem cnt_001 : (singletonRows false false true 4 1).length ≤ 12 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem win_001_0_6 : window false false true 4 1 [2, 3] 0 6 = true := by
  apply repeatWindows 0 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem win_001_6_6 : window false false true 4 1 [2, 3] 6 6 = true := by
  apply repeatWindows 6 6
  intro i
  fin_cases i <;> decide +kernel

private theorem win_001_0_12 : window false false true 4 1 [2, 3] 0 12 = true :=
  appendWindows (start := 0) (n := 6) (k := 6) win_001_0_6 win_001_6_6

private theorem cnt_010 : (singletonRows false true false 4 1).length ≤ 12 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem win_010_0_6 : window false true false 4 1 [2, 3] 0 6 = true := by
  apply repeatWindows 0 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem win_010_6_6 : window false true false 4 1 [2, 3] 6 6 = true := by
  apply repeatWindows 6 6
  intro i
  fin_cases i <;> decide +kernel

private theorem win_010_0_12 : window false true false 4 1 [2, 3] 0 12 = true :=
  appendWindows (start := 0) (n := 6) (k := 6) win_010_0_6 win_010_6_6

private theorem cnt_011 : (singletonRows false true true 4 1).length ≤ 0 := by decide +kernel

private theorem win_011_0_0 : window false true true 4 1 [2, 3] 0 0 = true := rfl

private theorem cnt_100 : (singletonRows true false false 4 1).length ≤ 12 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem win_100_0_6 : window true false false 4 1 [2, 3] 0 6 = true := by
  apply repeatWindows 0 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem win_100_6_6 : window true false false 4 1 [2, 3] 6 6 = true := by
  apply repeatWindows 6 6
  intro i
  fin_cases i <;> decide +kernel

private theorem win_100_0_12 : window true false false 4 1 [2, 3] 0 12 = true :=
  appendWindows (start := 0) (n := 6) (k := 6) win_100_0_6 win_100_6_6

private theorem cnt_101 : (singletonRows true false true 4 1).length ≤ 0 := by decide +kernel

private theorem win_101_0_0 : window true false true 4 1 [2, 3] 0 0 = true := rfl

private theorem cnt_110 : (singletonRows true true false 4 1).length ≤ 0 := by decide +kernel

private theorem win_110_0_0 : window true true false 4 1 [2, 3] 0 0 = true := rfl

private theorem check_all (a b c : Bool) (h : !(a && b && c) = true) : ∃ n,
    (singletonRows a b c 4 1).length ≤ n ∧ window a b c 4 1 [2, 3] 0 n = true := by
  cases a <;> cases b <;> cases c
  · exact ⟨56, cnt_000, win_000_0_56⟩
  · exact ⟨12, cnt_001, win_001_0_12⟩
  · exact ⟨12, cnt_010, win_010_0_12⟩
  · exact ⟨0, cnt_011, win_011_0_0⟩
  · exact ⟨12, cnt_100, win_100_0_12⟩
  · exact ⟨0, cnt_101, win_101_0_0⟩
  · exact ⟨0, cnt_110, win_110_0_0⟩
  · exact False.elim (by simp at h)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := check_all
