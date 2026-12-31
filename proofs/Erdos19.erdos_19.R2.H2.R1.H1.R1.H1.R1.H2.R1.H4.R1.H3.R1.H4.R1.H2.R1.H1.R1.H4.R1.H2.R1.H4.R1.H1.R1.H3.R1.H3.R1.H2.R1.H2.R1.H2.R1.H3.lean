import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-! Check the remaining no-quad layouts with ten or more large blocks. -/

open C00OtherThreeProof_OtherThreeCached (appendWindows repeatWindows)
open private C00OtherThreeProof_OtherThreeKernel.singletonRows C00OtherThreeProof_OtherThreeCached.window from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1

private abbrev singletonRows := C00OtherThreeProof_OtherThreeKernel.singletonRows
private abbrev window := C00OtherThreeProof_OtherThreeCached.window

private theorem q0_s3_000_count : (singletonRows false false false 3 0).length ≤ 30 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem q0_s3_000_0_8 : window false false false 3 0 [2, 2, 2] 0 8 = true := by
  apply repeatWindows 0 8
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem q0_s3_000_8_7 : window false false false 3 0 [2, 2, 2] 8 7 = true := by
  apply repeatWindows 8 7
  intro i
  fin_cases i <;> decide +kernel

private theorem q0_s3_000_0_15 : window false false false 3 0 [2, 2, 2] 0 15 = true :=
  appendWindows (start := 0) (n := 8) (k := 7) q0_s3_000_0_8 q0_s3_000_8_7

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem q0_s3_000_15_8 : window false false false 3 0 [2, 2, 2] 15 8 = true := by
  apply repeatWindows 15 8
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem q0_s3_000_23_7 : window false false false 3 0 [2, 2, 2] 23 7 = true := by
  apply repeatWindows 23 7
  intro i
  fin_cases i <;> decide +kernel

private theorem q0_s3_000_15_15 : window false false false 3 0 [2, 2, 2] 15 15 = true :=
  appendWindows (start := 15) (n := 8) (k := 7) q0_s3_000_15_8 q0_s3_000_23_7

private theorem q0_s3_000_0_30 : window false false false 3 0 [2, 2, 2] 0 30 = true :=
  appendWindows (start := 0) (n := 15) (k := 15) q0_s3_000_0_15 q0_s3_000_15_15

private theorem q0_s3_001_count : (singletonRows false false true 3 0).length ≤ 0 := by decide +kernel

private theorem q0_s3_001_0_0 : window false false true 3 0 [2, 2, 2] 0 0 = true := rfl

private theorem q0_s3_010_count : (singletonRows false true false 3 0).length ≤ 0 := by decide +kernel

private theorem q0_s3_010_0_0 : window false true false 3 0 [2, 2, 2] 0 0 = true := rfl

private theorem q0_s3_011_count : (singletonRows false true true 3 0).length ≤ 0 := by decide +kernel

private theorem q0_s3_011_0_0 : window false true true 3 0 [2, 2, 2] 0 0 = true := rfl

private theorem q0_s3_100_count : (singletonRows true false false 3 0).length ≤ 0 := by decide +kernel

private theorem q0_s3_100_0_0 : window true false false 3 0 [2, 2, 2] 0 0 = true := rfl

private theorem q0_s3_101_count : (singletonRows true false true 3 0).length ≤ 0 := by decide +kernel

private theorem q0_s3_101_0_0 : window true false true 3 0 [2, 2, 2] 0 0 = true := rfl

private theorem q0_s3_110_count : (singletonRows true true false 3 0).length ≤ 0 := by decide +kernel

private theorem q0_s3_110_0_0 : window true true false 3 0 [2, 2, 2] 0 0 = true := rfl

private theorem q0_s3 (a b c : Bool) (h : !(a && b && c) = true) : ∃ n,
    (singletonRows a b c 3 0).length ≤ n ∧ window a b c 3 0 [2, 2, 2] 0 n = true := by
  cases a <;> cases b <;> cases c
  · exact ⟨30, q0_s3_000_count, q0_s3_000_0_30⟩
  · exact ⟨0, q0_s3_001_count, q0_s3_001_0_0⟩
  · exact ⟨0, q0_s3_010_count, q0_s3_010_0_0⟩
  · exact ⟨0, q0_s3_011_count, q0_s3_011_0_0⟩
  · exact ⟨0, q0_s3_100_count, q0_s3_100_0_0⟩
  · exact ⟨0, q0_s3_101_count, q0_s3_101_0_0⟩
  · exact ⟨0, q0_s3_110_count, q0_s3_110_0_0⟩
  · exact False.elim (by simp at h)

private theorem q0_s4_000_count : (singletonRows false false false 4 0).length ≤ 8 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem q0_s4_000_0_8 : window false false false 4 0 [2, 3] 0 8 = true := by
  apply repeatWindows 0 8
  intro i
  fin_cases i <;> decide +kernel

private theorem q0_s4_001_count : (singletonRows false false true 4 0).length ≤ 0 := by decide +kernel

private theorem q0_s4_001_0_0 : window false false true 4 0 [2, 3] 0 0 = true := rfl

private theorem q0_s4_010_count : (singletonRows false true false 4 0).length ≤ 0 := by decide +kernel

private theorem q0_s4_010_0_0 : window false true false 4 0 [2, 3] 0 0 = true := rfl

private theorem q0_s4_011_count : (singletonRows false true true 4 0).length ≤ 0 := by decide +kernel

private theorem q0_s4_011_0_0 : window false true true 4 0 [2, 3] 0 0 = true := rfl

private theorem q0_s4_100_count : (singletonRows true false false 4 0).length ≤ 0 := by decide +kernel

private theorem q0_s4_100_0_0 : window true false false 4 0 [2, 3] 0 0 = true := rfl

private theorem q0_s4_101_count : (singletonRows true false true 4 0).length ≤ 0 := by decide +kernel

private theorem q0_s4_101_0_0 : window true false true 4 0 [2, 3] 0 0 = true := rfl

private theorem q0_s4_110_count : (singletonRows true true false 4 0).length ≤ 0 := by decide +kernel

private theorem q0_s4_110_0_0 : window true true false 4 0 [2, 3] 0 0 = true := rfl

private theorem q0_s4 (a b c : Bool) (h : !(a && b && c) = true) : ∃ n,
    (singletonRows a b c 4 0).length ≤ n ∧ window a b c 4 0 [2, 3] 0 n = true := by
  cases a <;> cases b <;> cases c
  · exact ⟨8, q0_s4_000_count, q0_s4_000_0_8⟩
  · exact ⟨0, q0_s4_001_count, q0_s4_001_0_0⟩
  · exact ⟨0, q0_s4_010_count, q0_s4_010_0_0⟩
  · exact ⟨0, q0_s4_011_count, q0_s4_011_0_0⟩
  · exact ⟨0, q0_s4_100_count, q0_s4_100_0_0⟩
  · exact ⟨0, q0_s4_101_count, q0_s4_101_0_0⟩
  · exact ⟨0, q0_s4_110_count, q0_s4_110_0_0⟩
  · exact False.elim (by simp at h)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := ⟨q0_s3, q0_s4⟩
