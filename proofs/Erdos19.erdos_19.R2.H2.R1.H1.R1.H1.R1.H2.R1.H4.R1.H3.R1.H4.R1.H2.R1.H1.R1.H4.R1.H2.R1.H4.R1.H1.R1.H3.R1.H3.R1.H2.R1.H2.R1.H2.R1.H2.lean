import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1

open C00OtherThreeProof_OtherThreeCached (appendWindows repeatWindows)
open private C00OtherThreeProof_OtherThreeKernel.singletonRows C00OtherThreeProof_OtherThreeCached.window from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1

private abbrev singletonRows := C00OtherThreeProof_OtherThreeKernel.singletonRows
private abbrev window := C00OtherThreeProof_OtherThreeCached.window

private theorem q0_s4_000_count : (singletonRows false false false 4 0).length ≤ 8 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem q0_s4_000_0_8 : window false false false 4 0 [2, 2] 0 8 = true := by
  apply repeatWindows 0 8
  intro i
  fin_cases i <;> decide +kernel

private theorem q0_s4_001_count : (singletonRows false false true 4 0).length ≤ 0 := by decide +kernel

private theorem q0_s4_001_0_0 : window false false true 4 0 [2, 2] 0 0 = true := rfl

private theorem q0_s4_010_count : (singletonRows false true false 4 0).length ≤ 0 := by decide +kernel

private theorem q0_s4_010_0_0 : window false true false 4 0 [2, 2] 0 0 = true := rfl

private theorem q0_s4_011_count : (singletonRows false true true 4 0).length ≤ 0 := by decide +kernel

private theorem q0_s4_011_0_0 : window false true true 4 0 [2, 2] 0 0 = true := rfl

private theorem q0_s4_100_count : (singletonRows true false false 4 0).length ≤ 0 := by decide +kernel

private theorem q0_s4_100_0_0 : window true false false 4 0 [2, 2] 0 0 = true := rfl

private theorem q0_s4_101_count : (singletonRows true false true 4 0).length ≤ 0 := by decide +kernel

private theorem q0_s4_101_0_0 : window true false true 4 0 [2, 2] 0 0 = true := rfl

private theorem q0_s4_110_count : (singletonRows true true false 4 0).length ≤ 0 := by decide +kernel

private theorem q0_s4_110_0_0 : window true true false 4 0 [2, 2] 0 0 = true := rfl

private theorem q0_s4 (a b c : Bool) (h : !(a && b && c) = true) : ∃ n,
    (singletonRows a b c 4 0).length ≤ n ∧ window a b c 4 0 [2, 2] 0 n = true := by
  cases a <;> cases b <;> cases c
  · exact ⟨8, q0_s4_000_count, q0_s4_000_0_8⟩
  · exact ⟨0, q0_s4_001_count, q0_s4_001_0_0⟩
  · exact ⟨0, q0_s4_010_count, q0_s4_010_0_0⟩
  · exact ⟨0, q0_s4_011_count, q0_s4_011_0_0⟩
  · exact ⟨0, q0_s4_100_count, q0_s4_100_0_0⟩
  · exact ⟨0, q0_s4_101_count, q0_s4_101_0_0⟩
  · exact ⟨0, q0_s4_110_count, q0_s4_110_0_0⟩
  · exact False.elim (by simp at h)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := q0_s4
