import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1

/-! Split or verify finite three-block certificate windows. -/

open C00OtherThreeProof_OtherThreeCached (appendWindows repeatWindows)
open private C00OtherThreeProof_OtherThreeCached.window from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
open C00OtherThreeProof_OtherThreeCached (window)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_25_6 : window false true false 3 1 [2, 2, 2] 25 6 = true := by
  apply repeatWindows 25 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_31_6 : window false true false 3 1 [2, 2, 2] 31 6 = true := by
  apply repeatWindows 31 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_37_6 : window false true false 3 1 [2, 2, 2] 37 6 = true := by
  apply repeatWindows 37 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_43_6 : window false true false 3 1 [2, 2, 2] 43 6 = true := by
  apply repeatWindows 43 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_49_1 : window false true false 3 1 [2, 2, 2] 49 1 = true := by
  apply repeatWindows 49 1
  intro i
  fin_cases i <;> decide +kernel

private theorem w0_25_12 : window false true false 3 1 [2, 2, 2] 25 12 = true :=
  appendWindows (start := 25) (n := 6) (k := 6) w0_25_6 w0_31_6

private theorem w0_37_12 : window false true false 3 1 [2, 2, 2] 37 12 = true :=
  appendWindows (start := 37) (n := 6) (k := 6) w0_37_6 w0_43_6

private theorem w0_25_24 : window false true false 3 1 [2, 2, 2] 25 24 = true :=
  appendWindows (start := 25) (n := 12) (k := 12) w0_25_12 w0_37_12

private theorem w0_25_25 : window false true false 3 1 [2, 2, 2] 25 25 = true :=
  appendWindows (start := 25) (n := 24) (k := 1) w0_25_24 w0_49_1

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w1_0_6 : window true false false 3 1 [2, 2, 2] 0 6 = true := by
  apply repeatWindows 0 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w1_6_6 : window true false false 3 1 [2, 2, 2] 6 6 = true := by
  apply repeatWindows 6 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w1_12_6 : window true false false 3 1 [2, 2, 2] 12 6 = true := by
  apply repeatWindows 12 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w1_18_6 : window true false false 3 1 [2, 2, 2] 18 6 = true := by
  apply repeatWindows 18 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w1_24_6 : window true false false 3 1 [2, 2, 2] 24 6 = true := by
  apply repeatWindows 24 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w1_30_6 : window true false false 3 1 [2, 2, 2] 30 6 = true := by
  apply repeatWindows 30 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w1_36_6 : window true false false 3 1 [2, 2, 2] 36 6 = true := by
  apply repeatWindows 36 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w1_42_6 : window true false false 3 1 [2, 2, 2] 42 6 = true := by
  apply repeatWindows 42 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w1_48_2 : window true false false 3 1 [2, 2, 2] 48 2 = true := by
  apply repeatWindows 48 2
  intro i
  fin_cases i <;> decide +kernel

private theorem w1_0_12 : window true false false 3 1 [2, 2, 2] 0 12 = true :=
  appendWindows (start := 0) (n := 6) (k := 6) w1_0_6 w1_6_6

private theorem w1_12_12 : window true false false 3 1 [2, 2, 2] 12 12 = true :=
  appendWindows (start := 12) (n := 6) (k := 6) w1_12_6 w1_18_6

private theorem w1_24_12 : window true false false 3 1 [2, 2, 2] 24 12 = true :=
  appendWindows (start := 24) (n := 6) (k := 6) w1_24_6 w1_30_6

private theorem w1_36_12 : window true false false 3 1 [2, 2, 2] 36 12 = true :=
  appendWindows (start := 36) (n := 6) (k := 6) w1_36_6 w1_42_6

private theorem w1_0_24 : window true false false 3 1 [2, 2, 2] 0 24 = true :=
  appendWindows (start := 0) (n := 12) (k := 12) w1_0_12 w1_12_12

private theorem w1_24_24 : window true false false 3 1 [2, 2, 2] 24 24 = true :=
  appendWindows (start := 24) (n := 12) (k := 12) w1_24_12 w1_36_12

private theorem w1_0_48 : window true false false 3 1 [2, 2, 2] 0 48 = true :=
  appendWindows (start := 0) (n := 24) (k := 24) w1_0_24 w1_24_24

private theorem w1_0_50 : window true false false 3 1 [2, 2, 2] 0 50 = true :=
  appendWindows (start := 0) (n := 48) (k := 2) w1_0_48 w1_48_2

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H4 := ⟨w0_25_25, w1_0_50⟩
