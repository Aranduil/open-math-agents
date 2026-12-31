import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1

/-! Split or verify finite three-block certificate windows. -/

open C00OtherThreeProof_OtherThreeCached (appendWindows repeatWindows)
open private C00OtherThreeProof_OtherThreeCached.window from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
open C00OtherThreeProof_OtherThreeCached (window)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_0_6 : window false false false 3 2 [2, 2, 2] 0 6 = true := by
  apply repeatWindows 0 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_6_6 : window false false false 3 2 [2, 2, 2] 6 6 = true := by
  apply repeatWindows 6 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_12_6 : window false false false 3 2 [2, 2, 2] 12 6 = true := by
  apply repeatWindows 12 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_18_6 : window false false false 3 2 [2, 2, 2] 18 6 = true := by
  apply repeatWindows 18 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_24_6 : window false false false 3 2 [2, 2, 2] 24 6 = true := by
  apply repeatWindows 24 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_30_6 : window false false false 3 2 [2, 2, 2] 30 6 = true := by
  apply repeatWindows 30 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_36_6 : window false false false 3 2 [2, 2, 2] 36 6 = true := by
  apply repeatWindows 36 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_42_2 : window false false false 3 2 [2, 2, 2] 42 2 = true := by
  apply repeatWindows 42 2
  intro i
  fin_cases i <;> decide +kernel

private theorem w0_0_12 : window false false false 3 2 [2, 2, 2] 0 12 = true :=
  appendWindows (start := 0) (n := 6) (k := 6) w0_0_6 w0_6_6

private theorem w0_12_12 : window false false false 3 2 [2, 2, 2] 12 12 = true :=
  appendWindows (start := 12) (n := 6) (k := 6) w0_12_6 w0_18_6

private theorem w0_24_12 : window false false false 3 2 [2, 2, 2] 24 12 = true :=
  appendWindows (start := 24) (n := 6) (k := 6) w0_24_6 w0_30_6

private theorem w0_36_8 : window false false false 3 2 [2, 2, 2] 36 8 = true :=
  appendWindows (start := 36) (n := 6) (k := 2) w0_36_6 w0_42_2

private theorem w0_0_24 : window false false false 3 2 [2, 2, 2] 0 24 = true :=
  appendWindows (start := 0) (n := 12) (k := 12) w0_0_12 w0_12_12

private theorem w0_24_20 : window false false false 3 2 [2, 2, 2] 24 20 = true :=
  appendWindows (start := 24) (n := 12) (k := 8) w0_24_12 w0_36_8

private theorem w0_0_44 : window false false false 3 2 [2, 2, 2] 0 44 = true :=
  appendWindows (start := 0) (n := 24) (k := 20) w0_0_24 w0_24_20

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := w0_0_44
