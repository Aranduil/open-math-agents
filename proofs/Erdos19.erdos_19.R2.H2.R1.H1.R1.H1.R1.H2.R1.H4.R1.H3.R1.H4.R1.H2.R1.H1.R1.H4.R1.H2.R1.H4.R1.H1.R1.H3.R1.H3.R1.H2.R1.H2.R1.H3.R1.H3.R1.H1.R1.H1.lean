import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1

/-! Split or verify finite three-block certificate windows. -/

open C00OtherThreeProof_OtherThreeCached (appendWindows repeatWindows)
open private C00OtherThreeProof_OtherThreeCached.window from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
open C00OtherThreeProof_OtherThreeCached (window)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_0_6 : window false false false 3 1 [2, 2, 2] 0 6 = true := by
  apply repeatWindows 0 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_6_6 : window false false false 3 1 [2, 2, 2] 6 6 = true := by
  apply repeatWindows 6 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_12_6 : window false false false 3 1 [2, 2, 2] 12 6 = true := by
  apply repeatWindows 12 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_18_6 : window false false false 3 1 [2, 2, 2] 18 6 = true := by
  apply repeatWindows 18 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_24_6 : window false false false 3 1 [2, 2, 2] 24 6 = true := by
  apply repeatWindows 24 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_30_6 : window false false false 3 1 [2, 2, 2] 30 6 = true := by
  apply repeatWindows 30 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_36_6 : window false false false 3 1 [2, 2, 2] 36 6 = true := by
  apply repeatWindows 36 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_42_6 : window false false false 3 1 [2, 2, 2] 42 6 = true := by
  apply repeatWindows 42 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_48_6 : window false false false 3 1 [2, 2, 2] 48 6 = true := by
  apply repeatWindows 48 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_54_6 : window false false false 3 1 [2, 2, 2] 54 6 = true := by
  apply repeatWindows 54 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_60_6 : window false false false 3 1 [2, 2, 2] 60 6 = true := by
  apply repeatWindows 60 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_66_6 : window false false false 3 1 [2, 2, 2] 66 6 = true := by
  apply repeatWindows 66 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_72_3 : window false false false 3 1 [2, 2, 2] 72 3 = true := by
  apply repeatWindows 72 3
  intro i
  fin_cases i <;> decide +kernel

private theorem w0_0_12 : window false false false 3 1 [2, 2, 2] 0 12 = true :=
  appendWindows (start := 0) (n := 6) (k := 6) w0_0_6 w0_6_6

private theorem w0_12_12 : window false false false 3 1 [2, 2, 2] 12 12 = true :=
  appendWindows (start := 12) (n := 6) (k := 6) w0_12_6 w0_18_6

private theorem w0_24_12 : window false false false 3 1 [2, 2, 2] 24 12 = true :=
  appendWindows (start := 24) (n := 6) (k := 6) w0_24_6 w0_30_6

private theorem w0_36_12 : window false false false 3 1 [2, 2, 2] 36 12 = true :=
  appendWindows (start := 36) (n := 6) (k := 6) w0_36_6 w0_42_6

private theorem w0_48_12 : window false false false 3 1 [2, 2, 2] 48 12 = true :=
  appendWindows (start := 48) (n := 6) (k := 6) w0_48_6 w0_54_6

private theorem w0_60_12 : window false false false 3 1 [2, 2, 2] 60 12 = true :=
  appendWindows (start := 60) (n := 6) (k := 6) w0_60_6 w0_66_6

private theorem w0_0_24 : window false false false 3 1 [2, 2, 2] 0 24 = true :=
  appendWindows (start := 0) (n := 12) (k := 12) w0_0_12 w0_12_12

private theorem w0_24_24 : window false false false 3 1 [2, 2, 2] 24 24 = true :=
  appendWindows (start := 24) (n := 12) (k := 12) w0_24_12 w0_36_12

private theorem w0_48_24 : window false false false 3 1 [2, 2, 2] 48 24 = true :=
  appendWindows (start := 48) (n := 12) (k := 12) w0_48_12 w0_60_12

private theorem w0_0_48 : window false false false 3 1 [2, 2, 2] 0 48 = true :=
  appendWindows (start := 0) (n := 24) (k := 24) w0_0_24 w0_24_24

private theorem w0_48_27 : window false false false 3 1 [2, 2, 2] 48 27 = true :=
  appendWindows (start := 48) (n := 24) (k := 3) w0_48_24 w0_72_3

private theorem w0_0_75 : window false false false 3 1 [2, 2, 2] 0 75 = true :=
  appendWindows (start := 0) (n := 48) (k := 27) w0_0_48 w0_48_27

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := w0_0_75
