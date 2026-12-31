import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1

/-! Split or verify finite three-block certificate windows. -/

open C00OtherThreeProof_OtherThreeCached (appendWindows repeatWindows)
open private C00OtherThreeProof_OtherThreeCached.window from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
open C00OtherThreeProof_OtherThreeCached (window)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_87_6 : window false false false 3 2 [2, 2, 2] 87 6 = true := by
  apply repeatWindows 87 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_93_6 : window false false false 3 2 [2, 2, 2] 93 6 = true := by
  apply repeatWindows 93 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_99_6 : window false false false 3 2 [2, 2, 2] 99 6 = true := by
  apply repeatWindows 99 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_105_6 : window false false false 3 2 [2, 2, 2] 105 6 = true := by
  apply repeatWindows 105 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_111_6 : window false false false 3 2 [2, 2, 2] 111 6 = true := by
  apply repeatWindows 111 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_117_6 : window false false false 3 2 [2, 2, 2] 117 6 = true := by
  apply repeatWindows 117 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_123_6 : window false false false 3 2 [2, 2, 2] 123 6 = true := by
  apply repeatWindows 123 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_129_1 : window false false false 3 2 [2, 2, 2] 129 1 = true := by
  apply repeatWindows 129 1
  intro i
  fin_cases i <;> decide +kernel

private theorem w0_87_12 : window false false false 3 2 [2, 2, 2] 87 12 = true :=
  appendWindows (start := 87) (n := 6) (k := 6) w0_87_6 w0_93_6

private theorem w0_99_12 : window false false false 3 2 [2, 2, 2] 99 12 = true :=
  appendWindows (start := 99) (n := 6) (k := 6) w0_99_6 w0_105_6

private theorem w0_111_12 : window false false false 3 2 [2, 2, 2] 111 12 = true :=
  appendWindows (start := 111) (n := 6) (k := 6) w0_111_6 w0_117_6

private theorem w0_123_7 : window false false false 3 2 [2, 2, 2] 123 7 = true :=
  appendWindows (start := 123) (n := 6) (k := 1) w0_123_6 w0_129_1

private theorem w0_87_24 : window false false false 3 2 [2, 2, 2] 87 24 = true :=
  appendWindows (start := 87) (n := 12) (k := 12) w0_87_12 w0_99_12

private theorem w0_111_19 : window false false false 3 2 [2, 2, 2] 111 19 = true :=
  appendWindows (start := 111) (n := 12) (k := 7) w0_111_12 w0_123_7

private theorem w0_87_43 : window false false false 3 2 [2, 2, 2] 87 43 = true :=
  appendWindows (start := 87) (n := 24) (k := 19) w0_87_24 w0_111_19

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := w0_87_43
