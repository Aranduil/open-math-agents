import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1

/-! Split or verify finite three-block certificate windows. -/

open C00OtherThreeProof_OtherThreeCached (appendWindows repeatWindows)
open private C00OtherThreeProof_OtherThreeCached.window from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
open C00OtherThreeProof_OtherThreeCached (window)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_100_6 : window false false true 3 2 [2, 2, 2] 100 6 = true := by
  apply repeatWindows 100 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_106_6 : window false false true 3 2 [2, 2, 2] 106 6 = true := by
  apply repeatWindows 106 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_112_6 : window false false true 3 2 [2, 2, 2] 112 6 = true := by
  apply repeatWindows 112 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_118_6 : window false false true 3 2 [2, 2, 2] 118 6 = true := by
  apply repeatWindows 118 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_124_6 : window false false true 3 2 [2, 2, 2] 124 6 = true := by
  apply repeatWindows 124 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_130_6 : window false false true 3 2 [2, 2, 2] 130 6 = true := by
  apply repeatWindows 130 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_136_6 : window false false true 3 2 [2, 2, 2] 136 6 = true := by
  apply repeatWindows 136 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_142_6 : window false false true 3 2 [2, 2, 2] 142 6 = true := by
  apply repeatWindows 142 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_148_2 : window false false true 3 2 [2, 2, 2] 148 2 = true := by
  apply repeatWindows 148 2
  intro i
  fin_cases i <;> decide +kernel

private theorem w0_100_12 : window false false true 3 2 [2, 2, 2] 100 12 = true :=
  appendWindows (start := 100) (n := 6) (k := 6) w0_100_6 w0_106_6

private theorem w0_112_12 : window false false true 3 2 [2, 2, 2] 112 12 = true :=
  appendWindows (start := 112) (n := 6) (k := 6) w0_112_6 w0_118_6

private theorem w0_124_12 : window false false true 3 2 [2, 2, 2] 124 12 = true :=
  appendWindows (start := 124) (n := 6) (k := 6) w0_124_6 w0_130_6

private theorem w0_136_12 : window false false true 3 2 [2, 2, 2] 136 12 = true :=
  appendWindows (start := 136) (n := 6) (k := 6) w0_136_6 w0_142_6

private theorem w0_100_24 : window false false true 3 2 [2, 2, 2] 100 24 = true :=
  appendWindows (start := 100) (n := 12) (k := 12) w0_100_12 w0_112_12

private theorem w0_124_24 : window false false true 3 2 [2, 2, 2] 124 24 = true :=
  appendWindows (start := 124) (n := 12) (k := 12) w0_124_12 w0_136_12

private theorem w0_100_48 : window false false true 3 2 [2, 2, 2] 100 48 = true :=
  appendWindows (start := 100) (n := 24) (k := 24) w0_100_24 w0_124_24

private theorem w0_100_50 : window false false true 3 2 [2, 2, 2] 100 50 = true :=
  appendWindows (start := 100) (n := 48) (k := 2) w0_100_48 w0_148_2

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := w0_100_50
