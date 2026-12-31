import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1

/-! Split or verify finite three-block certificate windows. -/

open C00OtherThreeProof_OtherThreeCached (appendWindows repeatWindows)
open private C00OtherThreeProof_OtherThreeCached.window from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
open C00OtherThreeProof_OtherThreeCached (window)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_50_6 : window false true false 3 2 [2, 2, 2] 50 6 = true := by
  apply repeatWindows 50 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_56_6 : window false true false 3 2 [2, 2, 2] 56 6 = true := by
  apply repeatWindows 56 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_62_6 : window false true false 3 2 [2, 2, 2] 62 6 = true := by
  apply repeatWindows 62 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_68_6 : window false true false 3 2 [2, 2, 2] 68 6 = true := by
  apply repeatWindows 68 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_74_6 : window false true false 3 2 [2, 2, 2] 74 6 = true := by
  apply repeatWindows 74 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_80_6 : window false true false 3 2 [2, 2, 2] 80 6 = true := by
  apply repeatWindows 80 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_86_6 : window false true false 3 2 [2, 2, 2] 86 6 = true := by
  apply repeatWindows 86 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_92_6 : window false true false 3 2 [2, 2, 2] 92 6 = true := by
  apply repeatWindows 92 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_98_2 : window false true false 3 2 [2, 2, 2] 98 2 = true := by
  apply repeatWindows 98 2
  intro i
  fin_cases i <;> decide +kernel

private theorem w0_50_12 : window false true false 3 2 [2, 2, 2] 50 12 = true :=
  appendWindows (start := 50) (n := 6) (k := 6) w0_50_6 w0_56_6

private theorem w0_62_12 : window false true false 3 2 [2, 2, 2] 62 12 = true :=
  appendWindows (start := 62) (n := 6) (k := 6) w0_62_6 w0_68_6

private theorem w0_74_12 : window false true false 3 2 [2, 2, 2] 74 12 = true :=
  appendWindows (start := 74) (n := 6) (k := 6) w0_74_6 w0_80_6

private theorem w0_86_12 : window false true false 3 2 [2, 2, 2] 86 12 = true :=
  appendWindows (start := 86) (n := 6) (k := 6) w0_86_6 w0_92_6

private theorem w0_50_24 : window false true false 3 2 [2, 2, 2] 50 24 = true :=
  appendWindows (start := 50) (n := 12) (k := 12) w0_50_12 w0_62_12

private theorem w0_74_24 : window false true false 3 2 [2, 2, 2] 74 24 = true :=
  appendWindows (start := 74) (n := 12) (k := 12) w0_74_12 w0_86_12

private theorem w0_50_48 : window false true false 3 2 [2, 2, 2] 50 48 = true :=
  appendWindows (start := 50) (n := 24) (k := 24) w0_50_24 w0_74_24

private theorem w0_50_50 : window false true false 3 2 [2, 2, 2] 50 50 = true :=
  appendWindows (start := 50) (n := 48) (k := 2) w0_50_48 w0_98_2

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := w0_50_50
