import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1

/-! Split or verify finite three-block certificate windows. -/

open C00OtherThreeProof_OtherThreeCached (appendWindows repeatWindows)
open private C00OtherThreeProof_OtherThreeCached.window from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
open C00OtherThreeProof_OtherThreeCached (window)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_44_6 : window false false false 3 2 [2, 2, 2] 44 6 = true := by
  apply repeatWindows 44 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_50_6 : window false false false 3 2 [2, 2, 2] 50 6 = true := by
  apply repeatWindows 50 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_56_6 : window false false false 3 2 [2, 2, 2] 56 6 = true := by
  apply repeatWindows 56 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_62_6 : window false false false 3 2 [2, 2, 2] 62 6 = true := by
  apply repeatWindows 62 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_68_6 : window false false false 3 2 [2, 2, 2] 68 6 = true := by
  apply repeatWindows 68 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_74_6 : window false false false 3 2 [2, 2, 2] 74 6 = true := by
  apply repeatWindows 74 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_80_6 : window false false false 3 2 [2, 2, 2] 80 6 = true := by
  apply repeatWindows 80 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_86_1 : window false false false 3 2 [2, 2, 2] 86 1 = true := by
  apply repeatWindows 86 1
  intro i
  fin_cases i <;> decide +kernel

private theorem w0_44_12 : window false false false 3 2 [2, 2, 2] 44 12 = true :=
  appendWindows (start := 44) (n := 6) (k := 6) w0_44_6 w0_50_6

private theorem w0_56_12 : window false false false 3 2 [2, 2, 2] 56 12 = true :=
  appendWindows (start := 56) (n := 6) (k := 6) w0_56_6 w0_62_6

private theorem w0_68_12 : window false false false 3 2 [2, 2, 2] 68 12 = true :=
  appendWindows (start := 68) (n := 6) (k := 6) w0_68_6 w0_74_6

private theorem w0_80_7 : window false false false 3 2 [2, 2, 2] 80 7 = true :=
  appendWindows (start := 80) (n := 6) (k := 1) w0_80_6 w0_86_1

private theorem w0_44_24 : window false false false 3 2 [2, 2, 2] 44 24 = true :=
  appendWindows (start := 44) (n := 12) (k := 12) w0_44_12 w0_56_12

private theorem w0_68_19 : window false false false 3 2 [2, 2, 2] 68 19 = true :=
  appendWindows (start := 68) (n := 12) (k := 7) w0_68_12 w0_80_7

private theorem w0_44_43 : window false false false 3 2 [2, 2, 2] 44 43 = true :=
  appendWindows (start := 44) (n := 24) (k := 19) w0_44_24 w0_68_19

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := w0_44_43
