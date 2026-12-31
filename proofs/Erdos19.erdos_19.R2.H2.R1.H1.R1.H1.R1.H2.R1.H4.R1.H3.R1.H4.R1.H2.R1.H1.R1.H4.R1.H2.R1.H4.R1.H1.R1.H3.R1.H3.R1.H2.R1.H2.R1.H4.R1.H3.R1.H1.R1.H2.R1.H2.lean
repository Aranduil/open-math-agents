import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1

/-! Split or verify finite three-block certificate windows. -/

open C00OtherThreeProof_OtherThreeCached (appendWindows repeatWindows)
open private C00OtherThreeProof_OtherThreeCached.window from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
open C00OtherThreeProof_OtherThreeCached (window)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_173_6 : window false false false 3 2 [2, 2, 2] 173 6 = true := by
  apply repeatWindows 173 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_179_6 : window false false false 3 2 [2, 2, 2] 179 6 = true := by
  apply repeatWindows 179 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_185_6 : window false false false 3 2 [2, 2, 2] 185 6 = true := by
  apply repeatWindows 185 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_191_6 : window false false false 3 2 [2, 2, 2] 191 6 = true := by
  apply repeatWindows 191 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_197_6 : window false false false 3 2 [2, 2, 2] 197 6 = true := by
  apply repeatWindows 197 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_203_6 : window false false false 3 2 [2, 2, 2] 203 6 = true := by
  apply repeatWindows 203 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_209_6 : window false false false 3 2 [2, 2, 2] 209 6 = true := by
  apply repeatWindows 209 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_215_1 : window false false false 3 2 [2, 2, 2] 215 1 = true := by
  apply repeatWindows 215 1
  intro i
  fin_cases i <;> decide +kernel

private theorem w0_173_12 : window false false false 3 2 [2, 2, 2] 173 12 = true :=
  appendWindows (start := 173) (n := 6) (k := 6) w0_173_6 w0_179_6

private theorem w0_185_12 : window false false false 3 2 [2, 2, 2] 185 12 = true :=
  appendWindows (start := 185) (n := 6) (k := 6) w0_185_6 w0_191_6

private theorem w0_197_12 : window false false false 3 2 [2, 2, 2] 197 12 = true :=
  appendWindows (start := 197) (n := 6) (k := 6) w0_197_6 w0_203_6

private theorem w0_209_7 : window false false false 3 2 [2, 2, 2] 209 7 = true :=
  appendWindows (start := 209) (n := 6) (k := 1) w0_209_6 w0_215_1

private theorem w0_173_24 : window false false false 3 2 [2, 2, 2] 173 24 = true :=
  appendWindows (start := 173) (n := 12) (k := 12) w0_173_12 w0_185_12

private theorem w0_197_19 : window false false false 3 2 [2, 2, 2] 197 19 = true :=
  appendWindows (start := 197) (n := 12) (k := 7) w0_197_12 w0_209_7

private theorem w0_173_43 : window false false false 3 2 [2, 2, 2] 173 43 = true :=
  appendWindows (start := 173) (n := 24) (k := 19) w0_173_24 w0_197_19

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := w0_173_43
