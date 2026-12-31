import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1

/-! Split or verify finite three-block certificate windows. -/

open C00OtherThreeProof_OtherThreeCached (appendWindows repeatWindows)
open private C00OtherThreeProof_OtherThreeCached.window from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
open C00OtherThreeProof_OtherThreeCached (window)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_216_6 : window false false false 3 2 [2, 2, 2] 216 6 = true := by
  apply repeatWindows 216 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_222_6 : window false false false 3 2 [2, 2, 2] 222 6 = true := by
  apply repeatWindows 222 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_228_6 : window false false false 3 2 [2, 2, 2] 228 6 = true := by
  apply repeatWindows 228 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_234_6 : window false false false 3 2 [2, 2, 2] 234 6 = true := by
  apply repeatWindows 234 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_240_6 : window false false false 3 2 [2, 2, 2] 240 6 = true := by
  apply repeatWindows 240 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_246_6 : window false false false 3 2 [2, 2, 2] 246 6 = true := by
  apply repeatWindows 246 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_252_6 : window false false false 3 2 [2, 2, 2] 252 6 = true := by
  apply repeatWindows 252 6
  intro i
  fin_cases i <;> decide +kernel

private theorem w0_216_12 : window false false false 3 2 [2, 2, 2] 216 12 = true :=
  appendWindows (start := 216) (n := 6) (k := 6) w0_216_6 w0_222_6

private theorem w0_228_12 : window false false false 3 2 [2, 2, 2] 228 12 = true :=
  appendWindows (start := 228) (n := 6) (k := 6) w0_228_6 w0_234_6

private theorem w0_240_12 : window false false false 3 2 [2, 2, 2] 240 12 = true :=
  appendWindows (start := 240) (n := 6) (k := 6) w0_240_6 w0_246_6

private theorem w0_216_24 : window false false false 3 2 [2, 2, 2] 216 24 = true :=
  appendWindows (start := 216) (n := 12) (k := 12) w0_216_12 w0_228_12

private theorem w0_240_18 : window false false false 3 2 [2, 2, 2] 240 18 = true :=
  appendWindows (start := 240) (n := 12) (k := 6) w0_240_12 w0_252_6

private theorem w0_216_42 : window false false false 3 2 [2, 2, 2] 216 42 = true :=
  appendWindows (start := 216) (n := 24) (k := 18) w0_216_24 w0_240_18

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H3 := w0_216_42
