import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1

/-! Split or verify finite three-block certificate windows. -/

open C00OtherThreeProof_OtherThreeCached (appendWindows repeatWindows)
open private C00OtherThreeProof_OtherThreeCached.window from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
open C00OtherThreeProof_OtherThreeCached (window)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_42_6 : window false true true 3 2 [2, 2, 2] 42 6 = true := by
  apply repeatWindows 42 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_48_6 : window false true true 3 2 [2, 2, 2] 48 6 = true := by
  apply repeatWindows 48 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_54_6 : window false true true 3 2 [2, 2, 2] 54 6 = true := by
  apply repeatWindows 54 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_60_6 : window false true true 3 2 [2, 2, 2] 60 6 = true := by
  apply repeatWindows 60 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_66_6 : window false true true 3 2 [2, 2, 2] 66 6 = true := by
  apply repeatWindows 66 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_72_6 : window false true true 3 2 [2, 2, 2] 72 6 = true := by
  apply repeatWindows 72 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_78_6 : window false true true 3 2 [2, 2, 2] 78 6 = true := by
  apply repeatWindows 78 6
  intro i
  fin_cases i <;> decide +kernel

private theorem w0_42_12 : window false true true 3 2 [2, 2, 2] 42 12 = true :=
  appendWindows (start := 42) (n := 6) (k := 6) w0_42_6 w0_48_6

private theorem w0_54_12 : window false true true 3 2 [2, 2, 2] 54 12 = true :=
  appendWindows (start := 54) (n := 6) (k := 6) w0_54_6 w0_60_6

private theorem w0_66_12 : window false true true 3 2 [2, 2, 2] 66 12 = true :=
  appendWindows (start := 66) (n := 6) (k := 6) w0_66_6 w0_72_6

private theorem w0_42_24 : window false true true 3 2 [2, 2, 2] 42 24 = true :=
  appendWindows (start := 42) (n := 12) (k := 12) w0_42_12 w0_54_12

private theorem w0_66_18 : window false true true 3 2 [2, 2, 2] 66 18 = true :=
  appendWindows (start := 66) (n := 12) (k := 6) w0_66_12 w0_78_6

private theorem w0_42_42 : window false true true 3 2 [2, 2, 2] 42 42 = true :=
  appendWindows (start := 42) (n := 24) (k := 18) w0_42_24 w0_66_18

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := w0_42_42
