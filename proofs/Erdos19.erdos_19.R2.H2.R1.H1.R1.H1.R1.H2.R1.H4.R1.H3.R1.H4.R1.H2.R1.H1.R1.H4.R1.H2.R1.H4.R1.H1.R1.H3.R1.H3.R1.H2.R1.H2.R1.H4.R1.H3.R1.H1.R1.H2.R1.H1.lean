import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1

/-! Split or verify finite three-block certificate windows. -/

open C00OtherThreeProof_OtherThreeCached (appendWindows repeatWindows)
open private C00OtherThreeProof_OtherThreeCached.window from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
open C00OtherThreeProof_OtherThreeCached (window)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_130_6 : window false false false 3 2 [2, 2, 2] 130 6 = true := by
  apply repeatWindows 130 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_136_6 : window false false false 3 2 [2, 2, 2] 136 6 = true := by
  apply repeatWindows 136 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_142_6 : window false false false 3 2 [2, 2, 2] 142 6 = true := by
  apply repeatWindows 142 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_148_6 : window false false false 3 2 [2, 2, 2] 148 6 = true := by
  apply repeatWindows 148 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_154_6 : window false false false 3 2 [2, 2, 2] 154 6 = true := by
  apply repeatWindows 154 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_160_6 : window false false false 3 2 [2, 2, 2] 160 6 = true := by
  apply repeatWindows 160 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_166_6 : window false false false 3 2 [2, 2, 2] 166 6 = true := by
  apply repeatWindows 166 6
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
private theorem w0_172_1 : window false false false 3 2 [2, 2, 2] 172 1 = true := by
  apply repeatWindows 172 1
  intro i
  fin_cases i <;> decide +kernel

private theorem w0_130_12 : window false false false 3 2 [2, 2, 2] 130 12 = true :=
  appendWindows (start := 130) (n := 6) (k := 6) w0_130_6 w0_136_6

private theorem w0_142_12 : window false false false 3 2 [2, 2, 2] 142 12 = true :=
  appendWindows (start := 142) (n := 6) (k := 6) w0_142_6 w0_148_6

private theorem w0_154_12 : window false false false 3 2 [2, 2, 2] 154 12 = true :=
  appendWindows (start := 154) (n := 6) (k := 6) w0_154_6 w0_160_6

private theorem w0_166_7 : window false false false 3 2 [2, 2, 2] 166 7 = true :=
  appendWindows (start := 166) (n := 6) (k := 1) w0_166_6 w0_172_1

private theorem w0_130_24 : window false false false 3 2 [2, 2, 2] 130 24 = true :=
  appendWindows (start := 130) (n := 12) (k := 12) w0_130_12 w0_142_12

private theorem w0_154_19 : window false false false 3 2 [2, 2, 2] 154 19 = true :=
  appendWindows (start := 154) (n := 12) (k := 7) w0_154_12 w0_166_7

private theorem w0_130_43 : window false false false 3 2 [2, 2, 2] 130 43 = true :=
  appendWindows (start := 130) (n := 24) (k := 19) w0_130_24 w0_154_19

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := w0_130_43
