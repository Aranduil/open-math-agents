import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1

/-! Verify the packed color tapes in the second prefix set. -/

namespace E19ColorTapeChecks

open private ColorsChecked from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
open private ScanRecord verify set1 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
open private part1_0 part1_1 part1_2 part1_3 part1_4 part1_5 part1_6 part1_7 part1_8 part1_9 part1_10 part1_11 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
open private part1_12 part1_13 part1_14 part1_15 part1_16 part1_17 part1_18 part1_19 part1_20 part1_21 part1_22 part1_23 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
open private part1_24 part1_25 part1_26 part1_27 part1_28 part1_29 part1_30 part1_31 part1_32 part1_33 part1_34 part1_35 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
open private part1_36 part1_37 part1_38 part1_39 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1

private theorem join {a b : List ScanRecord} (ha : ColorsChecked a) (hb : ColorsChecked b) :
    ColorsChecked (a ++ b) := by
  intro r h
  rcases List.mem_append.mp h with h | h
  · exact ha r h
  · exact hb r h

private theorem fromAll {xs : List ScanRecord} (h : xs.all verify = true) : ColorsChecked xs :=
  List.all_eq_true.mp h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c0 : part1_0.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1 : part1_1.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2 : part1_2.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3 : part1_3.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c4 : part1_4.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c5 : part1_5.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c6 : part1_6.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c7 : part1_7.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c8 : part1_8.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c9 : part1_9.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c10 : part1_10.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c11 : part1_11.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c12 : part1_12.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c13 : part1_13.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c14 : part1_14.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c15 : part1_15.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c16 : part1_16.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c17 : part1_17.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c18 : part1_18.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c19 : part1_19.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c20 : part1_20.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c21 : part1_21.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c22 : part1_22.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c23 : part1_23.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c24 : part1_24.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c25 : part1_25.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c26 : part1_26.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c27 : part1_27.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c28 : part1_28.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c29 : part1_29.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c30 : part1_30.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c31 : part1_31.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c32 : part1_32.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c33 : part1_33.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c34 : part1_34.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c35 : part1_35.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c36 : part1_36.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c37 : part1_37.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c38 : part1_38.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c39 : part1_39.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem checked : ColorsChecked set1 :=
  join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (fromAll c0) (fromAll c1)) (fromAll c2)) (fromAll c3)) (fromAll c4)) (fromAll c5)) (fromAll c6)) (fromAll c7)) (fromAll c8)) (fromAll c9)) (fromAll c10)) (fromAll c11)) (fromAll c12)) (fromAll c13)) (fromAll c14)) (fromAll c15)) (fromAll c16)) (fromAll c17)) (fromAll c18)) (fromAll c19)) (fromAll c20)) (fromAll c21)) (fromAll c22)) (fromAll c23)) (fromAll c24)) (fromAll c25)) (fromAll c26)) (fromAll c27)) (fromAll c28)) (fromAll c29)) (fromAll c30)) (fromAll c31)) (fromAll c32)) (fromAll c33)) (fromAll c34)) (fromAll c35)) (fromAll c36)) (fromAll c37)) (fromAll c38)) (fromAll c39)

end E19ColorTapeChecks

open E19ColorTapeChecks

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 :=
  checked
