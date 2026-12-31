import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1

/-! Verify the packed color tapes in the third prefix set. -/

namespace E19ColorTapeChecks

open private ColorsChecked from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
open private ScanRecord verify set2 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
open private part2_0 part2_1 part2_2 part2_3 part2_4 part2_5 part2_6 part2_7 part2_8 part2_9 part2_10 part2_11 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
open private part2_12 part2_13 part2_14 part2_15 part2_16 part2_17 part2_18 part2_19 part2_20 part2_21 part2_22 part2_23 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
open private part2_24 part2_25 part2_26 part2_27 part2_28 part2_29 part2_30 part2_31 part2_32 part2_33 part2_34 part2_35 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
open private part2_36 part2_37 part2_38 part2_39 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1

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
private theorem c0 : part2_0.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1 : part2_1.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2 : part2_2.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3 : part2_3.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c4 : part2_4.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c5 : part2_5.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c6 : part2_6.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c7 : part2_7.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c8 : part2_8.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c9 : part2_9.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c10 : part2_10.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c11 : part2_11.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c12 : part2_12.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c13 : part2_13.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c14 : part2_14.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c15 : part2_15.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c16 : part2_16.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c17 : part2_17.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c18 : part2_18.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c19 : part2_19.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c20 : part2_20.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c21 : part2_21.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c22 : part2_22.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c23 : part2_23.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c24 : part2_24.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c25 : part2_25.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c26 : part2_26.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c27 : part2_27.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c28 : part2_28.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c29 : part2_29.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c30 : part2_30.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c31 : part2_31.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c32 : part2_32.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c33 : part2_33.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c34 : part2_34.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c35 : part2_35.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c36 : part2_36.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c37 : part2_37.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c38 : part2_38.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c39 : part2_39.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem checked : ColorsChecked set2 :=
  join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (fromAll c0) (fromAll c1)) (fromAll c2)) (fromAll c3)) (fromAll c4)) (fromAll c5)) (fromAll c6)) (fromAll c7)) (fromAll c8)) (fromAll c9)) (fromAll c10)) (fromAll c11)) (fromAll c12)) (fromAll c13)) (fromAll c14)) (fromAll c15)) (fromAll c16)) (fromAll c17)) (fromAll c18)) (fromAll c19)) (fromAll c20)) (fromAll c21)) (fromAll c22)) (fromAll c23)) (fromAll c24)) (fromAll c25)) (fromAll c26)) (fromAll c27)) (fromAll c28)) (fromAll c29)) (fromAll c30)) (fromAll c31)) (fromAll c32)) (fromAll c33)) (fromAll c34)) (fromAll c35)) (fromAll c36)) (fromAll c37)) (fromAll c38)) (fromAll c39)

end E19ColorTapeChecks

open E19ColorTapeChecks

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 :=
  checked
