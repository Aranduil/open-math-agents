import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1

/-! Verify the packed color tapes in the first prefix set. -/

namespace E19ColorTapeChecks

open private ColorsChecked from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
open private ScanRecord verify set0 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
open private part0_0 part0_1 part0_2 part0_3 part0_4 part0_5 part0_6 part0_7 part0_8 part0_9 part0_10 part0_11 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
open private part0_12 part0_13 part0_14 part0_15 part0_16 part0_17 part0_18 part0_19 part0_20 part0_21 part0_22 part0_23 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
open private part0_24 part0_25 part0_26 part0_27 part0_28 part0_29 part0_30 part0_31 part0_32 part0_33 part0_34 part0_35 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
open private part0_36 part0_37 part0_38 part0_39 part0_40 part0_41 part0_42 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1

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
private theorem c0 : part0_0.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1 : part0_1.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2 : part0_2.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3 : part0_3.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c4 : part0_4.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c5 : part0_5.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c6 : part0_6.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c7 : part0_7.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c8 : part0_8.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c9 : part0_9.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c10 : part0_10.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c11 : part0_11.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c12 : part0_12.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c13 : part0_13.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c14 : part0_14.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c15 : part0_15.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c16 : part0_16.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c17 : part0_17.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c18 : part0_18.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c19 : part0_19.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c20 : part0_20.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c21 : part0_21.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c22 : part0_22.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c23 : part0_23.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c24 : part0_24.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c25 : part0_25.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c26 : part0_26.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c27 : part0_27.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c28 : part0_28.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c29 : part0_29.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c30 : part0_30.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c31 : part0_31.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c32 : part0_32.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c33 : part0_33.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c34 : part0_34.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c35 : part0_35.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c36 : part0_36.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c37 : part0_37.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c38 : part0_38.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c39 : part0_39.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c40 : part0_40.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c41 : part0_41.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c42 : part0_42.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem checked : ColorsChecked set0 :=
  join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (fromAll c0) (fromAll c1)) (fromAll c2)) (fromAll c3)) (fromAll c4)) (fromAll c5)) (fromAll c6)) (fromAll c7)) (fromAll c8)) (fromAll c9)) (fromAll c10)) (fromAll c11)) (fromAll c12)) (fromAll c13)) (fromAll c14)) (fromAll c15)) (fromAll c16)) (fromAll c17)) (fromAll c18)) (fromAll c19)) (fromAll c20)) (fromAll c21)) (fromAll c22)) (fromAll c23)) (fromAll c24)) (fromAll c25)) (fromAll c26)) (fromAll c27)) (fromAll c28)) (fromAll c29)) (fromAll c30)) (fromAll c31)) (fromAll c32)) (fromAll c33)) (fromAll c34)) (fromAll c35)) (fromAll c36)) (fromAll c37)) (fromAll c38)) (fromAll c39)) (fromAll c40)) (fromAll c41)) (fromAll c42)

end E19ColorTapeChecks

open E19ColorTapeChecks

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 :=
  checked
