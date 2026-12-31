import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1

/-! Verify the packed color tapes in the fourth prefix set. -/

namespace E19ColorTapeChecks

open private ColorsChecked from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
open private ScanRecord verify set3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
open private part3_0 part3_1 part3_2 part3_3 part3_4 part3_5 part3_6 part3_7 part3_8 part3_9 part3_10 part3_11 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
open private part3_12 part3_13 part3_14 part3_15 part3_16 part3_17 part3_18 part3_19 part3_20 part3_21 part3_22 part3_23 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
open private part3_24 part3_25 part3_26 part3_27 part3_28 part3_29 part3_30 part3_31 part3_32 part3_33 part3_34 part3_35 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
open private part3_36 part3_37 part3_38 part3_39 part3_40 part3_41 part3_42 part3_43 part3_44 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1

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
private theorem c0 : part3_0.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c1 : part3_1.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c2 : part3_2.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c3 : part3_3.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c4 : part3_4.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c5 : part3_5.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c6 : part3_6.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c7 : part3_7.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c8 : part3_8.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c9 : part3_9.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c10 : part3_10.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c11 : part3_11.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c12 : part3_12.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c13 : part3_13.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c14 : part3_14.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c15 : part3_15.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c16 : part3_16.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c17 : part3_17.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c18 : part3_18.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c19 : part3_19.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c20 : part3_20.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c21 : part3_21.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c22 : part3_22.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c23 : part3_23.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c24 : part3_24.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c25 : part3_25.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c26 : part3_26.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c27 : part3_27.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c28 : part3_28.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c29 : part3_29.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c30 : part3_30.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c31 : part3_31.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c32 : part3_32.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c33 : part3_33.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c34 : part3_34.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c35 : part3_35.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c36 : part3_36.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c37 : part3_37.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c38 : part3_38.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c39 : part3_39.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c40 : part3_40.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c41 : part3_41.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c42 : part3_42.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c43 : part3_43.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c44 : part3_44.all verify = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem checked : ColorsChecked set3 :=
  join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (fromAll c0) (fromAll c1)) (fromAll c2)) (fromAll c3)) (fromAll c4)) (fromAll c5)) (fromAll c6)) (fromAll c7)) (fromAll c8)) (fromAll c9)) (fromAll c10)) (fromAll c11)) (fromAll c12)) (fromAll c13)) (fromAll c14)) (fromAll c15)) (fromAll c16)) (fromAll c17)) (fromAll c18)) (fromAll c19)) (fromAll c20)) (fromAll c21)) (fromAll c22)) (fromAll c23)) (fromAll c24)) (fromAll c25)) (fromAll c26)) (fromAll c27)) (fromAll c28)) (fromAll c29)) (fromAll c30)) (fromAll c31)) (fromAll c32)) (fromAll c33)) (fromAll c34)) (fromAll c35)) (fromAll c36)) (fromAll c37)) (fromAll c38)) (fromAll c39)) (fromAll c40)) (fromAll c41)) (fromAll c42)) (fromAll c43)) (fromAll c44)

end E19ColorTapeChecks

open E19ColorTapeChecks

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 :=
  checked
