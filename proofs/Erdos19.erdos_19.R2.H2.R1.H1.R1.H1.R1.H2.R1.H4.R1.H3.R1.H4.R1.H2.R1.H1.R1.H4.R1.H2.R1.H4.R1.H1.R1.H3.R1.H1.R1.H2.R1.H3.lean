import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1

open private stepCheck pminCheck antiCheck dp0 dp_3_3_1 dp_3_3_2 dp_3_3_3 dp_3_3_4 dp_3_3_5 tbl5_3_3 Tbl_3_3 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1

namespace SubA1Tbl_3_3
open SubA1Decide

set_option maxHeartbeats 1200000 in
private lemma s01 : stepCheck 3 3 15 dp0 dp_3_3_1 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private lemma s12 : stepCheck 3 3 15 dp_3_3_1 dp_3_3_2 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private lemma s23 : stepCheck 3 3 15 dp_3_3_2 dp_3_3_3 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private lemma s34 : stepCheck 3 3 15 dp_3_3_3 dp_3_3_4 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private lemma s45 : stepCheck 3 3 15 dp_3_3_4 dp_3_3_5 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private lemma pm : pminCheck 15 dp_3_3_5 tbl5_3_3 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private lemma an : antiCheck 15 tbl5_3_3 = true := by decide +kernel

end SubA1Tbl_3_3

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
  open SubA1Tbl_3_3 in
  exact ⟨s01, s12, s23, s34, s45, pm, an⟩
