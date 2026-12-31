import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1

open private stepCheck pminCheck antiCheck dp0 dp_2_1_1 dp_2_1_2 dp_2_1_3 dp_2_1_4 dp_2_1_5 tbl5_2_1 Tbl_2_1 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1

namespace SubA1Tbl_2_1
open SubA1Decide

set_option maxHeartbeats 1200000 in
private lemma s01 : stepCheck 2 1 5 dp0 dp_2_1_1 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private lemma s12 : stepCheck 2 1 5 dp_2_1_1 dp_2_1_2 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private lemma s23 : stepCheck 2 1 5 dp_2_1_2 dp_2_1_3 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private lemma s34 : stepCheck 2 1 5 dp_2_1_3 dp_2_1_4 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private lemma s45 : stepCheck 2 1 5 dp_2_1_4 dp_2_1_5 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private lemma pm : pminCheck 5 dp_2_1_5 tbl5_2_1 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private lemma an : antiCheck 5 tbl5_2_1 = true := by decide +kernel

end SubA1Tbl_2_1

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  open SubA1Tbl_2_1 in
  exact ⟨s01, s12, s23, s34, s45, pm, an⟩
