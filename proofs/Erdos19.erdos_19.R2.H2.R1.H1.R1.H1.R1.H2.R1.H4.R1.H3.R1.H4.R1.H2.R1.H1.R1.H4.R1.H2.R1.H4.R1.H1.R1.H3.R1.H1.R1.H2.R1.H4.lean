import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1

open private stepCheck pminCheck antiCheck dp0 dp_3_4_1 dp_3_4_2 dp_3_4_3 dp_3_4_4 dp_3_4_5 tbl5_3_4 Tbl_3_4 checkTblC checkVsTable from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1

namespace SubA1Tbl_3_4
open SubA1Decide

set_option maxHeartbeats 1200000 in
private lemma s01 : stepCheck 3 4 17 dp0 dp_3_4_1 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private lemma s12 : stepCheck 3 4 17 dp_3_4_1 dp_3_4_2 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private lemma s23 : stepCheck 3 4 17 dp_3_4_2 dp_3_4_3 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private lemma s34 : stepCheck 3 4 17 dp_3_4_3 dp_3_4_4 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private lemma s45 : stepCheck 3 4 17 dp_3_4_4 dp_3_4_5 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private lemma pm : pminCheck 17 dp_3_4_5 tbl5_3_4 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private lemma an : antiCheck 17 tbl5_3_4 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private lemma c_ok : checkTblC 3 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private lemma v_ok : checkVsTable = true := by decide +kernel

end SubA1Tbl_3_4

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H4 := by
  open SubA1Tbl_3_4 in
  exact ⟨⟨s01, s12, s23, s34, s45, pm, an⟩, c_ok, v_ok⟩
