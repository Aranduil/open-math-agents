import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1

/-! SubA2 c0=1 trivial leaf: 8 <= Lm via suba2_extract_frame + suba2_c01_lm_ge_8. -/

open private csz from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private SubA2Frame SubA2Frame.i3 SubA2Frame.hTxc suba2_extract_frame suba2_c01_lm_ge_8
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro L M hL hM h9 hno6 c hc hbal hpos hr6 hnoA0 hb0 A hA hmin x hrx hac htd T0 hxT0 hc1 _ hlt8
  obtain ⟨F, hFT⟩ := suba2_extract_frame hL hM hA hrx hac htd T0 hxT0
  have hcsz : csz c (SubA2Frame.i3 F) = 1 := by rw [← SubA2Frame.hTxc F, hFT]; exact hc1
  have hge8 := suba2_c01_lm_ge_8 hL hM hno6 hc hbal hpos F hcsz
  omega
