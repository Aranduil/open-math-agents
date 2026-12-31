import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H4_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R2.H3.R1.H4.R1.H4. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_i1 C00TwoOnlyBundle_FastKernel.windowFast_split_p C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H4_R1.H4 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H4_R1.H4
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 2 1 2 997 0 1 1184266 16777216 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 2 1 2 997 1 998 0 660048 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 2 1 2 997 1 998 660048 688658 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 2 1 2 997 1 998 688658 688898 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 2 1 2 997 1 998 688898 16777216 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 3 996 0 1 0 1 0 594272 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 3 996 0 1 0 1 594272 594752 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 3 996 0 1 0 1 594752 16777216 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 3 996 0 1 1 998 0 561760 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 3 996 0 1 1 998 561760 16777216 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 3 996 1 998 0 1 0 332298 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 3 996 1 998 0 1 332298 332546 = true := by decide +kernel
  have x13 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 3 996 1 998 0 1 332546 333440 = true := by decide +kernel
  have x14 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 3 996 1 998 0 1 333440 16777216 = true := by decide +kernel
  have x15 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 3 996 1 998 1 998 0 16777216 = true := by decide +kernel
  exact ⟨x1, (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 2 1 2 997 1 998 0 688658 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 2 1 2 997 1 998 0 660048 688658 x2 x3) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 2 1 2 997 1 998 688658 688898 16777216 x4 x5)), (C00TwoOnlyBundle_FastKernel.windowFast_split_i1 12 1 0 3 996 0 1 998 0 999 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 1 0 3 996 0 1 0 1 998 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 3 996 0 1 0 1 0 594272 16777216 x6 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 3 996 0 1 0 1 594272 594752 16777216 x7 x8)) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 3 996 0 1 1 998 0 561760 16777216 x9 x10)) (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 1 0 3 996 1 998 0 1 998 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 3 996 1 998 0 1 0 332546 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 3 996 1 998 0 1 0 332298 332546 x11 x12) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 3 996 1 998 0 1 332546 333440 16777216 x13 x14)) x15))⟩
