import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H4_R1_H4_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H4.R2.H4.R1.H4.R1.H4.R1.H2. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_i1 C00TwoOnlyBundle_FastKernel.windowFast_split_p C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H4_R1_H4_R1.H2 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H4_R1_H4_R1.H2
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 3 996 1 1 0 1 561938 1070736 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 3 996 1 1 0 1 1070736 16777216 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 3 996 1 1 1 1 0 16777216 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 3 996 1 1 2 1 0 332834 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 3 996 1 1 2 1 332834 16777216 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 3 996 1 1 3 996 0 16777216 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 3 996 2 1 0 1 0 336641 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 3 996 2 1 0 1 336641 566032 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 3 996 2 1 0 1 566032 1118850 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 3 996 2 1 0 1 1118850 16777216 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 3 996 2 1 1 998 0 16777216 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 3 996 3 996 0 1 0 332930 = true := by decide +kernel
  have x13 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 3 996 3 996 0 1 332930 333344 = true := by decide +kernel
  have x14 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 3 996 3 996 0 1 333344 16777216 = true := by decide +kernel
  have x15 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 3 996 3 996 1 998 0 16777216 = true := by decide +kernel
  exact ⟨(C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 3 996 1 1 0 1 561938 1070736 16777216 x1 x2), (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 2 0 3 996 1 1 1 1 997 0 16777216 x3 (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 2 0 3 996 1 1 2 1 996 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 3 996 1 1 2 1 0 332834 16777216 x4 x5) x6)), (C00TwoOnlyBundle_FastKernel.windowFast_split_i1 12 2 0 3 996 2 1 996 0 999 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 2 0 3 996 2 1 0 1 998 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 3 996 2 1 0 1 0 566032 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 3 996 2 1 0 1 0 336641 566032 x7 x8) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 3 996 2 1 0 1 566032 1118850 16777216 x9 x10)) x11) (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 2 0 3 996 3 996 0 1 998 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 3 996 3 996 0 1 0 332930 16777216 x12 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 3 996 3 996 0 1 332930 333344 16777216 x13 x14)) x15))⟩
