import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H2_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R2.H3.R1.H2.R1.H3. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_p C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H2_R1.H3 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H2_R1.H3
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 2 1 397574 397700 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 2 1 397700 398208 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 2 1 398208 16777216 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 3 996 0 332418 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 3 996 332418 333568 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 3 996 333568 361090 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 3 996 361090 16777216 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 3 1 0 1 0 565537 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 3 1 0 1 565537 594216 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 3 1 0 1 594216 660228 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 3 1 0 1 660228 16777216 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 3 1 1 1 0 332548 = true := by decide +kernel
  have x13 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 3 1 1 1 332548 360834 = true := by decide +kernel
  have x14 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 3 1 1 1 360834 361220 = true := by decide +kernel
  have x15 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 3 1 1 1 361220 16777216 = true := by decide +kernel
  have x16 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 3 1 2 997 0 16777216 = true := by decide +kernel
  exact ⟨x1, (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 2 1 2 1 397700 398208 16777216 x2 x3), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 2 1 3 996 0 333568 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 2 1 3 996 0 332418 333568 x4 x5) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 2 1 3 996 333568 361090 16777216 x6 x7)), (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 1 0 0 1 3 1 0 1 998 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 3 1 0 1 0 594216 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 3 1 0 1 0 565537 594216 x8 x9) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 3 1 0 1 594216 660228 16777216 x10 x11)) (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 1 0 0 1 3 1 1 1 997 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 3 1 1 1 0 360834 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 3 1 1 1 0 332548 360834 x12 x13) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 3 1 1 1 360834 361220 16777216 x14 x15)) x16))⟩
