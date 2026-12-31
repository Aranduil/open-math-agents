import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H1_R1_H4_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H4.R2.H4.R1.H1.R1.H4.R1.H1. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H1_R1_H4_R1.H1 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H1_R1_H4_R1.H1
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 0 1 549393 594216 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 0 1 594216 594694 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 0 1 594694 659780 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 0 1 659780 688900 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 0 1 688900 803114 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 0 1 803114 921874 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 0 1 921874 922386 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 0 1 922386 16777216 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 1 1 0 332038 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 1 1 332038 332066 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 1 1 332066 332192 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 1 1 332192 332576 = true := by decide +kernel
  have x13 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 1 1 332576 333570 = true := by decide +kernel
  have x14 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 1 1 333570 360737 = true := by decide +kernel
  exact ⟨(C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 2 1 0 1 549393 688900 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 2 1 0 1 549393 594694 688900 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 2 1 0 1 549393 594216 594694 x1 x2) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 2 1 0 1 594694 659780 688900 x3 x4)) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 2 1 0 1 688900 921874 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 2 1 0 1 688900 803114 921874 x5 x6) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 2 1 0 1 921874 922386 16777216 x7 x8))), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 2 1 1 1 0 332192 360737 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 2 1 1 1 0 332066 332192 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 2 1 1 1 0 332038 332066 x9 x10) x11) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 2 1 1 1 332192 332576 360737 x12 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 2 1 1 1 332576 333570 360737 x13 x14)))⟩
