import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H1_R1_H4_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H1_R1_H4_R1.H2 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H1_R1_H4_R1.H2
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 1 1 360737 360966 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 1 1 360966 361220 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 1 1 361220 361344 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 1 1 361344 369025 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 1 1 369025 369537 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 1 1 369537 16777216 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 2 1 0 287009 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 2 1 287009 397574 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 2 1 397574 397698 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 2 1 397698 398086 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 2 1 398086 399106 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 2 1 399106 1118790 = true := by decide +kernel
  have x13 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 2 1 1118790 1327634 = true := by decide +kernel
  have x14 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 2 1 1327634 16777216 = true := by decide +kernel
  have x15 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 3 996 0 332042 = true := by decide +kernel
  exact ⟨(C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 2 1 1 1 360737 361344 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 2 1 1 1 360737 360966 361344 x1 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 2 1 1 1 360966 361220 361344 x2 x3)) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 2 1 1 1 361344 369537 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 2 1 1 1 361344 369025 369537 x4 x5) x6)), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 2 1 2 1 0 398086 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 2 1 2 1 0 397574 398086 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 2 1 2 1 0 287009 397574 x7 x8) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 2 1 2 1 397574 397698 398086 x9 x10)) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 2 1 2 1 398086 1118790 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 2 1 2 1 398086 399106 1118790 x11 x12) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 2 1 2 1 1118790 1327634 16777216 x13 x14))), x15⟩
