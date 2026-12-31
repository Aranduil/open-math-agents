import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H1_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H4.R2.H4.R1.H1.R1.H1. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_p C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H1_R1.H1
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 0 1 0 1 0 16777216 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 0 1 1 1 0 201160 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 0 1 1 1 201160 229764 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 0 1 1 1 229764 230276 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 0 1 1 1 230276 566020 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 0 1 1 1 566020 594218 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 0 1 1 1 594218 697152 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 0 1 1 1 697152 754496 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 0 1 1 1 754496 16777216 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 0 1 2 1 0 16777216 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 0 1 3 1 0 16777216 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 0 1 4 1 0 16777216 = true := by decide +kernel
  have x13 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 0 1 5 1 0 16777216 = true := by decide +kernel
  exact ⟨(C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 2 0 0 1 0 1 0 1 1 0 16777216 x1 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 0 1 1 1 0 566020 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 0 1 1 1 0 229764 566020 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 0 1 1 1 0 201160 229764 x2 x3) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 0 1 1 1 229764 230276 566020 x4 x5)) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 0 1 1 1 566020 697152 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 0 1 1 1 566020 594218 697152 x6 x7) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 0 1 1 1 697152 754496 16777216 x8 x9)))), (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 2 0 0 1 0 1 2 2 1 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 2 0 0 1 0 1 2 1 1 0 16777216 x10 x11) x12), x13⟩
