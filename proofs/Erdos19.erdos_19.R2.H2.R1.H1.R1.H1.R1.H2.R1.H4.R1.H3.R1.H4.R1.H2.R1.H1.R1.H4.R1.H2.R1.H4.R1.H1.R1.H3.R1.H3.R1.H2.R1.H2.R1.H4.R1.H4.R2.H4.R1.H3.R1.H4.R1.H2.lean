import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H3_R1_H4_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H4.R2.H4.R1.H3.R1.H4.R1.H2. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_p C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H3_R1_H4_R1.H2 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H3_R1_H4_R1.H2
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 0 1 1 1 426754 426768 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 0 1 1 1 426768 1090144 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 0 1 1 1 1090144 16777216 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 0 1 2 1 0 459274 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 0 1 2 1 459274 16777216 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 0 1 3 1 0 16777216 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 0 1 4 1 0 1090128 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 0 1 4 1 1090128 16777216 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 0 1 5 1 0 16777216 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 0 1 6 1 0 304768 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 0 1 6 1 304768 16777216 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 0 1 7 992 0 16777216 = true := by decide +kernel
  have x13 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 1 1 0 1 0 172432 = true := by decide +kernel
  have x14 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 1 1 0 1 172432 172804 = true := by decide +kernel
  have x15 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 1 1 0 1 172804 287496 = true := by decide +kernel
  exact ⟨x1, (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 2 1 0 1 1 1 426768 1090144 16777216 x2 x3), (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 2 0 2 1 0 1 2 3 994 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 2 0 2 1 0 1 2 1 2 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 2 1 0 1 2 1 0 459274 16777216 x4 x5) (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 2 0 2 1 0 1 3 1 1 0 16777216 x6 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 2 1 0 1 4 1 0 1090128 16777216 x7 x8))) (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 2 0 2 1 0 1 5 1 993 0 16777216 x9 (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 2 0 2 1 0 1 6 1 992 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 2 1 0 1 6 1 0 304768 16777216 x10 x11) x12))), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 2 1 1 1 0 1 0 172432 172804 x13 x14), x15⟩
