import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H3_R1_H1_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H4.R2.H3.R1.H1.R1.H3. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_p C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H3_R1_H1_R1.H3 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H3_R1_H1_R1.H3
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 0 1 2 1 1 1 426758 659986 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 0 1 2 1 1 1 659986 16777216 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 0 1 2 1 2 1 0 398598 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 0 1 2 1 2 1 398598 426881 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 0 1 2 1 2 1 426881 623456 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 0 1 2 1 2 1 623456 16777216 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 0 1 2 1 3 1 0 594466 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 0 1 2 1 3 1 594466 16777216 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 0 1 2 1 4 1 0 16777216 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 0 1 2 1 5 994 0 16777216 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 0 1 3 1 0 1 0 566080 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 0 1 3 1 0 1 566080 16777216 = true := by decide +kernel
  have x13 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 0 1 3 1 1 1 0 426754 = true := by decide +kernel
  exact ⟨(C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 2 0 0 1 2 1 1 1 426758 659986 16777216 x1 x2), (C00TwoOnlyBundle_FastKernel.windowFast_split_p 11 2 0 0 1 2 1 2 1 996 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 2 0 0 1 2 1 2 1 0 426881 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 2 0 0 1 2 1 2 1 0 398598 426881 x3 x4) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 2 0 0 1 2 1 2 1 426881 623456 16777216 x5 x6)) (C00TwoOnlyBundle_FastKernel.windowFast_split_p 11 2 0 0 1 2 1 3 1 995 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 2 0 0 1 2 1 3 1 0 594466 16777216 x7 x8) (C00TwoOnlyBundle_FastKernel.windowFast_split_p 11 2 0 0 1 2 1 4 1 994 0 16777216 x9 x10))), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 2 0 0 1 3 1 0 1 0 566080 16777216 x11 x12), x13⟩
