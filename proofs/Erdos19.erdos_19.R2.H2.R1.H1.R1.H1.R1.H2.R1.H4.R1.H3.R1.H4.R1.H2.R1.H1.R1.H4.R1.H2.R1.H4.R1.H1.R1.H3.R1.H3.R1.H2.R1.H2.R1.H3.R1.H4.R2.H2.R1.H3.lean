import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H2_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R2.H2.R1.H3. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_p C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H2_R1.H3 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H2_R1.H3
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 11 1 0 1 1 0 1 0 1 0 332322 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 11 1 0 1 1 0 1 0 1 332322 333346 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 11 1 0 1 1 0 1 0 1 333346 594698 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 11 1 0 1 1 0 1 0 1 594698 16777216 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 11 1 0 1 1 0 1 1 1 0 332450 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 11 1 0 1 1 0 1 1 1 332450 459018 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 11 1 0 1 1 0 1 1 1 459018 467585 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 11 1 0 1 1 0 1 1 1 467585 16777216 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 11 1 0 1 1 0 1 2 1 0 459524 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 11 1 0 1 1 0 1 2 1 459524 16777216 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 11 1 0 1 1 0 1 3 996 0 16777216 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 11 1 0 1 1 1 1 0 1 0 201480 = true := by decide +kernel
  exact ⟨(C00TwoOnlyBundle_FastKernel.windowFast_split_p 11 1 0 1 1 0 1 0 1 998 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 1 0 1 1 0 1 0 1 0 333346 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 1 0 1 1 0 1 0 1 0 332322 333346 x1 x2) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 1 0 1 1 0 1 0 1 333346 594698 16777216 x3 x4)) (C00TwoOnlyBundle_FastKernel.windowFast_split_p 11 1 0 1 1 0 1 1 1 997 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 1 0 1 1 0 1 1 1 0 459018 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 1 0 1 1 0 1 1 1 0 332450 459018 x5 x6) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 1 0 1 1 0 1 1 1 459018 467585 16777216 x7 x8)) (C00TwoOnlyBundle_FastKernel.windowFast_split_p 11 1 0 1 1 0 1 2 1 996 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 1 0 1 1 0 1 2 1 0 459524 16777216 x9 x10) x11))), x12⟩
