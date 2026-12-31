import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H3_R1_H2_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H4.R2.H3.R1.H2.R1.H2. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_p C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H3_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H3_R1_H2_R1.H2
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 0 1 5 994 1 1 0 688450 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 0 1 5 994 1 1 688450 16777216 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 0 1 5 994 2 1 0 16777216 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 0 1 5 994 3 996 0 16777216 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 1 1 0 1 0 1 0 332042 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 1 1 0 1 0 1 332042 332448 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 1 1 0 1 0 1 332448 333320 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 1 1 0 1 0 1 333320 561924 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 1 1 0 1 0 1 561924 594754 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 1 1 0 1 0 1 594754 803114 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 1 1 0 1 0 1 803114 1119748 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 1 1 0 1 0 1 1119748 16777216 = true := by decide +kernel
  have x13 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 1 1 0 1 1 1 0 332550 = true := by decide +kernel
  exact ⟨(C00TwoOnlyBundle_FastKernel.windowFast_split_p 11 2 0 0 1 5 994 1 1 997 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 2 0 0 1 5 994 1 1 0 688450 16777216 x1 x2) (C00TwoOnlyBundle_FastKernel.windowFast_split_p 11 2 0 0 1 5 994 2 1 996 0 16777216 x3 x4)), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 2 0 1 1 0 1 0 1 0 561924 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 2 0 1 1 0 1 0 1 0 332448 561924 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 2 0 1 1 0 1 0 1 0 332042 332448 x5 x6) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 2 0 1 1 0 1 0 1 332448 333320 561924 x7 x8)) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 2 0 1 1 0 1 0 1 561924 803114 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 2 0 1 1 0 1 0 1 561924 594754 803114 x9 x10) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 2 0 1 1 0 1 0 1 803114 1119748 16777216 x11 x12))), x13⟩
