import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H1_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R2.H3.R1.H1.R1.H3. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_p C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H1_R1.H3 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H1_R1.H3
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 0 1 631616 672026 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 0 1 672026 672514 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 0 1 672514 688705 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 0 1 688705 697152 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 0 1 697152 790808 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 0 1 790808 791046 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 0 1 791046 950546 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 0 1 950546 951042 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 0 1 951042 951056 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 0 1 951056 1146978 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 0 1 1146978 1577514 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 0 1 1577514 16777216 = true := by decide +kernel
  have x13 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 1 1 0 16777216 = true := by decide +kernel
  have x14 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 2 1 0 16777216 = true := by decide +kernel
  have x15 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 3 1 0 426258 = true := by decide +kernel
  exact ⟨(C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 1 1 0 1 631616 672514 697152 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 1 1 0 1 631616 672026 672514 x1 x2) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 1 1 0 1 672514 688705 697152 x3 x4)), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 1 1 0 1 697152 951042 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 1 1 0 1 697152 791046 951042 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 1 1 0 1 697152 790808 791046 x5 x6) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 1 1 0 1 791046 950546 951042 x7 x8)) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 1 1 0 1 951042 1146978 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 1 1 0 1 951042 951056 1146978 x9 x10) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 1 1 0 1 1146978 1577514 16777216 x11 x12))), (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 1 0 0 1 1 1 1 1 1 0 16777216 x13 x14), x15⟩
