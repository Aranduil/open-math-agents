import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H2_R1_H3_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H4.R2.H4.R1.H2.R1.H3.R1.H2. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_p C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H2_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H2_R1_H3_R1.H2
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 5 994 2 1 0 659978 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 5 994 2 1 659978 16777216 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 5 994 3 996 0 595232 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 5 994 3 996 595232 16777216 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 0 1 0 1 0 286896 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 0 1 0 1 286896 331914 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 0 1 0 1 331914 331938 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 0 1 0 1 331938 332164 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 0 1 0 1 332164 332170 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 0 1 0 1 332170 332194 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 0 1 0 1 332194 549129 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 0 1 0 1 549129 549385 = true := by decide +kernel
  have x13 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 0 1 0 1 549385 561456 = true := by decide +kernel
  have x14 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 0 1 0 1 561456 561926 = true := by decide +kernel
  exact ⟨(C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 2 0 0 1 5 994 2 1 996 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 5 994 2 1 0 659978 16777216 x1 x2) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 5 994 3 996 0 595232 16777216 x3 x4)), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 0 1 0 1 0 332164 549385 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 0 1 0 1 0 331914 332164 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 0 1 0 1 0 286896 331914 x5 x6) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 0 1 0 1 331914 331938 332164 x7 x8)) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 0 1 0 1 332164 332194 549385 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 0 1 0 1 332164 332170 332194 x9 x10) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 0 1 0 1 332194 549129 549385 x11 x12))), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 0 1 0 1 549385 561456 561926 x13 x14)⟩
