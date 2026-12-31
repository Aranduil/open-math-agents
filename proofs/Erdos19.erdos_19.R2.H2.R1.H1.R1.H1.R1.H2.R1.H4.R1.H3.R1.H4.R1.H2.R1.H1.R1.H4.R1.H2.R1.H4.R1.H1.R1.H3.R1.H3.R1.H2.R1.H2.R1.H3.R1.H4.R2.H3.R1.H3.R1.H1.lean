import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R2.H3.R1.H3.R1.H1. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1.H1
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 0 1 287136 331914 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 0 1 331914 331938 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 0 1 331938 332038 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 0 1 332038 332164 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 0 1 332164 332168 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 0 1 332168 332192 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 0 1 332192 332194 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 0 1 332194 332806 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 0 1 332806 549897 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 0 1 549897 561474 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 0 1 561474 561952 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 0 1 561952 721161 = true := by decide +kernel
  have x13 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 0 1 721161 803337 = true := by decide +kernel
  have x14 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 0 1 803337 856836 = true := by decide +kernel
  have x15 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 0 1 856836 16777216 = true := by decide +kernel
  have x16 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 1 1 0 299282 = true := by decide +kernel
  have x17 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 1 1 299282 299312 = true := by decide +kernel
  exact ⟨x1, (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 0 1 0 1 331914 331938 332038 x2 x3), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 0 1 0 1 332038 332168 332194 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 0 1 0 1 332038 332164 332168 x4 x5) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 0 1 0 1 332168 332192 332194 x6 x7)), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 0 1 0 1 332194 561952 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 0 1 0 1 332194 549897 561952 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 0 1 0 1 332194 332806 549897 x8 x9) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 0 1 0 1 549897 561474 561952 x10 x11)) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 0 1 0 1 561952 803337 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 0 1 0 1 561952 721161 803337 x12 x13) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 0 1 0 1 803337 856836 16777216 x14 x15))), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 0 1 1 1 0 299282 299312 x16 x17)⟩
