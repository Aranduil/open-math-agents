import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H3_R1_H3_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H4.R2.H4.R1.H3.R1.H3.R1.H1. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_p C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H3_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H3_R1_H3_R1.H1
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 2 1 1 1 561730 562720 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 2 1 1 1 562720 688657 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 2 1 1 1 688657 688897 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 2 1 1 1 688897 689668 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 2 1 1 1 689668 16777216 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 2 1 2 1 0 303377 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 2 1 2 1 303377 549448 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 2 1 2 1 549448 595712 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 2 1 2 1 595712 16777216 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 2 1 3 996 0 562464 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 2 1 3 996 562464 16777216 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 3 996 0 1 0 201226 = true := by decide +kernel
  have x13 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 3 996 0 1 201226 201288 = true := by decide +kernel
  have x14 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 3 996 0 1 201288 201476 = true := by decide +kernel
  exact ⟨x1, (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 2 1 1 1 562720 688897 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 2 1 1 1 562720 688657 688897 x2 x3) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 2 1 1 1 688897 689668 16777216 x4 x5)), (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 2 0 1 1 2 1 2 1 996 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 2 1 2 1 0 549448 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 2 1 2 1 0 303377 549448 x6 x7) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 2 1 2 1 549448 595712 16777216 x8 x9)) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 2 1 3 996 0 562464 16777216 x10 x11)), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 3 996 0 1 0 201226 201476 x12 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 3 996 0 1 201226 201288 201476 x13 x14))⟩
