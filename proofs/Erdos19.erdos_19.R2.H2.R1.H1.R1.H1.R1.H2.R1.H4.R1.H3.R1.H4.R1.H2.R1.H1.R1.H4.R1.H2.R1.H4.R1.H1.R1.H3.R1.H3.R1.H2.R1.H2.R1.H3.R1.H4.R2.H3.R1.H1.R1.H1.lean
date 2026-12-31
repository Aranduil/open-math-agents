import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H1_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R2.H3.R1.H1.R1.H1. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_p C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H1_R1.H1
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 0 1 0 1 0 16777216 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 0 1 1 1 0 229569 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 0 1 1 1 229569 229764 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 0 1 1 1 229764 229825 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 0 1 1 1 229825 565552 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 0 1 1 1 565552 566048 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 0 1 1 1 566048 594722 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 0 1 1 1 594722 754436 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 0 1 1 1 754436 16777216 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 0 1 2 1 0 16777216 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 0 1 3 2 0 16777216 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 0 1 5 1 0 16777216 = true := by decide +kernel
  have x13 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 0 1 6 993 0 16777216 = true := by decide +kernel
  have x14 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 0 1 0 172225 = true := by decide +kernel
  have x15 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 0 1 172225 172353 = true := by decide +kernel
  have x16 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 0 1 172353 172609 = true := by decide +kernel
  exact ⟨(C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 1 0 0 1 0 1 0 2 997 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 1 0 0 1 0 1 0 1 1 0 16777216 x1 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 0 1 1 1 0 565552 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 0 1 1 1 0 229764 565552 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 0 1 1 1 0 229569 229764 x2 x3) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 0 1 1 1 229764 229825 565552 x4 x5)) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 0 1 1 1 565552 594722 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 0 1 1 1 565552 566048 594722 x6 x7) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 0 1 1 1 594722 754436 16777216 x8 x9)))) (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 1 0 0 1 0 1 2 3 994 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 1 0 0 1 0 1 2 1 2 0 16777216 x10 x11) (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 1 0 0 1 0 1 5 1 993 0 16777216 x12 x13))), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 1 1 0 1 0 172225 172609 x14 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 1 1 0 1 172225 172353 172609 x15 x16))⟩
