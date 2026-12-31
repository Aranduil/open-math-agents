import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H2_R1_H3_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H4.R2.H4.R1.H2.R1.H3.R1.H1. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H2_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H2_R1_H3_R1.H1
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 5 994 0 1 0 172481 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 5 994 0 1 172481 550720 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 5 994 0 1 550720 659778 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 5 994 0 1 659778 660230 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 5 994 0 1 660230 790790 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 5 994 0 1 790790 1118882 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 5 994 0 1 1118882 1213058 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 5 994 0 1 1213058 16777216 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 5 994 1 1 0 594242 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 5 994 1 1 594242 594472 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 5 994 1 1 594472 595490 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 5 994 1 1 595490 623137 = true := by decide +kernel
  have x13 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 5 994 1 1 623137 623362 = true := by decide +kernel
  have x14 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 5 994 1 1 623362 624134 = true := by decide +kernel
  have x15 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 5 994 1 1 624134 16777216 = true := by decide +kernel
  exact ⟨(C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 5 994 0 1 0 660230 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 5 994 0 1 0 550720 660230 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 5 994 0 1 0 172481 550720 x1 x2) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 5 994 0 1 550720 659778 660230 x3 x4)) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 5 994 0 1 660230 1118882 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 5 994 0 1 660230 790790 1118882 x5 x6) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 5 994 0 1 1118882 1213058 16777216 x7 x8))), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 5 994 1 1 0 595490 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 5 994 1 1 0 594472 595490 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 5 994 1 1 0 594242 594472 x9 x10) x11) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 5 994 1 1 595490 623362 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 5 994 1 1 595490 623137 623362 x12 x13) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 5 994 1 1 623362 624134 16777216 x14 x15)))⟩
