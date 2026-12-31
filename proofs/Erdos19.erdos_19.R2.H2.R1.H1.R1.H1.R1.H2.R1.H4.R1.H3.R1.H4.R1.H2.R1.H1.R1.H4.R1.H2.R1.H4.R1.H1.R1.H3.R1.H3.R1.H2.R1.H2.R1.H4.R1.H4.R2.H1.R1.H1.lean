import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H1_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H4.R2.H1.R1.H1. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_i1 C00TwoOnlyBundle_FastKernel.windowFast_split_p C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H1_R1.H1 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H1_R1.H1
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 10 2 0 0 1 0 1 0 999 0 16777216 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 10 2 0 0 1 1 1 0 1 0 791050 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 10 2 0 0 1 1 1 0 1 791050 16777216 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 10 2 0 0 1 1 1 1 1 0 434948 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 10 2 0 0 1 1 1 1 1 434948 16777216 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 10 2 0 0 1 1 1 2 1 0 16777216 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 10 2 0 0 1 1 1 3 1 0 16777216 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 10 2 0 0 1 1 1 4 995 0 16777216 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 10 2 0 0 1 2 1 0 1 0 398864 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 10 2 0 0 1 2 1 0 1 398864 632640 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 10 2 0 0 1 2 1 0 1 632640 1147970 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 10 2 0 0 1 2 1 0 1 1147970 16777216 = true := by decide +kernel
  have x13 : C00TwoOnlyBundle_FastKernel.windowFast 10 2 0 0 1 2 1 1 1 0 427904 = true := by decide +kernel
  have x14 : C00TwoOnlyBundle_FastKernel.windowFast 10 2 0 0 1 2 1 1 1 427904 16777216 = true := by decide +kernel
  exact ⟨(C00TwoOnlyBundle_FastKernel.windowFast_split_i1 10 2 0 0 1 0 1 1 0 999 0 16777216 x1 (C00TwoOnlyBundle_FastKernel.windowFast_split_p 10 2 0 0 1 1 1 0 2 997 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_p 10 2 0 0 1 1 1 0 1 1 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 10 2 0 0 1 1 1 0 1 0 791050 16777216 x2 x3) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 10 2 0 0 1 1 1 1 1 0 434948 16777216 x4 x5)) (C00TwoOnlyBundle_FastKernel.windowFast_split_p 10 2 0 0 1 1 1 2 1 996 0 16777216 x6 (C00TwoOnlyBundle_FastKernel.windowFast_split_p 10 2 0 0 1 1 1 3 1 995 0 16777216 x7 x8)))), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 10 2 0 0 1 2 1 0 1 0 632640 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 10 2 0 0 1 2 1 0 1 0 398864 632640 x9 x10) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 10 2 0 0 1 2 1 0 1 632640 1147970 16777216 x11 x12)), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 10 2 0 0 1 2 1 1 1 0 427904 16777216 x13 x14)⟩
