import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R2_H3_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H4.R2.H3.R1.H1. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_i1 C00TwoOnlyBundle_FastKernel.windowFast_split_p
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R2_H3_R1.H1 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R2_H3_R1.H1
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 12 0 1 0 1 0 2 0 999 0 16777216 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 12 0 1 0 1 2 1 0 2 0 16777216 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 12 0 1 0 1 2 1 2 2 0 16777216 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 12 0 1 0 1 2 1 4 2 0 16777216 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 12 0 1 0 1 2 1 6 993 0 16777216 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 12 0 1 0 1 3 1 0 999 0 16777216 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 12 0 1 0 1 4 1 0 999 0 16777216 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 12 0 1 0 1 5 1 0 3 0 16777216 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 12 0 1 0 1 5 1 3 996 0 16777216 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 12 0 1 0 1 6 993 0 999 0 16777216 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 12 0 1 1 1 0 1 0 2 0 16777216 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 12 0 1 1 1 0 1 2 997 0 16777216 = true := by decide +kernel
  have x13 : C00TwoOnlyBundle_FastKernel.windowFast 12 0 1 1 1 1 2 0 999 0 16777216 = true := by decide +kernel
  have x14 : C00TwoOnlyBundle_FastKernel.windowFast 12 0 1 1 1 3 996 0 999 0 16777216 = true := by decide +kernel
  have x15 : C00TwoOnlyBundle_FastKernel.windowFast 12 0 1 2 1 0 2 0 999 0 16777216 = true := by decide +kernel
  have x16 : C00TwoOnlyBundle_FastKernel.windowFast 12 0 1 2 1 2 1 0 999 0 16777216 = true := by decide +kernel
  exact ⟨(C00TwoOnlyBundle_FastKernel.windowFast_split_i1 12 0 1 0 1 0 3 996 0 999 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_i1 12 0 1 0 1 0 2 1 0 999 0 16777216 x1 (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 0 1 0 1 2 1 0 4 995 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 0 1 0 1 2 1 0 2 2 0 16777216 x2 x3) (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 0 1 0 1 2 1 4 2 993 0 16777216 x4 x5))) (C00TwoOnlyBundle_FastKernel.windowFast_split_i1 12 0 1 0 1 3 2 994 0 999 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_i1 12 0 1 0 1 3 1 1 0 999 0 16777216 x6 x7) (C00TwoOnlyBundle_FastKernel.windowFast_split_i1 12 0 1 0 1 5 1 993 0 999 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 0 1 0 1 5 1 0 3 996 0 16777216 x8 x9) x10))), (C00TwoOnlyBundle_FastKernel.windowFast_split_i1 12 0 1 1 1 0 1 998 0 999 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 0 1 1 1 0 1 0 2 997 0 16777216 x11 x12) (C00TwoOnlyBundle_FastKernel.windowFast_split_i1 12 0 1 1 1 1 2 996 0 999 0 16777216 x13 x14)), x15, x16⟩
