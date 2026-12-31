import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H4_R1_H4_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H4.R2.H4.R1.H4.R1.H4.R1.H1. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_p C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H4_R1_H4_R1.H1 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H4_R1_H4_R1.H1
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 3 996 0 1 1 1 0 561682 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 3 996 0 1 1 1 561682 561936 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 3 996 0 1 1 1 561936 819489 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 3 996 0 1 1 1 819489 16777216 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 3 996 0 1 2 1 0 594442 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 3 996 0 1 2 1 594442 16777216 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 3 996 0 1 3 996 0 562210 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 3 996 0 1 3 996 562210 16777216 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 3 996 1 1 0 1 0 332162 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 3 996 1 1 0 1 332162 332298 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 3 996 1 1 0 1 332298 332426 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 3 996 1 1 0 1 332426 332576 = true := by decide +kernel
  have x13 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 3 996 1 1 0 1 332576 333442 = true := by decide +kernel
  have x14 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 3 996 1 1 0 1 333442 561938 = true := by decide +kernel
  exact ⟨(C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 2 0 3 996 0 1 1 1 997 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 3 996 0 1 1 1 0 561936 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 3 996 0 1 1 1 0 561682 561936 x1 x2) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 3 996 0 1 1 1 561936 819489 16777216 x3 x4)) (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 2 0 3 996 0 1 2 1 996 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 3 996 0 1 2 1 0 594442 16777216 x5 x6) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 3 996 0 1 3 996 0 562210 16777216 x7 x8))), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 3 996 1 1 0 1 0 332298 332576 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 3 996 1 1 0 1 0 332162 332298 x9 x10) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 3 996 1 1 0 1 332298 332426 332576 x11 x12)), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 3 996 1 1 0 1 332576 333442 561938 x13 x14)⟩
