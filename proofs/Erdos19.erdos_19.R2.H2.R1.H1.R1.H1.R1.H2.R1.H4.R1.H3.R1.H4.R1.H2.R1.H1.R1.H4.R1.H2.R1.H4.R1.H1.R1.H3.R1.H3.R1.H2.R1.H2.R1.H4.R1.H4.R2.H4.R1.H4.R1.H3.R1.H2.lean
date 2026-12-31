import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H4_R1_H3_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H4.R2.H4.R1.H4.R1.H3.R1.H2. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_p C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H4_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H4_R1_H3_R1.H2
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 5 994 0 1 0 303489 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 5 994 0 1 303489 336417 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 5 994 0 1 336417 1315464 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 5 994 0 1 1315464 16777216 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 5 994 1 998 0 1185408 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 5 994 1 998 1185408 16777216 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 3 996 0 1 0 1 0 336289 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 3 996 0 1 0 1 336289 594182 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 3 996 0 1 0 1 594182 594242 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 3 996 0 1 0 1 594242 594694 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 3 996 0 1 0 1 594694 659718 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 3 996 0 1 0 1 659718 1086098 = true := by decide +kernel
  have x13 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 3 996 0 1 0 1 1086098 1376898 = true := by decide +kernel
  have x14 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 3 996 0 1 0 1 1376898 16777216 = true := by decide +kernel
  exact ⟨(C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 2 0 2 1 5 994 0 1 998 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 2 1 5 994 0 1 0 336417 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 2 1 5 994 0 1 0 303489 336417 x1 x2) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 2 1 5 994 0 1 336417 1315464 16777216 x3 x4)) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 2 1 5 994 1 998 0 1185408 16777216 x5 x6)), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 3 996 0 1 0 1 0 594694 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 3 996 0 1 0 1 0 594182 594694 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 3 996 0 1 0 1 0 336289 594182 x7 x8) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 3 996 0 1 0 1 594182 594242 594694 x9 x10)) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 3 996 0 1 0 1 594694 1086098 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 3 996 0 1 0 1 594694 659718 1086098 x11 x12) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 3 996 0 1 0 1 1086098 1376898 16777216 x13 x14)))⟩
