import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H2_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R2.H3.R1.H2.R1.H4. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_i1 C00TwoOnlyBundle_FastKernel.windowFast_split_p C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H2_R1.H4 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H2_R1.H4
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 4 1 0 1 0 156040 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 4 1 0 1 156040 172417 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 4 1 0 1 172417 172804 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 4 1 0 1 172804 688402 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 4 1 0 1 688402 688646 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 4 1 0 1 688646 689158 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 4 1 0 1 689158 1196562 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 4 1 0 1 1196562 16777216 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 4 1 1 998 0 16777216 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 5 994 0 1 0 659784 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 5 994 0 1 659784 660288 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 5 994 0 1 660288 16777216 = true := by decide +kernel
  have x13 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 5 994 1 998 0 594472 = true := by decide +kernel
  have x14 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 5 994 1 998 594472 595520 = true := by decide +kernel
  have x15 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 5 994 1 998 595520 623169 = true := by decide +kernel
  have x16 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 5 994 1 998 623169 16777216 = true := by decide +kernel
  have x17 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 0 1 0 287136 = true := by decide +kernel
  exact ⟨(C00TwoOnlyBundle_FastKernel.windowFast_split_i1 12 1 0 0 1 4 1 994 0 999 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 1 0 0 1 4 1 0 1 998 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 4 1 0 1 0 688402 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 4 1 0 1 0 172417 688402 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 4 1 0 1 0 156040 172417 x1 x2) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 4 1 0 1 172417 172804 688402 x3 x4)) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 4 1 0 1 688402 689158 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 4 1 0 1 688402 688646 689158 x5 x6) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 4 1 0 1 689158 1196562 16777216 x7 x8))) x9) (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 1 0 0 1 5 994 0 1 998 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 5 994 0 1 0 659784 16777216 x10 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 5 994 0 1 659784 660288 16777216 x11 x12)) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 5 994 1 998 0 595520 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 5 994 1 998 0 594472 595520 x13 x14) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 5 994 1 998 595520 623169 16777216 x15 x16)))), x17⟩
