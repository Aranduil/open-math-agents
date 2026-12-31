import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H4_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R2.H3.R1.H4.R1.H2. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_p C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H4_R1.H2 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H4_R1.H2
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 2 1 0 1 852738 16777216 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 2 1 1 998 0 561698 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 2 1 1 998 561698 561984 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 2 1 1 998 561984 688706 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 2 1 1 998 688706 16777216 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 3 996 0 1 0 201288 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 3 996 0 1 201288 202248 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 3 996 0 1 202248 299780 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 3 996 0 1 299780 16777216 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 3 996 1 998 0 16777216 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 2 1 0 1 0 1 0 336929 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 2 1 0 1 0 1 336929 598337 = true := by decide +kernel
  have x13 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 2 1 0 1 0 1 598337 659722 = true := by decide +kernel
  have x14 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 2 1 0 1 0 1 659722 16777216 = true := by decide +kernel
  have x15 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 2 1 0 1 1 1 0 303876 = true := by decide +kernel
  have x16 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 2 1 0 1 1 1 303876 426258 = true := by decide +kernel
  have x17 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 2 1 0 1 1 1 426258 426756 = true := by decide +kernel
  exact ⟨x1, (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 2 1 1 998 0 561984 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 2 1 1 998 0 561698 561984 x2 x3) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 2 1 1 998 561984 688706 16777216 x4 x5)), (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 1 0 1 1 3 996 0 1 998 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 3 996 0 1 0 202248 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 3 996 0 1 0 201288 202248 x6 x7) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 3 996 0 1 202248 299780 16777216 x8 x9)) x10), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 2 1 0 1 0 1 0 598337 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 2 1 0 1 0 1 0 336929 598337 x11 x12) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 2 1 0 1 0 1 598337 659722 16777216 x13 x14)), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 2 1 0 1 1 1 0 303876 426258 x15 x16), x17⟩
