import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H2_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R2.H3.R1.H2.R1.H2. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H2_R1.H2
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 0 1 660490 803112 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 0 1 803112 922372 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 0 1 922372 16777216 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 1 1 0 332042 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 1 1 332042 332066 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 1 1 332066 332168 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 1 1 332168 332550 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 1 1 332550 332554 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 1 1 332554 360710 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 1 1 360710 360834 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 1 1 360834 361220 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 1 1 361220 361344 = true := by decide +kernel
  have x13 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 1 1 361344 369056 = true := by decide +kernel
  have x14 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 1 1 369056 16777216 = true := by decide +kernel
  have x15 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 2 1 0 397574 = true := by decide +kernel
  exact ⟨x1, (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 2 1 0 1 803112 922372 16777216 x2 x3), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 2 1 1 1 0 360710 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 2 1 1 1 0 332168 360710 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 2 1 1 1 0 332066 332168 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 2 1 1 1 0 332042 332066 x4 x5) x6) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 2 1 1 1 332168 332554 360710 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 2 1 1 1 332168 332550 332554 x7 x8) x9)) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 2 1 1 1 360710 361220 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 2 1 1 1 360710 360834 361220 x10 x11) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 2 1 1 1 361220 361344 16777216 x12 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 2 1 1 1 361344 369056 16777216 x13 x14)))), x15⟩
