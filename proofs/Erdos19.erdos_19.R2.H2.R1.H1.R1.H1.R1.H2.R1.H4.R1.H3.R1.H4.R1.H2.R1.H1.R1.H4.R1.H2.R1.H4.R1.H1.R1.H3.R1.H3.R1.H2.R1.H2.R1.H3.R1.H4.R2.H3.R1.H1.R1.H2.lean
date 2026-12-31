import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H1_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R2.H3.R1.H1.R1.H2. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H1_R1.H2
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 0 1 172609 426130 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 0 1 426130 426246 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 0 1 426246 426370 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 0 1 426370 426372 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 0 1 426372 426374 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 0 1 426374 426386 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 0 1 426386 426881 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 0 1 426881 622854 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 0 1 622854 622882 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 0 1 622882 622886 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 0 1 622886 622944 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 0 1 622944 623364 = true := by decide +kernel
  have x13 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 0 1 623364 623392 = true := by decide +kernel
  have x14 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 0 1 623392 631616 = true := by decide +kernel
  exact ⟨(C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 1 1 0 1 172609 426130 426370 x1 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 1 1 0 1 426130 426246 426370 x2 x3)), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 1 1 0 1 426370 426881 622944 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 1 1 0 1 426370 426374 426881 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 1 1 0 1 426370 426372 426374 x4 x5) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 1 1 0 1 426374 426386 426881 x6 x7)) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 1 1 0 1 426881 622882 622944 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 1 1 0 1 426881 622854 622882 x8 x9) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 1 1 0 1 622882 622886 622944 x10 x11))), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 1 1 0 1 622944 623364 631616 x12 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 1 1 0 1 623364 623392 631616 x13 x14))⟩
