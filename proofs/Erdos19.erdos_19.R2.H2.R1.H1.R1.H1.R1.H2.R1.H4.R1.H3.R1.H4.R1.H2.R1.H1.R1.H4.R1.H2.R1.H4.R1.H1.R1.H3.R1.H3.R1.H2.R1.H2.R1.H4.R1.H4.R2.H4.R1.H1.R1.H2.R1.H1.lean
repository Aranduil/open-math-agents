import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H1_R1_H2_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H4.R2.H4.R1.H1.R1.H2.R1.H1. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_p C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H1_R1_H2_R1.H1
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 0 1 6 1 0 229761 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 0 1 6 1 229761 16777216 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 0 1 7 992 0 16777216 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 0 107044 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 107044 156552 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 156552 172420 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 172420 426118 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 426118 426130 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 426130 426246 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 426246 426372 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 426372 426384 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 426384 426502 = true := by decide +kernel
  have x13 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 426502 434576 = true := by decide +kernel
  have x14 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 434576 622882 = true := by decide +kernel
  have x15 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 622882 622886 = true := by decide +kernel
  exact ⟨(C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 2 0 0 1 0 1 6 1 992 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 0 1 6 1 0 229761 16777216 x1 x2) x3), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 1 1 0 1 0 426118 426384 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 1 1 0 1 0 156552 426118 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 1 1 0 1 0 107044 156552 x4 x5) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 1 1 0 1 156552 172420 426118 x6 x7)) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 1 1 0 1 426118 426246 426384 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 1 1 0 1 426118 426130 426246 x8 x9) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 1 1 0 1 426246 426372 426384 x10 x11))), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 1 1 0 1 426384 434576 622886 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 1 1 0 1 426384 426502 434576 x12 x13) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 1 1 0 1 434576 622882 622886 x14 x15))⟩
