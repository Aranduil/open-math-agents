import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R2.H3.R1.H3.R1.H2. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_p C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1.H2
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 1 1 299312 299424 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 1 1 299424 299792 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 1 1 299792 299904 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 1 1 299904 426369 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 1 1 426369 426769 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 1 1 426769 16777216 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 2 1 0 332038 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 2 1 332038 332164 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 2 1 332164 332672 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 2 1 332672 16777216 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 3 996 0 299664 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 3 996 299664 16777216 = true := by decide +kernel
  have x13 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 1 1 0 1 0 200970 = true := by decide +kernel
  have x14 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 1 1 0 1 200970 201032 = true := by decide +kernel
  have x15 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 1 1 0 1 201032 201152 = true := by decide +kernel
  exact ⟨(C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 0 1 1 1 299312 299424 299792 x1 x2), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 0 1 1 1 299792 426369 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 0 1 1 1 299792 299904 426369 x3 x4) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 0 1 1 1 426369 426769 16777216 x5 x6)), (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 1 0 1 1 0 1 2 1 996 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 0 1 2 1 0 332164 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 0 1 2 1 0 332038 332164 x7 x8) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 0 1 2 1 332164 332672 16777216 x9 x10)) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 0 1 3 996 0 299664 16777216 x11 x12)), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 1 1 0 1 0 200970 201032 x13 x14), x15⟩
