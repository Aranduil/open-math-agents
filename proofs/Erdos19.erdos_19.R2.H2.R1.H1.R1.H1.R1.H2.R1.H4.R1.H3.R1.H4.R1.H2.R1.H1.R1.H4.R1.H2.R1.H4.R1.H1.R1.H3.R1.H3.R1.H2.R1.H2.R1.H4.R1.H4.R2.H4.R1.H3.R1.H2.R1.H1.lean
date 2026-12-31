import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H3_R1_H2_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H4.R2.H4.R1.H3.R1.H2.R1.H1. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H3_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H3_R1_H2_R1.H1
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 1 1 2 1 202250 299650 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 1 1 2 1 299650 545104 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 1 1 2 1 545104 545602 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 1 1 2 1 545602 853513 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 1 1 2 1 853513 16777216 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 1 1 3 996 0 689158 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 1 1 3 996 689158 16777216 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 2 1 0 1 0 205321 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 2 1 0 1 205321 303249 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 2 1 0 1 303249 303504 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 2 1 0 1 303504 336257 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 2 1 0 1 336257 549192 = true := by decide +kernel
  exact ⟨x1, (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 1 1 2 1 299650 545602 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 1 1 2 1 299650 545104 545602 x2 x3) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 1 1 2 1 545602 853513 16777216 x4 x5)), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 1 1 3 996 0 689158 16777216 x6 x7), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 2 1 0 1 0 303249 336257 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 2 1 0 1 0 205321 303249 x8 x9) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 2 1 0 1 303249 303504 336257 x10 x11)), x12⟩
