import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R2.H3.R1.H3.R1.H3. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1.H3 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1.H3
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 1 1 0 1 201152 201480 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 1 1 0 1 201480 201544 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 1 1 0 1 201544 299282 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 1 1 0 1 299282 299780 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 1 1 0 1 299780 332164 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 1 1 0 1 332164 545600 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 1 1 0 1 545600 852230 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 1 1 0 1 852230 852234 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 1 1 0 1 852234 852258 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 1 1 0 1 852258 852742 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 1 1 0 1 852742 856582 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 1 1 0 1 856582 1069642 = true := by decide +kernel
  have x13 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 1 1 0 1 1069642 1249802 = true := by decide +kernel
  have x14 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 1 1 0 1 1249802 16777216 = true := by decide +kernel
  exact ⟨x1, (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 1 1 0 1 201480 299282 332164 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 1 1 0 1 201480 201544 299282 x2 x3) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 1 1 0 1 299282 299780 332164 x4 x5)), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 1 1 0 1 332164 852742 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 1 1 0 1 332164 852230 852742 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 1 1 0 1 332164 545600 852230 x6 x7) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 1 1 0 1 852230 852234 852742 x8 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 1 1 0 1 852234 852258 852742 x9 x10))) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 1 1 0 1 852742 1069642 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 1 1 0 1 852742 856582 1069642 x11 x12) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 1 1 0 1 1069642 1249802 16777216 x13 x14)))⟩
