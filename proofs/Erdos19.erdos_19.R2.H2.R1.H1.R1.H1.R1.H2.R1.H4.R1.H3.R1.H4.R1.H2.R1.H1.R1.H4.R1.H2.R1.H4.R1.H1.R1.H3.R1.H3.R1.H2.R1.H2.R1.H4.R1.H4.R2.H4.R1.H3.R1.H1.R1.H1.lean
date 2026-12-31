import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H3_R1_H1_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H4.R2.H4.R1.H3.R1.H1.R1.H1. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H3_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H3_R1_H1_R1.H1
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 1 1 0 1 0 201026 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 1 1 0 1 201026 201092 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 1 1 0 1 201092 201480 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 1 1 0 1 201480 201734 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 1 1 0 1 201734 299314 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 1 1 0 1 299314 299808 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 1 1 0 1 299808 332834 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 1 1 0 1 332834 545570 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 1 1 0 1 545570 852230 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 1 1 0 1 852230 852258 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 1 1 0 1 852258 852770 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 1 1 0 1 852770 856842 = true := by decide +kernel
  exact ⟨(C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 1 1 0 1 0 201734 545570 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 1 1 0 1 0 201092 201734 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 1 1 0 1 0 201026 201092 x1 x2) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 1 1 0 1 201092 201480 201734 x3 x4)) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 1 1 0 1 201734 299808 545570 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 1 1 0 1 201734 299314 299808 x5 x6) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 1 1 0 1 299808 332834 545570 x7 x8))), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 1 1 0 1 545570 852258 856842 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 1 1 0 1 545570 852230 852258 x9 x10) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 1 1 0 1 852258 852770 856842 x11 x12))⟩
