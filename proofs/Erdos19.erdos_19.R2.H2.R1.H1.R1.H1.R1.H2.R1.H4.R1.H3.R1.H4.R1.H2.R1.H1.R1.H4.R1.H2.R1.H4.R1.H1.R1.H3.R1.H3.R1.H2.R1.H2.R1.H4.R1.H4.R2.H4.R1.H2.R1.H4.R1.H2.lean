import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H2_R1_H4_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H4.R2.H4.R1.H2.R1.H4.R1.H2. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_p C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H2_R1_H4_R1.H2 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H2_R1_H4_R1.H2
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 0 1 1 1 1073736 16777216 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 0 1 2 1 0 286993 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 0 1 2 1 286993 332038 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 0 1 2 1 332038 332162 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 0 1 2 1 332162 332550 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 0 1 2 1 332550 333570 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 0 1 2 1 333570 1086032 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 0 1 2 1 1086032 1327634 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 0 1 2 1 1327634 16777216 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 0 1 3 996 0 299538 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 0 1 3 996 299538 299680 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 0 1 3 996 299680 426257 = true := by decide +kernel
  have x13 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 0 1 3 996 426257 16777216 = true := by decide +kernel
  exact ⟨x1, (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 2 0 1 1 0 1 2 1 996 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 0 1 2 1 0 332550 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 0 1 2 1 0 332038 332550 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 0 1 2 1 0 286993 332038 x2 x3) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 0 1 2 1 332038 332162 332550 x4 x5)) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 0 1 2 1 332550 1086032 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 0 1 2 1 332550 333570 1086032 x6 x7) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 0 1 2 1 1086032 1327634 16777216 x8 x9))) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 0 1 3 996 0 299680 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 0 1 3 996 0 299538 299680 x10 x11) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 0 1 3 996 299680 426257 16777216 x12 x13)))⟩
