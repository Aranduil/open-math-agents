import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H3_R1_H2_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H4.R2.H3.R1.H2.R1.H3. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_p C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H3_R1_H2_R1.H3 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H3_R1_H2_R1.H3
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 1 1 0 1 1 1 332550 459524 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 1 1 0 1 1 1 459524 594274 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 1 1 0 1 1 1 594274 16777216 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 1 1 0 1 2 1 0 333066 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 1 1 0 1 2 1 333066 459649 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 1 1 0 1 2 1 459649 594720 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 1 1 0 1 2 1 594720 16777216 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 1 1 0 1 3 1 0 561712 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 1 1 0 1 3 1 561712 16777216 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 1 1 0 1 4 1 0 16777216 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 1 1 0 1 5 994 0 16777216 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 1 1 1 1 0 1 0 201474 = true := by decide +kernel
  have x13 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 1 1 1 1 0 1 201474 202498 = true := by decide +kernel
  exact ⟨x1, (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 2 0 1 1 0 1 1 1 459524 594274 16777216 x2 x3), (C00TwoOnlyBundle_FastKernel.windowFast_split_p 11 2 0 1 1 0 1 2 1 996 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 2 0 1 1 0 1 2 1 0 459649 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 2 0 1 1 0 1 2 1 0 333066 459649 x4 x5) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 2 0 1 1 0 1 2 1 459649 594720 16777216 x6 x7)) (C00TwoOnlyBundle_FastKernel.windowFast_split_p 11 2 0 1 1 0 1 3 1 995 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 2 0 1 1 0 1 3 1 0 561712 16777216 x8 x9) (C00TwoOnlyBundle_FastKernel.windowFast_split_p 11 2 0 1 1 0 1 4 1 994 0 16777216 x10 x11))), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 2 0 1 1 1 1 0 1 0 201474 202498 x12 x13)⟩
