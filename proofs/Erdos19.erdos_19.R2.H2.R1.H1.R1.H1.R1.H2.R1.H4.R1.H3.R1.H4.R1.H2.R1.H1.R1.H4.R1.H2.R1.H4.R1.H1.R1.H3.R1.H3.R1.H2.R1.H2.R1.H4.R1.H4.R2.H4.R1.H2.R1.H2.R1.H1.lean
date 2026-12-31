import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H2_R1_H2_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H4.R2.H4.R1.H2.R1.H2.R1.H1. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_p C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H2_R1_H2_R1.H1
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 3 1 3 1 426513 16777216 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 3 1 4 1 0 1090144 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 3 1 4 1 1090144 16777216 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 3 1 5 1 0 16777216 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 3 1 6 1 0 333568 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 3 1 6 1 333568 16777216 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 3 1 7 992 0 16777216 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 4 1 0 1 0 155928 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 4 1 0 1 155928 156104 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 4 1 0 1 156104 157441 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 4 1 0 1 157441 172480 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 4 1 0 1 172480 172804 = true := by decide +kernel
  have x13 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 4 1 0 1 172804 172992 = true := by decide +kernel
  have x14 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 4 1 0 1 172992 688450 = true := by decide +kernel
  have x15 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 4 1 0 1 688450 688646 = true := by decide +kernel
  exact ⟨x1, (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 3 1 4 1 0 1090144 16777216 x2 x3), (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 2 0 0 1 3 1 5 1 993 0 16777216 x4 (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 2 0 0 1 3 1 6 1 992 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 3 1 6 1 0 333568 16777216 x5 x6) x7)), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 4 1 0 1 0 172480 688646 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 4 1 0 1 0 156104 172480 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 4 1 0 1 0 155928 156104 x8 x9) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 4 1 0 1 156104 157441 172480 x10 x11)) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 4 1 0 1 172480 172992 688646 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 4 1 0 1 172480 172804 172992 x12 x13) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 4 1 0 1 172992 688450 688646 x14 x15)))⟩
