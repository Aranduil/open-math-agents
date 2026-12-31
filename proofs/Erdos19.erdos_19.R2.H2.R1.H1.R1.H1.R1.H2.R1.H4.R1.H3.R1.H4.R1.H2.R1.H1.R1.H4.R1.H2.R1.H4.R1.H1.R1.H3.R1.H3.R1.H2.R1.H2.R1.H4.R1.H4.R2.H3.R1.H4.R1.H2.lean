import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H3_R1_H4_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H4.R2.H3.R1.H4.R1.H2. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_p C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H3_R1_H4_R1.H2 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H3_R1_H4_R1.H2
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 2 1 2 1 0 1 0 550432 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 2 1 2 1 0 1 550432 853281 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 2 1 2 1 0 1 853281 1245768 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 2 1 2 1 0 1 1245768 16777216 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 2 1 2 1 1 1 0 820752 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 2 1 2 1 1 1 820752 16777216 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 2 1 2 1 2 1 0 791082 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 2 1 2 1 2 1 791082 819984 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 2 1 2 1 2 1 819984 853506 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 2 1 2 1 2 1 853506 16777216 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 2 1 2 1 3 1 0 852490 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 2 1 2 1 3 1 852490 16777216 = true := by decide +kernel
  exact ⟨(C00TwoOnlyBundle_FastKernel.windowFast_split_p 11 2 0 2 1 2 1 0 1 1 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 2 0 2 1 2 1 0 1 0 853281 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 2 0 2 1 2 1 0 1 0 550432 853281 x1 x2) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 2 0 2 1 2 1 0 1 853281 1245768 16777216 x3 x4)) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 2 0 2 1 2 1 1 1 0 820752 16777216 x5 x6)), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 2 0 2 1 2 1 2 1 0 819984 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 2 0 2 1 2 1 2 1 0 791082 819984 x7 x8) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 2 0 2 1 2 1 2 1 819984 853506 16777216 x9 x10)), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 2 0 2 1 2 1 3 1 0 852490 16777216 x11 x12)⟩
