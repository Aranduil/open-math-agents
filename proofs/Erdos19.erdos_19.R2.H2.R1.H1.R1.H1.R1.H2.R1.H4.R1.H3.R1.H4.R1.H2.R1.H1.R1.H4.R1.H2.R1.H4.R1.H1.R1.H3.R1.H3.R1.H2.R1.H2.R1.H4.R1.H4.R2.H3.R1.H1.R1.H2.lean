import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H3_R1_H1_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H4.R2.H3.R1.H1.R1.H2. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_p C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H3_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H3_R1_H1_R1.H2
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 0 1 1 1 4 1 0 427394 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 0 1 1 1 4 1 427394 16777216 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 0 1 1 1 5 1 0 16777216 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 0 1 1 1 6 993 0 16777216 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 0 1 2 1 0 1 0 397586 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 0 1 2 1 0 1 397586 397970 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 0 1 2 1 0 1 397970 398858 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 0 1 2 1 0 1 398858 594692 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 0 1 2 1 0 1 594692 624386 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 0 1 2 1 0 1 624386 803338 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 0 1 2 1 0 1 803338 1148480 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 0 1 2 1 0 1 1148480 16777216 = true := by decide +kernel
  have x13 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 0 1 2 1 1 1 0 398086 = true := by decide +kernel
  have x14 : C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 0 1 2 1 1 1 398086 426758 = true := by decide +kernel
  exact ⟨(C00TwoOnlyBundle_FastKernel.windowFast_split_p 11 2 0 0 1 1 1 4 1 994 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 2 0 0 1 1 1 4 1 0 427394 16777216 x1 x2) (C00TwoOnlyBundle_FastKernel.windowFast_split_p 11 2 0 0 1 1 1 5 1 993 0 16777216 x3 x4)), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 2 0 0 1 2 1 0 1 0 594692 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 2 0 0 1 2 1 0 1 0 397970 594692 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 2 0 0 1 2 1 0 1 0 397586 397970 x5 x6) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 2 0 0 1 2 1 0 1 397970 398858 594692 x7 x8)) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 2 0 0 1 2 1 0 1 594692 803338 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 2 0 0 1 2 1 0 1 594692 624386 803338 x9 x10) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 2 0 0 1 2 1 0 1 803338 1148480 16777216 x11 x12))), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 2 0 0 1 2 1 1 1 0 398086 426758 x13 x14)⟩
