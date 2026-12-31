import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H4_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R2.H3.R1.H4.R1.H3. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_p C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H4_R1.H3 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H4_R1.H3
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 2 1 0 1 1 1 426756 16777216 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 2 1 0 1 2 997 0 16777216 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 2 1 1 1 0 1 0 303408 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 2 1 1 1 0 1 303408 303664 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 2 1 1 1 0 1 303664 819474 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 2 1 1 1 0 1 819474 819718 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 2 1 1 1 0 1 819718 820230 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 2 1 1 1 0 1 820230 1213072 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 2 1 1 1 0 1 1213072 16777216 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 2 1 1 1 1 998 0 16777216 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 2 1 2 997 0 1 0 205377 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 2 1 2 997 0 1 205377 336161 = true := by decide +kernel
  have x13 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 2 1 2 997 0 1 336161 790802 = true := by decide +kernel
  have x14 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 2 1 2 997 0 1 790802 791300 = true := by decide +kernel
  have x15 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 2 1 2 997 0 1 791300 852738 = true := by decide +kernel
  have x16 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 2 1 2 997 0 1 852738 1184266 = true := by decide +kernel
  exact ⟨x1, x2, (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 1 0 2 1 1 1 0 1 998 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 2 1 1 1 0 1 0 819474 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 2 1 1 1 0 1 0 303408 819474 x3 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 2 1 1 1 0 1 303408 303664 819474 x4 x5)) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 2 1 1 1 0 1 819474 820230 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 2 1 1 1 0 1 819474 819718 820230 x6 x7) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 2 1 1 1 0 1 820230 1213072 16777216 x8 x9))) x10), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 2 1 2 997 0 1 0 336161 791300 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 2 1 2 997 0 1 0 205377 336161 x11 x12) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 2 1 2 997 0 1 336161 790802 791300 x13 x14)), x15, x16⟩
