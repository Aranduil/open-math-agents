import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H4_R1_H1_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H4.R2.H4.R1.H4.R1.H1.R1.H1. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H4_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H4_R1_H1_R1.H1
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 1 1 0 1 287496 303504 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 1 1 0 1 303504 303888 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 1 1 0 1 303888 819474 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 1 1 0 1 819474 819504 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 1 1 0 1 819504 819970 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 1 1 0 1 819970 820002 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 1 1 0 1 820002 1212934 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 1 1 0 1 1212934 1212998 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 1 1 0 1 1212998 1213120 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 1 1 0 1 1213120 1214018 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 1 1 0 1 1214018 1328642 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 1 1 0 1 1328642 1376808 = true := by decide +kernel
  have x13 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 1 1 0 1 1376808 16777216 = true := by decide +kernel
  exact ⟨x1, (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 2 1 1 1 0 1 303504 819474 819970 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 2 1 1 1 0 1 303504 303888 819474 x2 x3) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 2 1 1 1 0 1 819474 819504 819970 x4 x5)), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 2 1 1 1 0 1 819970 1213120 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 2 1 1 1 0 1 819970 1212934 1213120 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 2 1 1 1 0 1 819970 820002 1212934 x6 x7) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 2 1 1 1 0 1 1212934 1212998 1213120 x8 x9)) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 2 1 1 1 0 1 1213120 1328642 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 2 1 1 1 0 1 1213120 1214018 1328642 x10 x11) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 2 1 1 1 0 1 1328642 1376808 16777216 x12 x13)))⟩
