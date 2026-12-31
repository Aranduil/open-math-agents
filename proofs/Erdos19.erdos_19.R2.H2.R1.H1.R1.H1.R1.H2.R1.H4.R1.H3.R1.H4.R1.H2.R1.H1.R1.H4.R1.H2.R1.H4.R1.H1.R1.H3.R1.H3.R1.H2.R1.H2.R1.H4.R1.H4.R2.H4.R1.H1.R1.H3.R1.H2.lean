import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H1_R1_H3_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H4.R2.H4.R1.H1.R1.H3.R1.H2. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H1_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H1_R1_H3_R1.H2
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 3 1 434817 1147488 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 3 1 1147488 1197578 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 3 1 1197578 1316358 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 3 1 1316358 16777216 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 4 995 0 16777216 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 0 1 0 286888 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 0 1 286888 397450 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 0 1 397450 397458 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 0 1 397458 397574 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 0 1 397574 397700 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 0 1 397700 397706 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 0 1 397706 397714 = true := by decide +kernel
  have x13 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 0 1 397714 549137 = true := by decide +kernel
  have x14 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 0 1 549137 549393 = true := by decide +kernel
  exact ⟨(C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 1 1 3 1 434817 1197578 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 1 1 3 1 434817 1147488 1197578 x1 x2) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 1 1 3 1 1197578 1316358 16777216 x3 x4)), x5, (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 2 1 0 1 0 397700 549393 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 2 1 0 1 0 397450 397700 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 2 1 0 1 0 286888 397450 x6 x7) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 2 1 0 1 397450 397458 397700 x8 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 2 1 0 1 397458 397574 397700 x9 x10))) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 2 1 0 1 397700 397714 549393 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 2 1 0 1 397700 397706 397714 x11 x12) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 2 1 0 1 397714 549137 549393 x13 x14)))⟩
