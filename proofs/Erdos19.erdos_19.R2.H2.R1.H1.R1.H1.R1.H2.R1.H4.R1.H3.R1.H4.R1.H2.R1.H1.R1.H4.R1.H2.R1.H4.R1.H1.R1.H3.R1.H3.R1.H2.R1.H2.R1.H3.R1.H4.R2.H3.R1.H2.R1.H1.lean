import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H2_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R2.H3.R1.H2.R1.H1. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H2_R1.H1
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 3 1 426258 426502 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 3 1 426502 427014 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 3 1 427014 16777216 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 4 995 0 16777216 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 0 1 0 287136 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 0 1 287136 397450 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 0 1 397450 397458 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 0 1 397458 397574 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 0 1 397574 397700 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 0 1 397700 397704 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 0 1 397704 397706 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 0 1 397706 397714 = true := by decide +kernel
  have x13 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 0 1 397714 398224 = true := by decide +kernel
  have x14 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 0 1 398224 549672 = true := by decide +kernel
  have x15 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 0 1 549672 594216 = true := by decide +kernel
  have x16 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 0 1 594216 594696 = true := by decide +kernel
  have x17 : C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 0 1 594696 660490 = true := by decide +kernel
  exact ⟨x1, (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 1 1 3 1 426502 427014 16777216 x2 x3), x4, (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 2 1 0 1 0 397574 397714 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 2 1 0 1 0 397450 397574 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 2 1 0 1 0 287136 397450 x5 x6) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 2 1 0 1 397450 397458 397574 x7 x8)) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 2 1 0 1 397574 397704 397714 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 2 1 0 1 397574 397700 397704 x9 x10) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 2 1 0 1 397704 397706 397714 x11 x12))), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 2 1 0 1 397714 549672 594696 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 2 1 0 1 397714 398224 549672 x13 x14) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 2 1 0 1 549672 594216 594696 x15 x16)), x17⟩
