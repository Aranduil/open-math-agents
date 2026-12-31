import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H2_R1_H2_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H4.R2.H4.R1.H2.R1.H2.R1.H2. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_p C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H2_R1_H2_R1.H2
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 4 1 0 1 688646 688914 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 4 1 0 1 688914 819462 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 4 1 0 1 819462 1147522 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 4 1 0 1 1147522 1196554 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 4 1 0 1 1196554 1196674 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 4 1 0 1 1196674 1204808 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 4 1 0 1 1204808 1222208 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 4 1 0 1 1222208 16777216 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 4 1 1 2 0 16777216 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 4 1 3 1 0 173824 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 4 1 3 1 173824 16777216 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 4 1 4 995 0 16777216 = true := by decide +kernel
  exact ⟨(C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 4 1 0 1 688646 1196554 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 4 1 0 1 688646 819462 1196554 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 4 1 0 1 688646 688914 819462 x1 x2) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 4 1 0 1 819462 1147522 1196554 x3 x4)) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 4 1 0 1 1196554 1204808 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 4 1 0 1 1196554 1196674 1204808 x5 x6) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 4 1 0 1 1204808 1222208 16777216 x7 x8))), (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 2 0 0 1 4 1 1 2 996 0 16777216 x9 (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 2 0 0 1 4 1 3 1 995 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 4 1 3 1 0 173824 16777216 x10 x11) x12))⟩
