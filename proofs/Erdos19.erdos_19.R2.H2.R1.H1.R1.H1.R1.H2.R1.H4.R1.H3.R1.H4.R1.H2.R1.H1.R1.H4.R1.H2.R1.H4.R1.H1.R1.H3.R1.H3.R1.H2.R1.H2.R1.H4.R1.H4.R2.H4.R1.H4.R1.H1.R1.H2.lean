import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H4_R1_H1_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H4.R2.H4.R1.H4.R1.H1.R1.H2. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_p C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H4_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H4_R1_H1_R1.H2
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 1 1 1 2 0 16777216 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 1 1 3 1 0 819718 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 1 1 3 1 819718 16777216 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 1 1 4 995 0 16777216 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 2 1 0 1 0 205188 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 2 1 0 1 205188 205632 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 2 1 0 1 205632 303492 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 2 1 0 1 303492 336257 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 2 1 0 1 336257 549185 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 2 1 0 1 549185 790802 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 2 1 0 1 790802 791300 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 2 1 0 1 791300 792322 = true := by decide +kernel
  have x13 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 2 1 0 1 792322 852486 = true := by decide +kernel
  have x14 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 2 1 0 1 852486 852769 = true := by decide +kernel
  exact ⟨(C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 2 0 2 1 1 1 1 2 996 0 16777216 x1 (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 2 0 2 1 1 1 3 1 995 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 2 1 1 1 3 1 0 819718 16777216 x2 x3) x4)), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 2 1 2 1 0 1 0 336257 792322 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 2 1 2 1 0 1 0 205632 336257 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 2 1 2 1 0 1 0 205188 205632 x5 x6) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 2 1 2 1 0 1 205632 303492 336257 x7 x8)) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 2 1 2 1 0 1 336257 790802 792322 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 2 1 2 1 0 1 336257 549185 790802 x9 x10) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 2 1 2 1 0 1 790802 791300 792322 x11 x12))), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 2 1 2 1 0 1 792322 852486 852769 x13 x14)⟩
