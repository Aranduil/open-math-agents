import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H1_R1_H2_R1

/-! Close the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H4.R2.H4.R1.H1.R1.H2.R1.H2. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H1_R1_H2_R1.H2
  have x1 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 622886 622944 = true := by decide +kernel
  have x2 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 622944 623362 = true := by decide +kernel
  have x3 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 623362 623366 = true := by decide +kernel
  have x4 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 623366 623425 = true := by decide +kernel
  have x5 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 623425 631556 = true := by decide +kernel
  have x6 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 631556 672024 = true := by decide +kernel
  have x7 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 672024 672072 = true := by decide +kernel
  have x8 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 672072 672530 = true := by decide +kernel
  have x9 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 672530 680769 = true := by decide +kernel
  have x10 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 680769 696897 = true := by decide +kernel
  have x11 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 696897 790794 = true := by decide +kernel
  have x12 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 790794 790820 = true := by decide +kernel
  have x13 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 790820 791314 = true := by decide +kernel
  have x14 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 791314 950546 = true := by decide +kernel
  have x15 : C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 950546 951042 = true := by decide +kernel
  exact ⟨(C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 1 1 0 1 622886 623362 623425 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 1 1 0 1 622886 622944 623362 x1 x2) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 1 1 0 1 623362 623366 623425 x3 x4)), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 1 1 0 1 623425 672530 790820 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 1 1 0 1 623425 672024 672530 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 1 1 0 1 623425 631556 672024 x5 x6) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 1 1 0 1 672024 672072 672530 x7 x8)) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 1 1 0 1 672530 696897 790820 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 1 1 0 1 672530 680769 696897 x9 x10) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 1 1 0 1 696897 790794 790820 x11 x12))), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 1 1 0 1 790820 791314 950546 x13 x14), x15⟩
