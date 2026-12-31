import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2

/-! Split the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R2.H2. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_i0 C00TwoOnlyBundle_FastKernel.windowFast_split_i1 C00TwoOnlyBundle_FastKernel.windowFast_split_p C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H2_R1

def H1 : Prop := C00TwoOnlyBundle_FastKernel.windowFast 11 1 0 0 1 0 2 0 999 0 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 11 1 0 0 1 2 1 0 1 0 398978 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 11 1 0 0 1 2 1 0 1 398978 623393 = true
def H2 : Prop := C00TwoOnlyBundle_FastKernel.windowFast 11 1 0 0 1 2 1 0 1 623393 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 11 1 0 0 1 2 1 1 998 0 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 11 1 0 0 1 3 996 0 999 0 16777216 = true
def H3 : Prop := C00TwoOnlyBundle_FastKernel.windowFast 11 1 0 1 1 0 1 0 999 0 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 11 1 0 1 1 1 1 0 1 0 201480 = true
def H4 : Prop := C00TwoOnlyBundle_FastKernel.windowFast 11 1 0 1 1 1 1 0 1 201480 299810 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 11 1 0 1 1 1 1 0 1 299810 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 11 1 0 1 1 1 1 1 998 0 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 11 1 0 1 1 2 997 0 999 0 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 11 1 0 2 997 0 999 0 999 0 16777216 = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2.H2 := by
  intro h1 h2 h3 h4
  exact (C00TwoOnlyBundle_FastKernel.windowFast_split_i0 11 1 0 0 1 998 0 999 0 999 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_i1 11 1 0 0 1 0 2 997 0 999 0 16777216 h1.1 (C00TwoOnlyBundle_FastKernel.windowFast_split_i1 11 1 0 0 1 2 1 996 0 999 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_p 11 1 0 0 1 2 1 0 1 998 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 1 0 0 1 2 1 0 1 0 398978 16777216 h1.2.1 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 1 0 0 1 2 1 0 1 398978 623393 16777216 h1.2.2 h2.1)) h2.2.1) h2.2.2)) (C00TwoOnlyBundle_FastKernel.windowFast_split_i0 11 1 0 1 1 997 0 999 0 999 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_i1 11 1 0 1 1 0 1 998 0 999 0 16777216 h3.1 (C00TwoOnlyBundle_FastKernel.windowFast_split_i1 11 1 0 1 1 1 1 997 0 999 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_p 11 1 0 1 1 1 1 0 1 998 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 1 0 1 1 1 1 0 1 0 299810 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 1 0 1 1 1 1 0 1 0 201480 299810 h3.2 h4.1) h4.2.1) h4.2.2.1) h4.2.2.2.1)) h4.2.2.2.2))

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H2_R1
