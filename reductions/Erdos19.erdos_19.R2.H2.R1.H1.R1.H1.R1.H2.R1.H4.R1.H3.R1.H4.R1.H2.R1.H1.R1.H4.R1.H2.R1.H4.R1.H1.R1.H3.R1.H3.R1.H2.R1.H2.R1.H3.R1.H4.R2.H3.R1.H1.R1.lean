import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1

/-! Split the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R2.H3.R1.H1. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H1_R1

def H1 : Prop := C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 0 1 0 999 0 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 0 1 0 172609 = true
def H2 : Prop := C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 0 1 172609 426370 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 0 1 426370 622944 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 0 1 622944 631616 = true
def H3 : Prop := C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 0 1 631616 697152 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 0 1 697152 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 1 2 0 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 3 1 0 426258 = true

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1.H1 := by
  intro h1 h2 h3
  exact ⟨h1.1, (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 1 1 0 1 0 622944 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 1 1 0 1 0 426370 622944 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 1 1 0 1 0 172609 426370 h1.2 h2.1) h2.2.1) (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 1 1 0 1 622944 697152 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 1 1 0 1 622944 631616 697152 h2.2.2 h3.1) h3.2.1)), h3.2.2.1, h3.2.2.2⟩

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H1_R1
