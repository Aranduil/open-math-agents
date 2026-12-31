import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H1_R1

/-! Split the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H4.R2.H4.R1.H1.R1.H2. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H1_R1_H2_R1

def H1 : Prop := C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 0 1 6 993 0 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 0 426384 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 426384 622886 = true
def H2 : Prop := C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 622886 623425 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 623425 790820 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 790820 950546 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 950546 951042 = true

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H1_R1.H2 := by
  intro h1 h2
  exact ⟨h1.1, (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 1 1 0 1 0 426384 623425 h1.2.1 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 1 1 0 1 426384 622886 623425 h1.2.2 h2.1)), h2.2.1, h2.2.2.1, h2.2.2.2⟩

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H1_R1_H2_R1
