import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H3_R1

/-! Split the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H4.R2.H4.R1.H3.R1.H1. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H3_R1_H1_R1

def H1 : Prop := C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 1 1 0 1 0 545570 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 1 1 0 1 545570 856842 = true
def H2 : Prop := C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 1 1 0 1 856842 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 1 1 1 1 0 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 1 1 2 1 0 201348 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 1 1 1 1 2 1 201348 202250 = true

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H3_R1.H1 := by
  intro h1 h2
  exact ⟨(C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 1 1 0 1 0 545570 16777216 h1.1 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 1 1 1 1 0 1 545570 856842 16777216 h1.2 h2.1)), h2.2.1, h2.2.2.1, h2.2.2.2⟩

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H3_R1_H1_R1
