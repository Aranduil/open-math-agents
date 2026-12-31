import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H3_R1

/-! Split the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H4.R2.H4.R1.H3.R1.H4. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_p C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H3_R1_H4_R1

def H1 : Prop := C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 0 1 0 1 336417 565584 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 0 1 0 1 565584 598788 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 0 1 0 1 598788 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 0 1 1 1 0 426369 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 0 1 1 1 426369 426754 = true
def H2 : Prop := C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 0 1 1 1 426754 426768 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 0 1 1 1 426768 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 0 1 2 997 0 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 1 1 0 1 0 172804 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 2 1 1 1 0 1 172804 287496 = true

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H3_R1.H4 := by
  intro h1 h2
  exact ⟨h1.1, h1.2.1, h1.2.2.1, (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 2 0 2 1 0 1 1 1 997 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 2 1 0 1 1 1 0 426369 16777216 h1.2.2.2.1 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 2 1 0 1 1 1 426369 426768 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 2 1 0 1 1 1 426369 426754 426768 h1.2.2.2.2 h2.1) h2.2.1)) h2.2.2.1), h2.2.2.2.1, h2.2.2.2.2⟩

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H3_R1_H4_R1
