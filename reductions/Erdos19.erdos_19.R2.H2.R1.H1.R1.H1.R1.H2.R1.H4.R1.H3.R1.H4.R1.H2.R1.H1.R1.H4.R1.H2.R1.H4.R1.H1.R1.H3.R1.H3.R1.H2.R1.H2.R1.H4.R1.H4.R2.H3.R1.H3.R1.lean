import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H3_R1

/-! Split the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H4.R2.H3.R1.H3. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_p C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H3_R1_H3_R1

def H1 : Prop := C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 1 1 1 1 0 1 202498 852233 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 1 1 1 1 0 1 852233 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 1 1 1 1 1 1 0 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 1 1 1 1 2 1 0 16777216 = true
def H2 : Prop := C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 1 1 1 1 3 1 0 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 1 1 1 1 4 995 0 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 1 1 2 1 0 1 0 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 1 1 2 1 1 1 0 721474 = true
def H3 : Prop := C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 1 1 2 1 1 1 721474 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 1 1 2 1 2 997 0 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 1 1 3 996 0 1 0 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 1 1 3 996 1 1 0 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 1 1 3 996 2 1 0 16777216 = true

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H3_R1.H3 := by
  intro h1 h2 h3
  exact ⟨h1.1, h1.2.1, h1.2.2.1, (C00TwoOnlyBundle_FastKernel.windowFast_split_p 11 2 0 1 1 1 1 2 2 995 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_p 11 2 0 1 1 1 1 2 1 1 0 16777216 h1.2.2.2 h2.1) h2.2.1), (C00TwoOnlyBundle_FastKernel.windowFast_split_p 11 2 0 1 1 2 1 0 2 997 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_p 11 2 0 1 1 2 1 0 1 1 0 16777216 h2.2.2.1 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 11 2 0 1 1 2 1 1 1 0 721474 16777216 h2.2.2.2 h3.1)) h3.2.1), h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2⟩

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H3_R1_H3_R1
