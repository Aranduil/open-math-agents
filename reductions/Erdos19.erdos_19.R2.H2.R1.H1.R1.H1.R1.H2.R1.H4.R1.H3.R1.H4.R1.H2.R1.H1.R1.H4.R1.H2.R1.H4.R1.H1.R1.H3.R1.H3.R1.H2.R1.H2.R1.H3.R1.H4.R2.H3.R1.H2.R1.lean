import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1

/-! Split the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R2.H3.R1.H2. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_i1 C00TwoOnlyBundle_FastKernel.windowFast_split_p C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H2_R1

def H1 : Prop := C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 3 1 426258 426502 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 3 1 426502 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 1 1 4 995 0 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 0 1 0 397714 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 0 1 397714 594696 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 0 1 594696 660490 = true
def H2 : Prop := C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 0 1 660490 803112 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 0 1 803112 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 1 1 0 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 2 1 0 397574 = true
def H3 : Prop := C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 2 1 397574 397700 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 2 1 397700 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 2 1 3 996 0 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 3 1 0 999 0 16777216 = true
def H4 : Prop := C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 0 1 4 995 0 999 0 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 0 1 0 287136 = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1.H2 := by
  intro h1 h2 h3 h4
  exact ⟨h1.1, h1.2.1, h1.2.2.1, (C00TwoOnlyBundle_FastKernel.windowFast_split_i1 12 1 0 0 1 2 1 996 0 999 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 1 0 0 1 2 1 0 1 998 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 2 1 0 1 0 397714 16777216 h1.2.2.2.1 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 2 1 0 1 397714 594696 16777216 h1.2.2.2.2.1 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 2 1 0 1 594696 803112 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 2 1 0 1 594696 660490 803112 h1.2.2.2.2.2 h2.1) h2.2.1))) (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 1 0 0 1 2 1 1 1 997 0 16777216 h2.2.2.1 (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 1 0 0 1 2 1 2 1 996 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 2 1 2 1 0 397700 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 0 1 2 1 2 1 0 397574 397700 h2.2.2.2 h3.1) h3.2.1) h3.2.2.1))) (C00TwoOnlyBundle_FastKernel.windowFast_split_i1 12 1 0 0 1 3 1 995 0 999 0 16777216 h3.2.2.2 h4.1)), h4.2⟩

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H2_R1
