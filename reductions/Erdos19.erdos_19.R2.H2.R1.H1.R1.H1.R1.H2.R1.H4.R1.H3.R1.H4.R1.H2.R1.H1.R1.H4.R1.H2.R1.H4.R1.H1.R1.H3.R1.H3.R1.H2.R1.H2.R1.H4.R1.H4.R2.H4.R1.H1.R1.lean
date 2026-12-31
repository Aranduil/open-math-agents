import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1

/-! Split the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H4.R2.H4.R1.H1. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_i1 C00TwoOnlyBundle_FastKernel.windowFast_split_p C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H1_R1

def H1 : Prop := C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 0 1 0 2 0 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 0 1 2 3 0 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 0 1 5 1 0 16777216 = true
def H2 : Prop := C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 0 1 6 993 0 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 0 623425 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 623425 790820 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 790820 950546 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 950546 951042 = true
def H3 : Prop := C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 951042 951056 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 0 1 951056 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 1 1 1 998 0 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 0 1 0 549393 = true
def H4 : Prop := C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 0 1 549393 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 1 1 0 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 2 1 0 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 1 2 1 3 996 0 332042 = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1.H1 := by
  intro h1 h2 h3 h4
  exact ⟨(C00TwoOnlyBundle_FastKernel.windowFast_split_i1 12 2 0 0 1 0 1 1 0 999 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 2 0 0 1 0 1 0 2 997 0 16777216 h1.1 (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 2 0 0 1 0 1 2 3 994 0 16777216 h1.2.1 (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 2 0 0 1 0 1 5 1 993 0 16777216 h1.2.2 h2.1))) (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 2 0 0 1 1 1 0 1 998 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 1 1 0 1 0 623425 16777216 h2.2.1 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 1 1 0 1 623425 790820 16777216 h2.2.2.1 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 1 1 0 1 790820 951056 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 1 1 0 1 790820 950546 951056 h2.2.2.2.1 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 1 1 0 1 950546 951042 951056 h2.2.2.2.2 h3.1)) h3.2.1))) h3.2.2.1)), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 2 0 0 1 2 1 0 1 0 549393 16777216 h3.2.2.2 h4.1), h4.2.1, h4.2.2.1, h4.2.2.2⟩

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2_H4_R1_H1_R1
