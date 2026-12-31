import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1

/-! Split the finite search windows of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R2.H3.R1.H3. -/

open private C00TwoOnlyBundle_FastKernel.windowFast C00TwoOnlyBundle_FastKernel.windowFast_split_p C00TwoOnlyBundle_FastKernel.windowFast_split_t
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1

def H1 : Prop := C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 0 1 287136 331914 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 0 1 331914 332038 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 0 1 332038 332194 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 0 1 332194 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 1 1 0 299312 = true
def H2 : Prop := C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 1 1 299312 299792 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 1 1 299792 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 0 1 2 997 0 16777216 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 1 1 0 1 0 201032 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 1 1 0 1 201032 201152 = true
def H3 : Prop := C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 1 1 0 1 201152 201480 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 1 1 0 1 201480 332164 = true ∧ C00TwoOnlyBundle_FastKernel.windowFast 12 1 0 1 1 1 1 0 1 332164 16777216 = true

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1.H3 := by
  intro h1 h2 h3
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, (C00TwoOnlyBundle_FastKernel.windowFast_split_p 12 1 0 1 1 0 1 1 1 997 0 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 0 1 1 1 0 299792 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 0 1 1 1 0 299312 299792 h1.2.2.2.2 h2.1) h2.2.1) h2.2.2.1), (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 1 1 0 1 0 332164 16777216 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 1 1 0 1 0 201480 332164 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 1 1 0 1 0 201032 201480 h2.2.2.2.1 (C00TwoOnlyBundle_FastKernel.windowFast_split_t 12 1 0 1 1 1 1 0 1 201032 201152 201480 h2.2.2.2.2 h3.1)) h3.2.1) h3.2.2)⟩

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1
