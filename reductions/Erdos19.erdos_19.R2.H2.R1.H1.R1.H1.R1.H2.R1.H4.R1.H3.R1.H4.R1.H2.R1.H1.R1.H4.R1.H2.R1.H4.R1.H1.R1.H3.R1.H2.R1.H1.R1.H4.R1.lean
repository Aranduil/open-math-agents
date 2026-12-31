import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
open private SubA0E0Decide.checkPairV7
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1

def H1 : Prop := SubA0E0Decide.checkPairV7 0 3 = false ∧ SubA0E0Decide.checkPairV7 0 11 = false ∧ SubA0E0Decide.checkPairV7 0 19 = false ∧ SubA0E0Decide.checkPairV7 1 8 = false
def H2 : Prop := SubA0E0Decide.checkPairV7 1 16 = false ∧ SubA0E0Decide.checkPairV7 4 1 = false ∧ SubA0E0Decide.checkPairV7 4 9 = false ∧ SubA0E0Decide.checkPairV7 4 17 = false
def H3 : Prop := SubA0E0Decide.checkPairV7 5 9 = false ∧ SubA0E0Decide.checkPairV7 5 18 = false ∧ SubA0E0Decide.checkPairV7 8 3 = false ∧ SubA0E0Decide.checkPairV7 8 11 = false
def H4 : Prop := SubA0E0Decide.checkPairV7 8 19 = false ∧ SubA0E0Decide.checkPairV7 9 18 = false ∧ SubA0E0Decide.checkPairV7 12 10 = false ∧ SubA0E0Decide.checkPairV7 12 19 = false

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 := by
  rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ ⟨c0, c1, c2, c3⟩ ⟨d0, d1, d2, d3⟩
  exact ⟨a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3, d0, d1, d2, d3⟩

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
