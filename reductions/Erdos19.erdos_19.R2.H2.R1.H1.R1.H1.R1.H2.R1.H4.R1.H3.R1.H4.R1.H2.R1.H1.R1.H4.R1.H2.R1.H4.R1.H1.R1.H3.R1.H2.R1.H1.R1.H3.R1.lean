import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
open private SubA0E0Decide.checkPairV7
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1

def H1 : Prop := SubA0E0Decide.checkPairV7 0 1 = false ∧ SubA0E0Decide.checkPairV7 0 9 = false ∧ SubA0E0Decide.checkPairV7 0 17 = false ∧ SubA0E0Decide.checkPairV7 1 2 = false ∧ SubA0E0Decide.checkPairV7 1 10 = false ∧ SubA0E0Decide.checkPairV7 1 18 = false ∧ SubA0E0Decide.checkPairV7 4 3 = false ∧ SubA0E0Decide.checkPairV7 4 11 = false
def H2 : Prop := SubA0E0Decide.checkPairV7 4 19 = false ∧ SubA0E0Decide.checkPairV7 5 11 = false ∧ SubA0E0Decide.checkPairV7 8 1 = false ∧ SubA0E0Decide.checkPairV7 8 9 = false ∧ SubA0E0Decide.checkPairV7 8 17 = false ∧ SubA0E0Decide.checkPairV7 9 10 = false ∧ SubA0E0Decide.checkPairV7 12 3 = false ∧ SubA0E0Decide.checkPairV7 12 17 = false
def H3 : Prop := SubA0E0Decide.checkPairV7 0 2 = false ∧ SubA0E0Decide.checkPairV7 0 10 = false ∧ SubA0E0Decide.checkPairV7 0 18 = false ∧ SubA0E0Decide.checkPairV7 1 3 = false ∧ SubA0E0Decide.checkPairV7 1 11 = false ∧ SubA0E0Decide.checkPairV7 1 19 = false ∧ SubA0E0Decide.checkPairV7 4 8 = false ∧ SubA0E0Decide.checkPairV7 4 16 = false
def H4 : Prop := SubA0E0Decide.checkPairV7 5 3 = false ∧ SubA0E0Decide.checkPairV7 5 17 = false ∧ SubA0E0Decide.checkPairV7 8 2 = false ∧ SubA0E0Decide.checkPairV7 8 10 = false ∧ SubA0E0Decide.checkPairV7 8 18 = false ∧ SubA0E0Decide.checkPairV7 9 17 = false ∧ SubA0E0Decide.checkPairV7 12 9 = false ∧ SubA0E0Decide.checkPairV7 12 18 = false

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
  rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
         ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩
  exact ⟨⟨a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7⟩,
         ⟨c0, c1, c2, c3, c4, c5, c6, c7, d0, d1, d2, d3, d4, d5, d6, d7⟩⟩

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
