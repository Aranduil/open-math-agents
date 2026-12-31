import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
open private SubA0E0Decide.DpA0E0Ok SubA0E0Decide.checkPairV7
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop := SubA0E0Decide.DpA0E0Ok
def H2 : Prop := SubA0E0Decide.checkPairV7 0 0 = false ∧ SubA0E0Decide.checkPairV7 0 8 = false ∧ SubA0E0Decide.checkPairV7 0 16 = false ∧ SubA0E0Decide.checkPairV7 1 1 = false ∧ SubA0E0Decide.checkPairV7 1 9 = false ∧ SubA0E0Decide.checkPairV7 1 17 = false
def H3 : Prop := SubA0E0Decide.checkPairV7 4 2 = false ∧ SubA0E0Decide.checkPairV7 4 10 = false ∧ SubA0E0Decide.checkPairV7 4 18 = false ∧ SubA0E0Decide.checkPairV7 5 10 = false ∧ SubA0E0Decide.checkPairV7 5 19 = false ∧ SubA0E0Decide.checkPairV7 8 8 = false
def H4 : Prop := SubA0E0Decide.checkPairV7 8 16 = false ∧ SubA0E0Decide.checkPairV7 9 3 = false ∧ SubA0E0Decide.checkPairV7 9 19 = false ∧ SubA0E0Decide.checkPairV7 12 11 = false ∧ SubA0E0Decide.checkPairV7 13 19 = false

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  rintro hdp ⟨a0, a1, a2, a3, a4, a5⟩ ⟨b0, b1, b2, b3, b4, b5⟩ ⟨c0, c1, c2, c3, c4⟩
  exact ⟨hdp, a0, a1, a2, a3, a4, a5, b0, b1, b2, b3, b4, b5, c0, c1, c2, c3, c4⟩

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
