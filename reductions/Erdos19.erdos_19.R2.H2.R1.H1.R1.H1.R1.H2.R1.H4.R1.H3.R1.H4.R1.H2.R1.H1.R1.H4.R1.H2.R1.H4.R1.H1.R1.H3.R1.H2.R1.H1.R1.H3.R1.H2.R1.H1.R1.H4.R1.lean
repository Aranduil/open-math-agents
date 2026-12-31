import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
open private SubA0E0Decide.maskToForb SubA0E0Decide.or10 SubA0E0Decide.checkEwTree SubA0E0Decide.checkPairV7
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1

/-! Split one pair check by the size of the third class. -/

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1

def H1 : Prop := SubA0E0Decide.checkEwTree 8 9 1 4 9 0 = false
def H2 : Prop := SubA0E0Decide.checkEwTree 8 9 2 4 9 0 = false
def H3 : Prop := SubA0E0Decide.checkEwTree 8 9 3 4 9 0 = false
def H4 : Prop := SubA0E0Decide.checkEwTree 8 9 4 4 9 0 = false

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4
  unfold H1 at h1; unfold H2 at h2; unfold H3 at h3; unfold H4 at h4
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 SubA0E0Decide.checkPairV7
  dsimp only
  rw [show SubA0E0Decide.or10 (SubA0E0Decide.maskToForb 8) (SubA0E0Decide.maskToForb 9) = 4 by decide, h1, h2, h3, h4]
  rfl

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
