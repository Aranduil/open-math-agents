import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1

open private cm01 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1
open private checkM0M1P012Fast checkM0M1P012Fast_false_imp_P01
  checkM0M1P0123Fast checkM0M1P0123Fast_false_imp_P012 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
open B14Decide B14H4Help

def H1 : Prop := checkM0M1P0123Fast 6 5 0 0 0 0 = false ∧ checkM0M1P0123Fast 6 5 0 0 0 1 = false
def H2 : Prop := checkM0M1P0123Fast 6 5 0 0 0 2 = false ∧ checkM0M1P0123Fast 6 5 0 0 0 3 = false ∧
  checkM0M1P012Fast 6 5 0 0 1 = false ∧ checkM0M1P012Fast 6 5 0 0 2 = false ∧ checkM0M1P012Fast 6 5 0 0 3 = false
def H3 : Prop := cm01 6 5 0 1 = false
def H4 : Prop := cm01 6 5 0 2 = false

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4
  rintro m1 p0 p1 ⟨rfl, rfl⟩ _ hp1
  have hp1c : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by omega
  rcases hp1c with rfl | rfl | rfl
  · exact checkM0M1P012Fast_false_imp_P01 (checkM0M1P0123Fast_false_imp_P012 h1.1 h1.2 h2.1 h2.2.1) h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2
  · exact h3
  · exact h4

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
