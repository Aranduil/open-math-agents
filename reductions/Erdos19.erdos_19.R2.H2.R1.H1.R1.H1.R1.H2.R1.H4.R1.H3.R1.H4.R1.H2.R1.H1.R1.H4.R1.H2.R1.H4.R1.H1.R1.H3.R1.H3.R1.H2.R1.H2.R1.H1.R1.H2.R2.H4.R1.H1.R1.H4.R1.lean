import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H1_R1

/-! Split the potential windows of one leaf by the index of the triple. -/

open private C00NineProof_NinePotentialEnumerate.checkFast C00NineProof_NinePotentialEnumerate.allRawCores
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NinePotentialEnumerate (checkFast allRawCores checkFast_of_range)

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H1_R1_H4_R1

def H1 : Prop := ∀ b : Nat, 27 ≤ b → b < 36 → b < (allRawCores 3).length → ∀ i : Nat, 0 ≤ i → i < 20 → checkFast 3 0 b 1 i 1 = true
def H2 : Prop := ∀ b : Nat, 27 ≤ b → b < 36 → b < (allRawCores 3).length → ∀ i : Nat, 20 ≤ i → i < 40 → checkFast 3 0 b 1 i 1 = true
def H3 : Prop := ∀ b : Nat, 27 ≤ b → b < 36 → b < (allRawCores 3).length → ∀ i : Nat, 40 ≤ i → i < 55 → checkFast 3 0 b 1 i 1 = true

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H1_R1.H4 := by
  intro h1 h2 h3 b hb0 hb1 hbL i hi
  by_cases c0 : i < 20
  · exact h1 b hb0 hb1 hbL i (by omega) c0
  by_cases c1 : i < 40
  · exact h2 b hb0 hb1 hbL i (by omega) c1
  exact h3 b hb0 hb1 hbL i (by omega) (by omega)

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H1_R1_H4_R1
