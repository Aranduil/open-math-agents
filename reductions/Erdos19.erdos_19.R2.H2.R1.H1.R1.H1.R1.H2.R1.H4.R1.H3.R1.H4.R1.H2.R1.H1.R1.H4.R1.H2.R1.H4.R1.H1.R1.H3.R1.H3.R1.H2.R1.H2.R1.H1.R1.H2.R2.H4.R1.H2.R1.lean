import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1

/-! Verify or split nine-block potential windows via pure-GMP checkFast. -/

open private C00NineProof_NinePotentialEnumerate.checkFast C00NineProof_NinePotentialEnumerate.allRawCores C00NineProof_NinePotentialEnumerate.checkWindow
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NinePotentialEnumerate (checkFast allRawCores checkWindow checkFast_implies_window checkFast_of_range)

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1

def H1 : Prop := ∀ b : Nat, 0 ≤ b → b < 7 → b < (allRawCores 2).length → ∀ i : Nat, i < 55 → checkFast 3 1 b 1 i 1 = true
def H2 : Prop := ∀ b : Nat, 7 ≤ b → b < 14 → b < (allRawCores 2).length → ∀ i : Nat, i < 55 → checkFast 3 1 b 1 i 1 = true
def H3 : Prop := ∀ b : Nat, 14 ≤ b → b < 21 → b < (allRawCores 2).length → ∀ i : Nat, i < 55 → checkFast 3 1 b 1 i 1 = true

private theorem hlen : (allRawCores 2).length = 21 := by decide +kernel

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1.H2 := by
  intro h1 h2 h3
  apply checkFast_implies_window
  intro b i
  have hblt : b.val < 21 := hlen ▸ b.isLt
  by_cases hc1 : b.val < 7
  · exact h1 b.val (by omega) hc1 b.isLt i.val i.isLt
  by_cases hc2 : b.val < 14
  · exact h2 b.val (by omega) hc2 b.isLt i.val i.isLt
  exact h3 b.val (by omega) hblt b.isLt i.val i.isLt

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1
