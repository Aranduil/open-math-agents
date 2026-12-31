import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1

/-! Verify or split nine-block potential windows via pure-GMP checkFast. -/

open private C00NineProof_NinePotentialEnumerate.checkFast C00NineProof_NinePotentialEnumerate.allRawCores C00NineProof_NinePotentialEnumerate.checkWindow
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NinePotentialEnumerate (checkFast allRawCores checkWindow checkFast_implies_window checkFast_of_range)

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H3_R1

def H1 : Prop := ∀ b : Nat, 0 ≤ b → b < 10 → b < (allRawCores 4).length → ∀ i : Nat, i < 55 → checkFast 4 0 b 1 i 1 = true
def H2 : Prop := ∀ b : Nat, 10 ≤ b → b < 20 → b < (allRawCores 4).length → ∀ i : Nat, i < 55 → checkFast 4 0 b 1 i 1 = true
def H3 : Prop := ∀ b : Nat, 20 ≤ b → b < 30 → b < (allRawCores 4).length → ∀ i : Nat, i < 55 → checkFast 4 0 b 1 i 1 = true
def H4 : Prop := ∀ b : Nat, 30 ≤ b → b < 40 → b < (allRawCores 4).length → ∀ i : Nat, i < 55 → checkFast 4 0 b 1 i 1 = true

private theorem hlen : (allRawCores 4).length = 40 := by decide +kernel

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1.H3 := by
  intro h1 h2 h3 h4
  apply checkFast_implies_window
  intro b i
  have hblt : b.val < 40 := hlen ▸ b.isLt
  by_cases hc1 : b.val < 10
  · exact h1 b.val (by omega) hc1 b.isLt i.val i.isLt
  by_cases hc2 : b.val < 20
  · exact h2 b.val (by omega) hc2 b.isLt i.val i.isLt
  by_cases hc3 : b.val < 30
  · exact h3 b.val (by omega) hc3 b.isLt i.val i.isLt
  exact h4 b.val (by omega) hblt b.isLt i.val i.isLt

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H3_R1
