import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2

/-! Verify or split nine-block potential windows via pure-GMP checkFast. -/

open private C00NineProof_NinePotentialEnumerate.checkFast C00NineProof_NinePotentialEnumerate.allRawCores C00NineProof_NinePotentialEnumerate.checkWindow C00NineProof_NinePotentialEnumerate.types
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NinePotentialEnumerate (checkFast allRawCores checkWindow checkFast_implies_window checkFast_of_range types)

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H3_R1

def H1 : Prop := ∀ b : Nat, 0 ≤ b → b < 7 → b < (allRawCores 2).length → ∀ i : Nat, i < 55 → checkFast 2 0 b 1 i 1 = true
def H2 : Prop := ∀ b : Nat, 7 ≤ b → b < 14 → b < (allRawCores 2).length → ∀ i : Nat, i < 55 → checkFast 2 0 b 1 i 1 = true
def H3 : Prop := ∀ b : Nat, 14 ≤ b → b < 21 → b < (allRawCores 2).length → ∀ i : Nat, i < 55 → checkFast 2 0 b 1 i 1 = true
def H4 : Prop := ∀ b : Nat, 0 ≤ b → b < 7 → b < (allRawCores 1).length → ∀ i : Nat, i < 55 → checkFast 2 1 b 1 i 1 = true

private theorem hlen2 : (allRawCores 2).length = 21 := by decide +kernel
private theorem hlen1 : (allRawCores 1).length = 7 := by decide +kernel

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2.H3 := by
  intro h1 h2 h3 h4 t ht
  have ht01 : t = 0 ∨ t = 1 := by simpa [types] using ht
  rcases ht01 with rfl | rfl
  · apply checkFast_implies_window; intro b i
    have hblt : b.val < 21 := hlen2 ▸ b.isLt
    by_cases hc1 : b.val < 7
    · exact h1 b.val (by omega) hc1 b.isLt i.val i.isLt
    by_cases hc2 : b.val < 14
    · exact h2 b.val (by omega) hc2 b.isLt i.val i.isLt
    exact h3 b.val (by omega) hblt b.isLt i.val i.isLt
  · apply checkFast_implies_window; intro b i
    exact h4 b.val (by omega) (hlen1 ▸ b.isLt) b.isLt i.val i.isLt

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H3_R1
