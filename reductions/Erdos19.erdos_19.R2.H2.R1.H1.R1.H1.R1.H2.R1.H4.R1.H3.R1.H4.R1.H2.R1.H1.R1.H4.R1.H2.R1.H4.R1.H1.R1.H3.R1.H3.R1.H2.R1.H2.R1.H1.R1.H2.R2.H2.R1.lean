import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2

/-! Verify or split nine-block potential windows via pure-GMP checkFast. -/

open private C00NineProof_NinePotentialEnumerate.checkFast C00NineProof_NinePotentialEnumerate.allRawCores C00NineProof_NinePotentialEnumerate.checkWindow C00NineProof_NinePotentialEnumerate.types
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NinePotentialEnumerate (checkFast allRawCores checkWindow checkFast_implies_window checkFast_of_range types)

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H2_R1

def H1 : Prop := ∀ b : Nat, 0 ≤ b → b < 4 → b < (allRawCores 1).length → ∀ i : Nat, i < 55 → checkFast 1 0 b 1 i 1 = true
def H2 : Prop := ∀ b : Nat, 4 ≤ b → b < 7 → b < (allRawCores 1).length → ∀ i : Nat, i < 55 → checkFast 1 0 b 1 i 1 = true
def H3 : Prop := ∀ b : Nat, 0 ≤ b → b < 1 → b < (allRawCores 0).length → ∀ i : Nat, i < 55 → checkFast 1 1 b 1 i 1 = true

private theorem hlen1 : (allRawCores 1).length = 7 := by decide +kernel
private theorem hlen0 : (allRawCores 0).length = 1 := by decide +kernel

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2.H2 := by
  intro h1 h2 h3 t ht
  have ht01 : t = 0 ∨ t = 1 := by simpa [types] using ht
  rcases ht01 with rfl | rfl
  · apply checkFast_implies_window; intro b i
    have hblt : b.val < 7 := hlen1 ▸ b.isLt
    by_cases hc : b.val < 4
    · exact h1 b.val (by omega) hc b.isLt i.val i.isLt
    · exact h2 b.val (by omega) hblt b.isLt i.val i.isLt
  · apply checkFast_implies_window; intro b i
    have hblt0 : b.val < 1 := lt_of_lt_of_eq b.isLt hlen0
    exact h3 b.val (by omega) hblt0 b.isLt i.val i.isLt

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H2_R1
