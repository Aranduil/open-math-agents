import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2

/-! Verify or split nine-block potential windows via pure-GMP checkFast. -/

open private C00NineProof_NinePotentialEnumerate.checkFast C00NineProof_NinePotentialEnumerate.allRawCores C00NineProof_NinePotentialEnumerate.checkWindow C00NineProof_NinePotentialEnumerate.types
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NinePotentialEnumerate (checkFast allRawCores checkWindow checkFast_implies_window checkFast_of_range types)

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1

def H1 : Prop := ∀ i : Nat, 0 ≤ i → i < 14 → checkFast 0 0 0 1 i 1 = true
def H2 : Prop := ∀ i : Nat, 14 ≤ i → i < 28 → checkFast 0 0 0 1 i 1 = true
def H3 : Prop := ∀ i : Nat, 28 ≤ i → i < 42 → checkFast 0 0 0 1 i 1 = true
def H4 : Prop := ∀ i : Nat, 42 ≤ i → i < 55 → checkFast 0 0 0 1 i 1 = true

private theorem hlen0 : (allRawCores 0).length = 1 := by decide +kernel

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2.H1 := by
  intro h1 h2 h3 h4 t ht
  have ht0 : t = 0 := by simpa [types] using ht
  subst ht0
  apply checkFast_implies_window
  intro b i
  have hb0 : b.val = 0 := by have h : b.val < 1 := hlen0 ▸ (b.isLt : b.val < (allRawCores 0).length); omega
  rw [hb0]
  by_cases hi1 : i.val < 14
  · exact h1 i.val (by omega) hi1
  by_cases hi2 : i.val < 28
  · exact h2 i.val (by omega) hi2
  by_cases hi3 : i.val < 42
  · exact h3 i.val (by omega) hi3
  exact h4 i.val (by omega) i.isLt

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1
