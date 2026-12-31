import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2

/-! Verify or split nine-block potential windows via pure-GMP checkFast. -/

open private C00NineProof_NinePotentialEnumerate.checkFast C00NineProof_NinePotentialEnumerate.allRawCores C00NineProof_NinePotentialEnumerate.checkWindow C00NineProof_NinePotentialEnumerate.types
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NinePotentialEnumerate (checkFast allRawCores checkWindow checkFast_implies_window checkFast_of_range types)

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1

def H1 : Prop := ∀ i : Fin 55, C00NineProof_NinePotentialEnumerate.checkWindow 3 0 i.val 1 = true
def H2 : Prop := ∀ i : Fin 55, C00NineProof_NinePotentialEnumerate.checkWindow 3 1 i.val 1 = true
def H3 : Prop := ∀ i : Fin 55, C00NineProof_NinePotentialEnumerate.checkWindow 4 0 i.val 1 = true
def H4 : Prop := ∀ i : Fin 55, C00NineProof_NinePotentialEnumerate.checkWindow 4 1 i.val 1 = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2.H4 := by
  intro h30 h31 h40 h41
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have ht01 : t = 0 ∨ t = 1 := by simpa [types] using ht
    rcases ht01 with rfl | rfl; exact h30; exact h31
  · have ht01 : t = 0 ∨ t = 1 := by simpa [types] using ht
    rcases ht01 with rfl | rfl; exact h40; exact h41

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1
