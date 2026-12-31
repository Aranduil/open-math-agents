import OMAReductions.R_mo_243358_R1_H2_R1

-- Credit: @Qwert-ly
-- Credit: @Qwert-ly (original triangle construction)
-- Source: https://mathoverflow.net/questions/243358

open Finset SimpleGraph.TripartiteFromTriangles

theorem OMA.solution : OMA.R_mo_243358_R1_H2_R1.H2 := by
  classical
  intro A E _ _ x y z h
  let f (i : E) := (x i, y i, z i)
  let t := univ.image f
  have mem (a b c : A) : (a, b, c) ∈ t ↔ ∃ i, x i = a ∧ y i = b ∧ z i = c := by
    simp [t, f]
  letI : ExplicitDisjoint t := by
    constructor <;> simp only [mem] <;> grind
  letI : NoAccidental t := by
    constructor
    simp only [mem]
    grind
  have inj : Function.Injective f := by
    simp only [Function.Injective, f, Prod.mk.injEq]
    grind
  have size : Fintype.card (A ⊕ A ⊕ A) = 3 * Fintype.card A := by
    simp only [Fintype.card_sum]
    omega
  rw [← size, ruzsaSzemerediNumberNat_card, ← card_univ (α := E),
    ← card_image_of_injective univ inj, ← card_triangles t]
  exact (locallyLinear t).le_ruzsaSzemerediNumber
