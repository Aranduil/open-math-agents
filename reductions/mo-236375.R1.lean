import OMAStatements.S_mo_236375

-- Reduction mo-236375.R1 of Does the category of G-spectra know G?
-- Credit: @adavidzh

namespace OMA.R_mo_236375_R1
open OMA.S_mo_236375
open Topology AlgebraicTopology CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory Simplicial

/-- First half. -/
def H1 : Prop :=
  ∀ (G H : Type) [Group G] [Group H] (Sp : SSet.{1}), Nonempty G → PresentsSpectra Sp → EquivalentOverSpectra G H Sp → Nonempty (G ≃* H)

/-- Second half. -/
def H2 : Prop :=
  ∀ (G H : Type) [Group G] [Group H] (Sp : SSet.{1}), ¬ Nonempty G → PresentsSpectra Sp → EquivalentOverSpectra G H Sp → Nonempty (G ≃* H)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_236375.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro G H _inst1 _inst2 Sp
  by_cases hc : Nonempty G
  · exact @h1 G H _inst1 _inst2 Sp hc
  · exact @h2 G H _inst1 _inst2 Sp hc

end OMA.R_mo_236375_R1
