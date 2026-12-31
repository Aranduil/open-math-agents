import OMAStatements.S_mo_221678

-- Reduction mo-221678.R1 of Connectedness of cones in the boundary of a 1-ended hyperbolic group
-- Credit: @adavidzh

namespace OMA.R_mo_221678_R1
open OMA.S_mo_221678

/-- First half. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (S₀ : Finset G), Nonempty G → IsHyperbolic S₀ →
    ConnectedSpace (Boundary S₀) →
      ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧ ∀ g, IsPreconnected (cone S g)

/-- Second half. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (S₀ : Finset G), ¬ Nonempty G → IsHyperbolic S₀ →
    ConnectedSpace (Boundary S₀) →
      ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧ ∀ g, IsPreconnected (cone S g)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_221678.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro G _inst1 S₀
  by_cases hc : Nonempty G
  · exact @h1 G _inst1 S₀ hc
  · exact @h2 G _inst1 S₀ hc

end OMA.R_mo_221678_R1
