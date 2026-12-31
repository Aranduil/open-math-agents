import FormalConjectures.Wikipedia.Taxicab

-- Reduction Taxicab.taxicab_for_5_2_2.R1 of Taxicab numbers — taxicab for 5 2 2
-- Credit: @adavidzh

namespace OMA.R_Taxicab_taxicab_for_5_2_2_R1
open Taxicab

/-- First half. -/
def H1 : Prop :=
  ∃ (x : ℕ), x % 2 = 0 ∧ IsTaxicabFor 5 2 2 x

/-- Second half. -/
def H2 : Prop :=
  ∃ (x : ℕ), x % 2 ≠ 0 ∧ IsTaxicabFor 5 2 2 x

theorem main : H1 → H2 →
    type_of% @Taxicab.taxicab_for_5_2_2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨x, _hc, hrest⟩
  exact ⟨x, hrest⟩

end OMA.R_Taxicab_taxicab_for_5_2_2_R1
