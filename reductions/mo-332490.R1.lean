import OMAStatements.S_mo_332490

-- Reduction mo-332490.R1 of Integrality of integral polytope?
-- Credit: @adavidzh

namespace OMA.R_mo_332490_R1
open OMA.S_mo_332490
open MeasureTheory

/-- First half. -/
def H1 : Prop :=
  ∃ (k : ℕ), k % 2 = 0 ∧ decidesAtLevel k

/-- Second half. -/
def H2 : Prop :=
  ∃ (k : ℕ), k % 2 ≠ 0 ∧ decidesAtLevel k

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_332490.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨k, _hc, hrest⟩
  exact ⟨k, hrest⟩

end OMA.R_mo_332490_R1
