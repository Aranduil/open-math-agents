import OMAStatements.S_oeis_a246502

-- Reduction oeis-a246502.R1 of A246502: a(n) is the smallest term of A242720 that is repeated exactly n times, or 0 if there is no such term.
-- Credit: @adavidzh

namespace OMA.R_oeis_a246502_R1
open OMA.S_oeis_a246502

/-- First half. -/
def H1 : Prop :=
  ∀ (multiplicity : ℕ), multiplicity % 2 = 0 → 0 < multiplicity →
      ∃ m : ℕ, {n | OccursAt m n}.ncard = multiplicity

/-- Second half. -/
def H2 : Prop :=
  ∀ (multiplicity : ℕ), multiplicity % 2 ≠ 0 → 0 < multiplicity →
      ∃ m : ℕ, {n | OccursAt m n}.ncard = multiplicity

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a246502.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro multiplicity
  by_cases hc : multiplicity % 2 = 0
  · exact @h1 multiplicity hc
  · exact @h2 multiplicity hc

end OMA.R_oeis_a246502_R1
