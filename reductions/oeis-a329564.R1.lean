import OMAStatements.S_oeis_a329564

-- Reduction oeis-a329564.R1 of A329564: For all n >= 0, exactly five sums are prime among a(n+i) + a(n+j), 0 <= i < j < 5; lexicographically earliest such sequence of dis
-- Credit: @adavidzh

namespace OMA.R_oeis_a329564_R1
open OMA.S_oeis_a329564

/-- First half. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ), Function.Injective a → IsEarliest a → Function.Surjective a

/-- Second half. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ), ¬ Function.Injective a → IsEarliest a → Function.Surjective a

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a329564.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a
  by_cases hc : Function.Injective a
  · exact @h1 a hc
  · exact @h2 a hc

end OMA.R_oeis_a329564_R1
