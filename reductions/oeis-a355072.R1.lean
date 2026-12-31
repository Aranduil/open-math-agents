import OMAStatements.S_oeis_a355072

-- Reduction oeis-a355072.R1 of A355072: a(0) = 0, a(1) = 1; for n > 1, a(n) is the smallest positive number whose sum a(n) + a(n-1) is distinct from all previous sums, a(
-- Credit: @adavidzh

namespace OMA.R_oeis_a355072_R1
open OMA.S_oeis_a355072

/-- First half. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ), Function.Injective a → IsSeq a → ∀ m : ℕ, 0 < m → ∃ n : ℕ, a n = m

/-- Second half. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ), ¬ Function.Injective a → IsSeq a → ∀ m : ℕ, 0 < m → ∃ n : ℕ, a n = m

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a355072.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a
  by_cases hc : Function.Injective a
  · exact @h1 a hc
  · exact @h2 a hc

end OMA.R_oeis_a355072_R1
