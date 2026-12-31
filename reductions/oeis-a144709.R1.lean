import OMAStatements.S_oeis_a144709

-- Reduction oeis-a144709.R1 of A144709: Integers m > 1 such that there is not a pair of primes (m^2+m-k, m^2+m+k), 1 <= k < m, between successive squares m^2 and (m+1)^2.
-- Credit: @adavidzh

namespace OMA.R_oeis_a144709_R1
open OMA.S_oeis_a144709

/-- First half. -/
def H1 : Prop :=
  ∀ (ε : ℝ), ε < 0 → 0 < ε → ∃ N : ℕ, ∀ x : ℕ, N ≤ x → (count x : ℝ) < ε * (x : ℝ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (ε : ℝ), ¬ (ε < 0) → 0 < ε → ∃ N : ℕ, ∀ x : ℕ, N ≤ x → (count x : ℝ) < ε * (x : ℝ)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a144709.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ε
  by_cases hc : ε < 0
  · exact @h1 ε hc
  · exact @h2 ε hc

end OMA.R_oeis_a144709_R1
