import OMAStatements.S_oeis_a256558_c2

-- Reduction oeis-a256558-c2.R1 of A256558: Number of ways to write n = p + floor(k*(k+1)/4), where p is a prime and k is a positive integer.
-- Credit: @adavidzh

namespace OMA.R_oeis_a256558_c2_R1
open OMA.S_oeis_a256558_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 < n → ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ n = p + k * (k + 1) / 4

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 < n → ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ n = p + k * (k + 1) / 4

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a256558_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a256558_c2_R1
