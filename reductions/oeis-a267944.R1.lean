import OMAStatements.S_oeis_a267944

-- Reduction oeis-a267944.R1 of A267944: Primes that are a prime power minus two.
-- Credit: @adavidzh

namespace OMA.R_oeis_a267944_R1
open OMA.S_oeis_a267944

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 1 ≤ k → {q : ℕ | q.Prime ∧ ∃ p : ℕ, p.Prime ∧ q + 2 = p ^ k}.Infinite

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 1 ≤ k → {q : ℕ | q.Prime ∧ ∃ p : ℕ, p.Prime ∧ q + 2 = p ^ k}.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a267944.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_oeis_a267944_R1
