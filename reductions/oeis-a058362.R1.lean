import OMAStatements.S_oeis_a058362

-- Reduction oeis-a058362.R1 of A058362: Initial primes of sets of 6 consecutive primes in arithmetic progression.
-- Credit: @adavidzh

namespace OMA.R_oeis_a058362_R1
open OMA.S_oeis_a058362

/-- First half. -/
def H1 : Prop :=
  ∀ (L : ℕ), L % 2 = 0 → ∃ k d : ℕ, 1 ≤ k ∧ ∀ i : ℕ, i < L → pr (k + i) = pr k + i * d

/-- Second half. -/
def H2 : Prop :=
  ∀ (L : ℕ), L % 2 ≠ 0 → ∃ k d : ℕ, 1 ≤ k ∧ ∀ i : ℕ, i < L → pr (k + i) = pr k + i * d

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a058362.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro L
  by_cases hc : L % 2 = 0
  · exact @h1 L hc
  · exact @h2 L hc

end OMA.R_oeis_a058362_R1
