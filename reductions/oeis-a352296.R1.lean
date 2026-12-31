import OMAStatements.S_oeis_a352296

-- Reduction oeis-a352296.R1 of A352296: Smallest number that can be expressed as the sum of two primes in exactly n ways or -1 if no such number exists.
-- Credit: @adavidzh

namespace OMA.R_oeis_a352296_R1
open OMA.S_oeis_a352296

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → ∃ m : ℕ,
    Set.ncard {t : ℕ × ℕ | t.1.Prime ∧ t.2.Prime ∧ t.1 ≤ t.2 ∧ t.1 + t.2 = m} = n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → ∃ m : ℕ,
    Set.ncard {t : ℕ × ℕ | t.1.Prime ∧ t.2.Prime ∧ t.1 ≤ t.2 ∧ t.1 + t.2 = m} = n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a352296.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a352296_R1
