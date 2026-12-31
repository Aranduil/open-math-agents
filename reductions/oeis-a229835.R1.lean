import OMAStatements.S_oeis_a229835

-- Reduction oeis-a229835.R1 of A229835: Number of ways to write n = (p - 1)/6 + q, where p is a prime, and q is a term of the sequence A000009.
-- Credit: @adavidzh

namespace OMA.R_oeis_a229835_R1
open OMA.S_oeis_a229835

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 < n → ∃ p k : ℕ, p.Prime ∧ p + 6 * (Nat.Partition.distincts k).card = 6 * n + 1

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 < n → ∃ p k : ℕ, p.Prime ∧ p + 6 * (Nat.Partition.distincts k).card = 6 * n + 1

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a229835.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a229835_R1
