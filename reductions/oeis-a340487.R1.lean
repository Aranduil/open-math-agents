import OMAStatements.S_oeis_a340487

-- Reduction oeis-a340487.R1 of A340487: a(n) is the least prime that is the concatenation of two n-digit primes, or 0 if there are none.
-- Credit: @adavidzh

namespace OMA.R_oeis_a340487_R1
open OMA.S_oeis_a340487

/-- First half. -/
def H1 : Prop :=
  ∀ (n P : ℕ), n % 2 = 0 → 1 ≤ n → IsLeast {p : ℕ | p.Prime ∧ 10 ^ (n - 1) ≤ p} P →
    ∃ q : ℕ, q.Prime ∧ 10 ^ (n - 1) ≤ q ∧ q < 10 ^ n ∧ (P * 10 ^ n + q).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (n P : ℕ), n % 2 ≠ 0 → 1 ≤ n → IsLeast {p : ℕ | p.Prime ∧ 10 ^ (n - 1) ≤ p} P →
    ∃ q : ℕ, q.Prime ∧ 10 ^ (n - 1) ≤ q ∧ q < 10 ^ n ∧ (P * 10 ^ n + q).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a340487.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n P
  by_cases hc : n % 2 = 0
  · exact @h1 n P hc
  · exact @h2 n P hc

end OMA.R_oeis_a340487_R1
