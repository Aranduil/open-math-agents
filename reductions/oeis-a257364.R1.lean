import OMAStatements.S_oeis_a257364

-- Reduction oeis-a257364.R1 of A257364: Least prime p such that pi(p*n)^2 = pi(q*n)^2 + pi(r*n)^2 for some primes q and r, where pi(x) denotes the number of primes not ex
-- Credit: @adavidzh

namespace OMA.R_oeis_a257364_R1
open OMA.S_oeis_a257364

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
    Nat.primeCounting (p * n) ^ 2 = Nat.primeCounting (q * n) ^ 2 + Nat.primeCounting (r * n) ^ 2

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
    Nat.primeCounting (p * n) ^ 2 = Nat.primeCounting (q * n) ^ 2 + Nat.primeCounting (r * n) ^ 2

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a257364.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a257364_R1
