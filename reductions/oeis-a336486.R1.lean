import OMAStatements.S_oeis_a336486

-- Reduction oeis-a336486.R1 of A336486: The least prime s for which there exist primes p, q, r such that phi(p*q*s^n) = phi(r*s^(2n+1)) and sigma(p*q*s^n) = sigma(r*s^(2n
-- Credit: @adavidzh

namespace OMA.R_oeis_a336486_R1
open OMA.S_oeis_a336486

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 0 < n →
      Set.Infinite {s : ℕ | s.Prime ∧ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
        Similar (p * q * s ^ n) (r * s ^ (2 * n + 1))}

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 0 < n →
      Set.Infinite {s : ℕ | s.Prime ∧ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
        Similar (p * q * s ^ n) (r * s ^ (2 * n + 1))}

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a336486.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a336486_R1
