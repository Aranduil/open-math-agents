import OMAStatements.S_oeis_a104157

-- Reduction oeis-a104157.R1 of A104157: Smallest of n^2 consecutive primes that form an n X n magic square with the least magic constant, or 0 if no such magic square exi
-- Credit: @adavidzh

namespace OMA.R_oeis_a104157_R1
open OMA.S_oeis_a104157

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 4 < n →
    a n = Nat.nth Nat.Prime
      (sInf {k : ℕ | 1 ≤ k ∧ n ∣ winSum n k ∧ (winSum n k / n) % 2 = n % 2})

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 4 < n →
    a n = Nat.nth Nat.Prime
      (sInf {k : ℕ | 1 ≤ k ∧ n ∣ winSum n k ∧ (winSum n k / n) % 2 = n % 2})

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a104157.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a104157_R1
