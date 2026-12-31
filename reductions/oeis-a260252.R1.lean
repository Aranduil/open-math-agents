import OMAStatements.S_oeis_a260252

-- Reduction oeis-a260252.R1 of A260252: Least prime p such that n = (prime(6*q)-1)/(prime(6*p)-1) for some prime q.
-- Credit: @adavidzh

namespace OMA.R_oeis_a260252_R1
open OMA.S_oeis_a260252

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → ∀ s t : ℤ, (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) →
    ∀ r : ℚ, 0 < r → ¬ (1 < n ∧ r = 1 ∧ s ≠ t) →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
        r = ((Nat.nth Nat.Prime (p * n - 1) : ℚ) + s) / ((Nat.nth Nat.Prime (q * n - 1) : ℚ) + t)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → ∀ s t : ℤ, (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) →
    ∀ r : ℚ, 0 < r → ¬ (1 < n ∧ r = 1 ∧ s ≠ t) →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
        r = ((Nat.nth Nat.Prime (p * n - 1) : ℚ) + s) / ((Nat.nth Nat.Prime (q * n - 1) : ℚ) + t)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a260252.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a260252_R1
