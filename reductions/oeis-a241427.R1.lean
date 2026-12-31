import OMAStatements.S_oeis_a241427

-- Reduction oeis-a241427.R1 of A241427: Smallest prime of the form n^k - k^n for some k, or 0 if no such prime exists.
-- Credit: @adavidzh

namespace OMA.R_oeis_a241427_R1
open OMA.S_oeis_a241427

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 2 ≤ n → (¬ ∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧ n = (k * p) ^ p) →
    ∃ k : ℕ, k ^ n < n ^ k ∧ (n ^ k - k ^ n).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 2 ≤ n → (¬ ∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧ n = (k * p) ^ p) →
    ∃ k : ℕ, k ^ n < n ^ k ∧ (n ^ k - k ^ n).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a241427.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a241427_R1
