import OMAStatements.S_oeis_a200474

-- Reduction oeis-a200474.R1 of A200474: a(n) = floor(10*(prime(n+1)-prime(n))/log(prime(n))^2).
-- Credit: @adavidzh

namespace OMA.R_oeis_a200474_R1
open OMA.S_oeis_a200474

/-- First half. -/
def H1 : Prop :=
  ∀ (p q : ℕ), p % 2 = 0 → 11 ≤ p → Nat.Prime p → Nat.Prime q → p < q →
      (∀ r : ℕ, Nat.Prime r → p < r → q ≤ r) →
      (q : ℝ) - (p : ℝ) < (Real.log (p : ℝ)) ^ 2

/-- Second half. -/
def H2 : Prop :=
  ∀ (p q : ℕ), p % 2 ≠ 0 → 11 ≤ p → Nat.Prime p → Nat.Prime q → p < q →
      (∀ r : ℕ, Nat.Prime r → p < r → q ≤ r) →
      (q : ℝ) - (p : ℝ) < (Real.log (p : ℝ)) ^ 2

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a200474.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p q
  by_cases hc : p % 2 = 0
  · exact @h1 p q hc
  · exact @h2 p q hc

end OMA.R_oeis_a200474_R1
