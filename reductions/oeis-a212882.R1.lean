import OMAStatements.S_oeis_a212882

-- Reduction oeis-a212882.R1 of A212882: Carmichael numbers of the form k*(2*k - 1)*(p*k - p + 1)*(2*p*k - 2*p + 1), where p is odd, p from 3 to 23.
-- Credit: @adavidzh

namespace OMA.R_oeis_a212882_R1
open OMA.S_oeis_a212882

/-- First half. -/
def H1 : Prop :=
  ∀ (p : ℕ), p % 2 = 0 → Odd p → 3 ≤ p →
    Set.Infinite {n : ℕ | IsCarmichael n ∧ ∃ k : ℕ, 1 ≤ k ∧
      n = k * (2 * k - 1) * (p * k - p + 1) * (2 * p * k - 2 * p + 1)}

/-- Second half. -/
def H2 : Prop :=
  ∀ (p : ℕ), p % 2 ≠ 0 → Odd p → 3 ≤ p →
    Set.Infinite {n : ℕ | IsCarmichael n ∧ ∃ k : ℕ, 1 ≤ k ∧
      n = k * (2 * k - 1) * (p * k - p + 1) * (2 * p * k - 2 * p + 1)}

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a212882.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p
  by_cases hc : p % 2 = 0
  · exact @h1 p hc
  · exact @h2 p hc

end OMA.R_oeis_a212882_R1
