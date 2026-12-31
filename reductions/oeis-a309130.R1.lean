import OMAStatements.S_oeis_a309130

-- Reduction oeis-a309130.R1 of A309130: Smallest prime factor of A077586(n).
-- Credit: @adavidzh

namespace OMA.R_oeis_a309130_R1
open OMA.S_oeis_a309130

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 5 ≤ n → ¬ (A077586 n).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 5 ≤ n → ¬ (A077586 n).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a309130.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a309130_R1
