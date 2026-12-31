import OMAStatements.S_oeis_a341515

-- Reduction oeis-a341515.R1 of A341515: The Collatz or 3x+1 map (A006370) conjugated by unary-binary-encoding (A156552).
-- Credit: @adavidzh

namespace OMA.R_oeis_a341515_R1
open OMA.S_oeis_a341515

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 2 ≤ n → ∃ k : ℕ, (a^[k]) n ∈ ({2, 3, 5} : Finset ℕ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 2 ≤ n → ∃ k : ℕ, (a^[k]) n ∈ ({2, 3, 5} : Finset ℕ)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a341515.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a341515_R1
