import OMAStatements.S_oeis_a270928_c2

-- Reduction oeis-a270928-c2.R1 of A270928: Number of ways to write n = x*(x-1)/2 + y*(y-1)/2 + z*(z-1)/2, where 0 < x <= y <= z, and one of x, y, z is prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a270928_c2_R1
open OMA.S_oeis_a270928_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → ((∃ t, Represents n t) ↔ n ≠ 225) ∧
      ((∃! t, Represents n t) →
        n ∈ ({1, 2, 4, 5, 6, 8, 11, 14, 15, 18, 20, 29, 36, 50, 53, 60, 62,
          96, 117, 119, 218, 411, 540, 645, 1125, 1590, 2346, 4068} : Finset ℕ))

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → ((∃ t, Represents n t) ↔ n ≠ 225) ∧
      ((∃! t, Represents n t) →
        n ∈ ({1, 2, 4, 5, 6, 8, 11, 14, 15, 18, 20, 29, 36, 50, 53, 60, 62,
          96, 117, 119, 218, 411, 540, 645, 1125, 1590, 2346, 4068} : Finset ℕ))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a270928_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a270928_c2_R1
