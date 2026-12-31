import OMAStatements.S_oeis_a377224_c2

-- Reduction oeis-a377224-c2.R1 of A377224: Number of ways to write n as x*(5*x+1) + y*(5*y+1)/2 + z*(5*z+1)/2, where x,y,z are integers with y*(5*y+1) <= z*(5*z+1).
-- Credit: @adavidzh

namespace OMA.R_oeis_a377224_c2_R1
open OMA.S_oeis_a377224_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → ((∃ t, Represents n t) ↔ n ≠ 1) ∧
      ((∃! t, Represents n t) →
        n ∈ ({0, 2, 3, 5, 7, 14, 16, 19, 37, 43, 58, 61, 79} : Finset ℕ))

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → ((∃ t, Represents n t) ↔ n ≠ 1) ∧
      ((∃! t, Represents n t) →
        n ∈ ({0, 2, 3, 5, 7, 14, 16, 19, 37, 43, 58, 61, 79} : Finset ℕ))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a377224_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a377224_c2_R1
