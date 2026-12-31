import OMAStatements.S_oeis_a290491

-- Reduction oeis-a290491.R1 of A290491: Number of ways to write 12*n+1 as x^2 + 4*y^2 + 8*z^4, where x and y are positive integers and z is a nonnegative integer.
-- Credit: @adavidzh

namespace OMA.R_oeis_a290491_R1
open OMA.S_oeis_a290491

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 0 < n → (0 < a n ∧ (a n = 1 →
      n ∈ ({4, 10, 18, 28, 39, 49, 98, 142, 163, 184, 208, 320, 382, 408, 814, 910, 1414,
        2139, 2674, 3188, 3213, 4230, 6279, 25482} : Finset ℕ)))

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 0 < n → (0 < a n ∧ (a n = 1 →
      n ∈ ({4, 10, 18, 28, 39, 49, 98, 142, 163, 184, 208, 320, 382, 408, 814, 910, 1414,
        2139, 2674, 3188, 3213, 4230, 6279, 25482} : Finset ℕ)))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a290491.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a290491_R1
