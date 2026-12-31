import OMAStatements.S_oeis_a304689

-- Reduction oeis-a304689.R1 of A304689: Number of nonnegative integers k such that n - F(k)*F(k+1) is positive and squarefree, where F(k) denotes the k-th Fibonacci numbe
-- Credit: @adavidzh

namespace OMA.R_oeis_a304689_R1
open OMA.S_oeis_a304689

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 0 < n →
    0 < a n ∧ (a n = 1 → n ∈ ({1, 10, 90, 66690, 67452, 22756020} : Finset ℕ))

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 0 < n →
    0 < a n ∧ (a n = 1 → n ∈ ({1, 10, 90, 66690, 67452, 22756020} : Finset ℕ))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a304689.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a304689_R1
