import OMAStatements.S_oeis_a261382

-- Reduction oeis-a261382.R1 of A261382: Least positive integer k such that (k-1)^2+(k*n)^2, k^2+(k*n-1)^2, (k+1)^2+(k*n)^2 and k^2+(k*n+1)^2 are all prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a261382_R1
open OMA.S_oeis_a261382

/-- First half. -/
def H1 : Prop :=
  ∀ (r : ℚ), Nonempty (ℚ) → 0 < r → ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ r = (m : ℚ) / n ∧
    ((m - 1) ^ 2 + n ^ 2).Prime ∧ (m ^ 2 + (n - 1) ^ 2).Prime ∧ ((m + 1) ^ 2 + n ^ 2).Prime ∧
    (m ^ 2 + (n + 1) ^ 2).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (r : ℚ), ¬ Nonempty (ℚ) → 0 < r → ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ r = (m : ℚ) / n ∧
    ((m - 1) ^ 2 + n ^ 2).Prime ∧ (m ^ 2 + (n - 1) ^ 2).Prime ∧ ((m + 1) ^ 2 + n ^ 2).Prime ∧
    (m ^ 2 + (n + 1) ^ 2).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a261382.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro r
  by_cases hc : Nonempty (ℚ)
  · exact @h1 r hc
  · exact @h2 r hc

end OMA.R_oeis_a261382_R1
