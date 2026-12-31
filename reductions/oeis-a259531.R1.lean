import OMAStatements.S_oeis_a259531

-- Reduction oeis-a259531.R1 of A259531: Least positive integer k such that p(k)^2 + p(k*n)^2 is prime, where p(.) is the partition function given by A000041, or 0 if no s
-- Credit: @adavidzh

namespace OMA.R_oeis_a259531_R1
open OMA.S_oeis_a259531

/-- First half. -/
def H1 : Prop :=
  ∀ (r : ℚ), Nonempty (ℚ) → 0 < r → ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ r = (m : ℚ) / n ∧
    (partitionCount m ^ 2 + partitionCount n ^ 2).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (r : ℚ), ¬ Nonempty (ℚ) → 0 < r → ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ r = (m : ℚ) / n ∧
    (partitionCount m ^ 2 + partitionCount n ^ 2).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a259531.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro r
  by_cases hc : Nonempty (ℚ)
  · exact @h1 r hc
  · exact @h2 r hc

end OMA.R_oeis_a259531_R1
