import OMAStatements.S_oeis_a261583

-- Reduction oeis-a261583.R1 of A261583: Least positive integer k such that prime(prime(prime(k)))+ prime(prime(prime(k*n))) = 2*prime(prime(p)) for some prime p.
-- Credit: @adavidzh

namespace OMA.R_oeis_a261583_R1
open OMA.S_oeis_a261583

/-- First half. -/
def H1 : Prop :=
  ∀ (r : ℚ), Nonempty (ℚ) → 0 < r → ∃ m n : ℕ, Good m n ∧ r = (m : ℚ) / n

/-- Second half. -/
def H2 : Prop :=
  ∀ (r : ℚ), ¬ Nonempty (ℚ) → 0 < r → ∃ m n : ℕ, Good m n ∧ r = (m : ℚ) / n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a261583.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro r
  by_cases hc : Nonempty (ℚ)
  · exact @h1 r hc
  · exact @h2 r hc

end OMA.R_oeis_a261583_R1
