import OMAStatements.S_oeis_a093492

-- Reduction oeis-a093492.R1 of A093492: Define the divisor symmetry of a number n to be k if n-r and n+r have the same number of divisors for r = 1 to k but not for k+1. 
-- Credit: @adavidzh

namespace OMA.R_oeis_a093492_R1
open OMA.S_oeis_a093492

/-- First half. -/
def H1 : Prop :=
  ∀ (bound : ℕ), bound % 2 = 0 → ∃ n k : ℕ, bound < k ∧ HasDivisorSymmetry n k

/-- Second half. -/
def H2 : Prop :=
  ∀ (bound : ℕ), bound % 2 ≠ 0 → ∃ n k : ℕ, bound < k ∧ HasDivisorSymmetry n k

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a093492.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro bound
  by_cases hc : bound % 2 = 0
  · exact @h1 bound hc
  · exact @h2 bound hc

end OMA.R_oeis_a093492_R1
