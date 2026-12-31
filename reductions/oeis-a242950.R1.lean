import OMAStatements.S_oeis_a242950

-- Reduction oeis-a242950.R1 of A242950: Number of ordered ways to write n = k + m with k > 1 and m > 1 such that the least nonnegative residue of prime(k) modulo k is a s
-- Credit: @adavidzh

namespace OMA.R_oeis_a242950_R1
open OMA.S_oeis_a242950

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 7 < n → 0 < a n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 7 < n → 0 < a n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a242950.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a242950_R1
