import OMAStatements.S_oeis_a107360_c2

-- Reduction oeis-a107360-c2.R1 of A107360: Numbers p (necessarily prime) such that 2^p - 1 is a Mersenne prime and (2^p+1)/3 is a Wagstaff prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a107360_c2_R1
open OMA.S_oeis_a107360_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (p : ℕ), p % 2 = 0 → (2 ^ p - 1).Prime → ((2 ^ p + 1) / 3).Prime →
    p ∈ ({3, 5, 7, 13, 17, 19, 31, 61, 127} : Finset ℕ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (p : ℕ), p % 2 ≠ 0 → (2 ^ p - 1).Prime → ((2 ^ p + 1) / 3).Prime →
    p ∈ ({3, 5, 7, 13, 17, 19, 31, 61, 127} : Finset ℕ)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a107360_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p
  by_cases hc : p % 2 = 0
  · exact @h1 p hc
  · exact @h2 p hc

end OMA.R_oeis_a107360_c2_R1
