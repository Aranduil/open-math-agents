import OMAStatements.S_oeis_a316971

-- Reduction oeis-a316971.R1 of A316971: Prime numbers of the form p1^3 + p2^2 + p3, with p1, p2 and p3 also prime and all different.
-- Credit: @adavidzh

namespace OMA.R_oeis_a316971_R1
open OMA.S_oeis_a316971

/-- First half. -/
def H1 : Prop :=
  ∀ (q : ℕ), q % 2 = 0 → isP q →
    (¬ inSeq q ↔ q ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 61, 67, 73,
      79, 97, 101, 103, 109, 127, 139, 199, 229, 463} : Finset ℕ))

/-- Second half. -/
def H2 : Prop :=
  ∀ (q : ℕ), q % 2 ≠ 0 → isP q →
    (¬ inSeq q ↔ q ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 61, 67, 73,
      79, 97, 101, 103, 109, 127, 139, 199, 229, 463} : Finset ℕ))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a316971.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro q
  by_cases hc : q % 2 = 0
  · exact @h1 q hc
  · exact @h2 q hc

end OMA.R_oeis_a316971_R1
