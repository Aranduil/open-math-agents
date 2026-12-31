import OMAStatements.S_oeis_a309392

-- Reduction oeis-a309392.R1 of A309392: Square array read by downward antidiagonals: A(n, k) is the k-th prime p such that p + 2*n is also prime, or 0 if that prime does 
-- Credit: @adavidzh

namespace OMA.R_oeis_a309392_R1
open OMA.S_oeis_a309392

/-- First half. -/
def H1 : Prop :=
  ∀ (e : ℤ), e < 0 → Even e →
    {p : ℕ | p.Prime ∧ ∃ q : ℕ, q.Prime ∧ (p : ℤ) + e = q}.Infinite

/-- Second half. -/
def H2 : Prop :=
  ∀ (e : ℤ), ¬ (e < 0) → Even e →
    {p : ℕ | p.Prime ∧ ∃ q : ℕ, q.Prime ∧ (p : ℤ) + e = q}.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a309392.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro e
  by_cases hc : e < 0
  · exact @h1 e hc
  · exact @h2 e hc

end OMA.R_oeis_a309392_R1
