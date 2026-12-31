import OMAStatements.S_oeis_a306427

-- Reduction oeis-a306427.R1 of A306427: Least integer m such that there are exactly n quadruples of distinct divisors (di, dj, dk, dl) among the divisors of m having the 
-- Credit: @adavidzh

namespace OMA.R_oeis_a306427_R1
open OMA.S_oeis_a306427

/-- First half. -/
def H1 : Prop :=
  ∀ (q : ℕ), q % 2 = 0 → 1 < q → Set.Infinite {m : ℕ | IsTerm m ∧ IsTerm (q * m)}

/-- Second half. -/
def H2 : Prop :=
  ∀ (q : ℕ), q % 2 ≠ 0 → 1 < q → Set.Infinite {m : ℕ | IsTerm m ∧ IsTerm (q * m)}

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a306427.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro q
  by_cases hc : q % 2 = 0
  · exact @h1 q hc
  · exact @h2 q hc

end OMA.R_oeis_a306427_R1
