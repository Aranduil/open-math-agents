import OMAStatements.S_oeis_a222532

-- Reduction oeis-a222532.R1 of A222532: a(1)=2; for n >= 1, a(n+1) is the least prime pm such that a(n)=pm-p{m-1}+...+(-1)^{m-k}pk for some 0<k<m.
-- Credit: @adavidzh

namespace OMA.R_oeis_a222532_R1
open OMA.S_oeis_a222532

/-- First half. -/
def H1 : Prop :=
  ∀ (p : ℕ), p % 2 = 0 → p.Prime → ∃ n n' : ℕ, (step^[n] 2).Prime ∧ step^[n] 2 = step^[n'] p

/-- Second half. -/
def H2 : Prop :=
  ∀ (p : ℕ), p % 2 ≠ 0 → p.Prime → ∃ n n' : ℕ, (step^[n] 2).Prime ∧ step^[n] 2 = step^[n'] p

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a222532.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p
  by_cases hc : p % 2 = 0
  · exact @h1 p hc
  · exact @h2 p hc

end OMA.R_oeis_a222532_R1
