import OMAStatements.S_oeis_a222580

-- Reduction oeis-a222580.R1 of A222580: Number of ways to write n=pm-p{m-1}+...+(-1)^{m-k}pk with k<m and pm<=3n, and pm+1 and pk-1 both practical, where p_j denotes the 
-- Credit: @adavidzh

namespace OMA.R_oeis_a222580_R1
open OMA.S_oeis_a222580
open Classical in

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → 0 < a n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → 0 < a n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a222580.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a222580_R1
