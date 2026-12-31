import OMAStatements.S_oeis_a349756

-- Reduction oeis-a349756.R1 of A349756: Numbers k such that the odd part of sigma(k) is equal to gcd(sigma(k), A003961(k)), where A003961 is fully multiplicative with a(p
-- Credit: @adavidzh

namespace OMA.R_oeis_a349756_R1
open OMA.S_oeis_a349756

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → InSeq k → IsSquare k → k = 1

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → InSeq k → IsSquare k → k = 1

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a349756.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_oeis_a349756_R1
