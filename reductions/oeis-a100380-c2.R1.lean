import OMAStatements.S_oeis_a100380_c2

-- Reduction oeis-a100380-c2.R1 of A100380: a(n) = least k such that prime(n) + A002110(k) is prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a100380_c2_R1
open OMA.S_oeis_a100380_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (q : ℕ), q % 2 = 0 → q.Prime → ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k)

/-- Second half. -/
def H2 : Prop :=
  ∀ (q : ℕ), q % 2 ≠ 0 → q.Prime → ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a100380_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro q
  by_cases hc : q % 2 = 0
  · exact @h1 q hc
  · exact @h2 q hc

end OMA.R_oeis_a100380_c2_R1
