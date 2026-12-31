import OMAStatements.S_oeis_a330920

-- Reduction oeis-a330920.R1 of A330920: Number of steps required to reach 1 for repeated applications of the Collatz-inspired function f(n) = 6*n+5-(n mod 5), or -1 if 1 
-- Credit: @adavidzh

namespace OMA.R_oeis_a330920_R1
open OMA.S_oeis_a330920

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → ∃ k : ℕ, f^[k] n = 1

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → ∃ k : ℕ, f^[k] n = 1

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a330920.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a330920_R1
