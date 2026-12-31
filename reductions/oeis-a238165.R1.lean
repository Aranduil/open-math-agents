import OMAStatements.S_oeis_a238165

-- Reduction oeis-a238165.R1 of A238165: Number of pairs {j, k} with 0 < j < k <= n such that pi(j*n) divides pi(k*n), where pi(.) is given by A000720.
-- Credit: @adavidzh

namespace OMA.R_oeis_a238165_R1
open OMA.S_oeis_a238165

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 < n → 0 < a n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 < n → 0 < a n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a238165.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a238165_R1
