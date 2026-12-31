import OMAStatements.S_oeis_a242753

-- Reduction oeis-a242753.R1 of A242753: Number of ordered ways to write n = k + m with 0 < k <= m such that the inverse of k mod prime(k) among 1, ..., prime(k) - 1 is pr
-- Credit: @adavidzh

namespace OMA.R_oeis_a242753_R1
open OMA.S_oeis_a242753

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 3 < n → 0 < a n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 3 < n → 0 < a n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a242753.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a242753_R1
