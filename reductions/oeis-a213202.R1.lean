import OMAStatements.S_oeis_a213202

-- Reduction oeis-a213202.R1 of A213202: Number of ways to write n = p + sum{k=1..m}(-1)^(m-k)*pk, where p is a Sophie Germain prime and p_k is the k-th prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a213202_R1
open OMA.S_oeis_a213202

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 2 < n → 0 < a n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 2 < n → 0 < a n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a213202.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a213202_R1
