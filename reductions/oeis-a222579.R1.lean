import OMAStatements.S_oeis_a222579

-- Reduction oeis-a222579.R1 of A222579: Least prime pm with pm+1 practical such that n=pm -p{m-1}+...+(-1)^{m-k}pk for some 0<k<m with pk-1 practical.
-- Credit: @adavidzh

namespace OMA.R_oeis_a222579_R1
open OMA.S_oeis_a222579

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 0 < n → ∃ k m : ℕ, 0 < k ∧ k < m ∧ IsPractical (p m + 1) ∧
      IsPractical (p k - 1) ∧ altSum k m = (n : ℤ) ∧ p m ≤ 3 * n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 0 < n → ∃ k m : ℕ, 0 < k ∧ k < m ∧ IsPractical (p m + 1) ∧
      IsPractical (p k - 1) ∧ altSum k m = (n : ℤ) ∧ p m ≤ 3 * n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a222579.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a222579_R1
