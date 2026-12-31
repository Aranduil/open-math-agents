import OMAStatements.S_oeis_a235703

-- Reduction oeis-a235703.R1 of A235703: Number of ordered ways to write n = p + q with p a term of A234695 and q a term of A235592.
-- Credit: @adavidzh

namespace OMA.R_oeis_a235703_R1
open OMA.S_oeis_a235703

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 0 < n → ((3 < n → 0 < a n) ∧ (a n = 1 →
      n ∈ ({4, 30, 83} : Finset ℕ)))

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 0 < n → ((3 < n → 0 < a n) ∧ (a n = 1 →
      n ∈ ({4, 30, 83} : Finset ℕ)))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a235703.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a235703_R1
