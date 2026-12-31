import OMAStatements.S_oeis_a240167

-- Reduction oeis-a240167.R1 of A240167: Lesser of the first cousin prime pair with n digits.
-- Credit: @adavidzh

namespace OMA.R_oeis_a240167_R1
open OMA.S_oeis_a240167

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → ∃ p : ℕ, IsCousinPairWithDigits n p

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → ∃ p : ℕ, IsCousinPairWithDigits n p

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a240167.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a240167_R1
