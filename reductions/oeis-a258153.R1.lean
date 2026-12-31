import OMAStatements.S_oeis_a258153

-- Reduction oeis-a258153.R1 of A258153: Numbers of the form p^2 + q with p, q and 2*p + 3 all prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a258153_R1
open OMA.S_oeis_a258153

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 0 < n →
      ∃ r p q : ℕ,
        r < 6 ∧
        Nat.Prime p ∧
        Nat.Prime q ∧
        Nat.Prime (2 * p + 3) ∧
        n + r = p ^ 2 + q

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 0 < n →
      ∃ r p q : ℕ,
        r < 6 ∧
        Nat.Prime p ∧
        Nat.Prime q ∧
        Nat.Prime (2 * p + 3) ∧
        n + r = p ^ 2 + q

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a258153.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a258153_R1
