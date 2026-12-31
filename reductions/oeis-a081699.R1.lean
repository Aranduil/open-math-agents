import OMAStatements.S_oeis_a081699

-- Reduction oeis-a081699.R1 of A081699: k-tuple abundance record-holders.
-- Credit: @adavidzh

namespace OMA.R_oeis_a081699_R1
open OMA.S_oeis_a081699

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → (∃ k : ℕ, s^[k] n = 0) ∨
      (∃ k p : ℕ, 0 < p ∧ ∀ m : ℕ, k ≤ m → s^[m + p] n = s^[m] n)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → (∃ k : ℕ, s^[k] n = 0) ∨
      (∃ k p : ℕ, 0 < p ∧ ∀ m : ℕ, k ≤ m → s^[m + p] n = s^[m] n)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a081699.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a081699_R1
