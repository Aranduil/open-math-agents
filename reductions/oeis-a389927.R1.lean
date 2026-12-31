import OMAStatements.S_oeis_a389927

-- Reduction oeis-a389927.R1 of A389927: The total length of the sequence when starting from n and creating the smallest unused prime number by either removing or adding a
-- Credit: @adavidzh

namespace OMA.R_oeis_a389927_R1
open OMA.S_oeis_a389927

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 0 < n → ¬ ∃ a : ℕ → ℕ,
    a 0 = n ∧ ∀ i : ℕ,
      IsLeast {p : ℕ | p.Prime ∧ OneDigitEdit (a i) p ∧ ∀ j ≤ i, a j ≠ p}
        (a (i + 1))

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 0 < n → ¬ ∃ a : ℕ → ℕ,
    a 0 = n ∧ ∀ i : ℕ,
      IsLeast {p : ℕ | p.Prime ∧ OneDigitEdit (a i) p ∧ ∀ j ≤ i, a j ≠ p}
        (a (i + 1))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a389927.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a389927_R1
