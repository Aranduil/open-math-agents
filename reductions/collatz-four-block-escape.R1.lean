import OMAStatements.S_collatz_four_block_escape

-- Reduction collatz-four-block-escape.R1 of Four-block escape for the shortcut Collatz map
-- Credit: @adavidzh

namespace OMA.R_collatz_four_block_escape_R1
open OMA.S_collatz_four_block_escape

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 0 < n → ∃ j : ℕ, (T^[5 * j] n) % 32 ∉ ({7, 9, 15, 27} : Finset ℕ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 0 < n → ∃ j : ℕ, (T^[5 * j] n) % 32 ∉ ({7, 9, 15, 27} : Finset ℕ)

theorem main : H1 → H2 →
    type_of% @OMA.S_collatz_four_block_escape.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_collatz_four_block_escape_R1
