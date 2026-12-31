import OMAStatements.S_oeis_a337046

-- Reduction oeis-a337046.R1 of A337046: Integers n such that n! = x^2 + y^3 + z^6 where x, y and z are nonnegative integers, is soluble.
-- Credit: @adavidzh

namespace OMA.R_oeis_a337046_R1
open OMA.S_oeis_a337046

/-- First half. -/
def H1 : Prop :=
  ∃ (t : ℕ), t % 2 = 0 ∧ ∀ n : ℕ, t ≤ n → IsTerm n

/-- Second half. -/
def H2 : Prop :=
  ∃ (t : ℕ), t % 2 ≠ 0 ∧ ∀ n : ℕ, t ≤ n → IsTerm n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a337046.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨t, _hc, hrest⟩
  exact ⟨t, hrest⟩

end OMA.R_oeis_a337046_R1
