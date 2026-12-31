import OMAStatements.S_oeis_a090521

-- Reduction oeis-a090521.R1 of A090521: Least k such that floor(n!/k) is prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a090521_R1
open OMA.S_oeis_a090521

/-- First half. -/
def H1 : Prop :=
  ∃ (k : ℕ), k % 2 = 0 ∧ ∀ n : ℕ, k < n → Nat.Prime (a n)

/-- Second half. -/
def H2 : Prop :=
  ∃ (k : ℕ), k % 2 ≠ 0 ∧ ∀ n : ℕ, k < n → Nat.Prime (a n)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a090521.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨k, _hc, hrest⟩
  exact ⟨k, hrest⟩

end OMA.R_oeis_a090521_R1
