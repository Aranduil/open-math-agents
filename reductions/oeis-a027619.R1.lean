import OMAStatements.S_oeis_a027619

-- Reduction oeis-a027619.R1 of A027619: Numbers k such that Hofstadter Q-sequence Q(k) (A005185) satisfies Q(k) = k/2.
-- Credit: @adavidzh

namespace OMA.R_oeis_a027619_R1
open OMA.S_oeis_a027619

/-- First half. -/
def H1 : Prop :=
  ∃ (C : ℝ), C ≤ 1 ∧ ∀ n : ℕ, 1 ≤ n → (a n : ℝ) ≤ C * (n : ℝ) ^ 2

/-- Second half. -/
def H2 : Prop :=
  ∃ (C : ℝ), ¬ C ≤ 1 ∧ ∀ n : ℕ, 1 ≤ n → (a n : ℝ) ≤ C * (n : ℝ) ^ 2

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a027619.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨C, _hc, hrest⟩
  exact ⟨C, hrest⟩

end OMA.R_oeis_a027619_R1
