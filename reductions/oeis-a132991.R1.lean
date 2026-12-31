import OMAStatements.S_oeis_a132991

-- Reduction oeis-a132991.R1 of A132991: Retrograde trajectory of 11 under map n -> A132988(n).
-- Credit: @adavidzh

namespace OMA.R_oeis_a132991_R1
open OMA.S_oeis_a132991

/-- First half. -/
def H1 : Prop :=
  ¬ ∃ (p : ℕ), p % 2 = 0 ∧ 0 < p ∧ ∀ n : ℕ, a (n + p) = a n

/-- Second half. -/
def H2 : Prop :=
  ¬ ∃ (p : ℕ), p % 2 ≠ 0 ∧ 0 < p ∧ ∀ n : ℕ, a (n + p) = a n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a132991.main := by
  intro h1 h2 h
  dsimp only [H1, H2] at h1 h2
  rcases h with ⟨p, hrest⟩
  by_cases hc : p % 2 = 0
  · exact h1 ⟨p, hc, hrest⟩
  · exact h2 ⟨p, hc, hrest⟩

end OMA.R_oeis_a132991_R1
