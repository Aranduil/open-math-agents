import OMAStatements.S_oeis_a083518

-- Reduction oeis-a083518.R1 of A083518: Beginning with 3, a(i)*a(j) + 2 is prime for all i, j, i != j.
-- Credit: @adavidzh

namespace OMA.R_oeis_a083518_R1
open OMA.S_oeis_a083518

/-- First half. -/
def H1 : Prop :=
  ∃ (N : ℕ), N % 2 = 0 ∧ ∀ s : List ℕ, IsPrefix s → s.length ≤ N

/-- Second half. -/
def H2 : Prop :=
  ∃ (N : ℕ), N % 2 ≠ 0 ∧ ∀ s : List ℕ, IsPrefix s → s.length ≤ N

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a083518.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨N, _hc, hrest⟩
  exact ⟨N, hrest⟩

end OMA.R_oeis_a083518_R1
