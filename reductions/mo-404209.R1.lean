import OMAStatements.S_mo_404209

-- Reduction mo-404209.R1 of Is there an even number $a$ such that $a^{2^{n}}+1$ is prime for infinitely many $n$?
-- Credit: @adavidzh

namespace OMA.R_mo_404209_R1
open OMA.S_mo_404209

/-- First half. -/
def H1 : Prop :=
  ∃ (a : ℕ), a % 2 = 0 ∧ 0 < a ∧ Even a ∧ {n : ℕ | (a ^ 2 ^ n + 1).Prime}.Infinite

/-- Second half. -/
def H2 : Prop :=
  ∃ (a : ℕ), a % 2 ≠ 0 ∧ 0 < a ∧ Even a ∧ {n : ℕ | (a ^ 2 ^ n + 1).Prime}.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_404209.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨a, _hc, hrest⟩
  exact ⟨a, hrest⟩

end OMA.R_mo_404209_R1
