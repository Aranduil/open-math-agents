import OMAStatements.S_mo_52628

-- Reduction mo-52628.R1 of Representations with small dual
-- Credit: @adavidzh

namespace OMA.R_mo_52628_R1
open OMA.S_mo_52628
open Module

/-- First half. -/
def H1 : Prop :=
  ∃ (c : ℝ), c ≤ 1 ∧ ∀ N : ℕ, GoodExample c N

/-- Second half. -/
def H2 : Prop :=
  ∃ (c : ℝ), ¬ c ≤ 1 ∧ ∀ N : ℕ, GoodExample c N

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_52628.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨c, _hc, hrest⟩
  exact ⟨c, hrest⟩

end OMA.R_mo_52628_R1
