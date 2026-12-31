import OMAStatements.S_hindman_computable_coloring_double_jump

-- Reduction hindman-computable-coloring-double-jump.R1 of Is there a computable coloring whose Hindman solutions all compute ∅''?
-- Credit: @adavidzh

namespace OMA.R_hindman_computable_coloring_double_jump_R1
open OMA.S_hindman_computable_coloring_double_jump
open Classical in

/-- First half. -/
def H1 : Prop :=
  ∃ (k : ℕ), k % 2 = 0 ∧ ∃ (c : ℕ → Fin k), Computable c ∧
      ∀ I : Set ℕ, IsSolution c I → ComputesDoubleJump I

/-- Second half. -/
def H2 : Prop :=
  ∃ (k : ℕ), k % 2 ≠ 0 ∧ ∃ (c : ℕ → Fin k), Computable c ∧
      ∀ I : Set ℕ, IsSolution c I → ComputesDoubleJump I

theorem main : H1 → H2 →
    type_of% @OMA.S_hindman_computable_coloring_double_jump.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨k, _hc, hrest⟩
  exact ⟨k, hrest⟩

end OMA.R_hindman_computable_coloring_double_jump_R1
