import OMAStatements.S_raphael_schneps_lkv_graded_dimensions_conjecture

-- Reduction raphael-schneps-lkv-graded-dimensions-conjecture.R1 of Raphael–Schneps Conjecture on Graded Dimensions of the Linearized Kashiwara–Vergne Lie Algebra
-- Credit: @adavidzh

namespace OMA.R_raphael_schneps_lkv_graded_dimensions_conjecture_R1
open OMA.S_raphael_schneps_lkv_graded_dimensions_conjecture

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 2 ≤ n →
    Module.finrank ℚ (lkv n) = Module.finrank ℚ (lds n) ∧
    Module.finrank ℚ (lds n) = Module.finrank ℚ (grGrt n)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 2 ≤ n →
    Module.finrank ℚ (lkv n) = Module.finrank ℚ (lds n) ∧
    Module.finrank ℚ (lds n) = Module.finrank ℚ (grGrt n)

theorem main : H1 → H2 →
    type_of% @OMA.S_raphael_schneps_lkv_graded_dimensions_conjecture.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_raphael_schneps_lkv_graded_dimensions_conjecture_R1
