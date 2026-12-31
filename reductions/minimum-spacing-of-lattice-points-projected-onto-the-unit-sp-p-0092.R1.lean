import OMAStatements.S_minimum_spacing_of_lattice_points_projected_onto_the_unit_sp_p_0092

-- Reduction minimum-spacing-of-lattice-points-projected-onto-the-unit-sp-p-0092.R1 of Minimum spacing of lattice points projected onto the unit sphere
-- Credit: @adavidzh

namespace OMA.R_minimum_spacing_of_lattice_points_projected_onto_the_unit_sp_p_0092_R1
open OMA.S_minimum_spacing_of_lattice_points_projected_onto_the_unit_sp_p_0092

/-- First half. -/
def H1 : Prop :=
  ∀ (ε : ℝ), ε < 0 → 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < n →
    n % 8 ≠ 0 → n % 8 ≠ 4 → n % 8 ≠ 7 →
      ((E n).ncard : ℝ) ^ (-1 - ε) ≤ m n ∧ m n ≤ ((E n).ncard : ℝ) ^ (-1 + ε)

/-- Second half. -/
def H2 : Prop :=
  ∀ (ε : ℝ), ¬ (ε < 0) → 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < n →
    n % 8 ≠ 0 → n % 8 ≠ 4 → n % 8 ≠ 7 →
      ((E n).ncard : ℝ) ^ (-1 - ε) ≤ m n ∧ m n ≤ ((E n).ncard : ℝ) ^ (-1 + ε)

theorem main : H1 → H2 →
    type_of% @OMA.S_minimum_spacing_of_lattice_points_projected_onto_the_unit_sp_p_0092.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ε
  by_cases hc : ε < 0
  · exact @h1 ε hc
  · exact @h2 ε hc

end OMA.R_minimum_spacing_of_lattice_points_projected_onto_the_unit_sp_p_0092_R1
