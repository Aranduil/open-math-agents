import OMAStatements.S_snake_hunter_quadratic_growth

-- Reduction snake-hunter-quadratic-growth.R1 of Does the Snake and the Hunter have quadratic value on square grids?
-- Credit: @adavidzh

namespace OMA.R_snake_hunter_quadratic_growth_R1
open OMA.S_snake_hunter_quadratic_growth

/-- First half. -/
def H1 : Prop :=
  ∃ (c : ℝ), c ≤ 1 ∧ 0 < c ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
    ∃ k : ℕ, c * (n : ℝ) ^ 2 ≤ k ∧ ∃ a b : Fin n × Fin n, Adj a b ∧ Forces n k [a, b] false

/-- Second half. -/
def H2 : Prop :=
  ∃ (c : ℝ), ¬ c ≤ 1 ∧ 0 < c ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
    ∃ k : ℕ, c * (n : ℝ) ^ 2 ≤ k ∧ ∃ a b : Fin n × Fin n, Adj a b ∧ Forces n k [a, b] false

theorem main : H1 → H2 →
    type_of% @OMA.S_snake_hunter_quadratic_growth.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨c, _hc, hrest⟩
  exact ⟨c, hrest⟩

end OMA.R_snake_hunter_quadratic_growth_R1
