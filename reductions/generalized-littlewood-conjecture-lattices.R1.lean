import OMAStatements.S_generalized_littlewood_conjecture_lattices

-- Reduction generalized-littlewood-conjecture-lattices.R1 of Generalized Littlewood conjecture for lattices
-- Credit: @adavidzh

namespace OMA.R_generalized_littlewood_conjecture_lattices_R1
open OMA.S_generalized_littlewood_conjecture_lattices

/-- First half. -/
def H1 : Prop :=
  ∀ (d : ℕ), d % 2 = 0 → 2 ≤ d → ∀ (g : Matrix.SpecialLinearGroup (Fin d) ℝ) (v : Fin d → ℝ),
    ⨅ n : {n : ℤ // n ≠ 0}, |(n.1 : ℝ) * gridN (gridOf g ((n.1 : ℝ) • v))| = 0

/-- Second half. -/
def H2 : Prop :=
  ∀ (d : ℕ), d % 2 ≠ 0 → 2 ≤ d → ∀ (g : Matrix.SpecialLinearGroup (Fin d) ℝ) (v : Fin d → ℝ),
    ⨅ n : {n : ℤ // n ≠ 0}, |(n.1 : ℝ) * gridN (gridOf g ((n.1 : ℝ) • v))| = 0

theorem main : H1 → H2 →
    type_of% @OMA.S_generalized_littlewood_conjecture_lattices.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d
  by_cases hc : d % 2 = 0
  · exact @h1 d hc
  · exact @h2 d hc

end OMA.R_generalized_littlewood_conjecture_lattices_R1
