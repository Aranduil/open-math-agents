import OMAStatements.S_mo_283228

-- Reduction mo-283228.R1 of Obstructions for existence of a fiber wise covering space structure( A bundle of covering spaces)
-- Credit: @adavidzh

namespace OMA.R_mo_283228_R1
open OMA.S_mo_283228

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n →
    (∃ φ : TS n → Metric.sphere (0 : E n) 1 × Torus n, IsFiberwiseCovering φ) →
    n = 1 ∨ n = 3 ∨ n = 7

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n →
    (∃ φ : TS n → Metric.sphere (0 : E n) 1 × Torus n, IsFiberwiseCovering φ) →
    n = 1 ∨ n = 3 ∨ n = 7

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_283228.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_mo_283228_R1
