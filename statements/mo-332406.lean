import Mathlib

/-!
# Describing hull of vertex intersections of two convex bounded polytopes?

Source: https://mathoverflow.net/questions/332406
Credit: @marcusbuffett

Under vertex-list input and explicit half-space output, there is an
exponential output-size obstruction. In dimension n there are nested
polytopes with 2n generating points each and common vertices whose convex
hull requires at least 2ⁿ half-spaces.
-/

open Set

namespace OMA.S_mo_332406

abbrev Space (n : ℕ) := Fin n → ℝ

theorem main : ∀ n : ℕ, 2 ≤ n →
    ∃ v₁ v₂ : Fin n × Bool → Space n,
      let P₁ := convexHull ℝ (Set.range v₁)
      let P₂ := convexHull ℝ (Set.range v₂)
      let E := P₂.extremePoints ℝ ∩ P₁.extremePoints ℝ
      P₂ ⊆ P₁ ∧ E.Nonempty ∧
        ∀ (k : ℕ) (a : Fin k → Space n →ₗ[ℝ] ℝ) (b : Fin k → ℝ),
          convexHull ℝ E = {x | ∀ j, a j x ≤ b j} → 2 ^ n ≤ k := by
  sorry

end OMA.S_mo_332406
