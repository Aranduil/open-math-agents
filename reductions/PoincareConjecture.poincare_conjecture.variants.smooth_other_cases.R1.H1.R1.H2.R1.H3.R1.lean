import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H1_R1_H2_R1
import Mathlib

/-!
# Reduction of `PoincareConjecture.poincare_conjecture.variants.smooth_other_cases.R1.H1.R1.H2.R1.H3`

Eliminates arbitrary manifold carriers, topologies, and homeomorphisms by realizing
non-diffeomorphic smooth atlases directly on the standard topological sphere `𝕊^{2^j - 3}`,
splitting Hill-Hopkins-Ravenel stems `j ≥ 8` by exponent parity into `j = 2m` and `j = 2m + 1`.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H1_R1_H2_R1_H3_R1

open PoincareConjecture
open scoped Manifold ContDiff EuclideanGeometry ContinuousMap

/-- Even-exponent Hill-Hopkins-Ravenel stems (`j = 2m`, `m ≥ 4`, starting at `n = 253`):
realize two non-diffeomorphic smooth atlases directly on the standard topological sphere
`𝕊^{2^(2m) - 3}` without arbitrary manifold types or homeomorphisms. -/
def H1 : Prop :=
  ∀ m : ℕ, 4 ≤ m →
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 ^ (2 * m) - 3 + 1))) 1
    ∃ (c₀ c₁ : ChartedSpace (EuclideanSpace ℝ (Fin (2 ^ (2 * m) - 3))) S)
      (_ : letI := c₀; IsManifold (𝓡 (2 ^ (2 * m) - 3)) ∞ S)
      (_ : letI := c₁; IsManifold (𝓡 (2 ^ (2 * m) - 3)) ∞ S),
      IsEmpty (@Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ (𝓡 (2 ^ (2 * m) - 3)) (𝓡 (2 ^ (2 * m) - 3))
        S _ c₀ S _ c₁ ∞)

/-- Odd-exponent Hill-Hopkins-Ravenel stems (`j = 2m + 1`, `m ≥ 4`, starting at `n = 509`):
realize two non-diffeomorphic smooth atlases directly on the standard topological sphere
`𝕊^{2^(2m + 1) - 3}`. -/
def H2 : Prop :=
  ∀ m : ℕ, 4 ≤ m →
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 ^ (2 * m + 1) - 3 + 1))) 1
    ∃ (c₀ c₁ : ChartedSpace (EuclideanSpace ℝ (Fin (2 ^ (2 * m + 1) - 3))) S)
      (_ : letI := c₀; IsManifold (𝓡 (2 ^ (2 * m + 1) - 3)) ∞ S)
      (_ : letI := c₁; IsManifold (𝓡 (2 ^ (2 * m + 1) - 3)) ∞ S),
      IsEmpty (@Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _
        (𝓡 (2 ^ (2 * m + 1) - 3)) (𝓡 (2 ^ (2 * m + 1) - 3)) S _ c₀ S _ c₁ ∞)

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 j hj
  by_cases heven : j % 2 = 0
  · obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, 4 ≤ m ∧ j = 2 * m := ⟨j / 2, by omega, by omega⟩
    obtain ⟨c₀, c₁, s₀, s₁, hnd⟩ := h1 m hm
    exact ⟨_, _, inferInstance, inferInstance, c₀, c₁, s₀, s₁,
      ⟨Homeomorph.refl _⟩, ⟨Homeomorph.refl _⟩, hnd⟩
  · obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, 4 ≤ m ∧ j = 2 * m + 1 := ⟨j / 2, by omega, by omega⟩
    obtain ⟨c₀, c₁, s₀, s₁, hnd⟩ := h2 m hm
    exact ⟨_, _, inferInstance, inferInstance, c₀, c₁, s₀, s₁,
      ⟨Homeomorph.refl _⟩, ⟨Homeomorph.refl _⟩, hnd⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H1_R1_H2_R1_H3_R1
