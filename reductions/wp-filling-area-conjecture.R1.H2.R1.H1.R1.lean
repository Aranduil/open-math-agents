import OMAReductions.R_wp_filling_area_conjecture_R1_H2_R1

/-!
Bisect H1 at N = 150.
-/

namespace OMA.R_wp_filling_area_conjecture_R1_H2_R1_H1_R1

open MeasureTheory Set OMA.S_wp_filling_area_conjecture
open scoped ContDiff ENNReal

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 150 → ∀ (M : Set (EuclideanSpace ℝ (Fin N))),
    2 ≤ N → M.Nonempty → boundary M ⊆ M → 0 < μH[1] (boundary M) →
    (∀ x ∈ boundary M, ∀ y ∈ boundary M,
      edist x y ≤ intrinsicDist M x y ∧ intrinsicDist M x y ≤ intrinsicDist (boundary M) x y) →
    IsCompact M → IsSurfaceWithBoundary M → IsOrientable M →
    IsConnected (boundary M) → IsIsometricFilling M →
    ¬ Nonempty (M ≃ₜ Metric.closedBall (0 : Plane) 1) →
    (μH[1] (boundary M)) ^ 2 ≤
      ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (Real.pi / 4) * μH[2] M)

def H2 : Prop :=
  ∀ N : ℕ, 150 < N → N ≤ 300 → ∀ (M : Set (EuclideanSpace ℝ (Fin N))),
    2 ≤ N → M.Nonempty → boundary M ⊆ M → 0 < μH[1] (boundary M) →
    (∀ x ∈ boundary M, ∀ y ∈ boundary M,
      edist x y ≤ intrinsicDist M x y ∧ intrinsicDist M x y ≤ intrinsicDist (boundary M) x y) →
    IsCompact M → IsSurfaceWithBoundary M → IsOrientable M →
    IsConnected (boundary M) → IsIsometricFilling M →
    ¬ Nonempty (M ≃ₜ Metric.closedBall (0 : Plane) 1) →
    (μH[1] (boundary M)) ^ 2 ≤
      ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (Real.pi / 4) * μH[2] M)

theorem main : H1 → H2 → OMA.R_wp_filling_area_conjecture_R1_H2_R1.H1 := by
  intro h1 h2 N hhi
  by_cases h : N ≤ 150
  · exact h1 N h
  · exact h2 N (Nat.lt_of_not_ge h) hhi

end OMA.R_wp_filling_area_conjecture_R1_H2_R1_H1_R1
