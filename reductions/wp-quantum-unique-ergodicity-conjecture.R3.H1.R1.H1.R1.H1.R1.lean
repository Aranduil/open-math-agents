import OMAReductions.R_wp_quantum_unique_ergodicity_conjecture_R3_H1_R1_H1_R1

/-!
Bisect H1 at d = 150.
-/

namespace OMA.R_wp_quantum_unique_ergodicity_conjecture_R3_H1_R1_H1_R1_H1_R1

open Manifold MeasureTheory OMA.S_wp_quantum_unique_ergodicity_conjecture
open scoped ContDiff Manifold

def H1 : Prop :=
  ∀ d e : ℕ, d ≤ 150 → ∀ (M : Type)
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M] [MeasurableSpace M] [BorelSpace M]
    (embed : M → Ambient e),
    IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed →
    ∀ μ : Measure M, IsFiniteMeasure μ → IsInducedVolume (d := d) embed μ →
    ∀ a : M → ℝ, ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ a →
    ∀ η : ℝ, 0 < η →
    ∃ (N : ℕ) (b : ℝ) (c : Fin N → ℝ) (ψ : Fin N → M → ℝ) (lam : Fin N → ℝ),
      (∀ j, 0 < lam j) ∧
      (∀ j, IsLaplaceEigenfunction (d := d) embed (ψ j) (lam j)) ∧
      (∫ y, |a y - (b + ∑ j, c j * ψ j y)| ∂μ) < η

def H2 : Prop :=
  ∀ d e : ℕ, 150 < d → d ≤ 300 → ∀ (M : Type)
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M] [MeasurableSpace M] [BorelSpace M]
    (embed : M → Ambient e),
    IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed →
    ∀ μ : Measure M, IsFiniteMeasure μ → IsInducedVolume (d := d) embed μ →
    ∀ a : M → ℝ, ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ a →
    ∀ η : ℝ, 0 < η →
    ∃ (N : ℕ) (b : ℝ) (c : Fin N → ℝ) (ψ : Fin N → M → ℝ) (lam : Fin N → ℝ),
      (∀ j, 0 < lam j) ∧
      (∀ j, IsLaplaceEigenfunction (d := d) embed (ψ j) (lam j)) ∧
      (∫ y, |a y - (b + ∑ j, c j * ψ j y)| ∂μ) < η

theorem main : H1 → H2 → OMA.R_wp_quantum_unique_ergodicity_conjecture_R3_H1_R1_H1_R1.H1 := by
  intro h1 h2 d e hhi
  by_cases h : d ≤ 150
  · exact h1 d e h
  · exact h2 d e (Nat.lt_of_not_ge h) hhi

end OMA.R_wp_quantum_unique_ergodicity_conjecture_R3_H1_R1_H1_R1_H1_R1
