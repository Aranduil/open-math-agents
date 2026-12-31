import OMAReductions.R_Erdos103_erdos_103_R2_H3_R1_H2_R1

-- Reduction Erdos103.erdos_103.R2.H3.R1.H2.R1.H2.R1 of step Erdos103.erdos_103.R2.H3.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos103_erdos_103_R2_H3_R1_H2_R1_H2_R1

open Erdos103 EuclideanGeometry Finset Filter
open scoped Classical Topology
open OMA.R_Erdos103_erdos_103_R2_H3_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², IsMinimiser n A →
    (∀ B ∈ separatedSets (n + 1), Metric.diam (A : Set ℝ²) < Metric.diam (B : Set ℝ²)) →
    (∀ C : Finset ℝ², IsMinimiser n C →
      ∀ S : Finset ℝ², 2 ≤ S.card → S ⊆ C → (∃ y ∈ C, y ∉ S) →
      (∀ x ∈ S, ∀ y ∈ C, dist x y < Metric.diam (C : Set ℝ²)) →
      ∀ E : Finset (ℝ² × ℝ²),
        (∀ x ∈ C, ∀ y ∈ C, dist x y = 1 → x ∈ S ∨ y ∈ S →
          (x,y) ∈ E ∨ (y,x) ∈ E) → 2 * S.card < E.card) →
    (∀ C : Finset ℝ², IsMinimiser n C → ∀ x ∈ C,
      (∀ y ∈ C, dist x y < Metric.diam (C : Set ℝ²)) → (∀ v : ℝ², v ≠ 0 → ∃ y ∈ C, dist x y = 1 ∧ inner ℝ (x-y) v < 0)) →
    (m : ℕ∞) ≤ h n

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², IsMinimiser n A →
    (∀ B ∈ separatedSets (n + 1), Metric.diam (A : Set ℝ²) < Metric.diam (B : Set ℝ²)) →
    (∀ C : Finset ℝ², IsMinimiser n C →
      ∀ S : Finset ℝ², 2 ≤ S.card → S ⊆ C → (∃ y ∈ C, y ∉ S) →
      (∀ x ∈ S, ∀ y ∈ C, dist x y < Metric.diam (C : Set ℝ²)) →
      ∀ E : Finset (ℝ² × ℝ²),
        (∀ x ∈ C, ∀ y ∈ C, dist x y = 1 → x ∈ S ∨ y ∈ S →
          (x,y) ∈ E ∨ (y,x) ∈ E) → 2 * S.card < E.card) →
    (∀ C : Finset ℝ², IsMinimiser n C → ∀ x ∈ C,
      (∀ y ∈ C, dist x y < Metric.diam (C : Set ℝ²)) → (∀ v : ℝ², v ≠ 0 → ∃ y ∈ C, dist x y = 1 ∧ inner ℝ (x-y) v < 0)) →
    (m : ℕ∞) ≤ h n

theorem main : H1 → H2 →
    OMA.R_Erdos103_erdos_103_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_Erdos103_erdos_103_R2_H3_R1_H2_R1_H2_R1
