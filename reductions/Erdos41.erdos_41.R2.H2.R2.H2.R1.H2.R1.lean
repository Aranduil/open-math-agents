import OMAReductions.R_Erdos41_erdos_41_R2_H2_R2_H2_R1

-- Reduction Erdos41.erdos_41.R2.H2.R2.H2.R1.H2.R1 of step Erdos41.erdos_41.R2.H2.R2.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos41_erdos_41_R2_H2_R2_H2_R1_H2_R1

open Finset MeasureTheory
open scoped Real
open OMA.R_Erdos41_erdos_41_R2_H2_R2_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (d C K : ℕ), d % 2 = 0 → 2 ≤ d → 1 ≤ C → ∃ N : ℕ, ∀ D : ℕ → Finset ℕ,
    let F := fun (n : ℕ) (t : ℝ) => (n : ℝ) + 2 * ∑ x ∈ D n, Real.cos (t * x)
    (∀ n < N, D n ⊆ D (n + 1)) →
    (∀ n ≤ N, (D n).card = n.choose 2) →
    (∀ n < N, (D (n + 1) \ D n).card = n) →
    (∀ n ≤ N, ∀ x ∈ D n, 0 < x ∧ x ≤ (d * n) ^ 3) →
    (∀ n ≤ N, ∀ k ≥ K, ((D n).filter fun x => x ≤ k ^ 3).card ≤ C * k ^ 2) →
    (∀ n ≤ N, ∀ t, 0 ≤ F n t ∧ F n t ≤ (n : ℝ) ^ 2) →
    (∀ n ≤ N, (∫ t in (0 : ℝ)..(2 * Real.pi), (F n t) ^ 2) =
      2 * Real.pi * (2 * (n : ℝ) ^ 2 - (n : ℝ))) →
    (∀ n < N, ∀ t, (F (n + 1) t - F n t - 1) ^ 2 ≤ 4 * F n t) →
    (∀ n < N, ((D n ×ˢ D n).filter fun p => p.1 + p.2 ∈ D n).card ≤
      ((D (n + 1) ×ˢ D (n + 1)).filter fun p => p.1 + p.2 ∈ D (n + 1)).card) →
    ∃ n ≤ N, 2 * Real.pi * (6 * (n : ℝ) ^ 3 - 9 * (n : ℝ) ^ 2 + 4 * (n : ℝ)) <
      ∫ t in (0 : ℝ)..(2 * Real.pi), (F n t) ^ 3

/-- Second half. -/
def H2 : Prop :=
  ∀ (d C K : ℕ), d % 2 ≠ 0 → 2 ≤ d → 1 ≤ C → ∃ N : ℕ, ∀ D : ℕ → Finset ℕ,
    let F := fun (n : ℕ) (t : ℝ) => (n : ℝ) + 2 * ∑ x ∈ D n, Real.cos (t * x)
    (∀ n < N, D n ⊆ D (n + 1)) →
    (∀ n ≤ N, (D n).card = n.choose 2) →
    (∀ n < N, (D (n + 1) \ D n).card = n) →
    (∀ n ≤ N, ∀ x ∈ D n, 0 < x ∧ x ≤ (d * n) ^ 3) →
    (∀ n ≤ N, ∀ k ≥ K, ((D n).filter fun x => x ≤ k ^ 3).card ≤ C * k ^ 2) →
    (∀ n ≤ N, ∀ t, 0 ≤ F n t ∧ F n t ≤ (n : ℝ) ^ 2) →
    (∀ n ≤ N, (∫ t in (0 : ℝ)..(2 * Real.pi), (F n t) ^ 2) =
      2 * Real.pi * (2 * (n : ℝ) ^ 2 - (n : ℝ))) →
    (∀ n < N, ∀ t, (F (n + 1) t - F n t - 1) ^ 2 ≤ 4 * F n t) →
    (∀ n < N, ((D n ×ˢ D n).filter fun p => p.1 + p.2 ∈ D n).card ≤
      ((D (n + 1) ×ˢ D (n + 1)).filter fun p => p.1 + p.2 ∈ D (n + 1)).card) →
    ∃ n ≤ N, 2 * Real.pi * (6 * (n : ℝ) ^ 3 - 9 * (n : ℝ) ^ 2 + 4 * (n : ℝ)) <
      ∫ t in (0 : ℝ)..(2 * Real.pi), (F n t) ^ 3

theorem main : H1 → H2 →
    OMA.R_Erdos41_erdos_41_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d C K
  by_cases hc : d % 2 = 0
  · exact @h1 d C K hc
  · exact @h2 d C K hc

end OMA.R_Erdos41_erdos_41_R2_H2_R2_H2_R1_H2_R1
