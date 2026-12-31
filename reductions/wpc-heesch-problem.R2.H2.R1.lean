import OMAReductions.R_wpc_heesch_problem_R2

-- Reduction wpc-heesch-problem.R2.H2.R1 of step wpc-heesch-problem.R2.H2
-- Credit: @adavidzh


namespace OMA.R_wpc_heesch_problem_R2_H2_R1

open OMA.S_wpc_heesch_problem Set Filter Metric Topology
open OMA.R_wpc_heesch_problem_R2

/-- First half. -/
def H1 : Prop :=
  ∃ (N : ℕ), N % 2 = 0 ∧ ∀ S : Set Plane, IsFigure S → ∀ n ≥ N, CanSurround S n →
    ∀ (F : Finset Plane) (δ : ℝ), 0 < δ → δ ≤ diam S / 100 →
      (∃ T : Set (Set Plane), T.Finite ∧ IsPacking S T ∧
        ∀ x ∈ F, ∃ y ∈ ⋃₀ T, dist x y ≤ δ) →
      ∃ T : Set (Set Plane), T.Finite ∧ IsPacking S T ∧
        ∀ x ∈ F, ∃ y ∈ ⋃₀ T, dist x y ≤ δ / 2

/-- Second half. -/
def H2 : Prop :=
  ∃ (N : ℕ), N % 2 ≠ 0 ∧ ∀ S : Set Plane, IsFigure S → ∀ n ≥ N, CanSurround S n →
    ∀ (F : Finset Plane) (δ : ℝ), 0 < δ → δ ≤ diam S / 100 →
      (∃ T : Set (Set Plane), T.Finite ∧ IsPacking S T ∧
        ∀ x ∈ F, ∃ y ∈ ⋃₀ T, dist x y ≤ δ) →
      ∃ T : Set (Set Plane), T.Finite ∧ IsPacking S T ∧
        ∀ x ∈ F, ∃ y ∈ ⋃₀ T, dist x y ≤ δ / 2

theorem main : H1 → H2 →
    OMA.R_wpc_heesch_problem_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨N, _hc, hrest⟩
  exact ⟨N, hrest⟩

end OMA.R_wpc_heesch_problem_R2_H2_R1
