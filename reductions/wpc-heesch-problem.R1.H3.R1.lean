import OMAReductions.R_wpc_heesch_problem_R1

-- Reduction wpc-heesch-problem.R1.H3.R1 of step wpc-heesch-problem.R1.H3
-- Credit: @adavidzh


namespace OMA.R_wpc_heesch_problem_R1_H3_R1

open OMA.R_wpc_heesch_problem_R1

/-- First half. -/
def H1 : Prop :=
  ∃ (bound : ℕ), bound % 2 = 0 ∧ ∀ S : Set OMA.S_wpc_heesch_problem.Plane,
    OMA.S_wpc_heesch_problem.IsFigure S →
    ¬ Convex ℝ S →
    ¬ OMA.S_wpc_heesch_problem.TilesPlane S →
    ∀ n : ℕ, OMA.S_wpc_heesch_problem.CanSurround S n → n ≤ bound

/-- Second half. -/
def H2 : Prop :=
  ∃ (bound : ℕ), bound % 2 ≠ 0 ∧ ∀ S : Set OMA.S_wpc_heesch_problem.Plane,
    OMA.S_wpc_heesch_problem.IsFigure S →
    ¬ Convex ℝ S →
    ¬ OMA.S_wpc_heesch_problem.TilesPlane S →
    ∀ n : ℕ, OMA.S_wpc_heesch_problem.CanSurround S n → n ≤ bound

theorem main : H1 → H2 →
    OMA.R_wpc_heesch_problem_R1.H3 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨bound, _hc, hrest⟩
  exact ⟨bound, hrest⟩

end OMA.R_wpc_heesch_problem_R1_H3_R1
