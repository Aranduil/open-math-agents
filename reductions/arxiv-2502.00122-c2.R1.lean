import OMAStatements.S_arxiv_2502_00122_c2

-- Reduction arxiv-2502.00122-c2.R1 of Homotopy connectivity of Čech complexes of spheres
-- Credit: @adavidzh

namespace OMA.R_arxiv_2502_00122_c2_R1
open OMA.S_arxiv_2502_00122_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n →
      {r : ℝ | r ∈ Set.Ioo 0 Real.pi ∧
        ¬ ∀ᶠ s in nhds r,
          Nonempty (ContinuousMap.HomotopyEquiv (Realization n r) (Realization n s))}.Countable

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n →
      {r : ℝ | r ∈ Set.Ioo 0 Real.pi ∧
        ¬ ∀ᶠ s in nhds r,
          Nonempty (ContinuousMap.HomotopyEquiv (Realization n r) (Realization n s))}.Countable

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2502_00122_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_arxiv_2502_00122_c2_R1
