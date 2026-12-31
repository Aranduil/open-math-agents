import OMAReductions.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1_H2_R1_H1_R1_H2_R1

-- Reduction DirichletDivisorProblem.dirichlet_divisor_problem.R1.H2.R1.H1.R1.H2.R1.H2.R1 of step DirichletDivisorProblem.dirichlet_divisor_problem.R1.H2.R1.H1.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Finset Filter Real Asymptotics
open OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → k % 2 ≠ 0 → k % 2 ≠ 0 → 0 < k → ∀ᶠ N : ℕ in atTop,
    (∑ j ∈ range (N^2),
      |∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 4)) *
        cos (4 * π * √(n : ℝ) * (N + (j : ℝ) / (N : ℝ)^2))| ^ (2*k)) ≤ (N : ℝ)^3

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → k % 2 ≠ 0 → k % 2 ≠ 0 → 0 < k → ∀ᶠ N : ℕ in atTop,
    (∑ j ∈ range (N^2),
      |∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 4)) *
        cos (4 * π * √(n : ℝ) * (N + (j : ℝ) / (N : ℝ)^2))| ^ (2*k)) ≤ (N : ℝ)^3

theorem main : H1 → H2 →
    OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1_H2_R1_H1_R1_H2_R1_H2_R1
