import OMAReductions.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Step DirichletDivisorProblem.dirichlet_divisor_problem.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction reductions/DirichletDivisorProblem.dirichlet_divisor_problem.R1.H2.R1.H1.R1.H2.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro k h1 h2
  exact absurd h1 h2
