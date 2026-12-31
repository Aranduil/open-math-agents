import OMAReductions.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1_H2_R1_H1_R1_H2_R1
-- Step DirichletDivisorProblem.dirichlet_divisor_problem.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1
-- Credit: @Cube-Oakley
-- This branch assumes k is both even and odd, so it is empty.
theorem OMA.solution : OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro _ h0 h1
  exfalso
  exact h1 h0
