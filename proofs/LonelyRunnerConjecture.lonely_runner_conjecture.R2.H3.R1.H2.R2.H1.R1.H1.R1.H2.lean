import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H2_R2_H1_R1_H1_R1

-- Credit: @huurou
theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H2_R2_H1_R1_H1_R1.H2 := by
  intro m hlarge _ _ hsmall
  exact False.elim (by omega)
