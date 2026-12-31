import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R2_H2_R1_H2_R1

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R2_H2_R1_H2_R1.H1 := by
  intro k hEven hNotEven
  exact False.elim (hNotEven hEven)
