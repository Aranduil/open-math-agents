import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H3_R1
import Mathlib

theorem OMA.solution :
    OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H3_R1.H1 := by
  intro k hk hnp
  subst hk
  exact False.elim (hnp (by norm_num))
