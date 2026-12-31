import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
/- Strictly increasing lists of speeds cannot contain a repeated entry. -/

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro w hrepeat _ hmono
  exact (hrepeat hmono.injective).elim
