import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H2_R1_H1_R1

-- Credit: @charlesbreeze
-- Credit: @adavidzh (parent reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6e55264df08f1f68029333e2ef4824a1c1becfa4/reductions/LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H1.R1.H2.R1.H1.R1.lean

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro w h_not_inj _ h_mono
  exact False.elim (h_not_inj h_mono.injective)
