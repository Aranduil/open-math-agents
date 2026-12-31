import OMAReductions.R_wp_singular_cardinals_hypothesis_R2_H1_R2_H2_R1

-- Step wp-singular-cardinals-hypothesis.R2.H1.R2.H2.R1.H1: hypothesis H1 of reduction wp-singular-cardinals-hypothesis.R2.H1.R2.H2.R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58c264f2f260d04be5d285aa3fa752a20d0a9cca/reductions/wp-singular-cardinals-hypothesis.R2.H1.R2.H2.R1.lean#L35
-- Credit: @qixingyiguan (remove_exceptions)

theorem OMA.solution : OMA.R_wp_singular_cardinals_hypothesis_R2_H1_R2_H2_R1.H1 := by
  exact OMA.R_wp_singular_cardinals_hypothesis_R2_H1_R2_H2_R1.remove_exceptions
