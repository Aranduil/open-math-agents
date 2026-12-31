import OMAReductions.R_oeis_a344338_R1_H2_R2

-- Step oeis-a344338.R1.H2.R2.H1: hypothesis H1 of reduction oeis-a344338.R1.H2.R2
-- Credit: @kumagi
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402674 (parent reduction)
-- Cross multiplication gives strictness after the first crossing.
-- The tangent inequality bounds the search for that crossing.

theorem OMA.solution : OMA.R_oeis_a344338_R1_H2_R2.H1 := by
  exact OMA.R_oeis_a344338_R1_H2_R2.H1_holds

