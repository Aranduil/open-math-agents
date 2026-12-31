import OMAReductions.R_TuzaConjecture_tuza_conjecture_R3_H2_R1_H2_R1

-- Step TuzaConjecture.tuza_conjecture.R3.H2.R1.H2.R1.H2: hypothesis H2 of reduction TuzaConjecture.tuza_conjecture.R3.H2.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7c0efca7fdfbfd2421ea77f129a4af8a4de6ee49/reductions/TuzaConjecture.tuza_conjecture.R3.H2.R1.H2.R1.lean
-- Credit: @charlesbreeze
-- Credit: @adavidzh (parent reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/404559

theorem OMA.solution : OMA.R_TuzaConjecture_tuza_conjecture_R3_H2_R1_H2_R1.H2 := by
  intro V _ _ G hne hcard
  exfalso
  exact hne (Fintype.card_pos_iff.mp (by omega))
