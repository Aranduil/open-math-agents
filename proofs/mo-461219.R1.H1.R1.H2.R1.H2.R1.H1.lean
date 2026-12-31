import OMAReductions.R_mo_461219_R1_H1_R1_H2_R1_H2_R1

-- Step mo-461219.R1.H1.R1.H2.R1.H2.R1.H1
-- Credit: @charlesbreeze
-- Credit: GPT-6 (independent Lean proof and verification)
-- Credit: @thread3d (least admissible value), @josephabickel, @witeg4 and @cgaray (earlier splits)
-- Source: https://mathoverflow.net/questions/461219
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/303044#reductions/mo-461219.R1.H1.R1.H2.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/303044

/-! At the least admissible argument the lower neighbour is 11. -/

theorem OMA.solution : OMA.R_mo_461219_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n _ _ _ _ hn
  subst n
  decide
