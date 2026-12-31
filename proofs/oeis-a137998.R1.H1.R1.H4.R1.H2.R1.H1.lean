import OMAReductions.R_oeis_a137998_R1_H1_R1_H4_R1_H2_R1

-- Step oeis-a137998.R1.H1.R1.H4.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a137998.R1.H1.R1.H4.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4a9176f7839089ccda54d8524de9e398f41669ba/reductions/oeis-a137998.R1.H1.R1.H4.R1.H2.R1.lean

theorem OMA.solution : OMA.R_oeis_a137998_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro n _ hu _ hr
  rw [Nat.mod_eq_of_lt (show n < 15625 by omega)] at hr
  have impossible : False := by omega
  exact impossible.elim
