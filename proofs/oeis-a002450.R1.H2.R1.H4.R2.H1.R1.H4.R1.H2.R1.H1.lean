import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R2_H1_R1_H4_R1_H2_R1

-- Step oeis-a002450.R1.H2.R1.H4.R2.H1.R1.H4.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a002450.R1.H2.R1.H4.R2.H1.R1.H4.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/737dbb61013e4eedc6f2bd99258342df6d2c98bf/reductions/oeis-a002450.R1.H2.R1.H4.R2.H1.R1.H4.R1.H2.R1.lean

theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H4_R2_H1_R1_H4_R1_H2_R1.H1 := by
  intro n hl hu _ h _
  rw [Nat.mod_eq_of_lt (show n < 1024 by omega)] at h
  have impossible : False := by omega
  exact impossible.elim
