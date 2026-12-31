import OMAReductions.R_oeis_a253647_R1_H2_R1_H2_R1_H1_R1

-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/07eefbd3cdce04ec3c3e79acd51141810cdd885a/reductions/oeis-a253647.R1.H2.R1.H2.R1.H1.R1.lean

theorem OMA.solution : OMA.R_oeis_a253647_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro r lo _ hi
  exact (Nat.not_lt_of_ge (by decide : 100 ≤ 150) (lt_trans lo hi)).elim
