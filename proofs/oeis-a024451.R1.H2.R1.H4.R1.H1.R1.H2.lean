import OMAReductions.R_oeis_a024451_R1_H2_R1_H4_R1_H1_R1

-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/07eefbd3cdce04ec3c3e79acd51141810cdd885a/reductions/oeis-a024451.R1.H2.R1.H4.R1.H1.R1.lean

theorem OMA.solution : OMA.R_oeis_a024451_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro r _ hi _ lo
  exact (Nat.not_lt_of_ge (hi.trans (by decide : 300 ≤ 1000000)) lo).elim
