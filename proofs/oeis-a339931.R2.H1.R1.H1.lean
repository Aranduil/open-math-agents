import OMAReductions.R_oeis_a339931_R2_H1_R1

-- Credit: @Zihanbubu. The parent reduction (#401951) already proves
-- the cubic bound after deducting one level per large jump in the recurrence.
-- Register that proof at the exact step, without using the conditional main theorem.
theorem OMA.solution : OMA.R_oeis_a339931_R2_H1_R1.H1 :=
  OMA.R_oeis_a339931_R2_H1_R1.discounted
