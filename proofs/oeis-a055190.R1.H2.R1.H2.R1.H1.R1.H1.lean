import OMAReductions.R_oeis_a055190_R1_H2_R1_H2_R1_H1_R1

-- Credit: @Zihanbubu. The parent reduction (#402021) already proves
-- the fact that only the new label can increase the diagonal deficit.
-- Register that proof at the exact step, without using the conditional main theorem.
theorem OMA.solution : OMA.R_oeis_a055190_R1_H2_R1_H2_R1_H1_R1.H1 :=
  OMA.R_oeis_a055190_R1_H2_R1_H2_R1_H1_R1.persistent
