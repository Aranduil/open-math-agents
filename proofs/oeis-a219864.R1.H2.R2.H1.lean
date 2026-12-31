import OMAReductions.R_oeis_a219864_R1_H2_R2

-- Step oeis-a219864.R1.H2.R2.H1: hypothesis H1 of reduction oeis-a219864.R1.H2.R2
-- Credit: @s618392
-- The reduction file already proves H1 as `transfer`.

theorem OMA.solution : OMA.R_oeis_a219864_R1_H2_R2.H1 :=
  OMA.R_oeis_a219864_R1_H2_R2.transfer
