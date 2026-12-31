import OMAReductions.R_oeis_a284025_R2_H1_R1_H2_R1

-- Step oeis-a284025.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a284025.R2.H1.R1.H2.R1
-- Credit: @s618392
-- The reduction file already proves H1 as `advance`.

theorem OMA.solution : OMA.R_oeis_a284025_R2_H1_R1_H2_R1.H1 :=
  OMA.R_oeis_a284025_R2_H1_R1_H2_R1.advance
