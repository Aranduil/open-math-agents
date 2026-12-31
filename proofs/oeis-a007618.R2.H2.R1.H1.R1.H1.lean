import OMAReductions.R_oeis_a007618_R2_H2_R1_H1_R1

-- Step oeis-a007618.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a007618.R2.H2.R1.H1.R1
-- Credit: @s618392
-- The reduction file already proves H1 as `connectors`.

theorem OMA.solution : OMA.R_oeis_a007618_R2_H2_R1_H1_R1.H1 :=
  OMA.R_oeis_a007618_R2_H2_R1_H1_R1.connectors
