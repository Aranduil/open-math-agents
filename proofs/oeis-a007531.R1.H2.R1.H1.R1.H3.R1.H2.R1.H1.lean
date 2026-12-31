import OMAReductions.R_oeis_a007531_R1_H2_R1_H1_R1_H3_R1_H2_R1

-- Step oeis-a007531.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a007531.R1.H2.R1.H1.R1.H3.R1.H2.R1
-- Credit: @huurou

theorem OMA.solution : OMA.R_oeis_a007531_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro n k _ hle hk hlt
  exfalso
  omega
