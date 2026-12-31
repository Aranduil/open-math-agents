import OMAReductions.R_oeis_a117149_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a117149.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a117149.R1.H2.R1.H2.R1.H2.R1
-- Credit: @op200

/-- H1 is already proved unconditionally inside the reduction as `tally`. -/
theorem OMA.solution : OMA.R_oeis_a117149_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.R_oeis_a117149_R1_H2_R1_H2_R1_H2_R1.tally
