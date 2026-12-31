import OMAReductions.R_oeis_a366111_R2_H1_R1

-- Step oeis-a366111.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a366111.R2.H1.R1
-- Credit: @op200

/-- H1 is already proved unconditionally inside the reduction as `tally`. -/
theorem OMA.solution : OMA.R_oeis_a366111_R2_H1_R1.H1 :=
  OMA.R_oeis_a366111_R2_H1_R1.tally
