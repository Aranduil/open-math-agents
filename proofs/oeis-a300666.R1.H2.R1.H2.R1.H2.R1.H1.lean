import OMAReductions.R_oeis_a300666_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a300666.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction reductions/oeis-a300666.R1.H2.R1.H2.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_oeis_a300666_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p hp hprime hgt
  exfalso
  omega
