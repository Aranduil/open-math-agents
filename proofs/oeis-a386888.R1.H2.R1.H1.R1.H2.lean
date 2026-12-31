import OMAReductions.R_oeis_a386888_R1_H2_R1_H1_R1

-- Step oeis-a386888.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction reductions/oeis-a386888.R1.H2.R1.H1.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_oeis_a386888_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a386888_R1_H2_R1_H1_R1.H2
  intro z0 hh0 hh1 hh2 hh3
  exfalso
  omega
