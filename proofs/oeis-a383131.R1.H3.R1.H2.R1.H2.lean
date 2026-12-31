import OMAReductions.R_oeis_a383131_R1_H3_R1_H2_R1

-- Step oeis-a383131.R1.H3.R1.H2.R1.H2: hypothesis H2 of reduction reductions/oeis-a383131.R1.H3.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_oeis_a383131_R1_H3_R1_H2_R1.H2 := by
  intro t h1 h2
  exfalso
  omega
