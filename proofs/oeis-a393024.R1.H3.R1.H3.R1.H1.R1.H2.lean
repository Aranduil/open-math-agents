import OMAReductions.R_oeis_a393024_R1_H3_R1_H3_R1_H1_R1

-- Step oeis-a393024.R1.H3.R1.H3.R1.H1.R1.H2: hypothesis H2 of reduction reductions/oeis-a393024.R1.H3.R1.H3.R1.H1.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_oeis_a393024_R1_H3_R1_H3_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a393024_R1_H3_R1_H3_R1_H1_R1.H2
  intro z0 z1 hh0 hh1 hh2 hh3
  exfalso
  omega
