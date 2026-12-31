import OMAReductions.R_oeis_a393024_R1_H3_R1_H3_R1_H2_R1_H2_R1

-- Step oeis-a393024.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a393024.R1.H3.R1.H3.R1.H2.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_oeis_a393024_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a393024_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1
  intros
  exfalso
  omega
