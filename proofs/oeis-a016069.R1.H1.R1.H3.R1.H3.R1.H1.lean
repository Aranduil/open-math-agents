import OMAReductions.R_oeis_a016069_R1_H1_R1_H3_R1_H3_R1

-- Step oeis-a016069.R1.H1.R1.H3.R1.H3.R1.H1: hypothesis H1 of reduction reductions/oeis-a016069.R1.H1.R1.H3.R1.H3.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_oeis_a016069_R1_H1_R1_H3_R1_H3_R1.H1 := by
  unfold OMA.R_oeis_a016069_R1_H1_R1_H3_R1_H3_R1.H1
  intro k hk1 hk2 hk3 hk4 hk5
  norm_num at hk2
  clear hk3 hk4 hk5
  omega
