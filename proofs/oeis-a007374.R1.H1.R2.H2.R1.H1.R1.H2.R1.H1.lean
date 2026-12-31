import OMAReductions.R_oeis_a007374_R1_H1_R2_H2_R1_H1_R1_H2_R1

-- Step oeis-a007374.R1.H1.R2.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a007374.R1.H1.R2.H2.R1.H1.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_oeis_a007374_R1_H1_R2_H2_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a007374_R1_H1_R2_H2_R1_H1_R1_H2_R1.H1
  intro x h300 h600 hdvd
  have hx : 0 < x := by omega
  have hle : 1806 ^ 2 ≤ x := Nat.le_of_dvd hx hdvd
  norm_num at hle
  omega
