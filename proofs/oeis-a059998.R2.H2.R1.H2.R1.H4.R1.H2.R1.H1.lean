import OMAReductions.R_oeis_a059998_R2_H2_R1_H2_R1_H4_R1_H2_R1

-- Step oeis-a059998.R2.H2.R1.H2.R1.H4.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a059998.R2.H2.R1.H2.R1.H4.R1.H2.R1
-- vacuous: k ≤ 300 contradicts 4000000 < 6*k + 2

theorem OMA.solution : OMA.R_oeis_a059998_R2_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro k hk h2
  exfalso
  omega
