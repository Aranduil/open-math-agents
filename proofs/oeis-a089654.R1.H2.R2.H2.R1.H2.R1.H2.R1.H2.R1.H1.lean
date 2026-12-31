import OMAReductions.R_oeis_a089654_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a089654.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction reductions/oeis-a089654.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_oeis_a089654_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n h638 h1276 hrow hmod h7 hbig
  have hc : (2553 : ℕ) < 2 ^ 58 + 59 := by decide
  have hgt : 2553 < 2 * n + 1 := lt_trans hc hbig
  clear hbig h638 hrow hmod h7
  omega
