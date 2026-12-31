import OMAReductions.R_oeis_a282322_R1_H2_R1_H1_R1_H2_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_oeis_a282322_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro p lo hi _ _ _ _ composite large _
  have h := Nat.minFac_sq_le_self (show 0 < p - 2 by omega) composite
  have lower : 9409 ≤ (p - 2).minFac ^ 2 := Nat.pow_le_pow_left large.le 2
  omega
