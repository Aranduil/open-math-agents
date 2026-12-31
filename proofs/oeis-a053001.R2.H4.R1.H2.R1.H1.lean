import OMAReductions.R_oeis_a053001_R2_H4_R1_H2_R1

-- Step oeis-a053001.R2.H4.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a053001.R2.H4.R1.H2.R1
-- Credit: @huurou

theorem OMA.solution : OMA.R_oeis_a053001_R2_H4_R1_H2_R1.H1 := by
  intro N hN hbig
  have h1 : N + 1 < 2 ^ 9 := Nat.lt_of_le_of_lt (Nat.add_le_add_right hN 1) (by decide)
  have h2 : 2 ^ 9 ≤ 2 ^ 22400 := Nat.pow_le_pow_right (by decide) (by decide)
  exact False.elim (Nat.not_le_of_lt (Nat.lt_of_lt_of_le h1 h2) hbig)
