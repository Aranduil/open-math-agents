import OMAReductions.R_oeis_a333512_R1_H1_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a333512_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro n b _ hn _ hb hbn
  have h1 : 9 ^ 4 ≤ (b + 3) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  omega
