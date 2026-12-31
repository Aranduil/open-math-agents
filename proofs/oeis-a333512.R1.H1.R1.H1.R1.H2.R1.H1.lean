import OMAReductions.R_oeis_a333512_R1_H1_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a333512_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n b _ hn _ hb hpow _ _
  have h : 9 ^ 4 ≤ (b + 3) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h9 : (9 : ℕ) ^ 4 = 6561 := rfl
  omega
