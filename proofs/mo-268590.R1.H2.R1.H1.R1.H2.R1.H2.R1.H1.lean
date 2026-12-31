import OMAReductions.R_mo_268590_R1_H2_R1_H1_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_mo_268590_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro N b hNlo hNhi hb hlen _ _ _ _ _
  have hlog : (Nat.digits b N).length = Nat.log b N + 1 :=
    Nat.digits_len b N (by omega) (by omega)
  have h1 : 6 ^ 6 ≤ b ^ 6 := Nat.pow_le_pow_left hb 6
  have h2 : b ^ 6 ≤ b ^ Nat.log b N := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : b ^ Nat.log b N ≤ N := Nat.pow_log_le_self b (by omega)
  omega
