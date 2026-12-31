import OMAReductions.R_mo_268590_R1_H2_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_mo_268590_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro N b hNlo hNhi hb hlen hodd _ _ _
  by_cases hb3 : 3 ≤ b
  · have hlog : (Nat.digits b N).length = Nat.log b N + 1 :=
      Nat.digits_len b N (by omega) (by omega)
    have h1 : 3 ^ 8 ≤ b ^ 8 := Nat.pow_le_pow_left hb3 8
    have h2 : b ^ 8 ≤ b ^ Nat.log b N := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : b ^ Nat.log b N ≤ N := Nat.pow_log_le_self b (by omega)
    omega
  · have hb2 : b = 2 := by omega
    subst hb2
    by_cases hN : N < 1024
    · have hlen2 : (Nat.digits 2 N).length = Nat.log 2 N + 1 :=
        Nat.digits_len 2 N (by omega) (by omega)
      have hge : 9 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 9 ≤ N)
      have hlt : Nat.log 2 N < 10 := Nat.log_lt_of_lt_pow (by omega) (by omega : N < 2 ^ 10)
      have ho : Odd (Nat.digits 2 N).length := hodd 0 (by omega)
      rw [Nat.odd_iff] at ho
      omega
    · have hlen4 : (Nat.digits 4 N).length = Nat.log 4 N + 1 :=
        Nat.digits_len 4 N (by omega) (by omega)
      have hge : 5 ≤ Nat.log 4 N := Nat.le_log_of_pow_le (by omega) (by omega : 4 ^ 5 ≤ N)
      have hlt : Nat.log 4 N < 6 := Nat.log_lt_of_lt_pow (by omega) (by omega : N < 4 ^ 6)
      have ho : Odd (Nat.digits 4 N).length := hodd 2 (by omega)
      rw [Nat.odd_iff] at ho
      omega
