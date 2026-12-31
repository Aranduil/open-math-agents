import OMAReductions.R_oeis_a002385_R2_H2_R1_H4_R1

theorem OMA.solution : OMA.R_oeis_a002385_R2_H2_R1_H4_R1.H1 := by
  intro p h1 h2 _ _ _ _ hl _ _
  have hlen := Nat.digits_len 10 p (by norm_num) (by omega)
  have hlog : Nat.log 10 p < 3 := Nat.log_lt_of_lt_pow (by omega) (by norm_num; omega)
  omega
