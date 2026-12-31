import OMAReductions.R_self_orthogonal_mds_codes_length_q_plus_one_R1

theorem OMA.solution : OMA.R_self_orthogonal_mds_codes_length_q_plus_one_R1.H1 := by
  intro p m hp h0 hne _ _
  exfalso
  have hprime : p.Prime := hp.out
  rcases hprime.eq_two_or_odd with rfl | hodd
  · exact hne rfl
  · omega
