import OMAReductions.R_greenberg_mu_zero_good_ordinary_irreducible_R1

theorem OMA.solution : OMA.R_greenberg_mu_zero_good_ordinary_irreducible_R1.H1 := by
  intro p hp h0 hne
  exfalso
  have hprime : p.Prime := hp.out
  rcases hprime.eq_two_or_odd with rfl | hodd
  · exact hne rfl
  · omega
