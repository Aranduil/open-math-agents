import OMAReductions.R_oeis_a180476_R1

theorem OMA.solution : OMA.R_oeis_a180476_R1.H1 := by
  unfold OMA.R_oeis_a180476_R1.H1
  intro p hev hp h3
  have := (Nat.Prime.eq_one_or_self_of_dvd hp 2 (Nat.dvd_of_mod_eq_zero hev))
  omega
