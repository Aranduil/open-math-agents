import OMAReductions.R_mo_441001_R1

-- Credit: @SultanovIlnur
-- Source: https://mathoverflow.net/questions/441001
-- The original question already excludes all even shifts.
theorem OMA.solution : OMA.R_mo_441001_R1.H1 := by
  intro m hmod _ hodd
  exact (hodd (Nat.dvd_of_mod_eq_zero hmod)).elim
