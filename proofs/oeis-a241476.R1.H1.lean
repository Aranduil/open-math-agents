import OMAReductions.R_oeis_a241476_R1

open OMA.S_oeis_a241476

theorem OMA.solution : OMA.R_oeis_a241476_R1.H1 := by
  unfold OMA.R_oeis_a241476_R1.H1
  intro p hev hp
  have hp2 : p = 2 := by
    have := Nat.Prime.eq_one_or_self_of_dvd hp 2 (Nat.dvd_of_mod_eq_zero hev)
    omega
  subst hp2
  refine ⟨0, by norm_num, ?_⟩
  unfold IsPrimitiveRootMod
  norm_num
