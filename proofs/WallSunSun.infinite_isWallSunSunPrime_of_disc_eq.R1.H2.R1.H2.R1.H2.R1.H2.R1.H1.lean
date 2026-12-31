import OMAReductions.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @huurou
theorem OMA.solution : OMA.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro d hneg hnotneg
  exact False.elim (hnotneg hneg)
