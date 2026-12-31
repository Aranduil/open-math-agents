-- Credit: @GusEllerm

import OMAReductions.R_Green68_green_68_R1_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Green68_green_68_R1_H2_R2_H2_R1.H1 :=
  fun _ hlt hgt => False.elim (lt_asymm hlt hgt)
