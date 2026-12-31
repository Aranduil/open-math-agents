-- Credit: @GusEllerm

import OMAReductions.R_mo_513849_R1_H2_R1

theorem OMA.solution : OMA.R_mo_513849_R1_H2_R1.H1 :=
  fun _ hlt hgt => False.elim (lt_asymm hlt hgt)
