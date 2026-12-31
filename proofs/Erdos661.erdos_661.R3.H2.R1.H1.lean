-- Credit: @GusEllerm

import OMAReductions.R_Erdos661_erdos_661_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos661_erdos_661_R3_H2_R1.H1 :=
  fun _ hlt hgt => False.elim (lt_asymm hlt hgt)
