-- Credit: @GusEllerm

import OMAReductions.R_Erdos30_erdos_30_R3_H2_R3_H3_R1

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R3_H2_R3_H3_R1.H1 :=
  fun _ hlt hgt => False.elim (lt_asymm hlt hgt)
