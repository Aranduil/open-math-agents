import OMAReductions.R_Erdos972_erdos_972_R1_H2_R2_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos972_erdos_972_R1_H2_R2_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos972_erdos_972_R1_H2_R2_H2_R1_H2_R1.H1
  intro k heven hodd
  exact False.elim (hodd heven)
