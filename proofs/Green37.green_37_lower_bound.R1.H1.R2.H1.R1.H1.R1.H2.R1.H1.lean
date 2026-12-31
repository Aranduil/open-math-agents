import OMAReductions.R_Green37_green_37_lower_bound_R1_H1_R2_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @benfavre

theorem OMA.solution :
    OMA.R_Green37_green_37_lower_bound_R1_H1_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro n heven hodd _ _
  exact absurd heven hodd
