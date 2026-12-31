import OMAReductions.R_Green37_green_37_lower_bound_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @benfavre

theorem OMA.solution :
    OMA.R_Green37_green_37_lower_bound_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro m heven hodd _
  exact absurd heven hodd
