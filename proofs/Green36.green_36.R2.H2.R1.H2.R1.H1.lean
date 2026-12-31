import OMAReductions.R_Green36_green_36_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @benfavre

theorem OMA.solution : OMA.R_Green36_green_36_R2_H2_R1_H2_R1.H1 := by
  intro j heven hodd _
  exact absurd heven hodd
