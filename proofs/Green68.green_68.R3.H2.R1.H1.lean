import OMAReductions.R_Green68_green_68_R3_H2_R1
import Mathlib

-- Credit: @benfavre

theorem OMA.solution :
    OMA.R_Green68_green_68_R3_H2_R1.H1 := by
  intro e hneg hpos _
  exact absurd hneg hpos
