import OMAReductions.R_Green68_green_68_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @benfavre

theorem OMA.solution : OMA.R_Green68_green_68_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro e hneg hpos _ _
  exact absurd hpos (not_lt.mpr hneg.le)
