import OMAReductions.R_mo_495431_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @benfavre

theorem OMA.solution :
    OMA.R_mo_495431_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p k _ _ heven hodd
  exact absurd heven hodd
