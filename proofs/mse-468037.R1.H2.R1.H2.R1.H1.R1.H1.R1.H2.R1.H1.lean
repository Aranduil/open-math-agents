import OMAReductions.R_mse_468037_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib
-- Step mse-468037.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction mse-468037.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1
-- Credit: @yidakra
theorem OMA.solution : OMA.R_mse_468037_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro q m h1 _ _ h2
  exact absurd h2 (by omega)
