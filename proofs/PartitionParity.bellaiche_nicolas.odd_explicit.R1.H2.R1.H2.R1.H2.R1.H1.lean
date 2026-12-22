import OMAReductions.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H2_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution :
    OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro _ _
  dsimp only
  intro exponent height hexp hpow h4 _ _
  exfalso
  interval_cases exponent <;> omega
