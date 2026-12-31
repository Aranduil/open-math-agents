import OMAReductions.R_wp_hilbert_arnold_problem_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/- Degree at most two cannot occur in this interval. -/

theorem OMA.solution : OMA.R_wp_hilbert_arnold_problem_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro n hlo _ hsmall
  omega
