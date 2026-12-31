import OMAReductions.R_wp_erdos_conjecture_on_arithmetic_progressions_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_wp_erdos_conjecture_on_arithmetic_progressions_R1_H1_R1.H1 := by
  intro A hmem hnot
  exact (hnot hmem).elim
