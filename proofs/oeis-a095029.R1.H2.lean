import OMAReductions.R_oeis_a095029_R1
import Mathlib.Tactic.Linarith

theorem OMA.solution : OMA.R_oeis_a095029_R1.H2 := by
  unfold OMA.R_oeis_a095029_R1.H2
  intro G _ _ D n hEmpty
  exfalso
  exact hEmpty ⟨0⟩
