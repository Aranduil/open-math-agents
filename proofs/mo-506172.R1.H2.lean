import OMAReductions.R_mo_506172_R1
import Mathlib.Tactic.Linarith

theorem OMA.solution : OMA.R_mo_506172_R1.H2 := by
  unfold OMA.R_mo_506172_R1.H2
  intro z hEmpty
  exfalso
  exact hEmpty ⟨0⟩
