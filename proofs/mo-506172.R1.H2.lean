import OMAReductions.R_mo_506172_R1
import Mathlib

-- Credit: @benfavre

/-- The hypothesis of the second half is false: the bound `z` is itself a complex
number, so `ℂ` is nonempty and `H2` holds vacuously. -/
theorem OMA.solution : OMA.R_mo_506172_R1.H2 := by
  intro z hc _
  exact absurd (Nonempty.intro z) hc
