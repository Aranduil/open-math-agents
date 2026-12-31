import OMAReductions.R_mo_436125_R1
import Mathlib

-- Credit: @benfavre

/-- The hypothesis of the second half is false: the bound `φ` is itself a sentence,
so the type is nonempty and `H2` holds vacuously. -/
theorem OMA.solution : OMA.R_mo_436125_R1.H2 := by
  intro φ ψ χ hc _ _
  exact absurd (Nonempty.intro φ) hc
