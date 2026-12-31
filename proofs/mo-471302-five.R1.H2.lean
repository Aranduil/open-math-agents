import OMAReductions.R_mo_471302_five_R1
import Mathlib

-- Credit: @benfavre

/-- The hypothesis of the second half is false: the bound `opening` is itself a
term of `Opening`, so that type is nonempty and `H2` holds vacuously. -/
theorem OMA.solution : OMA.R_mo_471302_five_R1.H2 := by
  intro opening first hc _ _
  exact absurd (Nonempty.intro opening) hc
