import OMAReductions.R_mo_311485_R1
import Mathlib

-- Credit: @benfavre

/-- The hypothesis of the second half is false: the bound `f` is itself an integer
polynomial, so `ℤ[X]` is nonempty and `H2` holds vacuously. -/
theorem OMA.solution : OMA.R_mo_311485_R1.H2 := by
  intro f hc _ _
  exact absurd (Nonempty.intro f) hc
