import OMAReductions.R_mo_236375_R1
import Mathlib

-- Credit: @benfavre

/-- The hypothesis of the second half is false: a group contains its identity
element, so `G` is nonempty and `H2` holds vacuously. -/
theorem OMA.solution : OMA.R_mo_236375_R1.H2 := by
  intro G H _ _ Sp hc _ _
  exact absurd (Nonempty.intro (1 : G)) hc
