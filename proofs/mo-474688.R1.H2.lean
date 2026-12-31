import OMAReductions.R_mo_474688_R1
import Mathlib

-- Credit: @benfavre

/-- The hypothesis of the second half is false: a simply connected space is path
connected, hence nonempty, so `H2` holds vacuously. -/
theorem OMA.solution : OMA.R_mo_474688_R1.H2 := by
  intro M _ _ _ _ _ _ S _ _ _ _ _ hc
  exact absurd (inferInstance : PathConnectedSpace M).nonempty hc
