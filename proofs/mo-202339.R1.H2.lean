import OMAReductions.R_mo_202339_R1
import Mathlib

-- Credit: @bigdegenenergy
-- The hypothesis says that the field K is empty, but K contains 0.

theorem OMA.solution : OMA.R_mo_202339_R1.H2 := by
  intro K A _ _ _ _ _ _ hK
  exact absurd ⟨(0 : K)⟩ hK
