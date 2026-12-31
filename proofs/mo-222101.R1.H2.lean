import OMAReductions.R_mo_222101_R1
import Mathlib

-- Credit: @bigdegenenergy
-- This step is vacuous: its hypothesis says that the complex plane is empty.
-- All the content of the root problem is in step H1 of the same reduction.

theorem OMA.solution : OMA.R_mo_222101_R1.H2 := by
  intro u w hc
  exact absurd ⟨(0 : ℂ)⟩ hc
