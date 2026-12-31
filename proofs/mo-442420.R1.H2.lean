import OMAReductions.R_mo_442420_R1
import Mathlib

-- Credit: @benfavre

/-- The second half assumes the algebra `A` is empty, but a non-unital C-star algebra
is an additive group and so contains `0`.  The hypothesis is contradictory. -/
theorem OMA.solution : OMA.R_mo_442420_R1.H2 := by
  intro A B _ _ hc _
  exact absurd (Nonempty.intro (0 : A)) hc
