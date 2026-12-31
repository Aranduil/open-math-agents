import OMAReductions.R_mo_270150_R1
import Mathlib

-- Credit: @jmillertasirio
/- The base manifold is connected, hence inhabited. -/

theorem OMA.solution : OMA.R_mo_270150_R1.H2 := by
  intro M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  exact (h (inferInstance : Nonempty M)).elim
