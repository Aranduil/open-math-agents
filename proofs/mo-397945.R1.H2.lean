import OMAReductions.R_mo_397945_R1
import Mathlib

-- Credit: @benfavre

/-- In the second half `X` is empty, so its cardinality is `0`, which is at most
every cardinal. -/
theorem OMA.solution : OMA.R_mo_397945_R1.H2 := by
  intro X _ _ hc
  have hX : IsEmpty X := not_nonempty_iff.mp hc
  rw [show Cardinal.mk X = 0 from Cardinal.mk_eq_zero_iff.mpr hX]
  exact zero_le
