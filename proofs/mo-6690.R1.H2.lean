import OMAReductions.R_mo_6690_R1
import Mathlib

-- Credit: @benfavre

/-- The second half assumes the vertex set is empty, so its convex hull is empty and
has empty interior, contradicting the nonempty-interior hypothesis. -/
theorem OMA.solution : OMA.R_mo_6690_R1.H2 := by
  intro S hne hint
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  subst hne
  simp only [Finset.coe_empty, convexHull_empty, interior_empty] at hint
  exact absurd hint Set.not_nonempty_empty
