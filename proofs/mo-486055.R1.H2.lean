import OMAReductions.R_mo_486055_R1
import Mathlib

-- Credit: @benfavre

open MeasureTheory

/-- The second half assumes the sample space is empty.  Every measurable set is then
empty, so the measure is the zero measure and every function is a.e. strongly
measurable with respect to it. -/
theorem OMA.solution : OMA.R_mo_486055_R1.H2 := by
  intro Ω _ μ hc _ Y _ _ _ _ _ f _
  have hempty : IsEmpty Ω := not_nonempty_iff.mp hc
  have hmu : μ = 0 := by
    ext s hs
    rw [Set.eq_empty_of_isEmpty s]
    simp
  rw [hmu]
  exact aestronglyMeasurable_zero_measure f
