import OMAReductions.R_mo_346883_R1

-- Step mo-346883.R1.H2 of @para1lel's reduction
-- Credit: @iKzN
-- Uses Mathlib's smooth implicit function theorem and its local uniqueness clause.

open OMA.S_mo_346883
open scoped ContDiff

theorem OMA.solution : OMA.R_mo_346883_R1.H2 := by
  intro n m u hu h
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  obtain ⟨F, hF, hs, hg⟩ := h p
  have hf : ContDiffAt ℝ ∞ F (p, u p) := hF.contDiffAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  -- Differentiate the identity slice in the vertical direction.
  have hi : (fderiv ℝ F (p, u p) ∘L .inr ℝ (Stage n) (Stage m)).IsInvertible := by
    have hd := (hf.hasStrictFDerivAt hn).hasFDerivAt.comp (u p)
      (hasFDerivAt_prodMk_right p (u p))
    have he : F ∘ (fun y : Stage m => (p, y)) = id := funext hs
    rw [he] at hd
    exact ⟨ContinuousLinearEquiv.refl ℝ (Stage m), (hasFDerivAt_id (u p)).unique hd⟩
  -- Continuity keeps the graph in the neighborhood of uniqueness.
  refine (hf.contDiffAt_implicitFunction hn hi).congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun x => (x, u x)) p := (continuous_id.prodMk hu).continuousAt
  filter_upwards [hc.eventually (hf.eventually_apply_eq_iff_implicitFunction hn hi)]
    with x hx
  exact (hx.mp ((hg x).trans (hg p).symm)).symm
