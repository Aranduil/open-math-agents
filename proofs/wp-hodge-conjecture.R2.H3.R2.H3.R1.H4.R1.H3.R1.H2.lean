import OMAReductions.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1

-- Credit: @qwe75983 with OpenAI Codex
-- Source: @Hennyrick's periods and @drdedge's family reduction.
-- Uses compact_domain from @William7743's reduction R2.H3.R2.H3.R1.

open OMA.S_wp_hodge_conjecture MeasureTheory
open OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1
open scoped ContDiff

/-- Differentiate the family in its second variable by inserting a zero
parameter component. The resulting integrand is jointly continuous on each
fixed simplex, so compact integration and the finite chain sum suffice. -/
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1.H2 := by
  intro s n r T hT c hc β hβ
  have slice (t : ℂ) (x : HSpace s) :
      fderiv ℝ (fun z => T (t,z)) x =
        (fderiv ℝ T (t,x)).comp (ContinuousLinearMap.inr ℝ ℂ (HSpace s)) :=
    (((hT.differentiable (by simp)) (t,x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)).fderiv
  unfold period Finsupp.sum
  apply continuous_finsetSum
  intro σ hσ
  apply continuous_const.mul
  let g := simplexExtension σ
  have hg : ContDiff ℝ ∞ g := by
    have h := hc σ (Finsupp.mem_support_iff.mp hσ)
    unfold g simplexExtension
    rw [dif_pos h]
    exact contDiff_infty.mpr h.choose_spec.1
  let F : ℂ × Param r → ℂ × HSpace s := fun p => (p.1, g p.2)
  have hF : Continuous F := continuous_fst.prodMk (hg.continuous.comp continuous_snd)
  let V (p : ℂ × Param r) (i : Fin r) :=
    fderiv ℝ T (F p) (0, fderiv ℝ g p.2 (Pi.single i (1 : ℝ)))
  have hV : Continuous V := by
    apply continuous_pi
    intro i
    exact ((hT.continuous_fderiv (by simp)).comp hF).clm_apply
      (continuous_const.prodMk (((hg.continuous_fderiv (by simp)).comp
        continuous_snd).clm_apply continuous_const))
  let ev := ContinuousAlternatingMap.toContinuousMultilinearMapCLM
    (𝕜 := ℝ) (E := HSpace n) (F := ℂ) (ι := Fin r) ℝ
  unfold simplexPeriod
  simp only [slice]
  exact continuous_parametric_integral_of_continuous
    (f := fun t u => β (T (F (t,u))) (V (t,u)))
    (ev.continuous_uncurry_of_multilinear.comp
      ((hβ.comp (hT.continuous.comp hF)).prodMk hV)) (compact_domain r)
