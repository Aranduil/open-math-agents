import OMAStatements.S_mo_339483

open OMA.S_mo_339483
open Filter
open scoped Topology BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_339483.main := by
  intro m n G φ x A ΓM ΓN hG hφ hzero hA
  have dg := hG.differentiable (by decide)
  have dp := hφ.differentiable (by decide)
  let B := fun y : Model m => (ContinuousLinearMap.id ℝ (Model m)).prod (fderiv ℝ φ y)
  have hg (y : Model m) : HasFDerivAt (graphMap φ) (B y) y :=
    (hasFDerivAt_id y).prodMk (dp y).hasFDerivAt
  have hz : (fun y => G (graphMap φ y)) =ᶠ[𝓝 x] (fun _ => (0 : Model n)) := hzero
  have hdz := hz.fderiv (𝕜 := ℝ)
  have hfirst (v : Model m) :
      (fun y => fderiv ℝ G (graphMap φ y) (v, fderiv ℝ φ y v)) =ᶠ[𝓝 x]
        (fun _ => (0 : Model n)) := by
    filter_upwards [hdz] with y hy
    erw [((dg _).hasFDerivAt.comp y (hg y)).fderiv, fderiv_const_apply] at hy
    simpa [B] using DFunLike.congr_fun hy v
  let D := fderiv ℝ G (graphMap φ x)
  let P := fderiv ℝ φ x
  have hsplit (v : Model m) (w : Model n) : D (v, w) = A (w - P v) := by
    rw [← hA,show ((0:Model m),w-P v) = (v,w) - (v,P v) by simp, map_sub]
    exact (sub_zero _).symm.trans (congrArg (D (v,w) - ·) (hfirst v).eq_of_nhds.symm)
  have hvel (v : Model m) : velocity D A v = P v := by simp [velocity,hsplit]
  have htotal : criterion G (graphMap φ x) A ΓM ΓN = -A (tension φ ΓM ΓN x) := by
    unfold criterion tension
    rw [map_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    let v := axis i
    have h1 := ((hG.fderiv_right (m := 1) (by decide)).differentiable_one
      (graphMap φ x)).hasFDerivAt.comp x (hg x)
    have h2 := ((hφ.fderiv_right (m := 1) (by decide)).differentiable_one x).hasFDerivAt.clm_apply
      (hasFDerivAt_const v x)
    have hf := (h1.clm_apply ((hasFDerivAt_const v x).prodMk h2)).fderiv
    change fderiv ℝ (fun y => fderiv ℝ G (graphMap φ y) (v, fderiv ℝ φ y v)) x = _ at hf
    have he := (hfirst v).fderiv_eq (𝕜 := ℝ)
    rw [hf, fderiv_const_apply] at he
    have e : D (0, fderiv ℝ (fderiv ℝ φ) x v v) +
        fderiv ℝ (fderiv ℝ G) (graphMap φ x) (v,P v) (v,P v) = 0 := by
      simpa [B] using DFunLike.congr_fun he v
    dsimp only
    change _ - D _ = _
    rw [hvel,hsplit]
    change fderiv ℝ G _ _ + _ = 0 at e
    rw [hA] at e
    rw [eq_neg_of_add_eq_zero_right e]
    simp only [map_sub,map_add]
    abel
  rw [htotal, neg_eq_zero, map_eq_zero_iff A A.injective]
