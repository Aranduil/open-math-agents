import OMAStatements.S_mo_483720
import Mathlib

-- Problem: mo-483720
-- Upstream: https://mathoverflow.net/questions/483720
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_483720.main := by
  intro E _ _ _ H _ hsym hpos _ B hB K _ u hu
  let D (x : H.domain) : E := x.val + H x
  have sym (x z : H.domain) : inner ℂ (D x) z.val = inner ℂ x.val (D z) := by
    dsimp only [D]; rw [inner_add_left,inner_add_right,hsym]
  have pos (x : H.domain) : ‖x.val‖^2 ≤ (inner ℂ x.val (D x)).re := by
    dsimp only [D]; rw [inner_add_right,Complex.add_re,show (inner ℂ x.val x.val).re = ‖x.val‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) _]
    exact le_add_of_nonneg_right (hpos x)
  have proj (x : E) (y : K) :
      inner ℂ (K.starProjection x) y.val = inner ℂ x y.val := by
    rw [K.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr y.property]
  let T : K →ₗ[ℂ] K := LinearMap.codRestrict K
    (K.starProjection.toLinearMap.comp (B.toLinearMap.comp K.subtype))
    (fun _ => K.starProjection_apply_mem _)
  have inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨h,e⟩ := hB y
    let x : H.domain := ⟨B y,h⟩
    change D x = y.val at e
    have hp := pos x
    have hz : K.starProjection x.val = 0 := congrArg Subtype.val hy
    rw [e,← proj,hz,inner_zero_left] at hp
    have hx : x = 0 := Subtype.ext (by simpa using hp)
    rw [hx] at e
    exact Subtype.ext (by simpa [D] using e.symm)
  obtain ⟨y,hy⟩ := (LinearMap.injective_iff_surjective.mp inj) ⟨u,hu⟩
  have py : K.starProjection (B y) = u := congrArg Subtype.val hy
  obtain ⟨h,e⟩ := hB y
  let z : H.domain := ⟨B y,h⟩
  change D z = y.val at e
  have val (x : H.domain) (hx : K.starProjection x.val = u) :
      inner ℂ x.val (D z) = inner ℂ u y.val := by rw [e,← proj,hx]
  refine ⟨y,y.property,?_,py,⟨z,py,congrArg Complex.re (val z py)⟩,?_⟩
  · intro v hv hvu
    exact congrArg Subtype.val (inj (show T ⟨v,hv⟩ = T y from Subtype.ext (hvu.trans py.symm)))
  · intro x hx
    have a := (sq_nonneg _).trans (pos (x-z))
    have d : D (x-z) = D x - D z := by
      simp only [D,Submodule.coe_sub,H.map_sub]; abel
    change (inner ℂ u y.val).re ≤ (inner ℂ x.val (D x)).re
    rw [d,Submodule.coe_sub,inner_sub_left,inner_sub_right,inner_sub_right,
      val x hx,val z py,← sym z x,Complex.sub_re,Complex.sub_re,Complex.sub_re,
      show (inner ℂ (D z) x.val).re = (inner ℂ x.val (D z)).re from inner_re_symm (𝕜 := ℂ) (D z) x.val,val x hx] at a
    linarith
