import OMAReductions.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1

-- Step opg-unsolvability-of-word-problem-for-2-knot-complements.R1.H2.R1.H1
-- Credit: @derek1403

namespace OMA.P_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H1

open OMA.S_opg_unsolvability_of_word_problem_for_2_knot_complements
open scoped Manifold ContDiff

noncomputable section

private def L : E3 →L[ℝ] E4 :=
  (EuclideanSpace.equiv _ ℝ).symm.toContinuousLinearMap.comp (.pi (Fin.snoc EuclideanSpace.proj 0))

private lemma L_inj : Function.Injective L := fun u v h => by
  ext j
  simpa [L] using congrArg (fun w : E4 => w j.castSucc) h

private def e : S2 → E4 := L ∘ Subtype.val

private def iota : C(Circle, ↥(Set.range e)ᶜ) where
  toFun z := ⟨WithLp.toLp 2 ![1 + (z : ℂ).re / 2, 0, 0, (z : ℂ).im / 2], by
    rintro ⟨v, hv⟩
    have h := fun i => congrArg (fun w : E4 => w i) hv
    have h0 : v.1 0 = 1 + (z : ℂ).re / 2 := h 0
    have h1 : v.1 1 = 0 := h 1
    have h2 : v.1 2 = 0 := h 2
    have hz := z.normSq_coe
    rw [Complex.normSq_apply, show (z : ℂ).im = 0 by linarith [show 0 = (z : ℂ).im / 2 from h 3]] at hz
    have hv' := EuclideanSpace.real_norm_sq_eq v.1
    simp [Fin.sum_univ_three, h0, h1, h2] at hv'
    nlinarith⟩
  continuous_toFun := by fun_prop

private def r (u : ↥(Set.range e)ᶜ) : ℂ :=
  Complex.equivRealProdCLM.symm (√(u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2) - 1, u.1 3)

private lemma r_ne (u) : r u ≠ 0 := by
  intro h0
  have hre : √(u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2) - 1 = 0 := congrArg Complex.re h0
  let v : E3 := WithLp.toLp 2 ![u.1 0, u.1 1, u.1 2]
  have hv : v ∈ Metric.sphere (0 : E3) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simpa [v, Fin.sum_univ_three, sub_eq_zero] using hre
  refine u.2 ⟨⟨v, hv⟩, ?_⟩
  ext i
  fin_cases i
  exacts [rfl, rfl, rfl, (congrArg Complex.im h0).symm]

private def retr : C(↥(Set.range e)ᶜ, Circle) where
  toFun u := ⟨r u / ‖r u‖, mem_sphere_zero_iff_norm.2 (by simp [r_ne])⟩
  continuous_toFun := by
    have : Continuous r := by unfold r; fun_prop
    exact (this.div (by fun_prop) (by simp [r_ne])).subtype_mk _

private lemma retr_iota (z : Circle) : retr (iota z) = z := by
  have h := (abs_le.1 ((Complex.abs_re_le_norm z).trans_eq z.norm_coe)).1
  have hr : r (iota z) = z / 2 := by
    apply Complex.ext
    · change √((1 + (z : ℂ).re / 2) ^ 2 + 0 ^ 2 + 0 ^ 2) - 1 = _
      simp [Real.sqrt_sq (show 0 ≤ 1 + (z : ℂ).re / 2 by linarith)]
    · exact (Complex.div_ofNat_im _ 2).symm
  apply Subtype.ext
  change r (iota z) / (‖r (iota z)‖ : ℂ) = z
  simp [hr, z.norm_coe]

end

end OMA.P_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1.H1 := by
  open OMA.P_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H1 CategoryTheory in
  have : (FundamentalGroupoid.map iota).Faithful :=
    .of_comp_eq (G := FundamentalGroupoid.map retr) (H := 𝟭 _) (by
      rw [← FundamentalGroupoid.map_comp, show retr.comp iota = .id _ from ContinuousMap.ext retr_iota,
        FundamentalGroupoid.map_id])
  let f : ℤ →+ AddSubgroup.zmultiples (2 * Real.pi) :=
    (zmultiplesHom ℝ _).codRestrict _ fun n => ⟨n, rfl⟩
  have hf : Function.Injective f := fun a b h =>
    smul_left_injective ℤ Real.two_pi_pos.ne' (congrArg Subtype.val h)
  let g := MulOpposite.opMulEquiv.trans
    (Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv ⟨0, Circle.exp_zero⟩).symm
  refine ⟨e, iota 1, ⟨L_inj.comp Subtype.val_injective, L.contMDiff.comp contMDiff_coe_sphere, fun x => ?_⟩,
    (FundamentalGroup.map iota 1).comp (g.toMonoidHom.comp (f.toMultiplicative.comp
      FreeGroup.mulEquivIntOfUnique.toMonoidHom)), ?_⟩
  · rw [e, mfderiv_comp x L.mdifferentiableAt (contMDiff_coe_sphere.mdifferentiableAt one_ne_zero), L.mfderiv_eq]
    exact L_inj.comp (mfderiv_coe_sphere_injective x)
  · exact (FundamentalGroupoid.map iota).map_injective.comp
      (g.injective.comp (hf.comp FreeGroup.mulEquivIntOfUnique.injective))
