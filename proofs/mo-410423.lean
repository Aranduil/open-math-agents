import OMAStatements.S_mo_410423
import Mathlib

namespace OMA.S_mo_410423

open scoped Matrix.Norms.Frobenius

noncomputable def cmap (n : ℕ) : Square n →ₗ[ℝ] Coordinates n where
  toFun M := WithLp.toLp 2 (fun p : Bool × (Fin n × Fin n) =>
    if p.1 then (M p.2.1 p.2.2).re else (M p.2.1 p.2.2).im)
  map_add' M N := by
    ext p; rcases p with ⟨b, i, j⟩; cases b <;> simp
  map_smul' r M := by
    ext p; rcases p with ⟨b, i, j⟩; cases b <;> simp

theorem frob_sq {n : ℕ} (M : Square n) : ‖M‖ ^ 2 = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  simp_rw [Real.rpow_two]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity)]
  norm_num

theorem cmap_norm {n : ℕ} (M : Square n) : ‖cmap n M‖ ^ 2 = ‖M‖ ^ 2 := by
  rw [frob_sq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [cmap, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ite_true, Bool.false_eq_true, ite_false]
  rw [Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

theorem finrank_square (n : ℕ) : Module.finrank ℝ (Square n) = n ^ 2 * 2 := by
  have : Module.finrank ℝ (Fin n → Fin n → ℂ) = n * (n * 2) := by
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]
  have h2 : Module.finrank ℝ (Square n) = Module.finrank ℝ (Fin n → Fin n → ℂ) := rfl
  rw [h2, this]; ring

open scoped ComplexStarModule in
theorem finrank_herm (n : ℕ) : Module.finrank ℝ (HermitianSpace n) = n ^ 2 := by
  let H := selfAdjoint.submodule ℝ (Square n)
  let Φ : (H × H) →ₗ[ℝ] Square n :=
    H.subtype.coprod ((((LinearMap.lsmul ℂ (Square n) Complex.I).restrictScalars ℝ)).comp H.subtype)
  have hre : ∀ x : H, ℜ (x : Square n) = ⟨(x : Square n), x.2⟩ := fun x =>
    LinearMap.congr_fun realPart_comp_subtype_selfAdjoint x
  have him : ∀ x : H, ℑ (x : Square n) = 0 := fun x =>
    LinearMap.congr_fun imaginaryPart_comp_subtype_selfAdjoint x
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, y⟩ h
    have h' : (x : Square n) + Complex.I • (y : Square n) = 0 := h
    have h1 := congrArg (fun a => (ℜ a : Square n)) h'
    have h2 := congrArg (fun a => (ℑ a : Square n)) h'
    simp only [map_add, realPart_I_smul, imaginaryPart_I_smul, hre, him, map_zero,
      neg_zero, AddSubgroup.coe_add, ZeroMemClass.coe_zero, add_zero, zero_add,
      AddSubgroup.coe_neg] at h1 h2
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  have hsurj : Function.Surjective Φ := by
    intro a
    exact ⟨(⟨(ℜ a : Square n), (ℜ a).2⟩, ⟨(ℑ a : Square n), (ℑ a).2⟩),
      realPart_add_I_smul_imaginaryPart a⟩
  have e := LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩
  have := e.finrank_eq
  rw [Module.finrank_prod, finrank_square] at this
  show Module.finrank ℝ H = n ^ 2
  omega

end OMA.S_mo_410423

theorem OMA.solution : type_of% @OMA.S_mo_410423.main := by
  intro n A B α β hα hβ
  refine ⟨OMA.S_mo_410423.finrank_herm n, ?_⟩
  open OMA.S_mo_410423 in
  let H := selfAdjoint.submodule ℝ (Square n)
  let com : Square n →ₗ[ℝ] Square n :=
    LinearMap.mulRight ℝ (B : Square n) - LinearMap.mulLeft ℝ (B : Square n)
  let L : HermitianSpace n →ₗ[ℝ] Residual n :=
    (WithLp.linearEquiv 2 ℝ (Coordinates n × Coordinates n)).symm ∘ₗ
      LinearMap.prod (Real.sqrt α • (cmap n ∘ₗ H.subtype))
        (Real.sqrt β • (cmap n ∘ₗ com ∘ₗ H.subtype))
  refine ⟨L, WithLp.toLp 2 (Real.sqrt α • cmap n (A : Square n), 0), fun X => ?_⟩
  rw [WithLp.prod_norm_sq_eq_of_L2]
  have e1 : (L X - WithLp.toLp 2 (Real.sqrt α • cmap n (A : Square n), 0)).fst =
      Real.sqrt α • cmap n ((X : Square n) - A) := by
    simp [L, H, map_sub, smul_sub]
  have e2 : (L X - WithLp.toLp 2 (Real.sqrt α • cmap n (A : Square n), 0)).snd =
      Real.sqrt β • cmap n ((X : Square n) * B - B * X) := by
    simp [L, H, com]
  rw [e1, e2, norm_smul, norm_smul, mul_pow, mul_pow, cmap_norm, cmap_norm]
  simp [Real.sq_sqrt hα.le, Real.sq_sqrt hβ.le]
