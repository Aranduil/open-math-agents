/-
Proof of `wp-selberg-s-1-4-conjecture.R3.H1`:
Triviality of the residual spectrum on `(0, 1/4)` for principal congruence subgroups `Γ(N)`:
every smooth `Γ(N)`-invariant `L²` eigenfunction of `-y² Δ` with eigenvalue `0 < λ < 1/4`
is a Maass cusp form (its constant term vanishes at every cusp).

Author: Xavier Butler (with AI research assistance).
-/
import OMAReductions.R_wp_selberg_s_1_4_conjecture_R3
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries

namespace SelbergResidualSpectrumSub2

open scoped Real ContDiff MatrixGroups UpperHalfPlane
open Complex Filter MeasureTheory Topology Set

/- ==========================================================================
   Section 1: `Γ(N)` preliminaries and conformal invariance of `-y² Δ`
   ========================================================================== -/

section ConformalLaplacian

/-- Möbius action of `g : SL(2, ℤ)` as a function `ℂ → ℂ`. -/
private noncomputable def mobiusC (g : SL(2, ℤ)) (z : ℂ) : ℂ :=
  (((g 0 0 : ℤ) : ℂ) * z + ((g 0 1 : ℤ) : ℂ)) /
    (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ))

private lemma mobiusC_eq_smul (g : SL(2, ℤ)) (z : ℍ) :
    mobiusC g (z : ℂ) = ((g • z : ℍ) : ℂ) := by
  simp [mobiusC, UpperHalfPlane.specialLinearGroup_apply]

private lemma mobiusC_denom_ne_zero (g : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    ((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ) ≠ 0 := by
  let τ : ℍ := ⟨z, hz⟩
  simpa [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix] using
    UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ g) τ

private lemma mobiusC_im_eq (g : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    (mobiusC g z).im = z.im / Complex.normSq (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)) := by
  let τ : ℍ := ⟨z, hz⟩
  have h1 : mobiusC g (τ : ℂ) = ((g • τ : ℍ) : ℂ) := mobiusC_eq_smul g τ
  have h2 := UpperHalfPlane.im_smul_eq_div_normSq (Matrix.SpecialLinearGroup.mapGL ℝ g) τ
  have hdet : (Matrix.SpecialLinearGroup.mapGL ℝ g).det.val = 1 := by simp
  have hsm : (g • τ : ℍ) = (Matrix.SpecialLinearGroup.mapGL ℝ g) • τ := rfl
  rw [h1, hsm]
  simpa [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix, hdet, τ] using h2

private lemma mobiusC_im_pos (g : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    0 < (mobiusC g z).im := by
  rw [mobiusC_im_eq g hz]
  exact div_pos hz (Complex.normSq_pos.mpr (mobiusC_denom_ne_zero g hz))

private lemma hasDerivAt_mobiusC (g : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (mobiusC g) ((((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)) ^ 2)⁻¹ z := by
  have hd : ((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ) ≠ 0 := mobiusC_denom_ne_zero g hz
  have hnum : HasDerivAt (fun w : ℂ => ((g 0 0 : ℤ) : ℂ) * w + ((g 0 1 : ℤ) : ℂ))
      ((g 0 0 : ℤ) : ℂ) z := by
    simpa using ((hasDerivAt_id z).const_mul ((g 0 0 : ℤ) : ℂ)).add_const ((g 0 1 : ℤ) : ℂ)
  have hden : HasDerivAt (fun w : ℂ => ((g 1 0 : ℤ) : ℂ) * w + ((g 1 1 : ℤ) : ℂ))
      ((g 1 0 : ℤ) : ℂ) z := by
    simpa using ((hasDerivAt_id z).const_mul ((g 1 0 : ℤ) : ℂ)).add_const ((g 1 1 : ℤ) : ℂ)
  have hq := hnum.div hden hd
  have hdetZ : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.2
    rw [Matrix.det_fin_two] at h
    exact h
  have hdetC : ((g 0 0 : ℤ) : ℂ) * ((g 1 1 : ℤ) : ℂ) -
      ((g 0 1 : ℤ) : ℂ) * ((g 1 0 : ℤ) : ℂ) = 1 := by
    exact_mod_cast hdetZ
  have hsimp : (((g 0 0 : ℤ) : ℂ) * (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)) -
      (((g 0 0 : ℤ) : ℂ) * z + ((g 0 1 : ℤ) : ℂ)) * ((g 1 0 : ℤ) : ℂ)) /
      (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)) ^ 2 =
      ((((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)) ^ 2)⁻¹ := by
    have hnum_eq : ((g 0 0 : ℤ) : ℂ) * (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)) -
        (((g 0 0 : ℤ) : ℂ) * z + ((g 0 1 : ℤ) : ℂ)) * ((g 1 0 : ℤ) : ℂ) = 1 := by
      linear_combination hdetC
    rw [hnum_eq, one_div]
  rw [hsimp] at hq
  exact hq

private lemma contDiffOn_mobiusC (g : SL(2, ℤ)) :
    ContDiffOn ℂ ∞ (mobiusC g) {z : ℂ | 0 < z.im} := by
  have h1 : ContDiffOn ℂ ∞ (fun z : ℂ => ((g 0 0 : ℤ) : ℂ) * z + ((g 0 1 : ℤ) : ℂ))
      {z : ℂ | 0 < z.im} := (contDiffOn_const.mul contDiffOn_id).add contDiffOn_const
  have h2 : ContDiffOn ℂ ∞ (fun z : ℂ => ((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ))
      {z : ℂ | 0 < z.im} := (contDiffOn_const.mul contDiffOn_id).add contDiffOn_const
  exact h1.div h2 fun z hz => mobiusC_denom_ne_zero g hz

private lemma contDiffOn_comp_mobiusC {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (g : SL(2, ℤ)) :
    ContDiffOn ℝ ∞ (fun z : ℂ => f (mobiusC g z)) {z : ℂ | 0 < z.im} := by
  have hgR : ContDiffOn ℝ ∞ (mobiusC g) {z : ℂ | 0 < z.im} :=
    (contDiffOn_mobiusC g).restrict_scalars ℝ
  exact hf.comp hgR fun z hz => mobiusC_im_pos g hz

/-- Second directional derivative of a smooth function along `v` equals `iteratedFDeriv ℝ 2 f z ![v, v]`. -/
private lemma iteratedFDeriv_two_apply_eq_deriv2 {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) (v : ℂ) :
    iteratedFDeriv ℝ 2 f z ![v, v] = deriv (deriv (fun t : ℝ => f (z + (t : ℝ) • v))) 0 := by
  have hline : ContDiff ℝ 2 (fun t : ℝ => z + (t : ℝ) • v) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hd1 : (deriv (fun s : ℝ => f (z + (s : ℝ) • v))) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ => fderiv ℝ f (z + (t : ℝ) • v) v) := by
    have hcont : ContinuousAt (fun t : ℝ => z + (t : ℝ) • v) 0 := hline.continuous.continuousAt
    have hnhds : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), DifferentiableAt ℝ f (z + (t : ℝ) • v) := by
      have hf1 : ContDiffAt ℝ 1 f z := hf.of_le (by norm_num)
      have hopen : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 1 f y := hf1.eventually (by norm_num)
      have h0 : z + ((0 : ℝ) : ℝ) • v = z := by simp
      have hev := hcont.eventually (h0.symm ▸ hopen)
      exact hev.mono fun t ht => ht.differentiableAt (by norm_num)
    exact hnhds.mono fun t ht => by
      have hlt : HasDerivAt (fun s : ℝ => z + (s : ℝ) • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add z
      exact (ht.hasFDerivAt.comp_hasDerivAt t hlt).deriv
  rw [hd1.deriv_eq]
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) z := by
    have h1 := hf.fderiv_right (m := 1) (by norm_num)
    exact h1.differentiableAt (by norm_num)
  have hlt0 : HasDerivAt (fun t : ℝ => z + (t : ℝ) • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hcomp : HasDerivAt (fun t : ℝ => fderiv ℝ f (z + (t : ℝ) • v) v)
      ((fderiv ℝ (fderiv ℝ f) z v) v) 0 := by
    have hf'0 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) (z + ((0 : ℝ) : ℝ) • v) := by
      simpa using hf'.hasFDerivAt
    have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ f (z + (t : ℝ) • v))
        (fderiv ℝ (fderiv ℝ f) z v) 0 := hf'0.comp_hasDerivAt 0 hlt0
    exact (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp_hasDerivAt 0 h1
  rw [hcomp.deriv, iteratedFDeriv_two_apply]
  rfl

/-- Conformal invariance of the 2D Laplacian: for holomorphic `h` and `C²` `f`,
`Δ (f ∘ h) z = ‖deriv h z‖ ^ 2 • (Δ f) (h z)`. -/
private lemma laplacian_comp_holomorphic {f h : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f (h z)) (hh : ContDiffAt ℂ 2 h z) :
    Laplacian.laplacian (f ∘ h) z = ‖deriv h z‖ ^ 2 • Laplacian.laplacian f (h z) := by
  have hhR : ContDiffAt ℝ 2 h z := hh.restrict_scalars ℝ
  have hfh : ContDiffAt ℝ 2 (f ∘ h) z := hf.comp z hhR
  have h1 : ∀ v : ℂ, iteratedFDeriv ℝ 2 (f ∘ h) z ![v, v] =
      iteratedFDeriv ℝ 2 f (h z) ![fderiv ℝ h z v, fderiv ℝ h z v] +
      fderiv ℝ f (h z) (iteratedFDeriv ℝ 2 h z ![v, v]) := by
    intro v
    have h0 : z + ((0 : ℝ) : ℝ) • v = z := by simp
    have hcont_l : ContinuousAt (fun t : ℝ => z + (t : ℝ) • v) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hfh_line : (deriv (fun s : ℝ => f (h (z + (s : ℝ) • v)))) =ᶠ[𝓝 (0 : ℝ)]
        (fun t : ℝ => fderiv ℝ f (h (z + (t : ℝ) • v))
          (deriv (fun s : ℝ => h (z + (s : ℝ) • v)) t)) := by
      have hh_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), DifferentiableAt ℝ h (z + (t : ℝ) • v) := by
        have hopen : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 1 h y :=
          (hhR.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by norm_num)
        exact (hcont_l.eventually (h0.symm ▸ hopen)).mono fun t ht =>
          ht.differentiableAt (by norm_num)
      have hf_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), DifferentiableAt ℝ f (h (z + (t : ℝ) • v)) := by
        have hopen : ∀ᶠ y in 𝓝 (h z), ContDiffAt ℝ 1 f y :=
          (hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by norm_num)
        have hcomp_c : ContinuousAt (fun t : ℝ => h (z + (t : ℝ) • v)) 0 :=
          ContinuousAt.comp (g := h) (f := fun t : ℝ => z + (t : ℝ) • v)
            (by simpa [h0] using hhR.continuousAt) hcont_l
        have h0h : h (z + ((0 : ℝ) : ℝ) • v) = h z := by simp
        exact (hcomp_c.eventually (h0h.symm ▸ hopen)).mono fun t ht =>
          ht.differentiableAt (by norm_num)
      filter_upwards [hh_ev, hf_ev] with t hht hft
      have hlt : HasDerivAt (fun s : ℝ => z + (s : ℝ) • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add z
      have hhl : HasDerivAt (fun s : ℝ => h (z + (s : ℝ) • v)) (fderiv ℝ h (z + (t : ℝ) • v) v) t :=
        hht.hasFDerivAt.comp_hasDerivAt t hlt
      rw [hhl.deriv]
      exact (hft.hasFDerivAt.comp_hasDerivAt t hhl).deriv
    rw [iteratedFDeriv_two_apply_eq_deriv2 hfh v, iteratedFDeriv_two_apply_eq_deriv2 hhR v]
    change deriv (deriv (fun t : ℝ => f (h (z + (t : ℝ) • v)))) 0 = _
    rw [hfh_line.deriv_eq]
    have hlt0 : HasDerivAt (fun t : ℝ => z + (t : ℝ) • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    have hhl0 : HasDerivAt (fun t : ℝ => h (z + (t : ℝ) • v)) (fderiv ℝ h z v) 0 := by
      have hh0 : HasFDerivAt h (fderiv ℝ h z) (z + ((0 : ℝ) : ℝ) • v) := by
        simpa [h0] using (hhR.differentiableAt (by norm_num)).hasFDerivAt
      exact hh0.comp_hasDerivAt 0 hlt0
    have hF1 : HasDerivAt (fun t : ℝ => fderiv ℝ f (h (z + (t : ℝ) • v)))
        (fderiv ℝ (fderiv ℝ f) (h z) (fderiv ℝ h z v)) 0 := by
      have hf' : DifferentiableAt ℝ (fderiv ℝ f) (h z) :=
        (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have hf'0 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (h z)) (h (z + ((0 : ℝ) : ℝ) • v)) := by
        simpa [h0] using hf'.hasFDerivAt
      exact hf'0.comp_hasDerivAt 0 hhl0
    have hF2 : HasDerivAt (fun t : ℝ => deriv (fun s : ℝ => h (z + (s : ℝ) • v)) t)
        (deriv (deriv (fun s : ℝ => h (z + (s : ℝ) • v))) 0) 0 := by
      have hh' : DifferentiableAt ℝ (fderiv ℝ h) z :=
        (hhR.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have hev : (deriv (fun s : ℝ => h (z + (s : ℝ) • v))) =ᶠ[𝓝 (0 : ℝ)]
          (fun t : ℝ => fderiv ℝ h (z + (t : ℝ) • v) v) := by
        have hopen : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 1 h y :=
          (hhR.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by norm_num)
        exact (hcont_l.eventually (h0.symm ▸ hopen)).mono fun t ht => by
          have hlt : HasDerivAt (fun s : ℝ => z + (s : ℝ) • v) v t := by
            simpa using ((hasDerivAt_id t).smul_const v).const_add z
          exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hlt).deriv
      have hdiff_rhs : HasDerivAt (fun t : ℝ => fderiv ℝ h (z + (t : ℝ) • v) v)
          ((fderiv ℝ (fderiv ℝ h) z v) v) 0 := by
        have hh'0 : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) z) (z + ((0 : ℝ) : ℝ) • v) := by
          simpa [h0] using hh'.hasFDerivAt
        have h' : HasDerivAt (fun t : ℝ => fderiv ℝ h (z + (t : ℝ) • v))
            (fderiv ℝ (fderiv ℝ h) z v) 0 := hh'0.comp_hasDerivAt 0 hlt0
        exact (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp_hasDerivAt 0 h'
      have hdiff_lhs := hdiff_rhs.congr_of_eventuallyEq hev
      exact hdiff_lhs.deriv ▸ hdiff_lhs
    have hprod := hF1.clm_apply hF2
    rw [hprod.deriv]
    have hd0 : deriv (fun s : ℝ => h (z + (s : ℝ) • v)) 0 = fderiv ℝ h z v := hhl0.deriv
    rw [hd0, iteratedFDeriv_two_apply]
    simp
  -- Holomorphic `h` is harmonic: `iteratedFDeriv ℝ 2 h z ![1, 1] + iteratedFDeriv ℝ 2 h z ![I, I] = 0`
  have hharm : iteratedFDeriv ℝ 2 h z ![1, 1] + iteratedFDeriv ℝ 2 h z ![I, I] = 0 := by
    have hC1 : ∀ v w : ℂ, iteratedFDeriv ℝ 2 h z ![v, w] =
        iteratedFDeriv ℂ 2 h z ![v, w] := by
      intro v w
      rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
      have hh' : DifferentiableAt ℂ (fderiv ℂ h) z :=
        (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have hev : (fderiv ℝ h) =ᶠ[𝓝 z] (fun u => (fderiv ℂ h u).restrictScalars ℝ) := by
        have hopen : ∀ᶠ y in 𝓝 z, ContDiffAt ℂ 1 h y :=
          (hh.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by norm_num)
        exact hopen.mono fun u hu =>
          ((hu.differentiableAt (by norm_num)).hasFDerivAt.restrictScalars ℝ).fderiv
      rw [hev.fderiv_eq]
      let L : (ℂ →L[ℂ] ℂ) →L[ℝ] (ℂ →L[ℝ] ℂ) :=
        LinearMap.mkContinuous
          { toFun := fun T => T.restrictScalars ℝ
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
          1 fun T => by
            rw [one_mul]
            exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x => T.le_opNorm x
      have hcomp : HasFDerivAt (fun u => (fderiv ℂ h u).restrictScalars ℝ)
          (L.comp ((fderiv ℂ (fderiv ℂ h) z).restrictScalars ℝ)) z :=
        L.hasFDerivAt.comp z (hh'.hasFDerivAt.restrictScalars ℝ)
      rw [hcomp.fderiv]
      rfl
    rw [hC1 1 1, hC1 I I]
    have hI2 : iteratedFDeriv ℂ 2 h z ![I, I] = (I * I) • iteratedFDeriv ℂ 2 h z ![1, 1] := by
      have hmap : ![I, I] = fun k : Fin 2 => I • (![1, 1] : Fin 2 → ℂ) k := by
        ext k; fin_cases k <;> simp
      rw [hmap, (iteratedFDeriv ℂ 2 h z).map_smul_univ]
      simp
    rw [hI2, I_mul_I]
    simp
  -- Compute `fderiv ℝ h z v = deriv h z * v`
  have hfd : ∀ v : ℂ, fderiv ℝ h z v = deriv h z * v := by
    intro v
    have hC := (hh.differentiableAt (by norm_num)).hasDerivAt
    have hR := (hC.hasFDerivAt.restrictScalars ℝ).fderiv
    rw [hR]
    simp [mul_comm]
  -- Evaluate `B(w, w) + B(I * w, I * w) = ‖w‖^2 • (B(1, 1) + B(I, I))` for any bilinear `B`
  let w : ℂ := deriv h z
  have hB : iteratedFDeriv ℝ 2 f (h z) ![w, w] +
      iteratedFDeriv ℝ 2 f (h z) ![w * I, w * I] =
      ‖w‖ ^ 2 • (iteratedFDeriv ℝ 2 f (h z) ![1, 1] + iteratedFDeriv ℝ 2 f (h z) ![I, I]) := by
    let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := fderiv ℝ (fderiv ℝ f) (h z)
    have h11 : iteratedFDeriv ℝ 2 f (h z) ![1, 1] = B 1 1 :=
      iteratedFDeriv_two_apply f (h z) ![1, 1]
    have hII : iteratedFDeriv ℝ 2 f (h z) ![I, I] = B I I :=
      iteratedFDeriv_two_apply f (h z) ![I, I]
    have hww : iteratedFDeriv ℝ 2 f (h z) ![w, w] = B w w :=
      iteratedFDeriv_two_apply f (h z) ![w, w]
    have hwIwI : iteratedFDeriv ℝ 2 f (h z) ![w * I, w * I] = B (w * I) (w * I) :=
      iteratedFDeriv_two_apply f (h z) ![w * I, w * I]
    rw [h11, hII, hww, hwIwI]
    let a : ℝ := w.re
    let b : ℝ := w.im
    have hw_eq : w = a • (1 : ℂ) + b • I := by
      apply Complex.ext <;> simp [a, b]
    have hwI_eq : w * I = (-b) • (1 : ℂ) + a • I := by
      apply Complex.ext <;> simp [a, b]
    have hnorm : ‖w‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [a, b]
      ring
    rw [hnorm, hwI_eq, hw_eq]
    simp only [map_add, add_apply, map_smul, smul_apply,
      smul_add, add_smul, smul_smul]
    module
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  dsimp only
  rw [h1 1, h1 I, hfd 1, hfd I, mul_one]
  calc (iteratedFDeriv ℝ 2 f (h z) ![w, w] + fderiv ℝ f (h z) (iteratedFDeriv ℝ 2 h z ![1, 1])) +
      (iteratedFDeriv ℝ 2 f (h z) ![w * I, w * I] + fderiv ℝ f (h z) (iteratedFDeriv ℝ 2 h z ![I, I]))
      = (iteratedFDeriv ℝ 2 f (h z) ![w, w] + iteratedFDeriv ℝ 2 f (h z) ![w * I, w * I]) +
        fderiv ℝ f (h z) (iteratedFDeriv ℝ 2 h z ![1, 1] + iteratedFDeriv ℝ 2 h z ![I, I]) := by
        rw [map_add]; abel
    _ = ‖w‖ ^ 2 • (iteratedFDeriv ℝ 2 f (h z) ![1, 1] + iteratedFDeriv ℝ 2 f (h z) ![I, I]) := by
        rw [hB, hharm, map_zero, add_zero]

/-- The hyperbolic Laplacian `-y² Δ` commutes with every Möbius transformation `g : SL(2, ℤ)`. -/
private lemma hypLaplacian_comp_mobiusC {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (g : SL(2, ℤ)) (z : ℍ) :
    (-(z.im ^ 2)) • Laplacian.laplacian (fun w => f (mobiusC g w)) (z : ℂ) =
      (-((g • z : ℍ).im ^ 2)) • Laplacian.laplacian f ((g • z : ℍ) : ℂ) := by
  have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hle2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hfz : ContDiffAt ℝ 2 f (mobiusC g (z : ℂ)) :=
    (hf.contDiffAt (hopen.mem_nhds (mobiusC_im_pos g z.im_pos))).of_le hle2
  have hgz : ContDiffAt ℂ 2 (mobiusC g) (z : ℂ) :=
    ((contDiffOn_mobiusC g).contDiffAt (hopen.mem_nhds z.im_pos)).of_le hle2
  have hcomp := laplacian_comp_holomorphic hfz hgz
  have hderiv : deriv (mobiusC g) (z : ℂ) =
      ((((g 1 0 : ℤ) : ℂ) * (z : ℂ) + ((g 1 1 : ℤ) : ℂ)) ^ 2)⁻¹ :=
    (hasDerivAt_mobiusC g z.im_pos).deriv
  have him : (g • z : ℍ).im =
      z.im * ‖deriv (mobiusC g) (z : ℂ)‖ := by
    have h1 := mobiusC_im_eq g z.im_pos
    rw [mobiusC_eq_smul g z] at h1
    change ((g • z : ℍ) : ℂ).im = ((z : ℂ).im) * ‖deriv (mobiusC g) (z : ℂ)‖
    rw [h1, hderiv, norm_inv, norm_pow, Complex.normSq_eq_norm_sq, div_eq_mul_inv]
  change (-(z.im ^ 2)) • Laplacian.laplacian (f ∘ mobiusC g) (z : ℂ) = _
  rw [hcomp, smul_smul, mobiusC_eq_smul g z, him]
  congr 1
  ring

private lemma gamma_le_of_dvd {M N : ℕ} (h : M ∣ N) :
    CongruenceSubgroup.Gamma N ≤ CongruenceSubgroup.Gamma M := by
  intro γ hγ
  rw [CongruenceSubgroup.Gamma_mem] at hγ ⊢
  let φ : ZMod N →+* ZMod M := ZMod.castHom h (ZMod M)
  have hcast : ∀ a : ℤ, (a : ZMod M) = φ (a : ZMod N) := fun a => by simp [φ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcast, hγ.1, map_one]
  · rw [hcast, hγ.2.1, map_zero]
  · rw [hcast, hγ.2.2.1, map_zero]
  · rw [hcast, hγ.2.2.2, map_one]

private lemma T_pow_mem_gamma (N : ℕ) :
    ModularGroup.T ^ N ∈ CongruenceSubgroup.Gamma N := by
  have hpow : ∀ k : ℕ, (ModularGroup.T ^ k : SL(2, ℤ)) 0 0 = 1 ∧
      (ModularGroup.T ^ k : SL(2, ℤ)) 0 1 = (k : ℤ) ∧
      (ModularGroup.T ^ k : SL(2, ℤ)) 1 0 = 0 ∧
      (ModularGroup.T ^ k : SL(2, ℤ)) 1 1 = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hmul : ∀ i j : Fin 2,
          ((ModularGroup.T ^ (k + 1) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i j =
          ((ModularGroup.T ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i 0 *
            (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 0 j +
          ((ModularGroup.T ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i 1 *
            (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 1 j := by
        intro i j
        rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      have hT00 : (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 := by simp [ModularGroup.T]
      have hT01 : (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 1 := by simp [ModularGroup.T]
      have hT10 : (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by simp [ModularGroup.T]
      have hT11 : (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by simp [ModularGroup.T]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hmul 0 0, ih.1, ih.2.1, hT00, hT10]; ring
      · rw [hmul 0 1, ih.1, ih.2.1, hT01, hT11]; push_cast; ring
      · rw [hmul 1 0, ih.2.2.1, ih.2.2.2, hT00, hT10]; ring
      · rw [hmul 1 1, ih.2.2.1, ih.2.2.2, hT01, hT11]; ring
  rw [CongruenceSubgroup.Gamma_mem]
  have hN := hpow N
  simp [hN.1, hN.2.1, hN.2.2.1, hN.2.2.2]

private lemma periodic_of_gamma_inv {N : ℕ} {f : ℂ → ℂ}
    (hinv : ∀ (γ : CongruenceSubgroup.Gamma N) (z : ℍ),
      f (((γ : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (y : ℝ) (hy : 0 < y) (x : ℝ) :
    f ((x + (N : ℝ) : ℝ) + (y : ℂ) * I) = f ((x : ℂ) + (y : ℂ) * I) := by
  let z : ℍ := ⟨(x : ℂ) + (y : ℂ) * I, by simp [hy]⟩
  have hT := hinv ⟨ModularGroup.T ^ N, T_pow_mem_gamma N⟩ z
  have hsmul : (((ModularGroup.T ^ N : SL(2, ℤ)) • z : ℍ) : ℂ) =
      ((x + (N : ℝ) : ℝ) : ℂ) + (y : ℂ) * I := by
    have hpow : ∀ k : ℕ, (((ModularGroup.T ^ k : SL(2, ℤ)) • z : ℍ) : ℂ) =
        (z : ℂ) + (k : ℂ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_smul]
        have h1 : ((ModularGroup.T • ((ModularGroup.T ^ k : SL(2, ℤ)) • z) : ℍ) : ℂ) =
            (((ModularGroup.T ^ k : SL(2, ℤ)) • z : ℍ) : ℂ) + 1 := by
          rw [← mobiusC_eq_smul]
          simp [mobiusC, ModularGroup.T]
        rw [h1, ih]
        push_cast
        ring
    rw [hpow N]
    simp only [z, ofReal_add, ofReal_natCast]
    ring
  rw [← hsmul]
  exact hT

end ConformalLaplacian

/- ==========================================================================
   Section 2: Constant-term ODE `-y² φ'' = λ φ` and `L²` decay ⇒ `φ(y) = B y^{1-s}`
   ========================================================================== -/

section ConstantTermODE

/-- Solution of the Euler ODE `-y² φ''(y) = s(1-s) φ(y)` on `(0, ∞)` for `s ≠ 1/2`. -/
private lemma euler_ode_solution {φ : ℝ → ℂ} {s : ℝ} (hs : 1 / 2 < s)
    (hdiff : ContDiffOn ℝ 2 φ (Ioi 0))
    (hode : ∀ y : ℝ, 0 < y → (-(y ^ 2)) • deriv (deriv φ) y = (s * (1 - s)) • φ y) :
    ∃ A B : ℂ, ∀ y : ℝ, 0 < y →
      φ y = A * ((y ^ s : ℝ) : ℂ) + B * ((y ^ (1 - s) : ℝ) : ℂ) := by
  let ψ : ℝ → ℂ := fun t => φ (Real.exp t)
  have hψ_smooth : ContDiff ℝ 2 ψ := by
    refine hdiff.comp_contDiff Real.contDiff_exp fun t => Real.exp_pos t
  have hψ1 : ∀ t : ℝ, deriv ψ t = (Real.exp t : ℝ) • deriv φ (Real.exp t) := by
    intro t
    have h1 : DifferentiableAt ℝ φ (Real.exp t) :=
      (hdiff.contDiffAt (isOpen_Ioi.mem_nhds (Real.exp_pos t))).differentiableAt (by norm_num)
    have hcomp := h1.hasDerivAt.scomp t (Real.hasDerivAt_exp t)
    exact hcomp.deriv
  have hψ2 : ∀ t : ℝ, deriv (deriv ψ) t =
      deriv ψ t - (s * (1 - s)) • ψ t := by
    intro t
    have hderiv_eq : deriv ψ = fun u : ℝ => (Real.exp u : ℝ) • deriv φ (Real.exp u) :=
      funext hψ1
    have hφ' : DifferentiableAt ℝ (deriv φ) (Real.exp t) := by
      have hcd := hdiff.contDiffAt (isOpen_Ioi.mem_nhds (Real.exp_pos t))
      exact (hcd.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have h1 : HasDerivAt (fun u : ℝ => Real.exp u) (Real.exp t) t := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun u : ℝ => deriv φ (Real.exp u))
        ((Real.exp t : ℝ) • deriv (deriv φ) (Real.exp t)) t :=
      hφ'.hasDerivAt.scomp t h1
    have hsm : HasDerivAt (fun u : ℝ => (Real.exp u : ℝ) • deriv φ (Real.exp u))
        ((Real.exp t : ℝ) • ((Real.exp t : ℝ) • deriv (deriv φ) (Real.exp t)) +
          (Real.exp t : ℝ) • deriv φ (Real.exp t)) t :=
      h1.smul h2
    rw [hderiv_eq, hsm.deriv, smul_smul, ← sq]
    have hode_t := hode (Real.exp t) (Real.exp_pos t)
    have hneg : (Real.exp t ^ 2) • deriv (deriv φ) (Real.exp t) =
        -((s * (1 - s)) • φ (Real.exp t)) := by
      rw [← hode_t, neg_smul, neg_neg]
    rw [hneg]
    dsimp only [ψ]
    rw [sub_eq_add_neg]
    abel
  have hψ'_diff : Differentiable ℝ (deriv ψ) := hψ_smooth.differentiable_deriv_two
  let u : ℝ → ℂ := fun t => (Real.exp (-s * t) : ℝ) • (deriv ψ t - (1 - s) • ψ t)
  have hu_deriv : ∀ t : ℝ, deriv u t = 0 := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (-s * x)) ((-s) * Real.exp (-s * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-s)).exp
    have hψ_d : HasDerivAt ψ (deriv ψ t) t :=
      (hψ_smooth.differentiable (by norm_num)).differentiableAt.hasDerivAt
    have hψ'_d : HasDerivAt (deriv ψ) (deriv (deriv ψ) t) t :=
      hψ'_diff.differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => deriv ψ x - (1 - s) • ψ x)
        (deriv (deriv ψ) t - (1 - s) • deriv ψ t) t :=
      hψ'_d.sub (hψ_d.const_smul (1 - s))
    have hprod : HasDerivAt u
        (Real.exp (-s * t) • (deriv (deriv ψ) t - (1 - s) • deriv ψ t) +
          ((-s) * Real.exp (-s * t)) • (deriv ψ t - (1 - s) • ψ t)) t :=
      h1.smul h2
    rw [hprod.deriv, hψ2 t]
    simp only [Complex.real_smul]
    push_cast
    ring
  have hu_const : ∀ t : ℝ, u t = u 0 := by
    intro t
    have hdiff_u : Differentiable ℝ u := by
      have h1 : Differentiable ℝ (fun x : ℝ => Real.exp (-s * x)) := by fun_prop
      have h3 : Differentiable ℝ ψ := hψ_smooth.differentiable (by norm_num)
      exact h1.smul (hψ'_diff.sub (h3.const_smul (1 - s)))
    exact is_const_of_deriv_eq_zero hdiff_u hu_deriv t 0
  let C₁ : ℂ := u 0
  have h1st : ∀ t : ℝ, deriv ψ t - (1 - s) • ψ t = (Real.exp (s * t) : ℝ) • C₁ := by
    intro t
    have h : u t = C₁ := hu_const t
    simp only [u] at h
    have hmul := congr_arg (fun z : ℂ => (Real.exp (s * t) : ℝ) • z) h
    simp only [smul_smul, ← Real.exp_add] at hmul
    have h0 : s * t + -s * t = 0 := by ring
    simpa [h0] using hmul
  let A : ℂ := ((2 * s - 1 : ℝ)⁻¹ : ℝ) • C₁
  let v : ℝ → ℂ := fun t =>
    (Real.exp (-(1 - s) * t) : ℝ) • ψ t - (Real.exp ((2 * s - 1) * t) : ℝ) • A
  have hv_deriv : ∀ t : ℝ, deriv v t = 0 := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (-(1 - s) * x))
        ((-(1 - s)) * Real.exp (-(1 - s) * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-(1 - s))).exp
    have hψ_d : HasDerivAt ψ (deriv ψ t) t :=
      (hψ_smooth.differentiable (by norm_num)).differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => (Real.exp ((2 * s - 1) * x) : ℝ) • A)
        (((2 * s - 1) * Real.exp ((2 * s - 1) * t) : ℝ) • A) t := by
      have he : HasDerivAt (fun x : ℝ => Real.exp ((2 * s - 1) * x))
          ((2 * s - 1) * Real.exp ((2 * s - 1) * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (2 * s - 1)).exp
      exact he.smul_const A
    have hsub : HasDerivAt v
        (Real.exp (-(1 - s) * t) • deriv ψ t +
          ((-(1 - s)) * Real.exp (-(1 - s) * t)) • ψ t -
          (((2 * s - 1) * Real.exp ((2 * s - 1) * t) : ℝ) • A)) t :=
      (h1.smul hψ_d).sub h2
    rw [hsub.deriv]
    have h2s : (2 * s - 1 : ℝ) ≠ 0 := by linarith
    have hexp : Real.exp (-(1 - s) * t) * Real.exp (s * t) = Real.exp ((2 * s - 1) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hstep : (Real.exp (-(1 - s) * t) : ℝ) • (deriv ψ t - (1 - s) • ψ t) =
        (Real.exp ((2 * s - 1) * t) : ℝ) • C₁ := by
      rw [h1st t, smul_smul, hexp]
    have hA_eq : (((2 * s - 1) * Real.exp ((2 * s - 1) * t) : ℝ) • A) =
        (Real.exp ((2 * s - 1) * t) : ℝ) • C₁ := by
      simp only [A, smul_smul]
      congr 1
      field_simp [h2s]
    rw [hA_eq]
    have hcomb : Real.exp (-(1 - s) * t) • deriv ψ t +
        ((-(1 - s)) * Real.exp (-(1 - s) * t)) • ψ t =
        Real.exp (-(1 - s) * t) • (deriv ψ t - (1 - s) • ψ t) := by
      simp only [Complex.real_smul]; push_cast; ring
    rw [hcomb, hstep, sub_self]
  have hv_const : ∀ t : ℝ, v t = v 0 := by
    intro t
    have hdiff_v : Differentiable ℝ v := by
      have h1 : Differentiable ℝ (fun x : ℝ => Real.exp (-(1 - s) * x)) := by fun_prop
      have h2 : Differentiable ℝ ψ := hψ_smooth.differentiable (by norm_num)
      have h3 : Differentiable ℝ (fun x : ℝ => Real.exp ((2 * s - 1) * x)) := by fun_prop
      exact (h1.smul h2).sub (h3.smul_const A)
    exact is_const_of_deriv_eq_zero hdiff_v hv_deriv t 0
  refine ⟨A, v 0, fun y hy => ?_⟩
  have h := hv_const (Real.log y)
  simp only [v] at h
  have hmul := congr_arg (fun z : ℂ => (Real.exp ((1 - s) * Real.log y) : ℝ) • z) h
  have hψ_log : ψ (Real.log y) = φ y := by simp [ψ, Real.exp_log hy]
  rw [hψ_log] at hmul
  have hexp0 : (1 - s) * Real.log y + -(1 - s) * Real.log y = 0 := by ring
  have hexp1 : (1 - s) * Real.log y + (2 * s - 1) * Real.log y = s * Real.log y := by ring
  have hrpow1 : Real.exp (s * Real.log y) = y ^ s := by
    rw [Real.rpow_def_of_pos hy, mul_comm]
  have hrpow2 : Real.exp ((1 - s) * Real.log y) = y ^ (1 - s) := by
    rw [Real.rpow_def_of_pos hy, mul_comm]
  have hleft : (Real.exp ((1 - s) * Real.log y) : ℝ) •
      ((Real.exp (-(1 - s) * Real.log y) : ℝ) • φ y -
        (Real.exp ((2 * s - 1) * Real.log y) : ℝ) • A) =
      φ y - ((y ^ s : ℝ) : ℂ) * A := by
    rw [smul_sub, smul_smul, smul_smul, ← Real.exp_add, ← Real.exp_add, hexp0, hexp1,
      Real.exp_zero, one_smul, hrpow1, Complex.real_smul]
  rw [hleft, hrpow2, Complex.real_smul] at hmul
  linear_combination hmul

/-- Constant term at `∞` of a `Γ(N)`-invariant smooth function. -/
private noncomputable def constTerm (N : ℕ) (f : ℂ → ℂ) (y : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..(N : ℝ), f ((x : ℂ) + (y : ℂ) * I)

/-- `constTerm N f` is `C²` on `(0, ∞)` and satisfies `-y² φ'' = λ φ`. -/
private lemma constTerm_contDiff_and_ode {N : ℕ} {f : ℂ → ℂ} {lam : ℝ}
    (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (hper : ∀ y : ℝ, 0 < y → ∀ x : ℝ, f ((x + (N : ℝ) : ℝ) + (y : ℂ) * I) = f ((x : ℂ) + (y : ℂ) * I))
    (heig : ∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = lam • f (z : ℂ)) :
    ContDiffOn ℝ 2 (constTerm N f) (Ioi 0) ∧
    ∀ y : ℝ, 0 < y →
      (-(y ^ 2)) • deriv (deriv (constTerm N f)) y = lam • constTerm N f y := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  -- Partial derivatives in `y` (`I`-direction) and `x` (`1`-direction)
  let fy : ℂ → ℂ := fun z => fderiv ℝ f z I
  let fyy : ℂ → ℂ := fun z => iteratedFDeriv ℝ 2 f z ![I, I]
  let fx : ℂ → ℂ := fun z => fderiv ℝ f z 1
  let fxx : ℂ → ℂ := fun z => iteratedFDeriv ℝ 2 f z ![1, 1]
  have hle2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hfy_cont : ContinuousOn fy {z : ℂ | 0 < z.im} := by
    have h1 : ContinuousOn (fderiv ℝ f) {z : ℂ | 0 < z.im} :=
      (hf.continuousOn_fderivWithin hopen.uniqueDiffOn (by simp)).congr fun z hz =>
        (fderivWithin_of_isOpen hopen hz).symm
    exact (ContinuousLinearMap.apply ℝ ℂ I).continuous.comp_continuousOn h1
  have hfyy_cont : ContinuousOn fyy {z : ℂ | 0 < z.im} := by
    have h1 : ContinuousOn (iteratedFDeriv ℝ 2 f) {z : ℂ | 0 < z.im} :=
      (hf.continuousOn_iteratedFDerivWithin (m := 2) hle2 hopen.uniqueDiffOn).congr
        fun z hz => (iteratedFDerivWithin_of_isOpen 2 hopen hz).symm
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℂ) ℂ ![I, I]).continuous.comp_continuousOn h1
  -- Differentiate under the integral sign on compact `[0, N]`
  have hdiff1 : ∀ y : ℝ, 0 < y →
      HasDerivAt (constTerm N f) (∫ x in (0 : ℝ)..(N : ℝ), fy ((x : ℂ) + (y : ℂ) * I)) y := by
    intro y hy
    let s : Set ℝ := Ioo (y / 2) (2 * y)
    have hs : s ∈ 𝓝 y := Ioo_mem_nhds (by linarith) (by linarith)
    let K : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) ''
      (uIcc (0 : ℝ) (N : ℝ) ×ˢ Icc (y / 2) (2 * y))
    have hK_comp : IsCompact K :=
      (isCompact_uIcc.prod isCompact_Icc).image (by fun_prop)
    have hK_sub : K ⊆ {z : ℂ | 0 < z.im} := by
      rintro _ ⟨⟨a, b⟩, ⟨_, hb⟩, rfl⟩
      simp only [mem_ofPred_eq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
        mul_zero, add_zero, zero_add]
      linarith [hb.1]
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn (hfy_cont.mono hK_sub)
    have hF_meas : ∀ᶠ (y' : ℝ) in 𝓝 y, AEStronglyMeasurable (fun x : ℝ => f ((x : ℂ) + (y' : ℂ) * I))
        (volume.restrict (uIoc (0 : ℝ) (N : ℝ))) := by
      filter_upwards [hs] with y' hy'
      have hy'_pos : 0 < y' := by linarith [hy'.1]
      refine (hf.continuousOn.comp (by fun_prop : ContinuousOn (fun x : ℝ => (x : ℂ) + (y' : ℂ) * I) _)
        (fun x _ => by simp [hy'_pos])).aestronglyMeasurable measurableSet_uIoc
    have hF_int : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (y : ℂ) * I)) volume (0 : ℝ) (N : ℝ) :=
      (hf.continuousOn.comp (by fun_prop : ContinuousOn (fun x : ℝ => (x : ℂ) + (y : ℂ) * I) _)
        (fun x _ => by simp [hy])).intervalIntegrable
    have hF'_meas : AEStronglyMeasurable (fun x : ℝ => fy ((x : ℂ) + (y : ℂ) * I))
        (volume.restrict (uIoc (0 : ℝ) (N : ℝ))) :=
      (hfy_cont.comp (by fun_prop : ContinuousOn (fun x : ℝ => (x : ℂ) + (y : ℂ) * I) _)
        (fun x _ => by simp [hy])).aestronglyMeasurable measurableSet_uIoc
    have hbound : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) (N : ℝ) → ∀ y' ∈ Metric.ball y (y / 2),
        ‖fy ((x : ℂ) + (y' : ℂ) * I)‖ ≤ M := by
      refine ae_of_all _ fun x hx y' hy' => hM _ ⟨(x, y'), ⟨uIoc_subset_uIcc hx, ?_⟩, rfl⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy'
      exact ⟨by linarith, by linarith⟩
    have hderiv_pt : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) (N : ℝ) → ∀ y' ∈ Metric.ball y (y / 2),
        HasDerivAt (fun t : ℝ => f ((x : ℂ) + (t : ℂ) * I)) (fy ((x : ℂ) + (y' : ℂ) * I)) y' := by
      refine ae_of_all _ fun x _ y' hy' => ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy'
      have hy'_pos : 0 < y' := by linarith
      have hf_diff : DifferentiableAt ℝ f ((x : ℂ) + (y' : ℂ) * I) :=
        (hf.contDiffAt (hopen.mem_nhds (by simp [hy'_pos]))).differentiableAt (by simp)
      have hline : HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * I) I y' := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := y')).mul_const I).const_add (x : ℂ)
      exact hf_diff.hasFDerivAt.comp_hasDerivAt y' hline
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds y (half_pos hy)) hF_meas hF_int hF'_meas hbound
      intervalIntegrable_const hderiv_pt).2
  have hdiff2 : ∀ y : ℝ, 0 < y →
      HasDerivAt (fun t : ℝ => ∫ x in (0 : ℝ)..(N : ℝ), fy ((x : ℂ) + (t : ℂ) * I))
        (∫ x in (0 : ℝ)..(N : ℝ), fyy ((x : ℂ) + (y : ℂ) * I)) y := by
    intro y hy
    let s : Set ℝ := Ioo (y / 2) (2 * y)
    have hs : s ∈ 𝓝 y := Ioo_mem_nhds (by linarith) (by linarith)
    let K : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) ''
      (uIcc (0 : ℝ) (N : ℝ) ×ˢ Icc (y / 2) (2 * y))
    have hK_comp : IsCompact K := (isCompact_uIcc.prod isCompact_Icc).image (by fun_prop)
    have hK_sub : K ⊆ {z : ℂ | 0 < z.im} := by
      rintro _ ⟨⟨a, b⟩, ⟨_, hb⟩, rfl⟩
      simp only [mem_ofPred_eq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
        mul_zero, add_zero, zero_add]
      linarith [hb.1]
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn (hfyy_cont.mono hK_sub)
    have hF_meas : ∀ᶠ (y' : ℝ) in 𝓝 y, AEStronglyMeasurable (fun x : ℝ => fy ((x : ℂ) + (y' : ℂ) * I))
        (volume.restrict (uIoc (0 : ℝ) (N : ℝ))) := by
      filter_upwards [hs] with y' hy'
      have hy'_pos : 0 < y' := by linarith [hy'.1]
      refine (hfy_cont.comp (by fun_prop : ContinuousOn (fun x : ℝ => (x : ℂ) + (y' : ℂ) * I) _)
        (fun x _ => by simp [hy'_pos])).aestronglyMeasurable measurableSet_uIoc
    have hF_int : IntervalIntegrable (fun x : ℝ => fy ((x : ℂ) + (y : ℂ) * I)) volume (0 : ℝ) (N : ℝ) :=
      (hfy_cont.comp (by fun_prop : ContinuousOn (fun x : ℝ => (x : ℂ) + (y : ℂ) * I) _)
        (fun x _ => by simp [hy])).intervalIntegrable
    have hF'_meas : AEStronglyMeasurable (fun x : ℝ => fyy ((x : ℂ) + (y : ℂ) * I))
        (volume.restrict (uIoc (0 : ℝ) (N : ℝ))) :=
      (hfyy_cont.comp (by fun_prop : ContinuousOn (fun x : ℝ => (x : ℂ) + (y : ℂ) * I) _)
        (fun x _ => by simp [hy])).aestronglyMeasurable measurableSet_uIoc
    have hbound : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) (N : ℝ) → ∀ y' ∈ Metric.ball y (y / 2),
        ‖fyy ((x : ℂ) + (y' : ℂ) * I)‖ ≤ M := by
      refine ae_of_all _ fun x hx y' hy' => hM _ ⟨(x, y'), ⟨uIoc_subset_uIcc hx, ?_⟩, rfl⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy'
      exact ⟨by linarith, by linarith⟩
    have hderiv_pt : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) (N : ℝ) → ∀ y' ∈ Metric.ball y (y / 2),
        HasDerivAt (fun t : ℝ => fy ((x : ℂ) + (t : ℂ) * I)) (fyy ((x : ℂ) + (y' : ℂ) * I)) y' := by
      refine ae_of_all _ fun x _ y' hy' => ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy'
      have hy'_pos : 0 < y' := by linarith
      have hcd : ContDiffAt ℝ 2 f ((x : ℂ) + (y' : ℂ) * I) :=
        (hf.contDiffAt (hopen.mem_nhds (by simp [hy'_pos]))).of_le hle2
      have hf' : DifferentiableAt ℝ (fderiv ℝ f) ((x : ℂ) + (y' : ℂ) * I) :=
        (hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have hline : HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * I) I y' := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := y')).mul_const I).const_add (x : ℂ)
      have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ f ((x : ℂ) + (t : ℂ) * I))
          (fderiv ℝ (fderiv ℝ f) ((x : ℂ) + (y' : ℂ) * I) I) y' :=
        hf'.hasFDerivAt.comp_hasDerivAt y' hline
      have h2 := (ContinuousLinearMap.apply ℝ ℂ I).hasFDerivAt.comp_hasDerivAt y' h1
      show HasDerivAt (fun t : ℝ => fderiv ℝ f ((x : ℂ) + (t : ℂ) * I) I)
        (iteratedFDeriv ℝ 2 f ((x : ℂ) + (y' : ℂ) * I) ![I, I]) y'
      rw [iteratedFDeriv_two_apply]
      exact h2
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds y (half_pos hy)) hF_meas hF_int hF'_meas hbound
      intervalIntegrable_const hderiv_pt).2
  have hderiv1_eq : EqOn (deriv (constTerm N f))
      (fun y : ℝ => ∫ x in (0 : ℝ)..(N : ℝ), fy ((x : ℂ) + (y : ℂ) * I)) (Ioi 0) :=
    fun y hy => (hdiff1 y hy).deriv
  have hderiv2_eq : ∀ y : ℝ, 0 < y →
      deriv (deriv (constTerm N f)) y = ∫ x in (0 : ℝ)..(N : ℝ), fyy ((x : ℂ) + (y : ℂ) * I) := by
    intro y hy
    have hev : deriv (constTerm N f) =ᶠ[𝓝 y]
        (fun t : ℝ => ∫ x in (0 : ℝ)..(N : ℝ), fy ((x : ℂ) + (t : ℂ) * I)) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hy) hderiv1_eq
    rw [hev.deriv_eq, (hdiff2 y hy).deriv]
  have hfyy_int_cont : ContinuousOn (fun y : ℝ => ∫ x in (0 : ℝ)..(N : ℝ), fyy ((x : ℂ) + (y : ℂ) * I))
      (Ioi 0) := by
    intro y hy
    have hy0 : 0 < y := hy
    let K : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) ''
      (uIcc (0 : ℝ) (N : ℝ) ×ˢ Icc (y / 2) (2 * y))
    have hK_comp : IsCompact K := (isCompact_uIcc.prod isCompact_Icc).image (by fun_prop)
    have hK_sub : K ⊆ {z : ℂ | 0 < z.im} := by
      rintro _ ⟨⟨a, b⟩, ⟨_, hb⟩, rfl⟩
      simp only [mem_ofPred_eq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
        mul_zero, add_zero, zero_add]
      linarith [hb.1]
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn (hfyy_cont.mono hK_sub)
    have hcont_at : ContinuousAt (fun t : ℝ => ∫ x in (0 : ℝ)..(N : ℝ), fyy ((x : ℂ) + (t : ℂ) * I)) y := by
      refine intervalIntegral.continuousAt_of_dominated_interval
        (bound := fun _ => M) ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [Ioo_mem_nhds (by linarith : y / 2 < y) (by linarith : y < 2 * y)] with t ht
        have ht0 : 0 < t := by linarith [ht.1]
        exact (hfyy_cont.comp (by fun_prop : ContinuousOn (fun x : ℝ => (x : ℂ) + (t : ℂ) * I) _)
          (fun x _ => by simp [ht0])).aestronglyMeasurable measurableSet_uIoc
      · filter_upwards [Ioo_mem_nhds (by linarith : y / 2 < y) (by linarith : y < 2 * y)] with t ht
        exact ae_of_all _ fun x hx => hM _ ⟨(x, t), ⟨uIoc_subset_uIcc hx, ht.1.le, ht.2.le⟩, rfl⟩
      · refine ae_of_all _ fun x _ => ?_
        have hcomp : ContinuousAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * I) y := by fun_prop
        exact (hfyy_cont.continuousAt (hopen.mem_nhds (by simp [hy0]))).comp hcomp
    exact hcont_at.continuousWithinAt
  have hcont2 : ContDiffOn ℝ 2 (constTerm N f) (Ioi 0) := by
    have h2eq : (2 : WithTop ℕ∞) = 1 + 1 := rfl
    rw [h2eq, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun y hy => (hdiff1 y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have h1eq : (1 : WithTop ℕ∞) = 0 + 1 := rfl
    rw [h1eq, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun y hy => ?_, by simp, ?_⟩
    · have hev : deriv (constTerm N f) =ᶠ[𝓝 y]
          (fun t : ℝ => ∫ x in (0 : ℝ)..(N : ℝ), fy ((x : ℂ) + (t : ℂ) * I)) :=
        Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hy) hderiv1_eq
      exact ((hdiff2 y hy).congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
    · rw [contDiffOn_zero]
      exact hfyy_int_cont.congr fun y hy => hderiv2_eq y hy
  refine ⟨hcont2, fun y hy => ?_⟩
  rw [hderiv2_eq y hy]
  -- Show `∫_0^N fxx(x + i y) dx = 0` by FTC and `N`-periodicity
  have hfxx_cont : ContinuousOn fxx {z : ℂ | 0 < z.im} := by
    have h1 : ContinuousOn (iteratedFDeriv ℝ 2 f) {z : ℂ | 0 < z.im} :=
      (hf.continuousOn_iteratedFDerivWithin (m := 2) hle2 hopen.uniqueDiffOn).congr
        fun z hz => (iteratedFDerivWithin_of_isOpen 2 hopen hz).symm
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℂ) ℂ ![1, 1]).continuous.comp_continuousOn h1
  have hfx_int0 : ∫ x in (0 : ℝ)..(N : ℝ), fxx ((x : ℂ) + (y : ℂ) * I) = 0 := by
    have hderiv_fx : ∀ x ∈ uIcc (0 : ℝ) (N : ℝ),
        HasDerivAt (fun t : ℝ => fx ((t : ℂ) + (y : ℂ) * I)) (fxx ((x : ℂ) + (y : ℂ) * I)) x := by
      intro x _
      have hcd : ContDiffAt ℝ 2 f ((x : ℂ) + (y : ℂ) * I) :=
        (hf.contDiffAt (hopen.mem_nhds (by simp [hy]))).of_le hle2
      have hf' : DifferentiableAt ℝ (fderiv ℝ f) ((x : ℂ) + (y : ℂ) * I) :=
        (hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have hline : HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * I) 1 x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
      have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ f ((t : ℂ) + (y : ℂ) * I))
          (fderiv ℝ (fderiv ℝ f) ((x : ℂ) + (y : ℂ) * I) 1) x :=
        hf'.hasFDerivAt.comp_hasDerivAt x hline
      have h2 := (ContinuousLinearMap.apply ℝ ℂ 1).hasFDerivAt.comp_hasDerivAt x h1
      show HasDerivAt (fun t : ℝ => fderiv ℝ f ((t : ℂ) + (y : ℂ) * I) 1)
        (iteratedFDeriv ℝ 2 f ((x : ℂ) + (y : ℂ) * I) ![1, 1]) x
      rw [iteratedFDeriv_two_apply]
      exact h2
    have hfxx_int : IntervalIntegrable (fun x : ℝ => fxx ((x : ℂ) + (y : ℂ) * I)) volume (0 : ℝ) (N : ℝ) :=
      (hfxx_cont.comp (by fun_prop : ContinuousOn (fun x : ℝ => (x : ℂ) + (y : ℂ) * I) _)
        (fun x _ => by simp [hy])).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_fx hfxx_int]
    have hfx_per : fx (((N : ℝ) : ℂ) + (y : ℂ) * I) = fx (((0 : ℝ) : ℂ) + (y : ℂ) * I) := by
      have hd0 : HasDerivAt (fun t : ℝ => f ((t : ℂ) + (y : ℂ) * I))
          (fx (((0 : ℝ) : ℂ) + (y : ℂ) * I)) 0 := by
        have hfd : DifferentiableAt ℝ f (((0 : ℝ) : ℂ) + (y : ℂ) * I) :=
          (hf.contDiffAt (hopen.mem_nhds (by simp [hy]))).differentiableAt (by simp)
        have hl : HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * I) 1 0 := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).add_const ((y : ℂ) * I)
        exact hfd.hasFDerivAt.comp_hasDerivAt 0 hl
      have hdN : HasDerivAt (fun t : ℝ => f (((t + (N : ℝ) : ℝ) : ℂ) + (y : ℂ) * I))
          (fx (((N : ℝ) : ℂ) + (y : ℂ) * I)) 0 := by
        have hfd : DifferentiableAt ℝ f (((0 + (N : ℝ) : ℝ) : ℂ) + (y : ℂ) * I) :=
          (hf.contDiffAt (hopen.mem_nhds (by simp [hy]))).differentiableAt (by simp)
        have hl : HasDerivAt (fun t : ℝ => ((t + (N : ℝ) : ℝ) : ℂ) + (y : ℂ) * I) 1 0 := by
          have h1 : HasDerivAt (fun t : ℝ => t + (N : ℝ)) 1 0 := (hasDerivAt_id (0 : ℝ)).add_const (N : ℝ)
          simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h1).add_const ((y : ℂ) * I)
        have h2 := hfd.hasFDerivAt.comp_hasDerivAt 0 hl
        change HasDerivAt (fun t : ℝ => f (((t + (N : ℝ) : ℝ) : ℂ) + (y : ℂ) * I))
          (fx (((0 + (N : ℝ) : ℝ) : ℂ) + (y : ℂ) * I)) 0 at h2
        rwa [zero_add] at h2
      have heq_fn : (fun t : ℝ => f (((t + (N : ℝ) : ℝ) : ℂ) + (y : ℂ) * I)) =
          (fun t : ℝ => f ((t : ℂ) + (y : ℂ) * I)) := funext (hper y hy)
      rw [heq_fn] at hdN
      exact hdN.unique hd0
    rw [hfx_per, sub_self]
  have hint_xx : IntervalIntegrable (fun x : ℝ => fxx ((x : ℂ) + (y : ℂ) * I)) volume (0 : ℝ) (N : ℝ) :=
    (hfxx_cont.comp (by fun_prop : ContinuousOn (fun x : ℝ => (x : ℂ) + (y : ℂ) * I) _)
      (fun x _ => by simp [hy])).intervalIntegrable
  have hint_yy : IntervalIntegrable (fun x : ℝ => fyy ((x : ℂ) + (y : ℂ) * I)) volume (0 : ℝ) (N : ℝ) :=
    (hfyy_cont.comp (by fun_prop : ContinuousOn (fun x : ℝ => (x : ℂ) + (y : ℂ) * I) _)
      (fun x _ => by simp [hy])).intervalIntegrable
  calc (-(y ^ 2)) • ∫ x in (0 : ℝ)..(N : ℝ), fyy ((x : ℂ) + (y : ℂ) * I)
      = (-(y ^ 2)) • ((∫ x in (0 : ℝ)..(N : ℝ), fxx ((x : ℂ) + (y : ℂ) * I)) +
          (∫ x in (0 : ℝ)..(N : ℝ), fyy ((x : ℂ) + (y : ℂ) * I))) := by rw [hfx_int0, zero_add]
    _ = ∫ x in (0 : ℝ)..(N : ℝ), (-(y ^ 2)) • (fxx ((x : ℂ) + (y : ℂ) * I) + fyy ((x : ℂ) + (y : ℂ) * I)) := by
        rw [← intervalIntegral.integral_add hint_xx hint_yy, ← intervalIntegral.integral_smul]
    _ = ∫ x in (0 : ℝ)..(N : ℝ), lam • f ((x : ℂ) + (y : ℂ) * I) := by
        refine intervalIntegral.integral_congr fun x _ => ?_
        let z : ℍ := ⟨(x : ℂ) + (y : ℂ) * I, by simp [hy]⟩
        have hz_im : z.im = y := by simp [z]
        have he := heig z
        rw [hz_im, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane] at he
        simpa [fxx, fyy, z] using he
    _ = lam • constTerm N f y := by
        rw [intervalIntegral.integral_smul]; rfl

private lemma mobiusC_mul (g₁ g₂ : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    mobiusC (g₁ * g₂) z = mobiusC g₁ (mobiusC g₂ z) := by
  let τ : ℍ := ⟨z, hz⟩
  have h1 : mobiusC (g₁ * g₂) (τ : ℂ) = (((g₁ * g₂) • τ : ℍ) : ℂ) := mobiusC_eq_smul (g₁ * g₂) τ
  have h2 : mobiusC g₁ (mobiusC g₂ (τ : ℂ)) = ((g₁ • (g₂ • τ) : ℍ) : ℂ) := by
    rw [mobiusC_eq_smul g₂ τ, mobiusC_eq_smul g₁ (g₂ • τ)]
  rw [h1, h2, mul_smul]

private lemma gamma_inv_comp_mobiusC {N : ℕ} {f : ℂ → ℂ}
    (hinv : ∀ (γ : CongruenceSubgroup.Gamma N) (z : ℍ),
      f (((γ : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (g : SL(2, ℤ)) :
    ∀ (γ : CongruenceSubgroup.Gamma N) (z : ℍ),
      f (mobiusC g (((γ : SL(2, ℤ)) • z : ℍ) : ℂ)) = f (mobiusC g (z : ℂ)) := by
  intro γ z
  have hconj : g * (γ : SL(2, ℤ)) * g⁻¹ ∈ CongruenceSubgroup.Gamma N :=
    (CongruenceSubgroup.Gamma_normal N).conj_mem (γ : SL(2, ℤ)) γ.2 g
  have h1 := hinv ⟨g * (γ : SL(2, ℤ)) * g⁻¹, hconj⟩ (g • z)
  have hact : (g * (γ : SL(2, ℤ)) * g⁻¹) • (g • z) = g • ((γ : SL(2, ℤ)) • z) := by
    rw [← mul_smul, ← mul_smul]
    simp [mul_assoc]
  rw [hact] at h1
  rw [mobiusC_eq_smul g ((γ : SL(2, ℤ)) • z), mobiusC_eq_smul g z]
  exact h1

/-- Transfer `L²` integrability on `ModularGroup.fd` to the upper strip `[-1/2, 1/2] × (1, ∞)`. -/
private lemma lintegral_strip_lt_top {f : ℂ → ℂ} (hf : ContinuousOn f {z : ℂ | 0 < z.im})
    (hL2 : IntegrableOn (fun z : ℍ => ‖f (z : ℂ)‖ ^ 2) ModularGroup.fd) :
    ∫⁻ p : ℝ × ℝ in (Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Ioi (1 : ℝ)),
      ENNReal.ofReal (‖f ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 / p.2 ^ 2) < ⊤ := by
  let S : Set (ℝ × ℝ) := Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Ioi (1 : ℝ)
  have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Ioi
  let e : ℂ ≃ᵐ ℝ × ℝ := Complex.measurableEquivRealProd
  have he_symm : ∀ p : ℝ × ℝ, e.symm p = (p.1 : ℂ) + (p.2 : ℂ) * I := fun p => by
    apply Complex.ext <;> simp [e]
  have hmp : MeasurePreserving e.symm volume volume :=
    Complex.volume_preserving_equiv_real_prod.symm
  have hsub : e.symm '' S ⊆ UpperHalfPlane.coe '' ModularGroup.fd := by
    rintro z ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    have hy0 : 0 < y := lt_trans zero_lt_one hy
    have hz_eq : e.symm (x, y) = (x : ℂ) + (y : ℂ) * I := he_symm (x, y)
    let τ : ℍ := ⟨e.symm (x, y), by rw [hz_eq]; simp [hy0]⟩
    refine ⟨τ, ?_, rfl⟩
    change 1 ≤ Complex.normSq (τ : ℂ) ∧ |(τ : ℂ).re| ≤ 1 / 2
    have hre : (τ : ℂ).re = x := by simp [τ, hz_eq]
    have him : (τ : ℂ).im = y := by simp [τ, hz_eq]
    refine ⟨?_, ?_⟩
    · rw [Complex.normSq_apply, hre, him]
      have hy1 : 1 < y := hy
      nlinarith [sq_nonneg x, hy1.le]
    · rw [hre, abs_le]
      exact hx
  have hmp_coe : MeasurePreserving UpperHalfPlane.coe
      (volume.comap UpperHalfPlane.coe) (volume.restrict (Set.range UpperHalfPlane.coe)) :=
    ⟨UpperHalfPlane.measurable_coe, by rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]⟩
  have hfd_meas : MeasurableSet ModularGroup.fd := by
    have h1 : IsClosed {z : ℍ | 1 ≤ Complex.normSq (z : ℂ)} :=
      isClosed_le continuous_const (Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe)
    have h2 : IsClosed {z : ℍ | |(z : ℂ).re| ≤ 1 / 2} :=
      isClosed_le (continuous_abs.comp (Complex.continuous_re.comp UpperHalfPlane.continuous_coe))
        continuous_const
    exact (h1.inter h2).measurableSet
  let gC : ℂ → ENNReal := fun z => ENNReal.ofReal (‖f z‖ ^ 2 / z.im ^ 2)
  have hstep1 : ∫⁻ p in S, ENNReal.ofReal (‖f ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 / p.2 ^ 2) =
      ∫⁻ z in e.symm '' S, gC z := by
    have hcongr : ∫⁻ p in S, ENNReal.ofReal (‖f ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 / p.2 ^ 2) =
        ∫⁻ p in S, gC (e.symm p) := by
      refine setLIntegral_congr_fun hS_meas fun p _ => ?_
      simp [gC, he_symm p]
    rw [hcongr, ← hmp.setLIntegral_comp_emb e.symm.measurableEmbedding]
  have hstep2 : ∫⁻ z in e.symm '' S, gC z ≤ ∫⁻ z in UpperHalfPlane.coe '' ModularGroup.fd, gC z :=
    lintegral_mono_set hsub
  have hstep3 : ∫⁻ z in UpperHalfPlane.coe '' ModularGroup.fd, gC z =
      ∫⁻ τ in ModularGroup.fd, ENNReal.ofReal (‖f (τ : ℂ)‖ ^ 2) ∂(volume : Measure ℍ) := by
    have hdens : (volume : Measure ℍ) = (volume.comap UpperHalfPlane.coe).withDensity
        fun z => (((1 / NNReal.mk z.im z.im_pos.le : NNReal) ^ 2 : NNReal) : ENNReal) :=
      UpperHalfPlane.volume_def
    have hdens_meas : Measurable
        (fun z : ℍ => (((1 / NNReal.mk z.im z.im_pos.le : NNReal) ^ 2 : NNReal) : ENNReal)) := by
      refine Measurable.coe_nnreal_ennreal ?_
      refine Measurable.pow_const ?_ 2
      exact measurable_const.div (UpperHalfPlane.continuous_im.measurable.subtype_mk)
    have hfn_meas : Measurable (fun τ : ℍ => ENNReal.ofReal (‖f (τ : ℂ)‖ ^ 2)) := by
      refine Measurable.ennreal_ofReal ?_
      have hcomp : Continuous (fun τ : ℍ => f (τ : ℂ)) :=
        hf.comp_continuous UpperHalfPlane.continuous_coe fun τ => τ.im_pos
      exact ((hcomp.norm).pow 2).measurable
    rw [hdens, setLIntegral_withDensity_eq_setLIntegral_mul _ hdens_meas hfn_meas hfd_meas]
    have hsub_rng : UpperHalfPlane.coe '' ModularGroup.fd ⊆ Set.range UpperHalfPlane.coe :=
      Set.image_subset_range _ _
    rw [← Set.inter_eq_self_of_subset_left hsub_rng, ← Measure.restrict_restrict'
      UpperHalfPlane.measurableEmbedding_coe.measurableSet_range,
      ← hmp_coe.setLIntegral_comp_emb UpperHalfPlane.measurableEmbedding_coe]
    refine setLIntegral_congr_fun hfd_meas fun τ _ => ?_
    simp only [gC, div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg _), Pi.mul_apply]
    rw [mul_comm]
    congr 1
    rw [ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr (sq_nonneg _))]
    congr 1
    ext
    simp [sq]
  have hlt : ∫⁻ τ in ModularGroup.fd, ENNReal.ofReal (‖f (τ : ℂ)‖ ^ 2) ∂(volume : Measure ℍ) < ⊤ := by
    have h1 := hL2.2
    rw [HasFiniteIntegral] at h1
    refine lt_of_le_of_lt (le_of_eq ?_) h1
    refine setLIntegral_congr_fun hfd_meas fun τ _ => ?_
    rw [Real.enorm_eq_ofReal (sq_nonneg _)]
  rw [hstep1]
  exact lt_of_le_of_lt (hstep2.trans_eq hstep3) hlt

/-- Elementary Cauchy–Schwarz bound for interval integrals `∫_a^b h(x) dx` (`a ≤ b`). -/
private lemma norm_integral_sq_le {a b : ℝ} (hab : a ≤ b) {h : ℝ → ℂ}
    (hh : ContinuousOn h (Icc a b)) :
    ‖∫ x in a..b, h x‖ ^ 2 ≤ (b - a) * ∫ x in a..b, ‖h x‖ ^ 2 := by
  have hint_n : IntervalIntegrable (fun x => ‖h x‖) volume a b :=
    (hh.norm).intervalIntegrable_of_Icc hab
  have hint_n2 : IntervalIntegrable (fun x => ‖h x‖ ^ 2) volume a b :=
    ((hh.norm).pow 2).intervalIntegrable_of_Icc hab
  have hnorm_le : ‖∫ x in a..b, h x‖ ≤ ∫ x in a..b, ‖h x‖ :=
    intervalIntegral.norm_integral_le_integral_norm hab
  by_cases hlen : b - a = 0
  · have hba : b = a := by linarith
    subst hba
    simp
  have hpos : 0 < b - a := lt_of_le_of_ne (sub_nonneg.mpr hab) (Ne.symm hlen)
  let c : ℝ := (∫ x in a..b, ‖h x‖) / (b - a)
  have hnonneg : 0 ≤ ∫ x in a..b, (‖h x‖ - c) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun x _ => sq_nonneg _
  have hexpand : ∫ x in a..b, (‖h x‖ - c) ^ 2 =
      (∫ x in a..b, ‖h x‖ ^ 2) - 2 * c * (∫ x in a..b, ‖h x‖) + c ^ 2 * (b - a) := by
    have hfun : (fun x => (‖h x‖ - c) ^ 2) = fun x => ‖h x‖ ^ 2 - (2 * c) * ‖h x‖ + c ^ 2 := by
      ext x; ring
    rw [hfun, intervalIntegral.integral_add (hint_n2.sub (hint_n.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hint_n2 (hint_n.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp [smul_eq_mul, mul_comm]
  rw [hexpand] at hnonneg
  have hsq : (∫ x in a..b, ‖h x‖) ^ 2 ≤ (b - a) * ∫ x in a..b, ‖h x‖ ^ 2 := by
    have hmul : 0 ≤ (b - a) * ((∫ x in a..b, ‖h x‖ ^ 2) - 2 * c * (∫ x in a..b, ‖h x‖) + c ^ 2 * (b - a)) :=
      mul_nonneg hpos.le hnonneg
    have halg : (b - a) * ((∫ x in a..b, ‖h x‖ ^ 2) - 2 * c * (∫ x in a..b, ‖h x‖) + c ^ 2 * (b - a)) =
        (b - a) * (∫ x in a..b, ‖h x‖ ^ 2) - (∫ x in a..b, ‖h x‖) ^ 2 := by
      simp only [c]
      field_simp [hpos.ne']
      ring
    linarith
  have hle2 : ‖∫ x in a..b, h x‖ ^ 2 ≤ (∫ x in a..b, ‖h x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  exact hle2.trans hsq

/-- The cusp coefficient `B_g = φ_g(1)` of `f` at cusp `g • ∞`. -/
private noncomputable def cuspCoeff (N : ℕ) (f : ℂ → ℂ) (g : SL(2, ℤ)) : ℂ :=
  constTerm N (fun z => f (mobiusC g z)) 1

/-- Under `L²` integrability and `0 < lam < 1/4` (`s = (1 + √(1 - 4 lam))/2 ∈ (1/2, 1)`),
the `y^s` term vanishes and `constTerm N (f ∘ g) y = cuspCoeff N f g * y^(1 - s)`. -/
private lemma constTerm_eq_cuspCoeff_mul {N : ℕ} {f : ℂ → ℂ} {lam : ℝ}
    (_hlam0 : 0 < lam) (hlam1 : lam < 1 / 4)
    (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (hinv : ∀ (γ : CongruenceSubgroup.Gamma N) (z : ℍ),
      f (((γ : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (hL2 : ∀ g : SL(2, ℤ),
      IntegrableOn (fun z : ℍ => ‖f ((g • z : ℍ) : ℂ)‖ ^ 2) ModularGroup.fd)
    (heig : ∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = lam • f (z : ℂ))
    (g : SL(2, ℤ)) :
    let s : ℝ := (1 + Real.sqrt (1 - 4 * lam)) / 2
    ∀ y : ℝ, 0 < y →
      constTerm N (fun z => f (mobiusC g z)) y =
        cuspCoeff N f g * ((y ^ (1 - s) : ℝ) : ℂ) := by
  intro s
  have hs_gt : 1 / 2 < s := by
    have hsqrt : 0 < Real.sqrt (1 - 4 * lam) := Real.sqrt_pos.mpr (by linarith)
    dsimp only [s]
    linarith
  have hs_eq : s * (1 - s) = lam := by
    have hsq : Real.sqrt (1 - 4 * lam) ^ 2 = 1 - 4 * lam := Real.sq_sqrt (by linarith)
    dsimp only [s]
    nlinarith
  let fg : ℂ → ℂ := fun z => f (mobiusC g z)
  have hfg_smooth : ContDiffOn ℝ ∞ fg {z : ℂ | 0 < z.im} := contDiffOn_comp_mobiusC hf g
  have hfg_inv : ∀ (γ : CongruenceSubgroup.Gamma N) (z : ℍ),
      fg (((γ : SL(2, ℤ)) • z : ℍ) : ℂ) = fg (z : ℂ) := gamma_inv_comp_mobiusC hinv g
  have hfg_per : ∀ y : ℝ, 0 < y → ∀ x : ℝ,
      fg ((x + (N : ℝ) : ℝ) + (y : ℂ) * I) = fg ((x : ℂ) + (y : ℂ) * I) :=
    periodic_of_gamma_inv hfg_inv
  have hfg_eig : ∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian fg (z : ℂ) = lam • fg (z : ℂ) := by
    intro z
    rw [hypLaplacian_comp_mobiusC hf g z, heig (g • z), ← mobiusC_eq_smul g z]
  have ⟨hcd2, hode⟩ := constTerm_contDiff_and_ode hfg_smooth hfg_per hfg_eig
  have hode_s : ∀ y : ℝ, 0 < y →
      (-(y ^ 2)) • deriv (deriv (constTerm N fg)) y = (s * (1 - s)) • constTerm N fg y := by
    intro y hy; rw [hs_eq]; exact hode y hy
  obtain ⟨A, B, hAB⟩ := euler_ode_solution hs_gt hcd2 hode_s
  -- Show `∫⁻ y in Ioi 1, ofReal (‖constTerm N fg y‖^2 / y^2) < ⊤`
  have hstrip_k : ∀ k : ℕ,
      ∫⁻ p : ℝ × ℝ in (Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) ×ˢ Ioi (1 : ℝ)),
        ENNReal.ofReal (‖fg ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 / p.2 ^ 2) < ⊤ := by
    intro k
    let gk : SL(2, ℤ) := g * ModularGroup.T ^ k
    have hL2k : IntegrableOn (fun z : ℍ => ‖f (mobiusC gk (z : ℂ))‖ ^ 2) ModularGroup.fd := by
      refine (hL2 gk).congr_fun (fun z _ => ?_) (by
        have h1 : IsClosed {z : ℍ | 1 ≤ Complex.normSq (z : ℂ)} :=
          isClosed_le continuous_const (Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe)
        have h2 : IsClosed {z : ℍ | |(z : ℂ).re| ≤ 1 / 2} :=
          isClosed_le (continuous_abs.comp (Complex.continuous_re.comp UpperHalfPlane.continuous_coe))
            continuous_const
        exact (h1.inter h2).measurableSet)
      rw [mobiusC_eq_smul]
    have hfin := lintegral_strip_lt_top (contDiffOn_comp_mobiusC hf gk).continuousOn hL2k
    -- Shift `x ↦ x + k` via `mobiusC (T^k) z = z + k`
    have hshift_mob : ∀ (x y : ℝ), 0 < y →
        f (mobiusC gk ((x : ℂ) + (y : ℂ) * I)) = fg (((x + (k : ℝ) : ℝ) : ℂ) + (y : ℂ) * I) := by
      intro x y hy
      have hz_im : 0 < ((x : ℂ) + (y : ℂ) * I).im := by simp [hy]
      rw [mobiusC_mul g (ModularGroup.T ^ k) hz_im]
      congr 2
      let τ : ℍ := ⟨(x : ℂ) + (y : ℂ) * I, hz_im⟩
      change mobiusC (ModularGroup.T ^ k) (τ : ℂ) = ((x + (k : ℝ) : ℝ) : ℂ) + (y : ℂ) * I
      rw [mobiusC_eq_smul]
      have hpow : ∀ m : ℕ, (((ModularGroup.T ^ m : SL(2, ℤ)) • τ : ℍ) : ℂ) = (τ : ℂ) + (m : ℂ) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', mul_smul]
          have h1 : ((ModularGroup.T • ((ModularGroup.T ^ m : SL(2, ℤ)) • τ) : ℍ) : ℂ) =
              (((ModularGroup.T ^ m : SL(2, ℤ)) • τ : ℍ) : ℂ) + 1 := by
            rw [← mobiusC_eq_smul]
            simp [mobiusC, ModularGroup.T]
          rw [h1, ih]
          push_cast
          ring
      rw [hpow k]
      simp only [τ, ofReal_add, ofReal_natCast]
      ring
    let sh : ℝ × ℝ ≃ᵐ ℝ × ℝ := (MeasurableEquiv.addRight (k : ℝ)).prodCongr (MeasurableEquiv.refl ℝ)
    have hsh : ∀ p : ℝ × ℝ, sh p = (p.1 + (k : ℝ), p.2) := fun _ => rfl
    have hmp_sh : MeasurePreserving sh volume volume :=
      (measurePreserving_add_right volume (k : ℝ)).prod (MeasurePreserving.id volume)
    have himg : sh '' (Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Ioi (1 : ℝ)) =
        Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) ×ˢ Ioi (1 : ℝ) := by
      ext ⟨a, b⟩
      simp only [mem_image, mem_prod, mem_Icc, mem_Ioi, hsh, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨x, y⟩, ⟨⟨hx1, hx2⟩, hy⟩, rfl, rfl⟩
        exact ⟨⟨by linarith, by linarith⟩, hy⟩
      · rintro ⟨⟨ha1, ha2⟩, hb⟩
        exact ⟨(a - k, b), ⟨⟨by linarith, by linarith⟩, hb⟩, by ring, rfl⟩
    rw [← himg, ← hmp_sh.setLIntegral_comp_emb sh.measurableEmbedding]
    refine lt_of_le_of_lt (le_of_eq ?_) hfin
    refine setLIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Ioi) fun p hp => ?_
    have hp2 : 0 < p.2 := lt_trans zero_lt_one hp.2
    rw [hsh p, ← hshift_mob p.1 p.2 hp2]
  have hstrip_N :
      ∫⁻ p : ℝ × ℝ in (Icc (0 : ℝ) (N : ℝ) ×ˢ Ioi (1 : ℝ)),
        ENNReal.ofReal (‖fg ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 / p.2 ^ 2) < ⊤ := by
    have hcov : Icc (0 : ℝ) (N : ℝ) ×ˢ Ioi (1 : ℝ) ⊆
        ⋃ k ∈ Finset.range (N + 1), Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) ×ˢ Ioi (1 : ℝ) := by
      rintro ⟨x, y⟩ ⟨⟨hx0, hxN⟩, hy⟩
      simp only [mem_iUnion, Finset.mem_range, mem_prod, mem_Icc, mem_Ioi]
      let k : ℕ := Nat.floor (x + 1 / 2)
      have hk_le : (k : ℝ) ≤ x + 1 / 2 := Nat.floor_le (by linarith)
      have hk_lt : x + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one (x + 1 / 2)
      have hk_bound : k < N + 1 := by
        have h1 : (k : ℝ) < (N : ℝ) + 1 := by linarith
        exact_mod_cast h1
      exact ⟨k, hk_bound, ⟨by linarith, by linarith⟩, hy⟩
    have hbiUnion_le : ∀ (s : Finset ℕ),
        ∫⁻ p in ⋃ k ∈ s, Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) ×ˢ Ioi (1 : ℝ),
          ENNReal.ofReal (‖fg ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 / p.2 ^ 2) ≤
        ∑ k ∈ s, ∫⁻ p in Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) ×ˢ Ioi (1 : ℝ),
          ENNReal.ofReal (‖fg ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 / p.2 ^ 2) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
        exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)
    calc ∫⁻ p in (Icc (0 : ℝ) (N : ℝ) ×ˢ Ioi (1 : ℝ)),
            ENNReal.ofReal (‖fg ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 / p.2 ^ 2)
        ≤ ∫⁻ p in ⋃ k ∈ Finset.range (N + 1),
            Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) ×ˢ Ioi (1 : ℝ),
            ENNReal.ofReal (‖fg ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 / p.2 ^ 2) :=
          lintegral_mono_set hcov
      _ ≤ ∑ k ∈ Finset.range (N + 1),
            ∫⁻ p in Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) ×ˢ Ioi (1 : ℝ),
              ENNReal.ofReal (‖fg ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 / p.2 ^ 2) :=
          hbiUnion_le _
      _ < ⊤ := ENNReal.sum_lt_top.mpr fun k _ => hstrip_k k
  -- By Tonelli + Cauchy–Schwarz, `∫⁻ y in Ioi 1, ofReal (‖constTerm N fg y‖^2 / y^2) < ⊤`
  have hphi_L2 : ∫⁻ y in Ioi (1 : ℝ),
      ENNReal.ofReal (‖constTerm N fg y‖ ^ 2 / y ^ 2) < ⊤ := by
    have hprod_eq :
        ∫⁻ p : ℝ × ℝ in (Icc (0 : ℝ) (N : ℝ) ×ˢ Ioi (1 : ℝ)),
          ENNReal.ofReal (‖fg ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 / p.2 ^ 2) =
        ∫⁻ y in Ioi (1 : ℝ), ∫⁻ x in Icc (0 : ℝ) (N : ℝ),
          ENNReal.ofReal (‖fg ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 / y ^ 2) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      have hmeas : AEMeasurable
          (fun p : ℝ × ℝ => ENNReal.ofReal (‖fg ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 / p.2 ^ 2))
          ((volume.restrict (Icc (0 : ℝ) (N : ℝ))).prod (volume.restrict (Ioi (1 : ℝ)))) := by
        have hcont : ContinuousOn
            (fun p : ℝ × ℝ => ENNReal.ofReal (‖fg ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 / p.2 ^ 2))
            (Icc (0 : ℝ) (N : ℝ) ×ˢ Ioi (1 : ℝ)) := by
          refine ENNReal.continuous_ofReal.comp_continuousOn ?_
          refine ContinuousOn.div ?_ (continuous_snd.continuousOn.pow 2) fun p hp => ?_
          · have hfgc : ContinuousOn (fun p : ℝ × ℝ => fg ((p.1 : ℂ) + (p.2 : ℂ) * I))
                (Icc (0 : ℝ) (N : ℝ) ×ˢ Ioi (1 : ℝ)) :=
              hfg_smooth.continuousOn.comp (by fun_prop) fun p hp => by
                simp only [mem_ofPred_eq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one,
                  I_re, mul_zero, add_zero, zero_add]
                exact lt_trans zero_lt_one hp.2
            exact (hfgc.norm).pow 2
          · exact pow_ne_zero 2 (ne_of_gt (lt_trans zero_lt_one hp.2))
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact hcont.aemeasurable (measurableSet_Icc.prod measurableSet_Ioi)
      rw [lintegral_prod_symm _ hmeas]
    have hpt : ∀ y ∈ Ioi (1 : ℝ),
        ENNReal.ofReal (‖constTerm N fg y‖ ^ 2 / y ^ 2) ≤
          ENNReal.ofReal (N : ℝ) *
            ∫⁻ x in Icc (0 : ℝ) (N : ℝ),
              ENNReal.ofReal (‖fg ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 / y ^ 2) := by
      intro y hy
      have hy0 : 0 < y := lt_trans zero_lt_one hy
      have hcont_x : ContinuousOn (fun x : ℝ => fg ((x : ℂ) + (y : ℂ) * I)) (Icc (0 : ℝ) (N : ℝ)) :=
        hfg_smooth.continuousOn.comp (by fun_prop) fun x _ => by simp [hy0]
      have hcs := norm_integral_sq_le (Nat.cast_nonneg N) hcont_x
      have hdiv : ‖constTerm N fg y‖ ^ 2 / y ^ 2 ≤
          (N : ℝ) * ∫ x in (0 : ℝ)..(N : ℝ), ‖fg ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 / y ^ 2 := by
        rw [intervalIntegral.integral_div]
        have h1 : ((N : ℝ) - 0) * (∫ x in (0 : ℝ)..(N : ℝ), ‖fg ((x : ℂ) + (y : ℂ) * I)‖ ^ 2) / y ^ 2 =
            (N : ℝ) * ((∫ x in (0 : ℝ)..(N : ℝ), ‖fg ((x : ℂ) + (y : ℂ) * I)‖ ^ 2) / y ^ 2) := by
          ring
        rw [← h1]
        exact div_le_div_of_nonneg_right hcs (sq_nonneg y)
      have hint_eq : ENNReal.ofReal (∫ x in (0 : ℝ)..(N : ℝ), ‖fg ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 / y ^ 2) =
          ∫⁻ x in Icc (0 : ℝ) (N : ℝ), ENNReal.ofReal (‖fg ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 / y ^ 2) := by
        rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
        have hint_Ioc : IntegrableOn (fun x : ℝ => ‖fg ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 / y ^ 2)
            (Ioc (0 : ℝ) (N : ℝ)) :=
          (((hcont_x.norm).pow 2).div_const (y ^ 2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
        rw [ofReal_integral_eq_lintegral_ofReal hint_Ioc
          (ae_of_all _ fun x => div_nonneg (sq_nonneg _) (sq_nonneg _)),
          Measure.restrict_congr_set Ioc_ae_eq_Icc]
      calc ENNReal.ofReal (‖constTerm N fg y‖ ^ 2 / y ^ 2)
          ≤ ENNReal.ofReal ((N : ℝ) * ∫ x in (0 : ℝ)..(N : ℝ), ‖fg ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 / y ^ 2) :=
            ENNReal.ofReal_le_ofReal hdiv
        _ = ENNReal.ofReal (N : ℝ) * ENNReal.ofReal (∫ x in (0 : ℝ)..(N : ℝ), ‖fg ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 / y ^ 2) :=
            ENNReal.ofReal_mul (Nat.cast_nonneg N)
        _ = ENNReal.ofReal (N : ℝ) * ∫⁻ x in Icc (0 : ℝ) (N : ℝ),
              ENNReal.ofReal (‖fg ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 / y ^ 2) := by rw [hint_eq]
    calc ∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (‖constTerm N fg y‖ ^ 2 / y ^ 2)
        ≤ ∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (N : ℝ) *
            ∫⁻ x in Icc (0 : ℝ) (N : ℝ),
              ENNReal.ofReal (‖fg ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 / y ^ 2) :=
          lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi hpt)
      _ = ENNReal.ofReal (N : ℝ) *
            ∫⁻ y in Ioi (1 : ℝ), ∫⁻ x in Icc (0 : ℝ) (N : ℝ),
              ENNReal.ofReal (‖fg ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 / y ^ 2) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := by
          rw [← hprod_eq]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hstrip_N
  -- Deduce `A = 0` from `hphi_L2` and `2s - 1 > 0`
  have hA0 : A = 0 := by
    by_contra hAne
    have hAn : 0 < ‖A‖ := norm_pos_iff.mpr hAne
    have h2s1 : 0 < 2 * s - 1 := by linarith
    let Y₀ : ℝ := max 1 (((2 * ‖B‖ / ‖A‖) + 1) ^ ((2 * s - 1)⁻¹))
    have hY0_ge1 : 1 ≤ Y₀ := le_max_left _ _
    have hY0_pos : 0 < Y₀ := lt_of_lt_of_le zero_lt_one hY0_ge1
    have hlower : ∀ y : ℝ, Y₀ ≤ y → (‖A‖ ^ 2 / 4) * y ^ (2 * s - 2) ≤ ‖constTerm N fg y‖ ^ 2 / y ^ 2 := by
      intro y hy
      have hy_pos : 0 < y := lt_of_lt_of_le hY0_pos hy
      have hpow_ge : 2 * ‖B‖ / ‖A‖ + 1 ≤ y ^ (2 * s - 1) := by
        have hbase : 0 ≤ 2 * ‖B‖ / ‖A‖ + 1 := by positivity
        have hle : ((2 * ‖B‖ / ‖A‖) + 1) ^ ((2 * s - 1)⁻¹) ≤ y := (le_max_right _ _).trans hy
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hbase _) hle h2s1.le
        rw [← Real.rpow_mul hbase, inv_mul_cancel₀ h2s1.ne', Real.rpow_one] at h1
        exact h1
      have hBA : ‖B‖ * y ^ (1 - s) ≤ (‖A‖ / 2) * y ^ s := by
        have hy_s : 0 < y ^ (1 - s) := Real.rpow_pos_of_pos hy_pos _
        have hratio : y ^ s = y ^ (1 - s) * y ^ (2 * s - 1) := by
          rw [← Real.rpow_add hy_pos]; congr 1; ring
        rw [hratio]
        have h2 : 2 * ‖B‖ ≤ ‖A‖ * y ^ (2 * s - 1) := by
          have := (div_le_iff₀ hAn).mp (by linarith : 2 * ‖B‖ / ‖A‖ ≤ y ^ (2 * s - 1))
          linarith
        nlinarith
      have hphi_ge : (‖A‖ / 2) * y ^ s ≤ ‖constTerm N fg y‖ := by
        rw [hAB y hy_pos]
        have htri := norm_sub_norm_le (A * ((y ^ s : ℝ) : ℂ)) (-(B * ((y ^ (1 - s) : ℝ) : ℂ)))
        rw [sub_neg_eq_add, norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg hy_pos.le _),
          Real.norm_of_nonneg (Real.rpow_nonneg hy_pos.le _)] at htri
        linarith
      have hsq : ((‖A‖ / 2) * y ^ s) ^ 2 ≤ ‖constTerm N fg y‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hphi_ge 2
      have hdiv := div_le_div_of_nonneg_right hsq (sq_nonneg y)
      refine le_trans (le_of_eq ?_) hdiv
      have hy2 : y ^ (2 * s - 2) = (y ^ s) ^ 2 / y ^ 2 := by
        rw [← Real.rpow_natCast (y ^ s) 2, ← Real.rpow_natCast y 2,
          ← Real.rpow_mul hy_pos.le, ← Real.rpow_sub hy_pos]
        congr 1; push_cast; ring
      rw [hy2]; ring
    let Cfin : ℝ := (∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (‖constTerm N fg y‖ ^ 2 / y ^ 2)).toReal
    have hbound_T : ∀ T : ℝ, Y₀ ≤ T →
        (‖A‖ ^ 2 / 4) * ((T ^ (2 * s - 1) - Y₀ ^ (2 * s - 1)) / (2 * s - 1)) ≤ Cfin := by
      intro T hT
      have hsub : Ioc Y₀ T ⊆ Ioi (1 : ℝ) := fun y hy => lt_of_le_of_lt hY0_ge1 hy.1
      have hlint_le : ∫⁻ y in Ioc Y₀ T, ENNReal.ofReal ((‖A‖ ^ 2 / 4) * y ^ (2 * s - 2)) ≤
          ∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (‖constTerm N fg y‖ ^ 2 / y ^ 2) := by
        calc ∫⁻ y in Ioc Y₀ T, ENNReal.ofReal ((‖A‖ ^ 2 / 4) * y ^ (2 * s - 2))
            ≤ ∫⁻ y in Ioc Y₀ T, ENNReal.ofReal (‖constTerm N fg y‖ ^ 2 / y ^ 2) :=
              lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy =>
                ENNReal.ofReal_le_ofReal (hlower y hy.1.le))
          _ ≤ ∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (‖constTerm N fg y‖ ^ 2 / y ^ 2) :=
              lintegral_mono_set hsub
      have hcont_rpow : ContinuousOn (fun y : ℝ => (‖A‖ ^ 2 / 4) * y ^ (2 * s - 2)) (Icc Y₀ T) :=
        continuousOn_const.mul (continuousOn_id.rpow_const fun y hy =>
          Or.inl (ne_of_gt (lt_of_lt_of_le hY0_pos hy.1)))
      have hint_rpow : IntegrableOn (fun y : ℝ => (‖A‖ ^ 2 / 4) * y ^ (2 * s - 2)) (Ioc Y₀ T) :=
        hcont_rpow.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have heval : ∫ y in Y₀..T, (‖A‖ ^ 2 / 4) * y ^ (2 * s - 2) =
          (‖A‖ ^ 2 / 4) * ((T ^ (2 * s - 1) - Y₀ ^ (2 * s - 1)) / (2 * s - 1)) := by
        rw [intervalIntegral.integral_const_mul]
        congr 1
        have hderiv : ∀ y ∈ uIcc Y₀ T,
            HasDerivAt (fun t : ℝ => t ^ (2 * s - 1) / (2 * s - 1)) (y ^ (2 * s - 2)) y := by
          intro y hy
          rw [uIcc_of_le hT] at hy
          have hy_pos : 0 < y := lt_of_lt_of_le hY0_pos hy.1
          have h1 := (Real.hasDerivAt_rpow_const (p := 2 * s - 1) (Or.inl hy_pos.ne')).div_const (2 * s - 1)
          have hsimp : (2 * s - 1) * y ^ (2 * s - 1 - 1) / (2 * s - 1) = y ^ (2 * s - 2) := by
            have hexp : 2 * s - 1 - 1 = 2 * s - 2 := by ring
            rw [hexp, mul_div_cancel_left₀ _ h2s1.ne']
          rw [hsimp] at h1
          exact h1
        have hint2 : IntervalIntegrable (fun y : ℝ => y ^ (2 * s - 2)) volume Y₀ T :=
          (continuousOn_id.rpow_const fun y hy =>
            Or.inl (ne_of_gt (lt_of_lt_of_le hY0_pos hy.1))).intervalIntegrable_of_Icc hT
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2, sub_div]
      have hofreal : ENNReal.ofReal ((‖A‖ ^ 2 / 4) * ((T ^ (2 * s - 1) - Y₀ ^ (2 * s - 1)) / (2 * s - 1))) =
          ∫⁻ y in Ioc Y₀ T, ENNReal.ofReal ((‖A‖ ^ 2 / 4) * y ^ (2 * s - 2)) := by
        rw [← heval, intervalIntegral.integral_of_le hT,
          ofReal_integral_eq_lintegral_ofReal hint_rpow]
        refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy => mul_nonneg (by positivity)
          (Real.rpow_nonneg (lt_of_lt_of_le hY0_pos hy.1.le).le _)
      rw [← hofreal] at hlint_le
      have htoReal := ENNReal.toReal_mono hphi_L2.ne hlint_le
      rw [ENNReal.toReal_ofReal] at htoReal
      · exact htoReal
      · refine mul_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr ?_) h2s1.le)
        exact Real.rpow_le_rpow hY0_pos.le hT h2s1.le
    let M : ℝ := Y₀ ^ (2 * s - 1) + (2 * s - 1) * (4 * (max Cfin 0 + 1) / ‖A‖ ^ 2) + 1
    have hM_pos : 0 < M := by
      have h1 : 0 < Y₀ ^ (2 * s - 1) := Real.rpow_pos_of_pos hY0_pos _
      have h2 : 0 ≤ (2 * s - 1) * (4 * (max Cfin 0 + 1) / ‖A‖ ^ 2) := by positivity
      linarith
    let T : ℝ := max Y₀ (M ^ ((2 * s - 1)⁻¹))
    have hT_ge : Y₀ ≤ T := le_max_left _ _
    have hT_pow : M ≤ T ^ (2 * s - 1) := by
      have hle : M ^ ((2 * s - 1)⁻¹) ≤ T := le_max_right _ _
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hM_pos.le _) hle h2s1.le
      rw [← Real.rpow_mul hM_pos.le, inv_mul_cancel₀ h2s1.ne', Real.rpow_one] at h1
      exact h1
    have hcontra := hbound_T T hT_ge
    have hbig : max Cfin 0 + 1 < (‖A‖ ^ 2 / 4) * ((T ^ (2 * s - 1) - Y₀ ^ (2 * s - 1)) / (2 * s - 1)) := by
      have hsub_gt : (2 * s - 1) * (4 * (max Cfin 0 + 1) / ‖A‖ ^ 2) < T ^ (2 * s - 1) - Y₀ ^ (2 * s - 1) := by
        dsimp only [M] at hT_pow; linarith
      have hdiv_gt : 4 * (max Cfin 0 + 1) / ‖A‖ ^ 2 < (T ^ (2 * s - 1) - Y₀ ^ (2 * s - 1)) / (2 * s - 1) := by
        rwa [lt_div_iff₀ h2s1, mul_comm]
      have hmul_gt := mul_lt_mul_of_pos_left hdiv_gt (show 0 < ‖A‖ ^ 2 / 4 by positivity)
      have hcancel : ‖A‖ ^ 2 / 4 * (4 * (max Cfin 0 + 1) / ‖A‖ ^ 2) = max Cfin 0 + 1 := by
        field_simp [hAn.ne']
      linarith
    linarith [le_max_left Cfin 0]
  have hB_eq : cuspCoeff N f g = B := by
    have h1 := hAB 1 zero_lt_one
    simp only [hA0, zero_add, Real.one_rpow, ofReal_one, mul_one] at h1
    exact h1
  intro y hy
  have h1 := hAB y hy
  simp only [hA0, zero_mul, zero_add] at h1
  rw [hB_eq]
  exact h1

private lemma cuspCoeff_mul_gamma {N : ℕ} {f : ℂ → ℂ}
    (hinv : ∀ (γ : CongruenceSubgroup.Gamma N) (z : ℍ),
      f (((γ : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (γ : CongruenceSubgroup.Gamma N) (g : SL(2, ℤ)) :
    cuspCoeff N f ((γ : SL(2, ℤ)) * g) = cuspCoeff N f g := by
  simp only [cuspCoeff, constTerm]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have hz_im : 0 < ((x : ℂ) + (1 : ℝ) * I).im := by simp
  rw [mobiusC_mul (γ : SL(2, ℤ)) g hz_im]
  let τ : ℍ := ⟨mobiusC g ((x : ℂ) + (1 : ℝ) * I), mobiusC_im_pos g hz_im⟩
  change f (mobiusC (γ : SL(2, ℤ)) (τ : ℂ)) = f (τ : ℂ)
  rw [mobiusC_eq_smul]
  exact hinv γ τ

private lemma cuspCoeff_mul_T {N : ℕ} {f : ℂ → ℂ}
    (hinv : ∀ (γ : CongruenceSubgroup.Gamma N) (z : ℍ),
      f (((γ : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (g : SL(2, ℤ)) :
    cuspCoeff N f (g * ModularGroup.T) = cuspCoeff N f g := by
  simp only [cuspCoeff, constTerm]
  let F : ℝ → ℂ := fun x => f (mobiusC g ((x : ℂ) + (1 : ℝ) * I))
  have hper : Function.Periodic F (N : ℝ) := by
    intro x
    have h := periodic_of_gamma_inv (f := fun z => f (mobiusC g z))
      (gamma_inv_comp_mobiusC hinv g) 1 zero_lt_one x
    simpa [F] using h
  have heq : (fun x : ℝ => f (mobiusC (g * ModularGroup.T) ((x : ℂ) + (1 : ℝ) * I))) =
      fun x : ℝ => F (x + 1) := by
    ext x
    have hz_im : 0 < ((x : ℂ) + (1 : ℝ) * I).im := by simp
    rw [mobiusC_mul g ModularGroup.T hz_im]
    dsimp only [F]
    congr 2
    simp [mobiusC, ModularGroup.T]
    ring
  rw [heq]
  change ∫ x in (0 : ℝ)..(N : ℝ), F (x + 1) = ∫ x in (0 : ℝ)..(N : ℝ), F x
  rw [intervalIntegral.integral_comp_add_right]
  simpa [add_comm] using hper.intervalIntegral_add_eq 1 0

private lemma cuspCoeff_neg {N : ℕ} (f : ℂ → ℂ) (g : SL(2, ℤ)) :
    cuspCoeff N f (-g) = cuspCoeff N f g := by
  simp only [cuspCoeff, constTerm]
  refine intervalIntegral.integral_congr fun x _ => ?_
  congr 1
  simp only [mobiusC, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg]
  have h : ((-(g 0 0 : ℂ)) * ((x : ℂ) + (1 : ℝ) * I) + -(g 0 1 : ℂ)) /
      ((-(g 1 0 : ℂ)) * ((x : ℂ) + (1 : ℝ) * I) + -(g 1 1 : ℂ)) =
      (-(((g 0 0 : ℂ) * ((x : ℂ) + (1 : ℝ) * I) + (g 0 1 : ℂ)))) /
      (-(((g 1 0 : ℂ) * ((x : ℂ) + (1 : ℝ) * I) + (g 1 1 : ℂ)))) := by ring
  rw [h, neg_div_neg_eq]

end ConstantTermODE

/- ==========================================================================
   Section 3: Congruence Epstein zeta function `Λ_{(a, b)}(z, w)`
   ========================================================================== -/

section CongruenceEpstein

/-- Elementary quadratic-to-linear splitting for `(c, r)` with `c ≠ 0, r ≠ 0`. -/
private lemma exp_quad_ge_split {N : ℕ} (hN : 1 ≤ N) {c r : ℤ} (hc : c ≠ 0) (hr : r ≠ 0)
    {y : ℝ} (hy : 0 < y) (u : ℝ) :
    (π * y / (2 * (N : ℝ) ^ 2)) * (Real.exp u + Real.exp (-u)) +
      π * y / (2 * (N : ℝ)) +
      (π * y / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|) ≤
    π * y * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hc1 : (1 : ℝ) ≤ |(c : ℝ)| := by
    have : (1 : ℤ) ≤ |c| := Int.one_le_abs hc
    exact_mod_cast this
  have hr1 : (1 : ℝ) ≤ |(r : ℝ)| := by
    have : (1 : ℤ) ≤ |r| := Int.one_le_abs hr
    exact_mod_cast this
  have hcr : 1 / 2 + (|(c : ℝ)| + |(r : ℝ)|) / 4 ≤ |(c : ℝ)| * |(r : ℝ)| := by nlinarith
  have hamgm : 2 * (|(c : ℝ)| * (|(r : ℝ)| / (N : ℝ))) ≤
      (c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u) := by
    have hsq : 0 ≤ (|(c : ℝ)| * Real.exp (u / 2) - (|(r : ℝ)| / (N : ℝ)) * Real.exp (-u / 2)) ^ 2 :=
      sq_nonneg _
    have he1 : Real.exp (u / 2) ^ 2 = Real.exp u := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-u / 2) ^ 2 = Real.exp (-u) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have he3 : Real.exp (u / 2) * Real.exp (-u / 2) = 1 := by
      rw [← Real.exp_add]
      have h0 : u / 2 + -u / 2 = 0 := by ring
      rw [h0, Real.exp_zero]
    have hsq_c : |(c : ℝ)| ^ 2 = (c : ℝ) ^ 2 := sq_abs _
    have hsq_r : (|(r : ℝ)| / (N : ℝ)) ^ 2 = ((r : ℝ) / (N : ℝ)) ^ 2 := by
      simp only [div_pow, sq_abs]
    have hexp : (|(c : ℝ)| * Real.exp (u / 2) - (|(r : ℝ)| / (N : ℝ)) * Real.exp (-u / 2)) ^ 2 =
        (c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u) -
          2 * (|(c : ℝ)| * (|(r : ℝ)| / (N : ℝ))) := by
      calc (|(c : ℝ)| * Real.exp (u / 2) - (|(r : ℝ)| / (N : ℝ)) * Real.exp (-u / 2)) ^ 2
          = |(c : ℝ)| ^ 2 * Real.exp (u / 2) ^ 2 + (|(r : ℝ)| / (N : ℝ)) ^ 2 * Real.exp (-u / 2) ^ 2 -
            2 * (|(c : ℝ)| * (|(r : ℝ)| / (N : ℝ))) * (Real.exp (u / 2) * Real.exp (-u / 2)) := by ring
        _ = (c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u) -
            2 * (|(c : ℝ)| * (|(r : ℝ)| / (N : ℝ))) := by rw [hsq_c, hsq_r, he1, he2, he3, mul_one]
    linarith
  have hlow : (1 / (N : ℝ) ^ 2) * (Real.exp u + Real.exp (-u)) ≤
      (c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u) := by
    have hc2 : 1 / (N : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (c : ℝ) ^ 2 := by nlinarith [sq_abs (c : ℝ)]
      have h2 : 1 / (N : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos hNpos)]; nlinarith
      linarith
    have hr2 : 1 / (N : ℝ) ^ 2 ≤ ((r : ℝ) / (N : ℝ)) ^ 2 := by
      rw [div_pow]
      have h1 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith [sq_abs (r : ℝ)]
      exact div_le_div_of_nonneg_right h1 (sq_nonneg _)
    nlinarith [Real.exp_pos u, Real.exp_pos (-u)]
  have hhalf : (1 / (2 * (N : ℝ) ^ 2)) * (Real.exp u + Real.exp (-u)) +
      1 / (2 * (N : ℝ)) + (1 / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|) ≤
      (c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u) := by
    have hcrN : (1 / 2 + (|(c : ℝ)| + |(r : ℝ)|) / 4) / (N : ℝ) ≤
        |(c : ℝ)| * (|(r : ℝ)| / (N : ℝ)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hcr hNpos.le
    have hcomb : (1 / (2 * (N : ℝ) ^ 2)) * (Real.exp u + Real.exp (-u)) +
        |(c : ℝ)| * (|(r : ℝ)| / (N : ℝ)) ≤
        (c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u) := by
      have h1 : (1 / (2 * (N : ℝ) ^ 2)) * (Real.exp u + Real.exp (-u)) =
          (1 / 2) * ((1 / (N : ℝ) ^ 2) * (Real.exp u + Real.exp (-u))) := by ring
      linarith
    have hrew : (1 / 2 + (|(c : ℝ)| + |(r : ℝ)|) / 4) / (N : ℝ) =
        1 / (2 * (N : ℝ)) + (1 / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|) := by
      field_simp [hNpos.ne']
    linarith
  have hpiy : 0 < π * y := mul_pos Real.pi_pos hy
  have hmul := mul_le_mul_of_nonneg_left hhalf hpiy.le
  refine le_trans (le_of_eq ?_) hmul
  ring

/-- Super-exponential decay in `u ∈ ℝ`: `M |u| - κ (e^u + e^{-u}) ≤ (M + 1)² / (2 κ) - |u|`. -/
private lemma exp_quad_u_bound {κ M : ℝ} (hκ : 0 < κ) (u : ℝ) :
    M * |u| - κ * (Real.exp u + Real.exp (-u)) ≤ (M + 1) ^ 2 / (2 * κ) - |u| := by
  have habs_le : Real.exp |u| ≤ Real.exp u + Real.exp (-u) := by
    rcases le_or_gt 0 u with hu | hu
    · rw [abs_of_nonneg hu]; linarith [Real.exp_pos (-u)]
    · rw [abs_of_neg hu]; linarith [Real.exp_pos u]
  have hquad : |u| ^ 2 / 2 ≤ Real.exp |u| := by
    have h := Real.sum_le_exp_of_nonneg (abs_nonneg u) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h
    linarith [abs_nonneg u]
  have hcsq : 0 ≤ (Real.sqrt (κ / 2) * |u| - (M + 1) / (2 * Real.sqrt (κ / 2))) ^ 2 := sq_nonneg _
  have hsq_k : Real.sqrt (κ / 2) ^ 2 = κ / 2 := Real.sq_sqrt (by positivity)
  have hrt_pos : 0 < Real.sqrt (κ / 2) := Real.sqrt_pos.mpr (by positivity)
  have hexp : (Real.sqrt (κ / 2) * |u| - (M + 1) / (2 * Real.sqrt (κ / 2))) ^ 2 =
      (κ / 2) * |u| ^ 2 - (M + 1) * |u| + (M + 1) ^ 2 / (2 * κ) := by
    have h1 : (Real.sqrt (κ / 2) * |u| - (M + 1) / (2 * Real.sqrt (κ / 2))) ^ 2 =
        Real.sqrt (κ / 2) ^ 2 * |u| ^ 2 -
        2 * Real.sqrt (κ / 2) * ((M + 1) / (2 * Real.sqrt (κ / 2))) * |u| +
        (M + 1) ^ 2 / (4 * Real.sqrt (κ / 2) ^ 2) := by ring
    rw [h1, hsq_k]
    have h2 : 2 * Real.sqrt (κ / 2) * ((M + 1) / (2 * Real.sqrt (κ / 2))) = M + 1 := by
      field_simp [hrt_pos.ne']
    rw [h2]
    ring
  nlinarith

/-- `exp(-|u|)` is integrable on `ℝ` with integral `2`. -/
private lemma integrable_exp_neg_abs : Integrable (fun u : ℝ => Real.exp (-|u|)) volume := by
  have h1 : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi 0) volume := by
    simpa using integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) 0
  have h2 : IntegrableOn (fun u : ℝ => Real.exp u) (Iic 0) volume := by
    simpa using integrableOn_exp_mul_Iic (show (0 : ℝ) < 1 by norm_num) 0
  have hp1 : IntegrableOn (fun u : ℝ => Real.exp (-|u|)) (Ioi 0) volume :=
    h1.congr_fun (fun u hu => by rw [abs_of_pos hu]) measurableSet_Ioi
  have hp2 : IntegrableOn (fun u : ℝ => Real.exp (-|u|)) (Iic 0) volume :=
    h2.congr_fun (fun u hu => by rw [abs_of_nonpos hu, neg_neg]) measurableSet_Iic
  have hunion : Iic (0 : ℝ) ∪ Ioi (0 : ℝ) = univ := Iic_union_Ioi
  rw [← integrableOn_univ, ← hunion]
  exact hp2.union hp1

/-- `∑' n : ℤ, exp (-δ * |n|)` is summable for any `δ > 0`. -/
private lemma summable_exp_neg_mul_abs_int {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun n : ℤ => Real.exp (-δ * |(n : ℝ)|)) := by
  have hnat : Summable (fun k : ℕ => Real.exp (-δ * (k : ℝ))) := by
    have hlt : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ)
    have hgeom : Summable (fun k : ℕ => (Real.exp (-δ)) ^ k) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le hlt
    refine hgeom.congr fun k => ?_
    rw [← Real.exp_nat_mul]
    congr 1; ring
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · refine hnat.congr fun k => ?_
    congr 1; simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  · refine hnat.congr fun k => ?_
    congr 1; simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]

/-- `∑' p : ℤ × ℤ, exp (-δ * (|p.1| + |p.2|))` is summable for any `δ > 0`. -/
private lemma summable_exp_neg_mul_abs_prod {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun p : ℤ × ℤ => Real.exp (-δ * (|(p.1 : ℝ)| + |(p.2 : ℝ)|))) := by
  have h1 := summable_exp_neg_mul_abs_int hδ
  have hmul : Summable (fun p : ℤ × ℤ =>
      Real.exp (-δ * |(p.1 : ℝ)|) * Real.exp (-δ * |(p.2 : ℝ)|)) :=
    h1.mul_of_nonneg h1 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  refine hmul.congr fun p => ?_
  rw [← Real.exp_add]
  congr 1; ring

/-- The off-zero `(c, r)` integrand for the congruence Epstein zeta function. -/
private noncomputable def epsteinIntegrand (N : ℕ) (b : ZMod N) (c r : ℤ) (z w : ℂ) (u : ℝ) : ℂ :=
  Complex.exp (-2 * π * I * (r : ℂ) * ((b.val : ℂ) + (c : ℂ) * (z.re : ℂ)) / (N : ℂ)) *
  Complex.exp ((w - 1 / 2) * (u : ℂ)) *
  ((Real.exp (-π * z.im * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) : ℝ) : ℂ)

/-- The off-zero `(c, r)` Fourier mode of `Λ_{(a, b)}(z, w)`. -/
private noncomputable def epsteinMode (N : ℕ) (b : ZMod N) (c r : ℤ) (z w : ℂ) : ℂ :=
  ((Real.sqrt z.im / (N : ℝ) : ℝ) : ℂ) * ∫ u : ℝ, epsteinIntegrand N b c r z w u

/-- The non-zero Fourier modes sum `K_{(a, b)}(z, w)`. -/
private noncomputable def epsteinK (N : ℕ) (a b : ZMod N) (z w : ℂ) : ℂ :=
  ∑' p : ℤ × ℤ, if (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 then epsteinMode N b p.1 p.2 z w else 0

/-- The `c = 0` (`y^w`) coefficient of `Λ_{(a, b)}(z, w)`. -/
private noncomputable def epsteinC1 (N : ℕ) (a b : ZMod N) (w : ℂ) : ℂ :=
  if a = 0 then
    2 * ((N : ℂ) ^ (-2 * w)) *
      HurwitzZeta.completedHurwitzZetaEven (((b.val : ℝ) / (N : ℝ) : ℝ) : UnitAddCircle) (2 * w)
  else 0

/-- The `c ≠ 0, r = 0` (`y^{1 - w}`) coefficient of `Λ_{(a, b)}(z, w)`. -/
private noncomputable def epsteinC2 (N : ℕ) (a : ZMod N) (w : ℂ) : ℂ :=
  2 * ((N : ℂ) ^ (-2 * w)) *
    HurwitzZeta.completedHurwitzZetaEven (((a.val : ℝ) / (N : ℝ) : ℝ) : UnitAddCircle) (2 * w - 1)

/-- The completed congruence Epstein zeta function `Λ_{(a, b)}(z, w)` for `z ∈ ℍ` and `w ∈ ℂ`. -/
private noncomputable def epsteinLambda (N : ℕ) (a b : ZMod N) (z w : ℂ) : ℂ :=
  epsteinC1 N a b w * ((z.im : ℂ) ^ w) +
  epsteinC2 N a w * ((z.im : ℂ) ^ (1 - w)) +
  epsteinK N a b z w

/-- Norm bound on `epsteinIntegrand`: dominated by `C(κ, M) * exp(-|u|) * exp(-π y/(2N)) * exp(-(π y/(4N))(|c|+|r|))`. -/
private lemma norm_epsteinIntegrand_le {N : ℕ} (hN : 1 ≤ N) (b : ZMod N) {c r : ℤ}
    (hc : c ≠ 0) (hr : r ≠ 0) {z w : ℂ} (hz : 0 < z.im) {M : ℝ} (hM : |w.re - 1 / 2| ≤ M) (u : ℝ) :
    ‖epsteinIntegrand N b c r z w u‖ ≤
      Real.exp ((M + 1) ^ 2 / (2 * (π * z.im / (2 * (N : ℝ) ^ 2)))) *
      Real.exp (-|u|) *
      Real.exp (-π * z.im / (2 * (N : ℝ))) *
      Real.exp (-(π * z.im / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  simp only [epsteinIntegrand, norm_mul]
  have hphase : ‖Complex.exp (-2 * π * I * (r : ℂ) * ((b.val : ℂ) + (c : ℂ) * (z.re : ℂ)) / (N : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (-2 * π * I * (r : ℂ) * ((b.val : ℂ) + (c : ℂ) * (z.re : ℂ)) / (N : ℂ)).re = 0 := by
      have harg : -2 * π * I * (r : ℂ) * ((b.val : ℂ) + (c : ℂ) * (z.re : ℂ)) / (N : ℂ) =
          (((-2 * π * (r : ℝ) * ((b.val : ℝ) + (c : ℝ) * z.re) / (N : ℝ) : ℝ) : ℂ) * I) := by
        push_cast; ring
      rw [harg, mul_I_re, ofReal_im, neg_zero]
    rw [hre, Real.exp_zero]
  rw [hphase, one_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hre_w : ((w - 1 / 2) * (u : ℂ)).re = (w.re - 1 / 2) * u := by simp
  rw [hre_w, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hwu : (w.re - 1 / 2) * u ≤ M * |u| := by
    calc (w.re - 1 / 2) * u ≤ |(w.re - 1 / 2) * u| := le_abs_self _
      _ = |w.re - 1 / 2| * |u| := abs_mul _ _
      _ ≤ M * |u| := mul_le_mul_of_nonneg_right hM (abs_nonneg u)
  have hsplit := exp_quad_ge_split hN hc hr hz u
  have hκ : 0 < π * z.im / (2 * (N : ℝ) ^ 2) := by positivity
  have hu := exp_quad_u_bound (M := M) hκ u
  have hneg1 : -π * z.im * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)) =
      -(π * z.im * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) := by ring
  have hneg2 : -π * z.im / (2 * (N : ℝ)) = -(π * z.im / (2 * (N : ℝ))) := by ring
  linarith

/-- Norm bound on `epsteinMode`. -/
private lemma norm_epsteinMode_le {N : ℕ} (hN : 1 ≤ N) (b : ZMod N) {c r : ℤ}
    (hc : c ≠ 0) (hr : r ≠ 0) {z w : ℂ} (hz : 0 < z.im) {M : ℝ} (hM : |w.re - 1 / 2| ≤ M) :
    ‖epsteinMode N b c r z w‖ ≤
      (Real.sqrt z.im / (N : ℝ)) *
      Real.exp ((M + 1) ^ 2 / (2 * (π * z.im / (2 * (N : ℝ) ^ 2)))) *
      (∫ u : ℝ, Real.exp (-|u|)) *
      Real.exp (-π * z.im / (2 * (N : ℝ))) *
      Real.exp (-(π * z.im / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  simp only [epsteinMode, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hNpos.le)]
  have hint_bound : ‖∫ u : ℝ, epsteinIntegrand N b c r z w u‖ ≤
      Real.exp ((M + 1) ^ 2 / (2 * (π * z.im / (2 * (N : ℝ) ^ 2)))) *
      (∫ u : ℝ, Real.exp (-|u|)) *
      Real.exp (-π * z.im / (2 * (N : ℝ))) *
      Real.exp (-(π * z.im / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|)) := by
    let C : ℝ := Real.exp ((M + 1) ^ 2 / (2 * (π * z.im / (2 * (N : ℝ) ^ 2)))) *
      Real.exp (-π * z.im / (2 * (N : ℝ))) *
      Real.exp (-(π * z.im / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|))
    have hle : ∀ u : ℝ, ‖epsteinIntegrand N b c r z w u‖ ≤ C * Real.exp (-|u|) := fun u => by
      have h := norm_epsteinIntegrand_le hN b hc hr hz hM u
      dsimp only [C]; linarith
    have hint : Integrable (fun u : ℝ => C * Real.exp (-|u|)) volume :=
      integrable_exp_neg_abs.const_mul C
    calc ‖∫ u : ℝ, epsteinIntegrand N b c r z w u‖
        ≤ ∫ u : ℝ, ‖epsteinIntegrand N b c r z w u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u : ℝ, C * Real.exp (-|u|) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hint (ae_of_all _ hle)
      _ = C * ∫ u : ℝ, Real.exp (-|u|) := integral_const_mul _ _
      _ = _ := by dsimp only [C]; ring
  calc (Real.sqrt z.im / (N : ℝ)) * ‖∫ u : ℝ, epsteinIntegrand N b c r z w u‖
      ≤ (Real.sqrt z.im / (N : ℝ)) * _ :=
        mul_le_mul_of_nonneg_left hint_bound (div_nonneg (Real.sqrt_nonneg _) hNpos.le)
    _ = _ := by ring

/-- Each `epsteinMode` is entire in `w`. -/
private lemma hasDerivAt_epsteinMode {N : ℕ} (hN : 1 ≤ N) (b : ZMod N) {c r : ℤ}
    (hc : c ≠ 0) (hr : r ≠ 0) {z : ℂ} (hz : 0 < z.im) (w : ℂ) :
    HasDerivAt (fun s : ℂ => epsteinMode N b c r z s)
      (((Real.sqrt z.im / (N : ℝ) : ℝ) : ℂ) *
        ∫ u : ℝ, (u : ℂ) * epsteinIntegrand N b c r z w u) w := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  refine HasDerivAt.const_mul _ ?_
  let M : ℝ := |w.re - 1 / 2| + 2
  have hM_nonneg : 0 ≤ M := by positivity
  let κ : ℝ := π * z.im / (2 * (N : ℝ) ^ 2)
  have hκ : 0 < κ := by positivity
  let C : ℝ := Real.exp ((M + 1) ^ 2 / (2 * κ)) *
    Real.exp (-π * z.im / (2 * (N : ℝ))) *
    Real.exp (-(π * z.im / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|))
  have hF_meas : ∀ᶠ s in 𝓝 w, AEStronglyMeasurable (fun u : ℝ => epsteinIntegrand N b c r z s u) volume :=
    Filter.Eventually.of_forall fun s => by
      have hcont : Continuous (fun u : ℝ => epsteinIntegrand N b c r z s u) := by
        unfold epsteinIntegrand; fun_prop
      exact hcont.aestronglyMeasurable
  have hF_int : Integrable (fun u : ℝ => epsteinIntegrand N b c r z w u) volume := by
    have hcont : Continuous (fun u : ℝ => epsteinIntegrand N b c r z w u) := by
      unfold epsteinIntegrand; fun_prop
    refine (integrable_exp_neg_abs.const_mul C).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    have h := norm_epsteinIntegrand_le hN b hc hr hz (show |w.re - 1 / 2| ≤ M by dsimp only [M]; linarith) u
    dsimp only [C, κ]; linarith
  have hF'_meas : AEStronglyMeasurable (fun u : ℝ => (u : ℂ) * epsteinIntegrand N b c r z w u) volume := by
    have hcont : Continuous (fun u : ℝ => (u : ℂ) * epsteinIntegrand N b c r z w u) := by
      unfold epsteinIntegrand; fun_prop
    exact hcont.aestronglyMeasurable
  have hbound : ∀ᵐ (u : ℝ) ∂volume, ∀ s ∈ Metric.ball w 1,
      ‖(u : ℂ) * epsteinIntegrand N b c r z s u‖ ≤ C * Real.exp (-|u|) := by
    refine ae_of_all _ fun u s hs => ?_
    rw [Metric.mem_ball, Complex.dist_eq] at hs
    have hre_diff : |s.re - w.re| ≤ 1 := by
      have h1 : |s.re - w.re| = |(s - w).re| := by simp
      rw [h1]
      exact (Complex.abs_re_le_norm (s - w)).trans hs.le
    have hs_M : |s.re - 1 / 2| + 1 ≤ M := by
      have htri : |s.re - 1 / 2| ≤ |s.re - w.re| + |w.re - 1 / 2| := by
        simpa [sub_add_sub_cancel] using abs_add_le (s.re - w.re) (w.re - 1 / 2)
      dsimp only [M]; linarith
    have hu_exp : |u| ≤ Real.exp |u| := by linarith [Real.add_one_le_exp |u|]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hphase : ‖Complex.exp (-2 * π * I * (r : ℂ) * ((b.val : ℂ) + (c : ℂ) * (z.re : ℂ)) / (N : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      have harg : -2 * π * I * (r : ℂ) * ((b.val : ℂ) + (c : ℂ) * (z.re : ℂ)) / (N : ℂ) =
          (((-2 * π * (r : ℝ) * ((b.val : ℝ) + (c : ℝ) * z.re) / (N : ℝ) : ℝ) : ℂ) * I) := by
        push_cast; ring
      rw [harg, mul_I_re, ofReal_im, neg_zero, Real.exp_zero]
    simp only [epsteinIntegrand, norm_mul, hphase, one_mul, Complex.norm_exp,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hre_s : ((s - 1 / 2) * (u : ℂ)).re = (s.re - 1 / 2) * u := by simp
    rw [hre_s]
    calc |u| * (Real.exp ((s.re - 1 / 2) * u) *
          Real.exp (-π * z.im * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))))
        ≤ Real.exp |u| * (Real.exp ((s.re - 1 / 2) * u) *
          Real.exp (-π * z.im * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)))) :=
          mul_le_mul_of_nonneg_right hu_exp (by positivity)
      _ = Real.exp (|u| + (s.re - 1 / 2) * u +
          (-π * z.im * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)))) := by
          rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ C * Real.exp (-|u|) := by
          dsimp only [C, κ]
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hsu : (s.re - 1 / 2) * u ≤ |s.re - 1 / 2| * |u| := by
            calc (s.re - 1 / 2) * u ≤ |(s.re - 1 / 2) * u| := le_abs_self _
              _ = |s.re - 1 / 2| * |u| := abs_mul _ _
          have hMu : |u| + (s.re - 1 / 2) * u ≤ M * |u| := by nlinarith [abs_nonneg u]
          have hsplit := exp_quad_ge_split hN hc hr hz u
          have hu_bd := exp_quad_u_bound (M := M) hκ u
          dsimp only [κ] at hu_bd
          have hneg1 : -π * z.im * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)) =
              -(π * z.im * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) := by ring
          have hneg2 : -π * z.im / (2 * (N : ℝ)) = -(π * z.im / (2 * (N : ℝ))) := by ring
          linarith
  have hderiv_pt : ∀ᵐ u ∂volume, ∀ s ∈ Metric.ball w 1,
      HasDerivAt (fun t : ℂ => epsteinIntegrand N b c r z t u)
        ((u : ℂ) * epsteinIntegrand N b c r z s u) s := by
    refine ae_of_all _ fun u s _ => ?_
    unfold epsteinIntegrand
    have h1 : HasDerivAt (fun t : ℂ => Complex.exp ((t - 1 / 2) * (u : ℂ)))
        ((u : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ))) s := by
      have hl : HasDerivAt (fun t : ℂ => (t - 1 / 2) * (u : ℂ)) (u : ℂ) s := by
        simpa using ((hasDerivAt_id s).sub_const (1 / 2 : ℂ)).mul_const (u : ℂ)
      simpa [mul_comm] using hl.cexp
    have h2 := (h1.const_mul
      (Complex.exp (-2 * π * I * (r : ℂ) * ((b.val : ℂ) + (c : ℂ) * (z.re : ℂ)) / (N : ℂ)))).mul_const
      ((Real.exp (-π * z.im * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) : ℝ) : ℂ)
    have hdeq : Complex.exp (-2 * π * I * (r : ℂ) * ((b.val : ℂ) + (c : ℂ) * (z.re : ℂ)) / (N : ℂ)) *
        ((u : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ))) *
        ((Real.exp (-π * z.im * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) : ℝ) : ℂ) =
        (u : ℂ) * (Complex.exp (-2 * π * I * (r : ℂ) * ((b.val : ℂ) + (c : ℂ) * (z.re : ℂ)) / (N : ℂ)) *
        Complex.exp ((s - 1 / 2) * (u : ℂ)) *
        ((Real.exp (-π * z.im * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) : ℝ) : ℂ)) := by
      ring
    rw [hdeq] at h2
    exact h2
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w zero_lt_one)
    hF_meas hF_int hF'_meas hbound (integrable_exp_neg_abs.const_mul C) hderiv_pt).2

/-- `epsteinK N a b z w` is entire in `w : ℂ`. -/
private lemma differentiable_epsteinK {N : ℕ} (hN : 1 ≤ N) (a b : ZMod N) {z : ℂ} (hz : 0 < z.im) :
    Differentiable ℂ (fun w : ℂ => epsteinK N a b z w) := by
  intro w₀
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  let M : ℝ := |w₀.re - 1 / 2| + 2
  let κ : ℝ := π * z.im / (2 * (N : ℝ) ^ 2)
  have hκ : 0 < κ := by positivity
  let C₀ : ℝ := (Real.sqrt z.im / (N : ℝ)) * Real.exp ((M + 1) ^ 2 / (2 * κ)) *
    (∫ u : ℝ, Real.exp (-|u|)) * Real.exp (-π * z.im / (2 * (N : ℝ)))
  let u_bd : ℤ × ℤ → ℝ := fun p =>
    C₀ * Real.exp (-(π * z.im / (4 * (N : ℝ))) * (|(p.1 : ℝ)| + |(p.2 : ℝ)|))
  have hu_summ : Summable u_bd :=
    (summable_exp_neg_mul_abs_prod (by positivity : 0 < π * z.im / (4 * (N : ℝ)))).mul_left C₀
  let g : ℤ × ℤ → ℂ → ℂ := fun p s =>
    if (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 then epsteinMode N b p.1 p.2 z s else 0
  let g' : ℤ × ℤ → ℂ → ℂ := fun p s =>
    if (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 then
      ((Real.sqrt z.im / (N : ℝ) : ℝ) : ℂ) *
        ∫ u : ℝ, (u : ℂ) * epsteinIntegrand N b p.1 p.2 z s u
    else 0
  have hg_deriv : ∀ p s, s ∈ Metric.ball w₀ 1 → HasDerivAt (g p) (g' p s) s := by
    intro p s _
    dsimp only [g, g']
    split_ifs with h
    · exact hasDerivAt_epsteinMode hN b h.2.1 h.2.2 hz s
    · exact hasDerivAt_const s 0
  have hg'_bd : ∀ p s, s ∈ Metric.ball w₀ 1 → ‖g' p s‖ ≤ u_bd p := by
    intro p s hs
    dsimp only [g', u_bd]
    split_ifs with h
    · rw [Metric.mem_ball, Complex.dist_eq] at hs
      have hre_diff : |s.re - w₀.re| ≤ 1 := by
        have h1 : |s.re - w₀.re| = |(s - w₀).re| := by simp
        rw [h1]
        exact (Complex.abs_re_le_norm (s - w₀)).trans hs.le
      have hs_M : |s.re - 1 / 2| + 1 ≤ M := by
        have htri : |s.re - 1 / 2| ≤ |s.re - w₀.re| + |w₀.re - 1 / 2| := by
          simpa [sub_add_sub_cancel] using abs_add_le (s.re - w₀.re) (w₀.re - 1 / 2)
        dsimp only [M]; linarith
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hNpos.le)]
      let C1 : ℝ := Real.exp ((M + 1) ^ 2 / (2 * κ)) *
        Real.exp (-π * z.im / (2 * (N : ℝ))) *
        Real.exp (-(π * z.im / (4 * (N : ℝ))) * (|(p.1 : ℝ)| + |(p.2 : ℝ)|))
      have hint_le : ‖∫ u : ℝ, (u : ℂ) * epsteinIntegrand N b p.1 p.2 z s u‖ ≤
          C1 * ∫ u : ℝ, Real.exp (-|u|) := by
        calc ‖∫ u : ℝ, (u : ℂ) * epsteinIntegrand N b p.1 p.2 z s u‖
            ≤ ∫ u : ℝ, ‖(u : ℂ) * epsteinIntegrand N b p.1 p.2 z s u‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ u : ℝ, C1 * Real.exp (-|u|) := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
                (integrable_exp_neg_abs.const_mul C1) (ae_of_all _ fun u => ?_)
              dsimp only
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              have hu_exp : |u| ≤ Real.exp |u| := by linarith [Real.add_one_le_exp |u|]
              have hphase : ‖Complex.exp (-2 * π * I * (p.2 : ℂ) *
                  ((b.val : ℂ) + (p.1 : ℂ) * (z.re : ℂ)) / (N : ℂ))‖ = 1 := by
                rw [Complex.norm_exp]
                have harg : -2 * π * I * (p.2 : ℂ) *
                    ((b.val : ℂ) + (p.1 : ℂ) * (z.re : ℂ)) / (N : ℂ) =
                    (((-2 * π * (p.2 : ℝ) * ((b.val : ℝ) + (p.1 : ℝ) * z.re) / (N : ℝ) : ℝ) : ℂ) * I) := by
                  push_cast; ring
                rw [harg, mul_I_re, ofReal_im, neg_zero, Real.exp_zero]
              simp only [epsteinIntegrand, norm_mul, hphase, one_mul, Complex.norm_exp,
                Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
              have hre_s : ((s - 1 / 2) * (u : ℂ)).re = (s.re - 1 / 2) * u := by simp
              rw [hre_s]
              calc |u| * (Real.exp ((s.re - 1 / 2) * u) *
                    Real.exp (-π * z.im * ((p.1 : ℝ) ^ 2 * Real.exp u +
                      ((p.2 : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))))
                  ≤ Real.exp |u| * (Real.exp ((s.re - 1 / 2) * u) *
                    Real.exp (-π * z.im * ((p.1 : ℝ) ^ 2 * Real.exp u +
                      ((p.2 : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)))) :=
                    mul_le_mul_of_nonneg_right hu_exp (by positivity)
                _ = Real.exp (|u| + (s.re - 1 / 2) * u +
                    (-π * z.im * ((p.1 : ℝ) ^ 2 * Real.exp u +
                      ((p.2 : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)))) := by
                    rw [Real.exp_add, Real.exp_add]; ring
                _ ≤ C1 * Real.exp (-|u|) := by
                    dsimp only [C1, κ]
                    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
                    apply Real.exp_le_exp.mpr
                    have hsu : (s.re - 1 / 2) * u ≤ |s.re - 1 / 2| * |u| := by
                      calc (s.re - 1 / 2) * u ≤ |(s.re - 1 / 2) * u| := le_abs_self _
                        _ = |s.re - 1 / 2| * |u| := abs_mul _ _
                    have hMu : |u| + (s.re - 1 / 2) * u ≤ M * |u| := by nlinarith [abs_nonneg u]
                    have hsplit := exp_quad_ge_split hN h.2.1 h.2.2 hz u
                    have hu_bd := exp_quad_u_bound (M := M) hκ u
                    dsimp only [κ] at hu_bd
                    have hneg1 : -π * z.im * ((p.1 : ℝ) ^ 2 * Real.exp u + ((p.2 : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)) =
                        -(π * z.im * ((p.1 : ℝ) ^ 2 * Real.exp u + ((p.2 : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) := by ring
                    have hneg2 : -π * z.im / (2 * (N : ℝ)) = -(π * z.im / (2 * (N : ℝ))) := by ring
                    linarith
          _ = C1 * ∫ u : ℝ, Real.exp (-|u|) := integral_const_mul _ _
      calc (Real.sqrt z.im / (N : ℝ)) * ‖∫ u : ℝ, (u : ℂ) * epsteinIntegrand N b p.1 p.2 z s u‖
          ≤ (Real.sqrt z.im / (N : ℝ)) * (C1 * ∫ u : ℝ, Real.exp (-|u|)) :=
            mul_le_mul_of_nonneg_left hint_le (div_nonneg (Real.sqrt_nonneg _) hNpos.le)
        _ = C₀ * Real.exp (-(π * z.im / (4 * (N : ℝ))) * (|(p.1 : ℝ)| + |(p.2 : ℝ)|)) := by
            dsimp only [C₀, C1]; ring
    · rw [norm_zero]
      have hpos_int : 0 ≤ ∫ u : ℝ, Real.exp (-|u|) :=
        integral_nonneg fun _ => (Real.exp_pos _).le
      dsimp only [C₀]
      positivity
  have hg0 : Summable fun p => g p w₀ := by
    refine Summable.of_norm_bounded hu_summ fun p => ?_
    dsimp only [g, u_bd]
    split_ifs with h
    · have hbd := norm_epsteinMode_le hN b h.2.1 h.2.2 hz
        (show |w₀.re - 1 / 2| ≤ M by dsimp only [M]; linarith)
      dsimp only [C₀, κ]
      linarith
    · rw [norm_zero]
      have hpos_int : 0 ≤ ∫ u : ℝ, Real.exp (-|u|) :=
        integral_nonneg fun _ => (Real.exp_pos _).le
      dsimp only [C₀]
      positivity
  have hhd := hasDerivAt_tsum_of_isPreconnected hu_summ Metric.isOpen_ball
    (convex_ball w₀ 1).isPreconnected hg_deriv hg'_bd (Metric.mem_ball_self zero_lt_one)
    hg0 (Metric.mem_ball_self zero_lt_one)
  exact hhd.differentiableAt

/-- `epsteinLambda N a b z w` is holomorphic on `Ω = {w : ℂ | 1 / 2 < w.re ∧ w ≠ 1}`. -/
private lemma differentiableOn_epsteinLambda {N : ℕ} (hN : 1 ≤ N) (a b : ZMod N)
    {z : ℂ} (hz : 0 < z.im) :
    DifferentiableOn ℂ (fun w : ℂ => epsteinLambda N a b z w) {w : ℂ | 1 / 2 < w.re ∧ w ≠ 1} := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hz_ne : (z.im : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  intro w hw
  have h1 : DifferentiableAt ℂ (fun s : ℂ => epsteinC1 N a b s * ((z.im : ℂ) ^ s)) w := by
    unfold epsteinC1
    split_ifs with ha
    · have h2w0 : 2 * w ≠ 0 := by
        intro h; have := congr_arg Complex.re h; simp at this; linarith [hw.1]
      have h2w1 : 2 * w ≠ 1 := by
        intro h; have := congr_arg Complex.re h; simp at this; linarith [hw.1]
      have hzeta : DifferentiableAt ℂ
          (fun s : ℂ => HurwitzZeta.completedHurwitzZetaEven
            (((b.val : ℝ) / (N : ℝ) : ℝ) : UnitAddCircle) (2 * s)) w :=
        (HurwitzZeta.differentiableAt_completedHurwitzZetaEven _ (Or.inl h2w0) h2w1).comp w
          (differentiableAt_id.const_mul 2)
      have hpowN : DifferentiableAt ℂ (fun s : ℂ => (N : ℂ) ^ (-2 * s)) w :=
        (differentiableAt_id.const_mul (-2 : ℂ)).const_cpow (Or.inl hN_ne)
      have hpowy : DifferentiableAt ℂ (fun s : ℂ => (z.im : ℂ) ^ s) w :=
        differentiableAt_id.const_cpow (Or.inl hz_ne)
      exact (((hpowN.const_mul 2).mul hzeta).mul hpowy)
    · simp only [zero_mul]; exact differentiableAt_const (0 : ℂ)
  have h2 : DifferentiableAt ℂ (fun s : ℂ => epsteinC2 N a s * ((z.im : ℂ) ^ (1 - s))) w := by
    unfold epsteinC2
    have h2w0 : 2 * w - 1 ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp at this; linarith [hw.1]
    have h2w1 : 2 * w - 1 ≠ 1 := by
      intro h; apply hw.2
      linear_combination (1 / 2 : ℂ) * h
    have hzeta : DifferentiableAt ℂ
        (fun s : ℂ => HurwitzZeta.completedHurwitzZetaEven
          (((a.val : ℝ) / (N : ℝ) : ℝ) : UnitAddCircle) (2 * s - 1)) w :=
      (HurwitzZeta.differentiableAt_completedHurwitzZetaEven _ (Or.inl h2w0) h2w1).comp w
        ((differentiableAt_id.const_mul 2).sub_const 1)
    have hpowN : DifferentiableAt ℂ (fun s : ℂ => (N : ℂ) ^ (-2 * s)) w :=
      (differentiableAt_id.const_mul (-2 : ℂ)).const_cpow (Or.inl hN_ne)
    have hpowy : DifferentiableAt ℂ (fun s : ℂ => (z.im : ℂ) ^ (1 - s)) w :=
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).const_cpow (Or.inl hz_ne)
    exact (((hpowN.const_mul 2).mul hzeta).mul hpowy)
  have h3 : DifferentiableAt ℂ (fun s : ℂ => epsteinK N a b z s) w :=
    differentiable_epsteinK hN a b hz w
  exact ((h1.add h2).add h3).differentiableWithinAt

/-- Exponential substitution for the Gamma integral:
`∫ u : ℝ, exp (w * u) * exp (-a * exp u) = a ^ (-w) * Γ(w)` for `a > 0, 0 < w.re`. -/
private lemma integral_exp_mul_exp_neg_exp {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : 0 < w.re) :
    ∫ u : ℝ, Complex.exp (w * (u : ℂ)) * ((Real.exp (-a * Real.exp u) : ℝ) : ℂ) =
      ((a : ℂ) ^ (-w)) * Complex.Gamma w := by
  rw [Complex.Gamma_eq_integral hw, Complex.GammaIntegral]
  have hbij : Set.BijOn (fun u : ℝ => a * Real.exp u) univ (Ioi (0 : ℝ)) := by
    refine ⟨fun u _ => mul_pos ha (Real.exp_pos u), ?_, ?_⟩
    · intro u₁ _ u₂ _ heq
      have := mul_left_cancel₀ ha.ne' heq
      exact Real.exp_injective this
    · intro t ht
      exact ⟨Real.log (t / a), mem_univ _, by dsimp only; rw [Real.exp_log (div_pos ht ha), mul_div_cancel₀ _ ha.ne']⟩
  have hderiv : ∀ u ∈ (univ : Set ℝ), HasDerivWithinAt (fun x : ℝ => a * Real.exp x) (a * Real.exp u) univ u :=
    fun u _ => ((Real.hasDerivAt_exp u).const_mul a).hasDerivWithinAt
  have hsubst := MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv
    hbij.injOn (fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (w - 1))
  rw [hbij.image_eq, Measure.restrict_univ] at hsubst
  have hmul : ((a : ℂ) ^ w) *
      ∫ u : ℝ, Complex.exp (w * (u : ℂ)) * ((Real.exp (-a * Real.exp u) : ℝ) : ℂ) =
      ∫ t : ℝ in Ioi (0 : ℝ), ((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (w - 1) := by
    rw [hsubst, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    have hau_pos : 0 < a * Real.exp u := mul_pos ha (Real.exp_pos u)
    rw [abs_of_pos hau_pos, Complex.real_smul]
    have hpow : (((a * Real.exp u : ℝ) : ℂ) ^ (w - 1)) =
        ((a : ℂ) ^ (w - 1)) * Complex.exp ((w - 1) * (u : ℂ)) := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ha.le (Real.exp_pos u).le]
      congr 1
      rw [Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
        Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])]
      congr 1; ring
    have ha_mul : (a : ℂ) * ((a : ℂ) ^ (w - 1)) = (a : ℂ) ^ w := by
      rw [Complex.cpow_sub _ _ (by exact_mod_cast ha.ne'), Complex.cpow_one,
        mul_div_cancel₀ _ (by exact_mod_cast ha.ne')]
    have he_mul : ((Real.exp u : ℝ) : ℂ) * Complex.exp ((w - 1) * (u : ℂ)) =
        Complex.exp (w * (u : ℂ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; ring
    have hneg : -a * Real.exp u = -(a * Real.exp u) := by ring
    rw [hneg, hpow, Complex.ofReal_mul]
    calc ((a : ℂ) ^ w) * (Complex.exp (w * (u : ℂ)) * ((Real.exp (-(a * Real.exp u)) : ℝ) : ℂ))
        = ((a : ℂ) * ((a : ℂ) ^ (w - 1))) *
          ((((Real.exp u : ℝ) : ℂ) * Complex.exp ((w - 1) * (u : ℂ))) *
            ((Real.exp (-(a * Real.exp u)) : ℝ) : ℂ)) := by rw [ha_mul, he_mul]
      _ = ((a : ℂ) * ((Real.exp u : ℝ) : ℂ)) *
          (((Real.exp (-(a * Real.exp u)) : ℝ) : ℂ) *
            (((a : ℂ) ^ (w - 1)) * Complex.exp ((w - 1) * (u : ℂ)))) := by ring
  have ha_pow_ne : ((a : ℂ) ^ w) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    push Not
    intro h; exact absurd (Complex.ofReal_eq_zero.mp h) ha.ne'
  rw [← hmul, ← mul_assoc, ← Complex.cpow_add _ _ (by exact_mod_cast ha.ne'), neg_add_cancel,
    Complex.cpow_zero, one_mul]

/-- The open half-plane minus `{1}` is preconnected. -/
private lemma isPreconnected_halfPlane_sub_one :
    IsPreconnected {w : ℂ | 1 / 2 < w.re ∧ w ≠ 1} := by
  let Ω : Set ℂ := {w : ℂ | 1 / 2 < w.re ∧ w ≠ 1}
  have hpc : IsPathConnected Ω := by
    refine ⟨(2 : ℂ), ⟨by norm_num, by norm_num⟩, fun w hw => ?_⟩
    have hseg_im : ∀ {z : ℂ}, 1 / 2 < z.re → z.im ≠ 0 → JoinedIn Ω (2 : ℂ) z := by
      intro z hz_re hz_im
      refine ⟨{ toFun := fun t : unitInterval => ((1 - (t : ℝ) : ℝ) : ℂ) * (2 : ℂ) + ((t : ℝ) : ℂ) * z
                continuous_toFun := by fun_prop
                source' := by simp
                target' := by simp }, fun t => ?_⟩
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      change 1 / 2 < (((1 - (t : ℝ) : ℝ) : ℂ) * (2 : ℂ) + ((t : ℝ) : ℂ) * z).re ∧
        ((1 - (t : ℝ) : ℝ) : ℂ) * (2 : ℂ) + ((t : ℝ) : ℂ) * z ≠ 1
      refine ⟨?_, ?_⟩
      · simp only [add_re, mul_re, ofReal_re, ofReal_im, re_ofNat, im_ofNat, mul_zero, sub_zero,
          zero_mul]
        nlinarith [mul_nonneg ht0 (show 0 ≤ z.re - 1 / 2 by linarith)]
      · intro heq
        have him := congr_arg Complex.im heq
        simp only [add_im, mul_im, ofReal_re, ofReal_im, im_ofNat, mul_zero, re_ofNat, zero_mul,
          add_zero, zero_add, one_im] at him
        have ht_zero : (t : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right hz_im
        have hre := congr_arg Complex.re heq
        simp [ht_zero] at hre
    by_cases him : w.im ≠ 0
    · exact hseg_im hw.1 him
    · push Not at him
      have hjoin1 : JoinedIn Ω (2 : ℂ) (w + I) := hseg_im (by simpa using hw.1) (by simp [him])
      have hjoin2 : JoinedIn Ω (w + I) w := by
        refine ⟨{ toFun := fun t : unitInterval => w + ((1 - (t : ℝ) : ℝ) : ℂ) * I
                  continuous_toFun := by fun_prop
                  source' := by simp
                  target' := by simp }, fun t => ?_⟩
        change 1 / 2 < (w + ((1 - (t : ℝ) : ℝ) : ℂ) * I).re ∧
          w + ((1 - (t : ℝ) : ℝ) : ℂ) * I ≠ 1
        refine ⟨by simpa using hw.1, fun heq => ?_⟩
        have him' := congr_arg Complex.im heq
        simp [him] at him'
        have ht1 : (t : ℝ) = 1 := by linarith
        simp [ht1] at heq
        exact hw.2 heq
      exact hjoin1.trans hjoin2
  exact (IsPathConnected.isConnected hpc).isPreconnected

/-- 1D Poisson summation on a congruence class `d ≡ b (mod N)` at fixed `c, z, u`. -/
private lemma poisson_congruence_class {N : ℕ} (hN : 1 ≤ N) (b : ZMod N) (c : ℤ)
    {z : ℂ} (hz : 0 < z.im) (u : ℝ) :
    (∑' m : ℤ, ((Real.exp (-π * Real.exp u *
        ‖(c : ℂ) * z + ((m * (N : ℤ) + (b.val : ℤ) : ℤ) : ℂ)‖ ^ 2 / z.im) : ℝ) : ℂ)) =
      ((Real.sqrt z.im / (N : ℝ) : ℝ) : ℂ) * Complex.exp (-(u : ℂ) / 2) *
      ∑' r : ℤ, Complex.exp (-2 * π * I * (r : ℂ) * ((b.val : ℂ) + (c : ℂ) * (z.re : ℂ)) / (N : ℂ)) *
        ((Real.exp (-π * z.im * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) : ℝ) : ℂ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  let a_q : ℝ := z.im / (Real.exp u * (N : ℝ) ^ 2)
  have ha_pos : 0 < a_q := by positivity
  let α : ℝ := ((b.val : ℝ) + (c : ℝ) * z.re) / (N : ℝ)
  let b_q : ℂ := -(I * (α : ℂ))
  have hps := Complex.tsum_exp_neg_quadratic (a := (a_q : ℂ)) (by simpa using ha_pos) b_q
  have ha_sqrt : ((a_q : ℂ) ^ (1 / 2 : ℂ)) =
      ((Real.sqrt z.im / (N : ℝ) : ℝ) : ℂ) * Complex.exp (-(u : ℂ) / 2) := by
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hhalf, ← Complex.ofReal_cpow ha_pos.le, ← Real.sqrt_eq_rpow]
    have hsqrt_eq : Real.sqrt a_q = (Real.sqrt z.im / (N : ℝ)) * Real.exp (-u / 2) := by
      dsimp only [a_q]
      rw [Real.sqrt_div hz.le, Real.sqrt_mul (Real.exp_pos u).le, Real.sqrt_sq hNpos.le]
      have hre : Real.sqrt (Real.exp u) = Real.exp (u / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
      rw [hre, show Real.exp (-u / 2) = (Real.exp (u / 2))⁻¹ by rw [← Real.exp_neg]; congr 1; ring]
      field_simp [hNpos.ne', (Real.exp_pos (u / 2)).ne']
    rw [hsqrt_eq, Complex.ofReal_mul, Complex.ofReal_exp]
    congr 1; push_cast; ring
  have ha_sqrt_ne : ((a_q : ℂ) ^ (1 / 2 : ℂ)) ≠ 0 := by
    rw [ha_sqrt]
    refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    exact_mod_cast (div_pos (Real.sqrt_pos.mpr hz) hNpos).ne'
  have hstep : ∑' m : ℤ, Complex.exp (-π / (a_q : ℂ) * ((m : ℂ) + I * b_q) ^ 2) =
      ((a_q : ℂ) ^ (1 / 2 : ℂ)) * ∑' r : ℤ, Complex.exp (-π * (a_q : ℂ) * (r : ℂ) ^ 2 + 2 * π * b_q * (r : ℂ)) := by
    have hmul := congr_arg (fun w : ℂ => ((a_q : ℂ) ^ (1 / 2 : ℂ)) * w) hps
    have hcancel : ((a_q : ℂ) ^ (1 / 2 : ℂ)) * (1 / ((a_q : ℂ) ^ (1 / 2 : ℂ))) = 1 :=
      mul_one_div_cancel ha_sqrt_ne
    rw [← mul_assoc, hcancel, one_mul] at hmul
    exact hmul.symm
  have hmul_c := congr_arg (fun w : ℂ => ((Real.exp (-π * z.im * (c : ℝ) ^ 2 * Real.exp u) : ℝ) : ℂ) * w) hstep
  have hlhs : ∑' m : ℤ, ((Real.exp (-π * Real.exp u *
      ‖(c : ℂ) * z + ((m * (N : ℤ) + (b.val : ℤ) : ℤ) : ℂ)‖ ^ 2 / z.im) : ℝ) : ℂ) =
      ((Real.exp (-π * z.im * (c : ℝ) ^ 2 * Real.exp u) : ℝ) : ℂ) *
        ∑' m : ℤ, Complex.exp (-π / (a_q : ℂ) * ((m : ℂ) + I * b_q) ^ 2) := by
    rw [← tsum_mul_left]
    congr 1; ext m
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    have hnorm : ‖(c : ℂ) * z + ((m * (N : ℤ) + (b.val : ℤ) : ℤ) : ℂ)‖ ^ 2 =
        ((c : ℝ) * z.re + ((m : ℝ) * (N : ℝ) + (b.val : ℝ))) ^ 2 + ((c : ℝ) * z.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : ((c : ℂ) * z + ((m * (N : ℤ) + (b.val : ℤ) : ℤ) : ℂ)).re =
          (c : ℝ) * z.re + ((m : ℝ) * (N : ℝ) + (b.val : ℝ)) := by simp
      have him : ((c : ℂ) * z + ((m * (N : ℤ) + (b.val : ℤ) : ℤ) : ℂ)).im =
          (c : ℝ) * z.im := by simp
      rw [hre, him]; ring
    have hIb : I * b_q = (α : ℂ) := by
      dsimp only [b_q]
      rw [mul_neg, ← mul_assoc, I_mul_I]; ring
    rw [hnorm, hIb]
    have hrew : -π * Real.exp u *
        (((c : ℝ) * z.re + ((m : ℝ) * (N : ℝ) + (b.val : ℝ))) ^ 2 + ((c : ℝ) * z.im) ^ 2) / z.im =
        (-π * z.im * (c : ℝ) ^ 2 * Real.exp u) +
        (-π / a_q * ((m : ℝ) + α) ^ 2) := by
      dsimp only [a_q, α]
      field_simp [hz.ne', hNpos.ne', (Real.exp_pos u).ne']
      ring
    rw [hrew]; push_cast; ring
  have hrhs : ((Real.sqrt z.im / (N : ℝ) : ℝ) : ℂ) * Complex.exp (-(u : ℂ) / 2) *
      ∑' r : ℤ, Complex.exp (-2 * π * I * (r : ℂ) * ((b.val : ℂ) + (c : ℂ) * (z.re : ℂ)) / (N : ℂ)) *
        ((Real.exp (-π * z.im * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) : ℝ) : ℂ) =
      ((Real.exp (-π * z.im * (c : ℝ) ^ 2 * Real.exp u) : ℝ) : ℂ) *
        (((a_q : ℂ) ^ (1 / 2 : ℂ)) *
          ∑' r : ℤ, Complex.exp (-π * (a_q : ℂ) * (r : ℂ) ^ 2 + 2 * π * b_q * (r : ℂ))) := by
    rw [ha_sqrt, ← tsum_mul_left, ← mul_assoc, ← tsum_mul_left]
    congr 1; ext r
    have hterm : Complex.exp (-2 * π * I * (r : ℂ) * ((b.val : ℂ) + (c : ℂ) * (z.re : ℂ)) / (N : ℂ)) *
        ((Real.exp (-π * z.im * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) : ℝ) : ℂ) =
        ((Real.exp (-π * z.im * (c : ℝ) ^ 2 * Real.exp u) : ℝ) : ℂ) *
        Complex.exp (-π * (a_q : ℂ) * (r : ℂ) ^ 2 + 2 * π * b_q * (r : ℂ)) := by
      rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      dsimp only [a_q, b_q, α]
      have hexp_inv : (Real.exp (-u) : ℝ) = (Real.exp u)⁻¹ := Real.exp_neg u
      rw [hexp_inv]
      push_cast
      have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
      have he_ne : ((Real.exp u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos u).ne'
      field_simp [hN_ne, he_ne]
      ring
    calc ((Real.sqrt z.im / (N : ℝ) : ℝ) : ℂ) * Complex.exp (-(u : ℂ) / 2) *
          (Complex.exp (-2 * π * I * (r : ℂ) * ((b.val : ℂ) + (c : ℂ) * (z.re : ℂ)) / (N : ℂ)) *
            ((Real.exp (-π * z.im * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) : ℝ) : ℂ))
        = ((Real.sqrt z.im / (N : ℝ) : ℝ) : ℂ) * Complex.exp (-(u : ℂ) / 2) *
          (((Real.exp (-π * z.im * (c : ℝ) ^ 2 * Real.exp u) : ℝ) : ℂ) *
            Complex.exp (-π * (a_q : ℂ) * (r : ℂ) ^ 2 + 2 * π * b_q * (r : ℂ))) := by rw [hterm]
      _ = _ := by ring
  rw [hlhs, hrhs, hmul_c]

/-- Positive-definite lower bound for `‖c z + d‖²` when `z.im > 0`. -/
private lemma norm_linear_sq_ge {z : ℂ} (_hz : 0 < z.im) (c d : ℤ) :
    min (1 / 4) (z.im ^ 2 / (2 + 8 * z.re ^ 2)) * ((c : ℝ) ^ 2 + (d : ℝ) ^ 2) ≤
      ‖(c : ℂ) * z + (d : ℂ)‖ ^ 2 := by
  let κ : ℝ := min (1 / 4) (z.im ^ 2 / (2 + 8 * z.re ^ 2))
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : ((c : ℂ) * z + (d : ℂ)).re = (c : ℝ) * z.re + (d : ℝ) := by simp
  have him : ((c : ℂ) * z + (d : ℂ)).im = (c : ℝ) * z.im := by simp
  rw [hre, him]
  by_cases hcd : |(c : ℝ) * z.re| ≤ |(d : ℝ)| / 2
  · have h1 : |(d : ℝ)| / 2 ≤ |(c : ℝ) * z.re + (d : ℝ)| := by
      have := abs_sub_abs_le_abs_sub (d : ℝ) (-((c : ℝ) * z.re))
      rw [sub_neg_eq_add, abs_neg, add_comm] at this
      linarith
    have hsq1 : (d : ℝ) ^ 2 / 4 ≤ ((c : ℝ) * z.re + (d : ℝ)) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) h1 2
      rw [div_pow, sq_abs, sq_abs] at h; linarith
    have hκ1 : κ ≤ 1 / 4 := min_le_left _ _
    have hκ2 : κ ≤ z.im ^ 2 :=
      (min_le_right _ _).trans (div_le_self (sq_nonneg _) (by nlinarith [sq_nonneg z.re]))
    nlinarith [sq_nonneg (c : ℝ), sq_nonneg (d : ℝ)]
  · push Not at hcd
    have hsq_d : (d : ℝ) ^ 2 ≤ 4 * (c : ℝ) ^ 2 * z.re ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hcd.le 2
      rw [div_pow, abs_mul, mul_pow, sq_abs, sq_abs, sq_abs] at h
      linarith
    have hsum : (c : ℝ) ^ 2 + (d : ℝ) ^ 2 ≤ (1 + 4 * z.re ^ 2) * (c : ℝ) ^ 2 := by nlinarith
    have hκ2 : κ ≤ z.im ^ 2 / (2 + 8 * z.re ^ 2) := min_le_right _ _
    have hmul : κ * (2 + 8 * z.re ^ 2) ≤ z.im ^ 2 := (le_div_iff₀ (by positivity)).mp hκ2
    nlinarith [sq_nonneg (c : ℝ), sq_nonneg ((c : ℝ) * z.re + (d : ℝ))]

/-- Helper: `∑' n : ℤ, (|n| ^ p)⁻¹` is summable for `1 < p`. -/
private lemma summable_inv_abs_int_rpow {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℤ => (|(n : ℝ)| ^ p)⁻¹) := by
  have hnat : Summable (fun k : ℕ => ((k : ℝ) ^ p)⁻¹) := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using
      (Real.summable_nat_rpow_inv (p := p)).mpr hp
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat.congr fun k => by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)],
    hnat.congr fun k => by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]⟩

/-- Elementary bound on `((c² + d²)^σ)⁻¹` for `(c, d) ≠ (0, 0)` and `σ > 1`. -/
private lemma inv_sq_add_sq_rpow_le {σ : ℝ} (hσ : 1 < σ) {p : ℤ × ℤ} (hp : p ≠ (0, 0)) :
    (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ σ)⁻¹ ≤
      (if p.1 = 0 then (|(p.2 : ℝ)| ^ σ)⁻¹ else 0) +
      (if p.2 = 0 then (|(p.1 : ℝ)| ^ σ)⁻¹ else 0) +
      (|(p.1 : ℝ)| ^ σ)⁻¹ * (|(p.2 : ℝ)| ^ σ)⁻¹ := by
  have hnn : 0 ≤ (|(p.1 : ℝ)| ^ σ)⁻¹ * (|(p.2 : ℝ)| ^ σ)⁻¹ := by positivity
  by_cases h1 : p.1 = 0
  · have h2 : p.2 ≠ 0 := fun h2 => hp (Prod.ext h1 h2)
    have hp2_ge : (1 : ℝ) ≤ |(p.2 : ℝ)| := by exact_mod_cast Int.one_le_abs h2
    have hle : |(p.2 : ℝ)| ^ σ ≤ (|(p.2 : ℝ)| ^ (2 : ℕ)) ^ σ :=
      Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith)
    have hinv : (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ σ)⁻¹ ≤ (|(p.2 : ℝ)| ^ σ)⁻¹ := by
      rw [h1, Int.cast_zero, sq, mul_zero, zero_add, ← sq_abs]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _) hle
    rw [if_pos h1, if_neg h2]
    linarith
  · by_cases h2 : p.2 = 0
    · have hp1_ge : (1 : ℝ) ≤ |(p.1 : ℝ)| := by exact_mod_cast Int.one_le_abs h1
      have hle : |(p.1 : ℝ)| ^ σ ≤ (|(p.1 : ℝ)| ^ (2 : ℕ)) ^ σ :=
        Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith)
      have hinv : (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ σ)⁻¹ ≤ (|(p.1 : ℝ)| ^ σ)⁻¹ := by
        rw [h2, Int.cast_zero, zero_pow two_ne_zero, add_zero, ← sq_abs]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _) hle
      rw [if_neg h1, if_pos h2]
      linarith
    · have hge : |(p.1 : ℝ)| * |(p.2 : ℝ)| ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
        have hsq := sq_nonneg (|(p.1 : ℝ)| - |(p.2 : ℝ)|)
        rw [sub_sq, sq_abs, sq_abs] at hsq
        nlinarith [abs_nonneg (p.1 : ℝ), abs_nonneg (p.2 : ℝ)]
      have hp1_pos : 0 < |(p.1 : ℝ)| := abs_pos.mpr (by exact_mod_cast h1)
      have hp2_pos : 0 < |(p.2 : ℝ)| := abs_pos.mpr (by exact_mod_cast h2)
      have hinv : (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ σ)⁻¹ ≤
          (|(p.1 : ℝ)| ^ σ)⁻¹ * (|(p.2 : ℝ)| ^ σ)⁻¹ := by
        rw [← mul_inv, ← Real.mul_rpow hp1_pos.le hp2_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos (mul_pos hp1_pos hp2_pos) _)
          (Real.rpow_le_rpow (mul_pos hp1_pos hp2_pos).le hge (by linarith))
      rw [if_neg h1, if_neg h2, zero_add, zero_add]
      exact hinv

/-- Summability of the 2D Epstein series for `1 < w.re`. -/
private lemma summable_epstein_2d {z w : ℂ} (hz : 0 < z.im) (hw : 1 < w.re) :
    Summable (fun p : ℤ × ℤ =>
      if p = (0, 0) then (0 : ℝ) else
        ‖(z.im : ℂ) ^ w / (‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ : ℂ) ^ (2 * w)‖) := by
  let κ : ℝ := min (1 / 4) (z.im ^ 2 / (2 + 8 * z.re ^ 2))
  have hκ : 0 < κ := lt_min (by norm_num) (by positivity)
  have h1d : Summable (fun n : ℤ => (|(n : ℝ)| ^ w.re)⁻¹) := summable_inv_abs_int_rpow hw
  let C : ℝ := z.im ^ w.re * κ ^ (-w.re)
  have hs1 : Summable (fun p : ℤ × ℤ => if p.1 = 0 then (|(p.2 : ℝ)| ^ w.re)⁻¹ else 0) := by
    rw [summable_prod_of_nonneg (fun _ => by split_ifs <;> positivity)]
    refine ⟨fun c => by by_cases hc : c = 0 <;> simp [hc, h1d, summable_zero], ?_⟩
    have h0 : (fun c : ℤ => ∑' d : ℤ, if c = 0 then (|(d : ℝ)| ^ w.re)⁻¹ else 0) =
        fun c : ℤ => if c = 0 then ∑' d : ℤ, (|(d : ℝ)| ^ w.re)⁻¹ else 0 := by
      ext c; split_ifs <;> simp
    rw [h0]
    exact summable_of_ne_finset_zero (s := {0}) fun c hc => by
      rw [if_neg (fun h => hc (Finset.mem_singleton.mpr h))]
  have hs2 : Summable (fun p : ℤ × ℤ => if p.2 = 0 then (|(p.1 : ℝ)| ^ w.re)⁻¹ else 0) := by
    rw [summable_prod_of_nonneg (fun _ => by split_ifs <;> positivity)]
    refine ⟨fun c => summable_of_ne_finset_zero (s := {0}) fun d hd => by
        rw [if_neg (fun h => hd (Finset.mem_singleton.mpr h))], ?_⟩
    have h0 : (fun c : ℤ => ∑' d : ℤ, if d = 0 then (|(c : ℝ)| ^ w.re)⁻¹ else 0) =
        fun c : ℤ => (|(c : ℝ)| ^ w.re)⁻¹ := by
      ext c; rw [tsum_ite_eq]
    rw [h0]; exact h1d
  have hs3 : Summable (fun p : ℤ × ℤ => (|(p.1 : ℝ)| ^ w.re)⁻¹ * (|(p.2 : ℝ)| ^ w.re)⁻¹) :=
    h1d.mul_of_nonneg h1d (fun _ => by positivity) (fun _ => by positivity)
  have hbound_summ : Summable (fun p : ℤ × ℤ => C * ((if p.1 = 0 then (|(p.2 : ℝ)| ^ w.re)⁻¹ else 0) +
      (if p.2 = 0 then (|(p.1 : ℝ)| ^ w.re)⁻¹ else 0) +
      (|(p.1 : ℝ)| ^ w.re)⁻¹ * (|(p.2 : ℝ)| ^ w.re)⁻¹)) :=
    ((hs1.add hs2).add hs3).mul_left C
  refine Summable.of_nonneg_of_le (fun p => by split_ifs <;> positivity) (fun p => ?_) hbound_summ
  by_cases hp : p = (0, 0)
  · rw [if_pos hp]
    dsimp only [C]
    refine mul_nonneg (by positivity) (add_nonneg (add_nonneg ?_ ?_) (by positivity))
    · split_ifs <;> positivity
    · split_ifs <;> positivity
  · rw [if_neg hp]
    have hcd_pos : 0 < (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
      by_contra hle; push Not at hle
      have h1 : (p.1 : ℝ) = 0 := by nlinarith [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)]
      have h2 : (p.2 : ℝ) = 0 := by nlinarith [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)]
      exact hp (Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2))
    have hsq_ge := norm_linear_sq_ge hz p.1 p.2
    have hnorm_pos : 0 < ‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ := by
      have hsq_pos : 0 < ‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ ^ 2 := lt_of_lt_of_le (mul_pos hκ hcd_pos) hsq_ge
      exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm (sq_pos_iff.mp hsq_pos))
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hz,
      Complex.norm_cpow_eq_rpow_re_of_pos hnorm_pos, show (2 * w).re = 2 * w.re by simp]
    have hpow_le : (‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ ^ (2 * w.re))⁻¹ ≤
        κ ^ (-w.re) * (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ w.re)⁻¹ := by
      have hpow_eq : ‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ ^ (2 * w.re) =
          (‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ ^ 2) ^ w.re := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]
      rw [hpow_eq, Real.rpow_neg hκ.le, ← mul_inv, ← Real.mul_rpow hκ.le hcd_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos (mul_pos hκ hcd_pos) _)
        (Real.rpow_le_rpow (mul_pos hκ hcd_pos).le hsq_ge (by linarith))
    have hdiv_le : z.im ^ w.re / ‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ ^ (2 * w.re) ≤
        C * (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ w.re)⁻¹ := by
      rw [div_eq_mul_inv]; dsimp only [C]; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hpow_le (Real.rpow_pos_of_pos hz _).le
    exact hdiv_le.trans (mul_le_mul_of_nonneg_left (inv_sq_add_sq_rpow_le hw hp) (by positivity))

/-- Integrability of `exp (α * u) * exp (-A * exp u)` on `ℝ` for `α > 0, A > 0`. -/
private lemma integrable_exp_mul_exp_neg_exp {α A : ℝ} (hα : 0 < α) (hA : 0 < A) :
    Integrable (fun u : ℝ => Real.exp (α * u) * Real.exp (-A * Real.exp u)) volume := by
  have hpos : ∀ u : ℝ, 0 ≤ Real.exp (α * u) * Real.exp (-A * Real.exp u) := fun _ => by positivity
  have hint_neg : IntegrableOn (fun u : ℝ => Real.exp (α * u) * Real.exp (-A * Real.exp u)) (Iic 0) volume := by
    refine (integrableOn_exp_mul_Iic hα 0).mono'
      ((by fun_prop : Continuous _).aestronglyMeasurable) (ae_of_all _ fun u => ?_)
    rw [Real.norm_of_nonneg (hpos u)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (by nlinarith [Real.exp_pos u]))
  have hint_pos : IntegrableOn (fun u : ℝ => Real.exp (α * u) * Real.exp (-A * Real.exp u)) (Ioi 0) volume := by
    refine ((integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) 0).const_mul
        (Real.exp ((α + 1) ^ 2 / (2 * A) + A))).mono'
      ((by fun_prop : Continuous _).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
    have hu0 : 0 < u := hu
    rw [Real.norm_of_nonneg (hpos u), ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hbd := exp_quad_u_bound (M := α) hA u
    rw [abs_of_pos hu0] at hbd
    have he_le : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith
  rw [← integrableOn_univ, ← Iic_union_Ioi]
  exact hint_neg.union hint_pos

/-- Division of positive reals raised to a complex power. -/
private lemma ofReal_div_cpow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (w : ℂ) :
    (((x / y : ℝ) : ℂ) ^ w) = ((x : ℂ) ^ w) / ((y : ℂ) ^ w) := by
  have hy_ne : ((y : ℂ) ^ w) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; push Not
    intro h; exact absurd (Complex.ofReal_eq_zero.mp h) hy.ne'
  rw [eq_div_iff hy_ne, ← Complex.mul_cpow_ofReal_nonneg (div_nonneg hx hy.le) hy.le,
    ← Complex.ofReal_mul, div_mul_cancel₀ _ hy.ne']

/-- Square of a nonneg real raised to a complex power. -/
private lemma ofReal_sq_cpow {x : ℝ} (hx : 0 ≤ x) (w : ℂ) :
    (((x ^ 2 : ℝ) : ℂ) ^ w) = ((x : ℂ) ^ (2 * w)) := by
  by_cases hx0 : x = 0
  · subst hx0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Complex.ofReal_zero]
    by_cases hw : w = 0
    · simp [hw]
    · rw [Complex.zero_cpow hw, Complex.zero_cpow (mul_ne_zero two_ne_zero hw)]
  · rw [sq, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx hx,
      ← Complex.cpow_add _ _ (by exact_mod_cast hx0), ← two_mul]

/-- Helper: `c = 0` part of the congruence Epstein sum equals `epsteinC1 N a b w * y^w`. -/
private lemma epstein_c0_part {N : ℕ} (hN : 2 ≤ N) (a b : ZMod N) {z w : ℂ}
    (_hz : 0 < z.im) (hw : 1 < w.re) :
    Complex.Gammaℝ (2 * w) *
      (∑' p : ℤ × ℤ, if p.1 = 0 ∧ (p.1 : ZMod N) = a ∧ (p.2 : ZMod N) = b then
        (z.im : ℂ) ^ w / (‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ : ℂ) ^ (2 * w) else 0) =
      epsteinC1 N a b w * ((z.im : ℂ) ^ w) := by
  have : NeZero N := ⟨by omega⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have h2w : 1 < (2 * w).re := by simp; linarith
  unfold epsteinC1
  by_cases ha : a = 0
  · simp only [ha, ↓reduceIte]
    let φ : ℤ → ℤ × ℤ := fun m => (0, m * (N : ℤ) + (b.val : ℤ))
    have hφ_inj : Function.Injective φ := fun m₁ m₂ heq => by
      have h2 := (Prod.mk.inj heq).2
      have hN0 : (N : ℤ) ≠ 0 := by omega
      exact mul_right_cancel₀ hN0 (by linarith)
    have htsum_eq :
        (∑' p : ℤ × ℤ, if p.1 = 0 ∧ (p.1 : ZMod N) = 0 ∧ (p.2 : ZMod N) = b then
          (z.im : ℂ) ^ w / (‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ : ℂ) ^ (2 * w) else 0) =
        ∑' m : ℤ, (z.im : ℂ) ^ w / ((|(m : ℝ) * (N : ℝ) + (b.val : ℝ)| : ℝ) : ℂ) ^ (2 * w) := by
      refine tsum_eq_tsum_of_ne_zero_bij (i := fun m => φ m.1)
        (fun m₁ m₂ h => Subtype.ext (hφ_inj h)) ?_ ?_
      · intro p hp
        rw [Function.mem_support] at hp
        split_ifs at hp with h
        · have hd_mod : ((p.2 - (b.val : ℤ) : ℤ) : ZMod N) = 0 := by simp [h.2.2]
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hd_mod
          obtain ⟨m, hm⟩ := hd_mod
          have hp_eq : φ m = p := Prod.ext h.1.symm (by dsimp only [φ]; linarith)
          refine ⟨⟨m, ?_⟩, hp_eq⟩
          rw [Function.mem_support]
          have hval : (z.im : ℂ) ^ w / ((|(m : ℝ) * (N : ℝ) + (b.val : ℝ)| : ℝ) : ℂ) ^ (2 * w) =
              (z.im : ℂ) ^ w / (‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ : ℂ) ^ (2 * w) := by
            rw [← hp_eq]
            simp only [φ, Int.cast_zero, zero_mul, zero_add]
            congr 2
            rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
            push_cast; rfl
          rwa [hval]
        · exact absurd rfl hp
      · intro m
        have hcong : ((m.1 * (N : ℤ) + (b.val : ℤ) : ℤ) : ZMod N) = b := by
          simp
        simp only [φ, Int.cast_zero, hcong, and_self, ↓reduceIte, zero_mul, zero_add]
        congr 2
        rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
        push_cast; rfl
    have hhz := HurwitzZeta.hasSum_int_completedHurwitzZetaEven ((b.val : ℝ) / (N : ℝ)) h2w
    have hhz_sum : (∑' m : ℤ, Complex.Gammaℝ (2 * w) / (↑|(m : ℝ) + (b.val : ℝ) / (N : ℝ)| : ℂ) ^ (2 * w)) =
        2 * HurwitzZeta.completedHurwitzZetaEven (((b.val : ℝ) / (N : ℝ) : ℝ) : UnitAddCircle) (2 * w) := by
      have h2 := congr_arg (fun c : ℂ => 2 * c) hhz.tsum_eq
      rw [← tsum_mul_left] at h2
      rw [← h2]
      congr 1; ext m; ring
    rw [htsum_eq, ← tsum_mul_left]
    have hfactor : ∀ m : ℤ,
        Complex.Gammaℝ (2 * w) * ((z.im : ℂ) ^ w / ((|(m : ℝ) * (N : ℝ) + (b.val : ℝ)| : ℝ) : ℂ) ^ (2 * w)) =
        ((N : ℂ) ^ (-2 * w) * (z.im : ℂ) ^ w) *
          (Complex.Gammaℝ (2 * w) / (↑|(m : ℝ) + (b.val : ℝ) / (N : ℝ)| : ℂ) ^ (2 * w)) := by
      intro m
      have habs_eq : |(m : ℝ) * (N : ℝ) + (b.val : ℝ)| = (N : ℝ) * |(m : ℝ) + (b.val : ℝ) / (N : ℝ)| := by
        have h1 : (m : ℝ) * (N : ℝ) + (b.val : ℝ) = (N : ℝ) * ((m : ℝ) + (b.val : ℝ) / (N : ℝ)) := by
          field_simp [hNpos.ne']
        rw [h1, abs_mul, abs_of_pos hNpos]
      rw [habs_eq, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hNpos.le (abs_nonneg _),
        Complex.ofReal_natCast, show (-2 : ℂ) * w = -(2 * w) by ring, Complex.cpow_neg]
      have hpow_ne : (N : ℂ) ^ (2 * w) ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; exact absurd h hN_ne
      field_simp [hpow_ne]
    simp_rw [hfactor]
    rw [tsum_mul_left, hhz_sum]
    ring
  · simp only [ha, ↓reduceIte, zero_mul]
    have hzero : ∀ p : ℤ × ℤ, (if p.1 = 0 ∧ (p.1 : ZMod N) = a ∧ (p.2 : ZMod N) = b then
        (z.im : ℂ) ^ w / (‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ : ℂ) ^ (2 * w) else 0) = 0 := by
      intro p; split_ifs with h
      · exfalso; rw [h.1, Int.cast_zero] at h; exact ha h.2.1.symm
      · rfl
    simp [hzero]

/-- Helper: `r = 0` integrated part equals `epsteinC2 N a w * y^{1-w}`. -/
private lemma epstein_r0_part {N : ℕ} (hN : 2 ≤ N) (a : ZMod N) {z w : ℂ}
    (hz : 0 < z.im) (hw : 1 < w.re) :
    (∑' c : ℤ, ∫ u : ℝ,
      if (c : ZMod N) = a ∧ c ≠ 0 then
        ((Real.sqrt z.im / (N : ℝ) : ℝ) : ℂ) * Complex.exp ((w - 1 / 2) * (u : ℂ)) *
          ((Real.exp (-π * z.im * (c : ℝ) ^ 2 * Real.exp u) : ℝ) : ℂ)
      else 0) =
    epsteinC2 N a w * ((z.im : ℂ) ^ (1 - w)) := by
  have : NeZero N := ⟨by omega⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hw_half : 0 < (w - 1 / 2).re := by simp; linarith
  have h2w1 : 1 < (2 * w - 1).re := by simp; linarith
  have hterm_eval : ∀ c : ℤ,
      (∫ u : ℝ, if (c : ZMod N) = a ∧ c ≠ 0 then
        ((Real.sqrt z.im / (N : ℝ) : ℝ) : ℂ) * Complex.exp ((w - 1 / 2) * (u : ℂ)) *
          ((Real.exp (-π * z.im * (c : ℝ) ^ 2 * Real.exp u) : ℝ) : ℂ)
      else 0) =
      if (c : ZMod N) = a ∧ c ≠ 0 then
        ((N : ℂ) ^ (-1 : ℂ)) * ((z.im : ℂ) ^ (1 - w)) *
          Complex.Gammaℝ (2 * w - 1) / (((|(c : ℝ)| : ℝ) : ℂ) ^ (2 * w - 1))
      else 0 := by
    intro c
    split_ifs with h
    · have hc_sq_pos : 0 < (c : ℝ) ^ 2 := sq_pos_of_ne_zero (by exact_mod_cast h.2)
      let A : ℝ := π * z.im * (c : ℝ) ^ 2
      have hA_pos : 0 < A := by positivity
      have heq : (fun u : ℝ => ((Real.sqrt z.im / (N : ℝ) : ℝ) : ℂ) *
          Complex.exp ((w - 1 / 2) * (u : ℂ)) *
          ((Real.exp (-π * z.im * (c : ℝ) ^ 2 * Real.exp u) : ℝ) : ℂ)) =
          fun u : ℝ => ((Real.sqrt z.im / (N : ℝ) : ℝ) : ℂ) *
            (Complex.exp ((w - 1 / 2) * (u : ℂ)) * ((Real.exp (-A * Real.exp u) : ℝ) : ℂ)) := by
        ext u; dsimp only [A]; ring
      rw [heq, integral_const_mul, integral_exp_mul_exp_neg_exp hA_pos hw_half]
      rw [Complex.Gammaℝ, show -(2 * w - 1) / 2 = -(w - 1 / 2) by ring,
        show (2 * w - 1) / 2 = w - 1 / 2 by ring]
      have hA_cpow : ((A : ℂ) ^ (-(w - 1 / 2))) =
          (π : ℂ) ^ (-(w - 1 / 2)) * ((z.im : ℂ) ^ (-(w - 1 / 2))) *
          (((|(c : ℝ)| : ℝ) : ℂ) ^ (2 * w - 1))⁻¹ := by
        dsimp only [A]
        rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (sq_nonneg _),
          Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le hz.le]
        congr 1
        rw [← sq_abs (c : ℝ), ofReal_sq_cpow (abs_nonneg _),
          show 2 * (-(w - 1 / 2)) = -(2 * w - 1) by ring, Complex.cpow_neg]
      have hy_comb : ((Real.sqrt z.im : ℝ) : ℂ) * ((z.im : ℂ) ^ (-(w - 1 / 2))) =
          (z.im : ℂ) ^ (1 - w) := by
        rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hz.le,
          ← Complex.cpow_add _ _ (by exact_mod_cast hz.ne')]
        congr 1; push_cast; ring
      rw [hA_cpow, Complex.ofReal_div, Complex.cpow_neg_one]
      calc ((Real.sqrt z.im : ℝ) : ℂ) / (N : ℂ) *
            ((π : ℂ) ^ (-(w - 1 / 2)) * (z.im : ℂ) ^ (-(w - 1 / 2)) *
              (((|(c : ℝ)| : ℝ) : ℂ) ^ (2 * w - 1))⁻¹ * Complex.Gamma (w - 1 / 2))
          = (N : ℂ)⁻¹ * (((Real.sqrt z.im : ℝ) : ℂ) * (z.im : ℂ) ^ (-(w - 1 / 2))) *
            ((π : ℂ) ^ (-(w - 1 / 2)) * Complex.Gamma (w - 1 / 2)) /
            (((|(c : ℝ)| : ℝ) : ℂ) ^ (2 * w - 1)) := by ring
        _ = _ := by rw [hy_comb]
    · exact integral_zero _ _
  simp_rw [hterm_eval]
  have hhz := HurwitzZeta.hasSum_int_completedHurwitzZetaEven ((a.val : ℝ) / (N : ℝ)) h2w1
  have hhz_sum : (∑' m : ℤ, Complex.Gammaℝ (2 * w - 1) / (↑|(m : ℝ) + (a.val : ℝ) / (N : ℝ)| : ℂ) ^ (2 * w - 1)) =
      2 * HurwitzZeta.completedHurwitzZetaEven (((a.val : ℝ) / (N : ℝ) : ℝ) : UnitAddCircle) (2 * w - 1) := by
    have h1 := congr_arg (fun c : ℂ => 2 * c) hhz.tsum_eq
    rw [← tsum_mul_left] at h1
    rw [← h1]
    congr 1; ext m; ring
  let φ : ℤ → ℤ := fun m => m * (N : ℤ) + (a.val : ℤ)
  have hφ_inj : Function.Injective φ := fun m₁ m₂ h => by
    have hN0 : (N : ℤ) ≠ 0 := by omega
    exact mul_right_cancel₀ hN0 (by dsimp only [φ] at h; linarith)
  have h2w1_ne : (2 * w - 1 : ℂ) ≠ 0 := by
    intro h0; have := congr_arg Complex.re h0; simp at this; linarith
  have htsum_eq :
      (∑' c : ℤ, if (c : ZMod N) = a ∧ c ≠ 0 then
        (N : ℂ) ^ (-1 : ℂ) * (z.im : ℂ) ^ (1 - w) *
          Complex.Gammaℝ (2 * w - 1) / (((|(c : ℝ)| : ℝ) : ℂ) ^ (2 * w - 1)) else 0) =
      ∑' m : ℤ, ((N : ℂ) ^ (-2 * w) * (z.im : ℂ) ^ (1 - w)) *
        (Complex.Gammaℝ (2 * w - 1) / (↑|(m : ℝ) + (a.val : ℝ) / (N : ℝ)| : ℂ) ^ (2 * w - 1)) := by
    have hval_m : ∀ m : ℤ,
        ((N : ℂ) ^ (-2 * w) * (z.im : ℂ) ^ (1 - w)) *
          (Complex.Gammaℝ (2 * w - 1) / (↑|(m : ℝ) + (a.val : ℝ) / (N : ℝ)| : ℂ) ^ (2 * w - 1)) =
        if (φ m : ZMod N) = a ∧ φ m ≠ 0 then
          (N : ℂ) ^ (-1 : ℂ) * (z.im : ℂ) ^ (1 - w) *
            Complex.Gammaℝ (2 * w - 1) / (((|(φ m : ℝ)| : ℝ) : ℂ) ^ (2 * w - 1)) else 0 := by
      intro m
      have hcong : ((φ m : ℤ) : ZMod N) = a := by simp [φ]
      by_cases hm0 : φ m = 0
      · have hzero_real : (m : ℝ) + (a.val : ℝ) / (N : ℝ) = 0 := by
          have h1 : (m : ℝ) * (N : ℝ) + (a.val : ℝ) = 0 := by exact_mod_cast hm0
          field_simp [hNpos.ne']; linarith
        rw [if_neg (fun h => h.2 hm0), hzero_real, abs_zero, Complex.ofReal_zero,
          Complex.zero_cpow h2w1_ne, div_zero, mul_zero]
      · simp only [hcong, hm0, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        have habs_eq : |(φ m : ℝ)| = (N : ℝ) * |(m : ℝ) + (a.val : ℝ) / (N : ℝ)| := by
          have h1 : (φ m : ℝ) = (N : ℝ) * ((m : ℝ) + (a.val : ℝ) / (N : ℝ)) := by
            dsimp only [φ]; push_cast; field_simp [hNpos.ne']
          rw [h1, abs_mul, abs_of_pos hNpos]
        rw [habs_eq, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hNpos.le (abs_nonneg _),
          Complex.ofReal_natCast, Complex.cpow_neg_one]
        have hN_pow : (N : ℂ)⁻¹ / (N : ℂ) ^ (2 * w - 1) = (N : ℂ) ^ (-2 * w) := by
          rw [← Complex.cpow_neg_one, div_eq_mul_inv, ← Complex.cpow_neg,
            ← Complex.cpow_add _ _ hN_ne]
          congr 1; ring
        calc (N : ℂ) ^ (-2 * w) * (z.im : ℂ) ^ (1 - w) *
              (Complex.Gammaℝ (2 * w - 1) / (↑|(m : ℝ) + (a.val : ℝ) / (N : ℝ)| : ℂ) ^ (2 * w - 1))
            = ((N : ℂ)⁻¹ / (N : ℂ) ^ (2 * w - 1)) * (z.im : ℂ) ^ (1 - w) *
              (Complex.Gammaℝ (2 * w - 1) / (↑|(m : ℝ) + (a.val : ℝ) / (N : ℝ)| : ℂ) ^ (2 * w - 1)) := by
                rw [hN_pow]
          _ = (N : ℂ)⁻¹ * (z.im : ℂ) ^ (1 - w) * Complex.Gammaℝ (2 * w - 1) /
              ((N : ℂ) ^ (2 * w - 1) * (↑|(m : ℝ) + (a.val : ℝ) / (N : ℝ)| : ℂ) ^ (2 * w - 1)) := by
                ring
    refine tsum_eq_tsum_of_ne_zero_bij (i := fun m => φ m.1)
      (fun m₁ m₂ h => Subtype.ext (hφ_inj h)) ?_ (fun m => (hval_m m.1).symm)
    intro c hc
    rw [Function.mem_support] at hc
    split_ifs at hc with h
    · have hc_mod : ((c - (a.val : ℤ) : ℤ) : ZMod N) = 0 := by simp [h.1]
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hc_mod
      obtain ⟨m, hm⟩ := hc_mod
      have hφm : φ m = c := by dsimp only [φ]; linarith
      refine ⟨⟨m, ?_⟩, hφm⟩
      rw [Function.mem_support, hval_m m, hφm]
      rwa [if_pos h]
    · exact absurd rfl hc
  rw [htsum_eq, tsum_mul_left, hhz_sum]
  unfold epsteinC2; ring

/-- Helper: pointwise Poisson decomposition of the `c ≠ 0` theta sum at fixed `u : ℝ`. -/
private lemma epstein_theta_decomp {N : ℕ} (hN : 2 ≤ N) (a b : ZMod N) {z w : ℂ}
    (hz : 0 < z.im) (u : ℝ) :
    (∑' p : ℤ × ℤ, if (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ (p.2 : ZMod N) = b then
        Complex.exp (w * (u : ℂ)) *
          ((Real.exp (-π * Real.exp u * ‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ ^ 2 / z.im) : ℝ) : ℂ)
      else 0) =
    (∑' c : ℤ, if (c : ZMod N) = a ∧ c ≠ 0 then
        ((Real.sqrt z.im / (N : ℝ) : ℝ) : ℂ) * Complex.exp ((w - 1 / 2) * (u : ℂ)) *
          ((Real.exp (-π * z.im * (c : ℝ) ^ 2 * Real.exp u) : ℝ) : ℂ)
      else 0) +
    (∑' p : ℤ × ℤ, if (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 then
        ((Real.sqrt z.im / (N : ℝ) : ℝ) : ℂ) * epsteinIntegrand N b p.1 p.2 z w u
      else 0) := by
  have : NeZero N := ⟨by omega⟩
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let g_term : ℤ × ℤ → ℂ := fun p =>
    if (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ (p.2 : ZMod N) = b then
      Complex.exp (w * (u : ℂ)) *
        ((Real.exp (-π * Real.exp u * ‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ ^ 2 / z.im) : ℝ) : ℂ)
    else 0
  let r0_term : ℤ → ℂ := fun c =>
    if (c : ZMod N) = a ∧ c ≠ 0 then
      ((Real.sqrt z.im / (N : ℝ) : ℝ) : ℂ) * Complex.exp ((w - 1 / 2) * (u : ℂ)) *
        ((Real.exp (-π * z.im * (c : ℝ) ^ 2 * Real.exp u) : ℝ) : ℂ)
    else 0
  let rne_term : ℤ × ℤ → ℂ := fun p =>
    if (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 then
      ((Real.sqrt z.im / (N : ℝ) : ℝ) : ℂ) * epsteinIntegrand N b p.1 p.2 z w u
    else 0
  have hg_summ_u : Summable g_term := by
    let δ : ℝ := π * Real.exp u / z.im
    have hδ_pos : 0 < δ := by positivity
    let κ : ℝ := min (1 / 4) (z.im ^ 2 / (2 + 8 * z.re ^ 2))
    have hκ : 0 < κ := lt_min (by norm_num) (by positivity)
    refine Summable.of_norm_bounded
      ((summable_exp_neg_mul_abs_prod (δ := δ * κ) (mul_pos hδ_pos hκ)).mul_left
        (Real.exp (w.re * u))) fun p => ?_
    dsimp only [g_term]
    split_ifs with h
    · rw [norm_mul, Complex.norm_exp, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, show (w * (u : ℂ)).re = w.re * u by simp]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      have habs_sq : |(p.1 : ℝ)| + |(p.2 : ℝ)| ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
        have h1 : |(p.1 : ℝ)| ≤ (p.1 : ℝ) ^ 2 := by
          rcases eq_or_ne p.1 0 with h0 | h0
          · simp [h0]
          · have : (1 : ℝ) ≤ |(p.1 : ℝ)| := by exact_mod_cast Int.one_le_abs h0
            nlinarith [sq_abs (p.1 : ℝ)]
        have h2 : |(p.2 : ℝ)| ≤ (p.2 : ℝ) ^ 2 := by
          rcases eq_or_ne p.2 0 with h0 | h0
          · simp [h0]
          · have : (1 : ℝ) ≤ |(p.2 : ℝ)| := by exact_mod_cast Int.one_le_abs h0
            nlinarith [sq_abs (p.2 : ℝ)]
        linarith
      have hle := norm_linear_sq_ge hz p.1 p.2
      have hmul_le : δ * κ * (|(p.1 : ℝ)| + |(p.2 : ℝ)|) ≤
          π * Real.exp u * ‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ ^ 2 / z.im := by
        have h1 : δ * (κ * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) ≤
            δ * ‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ ^ 2 := mul_le_mul_of_nonneg_left hle hδ_pos.le
        have h2 : δ * κ * (|(p.1 : ℝ)| + |(p.2 : ℝ)|) ≤
            δ * (κ * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left habs_sq hκ.le) hδ_pos.le
        have h3 : δ * ‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ ^ 2 =
            π * Real.exp u * ‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ ^ 2 / z.im := by dsimp only [δ]; ring
        linarith
      have hneg1 : -π * Real.exp u * ‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ ^ 2 / z.im =
          -(π * Real.exp u * ‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ ^ 2 / z.im) := by ring
      linarith
    · rw [norm_zero]; positivity
  have hinner : ∀ c : ℤ, ∑' d : ℤ, g_term (c, d) = r0_term c + ∑' r : ℤ, rne_term (c, r) := by
    intro c
    by_cases hc : (c : ZMod N) = a ∧ c ≠ 0
    · have hreindex : ∑' d : ℤ, g_term (c, d) =
          Complex.exp (w * (u : ℂ)) *
            ∑' m : ℤ, ((Real.exp (-π * Real.exp u *
              ‖(c : ℂ) * z + ((m * (N : ℤ) + (b.val : ℤ) : ℤ) : ℂ)‖ ^ 2 / z.im) : ℝ) : ℂ) := by
        rw [← tsum_mul_left]
        let φ : ℤ → ℤ := fun m => m * (N : ℤ) + (b.val : ℤ)
        have hφ_inj : Function.Injective φ := fun m₁ m₂ h => by
          have hN0 : (N : ℤ) ≠ 0 := by omega
          exact mul_right_cancel₀ hN0 (by dsimp only [φ] at h; linarith)
        refine tsum_eq_tsum_of_ne_zero_bij (i := fun m => φ m.1)
          (fun m₁ m₂ h => Subtype.ext (hφ_inj h)) ?_ ?_
        · intro d hd
          rw [Function.mem_support] at hd
          dsimp only [g_term] at hd
          split_ifs at hd with h'
          · have hd_mod : ((d - (b.val : ℤ) : ℤ) : ZMod N) = 0 := by simp [h'.2.2]
            rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hd_mod
            obtain ⟨m, hm⟩ := hd_mod
            have hφm : φ m = d := by dsimp only [φ]; linarith
            refine ⟨⟨m, ?_⟩, hφm⟩
            rw [Function.mem_support]
            simp only [ne_eq] at hd ⊢
            rwa [← hφm] at hd
          · exact absurd rfl hd
        · intro m
          have hcong : ((φ m.1 : ℤ) : ZMod N) = b := by simp [φ]
          dsimp only [g_term]
          rw [if_pos ⟨hc.1, hc.2, hcong⟩]
      rw [hreindex, poisson_congruence_class hN1 b c hz u]
      let F_r : ℤ → ℂ := fun r =>
        Complex.exp (-2 * π * I * (r : ℂ) * ((b.val : ℂ) + (c : ℂ) * (z.re : ℂ)) / (N : ℂ)) *
          ((Real.exp (-π * z.im * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) : ℝ) : ℂ)
      have hFr_summ : Summable F_r := by
        have hδr : 0 < π * z.im * Real.exp (-u) / (N : ℝ) ^ 2 := by positivity
        refine Summable.of_norm_bounded (summable_exp_neg_mul_abs_int hδr) fun r => ?_
        dsimp only [F_r]
        have hphase : ‖Complex.exp (-2 * π * I * (r : ℂ) *
            ((b.val : ℂ) + (c : ℂ) * (z.re : ℂ)) / (N : ℂ))‖ = 1 := by
          rw [Complex.norm_exp]
          have harg : -2 * π * I * (r : ℂ) * ((b.val : ℂ) + (c : ℂ) * (z.re : ℂ)) / (N : ℂ) =
              (((-2 * π * (r : ℝ) * ((b.val : ℝ) + (c : ℝ) * z.re) / (N : ℝ) : ℝ) : ℂ) * I) := by
            push_cast; ring
          rw [harg, mul_I_re, ofReal_im, neg_zero, Real.exp_zero]
        rw [norm_mul, hphase, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        apply Real.exp_le_exp.mpr
        have hr_sq : |(r : ℝ)| ≤ (r : ℝ) ^ 2 := by
          rcases eq_or_ne r 0 with rfl | hr0
          · simp
          · have : (1 : ℝ) ≤ |(r : ℝ)| := by exact_mod_cast Int.one_le_abs hr0
            nlinarith [sq_abs (r : ℝ)]
        have h1 : (π * z.im * Real.exp (-u) / (N : ℝ) ^ 2) * |(r : ℝ)| ≤
            π * z.im * ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u) := by
          rw [show π * z.im * ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u) =
              (π * z.im * Real.exp (-u) / (N : ℝ) ^ 2) * (r : ℝ) ^ 2 by ring]
          exact mul_le_mul_of_nonneg_left hr_sq hδr.le
        have h2 : 0 ≤ π * z.im * ((c : ℝ) ^ 2 * Real.exp u) := by positivity
        linarith
      have hFr_split : ∑' r : ℤ, F_r r = F_r 0 + ∑' r : ℤ, if r ≠ 0 then F_r r else 0 := by
        have h1 : F_r = fun r => (if r = 0 then F_r r else 0) + (if r ≠ 0 then F_r r else 0) := by
          ext r; by_cases hr : r = 0 <;> simp [hr]
        have hs_a : Summable (fun r : ℤ => if r = 0 then F_r r else 0) :=
          summable_of_ne_finset_zero (s := {0}) fun r hr => by
            rw [if_neg (fun h => hr (Finset.mem_singleton.mpr h))]
        have hs_b : Summable (fun r : ℤ => if r ≠ 0 then F_r r else 0) :=
          Summable.of_norm_bounded hFr_summ.norm fun r => by split_ifs <;> simp [norm_nonneg]
        conv_lhs => rw [h1]
        rw [hs_a.tsum_add hs_b, tsum_ite_eq]
      change Complex.exp (w * (u : ℂ)) * (((Real.sqrt z.im / (N : ℝ) : ℝ) : ℂ) *
          Complex.exp (-(u : ℂ) / 2) * ∑' r : ℤ, F_r r) = _
      rw [hFr_split, mul_add, mul_add]
      have hexp_w : Complex.exp (w * (u : ℂ)) * Complex.exp (-(u : ℂ) / 2) =
          Complex.exp ((w - 1 / 2) * (u : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring
      congr 1
      · dsimp only [r0_term]
        rw [if_pos hc]
        simp only [F_r, Int.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero,
          one_mul, zero_pow two_ne_zero, add_zero]
        calc Complex.exp (w * (u : ℂ)) * (((Real.sqrt z.im / (N : ℝ) : ℝ) : ℂ) *
              Complex.exp (-(u : ℂ) / 2) * ((Real.exp (-π * z.im * ((c : ℝ) ^ 2 * Real.exp u)) : ℝ) : ℂ))
            = ((Real.sqrt z.im / (N : ℝ) : ℝ) : ℂ) *
              (Complex.exp (w * (u : ℂ)) * Complex.exp (-(u : ℂ) / 2)) *
              ((Real.exp (-π * z.im * (c : ℝ) ^ 2 * Real.exp u) : ℝ) : ℂ) := by
                have harg : -π * z.im * ((c : ℝ) ^ 2 * Real.exp u) = -π * z.im * (c : ℝ) ^ 2 * Real.exp u := by ring
                rw [harg]; ring
          _ = _ := by rw [hexp_w]
      · rw [← mul_assoc, ← tsum_mul_left]
        congr 1; ext r
        dsimp only [rne_term, F_r, epsteinIntegrand]
        by_cases hr : r ≠ 0
        · rw [if_pos hr, if_pos ⟨hc.1, hc.2, hr⟩]
          calc Complex.exp (w * (u : ℂ)) * (((Real.sqrt z.im / (N : ℝ) : ℝ) : ℂ) *
                Complex.exp (-(u : ℂ) / 2)) *
                (Complex.exp (-2 * π * I * (r : ℂ) * ((b.val : ℂ) + (c : ℂ) * (z.re : ℂ)) / (N : ℂ)) *
                  ((Real.exp (-π * z.im * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) : ℝ) : ℂ))
              = ((Real.sqrt z.im / (N : ℝ) : ℝ) : ℂ) *
                (Complex.exp (-2 * π * I * (r : ℂ) * ((b.val : ℂ) + (c : ℂ) * (z.re : ℂ)) / (N : ℂ)) *
                (Complex.exp (w * (u : ℂ)) * Complex.exp (-(u : ℂ) / 2)) *
                ((Real.exp (-π * z.im * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) : ℝ) : ℂ)) := by
                  ring
            _ = _ := by rw [hexp_w]
        · rw [if_neg hr, mul_zero, if_neg (fun h => hr h.2.2)]
    · have h0_g : ∀ d : ℤ, g_term (c, d) = 0 := fun d => by
        dsimp only [g_term]; split_ifs with h
        · exact absurd ⟨h.1, h.2.1⟩ hc
        · rfl
      have h0_r : ∀ r : ℤ, rne_term (c, r) = 0 := fun r => by
        dsimp only [rne_term]; split_ifs with h
        · exact absurd ⟨h.1, h.2.1⟩ hc
        · rfl
      simp [h0_g, h0_r, r0_term, hc]
  have hr0_summ : Summable r0_term := by
    have hδc : 0 < π * z.im * Real.exp u := by positivity
    refine Summable.of_norm_bounded
      ((summable_exp_neg_mul_abs_int hδc).mul_left
        ((Real.sqrt z.im / (N : ℝ)) * Real.exp ((w.re - 1 / 2) * u))) fun c => ?_
    dsimp only [r0_term]
    split_ifs with h
    · rw [norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hNpos.le),
        Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        show ((w - 1 / 2) * (u : ℂ)).re = (w.re - 1 / 2) * u by simp]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hc1 : (1 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast Int.one_le_abs h.2
      have hsq : |(c : ℝ)| ≤ (c : ℝ) ^ 2 := by nlinarith [sq_abs (c : ℝ)]
      nlinarith [hδc]
    · rw [norm_zero]; positivity
  have hrne_summ : Summable rne_term := by
    let M : ℝ := |w.re - 1 / 2|
    let C_u : ℝ := (Real.sqrt z.im / (N : ℝ)) *
      Real.exp ((M + 1) ^ 2 / (2 * (π * z.im / (2 * (N : ℝ) ^ 2)))) *
      Real.exp (-|u|) * Real.exp (-π * z.im / (2 * (N : ℝ)))
    refine Summable.of_norm_bounded
      ((summable_exp_neg_mul_abs_prod (by positivity : 0 < π * z.im / (4 * (N : ℝ)))).mul_left C_u)
      fun p => ?_
    dsimp only [rne_term]
    split_ifs with h
    · rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hNpos.le)]
      have hbd := norm_epsteinIntegrand_le hN1 b h.2.1 h.2.2 hz (M := M) le_rfl u
      have hmul := mul_le_mul_of_nonneg_left hbd (div_nonneg (Real.sqrt_nonneg z.im) hNpos.le)
      dsimp only [C_u]; linarith
    · rw [norm_zero]; dsimp only [C_u]; positivity
  have hrne_outer : Summable (fun c : ℤ => ∑' r : ℤ, rne_term (c, r)) :=
    (hrne_summ.hasSum.prod_fiberwise fun c => (hrne_summ.prod_factor c).hasSum).summable
  change ∑' p : ℤ × ℤ, g_term p = (∑' c : ℤ, r0_term c) + ∑' p : ℤ × ℤ, rne_term p
  rw [hg_summ_u.tsum_prod]
  simp_rw [hinner]
  rw [hr0_summ.tsum_add hrne_outer, hrne_summ.tsum_prod]

/-- Congruence Epstein zeta equals the 2D lattice sum on `Re(w) > 1`. -/
private lemma epsteinLambda_eq_tsum_of_one_lt_re {N : ℕ} (hN : 2 ≤ N)
    {a b : ZMod N} (hab : (a, b) ≠ (0, 0)) {z w : ℂ} (hz : 0 < z.im) (hw : 1 < w.re) :
    epsteinLambda N a b z w =
      Complex.Gammaℝ (2 * w) *
        ∑' p : ℤ × ℤ, if (p.1 : ZMod N) = a ∧ (p.2 : ZMod N) = b then
          (z.im : ℂ) ^ w / (‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ : ℂ) ^ (2 * w)
        else 0 := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hw0 : 0 < w.re := by linarith
  have hnz_of_cong : ∀ p : ℤ × ℤ, (p.1 : ZMod N) = a ∧ (p.2 : ZMod N) = b → p ≠ (0, 0) := by
    rintro ⟨c, d⟩ ⟨hc, hd⟩ heq
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    simp only [Int.cast_zero] at hc hd
    exact hab (Prod.ext hc.symm hd.symm)
  let term : ℤ × ℤ → ℂ := fun p =>
    if (p.1 : ZMod N) = a ∧ (p.2 : ZMod N) = b then
      (z.im : ℂ) ^ w / (‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ : ℂ) ^ (2 * w)
    else 0
  have hterm_summ_norm : Summable (fun p : ℤ × ℤ => ‖term p‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
      (summable_epstein_2d hz hw)
    dsimp only [term]
    split_ifs with h hp
    · exact absurd hp (hnz_of_cong p h)
    · exact le_rfl
    · rw [norm_zero]
    · rw [norm_zero]; exact norm_nonneg _
  let term0 : ℤ × ℤ → ℂ := fun p =>
    if p.1 = 0 ∧ (p.1 : ZMod N) = a ∧ (p.2 : ZMod N) = b then
      (z.im : ℂ) ^ w / (‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ : ℂ) ^ (2 * w)
    else 0
  let term1 : ℤ × ℤ → ℂ := fun p =>
    if (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ (p.2 : ZMod N) = b then
      (z.im : ℂ) ^ w / (‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ : ℂ) ^ (2 * w)
    else 0
  have hterm_split : term = fun p => term0 p + term1 p := by
    ext p; dsimp only [term, term0, term1]
    by_cases h1 : p.1 = 0 <;> by_cases h2 : (p.1 : ZMod N) = a ∧ (p.2 : ZMod N) = b <;> simp [h1, h2]
  have hs0 : Summable term0 :=
    Summable.of_norm_bounded hterm_summ_norm fun p => by
      dsimp only [term0, term]; split_ifs with h1 h2
      · exact le_rfl
      · exact absurd ⟨h1.2.1, h1.2.2⟩ h2
      · rw [norm_zero]; exact norm_nonneg _
      · rw [norm_zero]
  have hs1 : Summable term1 :=
    Summable.of_norm_bounded hterm_summ_norm fun p => by
      dsimp only [term1, term]; split_ifs with h1 h2
      · exact le_rfl
      · exact absurd ⟨h1.1, h1.2.2⟩ h2
      · rw [norm_zero]; exact norm_nonneg _
      · rw [norm_zero]
  have hsplit_sum : Complex.Gammaℝ (2 * w) * ∑' p : ℤ × ℤ, term p =
      Complex.Gammaℝ (2 * w) * (∑' p : ℤ × ℤ, term0 p) +
      Complex.Gammaℝ (2 * w) * (∑' p : ℤ × ℤ, term1 p) := by
    rw [hterm_split, hs0.tsum_add hs1, mul_add]
  -- Evaluate `c ≠ 0` part via `integral_tsum` + `epstein_theta_decomp` + `epstein_r0_part`
  let g_term : ℤ × ℤ → ℝ → ℂ := fun p u =>
    if (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ (p.2 : ZMod N) = b then
      Complex.exp (w * (u : ℂ)) *
        ((Real.exp (-π * Real.exp u * ‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ ^ 2 / z.im) : ℝ) : ℂ)
    else 0
  have hg_int : ∀ p : ℤ × ℤ, ∫ u : ℝ, g_term p u = Complex.Gammaℝ (2 * w) * term1 p := by
    intro p; dsimp only [g_term, term1]
    by_cases h : (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ (p.2 : ZMod N) = b
    · rw [if_pos h]
      have hite : (fun u : ℝ => if (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ (p.2 : ZMod N) = b then
          Complex.exp (w * (u : ℂ)) *
            ((Real.exp (-π * Real.exp u * ‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ ^ 2 / z.im) : ℝ) : ℂ)
          else 0) = fun u : ℝ => Complex.exp (w * (u : ℂ)) *
            ((Real.exp (-π * Real.exp u * ‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ ^ 2 / z.im) : ℝ) : ℂ) := by
        ext u; exact if_pos h
      rw [hite]
      have hnorm_pos : 0 < ‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ := by
        have hnz : (p.1 : ℂ) * z + (p.2 : ℂ) ≠ 0 := by
          intro h0
          have him := congr_arg Complex.im h0
          simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero, zero_im] at him
          exact h.2.1 (by exact_mod_cast (mul_eq_zero.mp him).resolve_right hz.ne')
        exact norm_pos_iff.mpr hnz
      let A : ℝ := π * ‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ ^ 2 / z.im
      have hA_pos : 0 < A := by positivity
      have heq_fn : (fun u : ℝ => Complex.exp (w * (u : ℂ)) *
          ((Real.exp (-π * Real.exp u * ‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ ^ 2 / z.im) : ℝ) : ℂ)) =
          fun u : ℝ => Complex.exp (w * (u : ℂ)) * ((Real.exp (-A * Real.exp u) : ℝ) : ℂ) := by
        ext u; congr 2; dsimp only [A]; ring
      rw [heq_fn, integral_exp_mul_exp_neg_exp hA_pos hw0,
        Complex.Gammaℝ, show -(2 * w) / 2 = -w by ring, show 2 * w / 2 = w by ring]
      have hA_cpow : ((A : ℂ) ^ (-w)) =
          (π : ℂ) ^ (-w) * ((z.im : ℂ) ^ w / (‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ : ℂ) ^ (2 * w)) := by
        dsimp only [A]
        rw [ofReal_div_cpow (by positivity) hz, Complex.ofReal_mul,
          Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le (sq_nonneg _),
          ofReal_sq_cpow (norm_nonneg _),
          Complex.cpow_neg, Complex.cpow_neg,
          show 2 * (-w) = -(2 * w) by ring, Complex.cpow_neg]
        field_simp
      rw [hA_cpow]; ring
    · simp [h]
  have hg_meas : ∀ p : ℤ × ℤ, AEStronglyMeasurable (g_term p) volume := fun p => by
    dsimp only [g_term]; split_ifs
    · exact (by fun_prop : Continuous _).aestronglyMeasurable
    · exact aestronglyMeasurable_const
  have hg_lint : ∑' p : ℤ × ℤ, ∫⁻ u : ℝ, ‖g_term p u‖ₑ ≠ ⊤ := by
    have hterm_le : ∀ p : ℤ × ℤ, ∫⁻ u : ℝ, ‖g_term p u‖ₑ =
        ENNReal.ofReal (Real.Gamma w.re * π ^ (-w.re) *
          if (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ (p.2 : ZMod N) = b then
            z.im ^ w.re / ‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ ^ (2 * w.re) else 0) := by
      intro p; dsimp only [g_term]; split_ifs with h
      · have hnorm_pos : 0 < ‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ := by
          have hnz : (p.1 : ℂ) * z + (p.2 : ℂ) ≠ 0 := by
            intro h0; have him := congr_arg Complex.im h0
            simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero, zero_im] at him
            exact h.2.1 (by exact_mod_cast (mul_eq_zero.mp him).resolve_right hz.ne')
          exact norm_pos_iff.mpr hnz
        let A : ℝ := π * ‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ ^ 2 / z.im
        have hA_pos : 0 < A := by positivity
        have hreal_eq : ∫ u : ℝ, Real.exp (w.re * u) * Real.exp (-A * Real.exp u) =
            Real.Gamma w.re * π ^ (-w.re) * (z.im ^ w.re / ‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ ^ (2 * w.re)) := by
          have hre_int := integral_exp_mul_exp_neg_exp hA_pos (w := (w.re : ℂ)) (by simpa using hw0)
          have hC : ((∫ u : ℝ, Real.exp (w.re * u) * Real.exp (-A * Real.exp u) : ℝ) : ℂ) =
              ((A : ℂ) ^ (-(w.re : ℂ))) * Complex.Gamma (w.re : ℂ) := by
            have hcomm := Complex.ofRealCLM.integral_comp_comm (integrable_exp_mul_exp_neg_exp hw0 hA_pos)
            rw [← hre_int]
            change Complex.ofRealCLM (∫ u : ℝ, Real.exp (w.re * u) * Real.exp (-A * Real.exp u)) = _
            rw [← hcomm]
            congr 1; ext u; dsimp only [Complex.ofRealCLM_apply]
            rw [Complex.ofReal_mul, Complex.ofReal_exp]; congr 1; push_cast; ring
          rw [← Complex.ofReal_inj, hC, Complex.Gamma_ofReal, ← Complex.ofReal_neg,
            ← Complex.ofReal_cpow hA_pos.le]
          dsimp only [A]
          rw [Real.div_rpow (by positivity) hz.le, Real.mul_rpow Real.pi_pos.le (sq_nonneg _),
            Real.rpow_neg Real.pi_pos.le, Real.rpow_neg (sq_nonneg _), Real.rpow_neg hz.le,
            show (‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ ^ 2) ^ w.re = ‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ ^ (2 * w.re) by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnorm_pos.le, Nat.cast_ofNat]]
          push_cast; field_simp
        rw [← hreal_eq, ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_exp_neg_exp hw0 hA_pos)
          (ae_of_all _ fun _ => by positivity)]
        refine lintegral_congr fun u => ?_
        rw [← ofReal_norm, norm_mul, Complex.norm_exp, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, show (w * (u : ℂ)).re = w.re * u by simp]
        congr 1; dsimp only [A]; congr 2; ring
      · simp
    simp_rw [hterm_le]
    have hGpos : 0 < Real.Gamma w.re := Real.Gamma_pos_of_pos hw0
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun p => by split_ifs <;> positivity)]
    · exact ENNReal.ofReal_ne_top
    · refine Summable.of_nonneg_of_le (fun p => by split_ifs <;> positivity) (fun p => ?_)
        ((summable_epstein_2d hz hw).mul_left (Real.Gamma w.re * π ^ (-w.re)))
      split_ifs with h hp
      · exact absurd hp (hnz_of_cong p ⟨h.1, h.2.2⟩)
      · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hnorm_pos : 0 < ‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ := by
          have hnz : (p.1 : ℂ) * z + (p.2 : ℂ) ≠ 0 := by
            intro h0; have him := congr_arg Complex.im h0
            simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero, zero_im] at him
            exact h.2.1 (by exact_mod_cast (mul_eq_zero.mp him).resolve_right hz.ne')
          exact norm_pos_iff.mpr hnz
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hz,
          Complex.norm_cpow_eq_rpow_re_of_pos hnorm_pos, show (2 * w).re = 2 * w.re by simp]
      · simp
      · rw [mul_zero]; positivity
  let r0_integrand : ℤ → ℝ → ℂ := fun c u =>
    if (c : ZMod N) = a ∧ c ≠ 0 then
      ((Real.sqrt z.im / (N : ℝ) : ℝ) : ℂ) * Complex.exp ((w - 1 / 2) * (u : ℂ)) *
        ((Real.exp (-π * z.im * (c : ℝ) ^ 2 * Real.exp u) : ℝ) : ℂ)
    else 0
  let rne_integrand : ℤ × ℤ → ℝ → ℂ := fun p u =>
    if (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 then
      ((Real.sqrt z.im / (N : ℝ) : ℝ) : ℂ) * epsteinIntegrand N b p.1 p.2 z w u
    else 0
  have hr0_lint : ∑' c : ℤ, ∫⁻ u : ℝ, ‖r0_integrand c u‖ₑ ≠ ⊤ := by
    have hterm_r0 : ∀ c : ℤ, ∫⁻ u : ℝ, ‖r0_integrand c u‖ₑ =
        ENNReal.ofReal (if (c : ZMod N) = a ∧ c ≠ 0 then
          (Real.sqrt z.im / (N : ℝ)) * ((π * z.im * (c : ℝ) ^ 2) ^ (-(w.re - 1 / 2))) *
            Real.Gamma (w.re - 1 / 2) else 0) := by
      intro c; dsimp only [r0_integrand]; split_ifs with h
      · have hc_pos : 0 < (c : ℝ) ^ 2 := sq_pos_of_ne_zero (by exact_mod_cast h.2)
        let A : ℝ := π * z.im * (c : ℝ) ^ 2
        have hA_pos : 0 < A := by positivity
        have hw_h : 0 < w.re - 1 / 2 := by linarith
        have hreal_eq : ∫ u : ℝ, (Real.sqrt z.im / (N : ℝ)) *
            (Real.exp ((w.re - 1 / 2) * u) * Real.exp (-A * Real.exp u)) =
            (Real.sqrt z.im / (N : ℝ)) * (A ^ (-(w.re - 1 / 2))) * Real.Gamma (w.re - 1 / 2) := by
          rw [integral_const_mul, mul_assoc]; congr 1
          have hre_int := integral_exp_mul_exp_neg_exp hA_pos (w := ((w.re - 1 / 2 : ℝ) : ℂ)) (by simpa using hw_h)
          have hC : ((∫ u : ℝ, Real.exp ((w.re - 1 / 2) * u) * Real.exp (-A * Real.exp u) : ℝ) : ℂ) =
              ((A : ℂ) ^ (-((w.re - 1 / 2 : ℝ) : ℂ))) * Complex.Gamma ((w.re - 1 / 2 : ℝ) : ℂ) := by
            have hcomm := Complex.ofRealCLM.integral_comp_comm (integrable_exp_mul_exp_neg_exp hw_h hA_pos)
            rw [← hre_int]
            change Complex.ofRealCLM (∫ u : ℝ, Real.exp ((w.re - 1 / 2) * u) * Real.exp (-A * Real.exp u)) = _
            rw [← hcomm]
            congr 1; ext u; dsimp only [Complex.ofRealCLM_apply]
            rw [Complex.ofReal_mul, Complex.ofReal_exp]; congr 1; push_cast; ring
          rw [← Complex.ofReal_inj, hC, Complex.Gamma_ofReal, ← Complex.ofReal_neg,
            ← Complex.ofReal_cpow hA_pos.le]
          push_cast; rfl
        rw [← hreal_eq, ofReal_integral_eq_lintegral_ofReal
          ((integrable_exp_mul_exp_neg_exp hw_h hA_pos).const_mul _) (ae_of_all _ fun _ => by positivity)]
        refine lintegral_congr fun u => ?_
        rw [← ofReal_norm, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hNpos.le),
          Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          show ((w - 1 / 2) * (u : ℂ)).re = (w.re - 1 / 2) * u by simp, mul_assoc]
        congr 1; dsimp only [A]; congr 2; ring
      · simp
    simp_rw [hterm_r0]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun c => by
      split_ifs
      · exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))
          (Real.Gamma_pos_of_pos (by linarith)).le
      · exact le_rfl)]
    · exact ENNReal.ofReal_ne_top
    · let K0 : ℝ := (Real.sqrt z.im / (N : ℝ)) * ((π * z.im) ^ (-(w.re - 1 / 2))) * Real.Gamma (w.re - 1 / 2)
      refine Summable.of_nonneg_of_le (fun c => by
        split_ifs
        · exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))
            (Real.Gamma_pos_of_pos (by linarith)).le
        · exact le_rfl) (fun c => ?_) ((summable_inv_abs_int_rpow (by linarith : 1 < 2 * w.re - 1)).mul_left K0)
      split_ifs with h
      · have hc_pos : 0 < |(c : ℝ)| := abs_pos.mpr (by exact_mod_cast h.2)
        have hpow : ((π * z.im * (c : ℝ) ^ 2) ^ (-(w.re - 1 / 2))) =
            ((π * z.im) ^ (-(w.re - 1 / 2))) * (|(c : ℝ)| ^ (2 * w.re - 1))⁻¹ := by
          rw [Real.mul_rpow (by positivity) (sq_nonneg _), ← sq_abs (c : ℝ),
            ← Real.rpow_natCast |(c : ℝ)| 2, ← Real.rpow_mul hc_pos.le, ← Real.rpow_neg hc_pos.le]
          congr 2; push_cast; ring
        rw [hpow]; dsimp only [K0]; linarith
      · have hK0 : 0 ≤ K0 := mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))
          (Real.Gamma_pos_of_pos (by linarith)).le
        positivity
  have hrne_lint : ∑' p : ℤ × ℤ, ∫⁻ u : ℝ, ‖rne_integrand p u‖ₑ ≠ ⊤ := by
    let M : ℝ := |w.re - 1 / 2|
    let C0 : ℝ := (Real.sqrt z.im / (N : ℝ)) *
      Real.exp ((M + 1) ^ 2 / (2 * (π * z.im / (2 * (N : ℝ) ^ 2)))) *
      (∫ u : ℝ, Real.exp (-|u|)) * Real.exp (-π * z.im / (2 * (N : ℝ)))
    have hterm_le : ∀ p : ℤ × ℤ, ∫⁻ u : ℝ, ‖rne_integrand p u‖ₑ ≤
        ENNReal.ofReal (C0 * Real.exp (-(π * z.im / (4 * (N : ℝ))) * (|(p.1 : ℝ)| + |(p.2 : ℝ)|))) := by
      intro p; dsimp only [rne_integrand]; split_ifs with h
      · let C_p : ℝ := (Real.sqrt z.im / (N : ℝ)) *
          Real.exp ((M + 1) ^ 2 / (2 * (π * z.im / (2 * (N : ℝ) ^ 2)))) *
          Real.exp (-π * z.im / (2 * (N : ℝ))) *
          Real.exp (-(π * z.im / (4 * (N : ℝ))) * (|(p.1 : ℝ)| + |(p.2 : ℝ)|))
        have hC_eq : C0 * Real.exp (-(π * z.im / (4 * (N : ℝ))) * (|(p.1 : ℝ)| + |(p.2 : ℝ)|)) =
            ∫ u : ℝ, C_p * Real.exp (-|u|) := by rw [integral_const_mul]; dsimp only [C0, C_p]; ring
        rw [hC_eq, ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_abs.const_mul C_p)
          (ae_of_all _ fun _ => by dsimp only [C_p]; positivity)]
        refine lintegral_mono fun u => ?_
        rw [← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hNpos.le)]
        have hbd := norm_epsteinIntegrand_le hN1 b h.2.1 h.2.2 hz (M := M) le_rfl u
        have hmul := mul_le_mul_of_nonneg_left hbd (div_nonneg (Real.sqrt_nonneg z.im) hNpos.le)
        dsimp only [C_p]; linarith
      · simp
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hterm_le)
    have hC0_nn : 0 ≤ C0 := by
      have hint_nn : 0 ≤ ∫ u : ℝ, Real.exp (-|u|) := integral_nonneg fun _ => (Real.exp_pos _).le
      dsimp only [C0]; positivity
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      ((summable_exp_neg_mul_abs_prod (by positivity : 0 < π * z.im / (4 * (N : ℝ)))).mul_left C0)]
    exact ENNReal.ofReal_ne_top
  have hr0_meas : ∀ c : ℤ, AEStronglyMeasurable (r0_integrand c) volume := fun c => by
    dsimp only [r0_integrand]; split_ifs
    · exact (by fun_prop : Continuous _).aestronglyMeasurable
    · exact aestronglyMeasurable_const
  have hrne_meas : ∀ p : ℤ × ℤ, AEStronglyMeasurable (rne_integrand p) volume := fun p => by
    dsimp only [rne_integrand]; split_ifs
    · exact (by unfold epsteinIntegrand; fun_prop : Continuous _).aestronglyMeasurable
    · exact aestronglyMeasurable_const
  have hr0_int : Integrable (fun u : ℝ => ∑' c : ℤ, r0_integrand c u) volume := by
    refine ⟨AEStronglyMeasurable.tsum hr0_meas, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono fun u => enorm_tsum_le_tsum_enorm) ?_
    rw [lintegral_tsum (fun c => (hr0_meas c).enorm)]
    exact lt_top_iff_ne_top.mpr hr0_lint
  have hrne_int : Integrable (fun u : ℝ => ∑' p : ℤ × ℤ, rne_integrand p u) volume := by
    refine ⟨AEStronglyMeasurable.tsum hrne_meas, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono fun u => enorm_tsum_le_tsum_enorm) ?_
    rw [lintegral_tsum (fun p => (hrne_meas p).enorm)]
    exact lt_top_iff_ne_top.mpr hrne_lint
  have hpart1 : Complex.Gammaℝ (2 * w) * ∑' p : ℤ × ℤ, term1 p =
      epsteinC2 N a w * ((z.im : ℂ) ^ (1 - w)) + epsteinK N a b z w := by
    have hswap1 : Complex.Gammaℝ (2 * w) * ∑' p : ℤ × ℤ, term1 p =
        ∫ u : ℝ, ∑' p : ℤ × ℤ, g_term p u := by
      rw [← tsum_mul_left]
      simp_rw [← hg_int]
      exact (MeasureTheory.integral_tsum hg_meas hg_lint).symm
    rw [hswap1]
    dsimp only [g_term]
    simp_rw [epstein_theta_decomp hN a b hz]
    rw [integral_add hr0_int hrne_int,
      MeasureTheory.integral_tsum hr0_meas hr0_lint,
      MeasureTheory.integral_tsum hrne_meas hrne_lint,
      epstein_r0_part hN a hz hw]
    congr 1
    unfold epsteinK
    congr 1; ext p
    dsimp only [rne_integrand, epsteinMode]
    split_ifs
    · exact integral_const_mul _ _
    · exact integral_zero _ _
  unfold epsteinLambda
  rw [hsplit_sum, epstein_c0_part hN a b hz hw, hpart1]
  ring

/-- Right matrix action of `SL(2, ℤ)` on row vectors `(a, b) ∈ (ZMod N)²`. -/
private def rowAction (N : ℕ) (v : ZMod N × ZMod N) (g : SL(2, ℤ)) : ZMod N × ZMod N :=
  (v.1 * (g 0 0 : ZMod N) + v.2 * (g 1 0 : ZMod N),
   v.1 * (g 0 1 : ZMod N) + v.2 * (g 1 1 : ZMod N))

/-- `SL(2, ℤ)`-equivariance of `epsteinLambda` on `{w | 1/2 < w.re ∧ w ≠ 1}` (in particular at `w = s ∈ (1/2, 1)`). -/
private lemma epsteinLambda_mobiusC {N : ℕ} (hN : 2 ≤ N) {a b : ZMod N} (hab : (a, b) ≠ (0, 0))
    (g : SL(2, ℤ)) {z w : ℂ} (hz : 0 < z.im) (hw : 1 / 2 < w.re ∧ w ≠ 1) :
    epsteinLambda N a b (mobiusC g z) w =
      epsteinLambda N (rowAction N (a, b) g).1 (rowAction N (a, b) g).2 z w := by
  have hN1 : 1 ≤ N := by omega
  let ab' := rowAction N (a, b) g
  have hdetZ : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.2; rw [Matrix.det_fin_two] at h; exact h
  have hdetM : (g 0 0 : ZMod N) * (g 1 1 : ZMod N) - (g 0 1 : ZMod N) * (g 1 0 : ZMod N) = 1 := by
    simpa using congr_arg (Int.cast (R := ZMod N)) hdetZ
  have hab' : (ab'.1, ab'.2) ≠ (0, 0) := by
    intro h0
    have h1 : a * (g 0 0 : ZMod N) + b * (g 1 0 : ZMod N) = 0 := congr_arg Prod.fst h0
    have h2 : a * (g 0 1 : ZMod N) + b * (g 1 1 : ZMod N) = 0 := congr_arg Prod.snd h0
    have ha0 : a = 0 := by
      calc a = a * ((g 0 0 : ZMod N) * (g 1 1 : ZMod N) - (g 0 1 : ZMod N) * (g 1 0 : ZMod N)) := by
            rw [hdetM, mul_one]
        _ = (a * (g 0 0 : ZMod N) + b * (g 1 0 : ZMod N)) * (g 1 1 : ZMod N) -
            (a * (g 0 1 : ZMod N) + b * (g 1 1 : ZMod N)) * (g 1 0 : ZMod N) := by ring
        _ = 0 := by rw [h1, h2]; ring
    have hb0 : b = 0 := by
      calc b = b * ((g 0 0 : ZMod N) * (g 1 1 : ZMod N) - (g 0 1 : ZMod N) * (g 1 0 : ZMod N)) := by
            rw [hdetM, mul_one]
        _ = (a * (g 0 1 : ZMod N) + b * (g 1 1 : ZMod N)) * (g 0 0 : ZMod N) -
            (a * (g 0 0 : ZMod N) + b * (g 1 0 : ZMod N)) * (g 0 1 : ZMod N) := by ring
        _ = 0 := by rw [h1, h2]; ring
    exact hab (Prod.ext ha0 hb0)
  -- First prove equality on `{w : ℂ | 1 < w.re}`
  have heq_gt : ∀ w' : ℂ, 1 < w'.re →
      epsteinLambda N a b (mobiusC g z) w' = epsteinLambda N ab'.1 ab'.2 z w' := by
    intro w' hw'
    rw [epsteinLambda_eq_tsum_of_one_lt_re hN hab (mobiusC_im_pos g hz) hw',
      epsteinLambda_eq_tsum_of_one_lt_re hN hab' hz hw']
    congr 1
    let e : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun p => (p.1 * g 0 0 + p.2 * g 1 0, p.1 * g 0 1 + p.2 * g 1 1)
        invFun := fun p => (p.1 * g 1 1 - p.2 * g 1 0, -(p.1 * g 0 1) + p.2 * g 0 0)
        left_inv := fun ⟨c, d⟩ =>
          Prod.ext (by linear_combination c * hdetZ) (by linear_combination d * hdetZ)
        right_inv := fun ⟨c, d⟩ =>
          Prod.ext (by linear_combination c * hdetZ) (by linear_combination d * hdetZ) }
    conv_rhs => rw [← Equiv.tsum_eq e]
    congr 1; ext ⟨c, d⟩
    have hiff : ((e (c, d)).1 : ZMod N) = ab'.1 ∧ ((e (c, d)).2 : ZMod N) = ab'.2 ↔
        (c : ZMod N) = a ∧ (d : ZMod N) = b := by
      constructor
      · rintro ⟨h1, h2⟩
        simp only [e, Equiv.coe_fn_mk, Int.cast_add, Int.cast_mul, ab', rowAction] at h1 h2
        refine ⟨?_, ?_⟩
        · calc (c : ZMod N) = (c : ZMod N) * ((g 0 0 : ZMod N) * (g 1 1 : ZMod N) - (g 0 1 : ZMod N) * (g 1 0 : ZMod N)) := by
                rw [hdetM, mul_one]
            _ = ((c : ZMod N) * (g 0 0 : ZMod N) + (d : ZMod N) * (g 1 0 : ZMod N)) * (g 1 1 : ZMod N) -
                ((c : ZMod N) * (g 0 1 : ZMod N) + (d : ZMod N) * (g 1 1 : ZMod N)) * (g 1 0 : ZMod N) := by ring
            _ = (a * (g 0 0 : ZMod N) + b * (g 1 0 : ZMod N)) * (g 1 1 : ZMod N) -
                (a * (g 0 1 : ZMod N) + b * (g 1 1 : ZMod N)) * (g 1 0 : ZMod N) := by rw [h1, h2]
            _ = a * ((g 0 0 : ZMod N) * (g 1 1 : ZMod N) - (g 0 1 : ZMod N) * (g 1 0 : ZMod N)) := by ring
            _ = a := by rw [hdetM, mul_one]
        · calc (d : ZMod N) = (d : ZMod N) * ((g 0 0 : ZMod N) * (g 1 1 : ZMod N) - (g 0 1 : ZMod N) * (g 1 0 : ZMod N)) := by
                rw [hdetM, mul_one]
            _ = ((c : ZMod N) * (g 0 1 : ZMod N) + (d : ZMod N) * (g 1 1 : ZMod N)) * (g 0 0 : ZMod N) -
                ((c : ZMod N) * (g 0 0 : ZMod N) + (d : ZMod N) * (g 1 0 : ZMod N)) * (g 0 1 : ZMod N) := by ring
            _ = (a * (g 0 1 : ZMod N) + b * (g 1 1 : ZMod N)) * (g 0 0 : ZMod N) -
                (a * (g 0 0 : ZMod N) + b * (g 1 0 : ZMod N)) * (g 0 1 : ZMod N) := by rw [h1, h2]
            _ = b * ((g 0 0 : ZMod N) * (g 1 1 : ZMod N) - (g 0 1 : ZMod N) * (g 1 0 : ZMod N)) := by ring
            _ = b := by rw [hdetM, mul_one]
      · rintro ⟨rfl, rfl⟩
        simp [e, ab', rowAction]
    by_cases hc : (c : ZMod N) = a ∧ (d : ZMod N) = b
    · rw [if_pos hc, if_pos (hiff.mpr hc)]
      have hden_ne : ((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ) ≠ 0 := mobiusC_denom_ne_zero g hz
      have hden_norm_pos : 0 < ‖((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)‖ := norm_pos_iff.mpr hden_ne
      have hlin : (c : ℂ) * mobiusC g z + (d : ℂ) =
          (((e (c, d)).1 : ℂ) * z + ((e (c, d)).2 : ℂ)) /
            (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)) := by
        simp only [mobiusC, e, Equiv.coe_fn_mk, Int.cast_add, Int.cast_mul]
        rw [eq_div_iff hden_ne, add_mul, mul_assoc, div_mul_cancel₀ _ hden_ne]
        ring
      have hnorm_eq : ‖(c : ℂ) * mobiusC g z + (d : ℂ)‖ =
          ‖((e (c, d)).1 : ℂ) * z + ((e (c, d)).2 : ℂ)‖ /
            ‖((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)‖ := by
        rw [hlin, norm_div]
      have him_eq : (mobiusC g z).im =
          z.im / ‖((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)‖ ^ 2 := by
        rw [mobiusC_im_eq g hz, Complex.normSq_eq_norm_sq]
      rw [him_eq, hnorm_eq, ofReal_div_cpow hz.le (sq_pos_of_pos hden_norm_pos),
        ofReal_div_cpow (norm_nonneg _) hden_norm_pos, ofReal_sq_cpow hden_norm_pos.le]
      have hden_pow_ne : ((‖((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)‖ : ℂ) ^ (2 * w')) ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]; push Not
        intro h; exact absurd (Complex.ofReal_eq_zero.mp h) hden_norm_pos.ne'
      field_simp [hden_pow_ne]
    · have hc' : ¬(((e (c, d)).1 : ZMod N) = ab'.1 ∧ ((e (c, d)).2 : ZMod N) = ab'.2) :=
        fun h => hc (hiff.mp h)
      rw [if_neg hc, if_neg hc']
  let Ω : Set ℂ := {w' : ℂ | 1 / 2 < w'.re ∧ w' ≠ 1}
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
  have han1 : AnalyticOnNhd ℂ (fun w' => epsteinLambda N a b (mobiusC g z) w') Ω :=
    (differentiableOn_epsteinLambda hN1 a b (mobiusC_im_pos g hz)).analyticOnNhd hΩ_open
  have han2 : AnalyticOnNhd ℂ (fun w' => epsteinLambda N ab'.1 ab'.2 z w') Ω :=
    (differentiableOn_epsteinLambda hN1 ab'.1 ab'.2 hz).analyticOnNhd hΩ_open
  have hev : (fun w' => epsteinLambda N a b (mobiusC g z) w') =ᶠ[𝓝 (2 : ℂ)]
      (fun w' => epsteinLambda N ab'.1 ab'.2 z w') := by
    have hopen2 : IsOpen {w' : ℂ | 1 < w'.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen2.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with w' hw'
    exact heq_gt w' hw'
  exact han1.eqOn_of_preconnected_of_eventuallyEq han2 isPreconnected_halfPlane_sub_one
    ⟨by norm_num, by norm_num⟩ hev hw

/- ### Part 3e: Smoothness, eigenfunction PDE, exponential decay, and zero mean of `K` at real `s ∈ (1/2, 1)` -/

/-- Real-valued K-Bessel factor `y ↦ (√y / N) ∫_ℝ exp((s-1/2) u) exp(-y E(u)) du`. -/
private noncomputable def besselFactor (N : ℕ) (c r : ℤ) (s y : ℝ) : ℝ :=
  (Real.sqrt y / (N : ℝ)) *
    ∫ u : ℝ, Real.exp ((s - 1 / 2) * u) *
      Real.exp (-π * y * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)))

/-- First `y`-derivative of `besselFactor N c r s`. -/
private noncomputable def besselFactorDeriv (N : ℕ) (c r : ℤ) (s y : ℝ) : ℝ :=
  (1 / (N : ℝ)) *
    ∫ u : ℝ, ((1 / (2 * Real.sqrt y) -
      Real.sqrt y * (π * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)))) *
      Real.exp ((s - 1 / 2) * u) *
      Real.exp (-π * y * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))))

/-- Second `y`-derivative of `besselFactor N c r s`. -/
private noncomputable def besselFactorDeriv2 (N : ℕ) (c r : ℤ) (s y : ℝ) : ℝ :=
  (1 / (N : ℝ)) *
    ∫ u : ℝ, ((-(1 / (4 * y * Real.sqrt y)) -
      (1 / Real.sqrt y) * (π * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) +
      Real.sqrt y * (π * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) ^ 2) *
      Real.exp ((s - 1 / 2) * u) *
      Real.exp (-π * y * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))))

/-- Factorization of `epsteinMode` at real `s` into an `x`-phase times `besselFactor`. -/
private lemma epsteinMode_real_eq (N : ℕ) (b : ZMod N) (c r : ℤ) (s : ℝ) (z : ℂ) :
    epsteinMode N b c r z (s : ℂ) =
      Complex.exp (-2 * π * I * (r : ℂ) * ((b.val : ℂ) + (c : ℂ) * (z.re : ℂ)) / (N : ℂ)) *
        ((besselFactor N c r s z.im : ℝ) : ℂ) := by
  unfold epsteinMode besselFactor epsteinIntegrand
  have hpull : ∫ u : ℝ,
      Complex.exp (-2 * π * I * (r : ℂ) * ((b.val : ℂ) + (c : ℂ) * (z.re : ℂ)) / (N : ℂ)) *
      Complex.exp (((s : ℂ) - 1 / 2) * (u : ℂ)) *
      ((Real.exp (-π * z.im * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) : ℝ) : ℂ) =
      Complex.exp (-2 * π * I * (r : ℂ) * ((b.val : ℂ) + (c : ℂ) * (z.re : ℂ)) / (N : ℂ)) *
      ∫ u : ℝ, ((Real.exp ((s - 1 / 2) * u) *
        Real.exp (-π * z.im * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    congr 1; ext u
    rw [mul_assoc]
    congr 1
    rw [Complex.ofReal_mul, Complex.ofReal_exp]
    congr 1; push_cast; ring
  rw [hpull]
  have hcomm : ∫ u : ℝ, ((Real.exp ((s - 1 / 2) * u) *
      Real.exp (-π * z.im * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) : ℝ) : ℂ) =
      ((∫ u : ℝ, Real.exp ((s - 1 / 2) * u) *
        Real.exp (-π * z.im * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) : ℝ) : ℂ) := by
    by_cases hint : Integrable (fun u : ℝ => Real.exp ((s - 1 / 2) * u) *
        Real.exp (-π * z.im * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)))) volume
    · exact Complex.ofRealCLM.integral_comp_comm hint
    · have hintC : ¬ Integrable (fun u : ℝ => ((Real.exp ((s - 1 / 2) * u) *
          Real.exp (-π * z.im * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) : ℝ) : ℂ)) volume := by
        intro hC
        exact hint (Complex.reCLM.integrable_comp hC)
      rw [integral_undef hint, integral_undef hintC, Complex.ofReal_zero]
  rw [hcomm, Complex.ofReal_mul]
  ring

/-- Polynomial-in-`(e^u + e^{-u})` domination by `exp(-|u|)` for K-Bessel integrands. -/
private lemma bessel_poly_exp_bound {N : ℕ} (hN : 1 ≤ N) {c r : ℤ} (hc : c ≠ 0) (hr : r ≠ 0)
    {y₀ y : ℝ} (hy₀ : 0 < y₀) (hy : y₀ ≤ y) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {k : ℕ} (_hk : k ≤ 2) (u : ℝ) :
    (π * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) ^ k *
      Real.exp ((s - 1 / 2) * u) *
      Real.exp (-π * y * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) ≤
    (π * ((c : ℝ) ^ 2 + (r : ℝ) ^ 2)) ^ k *
      Real.exp ((k + 2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) *
      Real.exp (-|u|) *
      Real.exp (-π * y / (2 * (N : ℝ))) *
      Real.exp (-(π * y₀ / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hy_pos : 0 < y := lt_of_lt_of_le hy₀ hy
  have hE_le : π * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)) ≤
      π * ((c : ℝ) ^ 2 + (r : ℝ) ^ 2) * Real.exp |u| := by
    have h1 : Real.exp u ≤ Real.exp |u| := Real.exp_le_exp.mpr (le_abs_self u)
    have h2 : Real.exp (-u) ≤ Real.exp |u| := Real.exp_le_exp.mpr (neg_le_abs u)
    have h3 : ((r : ℝ) / (N : ℝ)) ^ 2 ≤ (r : ℝ) ^ 2 := by
      rw [div_pow]; exact div_le_self (sq_nonneg _) (by nlinarith)
    have h4 : (c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u) ≤
        ((c : ℝ) ^ 2 + (r : ℝ) ^ 2) * Real.exp |u| := by
      have ha : (c : ℝ) ^ 2 * Real.exp u ≤ (c : ℝ) ^ 2 * Real.exp |u| :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      have hb : ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u) ≤ (r : ℝ) ^ 2 * Real.exp |u| :=
        mul_le_mul h3 h2 (Real.exp_pos _).le (sq_nonneg _)
      linarith
    have hmul := mul_le_mul_of_nonneg_left h4 Real.pi_pos.le
    linarith
  have hpow_le : (π * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) ^ k ≤
      (π * ((c : ℝ) ^ 2 + (r : ℝ) ^ 2)) ^ k * Real.exp ((k : ℝ) * |u|) := by
    have h1 := pow_le_pow_left₀ (by positivity) hE_le k
    refine h1.trans_eq ?_
    rw [mul_pow, ← Real.exp_nat_mul]
  have hrest : Real.exp ((k : ℝ) * |u|) * Real.exp ((s - 1 / 2) * u) *
      Real.exp (-π * y * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) ≤
      Real.exp ((k + 2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) *
      Real.exp (-|u|) * Real.exp (-π * y / (2 * (N : ℝ))) *
      Real.exp (-(π * y₀ / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hs_abs : |s - 1 / 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsu : (s - 1 / 2) * u ≤ |u| := by
      calc (s - 1 / 2) * u ≤ |(s - 1 / 2) * u| := le_abs_self _
        _ = |s - 1 / 2| * |u| := abs_mul _ _
        _ ≤ 1 * |u| := mul_le_mul_of_nonneg_right hs_abs (abs_nonneg u)
        _ = |u| := one_mul _
    have hsplit := exp_quad_ge_split hN hc hr hy_pos u
    have hmono1 : (π * y₀ / (2 * (N : ℝ) ^ 2)) * (Real.exp u + Real.exp (-u)) ≤
        (π * y / (2 * (N : ℝ) ^ 2)) * (Real.exp u + Real.exp (-u)) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy Real.pi_pos.le) (by positivity)
    have hmono2 : (π * y₀ / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|) ≤
        (π * y / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy Real.pi_pos.le) (by positivity)
    have hκ : 0 < π * y₀ / (2 * (N : ℝ) ^ 2) := by positivity
    have hu_bd := exp_quad_u_bound (M := (k : ℝ) + 1) hκ u
    have hneg1 : -π * y * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)) =
        -(π * y * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) := by ring
    have hneg2 : -π * y / (2 * (N : ℝ)) = -(π * y / (2 * (N : ℝ))) := by ring
    have hk2 : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
    rw [hk2] at hu_bd
    linarith
  have hnn : 0 ≤ Real.exp ((s - 1 / 2) * u) *
      Real.exp (-π * y * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) := by
    positivity
  calc (π * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) ^ k *
        Real.exp ((s - 1 / 2) * u) *
        Real.exp (-π * y * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)))
      = (π * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) ^ k *
        (Real.exp ((s - 1 / 2) * u) *
        Real.exp (-π * y * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)))) := by ring
    _ ≤ ((π * ((c : ℝ) ^ 2 + (r : ℝ) ^ 2)) ^ k * Real.exp ((k : ℝ) * |u|)) *
        (Real.exp ((s - 1 / 2) * u) *
        Real.exp (-π * y * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)))) :=
        mul_le_mul_of_nonneg_right hpow_le hnn
    _ = (π * ((c : ℝ) ^ 2 + (r : ℝ) ^ 2)) ^ k *
        (Real.exp ((k : ℝ) * |u|) * Real.exp ((s - 1 / 2) * u) *
        Real.exp (-π * y * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)))) := by ring
    _ ≤ _ := by
        have hmul := mul_le_mul_of_nonneg_left hrest
          (show 0 ≤ (π * ((c : ℝ) ^ 2 + (r : ℝ) ^ 2)) ^ k by positivity)
        linarith

/-- First derivative of `besselFactor N c r s` at `y > 0`. -/
private lemma hasDerivAt_besselFactor {N : ℕ} (hN : 1 ≤ N) {c r : ℤ} (hc : c ≠ 0) (hr : r ≠ 0)
    {s y : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hy : 0 < y) :
    HasDerivAt (besselFactor N c r s) (besselFactorDeriv N c r s y) y := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hrew : besselFactor N c r s = fun t : ℝ => (1 / (N : ℝ)) *
      ∫ u : ℝ, Real.sqrt t * Real.exp ((s - 1 / 2) * u) *
        Real.exp (-π * t * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) := by
    ext t; unfold besselFactor
    rw [div_eq_mul_inv, mul_comm (Real.sqrt t), mul_assoc, ← integral_const_mul, ← one_div]
    congr 1; apply integral_congr_ae; refine ae_of_all _ fun u => by ring
  rw [hrew]
  unfold besselFactorDeriv
  refine HasDerivAt.const_mul (1 / (N : ℝ)) ?_
  let y₀ : ℝ := y / 2
  have hy₀ : 0 < y₀ := half_pos hy
  let E : ℝ → ℝ := fun u => π * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))
  let F : ℝ → ℝ → ℝ := fun t u => Real.sqrt t * Real.exp ((s - 1 / 2) * u) * Real.exp (-t * E u)
  let F' : ℝ → ℝ → ℝ := fun t u =>
    (1 / (2 * Real.sqrt t) - Real.sqrt t * E u) * Real.exp ((s - 1 / 2) * u) * Real.exp (-t * E u)
  let C0 : ℝ := (1 / (2 * Real.sqrt y₀)) *
    Real.exp ((0 + 2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) *
    Real.exp (-π * y₀ / (2 * (N : ℝ))) *
    Real.exp (-(π * y₀ / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|))
  let C1 : ℝ := Real.sqrt (2 * y) * (π * ((c : ℝ) ^ 2 + (r : ℝ) ^ 2)) *
    Real.exp ((1 + 2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) *
    Real.exp (-π * y₀ / (2 * (N : ℝ))) *
    Real.exp (-(π * y₀ / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|))
  have hF_eq : ∀ t u, Real.sqrt t * Real.exp ((s - 1 / 2) * u) *
      Real.exp (-π * t * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) = F t u := by
    intro t u; dsimp only [F, E]; congr 2; ring
  have hF'_eq : ∀ t u, (1 / (2 * Real.sqrt t) - Real.sqrt t *
      (π * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)))) *
      Real.exp ((s - 1 / 2) * u) *
      Real.exp (-π * t * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) = F' t u := by
    intro t u; dsimp only [F', E]; congr 2; ring
  simp_rw [hF_eq, hF'_eq]
  have hbound : ∀ᵐ u ∂volume, ∀ t ∈ Metric.ball y (y / 2), ‖F' t u‖ ≤ (C0 + C1) * Real.exp (-|u|) := by
    refine ae_of_all _ fun u t ht => ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    have ht_ge : y₀ ≤ t := by dsimp only [y₀]; linarith
    have ht_le : t ≤ 2 * y := by linarith
    have ht_pos : 0 < t := lt_of_lt_of_le hy₀ ht_ge
    dsimp only [F']
    have htri : |1 / (2 * Real.sqrt t) - Real.sqrt t * E u| ≤
        1 / (2 * Real.sqrt y₀) + Real.sqrt (2 * y) * E u := by
      have h1 : |1 / (2 * Real.sqrt t) - Real.sqrt t * E u| ≤
          |1 / (2 * Real.sqrt t)| + |Real.sqrt t * E u| := abs_sub _ _
      have h2 : |1 / (2 * Real.sqrt t)| ≤ 1 / (2 * Real.sqrt y₀) := by
        rw [abs_of_pos (by positivity)]
        exact one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht_ge) zero_le_two)
      have h3 : |Real.sqrt t * E u| ≤ Real.sqrt (2 * y) * E u := by
        have hE_nn : 0 ≤ E u := by dsimp only [E]; positivity
        rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hE_nn)]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht_le) hE_nn
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    have hb0 := bessel_poly_exp_bound hN hc hr hy₀ ht_ge hs0 hs1 (k := 0) (by omega) u
    have hb1 := bessel_poly_exp_bound hN hc hr hy₀ ht_ge hs0 hs1 (k := 1) (by omega) u
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_add] at hb0
    simp only [pow_one, Nat.cast_one] at hb1
    have hexp_mono : Real.exp (-π * t / (2 * (N : ℝ))) ≤ Real.exp (-π * y₀ / (2 * (N : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have h1 : π * y₀ / (2 * (N : ℝ)) ≤ π * t / (2 * (N : ℝ)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht_ge Real.pi_pos.le) (by positivity)
      rw [show -π * t / (2 * (N : ℝ)) = -(π * t / (2 * (N : ℝ))) by ring,
        show -π * y₀ / (2 * (N : ℝ)) = -(π * y₀ / (2 * (N : ℝ))) by ring]
      linarith
    have hEq_exp : Real.exp (-t * E u) =
        Real.exp (-π * t * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) := by
      dsimp only [E]; congr 1; ring
    rw [hEq_exp]
    have hstep1 : |1 / (2 * Real.sqrt t) - Real.sqrt t * E u| * Real.exp ((s - 1 / 2) * u) *
        Real.exp (-π * t * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) ≤
        (1 / (2 * Real.sqrt y₀)) * (Real.exp ((s - 1 / 2) * u) *
          Real.exp (-π * t * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)))) +
        Real.sqrt (2 * y) * (E u * Real.exp ((s - 1 / 2) * u) *
          Real.exp (-π * t * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)))) := by
      have hnn : 0 ≤ Real.exp ((s - 1 / 2) * u) *
          Real.exp (-π * t * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) := by
        positivity
      have hm := mul_le_mul_of_nonneg_right htri hnn
      linarith
    have ht0 : (1 / (2 * Real.sqrt y₀)) * (Real.exp ((s - 1 / 2) * u) *
        Real.exp (-π * t * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)))) ≤
        C0 * Real.exp (-|u|) := by
      have h1 : Real.exp ((s - 1 / 2) * u) *
          Real.exp (-π * t * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) ≤
          Real.exp ((2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) * Real.exp (-|u|) *
          Real.exp (-π * y₀ / (2 * (N : ℝ))) *
          Real.exp (-(π * y₀ / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|)) := by
        refine hb0.trans ?_
        have hm := mul_le_mul_of_nonneg_left hexp_mono
          (show 0 ≤ Real.exp ((2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) * Real.exp (-|u|) by positivity)
        exact mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
      have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / (2 * Real.sqrt y₀) by positivity)
      dsimp only [C0]; linarith
    have ht1 : Real.sqrt (2 * y) * (E u * Real.exp ((s - 1 / 2) * u) *
        Real.exp (-π * t * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)))) ≤
        C1 * Real.exp (-|u|) := by
      have h1 : E u * Real.exp ((s - 1 / 2) * u) *
          Real.exp (-π * t * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) ≤
          (π * ((c : ℝ) ^ 2 + (r : ℝ) ^ 2)) *
          Real.exp ((1 + 2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) * Real.exp (-|u|) *
          Real.exp (-π * y₀ / (2 * (N : ℝ))) *
          Real.exp (-(π * y₀ / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|)) := by
        refine hb1.trans ?_
        have hm := mul_le_mul_of_nonneg_left hexp_mono
          (show 0 ≤ (π * ((c : ℝ) ^ 2 + (r : ℝ) ^ 2)) *
            Real.exp ((1 + 2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) * Real.exp (-|u|) by positivity)
        exact mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
      have hm := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (2 * y))
      dsimp only [C1]; linarith
    linarith
  have hF_meas : ∀ᶠ t in 𝓝 y, AEStronglyMeasurable (F t) volume :=
    Filter.Eventually.of_forall fun t => (by unfold F E; fun_prop : Continuous _).aestronglyMeasurable
  have hF_int : Integrable (F y) volume := by
    let Cy : ℝ := Real.sqrt y * Real.exp ((0 + 2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) *
      Real.exp (-π * y / (2 * (N : ℝ))) *
      Real.exp (-(π * y₀ / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|))
    refine (integrable_exp_neg_abs.const_mul Cy).mono'
      ((by unfold F E; fun_prop : Continuous _).aestronglyMeasurable) (ae_of_all _ fun u => ?_)
    have hb := bessel_poly_exp_bound hN hc hr hy₀ (show y₀ ≤ y by dsimp only [y₀]; linarith) hs0 hs1
      (k := 0) (by omega) u
    simp only [pow_zero, one_mul, Nat.cast_zero] at hb
    dsimp only [F, E]
    rw [Real.norm_of_nonneg (by positivity), mul_assoc]
    have hEq_exp : Real.exp (-y * (π * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)))) =
        Real.exp (-π * y * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) := by
      congr 1; ring
    rw [hEq_exp]
    have hm := mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg y)
    dsimp only [Cy]; linarith
  have hF'_meas : AEStronglyMeasurable (F' y) volume :=
    (by unfold F' E; fun_prop : Continuous _).aestronglyMeasurable
  have hderiv_pt : ∀ᵐ u ∂volume, ∀ t ∈ Metric.ball y (y / 2), HasDerivAt (fun x => F x u) (F' t u) t := by
    refine ae_of_all _ fun u t ht => ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    have ht_pos : 0 < t := by linarith
    have h1 : HasDerivAt (fun x : ℝ => Real.sqrt x) (1 / (2 * Real.sqrt t)) t :=
      Real.hasDerivAt_sqrt ht_pos.ne'
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x * E u)) ((-E u) * Real.exp (-t * E u)) t := by
      have hl : HasDerivAt (fun x : ℝ => -x * E u) (-E u) t := by
        simpa using ((hasDerivAt_id t).neg).mul_const (E u)
      simpa [mul_comm] using hl.exp
    have h3 : HasDerivAt (fun x : ℝ => Real.sqrt x * Real.exp ((s - 1 / 2) * u) * Real.exp (-x * E u))
        ((1 / (2 * Real.sqrt t) * Real.exp ((s - 1 / 2) * u)) * Real.exp (-t * E u) +
          (Real.sqrt t * Real.exp ((s - 1 / 2) * u)) * ((-E u) * Real.exp (-t * E u))) t :=
      (h1.mul_const _).mul h2
    have hdeq : (1 / (2 * Real.sqrt t) * Real.exp ((s - 1 / 2) * u)) * Real.exp (-t * E u) +
        (Real.sqrt t * Real.exp ((s - 1 / 2) * u)) * ((-E u) * Real.exp (-t * E u)) = F' t u := by
      dsimp only [F']; ring
    rw [hdeq] at h3
    exact h3
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds y (half_pos hy))
    hF_meas hF_int hF'_meas hbound (integrable_exp_neg_abs.const_mul (C0 + C1)) hderiv_pt).2

/-- Second derivative of `besselFactor N c r s` at `y > 0`. -/
private lemma hasDerivAt_besselFactorDeriv {N : ℕ} (hN : 1 ≤ N) {c r : ℤ} (hc : c ≠ 0) (hr : r ≠ 0)
    {s y : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hy : 0 < y) :
    HasDerivAt (besselFactorDeriv N c r s) (besselFactorDeriv2 N c r s y) y := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  unfold besselFactorDeriv besselFactorDeriv2
  refine HasDerivAt.const_mul (1 / (N : ℝ)) ?_
  let y₀ : ℝ := y / 2
  have hy₀ : 0 < y₀ := half_pos hy
  let E : ℝ → ℝ := fun u => π * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))
  let F : ℝ → ℝ → ℝ := fun t u =>
    (1 / (2 * Real.sqrt t) - Real.sqrt t * E u) * Real.exp ((s - 1 / 2) * u) * Real.exp (-t * E u)
  let F' : ℝ → ℝ → ℝ := fun t u =>
    (-(1 / (4 * t * Real.sqrt t)) - (1 / Real.sqrt t) * E u + Real.sqrt t * (E u) ^ 2) *
      Real.exp ((s - 1 / 2) * u) * Real.exp (-t * E u)
  let P_cr : ℝ := π * ((c : ℝ) ^ 2 + (r : ℝ) ^ 2)
  let C0 : ℝ := (1 / (4 * y₀ * Real.sqrt y₀)) *
    Real.exp ((0 + 2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) *
    Real.exp (-π * y₀ / (2 * (N : ℝ))) *
    Real.exp (-(π * y₀ / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|))
  let C1 : ℝ := (1 / Real.sqrt y₀) * P_cr *
    Real.exp ((1 + 2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) *
    Real.exp (-π * y₀ / (2 * (N : ℝ))) *
    Real.exp (-(π * y₀ / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|))
  let C2 : ℝ := Real.sqrt (2 * y) * P_cr ^ 2 *
    Real.exp ((2 + 2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) *
    Real.exp (-π * y₀ / (2 * (N : ℝ))) *
    Real.exp (-(π * y₀ / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|))
  have hF_eq : ∀ t u, (1 / (2 * Real.sqrt t) - Real.sqrt t *
      (π * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)))) *
      Real.exp ((s - 1 / 2) * u) *
      Real.exp (-π * t * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) = F t u := by
    intro t u; dsimp only [F, E]; congr 2; ring
  have hF'_eq : ∀ t u, (-(1 / (4 * t * Real.sqrt t)) -
      (1 / Real.sqrt t) * (π * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) +
      Real.sqrt t * (π * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) ^ 2) *
      Real.exp ((s - 1 / 2) * u) *
      Real.exp (-π * t * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) = F' t u := by
    intro t u; dsimp only [F', E]; congr 2; ring
  simp_rw [hF_eq, hF'_eq]
  have hbound : ∀ᵐ u ∂volume, ∀ t ∈ Metric.ball y (y / 2),
      ‖F' t u‖ ≤ (C0 + C1 + C2) * Real.exp (-|u|) := by
    refine ae_of_all _ fun u t ht => ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    have ht_ge : y₀ ≤ t := by dsimp only [y₀]; linarith
    have ht_le : t ≤ 2 * y := by linarith
    have ht_pos : 0 < t := lt_of_lt_of_le hy₀ ht_ge
    have hE_nn : 0 ≤ E u := by dsimp only [E]; positivity
    dsimp only [F']
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    have htri : |-(1 / (4 * t * Real.sqrt t)) - (1 / Real.sqrt t) * E u + Real.sqrt t * (E u) ^ 2| ≤
        1 / (4 * y₀ * Real.sqrt y₀) + (1 / Real.sqrt y₀) * E u + Real.sqrt (2 * y) * (E u) ^ 2 := by
      have h1 : |-(1 / (4 * t * Real.sqrt t)) - (1 / Real.sqrt t) * E u + Real.sqrt t * (E u) ^ 2| ≤
          |-(1 / (4 * t * Real.sqrt t))| + |(1 / Real.sqrt t) * E u| + |Real.sqrt t * (E u) ^ 2| := by
        have ha := abs_add_le (-(1 / (4 * t * Real.sqrt t)) - (1 / Real.sqrt t) * E u) (Real.sqrt t * (E u) ^ 2)
        have hb := abs_sub (-(1 / (4 * t * Real.sqrt t))) ((1 / Real.sqrt t) * E u)
        linarith
      have h2 : |-(1 / (4 * t * Real.sqrt t))| ≤ 1 / (4 * y₀ * Real.sqrt y₀) := by
        rw [abs_neg, abs_of_pos (by positivity)]
        refine one_div_le_one_div_of_le (by positivity) ?_
        exact mul_le_mul (by linarith) (Real.sqrt_le_sqrt ht_ge) (Real.sqrt_nonneg _) (by positivity)
      have h3 : |(1 / Real.sqrt t) * E u| ≤ (1 / Real.sqrt y₀) * E u := by
        rw [abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right
          (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hy₀) (Real.sqrt_le_sqrt ht_ge)) hE_nn
      have h4 : |Real.sqrt t * (E u) ^ 2| ≤ Real.sqrt (2 * y) * (E u) ^ 2 := by
        rw [abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht_le) (sq_nonneg _)
      linarith
    have hexp_mono : Real.exp (-π * t / (2 * (N : ℝ))) ≤ Real.exp (-π * y₀ / (2 * (N : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have h1 : π * y₀ / (2 * (N : ℝ)) ≤ π * t / (2 * (N : ℝ)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht_ge Real.pi_pos.le) (by positivity)
      rw [show -π * t / (2 * (N : ℝ)) = -(π * t / (2 * (N : ℝ))) by ring,
        show -π * y₀ / (2 * (N : ℝ)) = -(π * y₀ / (2 * (N : ℝ))) by ring]
      linarith
    have hEq_exp : Real.exp (-t * E u) =
        Real.exp (-π * t * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) := by
      dsimp only [E]; congr 1; ring
    rw [hEq_exp]
    have hb0 := bessel_poly_exp_bound hN hc hr hy₀ ht_ge hs0 hs1 (k := 0) (by omega) u
    have hb1 := bessel_poly_exp_bound hN hc hr hy₀ ht_ge hs0 hs1 (k := 1) (by omega) u
    have hb2 := bessel_poly_exp_bound hN hc hr hy₀ ht_ge hs0 hs1 (k := 2) (by omega) u
    simp only [pow_zero, one_mul, Nat.cast_zero] at hb0
    simp only [pow_one, Nat.cast_one] at hb1
    simp only [Nat.cast_ofNat] at hb2
    have hnn : 0 ≤ Real.exp ((s - 1 / 2) * u) *
        Real.exp (-π * t * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) := by
      positivity
    have hstep1 := mul_le_mul_of_nonneg_right htri hnn
    have ht0 : (1 / (4 * y₀ * Real.sqrt y₀)) * (Real.exp ((s - 1 / 2) * u) *
        Real.exp (-π * t * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)))) ≤
        C0 * Real.exp (-|u|) := by
      have h1 : Real.exp ((s - 1 / 2) * u) *
          Real.exp (-π * t * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) ≤
          Real.exp ((0 + 2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) * Real.exp (-|u|) *
          Real.exp (-π * y₀ / (2 * (N : ℝ))) *
          Real.exp (-(π * y₀ / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|)) := by
        refine hb0.trans ?_
        have hm := mul_le_mul_of_nonneg_left hexp_mono
          (show 0 ≤ Real.exp ((0 + 2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) * Real.exp (-|u|) by positivity)
        exact mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
      have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / (4 * y₀ * Real.sqrt y₀) by positivity)
      dsimp only [C0]; linarith
    have ht1 : (1 / Real.sqrt y₀) * (E u * Real.exp ((s - 1 / 2) * u) *
        Real.exp (-π * t * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)))) ≤
        C1 * Real.exp (-|u|) := by
      have h1 : E u * Real.exp ((s - 1 / 2) * u) *
          Real.exp (-π * t * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) ≤
          P_cr * Real.exp ((1 + 2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) * Real.exp (-|u|) *
          Real.exp (-π * y₀ / (2 * (N : ℝ))) *
          Real.exp (-(π * y₀ / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|)) := by
        refine hb1.trans ?_
        have hm := mul_le_mul_of_nonneg_left hexp_mono
          (show 0 ≤ P_cr * Real.exp ((1 + 2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) * Real.exp (-|u|) by
            dsimp only [P_cr]; positivity)
        exact mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
      have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / Real.sqrt y₀ by positivity)
      dsimp only [C1]; linarith
    have ht2 : Real.sqrt (2 * y) * ((E u) ^ 2 * Real.exp ((s - 1 / 2) * u) *
        Real.exp (-π * t * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)))) ≤
        C2 * Real.exp (-|u|) := by
      have h1 : (E u) ^ 2 * Real.exp ((s - 1 / 2) * u) *
          Real.exp (-π * t * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) ≤
          P_cr ^ 2 * Real.exp ((2 + 2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) * Real.exp (-|u|) *
          Real.exp (-π * y₀ / (2 * (N : ℝ))) *
          Real.exp (-(π * y₀ / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|)) := by
        refine hb2.trans ?_
        have hm := mul_le_mul_of_nonneg_left hexp_mono
          (show 0 ≤ P_cr ^ 2 * Real.exp ((2 + 2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) * Real.exp (-|u|) by
            dsimp only [P_cr]; positivity)
        exact mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
      have hm := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (2 * y))
      dsimp only [C2]; linarith
    linarith
  have hF_meas : ∀ᶠ t in 𝓝 y, AEStronglyMeasurable (F t) volume :=
    Filter.Eventually.of_forall fun t => (by unfold F E; fun_prop : Continuous _).aestronglyMeasurable
  have hF_int : Integrable (F y) volume := by
    let Cy : ℝ := ((1 / (2 * Real.sqrt y)) *
        Real.exp ((0 + 2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) +
      Real.sqrt y * P_cr * Real.exp ((1 + 2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2))))) *
      Real.exp (-π * y / (2 * (N : ℝ))) *
      Real.exp (-(π * y₀ / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|))
    refine (integrable_exp_neg_abs.const_mul Cy).mono'
      ((by unfold F E; fun_prop : Continuous _).aestronglyMeasurable) (ae_of_all _ fun u => ?_)
    have hb0 := bessel_poly_exp_bound hN hc hr hy₀ (show y₀ ≤ y by dsimp only [y₀]; linarith) hs0 hs1
      (k := 0) (by omega) u
    have hb1 := bessel_poly_exp_bound hN hc hr hy₀ (show y₀ ≤ y by dsimp only [y₀]; linarith) hs0 hs1
      (k := 1) (by omega) u
    simp only [pow_zero, one_mul, Nat.cast_zero] at hb0
    simp only [pow_one, Nat.cast_one] at hb1
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    have htri : |1 / (2 * Real.sqrt y) - Real.sqrt y * E u| ≤
        1 / (2 * Real.sqrt y) + Real.sqrt y * E u := by
      have h1 := abs_sub (1 / (2 * Real.sqrt y)) (Real.sqrt y * E u)
      have hE_nn : 0 ≤ E u := by dsimp only [E]; positivity
      have ha1 : |1 / (2 * Real.sqrt y)| = 1 / (2 * Real.sqrt y) := abs_of_pos (by positivity)
      have ha2 : |Real.sqrt y * E u| = Real.sqrt y * E u := abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hE_nn)
      linarith
    have hEq_exp : Real.exp (-y * E u) =
        Real.exp (-π * y * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) := by
      dsimp only [E]; congr 1; ring
    rw [hEq_exp]
    have hnn : 0 ≤ Real.exp ((s - 1 / 2) * u) *
        Real.exp (-π * y * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) := by
      positivity
    have hm := mul_le_mul_of_nonneg_right htri hnn
    have hm0 := mul_le_mul_of_nonneg_left hb0 (show 0 ≤ 1 / (2 * Real.sqrt y) by positivity)
    have hm1 := mul_le_mul_of_nonneg_left hb1 (Real.sqrt_nonneg y)
    dsimp only [Cy, P_cr, E] at hm0 hm1 ⊢
    linarith
  have hF'_meas : AEStronglyMeasurable (F' y) volume :=
    (by unfold F' E; fun_prop : Continuous _).aestronglyMeasurable
  have hderiv_pt : ∀ᵐ u ∂volume, ∀ t ∈ Metric.ball y (y / 2), HasDerivAt (fun x => F x u) (F' t u) t := by
    refine ae_of_all _ fun u t ht => ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    have ht_pos : 0 < t := by linarith
    have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
    have hsq_rt : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
    have hrt : HasDerivAt (fun x : ℝ => Real.sqrt x) (1 / (2 * Real.sqrt t)) t :=
      Real.hasDerivAt_sqrt ht_pos.ne'
    have hinv_rt : HasDerivAt (fun x : ℝ => 1 / (2 * Real.sqrt x))
        (-(1 / (4 * t * Real.sqrt t))) t := by
      have h1 : HasDerivAt (fun x : ℝ => 2 * Real.sqrt x) (2 * (1 / (2 * Real.sqrt t))) t :=
        hrt.const_mul 2
      have h2 := (hasDerivAt_const t (1 : ℝ)).div h1 (by positivity)
      have hdeq : (0 * (2 * Real.sqrt t) - 1 * (2 * (1 / (2 * Real.sqrt t)))) / (2 * Real.sqrt t) ^ 2 =
          -(1 / (4 * t * Real.sqrt t)) := by
        rw [mul_pow, hsq_rt]; field_simp [hsqrt_ne, ht_pos.ne']; ring
      rw [hdeq] at h2
      exact h2
    have hcoef : HasDerivAt (fun x : ℝ => 1 / (2 * Real.sqrt x) - Real.sqrt x * E u)
        (-(1 / (4 * t * Real.sqrt t)) - (1 / (2 * Real.sqrt t)) * E u) t :=
      hinv_rt.sub (hrt.mul_const (E u))
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x * E u)) ((-E u) * Real.exp (-t * E u)) t := by
      have hl : HasDerivAt (fun x : ℝ => -x * E u) (-E u) t := by
        simpa using ((hasDerivAt_id t).neg).mul_const (E u)
      simpa [mul_comm] using hl.exp
    have hprod := (hcoef.mul_const (Real.exp ((s - 1 / 2) * u))).mul hexp
    have hdeq : ((-(1 / (4 * t * Real.sqrt t)) - 1 / (2 * Real.sqrt t) * E u) *
        Real.exp ((s - 1 / 2) * u)) * Real.exp (-t * E u) +
        ((1 / (2 * Real.sqrt t) - Real.sqrt t * E u) * Real.exp ((s - 1 / 2) * u)) *
        (-E u * Real.exp (-t * E u)) = F' t u := by
      dsimp only [F']; ring
    rw [hdeq] at hprod
    exact hprod
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds y (half_pos hy))
    hF_meas hF_int hF'_meas hbound (integrable_exp_neg_abs.const_mul (C0 + C1 + C2)) hderiv_pt).2

/-- 1D K-Bessel eigenfunction ODE:
`-y² (-(2π r c / N)² besselFactor y + besselFactorDeriv2 y) = s (1 - s) besselFactor y`. -/
private lemma besselFactor_ode {N : ℕ} (hN : 1 ≤ N) {c r : ℤ} (hc : c ≠ 0) (hr : r ≠ 0)
    {s y : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hy : 0 < y) :
    (-(y ^ 2)) * (-((2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ)) ^ 2) * besselFactor N c r s y +
      besselFactorDeriv2 N c r s y) =
    (s * (1 - s)) * besselFactor N c r s y := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  let A : ℝ := π * (c : ℝ) ^ 2
  let B : ℝ := π * ((r : ℝ) / (N : ℝ)) ^ 2
  let E : ℝ → ℝ := fun u => A * Real.exp u + B * Real.exp (-u)
  let F : ℝ → ℝ := fun u => A * Real.exp u - B * Real.exp (-u)
  let g : ℝ → ℝ := fun u => Real.exp (-y * E u)
  let P : ℝ → ℝ := fun u => Real.exp ((s - 1 / 2) * u) * (-y * F u - (s - 1 / 2)) * g u
  let P' : ℝ → ℝ := fun u =>
    ((-y * E u + y ^ 2 * (F u) ^ 2) - (s - 1 / 2) ^ 2) * Real.exp ((s - 1 / 2) * u) * g u
  have hderivP : ∀ u : ℝ, HasDerivAt P (P' u) u := by
    intro u
    have hE' : HasDerivAt E (F u) u := by
      have h1 : HasDerivAt (fun x => A * Real.exp x) (A * Real.exp u) u :=
        (Real.hasDerivAt_exp u).const_mul A
      have h2 : HasDerivAt (fun x => B * Real.exp (-x)) (B * (-Real.exp (-u))) u := by
        have := ((hasDerivAt_id u).neg).exp.const_mul B
        simpa [mul_comm] using this
      have h3 := h1.add h2
      have hdeq : A * Real.exp u + B * (-Real.exp (-u)) = F u := by dsimp only [F]; ring
      rw [hdeq] at h3; exact h3
    have hF' : HasDerivAt F (E u) u := by
      have h1 : HasDerivAt (fun x => A * Real.exp x) (A * Real.exp u) u :=
        (Real.hasDerivAt_exp u).const_mul A
      have h2 : HasDerivAt (fun x => B * Real.exp (-x)) (B * (-Real.exp (-u))) u := by
        have := ((hasDerivAt_id u).neg).exp.const_mul B
        simpa [mul_comm] using this
      have h3 := h1.sub h2
      have hdeq : A * Real.exp u - B * (-Real.exp (-u)) = E u := by dsimp only [E]; ring
      rw [hdeq] at h3; exact h3
    have hg' : HasDerivAt g ((-y * F u) * g u) u := by
      have h1 : HasDerivAt (fun x => -y * E x) (-y * F u) u := hE'.const_mul (-y)
      simpa [g, mul_comm] using h1.exp
    have hw' : HasDerivAt (fun x => Real.exp ((s - 1 / 2) * x))
        ((s - 1 / 2) * Real.exp ((s - 1 / 2) * u)) u := by
      have hl : HasDerivAt (fun x => (s - 1 / 2) * x) (s - 1 / 2) u := by
        simpa using (hasDerivAt_id u).const_mul (s - 1 / 2)
      simpa [mul_comm] using hl.exp
    have hm' : HasDerivAt (fun x => -y * F x - (s - 1 / 2)) (-y * E u) u :=
      (hF'.const_mul (-y)).sub_const _
    have hprod := (hw'.mul hm').mul hg'
    change HasDerivAt P
      (((s - 1 / 2) * Real.exp ((s - 1 / 2) * u) * (-y * F u - (s - 1 / 2)) +
        Real.exp ((s - 1 / 2) * u) * (-y * E u)) * g u +
        Real.exp ((s - 1 / 2) * u) * (-y * F u - (s - 1 / 2)) * (-y * F u * g u)) u at hprod
    have hdeq : ((s - 1 / 2) * Real.exp ((s - 1 / 2) * u) * (-y * F u - (s - 1 / 2)) +
        Real.exp ((s - 1 / 2) * u) * (-y * E u)) * g u +
        Real.exp ((s - 1 / 2) * u) * (-y * F u - (s - 1 / 2)) * (-y * F u * g u) = P' u := by
      dsimp only [P']; ring
    rw [hdeq] at hprod; exact hprod
  -- Prove `P'` is integrable and `P u → 0` as `u → ±∞`
  have hE_eq : ∀ u, -y * E u = -π * y * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)) := by
    intro u; dsimp only [E, A, B]; ring
  have hF_le_E : ∀ u, |F u| ≤ E u := fun u => by
    dsimp only [F, E, A, B]
    have ha : 0 ≤ π * (c : ℝ) ^ 2 * Real.exp u := by positivity
    have hb : 0 ≤ π * ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u) := by positivity
    rw [abs_le]; constructor <;> linarith
  have hP'_int : Integrable P' volume := by
    let P_cr : ℝ := π * ((c : ℝ) ^ 2 + (r : ℝ) ^ 2)
    let K_bd : ℝ := (y * P_cr * Real.exp ((1 + 2 : ℝ) ^ 2 / (2 * (π * y / (2 * (N : ℝ) ^ 2)))) +
        y ^ 2 * P_cr ^ 2 * Real.exp ((2 + 2 : ℝ) ^ 2 / (2 * (π * y / (2 * (N : ℝ) ^ 2)))) +
        (s - 1 / 2) ^ 2 * Real.exp ((0 + 2 : ℝ) ^ 2 / (2 * (π * y / (2 * (N : ℝ) ^ 2))))) *
      Real.exp (-π * y / (2 * (N : ℝ))) *
      Real.exp (-(π * y / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|))
    refine (integrable_exp_neg_abs.const_mul K_bd).mono'
      ((by unfold P' g E F A B; fun_prop : Continuous _).aestronglyMeasurable) (ae_of_all _ fun u => ?_)
    dsimp only [P', g]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    have htri : |(-y * E u + y ^ 2 * (F u) ^ 2) - (s - 1 / 2) ^ 2| ≤
        y * E u + y ^ 2 * (E u) ^ 2 + (s - 1 / 2) ^ 2 := by
      have hE_nn : 0 ≤ E u := by dsimp only [E, A, B]; positivity
      have hF2 : (F u) ^ 2 ≤ (E u) ^ 2 := by
        rw [← sq_abs (F u)]; exact pow_le_pow_left₀ (abs_nonneg _) (hF_le_E u) 2
      have h1 := abs_sub (-y * E u + y ^ 2 * (F u) ^ 2) ((s - 1 / 2) ^ 2)
      have h2 := abs_add_le (-y * E u) (y ^ 2 * (F u) ^ 2)
      rw [abs_of_nonneg (sq_nonneg (s - 1 / 2))] at h1
      rw [abs_mul, abs_neg, abs_of_pos hy, abs_of_nonneg hE_nn,
        abs_of_nonneg (mul_nonneg (sq_nonneg y) (sq_nonneg (F u)))] at h2
      nlinarith
    have hb0 := bessel_poly_exp_bound hN hc hr hy le_rfl hs0 hs1 (k := 0) (by omega) u
    have hb1 := bessel_poly_exp_bound hN hc hr hy le_rfl hs0 hs1 (k := 1) (by omega) u
    have hb2 := bessel_poly_exp_bound hN hc hr hy le_rfl hs0 hs1 (k := 2) (by omega) u
    simp only [pow_zero, one_mul, Nat.cast_zero] at hb0
    simp only [pow_one, Nat.cast_one] at hb1
    simp only [Nat.cast_ofNat] at hb2
    have hE_rew : E u = π * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)) := by
      dsimp only [E, A, B]; ring
    rw [← hE_rew] at hb1 hb2
    have hge_rew : Real.exp (-y * E u) =
        Real.exp (-π * y * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) := by
      rw [hE_eq]
    rw [hge_rew]
    have hnn : 0 ≤ Real.exp ((s - 1 / 2) * u) *
        Real.exp (-π * y * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) := by
      positivity
    have hm := mul_le_mul_of_nonneg_right htri hnn
    have hm0 := mul_le_mul_of_nonneg_left hb0 (sq_nonneg (s - 1 / 2))
    have hm1 := mul_le_mul_of_nonneg_left hb1 hy.le
    have hm2 := mul_le_mul_of_nonneg_left hb2 (sq_nonneg y)
    dsimp only [K_bd, P_cr] at hm0 hm1 hm2 ⊢
    linarith
  have hP_decay : ∃ C : ℝ, ∀ u : ℝ, |P u| ≤ C * Real.exp (-|u|) := by
    let P_cr : ℝ := π * ((c : ℝ) ^ 2 + (r : ℝ) ^ 2)
    refine ⟨(y * P_cr * Real.exp ((1 + 2 : ℝ) ^ 2 / (2 * (π * y / (2 * (N : ℝ) ^ 2)))) +
        |s - 1 / 2| * Real.exp ((0 + 2 : ℝ) ^ 2 / (2 * (π * y / (2 * (N : ℝ) ^ 2))))) *
      Real.exp (-π * y / (2 * (N : ℝ))) *
      Real.exp (-(π * y / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|)), fun u => ?_⟩
    dsimp only [P, g]
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), hE_eq]
    have htri : |-y * F u - (s - 1 / 2)| ≤ y * E u + |s - 1 / 2| := by
      have h1 := abs_sub (-y * F u) (s - 1 / 2)
      rw [abs_mul, abs_neg, abs_of_pos hy] at h1
      nlinarith [hF_le_E u]
    have hb0 := bessel_poly_exp_bound hN hc hr hy le_rfl hs0 hs1 (k := 0) (by omega) u
    have hb1 := bessel_poly_exp_bound hN hc hr hy le_rfl hs0 hs1 (k := 1) (by omega) u
    simp only [pow_zero, one_mul, Nat.cast_zero] at hb0
    simp only [pow_one, Nat.cast_one] at hb1
    have hE_rew : E u = π * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)) := by
      dsimp only [E, A, B]; ring
    rw [← hE_rew] at hb1
    have hnn : 0 ≤ Real.exp ((s - 1 / 2) * u) *
        Real.exp (-π * y * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) := by
      positivity
    have hm := mul_le_mul_of_nonneg_right htri hnn
    have hm0 := mul_le_mul_of_nonneg_left hb0 (abs_nonneg (s - 1 / 2))
    have hm1 := mul_le_mul_of_nonneg_left hb1 hy.le
    dsimp only [P_cr] at hm0 hm1 ⊢
    linarith
  obtain ⟨CP, hCP⟩ := hP_decay
  have hP_top : Tendsto P atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun u => hCP u) ?_
    have h1 : Tendsto (fun u : ℝ => CP * Real.exp (-u)) atTop (𝓝 (CP * 0)) :=
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul CP
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    rw [abs_of_nonneg hu]
  have hP_bot : Tendsto P atBot (𝓝 0) := by
    refine squeeze_zero_norm (fun u => hCP u) ?_
    have h1 : Tendsto (fun u : ℝ => CP * Real.exp u) atBot (𝓝 (CP * 0)) :=
      Real.tendsto_exp_atBot.const_mul CP
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with u hu
    rw [abs_of_nonpos hu, neg_neg]
  have hint_zero : ∫ u : ℝ, P' u = 0 := by
    rw [integral_of_hasDerivAt_of_tendsto hderivP hP'_int hP_bot hP_top, sub_self]
  -- Now compare `-(y^2) * (-α^2 besselFactor y + besselFactorDeriv2 y) - s(1-s) besselFactor y` with `-(√y / N) ∫ P'`!
  have hsqrt_ne : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  have hsq_rt : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
  have hEF : ∀ u, (E u) ^ 2 - (2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ)) ^ 2 = (F u) ^ 2 := by
    intro u
    dsimp only [E, F, A, B]
    have hexp1 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc (π * (c : ℝ) ^ 2 * Real.exp u + π * ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)) ^ 2 -
          (2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ)) ^ 2
        = (π * (c : ℝ) ^ 2 * Real.exp u - π * ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)) ^ 2 +
          4 * π ^ 2 * (c : ℝ) ^ 2 * ((r : ℝ) / (N : ℝ)) ^ 2 * (Real.exp u * Real.exp (-u)) -
          (2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ)) ^ 2 := by ring
      _ = (π * (c : ℝ) ^ 2 * Real.exp u - π * ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)) ^ 2 := by
          rw [hexp1]; ring
  -- Integrability of the two base integrals
  have hint_0 : Integrable (fun u : ℝ => Real.exp ((s - 1 / 2) * u) * g u) volume := by
    let C0 : ℝ := Real.exp ((0 + 2 : ℝ) ^ 2 / (2 * (π * y / (2 * (N : ℝ) ^ 2)))) *
      Real.exp (-π * y / (2 * (N : ℝ))) *
      Real.exp (-(π * y / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|))
    refine (integrable_exp_neg_abs.const_mul C0).mono'
      ((by unfold g E A B; fun_prop : Continuous _).aestronglyMeasurable) (ae_of_all _ fun u => ?_)
    have hb0 := bessel_poly_exp_bound hN hc hr hy le_rfl hs0 hs1 (k := 0) (by omega) u
    simp only [pow_zero, one_mul, Nat.cast_zero] at hb0
    rw [Real.norm_of_nonneg (by positivity), show g u =
      Real.exp (-π * y * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) by
        dsimp only [g]; rw [hE_eq]]
    dsimp only [C0]; linarith
  have hpointwise : ∀ u : ℝ,
      (-(y ^ 2)) * (-((2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ)) ^ 2) * (Real.sqrt y * (Real.exp ((s - 1 / 2) * u) * g u)) +
        (-(1 / (4 * y * Real.sqrt y)) - (1 / Real.sqrt y) * E u + Real.sqrt y * (E u) ^ 2) *
          Real.exp ((s - 1 / 2) * u) * g u) =
      (s * (1 - s)) * (Real.sqrt y * (Real.exp ((s - 1 / 2) * u) * g u)) - Real.sqrt y * P' u := by
    intro u
    have h1 : (E u) ^ 2 - (2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ)) ^ 2 = (F u) ^ 2 := hEF u
    dsimp only [P']
    have hdiv1 : y ^ 2 * (1 / (4 * y * Real.sqrt y)) = Real.sqrt y / 4 := by
      field_simp [hsqrt_ne, hy.ne']
      rw [hsq_rt]
    have hdiv2 : y ^ 2 * (1 / Real.sqrt y) = y * Real.sqrt y := by
      field_simp [hsqrt_ne]
      rw [hsq_rt]
    have hcomb : (-(y ^ 2)) * (-((2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ)) ^ 2) * Real.sqrt y +
        (-(1 / (4 * y * Real.sqrt y)) - (1 / Real.sqrt y) * E u + Real.sqrt y * (E u) ^ 2)) =
        (s * (1 - s)) * Real.sqrt y - Real.sqrt y * ((-y * E u + y ^ 2 * (F u) ^ 2) - (s - 1 / 2) ^ 2) := by
      linear_combination Real.sqrt y * y ^ 2 * (-h1) + hdiv1 + E u * hdiv2
    calc (-(y ^ 2)) * (-((2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ)) ^ 2) *
          (Real.sqrt y * (Real.exp ((s - 1 / 2) * u) * g u)) +
          (-(1 / (4 * y * Real.sqrt y)) - (1 / Real.sqrt y) * E u + Real.sqrt y * (E u) ^ 2) *
            Real.exp ((s - 1 / 2) * u) * g u)
        = (-(y ^ 2)) * (-((2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ)) ^ 2) * Real.sqrt y +
            (-(1 / (4 * y * Real.sqrt y)) - (1 / Real.sqrt y) * E u + Real.sqrt y * (E u) ^ 2)) *
          (Real.exp ((s - 1 / 2) * u) * g u) := by ring
      _ = ((s * (1 - s)) * Real.sqrt y - Real.sqrt y * ((-y * E u + y ^ 2 * (F u) ^ 2) - (s - 1 / 2) ^ 2)) *
          (Real.exp ((s - 1 / 2) * u) * g u) := by rw [hcomb]
      _ = _ := by ring
  have hrew_lhs : (-(y ^ 2)) * (-((2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ)) ^ 2) * besselFactor N c r s y +
      besselFactorDeriv2 N c r s y) =
      (1 / (N : ℝ)) * ∫ u : ℝ,
        (-(y ^ 2)) * (-((2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ)) ^ 2) * (Real.sqrt y * (Real.exp ((s - 1 / 2) * u) * g u)) +
          (-(1 / (4 * y * Real.sqrt y)) - (1 / Real.sqrt y) * E u + Real.sqrt y * (E u) ^ 2) *
            Real.exp ((s - 1 / 2) * u) * g u) := by
    have hint_comb : Integrable (fun u : ℝ =>
        (-(1 / (4 * y * Real.sqrt y)) - (1 / Real.sqrt y) * E u + Real.sqrt y * (E u) ^ 2) *
          Real.exp ((s - 1 / 2) * u) * g u) volume := by
      have hsub : (fun u : ℝ =>
          (-(1 / (4 * y * Real.sqrt y)) - (1 / Real.sqrt y) * E u + Real.sqrt y * (E u) ^ 2) *
            Real.exp ((s - 1 / 2) * u) * g u) =
          fun u : ℝ => ((2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ)) ^ 2 * Real.sqrt y -
            (s * (1 - s)) * Real.sqrt y / y ^ 2) * (Real.exp ((s - 1 / 2) * u) * g u) +
            (Real.sqrt y / y ^ 2) * P' u := by
        ext u
        have hp := hpointwise u
        have hy2_ne : y ^ 2 ≠ 0 := pow_ne_zero 2 hy.ne'
        have hmul_y : y ^ 2 * ((-(1 / (4 * y * Real.sqrt y)) - (1 / Real.sqrt y) * E u +
            Real.sqrt y * (E u) ^ 2) * Real.exp ((s - 1 / 2) * u) * g u) =
            y ^ 2 * (((2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ)) ^ 2 * Real.sqrt y -
              (s * (1 - s)) * Real.sqrt y / y ^ 2) * (Real.exp ((s - 1 / 2) * u) * g u) +
              (Real.sqrt y / y ^ 2) * P' u) := by
          have h1 : y ^ 2 * (((2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ)) ^ 2 * Real.sqrt y -
              (s * (1 - s)) * Real.sqrt y / y ^ 2) * (Real.exp ((s - 1 / 2) * u) * g u) +
              (Real.sqrt y / y ^ 2) * P' u) =
              y ^ 2 * (2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ)) ^ 2 *
                (Real.sqrt y * (Real.exp ((s - 1 / 2) * u) * g u)) -
              (s * (1 - s)) * (Real.sqrt y * (Real.exp ((s - 1 / 2) * u) * g u)) +
              Real.sqrt y * P' u := by field_simp [hy2_ne]
          rw [h1]
          linear_combination -hp
        exact mul_left_cancel₀ hy2_ne hmul_y
      rw [hsub]
      exact (hint_0.const_mul _).add (hP'_int.const_mul _)
    unfold besselFactor besselFactorDeriv2
    have hg_rew : ∀ u, Real.exp (-π * y * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) = g u :=
      fun u => by dsimp only [g]; rw [hE_eq]
    have hE_rew : ∀ u, π * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)) = E u :=
      fun u => by dsimp only [E, A, B]; ring
    simp_rw [hg_rew, hE_rew]
    rw [integral_const_mul, integral_add ((hint_0.const_mul _).const_mul _) hint_comb]
    simp_rw [integral_const_mul]
    ring
  rw [hrew_lhs]
  simp_rw [hpointwise]
  rw [integral_sub ((hint_0.const_mul _).const_mul _) (hP'_int.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, hint_zero, mul_zero, sub_zero]
  unfold besselFactor
  have hg_rew : ∀ u, Real.exp (-π * y * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) = g u :=
    fun u => by dsimp only [g]; rw [hE_eq]
  simp_rw [hg_rew]
  ring

/-- Elementary polynomial-vs-exponential bound: `x^k * exp(-α x) ≤ k! / α^k` for `α > 0`, `x ≥ 0`. -/
private lemma pow_mul_exp_neg_le {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) (k : ℕ) :
    x ^ k * Real.exp (-α * x) ≤ (Nat.factorial k : ℝ) / α ^ k := by
  have h1 := Real.pow_div_factorial_le_exp (α * x) (by positivity) k
  have hfact : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hαk : (0 : ℝ) < α ^ k := pow_pos hα k
  rw [div_le_iff₀ hfact] at h1
  rw [le_div_iff₀' hαk]
  calc α ^ k * (x ^ k * Real.exp (-α * x))
      = (α * x) ^ k * Real.exp (-(α * x)) := by
          rw [mul_pow, ← mul_assoc]
          congr 2; ring
    _ ≤ (Real.exp (α * x) * (Nat.factorial k : ℝ)) * Real.exp (-(α * x)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = (Real.exp (α * x) * Real.exp (-(α * x))) * (Nat.factorial k : ℝ) := by ring
    _ = (Nat.factorial k : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- Summability of `(1 + |c| + |r|)^k * exp(-β (|c| + |r|))` over `ℤ × ℤ` for `β > 0`. -/
private lemma summable_poly_exp_neg_prod {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    Summable (fun p : ℤ × ℤ =>
      (1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ k * Real.exp (-β * (|(p.1 : ℝ)| + |(p.2 : ℝ)|))) := by
  have hβ2 : 0 < β / 2 := by linarith
  let C : ℝ := Real.exp (β / 2) * ((Nat.factorial k : ℝ) / (β / 2) ^ k)
  refine ((summable_exp_neg_mul_abs_prod hβ2).mul_left C).of_nonneg_of_le
    (fun p => by positivity) (fun p => ?_)
  have hx : 0 ≤ 1 + |(p.1 : ℝ)| + |(p.2 : ℝ)| := by positivity
  have hpk := pow_mul_exp_neg_le hβ2 hx k
  have hexp : Real.exp (-β * (|(p.1 : ℝ)| + |(p.2 : ℝ)|)) =
      Real.exp (β / 2) * Real.exp (-(β / 2) * (1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|)) *
      Real.exp (-(β / 2) * (|(p.1 : ℝ)| + |(p.2 : ℝ)|)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [hexp]
  have h1 : (1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ k *
      (Real.exp (β / 2) * Real.exp (-(β / 2) * (1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|)) *
        Real.exp (-(β / 2) * (|(p.1 : ℝ)| + |(p.2 : ℝ)|))) =
      Real.exp (β / 2) * ((1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ k *
        Real.exp (-(β / 2) * (1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|))) *
        Real.exp (-(β / 2) * (|(p.1 : ℝ)| + |(p.2 : ℝ)|)) := by ring
  rw [h1]
  have hm := mul_le_mul_of_nonneg_left hpk (Real.exp_pos (β / 2)).le
  exact mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le

/-- Uniform bound on `|besselFactor N c r s y|` for `y ≥ y₀ > 0` and `0 ≤ s ≤ 1`. -/
private lemma abs_besselFactor_le {N : ℕ} (hN : 1 ≤ N) {c r : ℤ} (hc : c ≠ 0) (hr : r ≠ 0)
    {y₀ y s : ℝ} (hy₀ : 0 < y₀) (hy : y₀ ≤ y) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |besselFactor N c r s y| ≤
      ((Real.sqrt y / (N : ℝ)) *
        Real.exp ((2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) *
        (∫ u : ℝ, Real.exp (-|u|))) *
      Real.exp (-π * y / (2 * (N : ℝ))) *
      Real.exp (-(π * y₀ / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  unfold besselFactor
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt y / (N : ℝ))]
  let M : ℝ := Real.exp ((2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) *
    Real.exp (-π * y / (2 * (N : ℝ))) *
    Real.exp (-(π * y₀ / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|))
  have hint : |∫ u : ℝ, Real.exp ((s - 1 / 2) * u) *
      Real.exp (-π * y * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)))| ≤
      M * (∫ u : ℝ, Real.exp (-|u|)) := by
    calc |∫ u : ℝ, Real.exp ((s - 1 / 2) * u) *
          Real.exp (-π * y * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)))|
        = ‖∫ u : ℝ, Real.exp ((s - 1 / 2) * u) *
            Real.exp (-π * y * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)))‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ u : ℝ, ‖Real.exp ((s - 1 / 2) * u) *
            Real.exp (-π * y * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u : ℝ, M * Real.exp (-|u|) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (integrable_exp_neg_abs.const_mul M) (ae_of_all _ fun u => ?_)
          have hb := bessel_poly_exp_bound hN hc hr hy₀ hy hs0 hs1 (k := 0) (by omega) u
          simp only [pow_zero, one_mul, Nat.cast_zero, zero_add] at hb
          dsimp only
          rw [Real.norm_of_nonneg (by positivity)]
          dsimp only [M]; linarith
      _ = M * (∫ u : ℝ, Real.exp (-|u|)) := integral_const_mul M _
  have hm := mul_le_mul_of_nonneg_left hint (by positivity : 0 ≤ Real.sqrt y / (N : ℝ))
  dsimp only [M] at hm; linarith

/-- Uniform bound on `|besselFactorDeriv N c r s y|` for `y ≥ y₀ > 0` and `0 ≤ s ≤ 1`. -/
private lemma abs_besselFactorDeriv_le {N : ℕ} (hN : 1 ≤ N) {c r : ℤ} (hc : c ≠ 0) (hr : r ≠ 0)
    {y₀ y s : ℝ} (hy₀ : 0 < y₀) (hy : y₀ ≤ y) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |besselFactorDeriv N c r s y| ≤
      ((1 / (N : ℝ)) * (1 / (2 * Real.sqrt y₀) + Real.sqrt y * π) *
        Real.exp ((3 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) *
        (∫ u : ℝ, Real.exp (-|u|))) *
      (1 + |(c : ℝ)| + |(r : ℝ)|) ^ 2 *
      Real.exp (-π * y / (2 * (N : ℝ))) *
      Real.exp (-(π * y₀ / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hypos : 0 < y := lt_of_lt_of_le hy₀ hy
  unfold besselFactorDeriv
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (N : ℝ))]
  let E : ℝ → ℝ := fun u => π * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))
  let g : ℝ → ℝ := fun u => Real.exp ((s - 1 / 2) * u) *
    Real.exp (-π * y * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)))
  have hE_nn : ∀ u, 0 ≤ E u := fun u => by dsimp only [E]; positivity
  have hg_nn : ∀ u, 0 ≤ g u := fun u => by dsimp only [g]; positivity
  have h1_le_sq : (1 : ℝ) ≤ (1 + |(c : ℝ)| + |(r : ℝ)|) ^ 2 := by
    have : (1 : ℝ) ≤ 1 + |(c : ℝ)| + |(r : ℝ)| := by linarith [abs_nonneg (c : ℝ), abs_nonneg (r : ℝ)]
    nlinarith
  have hcr_le_sq : (c : ℝ) ^ 2 + (r : ℝ) ^ 2 ≤ (1 + |(c : ℝ)| + |(r : ℝ)|) ^ 2 := by
    have hc2 : (c : ℝ) ^ 2 = |(c : ℝ)| ^ 2 := (sq_abs _).symm
    have hr2 : (r : ℝ) ^ 2 = |(r : ℝ)| ^ 2 := (sq_abs _).symm
    rw [hc2, hr2]
    nlinarith [abs_nonneg (c : ℝ), abs_nonneg (r : ℝ)]
  have hexp_23 : Real.exp ((2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) ≤
      Real.exp ((3 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) := by
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  let M : ℝ := (1 / (2 * Real.sqrt y₀) + Real.sqrt y * π) *
    Real.exp ((3 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) *
    (1 + |(c : ℝ)| + |(r : ℝ)|) ^ 2 *
    Real.exp (-π * y / (2 * (N : ℝ))) *
    Real.exp (-(π * y₀ / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|))
  have hint : |∫ u : ℝ, (1 / (2 * Real.sqrt y) - Real.sqrt y * E u) * g u| ≤
      M * (∫ u : ℝ, Real.exp (-|u|)) := by
    calc |∫ u : ℝ, (1 / (2 * Real.sqrt y) - Real.sqrt y * E u) * g u|
        = ‖∫ u : ℝ, (1 / (2 * Real.sqrt y) - Real.sqrt y * E u) * g u‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ u : ℝ, ‖(1 / (2 * Real.sqrt y) - Real.sqrt y * E u) * g u‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u : ℝ, M * Real.exp (-|u|) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (integrable_exp_neg_abs.const_mul M) (ae_of_all _ fun u => ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn u)]
          have habs : |1 / (2 * Real.sqrt y) - Real.sqrt y * E u| ≤
              1 / (2 * Real.sqrt y₀) + Real.sqrt y * E u := by
            have h1 : |1 / (2 * Real.sqrt y) - Real.sqrt y * E u| ≤
                1 / (2 * Real.sqrt y) + Real.sqrt y * E u := by
              calc |1 / (2 * Real.sqrt y) - Real.sqrt y * E u|
                  ≤ |1 / (2 * Real.sqrt y)| + |Real.sqrt y * E u| := abs_sub _ _
                _ = 1 / (2 * Real.sqrt y) + Real.sqrt y * E u := by
                    rw [abs_of_nonneg (by positivity),
                      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg y) (hE_nn u))]
            have hsq : 1 / (2 * Real.sqrt y) ≤ 1 / (2 * Real.sqrt y₀) :=
              one_div_le_one_div_of_le (by positivity) (by nlinarith [Real.sqrt_le_sqrt hy])
            linarith
          have hb0 := bessel_poly_exp_bound hN hc hr hy₀ hy hs0 hs1 (k := 0) (by omega) u
          simp only [pow_zero, one_mul, Nat.cast_zero, zero_add] at hb0
          have hb1 := bessel_poly_exp_bound hN hc hr hy₀ hy hs0 hs1 (k := 1) (by omega) u
          simp only [pow_one, Nat.cast_one] at hb1
          have h12 : (1 + 2 : ℝ) = 3 := by norm_num
          rw [h12] at hb1
          have hterm0 : 1 / (2 * Real.sqrt y₀) * g u ≤
              1 / (2 * Real.sqrt y₀) *
                Real.exp ((3 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) *
                (1 + |(c : ℝ)| + |(r : ℝ)|) ^ 2 *
                Real.exp (-π * y / (2 * (N : ℝ))) *
                Real.exp (-(π * y₀ / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|)) *
                Real.exp (-|u|) := by
            have hgu : g u ≤ Real.exp ((3 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) *
                Real.exp (-|u|) * Real.exp (-π * y / (2 * (N : ℝ))) *
                Real.exp (-(π * y₀ / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|)) := by
              refine hb0.trans ?_
              have hm1 := mul_le_mul_of_nonneg_right hexp_23 (Real.exp_pos (-|u|)).le
              have hm2 := mul_le_mul_of_nonneg_right hm1 (Real.exp_pos (-π * y / (2 * (N : ℝ)))).le
              exact mul_le_mul_of_nonneg_right hm2
                (Real.exp_pos (-(π * y₀ / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|))).le
            have hgu2 : g u ≤ Real.exp ((3 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) *
                (1 + |(c : ℝ)| + |(r : ℝ)|) ^ 2 * Real.exp (-π * y / (2 * (N : ℝ))) *
                Real.exp (-(π * y₀ / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|)) * Real.exp (-|u|) := by
              have hle := mul_le_mul_of_nonneg_left h1_le_sq
                (show 0 ≤ Real.exp ((3 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) *
                  Real.exp (-|u|) * Real.exp (-π * y / (2 * (N : ℝ))) *
                  Real.exp (-(π * y₀ / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|)) by positivity)
              linarith
            have hm := mul_le_mul_of_nonneg_left hgu2 (by positivity : 0 ≤ 1 / (2 * Real.sqrt y₀))
            linarith
          have hterm1 : Real.sqrt y * E u * g u ≤
              Real.sqrt y * π *
                Real.exp ((3 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) *
                (1 + |(c : ℝ)| + |(r : ℝ)|) ^ 2 *
                Real.exp (-π * y / (2 * (N : ℝ))) *
                Real.exp (-(π * y₀ / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|)) *
                Real.exp (-|u|) := by
            have hEu : E u * g u ≤ π * (1 + |(c : ℝ)| + |(r : ℝ)|) ^ 2 *
                Real.exp ((3 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) *
                Real.exp (-|u|) * Real.exp (-π * y / (2 * (N : ℝ))) *
                Real.exp (-(π * y₀ / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|)) := by
              have hEgu : E u * g u = E u * Real.exp ((s - 1 / 2) * u) *
                  Real.exp (-π * y * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) := by
                dsimp only [g]; ring
              rw [hEgu]
              refine hb1.trans ?_
              have hm0 := mul_le_mul_of_nonneg_left hcr_le_sq Real.pi_pos.le
              have hm1 := mul_le_mul_of_nonneg_right hm0
                (show 0 ≤ Real.exp ((3 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) *
                  Real.exp (-|u|) * Real.exp (-π * y / (2 * (N : ℝ))) *
                  Real.exp (-(π * y₀ / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|)) by positivity)
              linarith
            have hm := mul_le_mul_of_nonneg_left hEu (Real.sqrt_nonneg y)
            linarith
          have hmul := mul_le_mul_of_nonneg_right habs (hg_nn u)
          dsimp only [M]; linarith
      _ = M * (∫ u : ℝ, Real.exp (-|u|)) := integral_const_mul M _
  have hm := mul_le_mul_of_nonneg_left hint (by positivity : 0 ≤ 1 / (N : ℝ))
  have hrew : (∫ u : ℝ, (1 / (2 * Real.sqrt y) - Real.sqrt y * E u) * g u) =
      ∫ u : ℝ, (1 / (2 * Real.sqrt y) -
        Real.sqrt y * (π * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u)))) *
        Real.exp ((s - 1 / 2) * u) *
        Real.exp (-π * y * ((c : ℝ) ^ 2 * Real.exp u + ((r : ℝ) / (N : ℝ)) ^ 2 * Real.exp (-u))) := by
    congr 1; ext u; dsimp only [E, g]; ring
  rw [hrew] at hm
  dsimp only [M] at hm; linarith

/-- Uniform bound on `|besselFactorDeriv2 N c r s y|` via `besselFactor_ode` (zero extra integrals!). -/
private lemma abs_besselFactorDeriv2_le {N : ℕ} (hN : 1 ≤ N) {c r : ℤ} (hc : c ≠ 0) (hr : r ≠ 0)
    {y₀ y s : ℝ} (hy₀ : 0 < y₀) (hy : y₀ ≤ y) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |besselFactorDeriv2 N c r s y| ≤
      (((2 * π) ^ 2 + 1 / y₀ ^ 2) * (Real.sqrt y / (N : ℝ)) *
        Real.exp ((2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) *
        (∫ u : ℝ, Real.exp (-|u|))) *
      (1 + |(c : ℝ)| + |(r : ℝ)|) ^ 4 *
      Real.exp (-π * y / (2 * (N : ℝ))) *
      Real.exp (-(π * y₀ / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hypos : 0 < y := lt_of_lt_of_le hy₀ hy
  have hode := besselFactor_ode hN hc hr hs0 hs1 hypos
  have hrew : besselFactorDeriv2 N c r s y =
      ((2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ)) ^ 2 - s * (1 - s) / y ^ 2) *
        besselFactor N c r s y := by
    have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hypos.ne'
    apply mul_left_cancel₀ hy2
    have h1 : y ^ 2 * (((2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ)) ^ 2 - s * (1 - s) / y ^ 2) *
        besselFactor N c r s y) =
        y ^ 2 * (2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ)) ^ 2 * besselFactor N c r s y -
        s * (1 - s) * besselFactor N c r s y := by field_simp [hy2]
    rw [h1]; linarith
  rw [hrew, abs_mul]
  have hcoef : |(2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ)) ^ 2 - s * (1 - s) / y ^ 2| ≤
      ((2 * π) ^ 2 + 1 / y₀ ^ 2) * (1 + |(c : ℝ)| + |(r : ℝ)|) ^ 4 := by
    have htri : |(2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ)) ^ 2 - s * (1 - s) / y ^ 2| ≤
        (2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ)) ^ 2 + s * (1 - s) / y ^ 2 := by
      calc |(2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ)) ^ 2 - s * (1 - s) / y ^ 2|
          ≤ |(2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ)) ^ 2| + |s * (1 - s) / y ^ 2| := abs_sub _ _
        _ = (2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ)) ^ 2 + s * (1 - s) / y ^ 2 := by
            rw [abs_of_nonneg (sq_nonneg _),
              abs_of_nonneg (div_nonneg (mul_nonneg hs0 (by linarith)) (sq_nonneg y))]
    have hrc : (2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ)) ^ 2 ≤
        (2 * π) ^ 2 * (1 + |(c : ℝ)| + |(r : ℝ)|) ^ 4 := by
      have hdiv : |(2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ))| ≤
          (2 * π) * (1 + |(c : ℝ)| + |(r : ℝ)|) ^ 2 := by
        rw [abs_div, abs_of_pos hNpos]
        refine (div_le_self (abs_nonneg _) hNge1).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
        have hmul_le : |(r : ℝ)| * |(c : ℝ)| ≤ (1 + |(c : ℝ)| + |(r : ℝ)|) ^ 2 := by
          nlinarith [abs_nonneg (c : ℝ), abs_nonneg (r : ℝ)]
        nlinarith [Real.pi_pos]
      calc (2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ)) ^ 2
          = |(2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ))| ^ 2 := (sq_abs _).symm
        _ ≤ ((2 * π) * (1 + |(c : ℝ)| + |(r : ℝ)|) ^ 2) ^ 2 := by
            nlinarith [abs_nonneg (2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ))]
        _ = (2 * π) ^ 2 * (1 + |(c : ℝ)| + |(r : ℝ)|) ^ 4 := by ring
    have hs_le : s * (1 - s) / y ^ 2 ≤ (1 / y₀ ^ 2) * (1 + |(c : ℝ)| + |(r : ℝ)|) ^ 4 := by
      have h1 : s * (1 - s) ≤ 1 := by nlinarith
      have h2 : s * (1 - s) / y ^ 2 ≤ 1 / y₀ ^ 2 :=
        (div_le_div_of_nonneg_right h1 (sq_nonneg y)).trans
          (one_div_le_one_div_of_le (sq_pos_of_pos hy₀) (by nlinarith))
      have hge1 : (1 : ℝ) ≤ (1 + |(c : ℝ)| + |(r : ℝ)|) ^ 4 := by
        have : (1 : ℝ) ≤ 1 + |(c : ℝ)| + |(r : ℝ)| := by linarith [abs_nonneg (c : ℝ), abs_nonneg (r : ℝ)]
        exact one_le_pow₀ this
      nlinarith [show (0 : ℝ) ≤ 1 / y₀ ^ 2 by positivity]
    linarith
  have hbf := abs_besselFactor_le hN hc hr hy₀ hy hs0 hs1
  have hmul := mul_le_mul hcoef hbf (abs_nonneg _) (by positivity)
  linarith

/-- Horizontal Fourier phase factor `x ↦ exp(-2π i r (b + c x) / N)`. -/
private noncomputable def phaseFactor (N : ℕ) (b : ZMod N) (c r : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (-2 * π * I * (r : ℂ) * ((b.val : ℂ) + (c : ℂ) * (x : ℂ)) / (N : ℂ))

private lemma norm_phaseFactor (N : ℕ) (b : ZMod N) (c r : ℤ) (x : ℝ) :
    ‖phaseFactor N b c r x‖ = 1 := by
  unfold phaseFactor
  rw [Complex.norm_exp]
  have harg : -2 * π * I * (r : ℂ) * ((b.val : ℂ) + (c : ℂ) * (x : ℂ)) / (N : ℂ) =
      (((-2 * π * (r : ℝ) * ((b.val : ℝ) + (c : ℝ) * x) / (N : ℝ) : ℝ) : ℂ) * I) := by
    push_cast; ring
  rw [harg, mul_I_re, ofReal_im, neg_zero, Real.exp_zero]

private lemma hasDerivAt_phaseFactor (N : ℕ) (b : ZMod N) (c r : ℤ) (x : ℝ) :
    HasDerivAt (phaseFactor N b c r)
      ((-2 * π * I * (r : ℂ) * (c : ℂ) / (N : ℂ)) * phaseFactor N b c r x) x := by
  unfold phaseFactor
  have hlin : HasDerivAt (fun t : ℝ => -2 * π * I * (r : ℂ) * ((b.val : ℂ) + (c : ℂ) * (t : ℂ)) / (N : ℂ))
      (-2 * π * I * (r : ℂ) * (c : ℂ) / (N : ℂ)) x := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) x := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => (b.val : ℂ) + (c : ℂ) * (t : ℂ)) (c : ℂ) x := by
      simpa using (h1.const_mul (c : ℂ)).const_add (b.val : ℂ)
    have h3 := (h2.const_mul (-2 * π * I * (r : ℂ))).div_const (N : ℂ)
    simpa [mul_div_assoc] using h3
  simpa [mul_comm] using hlin.cexp

private lemma epsteinMode_real_eq_phaseFactor (N : ℕ) (b : ZMod N) (c r : ℤ) (s : ℝ) (z : ℂ) :
    epsteinMode N b c r z (s : ℂ) =
      phaseFactor N b c r z.re * ((besselFactor N c r s z.im : ℝ) : ℂ) :=
  epsteinMode_real_eq N b c r s z

/-- First and second partial-derivative mode terms of `epsteinK` at real `s`. -/
private noncomputable def epsteinModeX (N : ℕ) (b : ZMod N) (c r : ℤ) (s : ℝ) (z : ℂ) : ℂ :=
  (-2 * π * I * (r : ℂ) * (c : ℂ) / (N : ℂ)) * phaseFactor N b c r z.re *
    ((besselFactor N c r s z.im : ℝ) : ℂ)

private noncomputable def epsteinModeY (N : ℕ) (b : ZMod N) (c r : ℤ) (s : ℝ) (z : ℂ) : ℂ :=
  phaseFactor N b c r z.re * ((besselFactorDeriv N c r s z.im : ℝ) : ℂ)

private noncomputable def epsteinModeXX (N : ℕ) (b : ZMod N) (c r : ℤ) (s : ℝ) (z : ℂ) : ℂ :=
  ((-((2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ)) ^ 2) : ℝ) : ℂ) * phaseFactor N b c r z.re *
    ((besselFactor N c r s z.im : ℝ) : ℂ)

private noncomputable def epsteinModeYY (N : ℕ) (b : ZMod N) (c r : ℤ) (s : ℝ) (z : ℂ) : ℂ :=
  phaseFactor N b c r z.re * ((besselFactorDeriv2 N c r s z.im : ℝ) : ℂ)

private noncomputable def epsteinKX (N : ℕ) (a b : ZMod N) (s : ℝ) (z : ℂ) : ℂ :=
  ∑' p : ℤ × ℤ, if (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 then epsteinModeX N b p.1 p.2 s z else 0

private noncomputable def epsteinKY (N : ℕ) (a b : ZMod N) (s : ℝ) (z : ℂ) : ℂ :=
  ∑' p : ℤ × ℤ, if (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 then epsteinModeY N b p.1 p.2 s z else 0

private noncomputable def epsteinKXX (N : ℕ) (a b : ZMod N) (s : ℝ) (z : ℂ) : ℂ :=
  ∑' p : ℤ × ℤ, if (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 then epsteinModeXX N b p.1 p.2 s z else 0

private noncomputable def epsteinKYY (N : ℕ) (a b : ZMod N) (s : ℝ) (z : ℂ) : ℂ :=
  ∑' p : ℤ × ℤ, if (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 then epsteinModeYY N b p.1 p.2 s z else 0

/-- Explicit first and second partial derivatives of `z ↦ epsteinLambda N a b z (s : ℂ)` at real `s`. -/
private noncomputable def epsteinLambdaX (N : ℕ) (a b : ZMod N) (s : ℝ) (z : ℂ) : ℂ :=
  epsteinKX N a b s z

private noncomputable def epsteinLambdaY (N : ℕ) (a b : ZMod N) (s : ℝ) (z : ℂ) : ℂ :=
  epsteinC1 N a b (s : ℂ) * (((s * z.im ^ (s - 1) : ℝ) : ℂ)) +
  epsteinC2 N a (s : ℂ) * ((((1 - s) * z.im ^ (-s) : ℝ) : ℂ)) +
  epsteinKY N a b s z

private noncomputable def epsteinLambdaXX (N : ℕ) (a b : ZMod N) (s : ℝ) (z : ℂ) : ℂ :=
  epsteinKXX N a b s z

private noncomputable def epsteinLambdaYY (N : ℕ) (a b : ZMod N) (s : ℝ) (z : ℂ) : ℂ :=
  epsteinC1 N a b (s : ℂ) * (((s * (s - 1) * z.im ^ (s - 2) : ℝ) : ℂ)) +
  epsteinC2 N a (s : ℂ) * ((((1 - s) * (-s) * z.im ^ (-s - 1) : ℝ) : ℂ)) +
  epsteinKYY N a b s z

/-- Uniform M-test norm bounds on `epsteinMode`, `ModeX`, `ModeY`, `ModeXX`, `ModeYY` for `0 < y₀ ≤ z.im ≤ y₁`. -/
private lemma norm_epsteinModeX_le {N : ℕ} (hN : 1 ≤ N) (b : ZMod N) {c r : ℤ}
    (hc : c ≠ 0) (hr : r ≠ 0) {y₀ y₁ s : ℝ} (hy₀ : 0 < y₀) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {z : ℂ} (hz0 : y₀ ≤ z.im) (hz1 : z.im ≤ y₁) :
    ‖epsteinModeX N b c r s z‖ ≤
      ((2 * π) * (Real.sqrt y₁ / (N : ℝ)) *
        Real.exp ((2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) *
        (∫ u : ℝ, Real.exp (-|u|))) *
      (1 + |(c : ℝ)| + |(r : ℝ)|) ^ 2 *
      Real.exp (-(π * y₀ / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  unfold epsteinModeX
  rw [norm_mul, norm_mul, norm_phaseFactor, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hcoef : ‖-2 * π * I * (r : ℂ) * (c : ℂ) / (N : ℂ)‖ ≤
      (2 * π) * (1 + |(c : ℝ)| + |(r : ℝ)|) ^ 2 := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
      Complex.norm_intCast, Complex.norm_intCast, Complex.norm_natCast]
    refine (div_le_self (by positivity) hNge1).trans ?_
    have hrc : |(r : ℝ)| * |(c : ℝ)| ≤ (1 + |(c : ℝ)| + |(r : ℝ)|) ^ 2 := by
      nlinarith [abs_nonneg (c : ℝ), abs_nonneg (r : ℝ)]
    nlinarith [Real.pi_pos]
  have hbf := abs_besselFactor_le hN hc hr hy₀ hz0 hs0 hs1
  have hsq : Real.sqrt z.im ≤ Real.sqrt y₁ := Real.sqrt_le_sqrt hz1
  have hexp1 : Real.exp (-π * z.im / (2 * (N : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (by nlinarith [Real.pi_pos, lt_of_lt_of_le hy₀ hz0]) (by positivity))
  have hbf1 : |besselFactor N c r s z.im| ≤
      ((Real.sqrt y₁ / (N : ℝ)) *
        Real.exp ((2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) *
        (∫ u : ℝ, Real.exp (-|u|))) *
      Real.exp (-(π * y₀ / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|)) := by
    have hint_nn : 0 ≤ ∫ u : ℝ, Real.exp (-|u|) := integral_nonneg fun _ => (Real.exp_pos _).le
    have h1 : (Real.sqrt z.im / (N : ℝ)) *
        Real.exp ((2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) *
        (∫ u : ℝ, Real.exp (-|u|)) ≤
        (Real.sqrt y₁ / (N : ℝ)) *
        Real.exp ((2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) *
        (∫ u : ℝ, Real.exp (-|u|)) := by
      have hd : Real.sqrt z.im / (N : ℝ) ≤ Real.sqrt y₁ / (N : ℝ) :=
        div_le_div_of_nonneg_right hsq hNpos.le
      have hm1 := mul_le_mul_of_nonneg_right hd
        (Real.exp_pos ((2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2))))).le
      exact mul_le_mul_of_nonneg_right hm1 hint_nn
    have h2 : ((Real.sqrt z.im / (N : ℝ)) *
        Real.exp ((2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) *
        (∫ u : ℝ, Real.exp (-|u|))) * Real.exp (-π * z.im / (2 * (N : ℝ))) ≤
        ((Real.sqrt y₁ / (N : ℝ)) *
        Real.exp ((2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) *
        (∫ u : ℝ, Real.exp (-|u|))) * 1 :=
      mul_le_mul h1 hexp1 (Real.exp_pos _).le (by positivity)
    have h3 := mul_le_mul_of_nonneg_right h2
      (Real.exp_pos (-(π * y₀ / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|))).le
    linarith
  have hmul := mul_le_mul hcoef hbf1 (abs_nonneg _) (by positivity)
  linarith

private lemma norm_epsteinModeY_le {N : ℕ} (hN : 1 ≤ N) (b : ZMod N) {c r : ℤ}
    (hc : c ≠ 0) (hr : r ≠ 0) {y₀ y₁ s : ℝ} (hy₀ : 0 < y₀) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {z : ℂ} (hz0 : y₀ ≤ z.im) (hz1 : z.im ≤ y₁) :
    ‖epsteinModeY N b c r s z‖ ≤
      ((1 / (N : ℝ)) * (1 / (2 * Real.sqrt y₀) + Real.sqrt y₁ * π) *
        Real.exp ((3 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) *
        (∫ u : ℝ, Real.exp (-|u|))) *
      (1 + |(c : ℝ)| + |(r : ℝ)|) ^ 2 *
      Real.exp (-(π * y₀ / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  unfold epsteinModeY
  rw [norm_mul, norm_phaseFactor, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hbf := abs_besselFactorDeriv_le hN hc hr hy₀ hz0 hs0 hs1
  have hsq : Real.sqrt z.im ≤ Real.sqrt y₁ := Real.sqrt_le_sqrt hz1
  have hexp1 : Real.exp (-π * z.im / (2 * (N : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (by nlinarith [Real.pi_pos, lt_of_lt_of_le hy₀ hz0]) (by positivity))
  have hint_nn : 0 ≤ ∫ u : ℝ, Real.exp (-|u|) := integral_nonneg fun _ => (Real.exp_pos _).le
  have h1 : (1 / (N : ℝ)) * (1 / (2 * Real.sqrt y₀) + Real.sqrt z.im * π) *
      Real.exp ((3 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) *
      (∫ u : ℝ, Real.exp (-|u|)) ≤
      (1 / (N : ℝ)) * (1 / (2 * Real.sqrt y₀) + Real.sqrt y₁ * π) *
      Real.exp ((3 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) *
      (∫ u : ℝ, Real.exp (-|u|)) := by
    have ha : 1 / (2 * Real.sqrt y₀) + Real.sqrt z.im * π ≤
        1 / (2 * Real.sqrt y₀) + Real.sqrt y₁ * π := by nlinarith [Real.pi_pos]
    have hm0 := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 1 / (N : ℝ))
    have hm1 := mul_le_mul_of_nonneg_right hm0
      (Real.exp_pos ((3 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2))))).le
    exact mul_le_mul_of_nonneg_right hm1 hint_nn
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (1 + |(c : ℝ)| + |(r : ℝ)|))
  have h3 := mul_le_mul h2 hexp1 (Real.exp_pos _).le (by positivity)
  have h4 := mul_le_mul_of_nonneg_right h3
    (Real.exp_pos (-(π * y₀ / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|))).le
  linarith

private lemma norm_epsteinModeXX_le {N : ℕ} (hN : 1 ≤ N) (b : ZMod N) {c r : ℤ}
    (hc : c ≠ 0) (hr : r ≠ 0) {y₀ y₁ s : ℝ} (hy₀ : 0 < y₀) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {z : ℂ} (hz0 : y₀ ≤ z.im) (hz1 : z.im ≤ y₁) :
    ‖epsteinModeXX N b c r s z‖ ≤
      ((2 * π) ^ 2 * (Real.sqrt y₁ / (N : ℝ)) *
        Real.exp ((2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) *
        (∫ u : ℝ, Real.exp (-|u|))) *
      (1 + |(c : ℝ)| + |(r : ℝ)|) ^ 4 *
      Real.exp (-(π * y₀ / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  unfold epsteinModeXX
  rw [norm_mul, norm_mul, norm_phaseFactor, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg _)]
  have hcoef : (2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ)) ^ 2 ≤
      (2 * π) ^ 2 * (1 + |(c : ℝ)| + |(r : ℝ)|) ^ 4 := by
    have hdiv : |(2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ))| ≤
        (2 * π) * (1 + |(c : ℝ)| + |(r : ℝ)|) ^ 2 := by
      rw [abs_div, abs_of_pos hNpos]
      refine (div_le_self (abs_nonneg _) hNge1).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
      have hrc : |(r : ℝ)| * |(c : ℝ)| ≤ (1 + |(c : ℝ)| + |(r : ℝ)|) ^ 2 := by
        nlinarith [abs_nonneg (c : ℝ), abs_nonneg (r : ℝ)]
      nlinarith [Real.pi_pos]
    calc (2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ)) ^ 2
        = |(2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ))| ^ 2 := (sq_abs _).symm
      _ ≤ ((2 * π) * (1 + |(c : ℝ)| + |(r : ℝ)|) ^ 2) ^ 2 := by
          nlinarith [abs_nonneg (2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ))]
      _ = (2 * π) ^ 2 * (1 + |(c : ℝ)| + |(r : ℝ)|) ^ 4 := by ring
  have hbf := abs_besselFactor_le hN hc hr hy₀ hz0 hs0 hs1
  have hsq : Real.sqrt z.im ≤ Real.sqrt y₁ := Real.sqrt_le_sqrt hz1
  have hexp1 : Real.exp (-π * z.im / (2 * (N : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (by nlinarith [Real.pi_pos, lt_of_lt_of_le hy₀ hz0]) (by positivity))
  have hint_nn : 0 ≤ ∫ u : ℝ, Real.exp (-|u|) := integral_nonneg fun _ => (Real.exp_pos _).le
  have hbf1 : |besselFactor N c r s z.im| ≤
      ((Real.sqrt y₁ / (N : ℝ)) *
        Real.exp ((2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) *
        (∫ u : ℝ, Real.exp (-|u|))) *
      Real.exp (-(π * y₀ / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|)) := by
    have h1 : (Real.sqrt z.im / (N : ℝ)) *
        Real.exp ((2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) *
        (∫ u : ℝ, Real.exp (-|u|)) ≤
        (Real.sqrt y₁ / (N : ℝ)) *
        Real.exp ((2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) *
        (∫ u : ℝ, Real.exp (-|u|)) := by
      have hd := div_le_div_of_nonneg_right hsq hNpos.le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hd (Real.exp_pos ((2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2))))).le)
        hint_nn
    have h2 := mul_le_mul h1 hexp1 (Real.exp_pos _).le (by positivity)
    have h3 := mul_le_mul_of_nonneg_right h2
      (Real.exp_pos (-(π * y₀ / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|))).le
    linarith
  have hmul := mul_le_mul hcoef hbf1 (abs_nonneg _) (by positivity)
  linarith

private lemma norm_epsteinModeYY_le {N : ℕ} (hN : 1 ≤ N) (b : ZMod N) {c r : ℤ}
    (hc : c ≠ 0) (hr : r ≠ 0) {y₀ y₁ s : ℝ} (hy₀ : 0 < y₀) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {z : ℂ} (hz0 : y₀ ≤ z.im) (hz1 : z.im ≤ y₁) :
    ‖epsteinModeYY N b c r s z‖ ≤
      (((2 * π) ^ 2 + 1 / y₀ ^ 2) * (Real.sqrt y₁ / (N : ℝ)) *
        Real.exp ((2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) *
        (∫ u : ℝ, Real.exp (-|u|))) *
      (1 + |(c : ℝ)| + |(r : ℝ)|) ^ 4 *
      Real.exp (-(π * y₀ / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  unfold epsteinModeYY
  rw [norm_mul, norm_phaseFactor, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hbf := abs_besselFactorDeriv2_le hN hc hr hy₀ hz0 hs0 hs1
  have hsq : Real.sqrt z.im ≤ Real.sqrt y₁ := Real.sqrt_le_sqrt hz1
  have hexp1 : Real.exp (-π * z.im / (2 * (N : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (by nlinarith [Real.pi_pos, lt_of_lt_of_le hy₀ hz0]) (by positivity))
  have hint_nn : 0 ≤ ∫ u : ℝ, Real.exp (-|u|) := integral_nonneg fun _ => (Real.exp_pos _).le
  have h1 : ((2 * π) ^ 2 + 1 / y₀ ^ 2) * (Real.sqrt z.im / (N : ℝ)) *
      Real.exp ((2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) *
      (∫ u : ℝ, Real.exp (-|u|)) ≤
      ((2 * π) ^ 2 + 1 / y₀ ^ 2) * (Real.sqrt y₁ / (N : ℝ)) *
      Real.exp ((2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) *
      (∫ u : ℝ, Real.exp (-|u|)) := by
    have hd := div_le_div_of_nonneg_right hsq hNpos.le
    have hm0 := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (2 * π) ^ 2 + 1 / y₀ ^ 2)
    have hm1 := mul_le_mul_of_nonneg_right hm0
      (Real.exp_pos ((2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2))))).le
    exact mul_le_mul_of_nonneg_right hm1 hint_nn
  have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (by positivity : 0 ≤ 1 + |(c : ℝ)| + |(r : ℝ)|) 4)
  have h3 := mul_le_mul h2 hexp1 (Real.exp_pos _).le (by positivity)
  have h4 := mul_le_mul_of_nonneg_right h3
    (Real.exp_pos (-(π * y₀ / (4 * (N : ℝ))) * (|(c : ℝ)| + |(r : ℝ)|))).le
  linarith

/-- Real Fréchet derivative of `z ↦ epsteinK N a b z (s : ℂ)` on `{z | 0 < z.im}`. -/
private lemma hasFDerivAt_epsteinK_real {N : ℕ} (hN : 1 ≤ N) (a b : ZMod N) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {z₀ : ℂ} (hz₀ : 0 < z₀.im) :
    HasFDerivAt (fun z : ℂ => epsteinK N a b z (s : ℂ))
      (Complex.reCLM.smulRight (epsteinKX N a b s z₀) +
        Complex.imCLM.smulRight (epsteinKY N a b s z₀)) z₀ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  let r₀ : ℝ := z₀.im / 2
  have hr₀ : 0 < r₀ := half_pos hz₀
  let y₀ : ℝ := z₀.im / 2
  let y₁ : ℝ := 3 * z₀.im / 2
  have hy₀ : 0 < y₀ := half_pos hz₀
  have hball_im : ∀ z ∈ Metric.ball z₀ r₀, y₀ ≤ z.im ∧ z.im ≤ y₁ := by
    intro z hz
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    have hdiff : |z.im - z₀.im| ≤ r₀ := by
      have h1 : |z.im - z₀.im| = |(z - z₀).im| := by simp
      rw [h1]
      exact (Complex.abs_im_le_norm (z - z₀)).trans hz.le
    rw [abs_le] at hdiff
    dsimp only [y₀, y₁, r₀] at hdiff ⊢
    constructor <;> linarith
  let CX : ℝ := (2 * π) * (Real.sqrt y₁ / (N : ℝ)) *
    Real.exp ((2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) * (∫ u : ℝ, Real.exp (-|u|))
  let CY : ℝ := (1 / (N : ℝ)) * (1 / (2 * Real.sqrt y₀) + Real.sqrt y₁ * π) *
    Real.exp ((3 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) * (∫ u : ℝ, Real.exp (-|u|))
  let u : ℤ × ℤ → ℝ := fun p =>
    (CX + CY) * (1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ 2 *
      Real.exp (-(π * y₀ / (4 * (N : ℝ))) * (|(p.1 : ℝ)| + |(p.2 : ℝ)|))
  have hu : Summable u := by
    have hβ : 0 < π * y₀ / (4 * (N : ℝ)) := by positivity
    simpa [u, mul_assoc] using (summable_poly_exp_neg_prod hβ 2).mul_left (CX + CY)
  let F : ℤ × ℤ → ℂ → ℂ := fun p z =>
    if (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 then epsteinMode N b p.1 p.2 z (s : ℂ) else 0
  let F' : ℤ × ℤ → ℂ → (ℂ →L[ℝ] ℂ) := fun p z =>
    if (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 then
      Complex.reCLM.smulRight (epsteinModeX N b p.1 p.2 s z) +
      Complex.imCLM.smulRight (epsteinModeY N b p.1 p.2 s z)
    else 0
  have hF_deriv : ∀ p z, z ∈ Metric.ball z₀ r₀ → HasFDerivAt (F p) (F' p z) z := by
    intro p z hz
    have hzim : 0 < z.im := lt_of_lt_of_le hy₀ (hball_im z hz).1
    dsimp only [F, F']
    by_cases hp : (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0
    · simp only [if_pos hp]
      have hrew : (fun w : ℂ => epsteinMode N b p.1 p.2 w (s : ℂ)) =
          (fun w : ℂ => phaseFactor N b p.1 p.2 w.re * ((besselFactor N p.1 p.2 s w.im : ℝ) : ℂ)) := by
        ext w; exact epsteinMode_real_eq_phaseFactor N b p.1 p.2 s w
      rw [hrew]
      have h1 : HasFDerivAt (fun w : ℂ => phaseFactor N b p.1 p.2 w.re)
          (Complex.reCLM.smulRight ((-2 * π * I * (p.2 : ℂ) * (p.1 : ℂ) / (N : ℂ)) *
            phaseFactor N b p.1 p.2 z.re)) z := by
        have hd := (hasDerivAt_phaseFactor N b p.1 p.2 z.re).hasFDerivAt.comp z Complex.reCLM.hasFDerivAt
        refine hd.congr_fderiv ?_
        ext v; simp [ContinuousLinearMap.smulRight_apply]
      have h2 : HasFDerivAt (fun w : ℂ => ((besselFactor N p.1 p.2 s w.im : ℝ) : ℂ))
          (Complex.imCLM.smulRight ((besselFactorDeriv N p.1 p.2 s z.im : ℝ) : ℂ)) z := by
        have hbd := (hasDerivAt_besselFactor hN hp.2.1 hp.2.2 hs0 hs1 hzim).ofReal_comp.hasFDerivAt
        have hcomp := hbd.comp z Complex.imCLM.hasFDerivAt
        refine hcomp.congr_fderiv ?_
        ext v
        simp [ContinuousLinearMap.smulRight_apply, Complex.real_smul]
      have hmul := h1.mul h2
      refine hmul.congr_fderiv ?_
      ext v
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
        Pi.smul_apply, ContinuousLinearMap.smulRight_apply, epsteinModeX, epsteinModeY,
        Complex.real_smul, smul_eq_mul]
      ring
    · simp only [if_neg hp]
      exact hasFDerivAt_const 0 z
  have hreCLM_le : ‖Complex.reCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      simpa using Complex.abs_re_le_norm z
  have himCLM_le : ‖Complex.imCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      simpa using Complex.abs_im_le_norm z
  have hF'_bd : ∀ p z, z ∈ Metric.ball z₀ r₀ → ‖F' p z‖ ≤ u p := by
    intro p z hz
    have hzim := hball_im z hz
    dsimp only [F', u]
    by_cases hp : (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0
    · rw [if_pos hp]
      have htri : ‖Complex.reCLM.smulRight (epsteinModeX N b p.1 p.2 s z) +
          Complex.imCLM.smulRight (epsteinModeY N b p.1 p.2 s z)‖ ≤
          ‖epsteinModeX N b p.1 p.2 s z‖ + ‖epsteinModeY N b p.1 p.2 s z‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [ContinuousLinearMap.norm_smulRight_apply]
          exact mul_le_of_le_one_left (norm_nonneg _) hreCLM_le
        · rw [ContinuousLinearMap.norm_smulRight_apply]
          exact mul_le_of_le_one_left (norm_nonneg _) himCLM_le
      have hX := norm_epsteinModeX_le hN b hp.2.1 hp.2.2 hy₀ hs0 hs1 hzim.1 hzim.2
      have hY := norm_epsteinModeY_le hN b hp.2.1 hp.2.2 hy₀ hs0 hs1 hzim.1 hzim.2
      dsimp only [CX, CY]; linarith
    · rw [if_neg hp, norm_zero]
      have hint_nn : 0 ≤ ∫ u : ℝ, Real.exp (-|u|) := integral_nonneg fun _ => (Real.exp_pos _).le
      dsimp only [CX, CY]; positivity
  have hF0 : Summable (fun p => F p z₀) := by
    have hM : |(s : ℂ).re - 1 / 2| ≤ 1 := by
      simp only [Complex.ofReal_re]
      rw [abs_le]; constructor <;> linarith
    have hbd_c : 0 < π * z₀.im / (4 * (N : ℝ)) := by positivity
    let C0 : ℝ := (Real.sqrt z₀.im / (N : ℝ)) *
      Real.exp ((1 + 1 : ℝ) ^ 2 / (2 * (π * z₀.im / (2 * (N : ℝ) ^ 2)))) *
      (∫ u : ℝ, Real.exp (-|u|)) * Real.exp (-π * z₀.im / (2 * (N : ℝ)))
    refine Summable.of_norm_bounded ((summable_exp_neg_mul_abs_prod hbd_c).mul_left C0) fun p => ?_
    dsimp only [F]
    by_cases hp : (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0
    · rw [if_pos hp]
      have h := norm_epsteinMode_le hN b hp.2.1 hp.2.2 hz₀ hM
      dsimp only [C0]; linarith
    · rw [if_neg hp, norm_zero]
      have hint_nn : 0 ≤ ∫ u : ℝ, Real.exp (-|u|) := integral_nonneg fun _ => (Real.exp_pos _).le
      dsimp only [C0]; positivity
  have htsum := hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball z₀ r₀).isPreconnected hF_deriv hF'_bd (Metric.mem_ball_self hr₀) hF0
    (Metric.mem_ball_self hr₀)
  have hsumX : Summable (fun p : ℤ × ℤ =>
      if (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 then epsteinModeX N b p.1 p.2 s z₀ else 0) := by
    have hβ : 0 < π * y₀ / (4 * (N : ℝ)) := by positivity
    refine Summable.of_norm_bounded ((summable_poly_exp_neg_prod hβ 2).mul_left CX) fun p => ?_
    by_cases hp : (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0
    · rw [if_pos hp]
      have h := norm_epsteinModeX_le hN b hp.2.1 hp.2.2 hy₀ hs0 hs1
        (hball_im z₀ (Metric.mem_ball_self hr₀)).1 (hball_im z₀ (Metric.mem_ball_self hr₀)).2
      dsimp only [CX]; linarith
    · rw [if_neg hp, norm_zero]
      have hint_nn : 0 ≤ ∫ u : ℝ, Real.exp (-|u|) := integral_nonneg fun _ => (Real.exp_pos _).le
      dsimp only [CX]; positivity
  have hsumY : Summable (fun p : ℤ × ℤ =>
      if (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 then epsteinModeY N b p.1 p.2 s z₀ else 0) := by
    have hβ : 0 < π * y₀ / (4 * (N : ℝ)) := by positivity
    refine Summable.of_norm_bounded ((summable_poly_exp_neg_prod hβ 2).mul_left CY) fun p => ?_
    by_cases hp : (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0
    · rw [if_pos hp]
      have h := norm_epsteinModeY_le hN b hp.2.1 hp.2.2 hy₀ hs0 hs1
        (hball_im z₀ (Metric.mem_ball_self hr₀)).1 (hball_im z₀ (Metric.mem_ball_self hr₀)).2
      dsimp only [CY]; linarith
    · rw [if_neg hp, norm_zero]
      have hint_nn : 0 ≤ ∫ u : ℝ, Real.exp (-|u|) := integral_nonneg fun _ => (Real.exp_pos _).le
      dsimp only [CY]; positivity
  have hF'_eq : (∑' p : ℤ × ℤ, F' p z₀) =
      Complex.reCLM.smulRight (epsteinKX N a b s z₀) +
      Complex.imCLM.smulRight (epsteinKY N a b s z₀) := by
    have hsplit : (fun p : ℤ × ℤ => F' p z₀) = fun p : ℤ × ℤ =>
        Complex.reCLM.smulRight
          (if (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 then epsteinModeX N b p.1 p.2 s z₀ else 0) +
        Complex.imCLM.smulRight
          (if (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 then epsteinModeY N b p.1 p.2 s z₀ else 0) := by
      ext p
      dsimp only [F']
      by_cases hp : (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0
      · rw [if_pos hp, if_pos hp, if_pos hp]
      · rw [if_neg hp, if_neg hp, if_neg hp]; simp
    rw [hsplit]
    have h1 : Summable (fun p : ℤ × ℤ => Complex.reCLM.smulRight
        (if (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 then epsteinModeX N b p.1 p.2 s z₀ else 0)) :=
      (ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.reCLM).summable hsumX
    have h2 : Summable (fun p : ℤ × ℤ => Complex.imCLM.smulRight
        (if (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 then epsteinModeY N b p.1 p.2 s z₀ else 0)) :=
      (ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.imCLM).summable hsumY
    rw [h1.tsum_add h2]
    have hXmap := (ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.reCLM).map_tsum hsumX
    have hYmap := (ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.imCLM).map_tsum hsumY
    change ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.reCLM) (epsteinKX N a b s z₀)) =
        ∑' p : ℤ × ℤ, Complex.reCLM.smulRight
          (if (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 then epsteinModeX N b p.1 p.2 s z₀ else 0) at hXmap
    change ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.imCLM) (epsteinKY N a b s z₀)) =
        ∑' p : ℤ × ℤ, Complex.imCLM.smulRight
          (if (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 then epsteinModeY N b p.1 p.2 s z₀ else 0) at hYmap
    rw [← hXmap, ← hYmap]
    rfl
  rw [hF'_eq] at htsum
  exact htsum

/-- Real Fréchet derivative of `z ↦ epsteinLambda N a b z (s : ℂ)` on `{z | 0 < z.im}`. -/
private lemma hasFDerivAt_epsteinLambda_real {N : ℕ} (hN : 1 ≤ N) (a b : ZMod N) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {z₀ : ℂ} (hz₀ : 0 < z₀.im) :
    HasFDerivAt (fun z : ℂ => epsteinLambda N a b z (s : ℂ))
      (Complex.reCLM.smulRight (epsteinLambdaX N a b s z₀) +
        Complex.imCLM.smulRight (epsteinLambdaY N a b s z₀)) z₀ := by
  have hK := hasFDerivAt_epsteinK_real hN a b hs0 hs1 hz₀
  have hpow1 : HasFDerivAt (fun z : ℂ => epsteinC1 N a b (s : ℂ) * ((z.im : ℂ) ^ (s : ℂ)))
      (Complex.imCLM.smulRight (epsteinC1 N a b (s : ℂ) * (((s * z₀.im ^ (s - 1) : ℝ) : ℂ)))) z₀ := by
    have hEq : (fun z : ℂ => ((z.im : ℂ) ^ (s : ℂ))) =ᶠ[𝓝 z₀]
        (fun z : ℂ => ((z.im ^ s : ℝ) : ℂ)) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz₀] with z hz
      exact (Complex.ofReal_cpow hz.le s).symm
    have hd_r : HasDerivAt (fun y : ℝ => y ^ s) (s * z₀.im ^ (s - 1)) z₀.im :=
      Real.hasDerivAt_rpow_const (Or.inl hz₀.ne')
    have hd_c : HasFDerivAt (fun z : ℂ => ((z.im ^ s : ℝ) : ℂ))
        (Complex.imCLM.smulRight (((s * z₀.im ^ (s - 1) : ℝ) : ℂ))) z₀ := by
      have hcomp := hd_r.ofReal_comp.hasFDerivAt.comp z₀ Complex.imCLM.hasFDerivAt
      refine hcomp.congr_fderiv ?_
      ext v; simp [ContinuousLinearMap.smulRight_apply, Complex.real_smul]
    have hd_c' := hd_c.congr_of_eventuallyEq hEq
    have hmul := hd_c'.const_mul (epsteinC1 N a b (s : ℂ))
    refine hmul.congr_fderiv ?_
    ext v; simp [ContinuousLinearMap.smulRight_apply, Complex.real_smul]; ring
  have hpow2 : HasFDerivAt (fun z : ℂ => epsteinC2 N a (s : ℂ) * ((z.im : ℂ) ^ (1 - (s : ℂ))))
      (Complex.imCLM.smulRight (epsteinC2 N a (s : ℂ) * ((((1 - s) * z₀.im ^ (-s) : ℝ) : ℂ)))) z₀ := by
    have hEq : (fun z : ℂ => ((z.im : ℂ) ^ (1 - (s : ℂ)))) =ᶠ[𝓝 z₀]
        (fun z : ℂ => ((z.im ^ (1 - s) : ℝ) : ℂ)) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz₀] with z hz
      have h1s : (1 : ℂ) - (s : ℂ) = ((1 - s : ℝ) : ℂ) := by push_cast; ring
      rw [h1s]
      exact (Complex.ofReal_cpow hz.le (1 - s)).symm
    have hd_r : HasDerivAt (fun y : ℝ => y ^ (1 - s)) ((1 - s) * z₀.im ^ (-s)) z₀.im := by
      have h := Real.hasDerivAt_rpow_const (p := 1 - s) (Or.inl hz₀.ne')
      simpa [sub_sub_cancel_left] using h
    have hd_c : HasFDerivAt (fun z : ℂ => ((z.im ^ (1 - s) : ℝ) : ℂ))
        (Complex.imCLM.smulRight ((((1 - s) * z₀.im ^ (-s) : ℝ) : ℂ))) z₀ := by
      have hcomp := hd_r.ofReal_comp.hasFDerivAt.comp z₀ Complex.imCLM.hasFDerivAt
      refine hcomp.congr_fderiv ?_
      ext v; simp [ContinuousLinearMap.smulRight_apply, Complex.real_smul]
    have hd_c' := hd_c.congr_of_eventuallyEq hEq
    have hmul := hd_c'.const_mul (epsteinC2 N a (s : ℂ))
    refine hmul.congr_fderiv ?_
    ext v; simp [ContinuousLinearMap.smulRight_apply, Complex.real_smul]; ring
  have hsum := (hpow1.add hpow2).add hK
  refine hsum.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.smulRight_apply,
    epsteinLambdaX, epsteinLambdaY, Complex.real_smul]
  ring

/-- `x`-partial derivative of `epsteinLambda` at real `s`. -/
private lemma hasDerivAt_epsteinLambda_x {N : ℕ} (hN : 1 ≤ N) (a b : ZMod N) {s x y : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => epsteinLambda N a b ((t : ℂ) + (y : ℂ) * I) (s : ℂ))
      (epsteinLambdaX N a b s ((x : ℂ) + (y : ℂ) * I)) x := by
  have hz : 0 < ((x : ℂ) + (y : ℂ) * I).im := by simp [hy]
  have hf := hasFDerivAt_epsteinLambda_real hN a b hs0 hs1 hz
  have hline : HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * I) (1 : ℂ) x := by
    simpa using (hasDerivAt_id x).ofReal_comp.add_const ((y : ℂ) * I)
  refine (hf.comp_hasDerivAt x hline).congr_deriv ?_
  simp [ContinuousLinearMap.smulRight_apply]

/-- `y`-partial derivative of `epsteinLambda` at real `s`. -/
private lemma hasDerivAt_epsteinLambda_y {N : ℕ} (hN : 1 ≤ N) (a b : ZMod N) {s x y : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => epsteinLambda N a b ((x : ℂ) + (t : ℂ) * I) (s : ℂ))
      (epsteinLambdaY N a b s ((x : ℂ) + (y : ℂ) * I)) y := by
  have hz : 0 < ((x : ℂ) + (y : ℂ) * I).im := by simp [hy]
  have hf := hasFDerivAt_epsteinLambda_real hN a b hs0 hs1 hz
  have hline : HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * I) I y := by
    simpa using ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (x : ℂ)
  refine (hf.comp_hasDerivAt y hline).congr_deriv ?_
  simp [ContinuousLinearMap.smulRight_apply]

/-- Second `x`-partial derivative `∂_x (epsteinLambdaX) = epsteinLambdaXX`. -/
private lemma hasDerivAt_epsteinLambdaX_x {N : ℕ} (hN : 1 ≤ N) (a b : ZMod N) {s x y : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => epsteinLambdaX N a b s ((t : ℂ) + (y : ℂ) * I))
      (epsteinLambdaXX N a b s ((x : ℂ) + (y : ℂ) * I)) x := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  let CXX : ℝ := (2 * π) ^ 2 * (Real.sqrt y / (N : ℝ)) *
    Real.exp ((2 : ℝ) ^ 2 / (2 * (π * y / (2 * (N : ℝ) ^ 2)))) * (∫ u : ℝ, Real.exp (-|u|))
  let u : ℤ × ℤ → ℝ := fun p =>
    CXX * (1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ 4 *
      Real.exp (-(π * y / (4 * (N : ℝ))) * (|(p.1 : ℝ)| + |(p.2 : ℝ)|))
  have hu : Summable u := by
    have hβ : 0 < π * y / (4 * (N : ℝ)) := by positivity
    simpa [u, mul_assoc] using (summable_poly_exp_neg_prod hβ 4).mul_left CXX
  let g : ℤ × ℤ → ℝ → ℂ := fun p t =>
    if (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 then
      epsteinModeX N b p.1 p.2 s ((t : ℂ) + (y : ℂ) * I) else 0
  let g' : ℤ × ℤ → ℝ → ℂ := fun p t =>
    if (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 then
      epsteinModeXX N b p.1 p.2 s ((t : ℂ) + (y : ℂ) * I) else 0
  have hg_d : ∀ p t, t ∈ Set.Ioo (x - 1) (x + 1) → HasDerivAt (g p) (g' p t) t := by
    intro p t _
    dsimp only [g, g']
    by_cases hp : (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0
    · simp only [if_pos hp]
      have hre : ∀ u : ℝ, ((u : ℂ) + (y : ℂ) * I).re = u := fun u => by simp
      have him : ∀ u : ℝ, ((u : ℂ) + (y : ℂ) * I).im = y := fun u => by simp
      unfold epsteinModeX epsteinModeXX
      simp_rw [hre, him]
      have hd := ((hasDerivAt_phaseFactor N b p.1 p.2 t).const_mul
        (-2 * π * I * (p.2 : ℂ) * (p.1 : ℂ) / (N : ℂ))).mul_const
        ((besselFactor N p.1 p.2 s y : ℝ) : ℂ)
      refine hd.congr_deriv ?_
      have hsq : (-2 * π * I * (p.2 : ℂ) * (p.1 : ℂ) / (N : ℂ)) *
          (-2 * π * I * (p.2 : ℂ) * (p.1 : ℂ) / (N : ℂ)) =
          ((-((2 * π * (p.2 : ℝ) * (p.1 : ℝ) / (N : ℝ)) ^ 2) : ℝ) : ℂ) := by
        push_cast
        have hI : I * I = -1 := Complex.I_mul_I
        linear_combination (4 * (π : ℂ) ^ 2 * (p.2 : ℂ) ^ 2 * (p.1 : ℂ) ^ 2 / (N : ℂ) ^ 2) * hI
      rw [← hsq]; ring
    · simp only [if_neg hp]
      exact hasDerivAt_const t 0
  have hg'_bd : ∀ p t, t ∈ Set.Ioo (x - 1) (x + 1) → ‖g' p t‖ ≤ u p := by
    intro p t _
    dsimp only [g', u]
    by_cases hp : (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0
    · rw [if_pos hp]
      have h := norm_epsteinModeXX_le hN b hp.2.1 hp.2.2 hy hs0 hs1
        (y₁ := y) (z := (t : ℂ) + (y : ℂ) * I) (by simp) (by simp)
      dsimp only [CXX]; linarith
    · rw [if_neg hp, norm_zero]
      have hint_nn : 0 ≤ ∫ u : ℝ, Real.exp (-|u|) := integral_nonneg fun _ => (Real.exp_pos _).le
      dsimp only [CXX]; positivity
  have hg0 : Summable (fun p => g p x) := by
    let CX : ℝ := (2 * π) * (Real.sqrt y / (N : ℝ)) *
      Real.exp ((2 : ℝ) ^ 2 / (2 * (π * y / (2 * (N : ℝ) ^ 2)))) * (∫ u : ℝ, Real.exp (-|u|))
    have hβ : 0 < π * y / (4 * (N : ℝ)) := by positivity
    refine Summable.of_norm_bounded ((summable_poly_exp_neg_prod hβ 2).mul_left CX) fun p => ?_
    dsimp only [g]
    by_cases hp : (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0
    · rw [if_pos hp]
      have h := norm_epsteinModeX_le hN b hp.2.1 hp.2.2 hy hs0 hs1
        (y₁ := y) (z := (x : ℂ) + (y : ℂ) * I) (by simp) (by simp)
      dsimp only [CX]; linarith
    · rw [if_neg hp, norm_zero]
      have hint_nn : 0 ≤ ∫ u : ℝ, Real.exp (-|u|) := integral_nonneg fun _ => (Real.exp_pos _).le
      dsimp only [CX]; positivity
  have hxmem : x ∈ Set.Ioo (x - 1) (x + 1) := ⟨by linarith, by linarith⟩
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg_d hg'_bd hxmem hg0 hxmem

/-- Second `y`-partial derivative `∂_y (epsteinLambdaY) = epsteinLambdaYY`. -/
private lemma hasDerivAt_epsteinLambdaY_y {N : ℕ} (hN : 1 ≤ N) (a b : ZMod N) {s x y : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => epsteinLambdaY N a b s ((x : ℂ) + (t : ℂ) * I))
      (epsteinLambdaYY N a b s ((x : ℂ) + (y : ℂ) * I)) y := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  let y₀ : ℝ := y / 2
  let y₁ : ℝ := 3 * y / 2
  have hy₀ : 0 < y₀ := half_pos hy
  let CYY : ℝ := ((2 * π) ^ 2 + 1 / y₀ ^ 2) * (Real.sqrt y₁ / (N : ℝ)) *
    Real.exp ((2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) * (∫ u : ℝ, Real.exp (-|u|))
  let u : ℤ × ℤ → ℝ := fun p =>
    CYY * (1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ 4 *
      Real.exp (-(π * y₀ / (4 * (N : ℝ))) * (|(p.1 : ℝ)| + |(p.2 : ℝ)|))
  have hu : Summable u := by
    have hβ : 0 < π * y₀ / (4 * (N : ℝ)) := by positivity
    simpa [u, mul_assoc] using (summable_poly_exp_neg_prod hβ 4).mul_left CYY
  let g : ℤ × ℤ → ℝ → ℂ := fun p t =>
    if (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 then
      epsteinModeY N b p.1 p.2 s ((x : ℂ) + (t : ℂ) * I) else 0
  let g' : ℤ × ℤ → ℝ → ℂ := fun p t =>
    if (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 then
      epsteinModeYY N b p.1 p.2 s ((x : ℂ) + (t : ℂ) * I) else 0
  have hg_d : ∀ p t, t ∈ Set.Ioo y₀ y₁ → HasDerivAt (g p) (g' p t) t := by
    intro p t ht
    have htpos : 0 < t := lt_trans hy₀ ht.1
    dsimp only [g, g']
    by_cases hp : (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0
    · simp only [if_pos hp]
      have hre : ∀ u : ℝ, ((x : ℂ) + (u : ℂ) * I).re = x := fun u => by simp
      have him : ∀ u : ℝ, ((x : ℂ) + (u : ℂ) * I).im = u := fun u => by simp
      unfold epsteinModeY epsteinModeYY
      simp_rw [hre, him]
      have hbd := hasDerivAt_besselFactorDeriv hN hp.2.1 hp.2.2 hs0 hs1 htpos
      exact hbd.ofReal_comp.const_mul (phaseFactor N b p.1 p.2 x)
    · simp only [if_neg hp]
      exact hasDerivAt_const t 0
  have hg'_bd : ∀ p t, t ∈ Set.Ioo y₀ y₁ → ‖g' p t‖ ≤ u p := by
    intro p t ht
    dsimp only [g', u]
    by_cases hp : (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0
    · rw [if_pos hp]
      have h := norm_epsteinModeYY_le hN b hp.2.1 hp.2.2 hy₀ hs0 hs1
        (y₁ := y₁) (z := (x : ℂ) + (t : ℂ) * I) (by simp [ht.1.le]) (by simp [ht.2.le])
      dsimp only [CYY]; linarith
    · rw [if_neg hp, norm_zero]
      have hint_nn : 0 ≤ ∫ u : ℝ, Real.exp (-|u|) := integral_nonneg fun _ => (Real.exp_pos _).le
      dsimp only [CYY]; positivity
  have hg0 : Summable (fun p => g p y) := by
    let CY : ℝ := (1 / (N : ℝ)) * (1 / (2 * Real.sqrt y₀) + Real.sqrt y₁ * π) *
      Real.exp ((3 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) * (∫ u : ℝ, Real.exp (-|u|))
    have hβ : 0 < π * y₀ / (4 * (N : ℝ)) := by positivity
    refine Summable.of_norm_bounded ((summable_poly_exp_neg_prod hβ 2).mul_left CY) fun p => ?_
    dsimp only [g]
    by_cases hp : (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0
    · rw [if_pos hp]
      have h := norm_epsteinModeY_le hN b hp.2.1 hp.2.2 hy₀ hs0 hs1
        (y₁ := y₁) (z := (x : ℂ) + (y : ℂ) * I)
        (by simp; dsimp only [y₀]; linarith) (by simp; dsimp only [y₁]; linarith)
      dsimp only [CY]; linarith
    · rw [if_neg hp, norm_zero]
      have hint_nn : 0 ≤ ∫ u : ℝ, Real.exp (-|u|) := integral_nonneg fun _ => (Real.exp_pos _).le
      dsimp only [CY]; positivity
  have hymem : y ∈ Set.Ioo y₀ y₁ := ⟨by dsimp only [y₀]; linarith, by dsimp only [y₁]; linarith⟩
  have hKY := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg_d hg'_bd hymem hg0 hymem
  have h1 : HasDerivAt (fun t : ℝ => epsteinC1 N a b (s : ℂ) * (((s * t ^ (s - 1) : ℝ) : ℂ)))
      (epsteinC1 N a b (s : ℂ) * (((s * (s - 1) * y ^ (s - 2) : ℝ) : ℂ))) y := by
    have hd : HasDerivAt (fun t : ℝ => s * t ^ (s - 1)) (s * (s - 1) * y ^ (s - 2)) y := by
      have h := (Real.hasDerivAt_rpow_const (p := s - 1) (Or.inl hy.ne')).const_mul s
      have hexp : s - 1 - 1 = s - 2 := by ring
      rw [hexp, ← mul_assoc] at h
      exact h
    exact hd.ofReal_comp.const_mul (epsteinC1 N a b (s : ℂ))
  have h2 : HasDerivAt (fun t : ℝ => epsteinC2 N a (s : ℂ) * ((((1 - s) * t ^ (-s) : ℝ) : ℂ)))
      (epsteinC2 N a (s : ℂ) * ((((1 - s) * (-s) * y ^ (-s - 1) : ℝ) : ℂ))) y := by
    have hd : HasDerivAt (fun t : ℝ => (1 - s) * t ^ (-s)) ((1 - s) * (-s) * y ^ (-s - 1)) y := by
      have h := (Real.hasDerivAt_rpow_const (p := -s) (Or.inl hy.ne')).const_mul (1 - s)
      rw [← mul_assoc] at h
      exact h
    exact hd.ofReal_comp.const_mul (epsteinC2 N a (s : ℂ))
  have hsum := (h1.add h2).add hKY
  have hfun : (fun t : ℝ => epsteinLambdaY N a b s ((x : ℂ) + (t : ℂ) * I)) =
      ((fun t : ℝ => epsteinC1 N a b (s : ℂ) * (((s * t ^ (s - 1) : ℝ) : ℂ))) +
        fun t : ℝ => epsteinC2 N a (s : ℂ) * ((((1 - s) * t ^ (-s) : ℝ) : ℂ))) +
      fun t : ℝ => ∑' n : ℤ × ℤ, g n t := by
    ext t
    simp only [Pi.add_apply, epsteinLambdaY, epsteinKY, g, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.I_im, mul_one, Complex.ofReal_re, Complex.I_re, mul_zero,
      add_zero, zero_add]
  have hder : epsteinLambdaYY N a b s ((x : ℂ) + (y : ℂ) * I) =
      epsteinC1 N a b (s : ℂ) * (((s * (s - 1) * y ^ (s - 2) : ℝ) : ℂ)) +
      epsteinC2 N a (s : ℂ) * ((((1 - s) * (-s) * y ^ (-s - 1) : ℝ) : ℂ)) +
      ∑' n : ℤ × ℤ, g' n y := by
    simp only [epsteinLambdaYY, epsteinKYY, g', Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.I_im, mul_one, Complex.ofReal_re, Complex.I_re, mul_zero,
      add_zero, zero_add]
  rw [hfun, hder]
  exact hsum

/-- Continuity of `epsteinLambda` and its first/second partials on `{z : ℂ | 0 < z.im}`. -/
private lemma continuousAt_epsteinLambda_partials {N : ℕ} (hN : 1 ≤ N) (a b : ZMod N) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {z₀ : ℂ} (hz₀ : 0 < z₀.im) :
    ContinuousAt (fun z : ℂ => epsteinLambda N a b z (s : ℂ)) z₀ ∧
    ContinuousAt (epsteinLambdaX N a b s) z₀ ∧
    ContinuousAt (epsteinLambdaY N a b s) z₀ ∧
    ContinuousAt (epsteinLambdaXX N a b s) z₀ ∧
    ContinuousAt (epsteinLambdaYY N a b s) z₀ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hc0 : ContinuousAt (fun z : ℂ => epsteinLambda N a b z (s : ℂ)) z₀ :=
    (hasFDerivAt_epsteinLambda_real hN a b hs0 hs1 hz₀).continuousAt
  let r₀ : ℝ := z₀.im / 2
  have hr₀ : 0 < r₀ := half_pos hz₀
  let y₀ : ℝ := z₀.im / 2
  let y₁ : ℝ := 3 * z₀.im / 2
  have hy₀ : 0 < y₀ := half_pos hz₀
  have hball_im : ∀ z ∈ Metric.ball z₀ r₀, y₀ ≤ z.im ∧ z.im ≤ y₁ := by
    intro z hz
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    have hdiff : |z.im - z₀.im| ≤ r₀ := by
      have h1 : |z.im - z₀.im| = |(z - z₀).im| := by simp
      rw [h1]
      exact (Complex.abs_im_le_norm (z - z₀)).trans hz.le
    rw [abs_le] at hdiff
    dsimp only [y₀, y₁, r₀] at hdiff ⊢
    constructor <;> linarith
  have hβ : 0 < π * y₀ / (4 * (N : ℝ)) := by positivity
  have hbf_cont : ∀ c r : ℤ, c ≠ 0 → r ≠ 0 → ContinuousOn (besselFactor N c r s) {y : ℝ | 0 < y} :=
    fun c r hc hr y hy => (hasDerivAt_besselFactor hN hc hr hs0 hs1 hy).continuousAt.continuousWithinAt
  have hbfd_cont : ∀ c r : ℤ, c ≠ 0 → r ≠ 0 → ContinuousOn (besselFactorDeriv N c r s) {y : ℝ | 0 < y} :=
    fun c r hc hr y hy => (hasDerivAt_besselFactorDeriv hN hc hr hs0 hs1 hy).continuousAt.continuousWithinAt
  have hbfd2_cont : ∀ c r : ℤ, c ≠ 0 → r ≠ 0 → ContinuousOn (besselFactorDeriv2 N c r s) {y : ℝ | 0 < y} := by
    intro c r hc hr y hy
    have hEq : besselFactorDeriv2 N c r s =ᶠ[𝓝 y]
        fun t : ℝ => ((2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ)) ^ 2 - s * (1 - s) / t ^ 2) *
          besselFactor N c r s t := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
      have hode := besselFactor_ode hN hc hr hs0 hs1 ht
      have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht.ne'
      apply mul_left_cancel₀ ht2
      have h1 : t ^ 2 * (((2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ)) ^ 2 - s * (1 - s) / t ^ 2) *
          besselFactor N c r s t) =
          t ^ 2 * (2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ)) ^ 2 * besselFactor N c r s t -
          s * (1 - s) * besselFactor N c r s t := by
        have h0 : t ^ 2 * ((2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ)) ^ 2 - s * (1 - s) / t ^ 2) =
            t ^ 2 * (2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ)) ^ 2 - s * (1 - s) := by
          rw [mul_sub, mul_div_cancel₀ _ ht2]
        rw [← mul_assoc, h0]; ring
      rw [h1]; linarith
    have hcc : ContinuousAt (fun t : ℝ => ((2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ)) ^ 2 - s * (1 - s) / t ^ 2) *
        besselFactor N c r s t) y := by
      have h1 : ContinuousAt (fun t : ℝ => (2 * π * (r : ℝ) * (c : ℝ) / (N : ℝ)) ^ 2 - s * (1 - s) / t ^ 2) y :=
        continuousAt_const.sub (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hy.ne'))
      exact h1.mul (hasDerivAt_besselFactor hN hc hr hs0 hs1 hy).continuousAt
    exact (hcc.congr hEq.symm).continuousWithinAt
  have hphase_cont : ∀ c r : ℤ, Continuous (fun z : ℂ => phaseFactor N b c r z.re) := by
    intro c r; unfold phaseFactor; fun_prop
  have hcont_tsum : ∀ (T : ℤ × ℤ → ℂ → ℂ) (M : ℤ × ℤ → ℝ),
      Summable M →
      (∀ p z, z ∈ Metric.ball z₀ r₀ → ‖T p z‖ ≤ M p) →
      (∀ p, ContinuousOn (T p) (Metric.ball z₀ r₀)) →
      ContinuousAt (fun z : ℂ => ∑' p : ℤ × ℤ, T p z) z₀ := by
    intro T M hM hbd hTc
    have hunif := tendstoUniformlyOn_tsum hM hbd
    have hcon : ContinuousOn (fun z : ℂ => ∑' p : ℤ × ℤ, T p z) (Metric.ball z₀ r₀) :=
      hunif.continuousOn ((Filter.Eventually.of_forall fun S =>
        continuousOn_finsetSum S fun p _ => hTc p).frequently)
    exact hcon.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))
  have hcX : ContinuousAt (epsteinLambdaX N a b s) z₀ := by
    let CX : ℝ := (2 * π) * (Real.sqrt y₁ / (N : ℝ)) *
      Real.exp ((2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) * (∫ u : ℝ, Real.exp (-|u|))
    refine hcont_tsum _ (fun p => CX * (1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ 2 *
        Real.exp (-(π * y₀ / (4 * (N : ℝ))) * (|(p.1 : ℝ)| + |(p.2 : ℝ)|)))
      (by simpa [mul_assoc] using (summable_poly_exp_neg_prod hβ 2).mul_left CX)
      (fun p z hz => ?_) (fun p => ?_)
    · by_cases hp : (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0
      · rw [if_pos hp]
        exact norm_epsteinModeX_le hN b hp.2.1 hp.2.2 hy₀ hs0 hs1 (hball_im z hz).1 (hball_im z hz).2
      · rw [if_neg hp, norm_zero]
        have hint_nn : 0 ≤ ∫ u : ℝ, Real.exp (-|u|) := integral_nonneg fun _ => (Real.exp_pos _).le
        dsimp only [CX]; positivity
    · by_cases hp : (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0
      · simp only [if_pos hp, epsteinModeX]
        refine (continuousOn_const.mul (hphase_cont p.1 p.2).continuousOn).mul ?_
        exact Complex.continuous_ofReal.comp_continuousOn
          ((hbf_cont p.1 p.2 hp.2.1 hp.2.2).comp Complex.continuous_im.continuousOn
            fun z hz => lt_of_lt_of_le hy₀ (hball_im z hz).1)
      · simp only [if_neg hp]; exact continuousOn_const
  have hcKY : ContinuousAt (epsteinKY N a b s) z₀ := by
    let CY : ℝ := (1 / (N : ℝ)) * (1 / (2 * Real.sqrt y₀) + Real.sqrt y₁ * π) *
      Real.exp ((3 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) * (∫ u : ℝ, Real.exp (-|u|))
    refine hcont_tsum _ (fun p => CY * (1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ 2 *
        Real.exp (-(π * y₀ / (4 * (N : ℝ))) * (|(p.1 : ℝ)| + |(p.2 : ℝ)|)))
      (by simpa [mul_assoc] using (summable_poly_exp_neg_prod hβ 2).mul_left CY)
      (fun p z hz => ?_) (fun p => ?_)
    · by_cases hp : (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0
      · rw [if_pos hp]
        exact norm_epsteinModeY_le hN b hp.2.1 hp.2.2 hy₀ hs0 hs1 (hball_im z hz).1 (hball_im z hz).2
      · rw [if_neg hp, norm_zero]
        have hint_nn : 0 ≤ ∫ u : ℝ, Real.exp (-|u|) := integral_nonneg fun _ => (Real.exp_pos _).le
        dsimp only [CY]; positivity
    · by_cases hp : (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0
      · simp only [if_pos hp, epsteinModeY]
        refine (hphase_cont p.1 p.2).continuousOn.mul ?_
        exact Complex.continuous_ofReal.comp_continuousOn
          ((hbfd_cont p.1 p.2 hp.2.1 hp.2.2).comp Complex.continuous_im.continuousOn
            fun z hz => lt_of_lt_of_le hy₀ (hball_im z hz).1)
      · simp only [if_neg hp]; exact continuousOn_const
  have hcY : ContinuousAt (epsteinLambdaY N a b s) z₀ := by
    unfold epsteinLambdaY
    have h1 : ContinuousAt (fun z : ℂ => epsteinC1 N a b (s : ℂ) * (((s * z.im ^ (s - 1) : ℝ) : ℂ))) z₀ :=
      continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.mul ((Real.continuousAt_rpow_const z₀.im (s - 1) (Or.inl hz₀.ne')).comp
          Complex.continuous_im.continuousAt)))
    have h2 : ContinuousAt (fun z : ℂ => epsteinC2 N a (s : ℂ) * ((((1 - s) * z.im ^ (-s) : ℝ) : ℂ))) z₀ :=
      continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.mul ((Real.continuousAt_rpow_const z₀.im (-s) (Or.inl hz₀.ne')).comp
          Complex.continuous_im.continuousAt)))
    exact (h1.add h2).add hcKY
  have hcXX : ContinuousAt (epsteinLambdaXX N a b s) z₀ := by
    let CXX : ℝ := (2 * π) ^ 2 * (Real.sqrt y₁ / (N : ℝ)) *
      Real.exp ((2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) * (∫ u : ℝ, Real.exp (-|u|))
    refine hcont_tsum _ (fun p => CXX * (1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ 4 *
        Real.exp (-(π * y₀ / (4 * (N : ℝ))) * (|(p.1 : ℝ)| + |(p.2 : ℝ)|)))
      (by simpa [mul_assoc] using (summable_poly_exp_neg_prod hβ 4).mul_left CXX)
      (fun p z hz => ?_) (fun p => ?_)
    · by_cases hp : (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0
      · rw [if_pos hp]
        exact norm_epsteinModeXX_le hN b hp.2.1 hp.2.2 hy₀ hs0 hs1 (hball_im z hz).1 (hball_im z hz).2
      · rw [if_neg hp, norm_zero]
        have hint_nn : 0 ≤ ∫ u : ℝ, Real.exp (-|u|) := integral_nonneg fun _ => (Real.exp_pos _).le
        dsimp only [CXX]; positivity
    · by_cases hp : (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0
      · simp only [if_pos hp, epsteinModeXX]
        refine (continuousOn_const.mul (hphase_cont p.1 p.2).continuousOn).mul ?_
        exact Complex.continuous_ofReal.comp_continuousOn
          ((hbf_cont p.1 p.2 hp.2.1 hp.2.2).comp Complex.continuous_im.continuousOn
            fun z hz => lt_of_lt_of_le hy₀ (hball_im z hz).1)
      · simp only [if_neg hp]; exact continuousOn_const
  have hcKYY : ContinuousAt (epsteinKYY N a b s) z₀ := by
    let CYY : ℝ := ((2 * π) ^ 2 + 1 / y₀ ^ 2) * (Real.sqrt y₁ / (N : ℝ)) *
      Real.exp ((2 : ℝ) ^ 2 / (2 * (π * y₀ / (2 * (N : ℝ) ^ 2)))) * (∫ u : ℝ, Real.exp (-|u|))
    refine hcont_tsum _ (fun p => CYY * (1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ 4 *
        Real.exp (-(π * y₀ / (4 * (N : ℝ))) * (|(p.1 : ℝ)| + |(p.2 : ℝ)|)))
      (by simpa [mul_assoc] using (summable_poly_exp_neg_prod hβ 4).mul_left CYY)
      (fun p z hz => ?_) (fun p => ?_)
    · by_cases hp : (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0
      · rw [if_pos hp]
        exact norm_epsteinModeYY_le hN b hp.2.1 hp.2.2 hy₀ hs0 hs1 (hball_im z hz).1 (hball_im z hz).2
      · rw [if_neg hp, norm_zero]
        have hint_nn : 0 ≤ ∫ u : ℝ, Real.exp (-|u|) := integral_nonneg fun _ => (Real.exp_pos _).le
        dsimp only [CYY]; positivity
    · by_cases hp : (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0
      · simp only [if_pos hp, epsteinModeYY]
        refine (hphase_cont p.1 p.2).continuousOn.mul ?_
        exact Complex.continuous_ofReal.comp_continuousOn
          ((hbfd2_cont p.1 p.2 hp.2.1 hp.2.2).comp Complex.continuous_im.continuousOn
            fun z hz => lt_of_lt_of_le hy₀ (hball_im z hz).1)
      · simp only [if_neg hp]; exact continuousOn_const
  have hcYY : ContinuousAt (epsteinLambdaYY N a b s) z₀ := by
    unfold epsteinLambdaYY
    have h1 : ContinuousAt (fun z : ℂ => epsteinC1 N a b (s : ℂ) * (((s * (s - 1) * z.im ^ (s - 2) : ℝ) : ℂ))) z₀ :=
      continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.mul ((Real.continuousAt_rpow_const z₀.im (s - 2) (Or.inl hz₀.ne')).comp
          Complex.continuous_im.continuousAt)))
    have h2 : ContinuousAt (fun z : ℂ => epsteinC2 N a (s : ℂ) * ((((1 - s) * (-s) * z.im ^ (-s - 1) : ℝ) : ℂ))) z₀ :=
      continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.mul ((Real.continuousAt_rpow_const z₀.im (-s - 1) (Or.inl hz₀.ne')).comp
          Complex.continuous_im.continuousAt)))
    exact (h1.add h2).add hcKYY
  exact ⟨hc0, hcX, hcY, hcXX, hcYY⟩

/-- Eigenfunction PDE `-y² (Λ_{xx} + Λ_{yy}) = s (1 - s) Λ` for `epsteinLambda` at real `s ∈ [0, 1]`. -/
private lemma epsteinLambda_pde_real {N : ℕ} (hN : 1 ≤ N) (a b : ZMod N) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {z : ℂ} (hz : 0 < z.im) :
    -((z.im : ℂ) ^ 2) * (epsteinLambdaXX N a b s z + epsteinLambdaYY N a b s z) =
      ((s * (1 - s) : ℝ) : ℂ) * epsteinLambda N a b z (s : ℂ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hβ : 0 < π * z.im / (4 * (N : ℝ)) := by positivity
  have hsumXX : Summable (fun p : ℤ × ℤ =>
      if (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 then epsteinModeXX N b p.1 p.2 s z else 0) := by
    let CXX : ℝ := (2 * π) ^ 2 * (Real.sqrt z.im / (N : ℝ)) *
      Real.exp ((2 : ℝ) ^ 2 / (2 * (π * z.im / (2 * (N : ℝ) ^ 2)))) * (∫ u : ℝ, Real.exp (-|u|))
    refine Summable.of_norm_bounded ((summable_poly_exp_neg_prod hβ 4).mul_left CXX) fun p => ?_
    by_cases hp : (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0
    · rw [if_pos hp]
      have h := norm_epsteinModeXX_le hN b hp.2.1 hp.2.2 hz hs0 hs1 le_rfl le_rfl
      dsimp only [CXX]; linarith
    · rw [if_neg hp, norm_zero]
      have hint_nn : 0 ≤ ∫ u : ℝ, Real.exp (-|u|) := integral_nonneg fun _ => (Real.exp_pos _).le
      dsimp only [CXX]; positivity
  have hsumYY : Summable (fun p : ℤ × ℤ =>
      if (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 then epsteinModeYY N b p.1 p.2 s z else 0) := by
    let CYY : ℝ := ((2 * π) ^ 2 + 1 / z.im ^ 2) * (Real.sqrt z.im / (N : ℝ)) *
      Real.exp ((2 : ℝ) ^ 2 / (2 * (π * z.im / (2 * (N : ℝ) ^ 2)))) * (∫ u : ℝ, Real.exp (-|u|))
    refine Summable.of_norm_bounded ((summable_poly_exp_neg_prod hβ 4).mul_left CYY) fun p => ?_
    by_cases hp : (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0
    · rw [if_pos hp]
      have h := norm_epsteinModeYY_le hN b hp.2.1 hp.2.2 hz hs0 hs1 le_rfl le_rfl
      dsimp only [CYY]; linarith
    · rw [if_neg hp, norm_zero]
      have hint_nn : 0 ≤ ∫ u : ℝ, Real.exp (-|u|) := integral_nonneg fun _ => (Real.exp_pos _).le
      dsimp only [CYY]; positivity
  have hK_pde : -((z.im : ℂ) ^ 2) * (epsteinKXX N a b s z + epsteinKYY N a b s z) =
      ((s * (1 - s) : ℝ) : ℂ) * epsteinK N a b z (s : ℂ) := by
    unfold epsteinKXX epsteinKYY epsteinK
    rw [← hsumXX.tsum_add hsumYY, ← tsum_mul_left, ← tsum_mul_left]
    congr 1; ext p
    by_cases hp : (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0
    · rw [if_pos hp, if_pos hp, if_pos hp, epsteinMode_real_eq N b p.1 p.2 s z]
      have hode := besselFactor_ode hN hp.2.1 hp.2.2 hs0 hs1 hz
      have hodeC : ((-((z.im : ℝ) ^ 2) *
          (-((2 * π * (p.2 : ℝ) * (p.1 : ℝ) / (N : ℝ)) ^ 2) * besselFactor N p.1 p.2 s z.im +
            besselFactorDeriv2 N p.1 p.2 s z.im) : ℝ) : ℂ) =
          (((s * (1 - s) * besselFactor N p.1 p.2 s z.im : ℝ) : ℂ)) := by
        exact_mod_cast hode
      unfold epsteinModeXX epsteinModeYY
      push_cast at hodeC
      calc -((z.im : ℂ) ^ 2) *
            (((-((2 * π * (p.2 : ℝ) * (p.1 : ℝ) / (N : ℝ)) ^ 2) : ℝ) : ℂ) *
              phaseFactor N b p.1 p.2 z.re * ((besselFactor N p.1 p.2 s z.im : ℝ) : ℂ) +
              phaseFactor N b p.1 p.2 z.re * ((besselFactorDeriv2 N p.1 p.2 s z.im : ℝ) : ℂ))
          = phaseFactor N b p.1 p.2 z.re *
            (-((z.im : ℂ) ^ 2) *
              (-((2 * π * (p.2 : ℂ) * (p.1 : ℂ) / (N : ℂ)) ^ 2) * ((besselFactor N p.1 p.2 s z.im : ℝ) : ℂ) +
                ((besselFactorDeriv2 N p.1 p.2 s z.im : ℝ) : ℂ))) := by push_cast; ring
        _ = phaseFactor N b p.1 p.2 z.re *
            (((s : ℂ) * (1 - (s : ℂ))) * ((besselFactor N p.1 p.2 s z.im : ℝ) : ℂ)) := by
            rw [hodeC]
        _ = ((s * (1 - s) : ℝ) : ℂ) *
            (phaseFactor N b p.1 p.2 z.re * ((besselFactor N p.1 p.2 s z.im : ℝ) : ℂ)) := by
            push_cast; ring
    · rw [if_neg hp, if_neg hp, if_neg hp]; simp
  have hC1_pde : -((z.im : ℂ) ^ 2) * (((s * (s - 1) * z.im ^ (s - 2) : ℝ) : ℂ)) =
      ((s * (1 - s) : ℝ) : ℂ) * ((z.im : ℂ) ^ (s : ℂ)) := by
    rw [← Complex.ofReal_cpow hz.le s]
    have hpow : z.im ^ (2 : ℝ) * z.im ^ (s - 2) = z.im ^ s := by
      rw [← Real.rpow_add hz]; congr 1; ring
    have h2 : z.im ^ (2 : ℝ) = z.im ^ (2 : ℕ) := Real.rpow_two z.im
    rw [h2] at hpow
    have hreal : -(z.im ^ 2) * (s * (s - 1) * z.im ^ (s - 2)) = s * (1 - s) * z.im ^ s := by
      calc -(z.im ^ 2) * (s * (s - 1) * z.im ^ (s - 2))
          = s * (1 - s) * (z.im ^ 2 * z.im ^ (s - 2)) := by ring
        _ = s * (1 - s) * z.im ^ s := by rw [hpow]
    exact_mod_cast hreal
  have hC2_pde : -((z.im : ℂ) ^ 2) * ((((1 - s) * (-s) * z.im ^ (-s - 1) : ℝ) : ℂ)) =
      ((s * (1 - s) : ℝ) : ℂ) * ((z.im : ℂ) ^ (1 - (s : ℂ))) := by
    have h1s : (1 : ℂ) - (s : ℂ) = ((1 - s : ℝ) : ℂ) := by push_cast; ring
    rw [h1s, ← Complex.ofReal_cpow hz.le (1 - s)]
    have hpow : z.im ^ (2 : ℝ) * z.im ^ (-s - 1) = z.im ^ (1 - s) := by
      rw [← Real.rpow_add hz]; congr 1; ring
    have h2 : z.im ^ (2 : ℝ) = z.im ^ (2 : ℕ) := Real.rpow_two z.im
    rw [h2] at hpow
    have hreal : -(z.im ^ 2) * ((1 - s) * (-s) * z.im ^ (-s - 1)) = s * (1 - s) * z.im ^ (1 - s) := by
      calc -(z.im ^ 2) * ((1 - s) * (-s) * z.im ^ (-s - 1))
          = s * (1 - s) * (z.im ^ 2 * z.im ^ (-s - 1)) := by ring
        _ = s * (1 - s) * z.im ^ (1 - s) := by rw [hpow]
    exact_mod_cast hreal
  unfold epsteinLambda epsteinLambdaXX epsteinLambdaYY
  linear_combination epsteinC1 N a b (s : ℂ) * hC1_pde + epsteinC2 N a (s : ℂ) * hC2_pde + hK_pde

/-- Uniform exponential decay of `epsteinK` and `epsteinKY` as `y → ∞` (`y ≥ 1`). -/
private lemma epsteinK_decay {N : ℕ} (hN : 1 ≤ N) (a b : ZMod N) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∃ C > 0, ∀ (x y : ℝ), 1 ≤ y →
      ‖epsteinK N a b ((x : ℂ) + (y : ℂ) * I) (s : ℂ)‖ ≤ C * Real.exp (-π * y / (4 * (N : ℝ))) ∧
      ‖epsteinKY N a b s ((x : ℂ) + (y : ℂ) * I)‖ ≤ C * Real.exp (-π * y / (4 * (N : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hα : 0 < π / (4 * (N : ℝ)) := by positivity
  have hβ : 0 < π * 1 / (4 * (N : ℝ)) := by positivity
  have hS : Summable (fun p : ℤ × ℤ =>
      (1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ 2 *
        Real.exp (-(π * 1 / (4 * (N : ℝ))) * (|(p.1 : ℝ)| + |(p.2 : ℝ)|))) :=
    summable_poly_exp_neg_prod hβ 2
  let Sval : ℝ := ∑' p : ℤ × ℤ, (1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ 2 *
    Real.exp (-(π * 1 / (4 * (N : ℝ))) * (|(p.1 : ℝ)| + |(p.2 : ℝ)|))
  have hSval_nn : 0 ≤ Sval := tsum_nonneg fun _ => by positivity
  have hint_nn : 0 ≤ ∫ u : ℝ, Real.exp (-|u|) := integral_nonneg fun _ => (Real.exp_pos _).le
  let Cy : ℝ := 1 + 1 / (π / (4 * (N : ℝ)))
  have hsqrt_exp : ∀ y : ℝ, 1 ≤ y →
      Real.sqrt y * Real.exp (-π * y / (2 * (N : ℝ))) ≤ Cy * Real.exp (-π * y / (4 * (N : ℝ))) := by
    intro y hy
    have hsy : Real.sqrt y ≤ 1 + y := by
      have hsq : Real.sqrt y ≤ y := by
        calc Real.sqrt y ≤ Real.sqrt (y ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = y := Real.sqrt_sq (by linarith)
      linarith
    have hsplit : Real.exp (-π * y / (2 * (N : ℝ))) =
        Real.exp (-(π / (4 * (N : ℝ))) * y) * Real.exp (-π * y / (4 * (N : ℝ))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have hy1 := pow_mul_exp_neg_le hα (by linarith : 0 ≤ y) 1
    simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hy1
    have hy0 : Real.exp (-(π / (4 * (N : ℝ))) * y) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have hcomb : Real.sqrt y * Real.exp (-(π / (4 * (N : ℝ))) * y) ≤ Cy := by
      calc Real.sqrt y * Real.exp (-(π / (4 * (N : ℝ))) * y)
          ≤ (1 + y) * Real.exp (-(π / (4 * (N : ℝ))) * y) :=
            mul_le_mul_of_nonneg_right hsy (Real.exp_pos _).le
        _ = Real.exp (-(π / (4 * (N : ℝ))) * y) + y * Real.exp (-(π / (4 * (N : ℝ))) * y) := by ring
        _ ≤ 1 + 1 / (π / (4 * (N : ℝ))) := by linarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcomb (Real.exp_pos _).le
  let A0 : ℝ := (Cy / (N : ℝ)) *
    Real.exp ((2 : ℝ) ^ 2 / (2 * (π * 1 / (2 * (N : ℝ) ^ 2)))) * (∫ u : ℝ, Real.exp (-|u|))
  let A1 : ℝ := (1 / (N : ℝ)) * (1 / (2 * Real.sqrt 1) + Cy * π) *
    Real.exp ((3 : ℝ) ^ 2 / (2 * (π * 1 / (2 * (N : ℝ) ^ 2)))) * (∫ u : ℝ, Real.exp (-|u|))
  let C : ℝ := (A0 + A1) * Sval + 1
  have hCpos : 0 < C := by
    have hA0 : 0 ≤ A0 := by dsimp only [A0, Cy]; positivity
    have hA1 : 0 ≤ A1 := by dsimp only [A1, Cy]; positivity
    dsimp only [C]; positivity
  refine ⟨C, hCpos, fun x y hy => ⟨?_, ?_⟩⟩
  · have hsum_term : ∀ p : ℤ × ℤ,
        ‖if (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 then
          epsteinMode N b p.1 p.2 ((x : ℂ) + (y : ℂ) * I) (s : ℂ) else 0‖ ≤
        (A0 * Real.exp (-π * y / (4 * (N : ℝ)))) *
          ((1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ 2 *
            Real.exp (-(π * 1 / (4 * (N : ℝ))) * (|(p.1 : ℝ)| + |(p.2 : ℝ)|))) := by
      intro p
      by_cases hp : (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0
      · rw [if_pos hp, epsteinMode_real_eq_phaseFactor, norm_mul, norm_phaseFactor, one_mul,
          Complex.norm_real, Real.norm_eq_abs]
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
          Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add]
        have hbf := abs_besselFactor_le hN hp.2.1 hp.2.2 zero_lt_one hy hs0 hs1
        have hse := hsqrt_exp y hy
        have h1sq : (1 : ℝ) ≤ (1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ 2 := by
          have : (1 : ℝ) ≤ 1 + |(p.1 : ℝ)| + |(p.2 : ℝ)| := by linarith [abs_nonneg (p.1 : ℝ), abs_nonneg (p.2 : ℝ)]
          nlinarith
        have hpre : (Real.sqrt y / (N : ℝ)) *
            Real.exp ((2 : ℝ) ^ 2 / (2 * (π * 1 / (2 * (N : ℝ) ^ 2)))) *
            (∫ u : ℝ, Real.exp (-|u|)) * Real.exp (-π * y / (2 * (N : ℝ))) ≤
            A0 * Real.exp (-π * y / (4 * (N : ℝ))) := by
          have hm1 := mul_le_mul_of_nonneg_right hse
            (show 0 ≤ (1 / (N : ℝ)) * Real.exp ((2 : ℝ) ^ 2 / (2 * (π * 1 / (2 * (N : ℝ) ^ 2)))) *
              (∫ u : ℝ, Real.exp (-|u|)) by positivity)
          have hL : (Real.sqrt y / (N : ℝ)) *
              Real.exp ((2 : ℝ) ^ 2 / (2 * (π * 1 / (2 * (N : ℝ) ^ 2)))) *
              (∫ u : ℝ, Real.exp (-|u|)) * Real.exp (-π * y / (2 * (N : ℝ))) =
              Real.sqrt y * Real.exp (-π * y / (2 * (N : ℝ))) *
              ((1 / (N : ℝ)) * Real.exp ((2 : ℝ) ^ 2 / (2 * (π * 1 / (2 * (N : ℝ) ^ 2)))) *
                (∫ u : ℝ, Real.exp (-|u|))) := by ring
          have hR : A0 * Real.exp (-π * y / (4 * (N : ℝ))) =
              Cy * Real.exp (-π * y / (4 * (N : ℝ))) *
              ((1 / (N : ℝ)) * Real.exp ((2 : ℝ) ^ 2 / (2 * (π * 1 / (2 * (N : ℝ) ^ 2)))) *
                (∫ u : ℝ, Real.exp (-|u|))) := by dsimp only [A0]; ring
          rw [hL, hR]; exact hm1
        have hpre2 := mul_le_mul hpre h1sq zero_le_one (by dsimp only [A0, Cy]; positivity)
        have hpre3 := mul_le_mul_of_nonneg_right hpre2
          (Real.exp_pos (-(π * 1 / (4 * (N : ℝ))) * (|(p.1 : ℝ)| + |(p.2 : ℝ)|))).le
        simp only [mul_one] at hbf hpre3 ⊢
        linarith
      · rw [if_neg hp, norm_zero]
        have hA0 : 0 ≤ A0 := by dsimp only [A0, Cy]; positivity
        positivity
    have hnorm_le := norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      hsum_term (hS.mul_left _))
    have hle := Summable.tsum_le_tsum hsum_term
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hsum_term (hS.mul_left _))
      (hS.mul_left _)
    rw [tsum_mul_left] at hle
    have hA1 : 0 ≤ A1 := by dsimp only [A1, Cy]; positivity
    have hfin : A0 * Real.exp (-π * y / (4 * (N : ℝ))) * Sval ≤
        C * Real.exp (-π * y / (4 * (N : ℝ))) := by
      have h1 : A0 * Sval ≤ C := by dsimp only [C]; nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-π * y / (4 * (N : ℝ)))).le
      linarith
    exact hnorm_le.trans (hle.trans hfin)
  · have hsum_term : ∀ p : ℤ × ℤ,
        ‖if (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 then
          epsteinModeY N b p.1 p.2 s ((x : ℂ) + (y : ℂ) * I) else 0‖ ≤
        (A1 * Real.exp (-π * y / (4 * (N : ℝ)))) *
          ((1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ 2 *
            Real.exp (-(π * 1 / (4 * (N : ℝ))) * (|(p.1 : ℝ)| + |(p.2 : ℝ)|))) := by
      intro p
      by_cases hp : (p.1 : ZMod N) = a ∧ p.1 ≠ 0 ∧ p.2 ≠ 0
      · rw [if_pos hp]
        unfold epsteinModeY
        rw [norm_mul, norm_phaseFactor, one_mul, Complex.norm_real, Real.norm_eq_abs]
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
          Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add]
        have hbf := abs_besselFactorDeriv_le hN hp.2.1 hp.2.2 zero_lt_one hy hs0 hs1
        have hse := hsqrt_exp y hy
        have hexp_half : Real.exp (-π * y / (2 * (N : ℝ))) ≤ Real.exp (-π * y / (4 * (N : ℝ))) := by
          apply Real.exp_le_exp.mpr
          have hpos : 0 < π * y / (4 * (N : ℝ)) := by positivity
          have h1 : -π * y / (2 * (N : ℝ)) = -2 * (π * y / (4 * (N : ℝ))) := by ring
          have h2 : -π * y / (4 * (N : ℝ)) = -(π * y / (4 * (N : ℝ))) := by ring
          linarith
        have hpre : (1 / (2 * Real.sqrt 1) + Real.sqrt y * π) * Real.exp (-π * y / (2 * (N : ℝ))) ≤
            (1 / (2 * Real.sqrt 1) + Cy * π) * Real.exp (-π * y / (4 * (N : ℝ))) := by
          have h1 := mul_le_mul_of_nonneg_left hexp_half (by positivity : 0 ≤ 1 / (2 * Real.sqrt 1))
          have h2 := mul_le_mul_of_nonneg_right hse Real.pi_pos.le
          linarith
        have hpre2 := mul_le_mul_of_nonneg_right hpre
          (show 0 ≤ (1 / (N : ℝ)) * Real.exp ((3 : ℝ) ^ 2 / (2 * (π * 1 / (2 * (N : ℝ) ^ 2)))) *
            (∫ u : ℝ, Real.exp (-|u|)) * (1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ 2 *
            Real.exp (-(π * 1 / (4 * (N : ℝ))) * (|(p.1 : ℝ)| + |(p.2 : ℝ)|)) by positivity)
        dsimp only [A1] at hpre2 ⊢
        simp only [mul_one] at hbf hpre2 ⊢
        linarith
      · rw [if_neg hp, norm_zero]
        have hA1 : 0 ≤ A1 := by dsimp only [A1, Cy]; positivity
        positivity
    have hnorm_le := norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      hsum_term (hS.mul_left _))
    have hle := Summable.tsum_le_tsum hsum_term
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hsum_term (hS.mul_left _))
      (hS.mul_left _)
    rw [tsum_mul_left] at hle
    have hA0 : 0 ≤ A0 := by dsimp only [A0, Cy]; positivity
    have hfin : A1 * Real.exp (-π * y / (4 * (N : ℝ))) * Sval ≤
        C * Real.exp (-π * y / (4 * (N : ℝ))) := by
      have h1 : A1 * Sval ≤ C := by dsimp only [C]; nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-π * y / (4 * (N : ℝ)))).le
      linarith
    exact hnorm_le.trans (hle.trans hfin)


end CongruenceEpstein

/- ==========================================================================
   Section 4: 2D Green's identity on the truncated fundamental domain `D_Y`
   summed over `SL(2, ℤ) ⧸ Γ(N)`
   ========================================================================== -/

section GreenIdentity

/-- Complex-valued change-of-variables formula `∫_a^b f'(t) g(f(t)) dt = ∫_{f(a)}^{f(b)} g(u) du`. -/
private lemma integral_comp_mul_deriv_C {a b : ℝ} {f f' : ℝ → ℝ} {g : ℝ → ℂ}
    (hf : ∀ x ∈ Set.uIcc a b, HasDerivAt f (f' x) x)
    (hf' : ContinuousOn f' (Set.uIcc a b))
    (hg : ContinuousOn g (f '' Set.uIcc a b)) :
    (∫ x in a..b, ((f' x : ℝ) : ℂ) * g (f x)) = ∫ u in f a..f b, g u := by
  have hfc : ContinuousOn f (Set.uIcc a b) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hcomp_c : ContinuousOn (fun x => ((f' x : ℝ) : ℂ) * g (f x)) (Set.uIcc a b) :=
    (Complex.continuous_ofReal.comp_continuousOn hf').mul (hg.comp hfc (Set.mapsTo_image f _))
  have hcomp_int : IntervalIntegrable (fun x => ((f' x : ℝ) : ℂ) * g (f x)) volume a b :=
    hcomp_c.intervalIntegrable
  have hg_uicc : ContinuousOn g (Set.uIcc (f a) (f b)) :=
    hg.mono (intermediate_value_uIcc hfc)
  have hg_int : IntervalIntegrable g volume (f a) (f b) := hg_uicc.intervalIntegrable
  apply Complex.ext
  · have hL := Complex.reCLM.intervalIntegral_comp_comm hcomp_int
    have hR := Complex.reCLM.intervalIntegral_comp_comm hg_int
    change Complex.reCLM (∫ x in a..b, ((f' x : ℝ) : ℂ) * g (f x)) =
      Complex.reCLM (∫ u in f a..f b, g u)
    rw [← hL, ← hR]
    have hre : (fun x => Complex.reCLM (((f' x : ℝ) : ℂ) * g (f x))) =
        fun x => ((Complex.re ∘ g) ∘ f) x * f' x := by
      ext x; simp [mul_comm]
    have hre2 : (fun u => Complex.reCLM (g u)) = fun u => (Complex.re ∘ g) u := by ext u; rfl
    rw [hre, hre2]
    exact intervalIntegral.integral_comp_mul_deriv' hf hf'
      (Complex.continuous_re.comp_continuousOn hg)
  · have hL := Complex.imCLM.intervalIntegral_comp_comm hcomp_int
    have hR := Complex.imCLM.intervalIntegral_comp_comm hg_int
    change Complex.imCLM (∫ x in a..b, ((f' x : ℝ) : ℂ) * g (f x)) =
      Complex.imCLM (∫ u in f a..f b, g u)
    rw [← hL, ← hR]
    have him : (fun x => Complex.imCLM (((f' x : ℝ) : ℂ) * g (f x))) =
        fun x => ((Complex.im ∘ g) ∘ f) x * f' x := by
      ext x; simp [mul_comm]
    have him2 : (fun u => Complex.imCLM (g u)) = fun u => (Complex.im ∘ g) u := by ext u; rfl
    rw [him, him2]
    exact intervalIntegral.integral_comp_mul_deriv' hf hf'
      (Complex.continuous_im.comp_continuousOn hg)

/-- Rectangle part of 2D Green's identity on `[-1/2, 1/2] × [1, Y]`. -/
private lemma green_rect {P Q Px Qy : ℂ → ℂ}
    (hPx_cont : ContinuousOn Px {z : ℂ | 0 < z.im})
    (hQy_cont : ContinuousOn Qy {z : ℂ | 0 < z.im})
    (hQx : ∀ x y : ℝ, 0 < y →
      HasDerivAt (fun t : ℝ => Q ((t : ℂ) + (y : ℂ) * I)) (Px ((x : ℂ) + (y : ℂ) * I)) x)
    (hPy : ∀ x y : ℝ, 0 < y →
      HasDerivAt (fun t : ℝ => P ((x : ℂ) + (t : ℂ) * I)) (Qy ((x : ℂ) + (y : ℂ) * I)) y)
    (hdiv : ∀ z : ℂ, 0 < z.im → Px z + Qy z = 0)
    {Y : ℝ} (hY : 1 < Y) :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      (P ((x : ℂ) + (Y : ℂ) * I) - P ((x : ℂ) + ((1 : ℝ) : ℂ) * I))) +
    (∫ y in (1 : ℝ)..Y,
      (Q (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - Q (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I))) = 0 := by
  have hmap_cont : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) := by fun_prop
  let μx : Measure ℝ := volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ))
  let μy : Measure ℝ := volume.restrict (Set.Ioc (1 : ℝ) Y)
  have hPx_int : Integrable (fun p : ℝ × ℝ => Px ((p.1 : ℂ) + (p.2 : ℂ) * I)) (μx.prod μy) := by
    rw [Measure.prod_restrict]
    refine (hPx_cont.comp hmap_cont.continuousOn (fun p hp => ?_)).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc) |>.mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_im, mul_one, Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add]
    linarith [hp.2.1]
  have hQy_int : Integrable (fun p : ℝ × ℝ => Qy ((p.1 : ℂ) + (p.2 : ℂ) * I)) (μx.prod μy) := by
    rw [Measure.prod_restrict]
    refine (hQy_cont.comp hmap_cont.continuousOn (fun p hp => ?_)).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc) |>.mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_im, mul_one, Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add]
    linarith [hp.2.1]
  have hsum0 : (∫ p, Px ((p.1 : ℂ) + (p.2 : ℂ) * I) ∂(μx.prod μy)) +
      (∫ p, Qy ((p.1 : ℂ) + (p.2 : ℂ) * I) ∂(μx.prod μy)) = 0 := by
    rw [← integral_add hPx_int hQy_int, Measure.prod_restrict]
    refine setIntegral_eq_zero_of_forall_eq_zero fun p hp => ?_
    exact hdiv _ (by simp; linarith [hp.2.1])
  have h1 : (∫ p, Px ((p.1 : ℂ) + (p.2 : ℂ) * I) ∂(μx.prod μy)) =
      ∫ y in (1 : ℝ)..Y,
        (Q (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - Q (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
    rw [MeasureTheory.integral_prod_symm _ hPx_int, intervalIntegral.integral_of_le hY.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    have hypos : 0 < y := by linarith [hy.1]
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hQx x y hypos) ?_
    refine (hPx_cont.comp (by fun_prop : Continuous fun t : ℝ => (t : ℂ) + (y : ℂ) * I).continuousOn
      (fun t _ => by simp [hypos])).intervalIntegrable
  have h2 : (∫ p, Qy ((p.1 : ℂ) + (p.2 : ℂ) * I) ∂(μx.prod μy)) =
      ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (P ((x : ℂ) + (Y : ℂ) * I) - P ((x : ℂ) + ((1 : ℝ) : ℂ) * I)) := by
    rw [MeasureTheory.integral_prod _ hQy_int,
      intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
    rw [← intervalIntegral.integral_of_le hY.le]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy => hPy x y (by rw [Set.uIcc_of_le hY.le] at hy; linarith [hy.1])) ?_
    refine (hQy_cont.comp (by fun_prop : Continuous fun t : ℝ => (x : ℂ) + (t : ℂ) * I).continuousOn
      (fun t ht => by rw [Set.uIcc_of_le hY.le] at ht; simp; linarith [ht.1])).intervalIntegrable
  rw [h1, h2] at hsum0
  rw [add_comm]; exact hsum0

/-- Curved bottom cap part of 2D Green's identity on `{ -1/2 ≤ x ≤ 1/2, √(1 - x²) ≤ y ≤ 1 }`. -/
private lemma green_bot {P Q Px Qy : ℂ → ℂ}
    (hPx_cont : ContinuousOn Px {z : ℂ | 0 < z.im})
    (hQy_cont : ContinuousOn Qy {z : ℂ | 0 < z.im})
    (hQx : ∀ x y : ℝ, 0 < y →
      HasDerivAt (fun t : ℝ => Q ((t : ℂ) + (y : ℂ) * I)) (Px ((x : ℂ) + (y : ℂ) * I)) x)
    (hPy : ∀ x y : ℝ, 0 < y →
      HasDerivAt (fun t : ℝ => P ((x : ℂ) + (t : ℂ) * I)) (Qy ((x : ℂ) + (y : ℂ) * I)) y)
    (hdiv : ∀ z : ℂ, 0 < z.im → Px z + Qy z = 0) :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      (P ((x : ℂ) + ((1 : ℝ) : ℂ) * I) - P ((x : ℂ) + (Real.sqrt (1 - x ^ 2) : ℂ) * I))) +
    (∫ y in (Real.sqrt 3 / 2 : ℝ)..(1 : ℝ),
      ((Q (((-Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I) - Q (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) +
       (Q (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - Q (((Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I)))) = 0 := by
  have hsq3_pos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  have hsq4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq3_lt1 : Real.sqrt 3 / 2 < 1 := by
    have h1 : Real.sqrt 3 < 2 := by
      calc Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 2 := hsq4
    linarith
  have hsq3_sq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hmap_cont : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) := by fun_prop
  let μx : Measure ℝ := volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ))
  let μy : Measure ℝ := volume.restrict (Set.Ioc (Real.sqrt 3 / 2 : ℝ) (1 : ℝ))
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 1 ≤ p.1 ^ 2 + p.2 ^ 2}
  have hS_meas : MeasurableSet S :=
    (isClosed_le continuous_const
      ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurableSet
  let F₁ : ℝ × ℝ → ℂ := S.indicator (fun p => Px ((p.1 : ℂ) + (p.2 : ℂ) * I))
  let F₂ : ℝ × ℝ → ℂ := S.indicator (fun p => Qy ((p.1 : ℂ) + (p.2 : ℂ) * I))
  have hF₁_int : Integrable F₁ (μx.prod μy) := by
    rw [Measure.prod_restrict]
    have hbase : IntegrableOn (fun p : ℝ × ℝ => Px ((p.1 : ℂ) + (p.2 : ℂ) * I))
        (Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ) ×ˢ Set.Ioc (Real.sqrt 3 / 2 : ℝ) (1 : ℝ)) volume := by
      refine (hPx_cont.comp hmap_cont.continuousOn (fun p hp => ?_)).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc) |>.mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_im, mul_one, Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add]
      linarith [hp.2.1]
    exact hbase.indicator hS_meas
  have hF₂_int : Integrable F₂ (μx.prod μy) := by
    rw [Measure.prod_restrict]
    have hbase : IntegrableOn (fun p : ℝ × ℝ => Qy ((p.1 : ℂ) + (p.2 : ℂ) * I))
        (Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ) ×ˢ Set.Ioc (Real.sqrt 3 / 2 : ℝ) (1 : ℝ)) volume := by
      refine (hQy_cont.comp hmap_cont.continuousOn (fun p hp => ?_)).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc) |>.mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_im, mul_one, Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add]
      linarith [hp.2.1]
    exact hbase.indicator hS_meas
  have hsum0 : (∫ p, F₁ p ∂(μx.prod μy)) + (∫ p, F₂ p ∂(μx.prod μy)) = 0 := by
    rw [← integral_add hF₁_int hF₂_int, Measure.prod_restrict]
    refine setIntegral_eq_zero_of_forall_eq_zero fun p hp => ?_
    dsimp only [F₁, F₂]
    by_cases hpS : p ∈ S
    · rw [Set.indicator_of_mem hpS, Set.indicator_of_mem hpS]
      exact hdiv _ (by simp; linarith [hp.2.1])
    · rw [Set.indicator_of_notMem hpS, Set.indicator_of_notMem hpS, add_zero]
  have h1 : (∫ p, F₁ p ∂(μx.prod μy)) =
      ∫ y in (Real.sqrt 3 / 2 : ℝ)..(1 : ℝ),
        ((Q (((-Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I) - Q (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) +
         (Q (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - Q (((Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I))) := by
    rw [MeasureTheory.integral_prod_symm _ hF₁_int, intervalIntegral.integral_of_le hsq3_lt1.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    have hypos : 0 < y := lt_trans hsq3_pos hy.1
    let a : ℝ := Real.sqrt (1 - y ^ 2)
    have h1my_nn : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.2, hypos]
    have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
    have ha_sq : a ^ 2 = 1 - y ^ 2 := Real.sq_sqrt h1my_nn
    have ha_le : a ≤ 1 / 2 := by
      have h1 : 1 - y ^ 2 ≤ 1 / 4 := by nlinarith [hy.1, hsq3_sq]
      calc a = Real.sqrt (1 - y ^ 2) := rfl
        _ ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt h1
        _ = 1 / 2 := by rw [Real.sqrt_div (by norm_num), Real.sqrt_one, hsq4]
    have hPx_y_int : ∀ u v : ℝ, IntegrableOn (fun x : ℝ => F₁ (x, y)) (Set.Ioc u v) volume := by
      intro u v
      have hbase : IntegrableOn (fun x : ℝ => Px ((x : ℂ) + (y : ℂ) * I)) (Set.Ioc u v) volume :=
        (hPx_cont.comp (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + (y : ℂ) * I).continuousOn
          (fun x _ => by simp [hypos])).integrableOn_compact isCompact_Icc |>.mono_set
          Set.Ioc_subset_Icc_self
      have hS_y : MeasurableSet {x : ℝ | (x, y) ∈ S} :=
        hS_meas.preimage (measurable_id.prodMk measurable_const)
      have heq : (fun x : ℝ => F₁ (x, y)) = {x : ℝ | (x, y) ∈ S}.indicator (fun x => Px ((x : ℂ) + (y : ℂ) * I)) := by
        ext x; simp [F₁, Set.indicator]
      rw [heq]
      exact hbase.indicator hS_y
    have hunion1 : Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ) = Set.Ioc (-1 / 2 : ℝ) a ∪ Set.Ioc a (1 / 2 : ℝ) :=
      (Set.Ioc_union_Ioc_eq_Ioc (by linarith) ha_le).symm
    have hunion2 : Set.Ioc (-1 / 2 : ℝ) a = Set.Ioc (-1 / 2 : ℝ) (-a) ∪ Set.Ioc (-a) a :=
      (Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
    dsimp only [μx]
    rw [hunion1, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hPx_y_int _ _) (hPx_y_int _ _),
      hunion2, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hPx_y_int _ _) (hPx_y_int _ _)]
    have hmid : (∫ x in Set.Ioc (-a) a, F₁ (x, y)) = 0 := by
      rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      have hnotS : (x, y) ∉ S := by
        show ¬(1 ≤ x ^ 2 + y ^ 2)
        have hx2 : x ^ 2 < a ^ 2 := by nlinarith [hx.1, hx.2]
        linarith
      exact Set.indicator_of_notMem hnotS _
    have hleft : (∫ x in Set.Ioc (-1 / 2 : ℝ) (-a), F₁ (x, y)) =
        Q (((-a : ℝ) : ℂ) + (y : ℂ) * I) - Q (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) := by
      have hcongr : (∫ x in Set.Ioc (-1 / 2 : ℝ) (-a), F₁ (x, y)) =
          ∫ x in Set.Ioc (-1 / 2 : ℝ) (-a), Px ((x : ℂ) + (y : ℂ) * I) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
        have hmem : (x, y) ∈ S := by
          show 1 ≤ x ^ 2 + y ^ 2
          have hx2 : a ^ 2 ≤ x ^ 2 := by nlinarith [hx.2, ha_nn]
          linarith
        exact Set.indicator_of_mem hmem _
      rw [hcongr, ← intervalIntegral.integral_of_le (by linarith : (-1 / 2 : ℝ) ≤ -a)]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hQx x y hypos) ?_
      exact (hPx_cont.comp (by fun_prop : Continuous fun t : ℝ => (t : ℂ) + (y : ℂ) * I).continuousOn
        (fun t _ => by simp [hypos])).intervalIntegrable
    have hright : (∫ x in Set.Ioc a (1 / 2 : ℝ), F₁ (x, y)) =
        Q (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - Q (((a : ℝ) : ℂ) + (y : ℂ) * I) := by
      have hcongr : (∫ x in Set.Ioc a (1 / 2 : ℝ), F₁ (x, y)) =
          ∫ x in Set.Ioc a (1 / 2 : ℝ), Px ((x : ℂ) + (y : ℂ) * I) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
        have hmem : (x, y) ∈ S := by
          show 1 ≤ x ^ 2 + y ^ 2
          have hx2 : a ^ 2 ≤ x ^ 2 := by nlinarith [hx.1, ha_nn]
          linarith
        exact Set.indicator_of_mem hmem _
      rw [hcongr, ← intervalIntegral.integral_of_le ha_le]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hQx x y hypos) ?_
      exact (hPx_cont.comp (by fun_prop : Continuous fun t : ℝ => (t : ℂ) + (y : ℂ) * I).continuousOn
        (fun t _ => by simp [hypos])).intervalIntegrable
    rw [hmid, add_zero, hleft, hright]
  have h2 : (∫ p, F₂ p ∂(μx.prod μy)) =
      ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (P ((x : ℂ) + ((1 : ℝ) : ℂ) * I) - P ((x : ℂ) + (Real.sqrt (1 - x ^ 2) : ℂ) * I)) := by
    rw [MeasureTheory.integral_prod _ hF₂_int,
      intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    let b : ℝ := Real.sqrt (1 - x ^ 2)
    have hx2_le : x ^ 2 ≤ 1 / 4 := by nlinarith [hx.1, hx.2]
    have hb_ge : Real.sqrt 3 / 2 ≤ b := by
      calc Real.sqrt 3 / 2 = Real.sqrt (3 / 4) := by
            rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3), hsq4]
        _ ≤ Real.sqrt (1 - x ^ 2) := Real.sqrt_le_sqrt (by linarith)
    have hb_le : b ≤ 1 := by
      calc b = Real.sqrt (1 - x ^ 2) := rfl
        _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith)
        _ = 1 := Real.sqrt_one
    have hb_sq : b ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by linarith)
    have hb_pos : 0 < b := lt_of_lt_of_le hsq3_pos hb_ge
    have hQy_x_int : ∀ u v : ℝ, Real.sqrt 3 / 2 ≤ u →
        IntegrableOn (fun y : ℝ => F₂ (x, y)) (Set.Ioc u v) volume := by
      intro u v hu
      have hbase : IntegrableOn (fun y : ℝ => Qy ((x : ℂ) + (y : ℂ) * I)) (Set.Ioc u v) volume :=
        (hQy_cont.comp (by fun_prop : Continuous fun y : ℝ => (x : ℂ) + (y : ℂ) * I).continuousOn
          (fun y hy => by simp; linarith [hy.1, hu, hsq3_pos])).integrableOn_compact
          isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self
      have hS_x : MeasurableSet {y : ℝ | (x, y) ∈ S} :=
        hS_meas.preimage (measurable_const.prodMk measurable_id)
      have heq : (fun y : ℝ => F₂ (x, y)) = {y : ℝ | (x, y) ∈ S}.indicator (fun y => Qy ((x : ℂ) + (y : ℂ) * I)) := by
        ext y; simp [F₂, Set.indicator]
      rw [heq]
      exact hbase.indicator hS_x
    have hunion : Set.Ioc (Real.sqrt 3 / 2 : ℝ) (1 : ℝ) =
        Set.Ioc (Real.sqrt 3 / 2 : ℝ) b ∪ Set.Ioc b (1 : ℝ) :=
      (Set.Ioc_union_Ioc_eq_Ioc hb_ge hb_le).symm
    dsimp only [μy]
    rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hQy_x_int _ _ le_rfl) (hQy_x_int _ _ hb_ge)]
    have hlow : (∫ y in Set.Ioc (Real.sqrt 3 / 2 : ℝ) b, F₂ (x, y)) = 0 := by
      rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
      have hnotS : (x, y) ∉ S := by
        show ¬(1 ≤ x ^ 2 + y ^ 2)
        have hy2 : y ^ 2 < b ^ 2 := by nlinarith [hy.1, hy.2, hsq3_pos]
        linarith
      exact Set.indicator_of_notMem hnotS _
    have hhigh : (∫ y in Set.Ioc b (1 : ℝ), F₂ (x, y)) =
        P ((x : ℂ) + ((1 : ℝ) : ℂ) * I) - P ((x : ℂ) + (b : ℂ) * I) := by
      have hcongr : (∫ y in Set.Ioc b (1 : ℝ), F₂ (x, y)) =
          ∫ y in Set.Ioc b (1 : ℝ), Qy ((x : ℂ) + (y : ℂ) * I) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
        have hmem : (x, y) ∈ S := by
          show 1 ≤ x ^ 2 + y ^ 2
          have hy2 : b ^ 2 ≤ y ^ 2 := by nlinarith [hy.1, hb_pos]
          linarith
        exact Set.indicator_of_mem hmem _
      rw [hcongr, ← intervalIntegral.integral_of_le hb_le]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y hy => hPy x y (by rw [Set.uIcc_of_le hb_le] at hy; linarith [hy.1, hb_pos])) ?_
      exact (hQy_cont.comp (by fun_prop : Continuous fun t : ℝ => (x : ℂ) + (t : ℂ) * I).continuousOn
        (fun t ht => by rw [Set.uIcc_of_le hb_le] at ht; simp; linarith [ht.1, hb_pos])).intervalIntegrable
    rw [hlow, zero_add, hhigh]
  rw [h1, h2] at hsum0
  rw [add_comm]; exact hsum0

/-- 2D Green's identity on the truncated fundamental domain
`D_Y = { -1/2 ≤ x ≤ 1/2, √(1 - x²) ≤ y ≤ Y }` for any `C¹` divergence-free vector field `(Q, P)`
on the upper half-plane. -/
private lemma green_identity_domain {P Q Px Qy : ℂ → ℂ}
    (hP_cont : ContinuousOn P {z : ℂ | 0 < z.im})
    (hQ_cont : ContinuousOn Q {z : ℂ | 0 < z.im})
    (hPx_cont : ContinuousOn Px {z : ℂ | 0 < z.im})
    (hQy_cont : ContinuousOn Qy {z : ℂ | 0 < z.im})
    (hQx : ∀ x y : ℝ, 0 < y →
      HasDerivAt (fun t : ℝ => Q ((t : ℂ) + (y : ℂ) * I)) (Px ((x : ℂ) + (y : ℂ) * I)) x)
    (hPy : ∀ x y : ℝ, 0 < y →
      HasDerivAt (fun t : ℝ => P ((x : ℂ) + (t : ℂ) * I)) (Qy ((x : ℂ) + (y : ℂ) * I)) y)
    (hdiv : ∀ z : ℂ, 0 < z.im → Px z + Qy z = 0)
    {Y : ℝ} (hY : 1 < Y) :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), P ((x : ℂ) + (Y : ℂ) * I)) +
    (∫ y in (Real.sqrt 3 / 2 : ℝ)..Y,
      (Q (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - Q (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I))) -
    (∫ θ in (π / 3 : ℝ)..(2 * π / 3 : ℝ),
      (((Real.cos θ : ℝ) : ℂ) * Q ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) +
       ((Real.sin θ : ℝ) : ℂ) * P ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I))) = 0 := by
  have hsq3_pos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  have hsq4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq3_lt1 : Real.sqrt 3 / 2 < 1 := by
    have h1 : Real.sqrt 3 < 2 := by
      calc Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 2 := hsq4
    linarith
  have hrect := green_rect hPx_cont hQy_cont hQx hPy hdiv hY
  have hbot := green_bot hPx_cont hQy_cont hQx hPy hdiv
  -- Part C: Trigonometric substitutions on the three curved-arc boundary integrals
  have hsin_pos_arc : ∀ θ ∈ Set.uIcc (π / 3 : ℝ) (2 * π / 3 : ℝ), 0 < Real.sin θ := by
    intro θ hθ
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hθ.1]) (by linarith [Real.pi_pos, hθ.2])
  have harc_P :
      (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), P ((x : ℂ) + (Real.sqrt (1 - x ^ 2) : ℂ) * I)) =
      ∫ θ in (π / 3 : ℝ)..(2 * π / 3 : ℝ),
        ((Real.sin θ : ℝ) : ℂ) * P ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) := by
    have hsub := integral_comp_mul_deriv_C (a := π / 3) (b := 2 * π / 3)
      (f := Real.cos) (f' := fun θ => -Real.sin θ)
      (g := fun x => P ((x : ℂ) + (Real.sqrt (1 - x ^ 2) : ℂ) * I))
      (fun θ _ => Real.hasDerivAt_cos θ)
      (by fun_prop : Continuous fun θ => -Real.sin θ).continuousOn
      (by
        refine hP_cont.comp
          ((by fun_prop : Continuous fun x : ℝ => (x : ℂ) + (Real.sqrt (1 - x ^ 2) : ℂ) * I).continuousOn)
          (fun x hx => ?_)
        rcases hx with ⟨θ, hθ, rfl⟩
        simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.I_im, mul_one, Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add]
        have hsin := hsin_pos_arc θ hθ
        have h1 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
          linarith [Real.sin_sq_add_cos_sq θ]
        rw [h1, Real.sqrt_sq hsin.le]
        exact hsin)
    have hcos_l : Real.cos (π / 3) = 1 / 2 := Real.cos_pi_div_three
    have hcos_r : Real.cos (2 * π / 3) = -1 / 2 := by
      have h1 : 2 * π / 3 = π - π / 3 := by ring
      rw [h1, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
    rw [hcos_l, hcos_r, intervalIntegral.integral_symm (-1 / 2) (1 / 2)] at hsub
    have hcongr : (∫ θ in (π / 3 : ℝ)..(2 * π / 3 : ℝ),
        (((-Real.sin θ : ℝ) : ℂ) * P ((Real.cos θ : ℂ) + (Real.sqrt (1 - Real.cos θ ^ 2) : ℂ) * I))) =
        -(∫ θ in (π / 3 : ℝ)..(2 * π / 3 : ℝ),
          ((Real.sin θ : ℝ) : ℂ) * P ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      have hsin := hsin_pos_arc θ hθ
      have h1 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      rw [h1, Real.sqrt_sq hsin.le]
      push_cast; ring
    rw [hcongr] at hsub
    exact neg_inj.mp hsub.symm
  have harc_Qr :
      (∫ y in (Real.sqrt 3 / 2 : ℝ)..(1 : ℝ), Q (((Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I)) =
      ∫ θ in (π / 3 : ℝ)..(π / 2 : ℝ),
        ((Real.cos θ : ℝ) : ℂ) * Q ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) := by
    have hsub := integral_comp_mul_deriv_C (a := π / 3) (b := π / 2)
      (f := Real.sin) (f' := Real.cos)
      (g := fun y => Q (((Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I))
      (fun θ _ => Real.hasDerivAt_sin θ)
      Real.continuous_cos.continuousOn
      (by
        refine hQ_cont.comp
          ((by fun_prop : Continuous fun y : ℝ => ((Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I).continuousOn)
          (fun y hy => ?_)
        rcases hy with ⟨θ, hθ, rfl⟩
        simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.I_im, mul_one, Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add]
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hθ.1]) (by linarith [Real.pi_pos, hθ.2]))
    rw [Real.sin_pi_div_three, Real.sin_pi_div_two] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    have hcos_nn : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
    have h1 : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    rw [h1, Real.sqrt_sq hcos_nn]
  have harc_Ql :
      (∫ y in (Real.sqrt 3 / 2 : ℝ)..(1 : ℝ), Q (((-Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I)) =
      -(∫ θ in (π / 2 : ℝ)..(2 * π / 3 : ℝ),
        ((Real.cos θ : ℝ) : ℂ) * Q ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I)) := by
    have hsub := integral_comp_mul_deriv_C (a := π / 2) (b := 2 * π / 3)
      (f := Real.sin) (f' := Real.cos)
      (g := fun y => Q (((-Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I))
      (fun θ _ => Real.hasDerivAt_sin θ)
      Real.continuous_cos.continuousOn
      (by
        refine hQ_cont.comp
          ((by fun_prop : Continuous fun y : ℝ => ((-Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I).continuousOn)
          (fun y hy => ?_)
        rcases hy with ⟨θ, hθ, rfl⟩
        simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.I_im, mul_one, Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add]
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hθ.1]) (by linarith [Real.pi_pos, hθ.2]))
    have hsin_23 : Real.sin (2 * π / 3) = Real.sqrt 3 / 2 := by
      have h1 : 2 * π / 3 = π - π / 3 := by ring
      rw [h1, Real.sin_pi_sub, Real.sin_pi_div_three]
    rw [Real.sin_pi_div_two, hsin_23, intervalIntegral.integral_symm (Real.sqrt 3 / 2) 1] at hsub
    have hcongr : (∫ θ in (π / 2 : ℝ)..(2 * π / 3 : ℝ),
        ((Real.cos θ : ℝ) : ℂ) * Q (((-Real.sqrt (1 - Real.sin θ ^ 2) : ℝ) : ℂ) + (Real.sin θ : ℂ) * I)) =
        ∫ θ in (π / 2 : ℝ)..(2 * π / 3 : ℝ),
          ((Real.cos θ : ℝ) : ℂ) * Q ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hcos_np : Real.cos θ ≤ 0 := by
        have h1 : 0 ≤ Real.cos (π - θ) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.2], by linarith [Real.pi_pos, hθ.1]⟩
        rw [Real.cos_pi_sub] at h1; linarith
      have h1 : 1 - Real.sin θ ^ 2 = (-Real.cos θ) ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      rw [h1, Real.sqrt_sq (by linarith), neg_neg]
    rw [hcongr] at hsub
    exact neg_inj.mp (by simpa using hsub.symm)
  -- Part D: Combine `hrect` + `hbot` and merge adjacent intervals
  have hP_int_Y : IntervalIntegrable (fun x : ℝ => P ((x : ℂ) + (Y : ℂ) * I)) volume (-1 / 2) (1 / 2) :=
    (hP_cont.comp (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + (Y : ℂ) * I).continuousOn
      (fun x _ => by simp; linarith)).intervalIntegrable
  have hP_int_1 : IntervalIntegrable (fun x : ℝ => P ((x : ℂ) + ((1 : ℝ) : ℂ) * I)) volume (-1 / 2) (1 / 2) :=
    (hP_cont.comp (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + ((1 : ℝ) : ℂ) * I).continuousOn
      (fun x _ => by simp)).intervalIntegrable
  have hP_int_arc : IntervalIntegrable (fun x : ℝ => P ((x : ℂ) + (Real.sqrt (1 - x ^ 2) : ℂ) * I))
      volume (-1 / 2) (1 / 2) :=
    (hP_cont.comp (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + (Real.sqrt (1 - x ^ 2) : ℂ) * I).continuousOn
      (fun x hx => by
        rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hx
        simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.I_im, mul_one, Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add]
        exact Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2]))).intervalIntegrable
  have hQ_side_int : ∀ a b : ℝ, Real.sqrt 3 / 2 ≤ a → a ≤ b →
      IntervalIntegrable (fun y : ℝ => Q (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) -
        Q (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) volume a b := by
    intro a b ha hab
    have hc1 : ContinuousOn (fun y : ℝ => Q (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) (Set.uIcc a b) :=
      hQ_cont.comp (by fun_prop : Continuous fun y : ℝ => ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I).continuousOn
        (fun y hy => by rw [Set.uIcc_of_le hab] at hy; simp; linarith [hy.1, ha, hsq3_pos])
    have hc2 : ContinuousOn (fun y : ℝ => Q (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) (Set.uIcc a b) :=
      hQ_cont.comp (by fun_prop : Continuous fun y : ℝ => ((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I).continuousOn
        (fun y hy => by rw [Set.uIcc_of_le hab] at hy; simp; linarith [hy.1, ha, hsq3_pos])
    exact (hc1.sub hc2).intervalIntegrable
  have hQ_arc_int_y : ∀ sgn : ℝ,
      IntervalIntegrable (fun y : ℝ => Q (((sgn * Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I))
        volume (Real.sqrt 3 / 2) 1 := by
    intro sgn
    exact (hQ_cont.comp
      (by fun_prop : Continuous fun y : ℝ => ((sgn * Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I).continuousOn
      (fun y hy => by rw [Set.uIcc_of_le hsq3_lt1.le] at hy; simp; linarith [hy.1, hsq3_pos])).intervalIntegrable
  have hbot_split :
      (∫ y in (Real.sqrt 3 / 2 : ℝ)..(1 : ℝ),
        ((Q (((-Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I) - Q (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) +
         (Q (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - Q (((Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I)))) =
      (∫ y in (Real.sqrt 3 / 2 : ℝ)..(1 : ℝ),
        (Q (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - Q (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I))) +
      (∫ y in (Real.sqrt 3 / 2 : ℝ)..(1 : ℝ), Q (((-Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I)) -
      (∫ y in (Real.sqrt 3 / 2 : ℝ)..(1 : ℝ), Q (((Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I)) := by
    have hrew : (fun y : ℝ =>
        (Q (((-Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I) - Q (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) +
        (Q (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - Q (((Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I))) =
        fun y : ℝ =>
          ((Q (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - Q (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) +
           Q (((-Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I)) -
          Q (((Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I) := by
      ext y; ring
    rw [hrew]
    have hi1 := hQ_side_int (Real.sqrt 3 / 2) 1 le_rfl hsq3_lt1.le
    have hi2 : IntervalIntegrable (fun y : ℝ => Q (((-Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I))
        volume (Real.sqrt 3 / 2) 1 := by simpa using hQ_arc_int_y (-1)
    have hi3 : IntervalIntegrable (fun y : ℝ => Q (((Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I))
        volume (Real.sqrt 3 / 2) 1 := by simpa using hQ_arc_int_y 1
    rw [intervalIntegral.integral_sub (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2]
  have hQ_arc_merge :
      (∫ θ in (π / 3 : ℝ)..(π / 2 : ℝ),
        ((Real.cos θ : ℝ) : ℂ) * Q ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I)) +
      (∫ θ in (π / 2 : ℝ)..(2 * π / 3 : ℝ),
        ((Real.cos θ : ℝ) : ℂ) * Q ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I)) =
      ∫ θ in (π / 3 : ℝ)..(2 * π / 3 : ℝ),
        ((Real.cos θ : ℝ) : ℂ) * Q ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) := by
    have hcont_arc : ContinuousOn (fun θ : ℝ =>
        ((Real.cos θ : ℝ) : ℂ) * Q ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I))
        (Set.uIcc (π / 3) (2 * π / 3)) := by
      refine (Complex.continuous_ofReal.comp Real.continuous_cos).continuousOn.mul ?_
      exact hQ_cont.comp (by fun_prop : Continuous fun θ : ℝ => (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I).continuousOn
        (fun θ hθ => by
          simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
            Complex.I_im, mul_one, Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add]
          exact hsin_pos_arc θ hθ)
    have hi1 : IntervalIntegrable (fun θ : ℝ =>
        ((Real.cos θ : ℝ) : ℂ) * Q ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I)) volume (π / 3) (π / 2) :=
      (hcont_arc.mono (by
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos]), Set.uIcc_of_le (by linarith [Real.pi_pos])]
        exact Set.Icc_subset_Icc_right (by linarith [Real.pi_pos]))).intervalIntegrable
    have hi2 : IntervalIntegrable (fun θ : ℝ =>
        ((Real.cos θ : ℝ) : ℂ) * Q ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I)) volume (π / 2) (2 * π / 3) :=
      (hcont_arc.mono (by
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos]), Set.uIcc_of_le (by linarith [Real.pi_pos])]
        exact Set.Icc_subset_Icc_left (by linarith [Real.pi_pos]))).intervalIntegrable
    exact intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hside_merge :
      (∫ y in (Real.sqrt 3 / 2 : ℝ)..(1 : ℝ),
        (Q (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - Q (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I))) +
      (∫ y in (1 : ℝ)..Y,
        (Q (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - Q (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I))) =
      ∫ y in (Real.sqrt 3 / 2 : ℝ)..Y,
        (Q (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - Q (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hQ_side_int (Real.sqrt 3 / 2) 1 le_rfl hsq3_lt1.le)
      (hQ_side_int 1 Y hsq3_lt1.le hY.le)
  have harc_sum :
      (∫ θ in (π / 3 : ℝ)..(2 * π / 3 : ℝ),
        ((Real.cos θ : ℝ) : ℂ) * Q ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I)) +
      (∫ θ in (π / 3 : ℝ)..(2 * π / 3 : ℝ),
        ((Real.sin θ : ℝ) : ℂ) * P ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I)) =
      ∫ θ in (π / 3 : ℝ)..(2 * π / 3 : ℝ),
        (((Real.cos θ : ℝ) : ℂ) * Q ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) +
         ((Real.sin θ : ℝ) : ℂ) * P ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I)) := by
    have hiQ : IntervalIntegrable (fun θ : ℝ =>
        ((Real.cos θ : ℝ) : ℂ) * Q ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I)) volume (π / 3) (2 * π / 3) :=
      ((Complex.continuous_ofReal.comp Real.continuous_cos).continuousOn.mul
        (hQ_cont.comp (by fun_prop : Continuous fun θ : ℝ => (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I).continuousOn
          (fun θ hθ => by
            simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
              Complex.I_im, mul_one, Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add]
            exact hsin_pos_arc θ hθ))).intervalIntegrable
    have hiP : IntervalIntegrable (fun θ : ℝ =>
        ((Real.sin θ : ℝ) : ℂ) * P ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I)) volume (π / 3) (2 * π / 3) :=
      ((Complex.continuous_ofReal.comp Real.continuous_sin).continuousOn.mul
        (hP_cont.comp (by fun_prop : Continuous fun θ : ℝ => (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I).continuousOn
          (fun θ hθ => by
            simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
              Complex.I_im, mul_one, Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add]
            exact hsin_pos_arc θ hθ))).intervalIntegrable
    exact (intervalIntegral.integral_add hiQ hiP).symm
  rw [intervalIntegral.integral_sub hP_int_Y hP_int_1] at hrect
  rw [intervalIntegral.integral_sub hP_int_1 hP_int_arc, hbot_split, harc_P, harc_Qr, harc_Ql] at hbot
  linear_combination hrect + hbot - hside_merge + hQ_arc_merge + harc_sum

/-- For `g : SL(2, ℤ)` and `γ ∈ Γ(N)`, right multiplication by `γ` preserves `f ∘ mobiusC` and `rowAction`. -/
private lemma gamma_right_mul_inv {N : ℕ} {f : ℂ → ℂ}
    (hf_inv : ∀ (γ : CongruenceSubgroup.Gamma N) (z : ℍ),
      f (((γ : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    {g₁ g₂ : SL(2, ℤ)} (hrel : g₁⁻¹ * g₂ ∈ CongruenceSubgroup.Gamma N)
    {z : ℂ} (hz : 0 < z.im) :
    f (mobiusC g₂ z) = f (mobiusC g₁ z) := by
  have hnorm : (CongruenceSubgroup.Gamma N).Normal := CongruenceSubgroup.Gamma_normal N
  have hconj : g₁ * (g₁⁻¹ * g₂) * g₁⁻¹ ∈ CongruenceSubgroup.Gamma N :=
    hnorm.conj_mem _ hrel g₁
  have hsimp : g₁ * (g₁⁻¹ * g₂) * g₁⁻¹ = g₂ * g₁⁻¹ := by group
  rw [hsimp] at hconj
  let w : ℍ := ⟨mobiusC g₁ z, mobiusC_im_pos g₁ hz⟩
  have hact := hf_inv ⟨g₂ * g₁⁻¹, hconj⟩ w
  have hmul : (((g₂ * g₁⁻¹ : SL(2, ℤ)) • w : ℍ) : ℂ) = mobiusC g₂ z := by
    rw [← mobiusC_eq_smul]
    change mobiusC (g₂ * g₁⁻¹) (mobiusC g₁ z) = mobiusC g₂ z
    rw [← mobiusC_mul (g₂ * g₁⁻¹) g₁ hz]
    simp
  rw [hmul] at hact
  exact hact

private lemma rowAction_eq_of_gamma_rel {N : ℕ} (a b : ZMod N)
    {g₁ g₂ : SL(2, ℤ)} (hrel : g₁⁻¹ * g₂ ∈ CongruenceSubgroup.Gamma N) :
    rowAction N (a, b) g₂ = rowAction N (a, b) g₁ := by
  have hmem : g₁⁻¹ * g₂ ∈ CongruenceSubgroup.Gamma N := hrel
  rw [CongruenceSubgroup.Gamma_mem] at hmem
  have hg2 : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
  have hentry : ∀ i j : Fin 2, (g₂ i j : ZMod N) = (g₁ i j : ZMod N) := by
    intro i j
    have hm : (g₂ : Matrix (Fin 2) (Fin 2) ℤ) i j =
        (g₁ : Matrix (Fin 2) (Fin 2) ℤ) i 0 * ((g₁⁻¹ * g₂ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 j +
        (g₁ : Matrix (Fin 2) (Fin 2) ℤ) i 1 * ((g₁⁻¹ * g₂ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 j := by
      conv_lhs => rw [hg2]
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hm]
    push_cast
    match j with
    | 0 => rw [hmem.1, hmem.2.2.1]; ring
    | 1 => rw [hmem.2.1, hmem.2.2.2]; ring
  simp only [rowAction, hentry]

private lemma mobiusC_T_pow (k : ℕ) (z : ℂ) : mobiusC (ModularGroup.T ^ k) z = z + (k : ℂ) := by
  induction k with
  | zero => simp [mobiusC]
  | succ k ih =>
    have hpow : (ModularGroup.T ^ (k + 1) : SL(2, ℤ)) = ModularGroup.T ^ k * ModularGroup.T :=
      pow_succ _ _
    have h00 : ((ModularGroup.T ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 ∧
        ((ModularGroup.T ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = (k : ℤ) ∧
        ((ModularGroup.T ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 ∧
        ((ModularGroup.T ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by
      clear ih hpow
      induction k with
      | zero => simp
      | succ m ihm =>
        have hm : ∀ i j : Fin 2,
            ((ModularGroup.T ^ (m + 1) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i j =
            ((ModularGroup.T ^ m : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i 0 *
              (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 0 j +
            ((ModularGroup.T ^ m : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i 1 *
              (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 1 j := by
          intro i j; rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hm 0 0, ihm.1, ihm.2.1]; simp [ModularGroup.T]
        · rw [hm 0 1, ihm.1, ihm.2.1]; simp [ModularGroup.T]; ring
        · rw [hm 1 0, ihm.2.2.1, ihm.2.2.2]; simp [ModularGroup.T]
        · rw [hm 1 1, ihm.2.2.1, ihm.2.2.2]; simp [ModularGroup.T]
    have hm : ∀ i j : Fin 2,
        ((ModularGroup.T ^ (k + 1) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i j =
        ((ModularGroup.T ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i 0 *
          (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 0 j +
        ((ModularGroup.T ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i 1 *
          (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 1 j := by
      intro i j; rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    unfold mobiusC
    rw [hm 0 0, hm 0 1, hm 1 0, hm 1 1, h00.1, h00.2.1, h00.2.2.1, h00.2.2.2]
    simp [ModularGroup.T]
    ring

private lemma mobiusC_S (z : ℂ) : mobiusC ModularGroup.S z = -(1 : ℂ) / z := by
  simp [mobiusC, ModularGroup.S]

private noncomputable def wronskianP (N : ℕ) (b : ZMod N) (s : ℝ) (f : ℂ → ℂ) (g : SL(2, ℤ)) (z : ℂ) : ℂ :=
  f (mobiusC g z) * epsteinLambdaY N (rowAction N (0, b) g).1 (rowAction N (0, b) g).2 s z -
  fderiv ℝ (f ∘ mobiusC g) z I * epsteinLambda N (rowAction N (0, b) g).1 (rowAction N (0, b) g).2 z (s : ℂ)

private noncomputable def wronskianQ (N : ℕ) (b : ZMod N) (s : ℝ) (f : ℂ → ℂ) (g : SL(2, ℤ)) (z : ℂ) : ℂ :=
  f (mobiusC g z) * epsteinLambdaX N (rowAction N (0, b) g).1 (rowAction N (0, b) g).2 s z -
  fderiv ℝ (f ∘ mobiusC g) z 1 * epsteinLambda N (rowAction N (0, b) g).1 (rowAction N (0, b) g).2 z (s : ℂ)

/-- Green's identity applied to the eigenfunction pair `(f ∘ mobiusC g, Λ_{(0, b) · g}(·, s))`. -/
private lemma green_for_pair {N : ℕ} (hN : 2 ≤ N) (b : ZMod N) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {f : ℂ → ℂ} (hf_smooth : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (hf_eig : ∀ (z : ℍ),
      (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = (s * (1 - s)) • f (z : ℂ))
    (g : SL(2, ℤ)) {Y : ℝ} (hY : 1 < Y) :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), wronskianP N b s f g ((x : ℂ) + (Y : ℂ) * I)) +
    (∫ y in (Real.sqrt 3 / 2 : ℝ)..Y,
      (wronskianQ N b s f g (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) -
       wronskianQ N b s f g (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I))) -
    (∫ θ in (π / 3 : ℝ)..(2 * π / 3 : ℝ),
      (((Real.cos θ : ℝ) : ℂ) * wronskianQ N b s f g ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) +
       ((Real.sin θ : ℝ) : ℂ) * wronskianP N b s f g ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I))) = 0 := by
  have hN1 : 1 ≤ N := by omega
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  let u : ℂ → ℂ := f ∘ mobiusC g
  let a_g := (rowAction N (0, b) g).1
  let b_g := (rowAction N (0, b) g).2
  let v : ℂ → ℂ := fun z => epsteinLambda N a_g b_g z (s : ℂ)
  let vX : ℂ → ℂ := epsteinLambdaX N a_g b_g s
  let vY : ℂ → ℂ := epsteinLambdaY N a_g b_g s
  let uX : ℂ → ℂ := fun z => fderiv ℝ u z 1
  let uY : ℂ → ℂ := fun z => fderiv ℝ u z I
  let uXX : ℂ → ℂ := fun z => fderiv ℝ (fderiv ℝ u) z 1 1
  let uYY : ℂ → ℂ := fun z => fderiv ℝ (fderiv ℝ u) z I I
  let Px : ℂ → ℂ := fun z => u z * epsteinLambdaXX N a_g b_g s z - uXX z * v z
  let Qy : ℂ → ℂ := fun z => u z * epsteinLambdaYY N a_g b_g s z - uYY z * v z
  have hu_smooth : ContDiffOn ℝ ∞ u {z : ℂ | 0 < z.im} := contDiffOn_comp_mobiusC hf_smooth g
  have hu1_cd : ContDiffOn ℝ ∞ (fderiv ℝ u) {z : ℂ | 0 < z.im} :=
    fun z hz => ((hu_smooth.contDiffAt (hopen.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).contDiffWithinAt
  have hu2_cd : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ u)) {z : ℂ | 0 < z.im} :=
    fun z hz => ((hu1_cd.contDiffAt (hopen.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).contDiffWithinAt
  have hu_c : ContinuousOn u {z : ℂ | 0 < z.im} := hu_smooth.continuousOn
  have huX_c : ContinuousOn uX {z : ℂ | 0 < z.im} :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp_continuousOn hu1_cd.continuousOn
  have huY_c : ContinuousOn uY {z : ℂ | 0 < z.im} :=
    (ContinuousLinearMap.apply ℝ ℂ I).continuous.comp_continuousOn hu1_cd.continuousOn
  have huXX_c : ContinuousOn uXX {z : ℂ | 0 < z.im} :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp_continuousOn
      ((ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℂ) (1 : ℂ)).continuous.comp_continuousOn hu2_cd.continuousOn)
  have huYY_c : ContinuousOn uYY {z : ℂ | 0 < z.im} :=
    (ContinuousLinearMap.apply ℝ ℂ I).continuous.comp_continuousOn
      ((ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℂ) I).continuous.comp_continuousOn hu2_cd.continuousOn)
  have hv_c : ContinuousOn v {z : ℂ | 0 < z.im} :=
    fun z hz => (continuousAt_epsteinLambda_partials hN1 a_g b_g hs0 hs1 hz).1.continuousWithinAt
  have hvX_c : ContinuousOn vX {z : ℂ | 0 < z.im} :=
    fun z hz => (continuousAt_epsteinLambda_partials hN1 a_g b_g hs0 hs1 hz).2.1.continuousWithinAt
  have hvY_c : ContinuousOn vY {z : ℂ | 0 < z.im} :=
    fun z hz => (continuousAt_epsteinLambda_partials hN1 a_g b_g hs0 hs1 hz).2.2.1.continuousWithinAt
  have hvXX_c : ContinuousOn (epsteinLambdaXX N a_g b_g s) {z : ℂ | 0 < z.im} :=
    fun z hz => (continuousAt_epsteinLambda_partials hN1 a_g b_g hs0 hs1 hz).2.2.2.1.continuousWithinAt
  have hvYY_c : ContinuousOn (epsteinLambdaYY N a_g b_g s) {z : ℂ | 0 < z.im} :=
    fun z hz => (continuousAt_epsteinLambda_partials hN1 a_g b_g hs0 hs1 hz).2.2.2.2.continuousWithinAt
  refine green_identity_domain
    ((hu_c.mul hvY_c).sub (huY_c.mul hv_c))
    ((hu_c.mul hvX_c).sub (huX_c.mul hv_c))
    ((hu_c.mul hvXX_c).sub (huXX_c.mul hv_c))
    ((hu_c.mul hvYY_c).sub (huYY_c.mul hv_c))
    (fun x y hy => ?_) (fun x y hy => ?_) (fun z hz => ?_) hY
  · have hz : 0 < ((x : ℂ) + (y : ℂ) * I).im := by simp [hy]
    have hline : HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * I) (1 : ℂ) x := by
      simpa using (hasDerivAt_id x).ofReal_comp.add_const ((y : ℂ) * I)
    have hdu : HasDerivAt (fun t : ℝ => u ((t : ℂ) + (y : ℂ) * I))
        (uX ((x : ℂ) + (y : ℂ) * I)) x := by
      change HasDerivAt (u ∘ fun t : ℝ => (t : ℂ) + (y : ℂ) * I) (uX ((x : ℂ) + (y : ℂ) * I)) x
      exact ((hu_smooth.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x hline
    have hduX : HasDerivAt (fun t : ℝ => uX ((t : ℂ) + (y : ℂ) * I))
        (uXX ((x : ℂ) + (y : ℂ) * I)) x := by
      have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ u ((t : ℂ) + (y : ℂ) * I))
          (fderiv ℝ (fderiv ℝ u) ((x : ℂ) + (y : ℂ) * I) 1) x :=
        ((hu1_cd.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x hline
      exact (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).hasFDerivAt.comp_hasDerivAt x h1
    have hdv := hasDerivAt_epsteinLambda_x hN1 a_g b_g hs0 hs1 hy (x := x)
    have hdvX := hasDerivAt_epsteinLambdaX_x hN1 a_g b_g hs0 hs1 hy (x := x)
    refine ((hdu.mul hdvX).sub (hduX.mul hdv)).congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply, uX, uXX, v, a_g, b_g]; ring
  · have hz : 0 < ((x : ℂ) + (y : ℂ) * I).im := by simp [hy]
    have hline : HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * I) I y := by
      simpa using ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (x : ℂ)
    have hdu : HasDerivAt (fun t : ℝ => u ((x : ℂ) + (t : ℂ) * I))
        (uY ((x : ℂ) + (y : ℂ) * I)) y := by
      change HasDerivAt (u ∘ fun t : ℝ => (x : ℂ) + (t : ℂ) * I) (uY ((x : ℂ) + (y : ℂ) * I)) y
      exact ((hu_smooth.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y hline
    have hduY : HasDerivAt (fun t : ℝ => uY ((x : ℂ) + (t : ℂ) * I))
        (uYY ((x : ℂ) + (y : ℂ) * I)) y := by
      have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ u ((x : ℂ) + (t : ℂ) * I))
          (fderiv ℝ (fderiv ℝ u) ((x : ℂ) + (y : ℂ) * I) I) y :=
        ((hu1_cd.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y hline
      exact (ContinuousLinearMap.apply ℝ ℂ I).hasFDerivAt.comp_hasDerivAt y h1
    have hdv := hasDerivAt_epsteinLambda_y hN1 a_g b_g hs0 hs1 hy (x := x)
    have hdvY := hasDerivAt_epsteinLambdaY_y hN1 a_g b_g hs0 hs1 hy (x := x)
    refine ((hdu.mul hdvY).sub (hduY.mul hdv)).congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply, uY, uYY, v, a_g, b_g]; ring
  · let τ : ℍ := ⟨z, hz⟩
    have hu_pde : -((z.im : ℂ) ^ 2) * (uXX z + uYY z) = ((s * (1 - s) : ℝ) : ℂ) * u z := by
      have hconf := hypLaplacian_comp_mobiusC hf_smooth g τ
      have hlap_eq : Laplacian.laplacian u z = uXX z + uYY z := by
        rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
        dsimp only
        rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
        rfl
      have h1 := hf_eig (g • τ)
      rw [← hconf] at h1
      change (-(z.im ^ 2) : ℝ) • Laplacian.laplacian u z = (s * (1 - s) : ℝ) • f ↑(g • τ) at h1
      rw [hlap_eq, ← mobiusC_eq_smul g τ] at h1
      change (-(z.im ^ 2) : ℝ) • (uXX z + uYY z) = (s * (1 - s) : ℝ) • u z at h1
      simp only [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_pow] at h1
      exact h1
    have hv_pde := epsteinLambda_pde_real hN1 a_g b_g hs0 hs1 hz
    have hmul_z : -((z.im : ℂ) ^ 2) * (Px z + Qy z) = 0 := by
      dsimp only [Px, Qy, v, a_g, b_g]
      linear_combination u z * hv_pde - epsteinLambda N a_g b_g z (s : ℂ) * hu_pde
    have hzne : -((z.im : ℂ) ^ 2) ≠ 0 :=
      neg_ne_zero.mpr (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hz.ne'))
    exact mul_left_cancel₀ hzne (by simpa [Px, Qy, Pi.sub_apply, Pi.mul_apply] using hmul_z)

/-- Antisymmetry of the radial Wronskian on the unit arc under `g ↦ g * S` and `θ ↦ π - θ`. -/
private lemma wronskian_arc_S {N : ℕ} (hN : 2 ≤ N) (b : ZMod N) (hb : b ≠ 0)
    {s : ℝ} (hs0 : 1 / 2 < s) (hs1 : s < 1) {f : ℂ → ℂ}
    (hf_smooth : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (g : SL(2, ℤ)) {θ : ℝ} (hsin : 0 < Real.sin θ) :
    (((Real.cos θ : ℝ) : ℂ) * wronskianQ N b s f (g * ModularGroup.S) ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) +
     ((Real.sin θ : ℝ) : ℂ) * wronskianP N b s f (g * ModularGroup.S) ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I)) =
    -(((Real.cos (π - θ) : ℝ) : ℂ) * wronskianQ N b s f g ((Real.cos (π - θ) : ℂ) + (Real.sin (π - θ) : ℂ) * I) +
      ((Real.sin (π - θ) : ℝ) : ℂ) * wronskianP N b s f g ((Real.cos (π - θ) : ℂ) + (Real.sin (π - θ) : ℂ) * I)) := by
  have hN1 : 1 ≤ N := by omega
  have hs0' : 0 ≤ s := by linarith
  have hs1' : s ≤ 1 := by linarith
  have h0b : ((0 : ZMod N), b) ≠ (0, 0) := fun h => hb (congr_arg Prod.snd h)
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  let u : SL(2, ℤ) → ℂ → ℂ := fun h z => f (mobiusC h z)
  let v : SL(2, ℤ) → ℂ → ℂ := fun h z =>
    epsteinLambda N (rowAction N (0, b) h).1 (rowAction N (0, b) h).2 z (s : ℂ)
  let vX : SL(2, ℤ) → ℂ → ℂ := fun h z =>
    epsteinLambdaX N (rowAction N (0, b) h).1 (rowAction N (0, b) h).2 s z
  let vY : SL(2, ℤ) → ℂ → ℂ := fun h z =>
    epsteinLambdaY N (rowAction N (0, b) h).1 (rowAction N (0, b) h).2 s z
  have hu_smooth : ∀ h : SL(2, ℤ), ContDiffOn ℝ ∞ (u h) {z : ℂ | 0 < z.im} :=
    fun h => contDiffOn_comp_mobiusC hf_smooth h
  have hv_mobius : ∀ h : SL(2, ℤ), ∀ z : ℂ, 0 < z.im →
      v h z = epsteinLambda N 0 b (mobiusC h z) (s : ℂ) := by
    intro h z hz
    exact (epsteinLambda_mobiusC hN h0b h hz (w := (s : ℂ))
      ⟨by simpa using hs0, by intro heq; exact hs1.ne (by exact_mod_cast heq)⟩).symm
  let eθ : ℂ := (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I
  let eπθ : ℂ := (Real.cos (π - θ) : ℂ) + (Real.sin (π - θ) : ℂ) * I
  have heθ_im : 0 < eθ.im := by
    simp only [eθ, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
      Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add]
    exact hsin
  have heπθ_im : 0 < eπθ.im := by
    simp only [eπθ, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
      Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add, Real.sin_pi_sub]
    exact hsin
  have hmobS_ray : ∀ r : ℝ, 0 < r → mobiusC ModularGroup.S ((r : ℂ) * eθ) = ((r⁻¹ : ℝ) : ℂ) * eπθ := by
    intro r hr
    rw [mobiusC_S]
    have hprod : eθ * eπθ = -(1 : ℂ) := by
      dsimp only [eθ, eπθ]
      rw [Real.cos_pi_sub, Real.sin_pi_sub]
      have hsc : ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq θ
      have hI : I * I = -1 := Complex.I_mul_I
      rw [Complex.ofReal_neg]
      linear_combination -hsc + (Real.sin θ : ℂ) ^ 2 * hI
    have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hene : eθ ≠ 0 := fun h => by rw [h, zero_mul] at hprod; norm_num at hprod
    rw [div_eq_iff (mul_ne_zero hrne hene)]
    push_cast
    calc -(1 : ℂ) = ((r : ℂ)⁻¹ * (r : ℂ)) * (eπθ * eθ) := by
          rw [inv_mul_cancel₀ hrne, one_mul, mul_comm, hprod]
      _ = (r : ℂ)⁻¹ * eπθ * ((r : ℂ) * eθ) := by ring
  have hray_d : ∀ (w : ℂ) (φ : ℂ → ℂ) (L : ℂ →L[ℝ] ℂ), HasFDerivAt φ L w →
      HasDerivAt (fun r : ℝ => φ ((r : ℂ) * w)) (L w) (1 : ℝ) := by
    intro w φ L hφ
    have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) * w) w (1 : ℝ) := by
      simpa using (hasDerivAt_id (1 : ℝ)).ofReal_comp.mul_const w
    have hφ' : HasFDerivAt φ L (((1 : ℝ) : ℂ) * w) := by simpa using hφ
    exact hφ'.comp_hasDerivAt (1 : ℝ) h1
  have hray_inv : ∀ (w : ℂ) (φ : ℂ → ℂ) (L : ℂ →L[ℝ] ℂ), HasFDerivAt φ L w →
      HasDerivAt (fun r : ℝ => φ (((r⁻¹ : ℝ) : ℂ) * w)) (-(L w)) (1 : ℝ) := by
    intro w φ L hφ
    have hinv : HasDerivAt (fun r : ℝ => r⁻¹) (-1 : ℝ) (1 : ℝ) := by
      simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
    have h1 : HasDerivAt (fun r : ℝ => ((r⁻¹ : ℝ) : ℂ) * w) (-w) (1 : ℝ) := by
      simpa using hinv.ofReal_comp.mul_const w
    have hφ' : HasFDerivAt φ L ((((1 : ℝ)⁻¹ : ℝ) : ℂ) * w) := by simpa using hφ
    exact (hφ'.comp_hasDerivAt (1 : ℝ) h1).congr_deriv (by simp [map_neg])
  have hu_gS_d := hray_d eθ (u (g * ModularGroup.S)) (fderiv ℝ (u (g * ModularGroup.S)) eθ)
    (((hu_smooth (g * ModularGroup.S)).contDiffAt (hopen.mem_nhds heθ_im)).differentiableAt (by simp)).hasFDerivAt
  have hu_g_d := hray_inv eπθ (u g) (fderiv ℝ (u g) eπθ)
    (((hu_smooth g).contDiffAt (hopen.mem_nhds heπθ_im)).differentiableAt (by simp)).hasFDerivAt
  have hu_ray_ev : (fun r : ℝ => u (g * ModularGroup.S) ((r : ℂ) * eθ)) =ᶠ[𝓝 (1 : ℝ)]
      (fun r : ℝ => u g (((r⁻¹ : ℝ) : ℂ) * eπθ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with r hr
    have hrim : 0 < ((r : ℂ) * eθ).im := by
      simp only [eθ, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, zero_mul]
      exact mul_pos hr hsin
    dsimp only [u]
    rw [mobiusC_mul g ModularGroup.S hrim, hmobS_ray r hr]
  have hu_eq_pt : u (g * ModularGroup.S) eθ = u g eπθ := by
    simpa using hu_ray_ev.self_of_nhds
  have hu_fd_neg : fderiv ℝ (u (g * ModularGroup.S)) eθ eθ = -(fderiv ℝ (u g) eπθ eπθ) :=
    (hu_gS_d.congr_of_eventuallyEq hu_ray_ev.symm).unique hu_g_d
  have hv_gS_fd := hasFDerivAt_epsteinLambda_real hN1
    (rowAction N (0, b) (g * ModularGroup.S)).1 (rowAction N (0, b) (g * ModularGroup.S)).2
    hs0' hs1' heθ_im
  have hv_g_fd := hasFDerivAt_epsteinLambda_real hN1
    (rowAction N (0, b) g).1 (rowAction N (0, b) g).2 hs0' hs1' heπθ_im
  have hv_gS_d := hray_d eθ (v (g * ModularGroup.S)) _ hv_gS_fd
  have hv_g_d := hray_inv eπθ (v g) _ hv_g_fd
  have hv_ray_ev : (fun r : ℝ => v (g * ModularGroup.S) ((r : ℂ) * eθ)) =ᶠ[𝓝 (1 : ℝ)]
      (fun r : ℝ => v g (((r⁻¹ : ℝ) : ℂ) * eπθ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with r hr
    have hrim : 0 < ((r : ℂ) * eθ).im := by
      simp only [eθ, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, zero_mul]
      exact mul_pos hr hsin
    have hrim' : 0 < (((r⁻¹ : ℝ) : ℂ) * eπθ).im := by
      simp only [eπθ, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, zero_mul, Real.sin_pi_sub]
      exact mul_pos (inv_pos.mpr hr) hsin
    rw [hv_mobius _ _ hrim, mobiusC_mul g ModularGroup.S hrim, hmobS_ray r hr,
      ← hv_mobius _ _ hrim']
  have hv_eq_pt : v (g * ModularGroup.S) eθ = v g eπθ := by
    simpa using hv_ray_ev.self_of_nhds
  have hv_fd_neg :
      (Complex.reCLM.smulRight (vX (g * ModularGroup.S) eθ) +
        Complex.imCLM.smulRight (vY (g * ModularGroup.S) eθ)) eθ =
      -((Complex.reCLM.smulRight (vX g eπθ) +
        Complex.imCLM.smulRight (vY g eπθ)) eπθ) :=
    (hv_gS_d.congr_of_eventuallyEq hv_ray_ev.symm).unique hv_g_d
  have hlin_u : ∀ (h : SL(2, ℤ)) (φ : ℝ),
      fderiv ℝ (u h) ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * I)
        ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * I) =
      ((Real.cos φ : ℝ) : ℂ) * fderiv ℝ (u h) ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * I) 1 +
      ((Real.sin φ : ℝ) : ℂ) * fderiv ℝ (u h) ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * I) I := by
    intro h φ
    have hvec : (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * I =
        Real.cos φ • (1 : ℂ) + Real.sin φ • I := by simp [Complex.real_smul]
    conv_lhs => arg 2; rw [hvec]
    rw [map_add, map_smul, map_smul]
    simp [Complex.real_smul]
  have hlin_v : ∀ (h : SL(2, ℤ)) (φ : ℝ),
      (Complex.reCLM.smulRight (vX h ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * I)) +
        Complex.imCLM.smulRight (vY h ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * I)))
        ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * I) =
      ((Real.cos φ : ℝ) : ℂ) * vX h ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * I) +
      ((Real.sin φ : ℝ) : ℂ) * vY h ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * I) := by
    intro h φ
    simp [ContinuousLinearMap.smulRight_apply, Complex.real_smul]
  have hu_fd_exp : ((Real.cos θ : ℝ) : ℂ) * fderiv ℝ (u (g * ModularGroup.S)) eθ 1 +
      ((Real.sin θ : ℝ) : ℂ) * fderiv ℝ (u (g * ModularGroup.S)) eθ I =
      -(((Real.cos (π - θ) : ℝ) : ℂ) * fderiv ℝ (u g) eπθ 1 +
        ((Real.sin (π - θ) : ℝ) : ℂ) * fderiv ℝ (u g) eπθ I) := by
    rw [← hlin_u (g * ModularGroup.S) θ, ← hlin_u g (π - θ)]; exact hu_fd_neg
  have hv_fd_exp : ((Real.cos θ : ℝ) : ℂ) * vX (g * ModularGroup.S) eθ +
      ((Real.sin θ : ℝ) : ℂ) * vY (g * ModularGroup.S) eθ =
      -(((Real.cos (π - θ) : ℝ) : ℂ) * vX g eπθ +
        ((Real.sin (π - θ) : ℝ) : ℂ) * vY g eπθ) := by
    rw [← hlin_v (g * ModularGroup.S) θ, ← hlin_v g (π - θ)]; exact hv_fd_neg
  change ((Real.cos θ : ℝ) : ℂ) * wronskianQ N b s f (g * ModularGroup.S) eθ +
      ((Real.sin θ : ℝ) : ℂ) * wronskianP N b s f (g * ModularGroup.S) eθ =
    -(((Real.cos (π - θ) : ℝ) : ℂ) * wronskianQ N b s f g eπθ +
      ((Real.sin (π - θ) : ℝ) : ℂ) * wronskianP N b s f g eπθ)
  unfold wronskianP wronskianQ
  change ((Real.cos θ : ℝ) : ℂ) * (u (g * ModularGroup.S) eθ * vX (g * ModularGroup.S) eθ -
        fderiv ℝ (u (g * ModularGroup.S)) eθ 1 * v (g * ModularGroup.S) eθ) +
      ((Real.sin θ : ℝ) : ℂ) * (u (g * ModularGroup.S) eθ * vY (g * ModularGroup.S) eθ -
        fderiv ℝ (u (g * ModularGroup.S)) eθ I * v (g * ModularGroup.S) eθ) =
    -(((Real.cos (π - θ) : ℝ) : ℂ) * (u g eπθ * vX g eπθ - fderiv ℝ (u g) eπθ 1 * v g eπθ) +
      ((Real.sin (π - θ) : ℝ) : ℂ) * (u g eπθ * vY g eπθ - fderiv ℝ (u g) eπθ I * v g eπθ))
  rw [hu_eq_pt, hv_eq_pt]
  linear_combination u g eπθ * hv_fd_exp - v g eπθ * hu_fd_exp

/-- Key Green's identity consequence: summing the horizontal Wronskian over `Q = SL(2, ℤ) ⧸ Γ(N)`
and integrating over `[0, N]` at any height `Y > 1` gives identically `0`. -/
private lemma sum_wronskian_period_eq_zero {N : ℕ} [NeZero N]
    [Fintype (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N)]
    (hN : 2 ≤ N) (b : ZMod N) (hb : b ≠ 0)
    {s : ℝ} (hs0 : 1 / 2 < s) (hs1 : s < 1) {f : ℂ → ℂ}
    (hf_smooth : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (hf_inv : ∀ (γ : CongruenceSubgroup.Gamma N) (z : ℍ),
      f (((γ : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (hf_eig : ∀ (z : ℍ),
      (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = (s * (1 - s)) • f (z : ℂ))
    {Y : ℝ} (hY : 1 < Y) :
    ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
      ∫ x in (0 : ℝ)..(N : ℝ),
        wronskianP N b s f (Quotient.out q) ((x : ℂ) + (Y : ℂ) * I) = 0 := by
  have hN1 : 1 ≤ N := by omega
  have : (CongruenceSubgroup.Gamma N).Normal := CongruenceSubgroup.Gamma_normal N
  have hs0' : 0 ≤ s := by linarith
  have hs1' : s ≤ 1 := by linarith
  have h0b : ((0 : ZMod N), b) ≠ (0, 0) := fun h => hb (congr_arg Prod.snd h)
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  let u : SL(2, ℤ) → ℂ → ℂ := fun g z => f (mobiusC g z)
  let v : SL(2, ℤ) → ℂ → ℂ := fun g z =>
    epsteinLambda N (rowAction N (0, b) g).1 (rowAction N (0, b) g).2 z (s : ℂ)
  let vX : SL(2, ℤ) → ℂ → ℂ := fun g z =>
    epsteinLambdaX N (rowAction N (0, b) g).1 (rowAction N (0, b) g).2 s z
  let vY : SL(2, ℤ) → ℂ → ℂ := fun g z =>
    epsteinLambdaY N (rowAction N (0, b) g).1 (rowAction N (0, b) g).2 s z
  let P : SL(2, ℤ) → ℂ → ℂ := wronskianP N b s f
  let Q : SL(2, ℤ) → ℂ → ℂ := wronskianQ N b s f
  have hu_smooth : ∀ g : SL(2, ℤ), ContDiffOn ℝ ∞ (u g) {z : ℂ | 0 < z.im} :=
    fun g => contDiffOn_comp_mobiusC hf_smooth g
  have hu_fderiv_cd : ∀ g : SL(2, ℤ), ContDiffOn ℝ ∞ (fderiv ℝ (u g)) {z : ℂ | 0 < z.im} :=
    fun g z hz => (((hu_smooth g).contDiffAt (hopen.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).contDiffWithinAt
  have hv_mobius : ∀ g : SL(2, ℤ), ∀ z : ℂ, 0 < z.im →
      v g z = epsteinLambda N 0 b (mobiusC g z) (s : ℂ) := by
    intro g z hz
    exact (epsteinLambda_mobiusC hN h0b g hz (w := (s : ℂ))
      ⟨by simpa using hs0, by intro heq; exact hs1.ne (by exact_mod_cast heq)⟩).symm
  have hgreen : ∀ g : SL(2, ℤ),
      (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), P g ((x : ℂ) + (Y : ℂ) * I)) +
      (∫ y in (Real.sqrt 3 / 2 : ℝ)..Y,
        (Q g (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - Q g (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I))) -
      (∫ θ in (π / 3 : ℝ)..(2 * π / 3 : ℝ),
        (((Real.cos θ : ℝ) : ℂ) * Q g ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) +
         ((Real.sin θ : ℝ) : ℂ) * P g ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I))) = 0 :=
    fun g => green_for_pair hN b hs0' hs1' hf_smooth hf_eig g hY
  have hP_rel : ∀ {g₁ g₂ : SL(2, ℤ)}, g₁⁻¹ * g₂ ∈ CongruenceSubgroup.Gamma N →
      ∀ z : ℂ, 0 < z.im → P g₂ z = P g₁ z ∧ Q g₂ z = Q g₁ z := by
    intro g₁ g₂ hrel z hz
    have hu_eq : u g₂ =ᶠ[𝓝 z] u g₁ := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      exact gamma_right_mul_inv hf_inv hrel hw
    have hu_pt : u g₂ z = u g₁ z := hu_eq.self_of_nhds
    have hfd_eq : fderiv ℝ (u g₂) z = fderiv ℝ (u g₁) z := hu_eq.fderiv_eq
    have hra := rowAction_eq_of_gamma_rel (0 : ZMod N) b hrel
    dsimp only [P, Q, wronskianP, wronskianQ]
    change u g₂ z * vY g₂ z - fderiv ℝ (u g₂) z I * v g₂ z =
      u g₁ z * vY g₁ z - fderiv ℝ (u g₁) z I * v g₁ z ∧
      u g₂ z * vX g₂ z - fderiv ℝ (u g₂) z 1 * v g₂ z =
      u g₁ z * vX g₁ z - fderiv ℝ (u g₁) z 1 * v g₁ z
    dsimp only [v, vX, vY]
    rw [hu_pt, hfd_eq, hra]
    exact ⟨rfl, rfl⟩
  have hPQ_T_pow : ∀ (g : SL(2, ℤ)) (k : ℕ) (z : ℂ), 0 < z.im →
      P (g * ModularGroup.T ^ k) z = P g (z + (k : ℂ)) ∧
      Q (g * ModularGroup.T ^ k) z = Q g (z + (k : ℂ)) := by
    intro g k z hz
    have hzk : 0 < (z + (k : ℂ)).im := by simp [hz]
    have hu_eq : u (g * ModularGroup.T ^ k) =ᶠ[𝓝 z] fun w => u g (w + (k : ℂ)) := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      dsimp only [u]
      rw [mobiusC_mul g (ModularGroup.T ^ k) hw, mobiusC_T_pow]
    have hv_eq : v (g * ModularGroup.T ^ k) =ᶠ[𝓝 z] fun w => v g (w + (k : ℂ)) := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      rw [hv_mobius _ _ hw, mobiusC_mul g (ModularGroup.T ^ k) hw, mobiusC_T_pow,
        ← hv_mobius _ _ (by simp [hw])]
    have hu_fd : fderiv ℝ (u (g * ModularGroup.T ^ k)) z = fderiv ℝ (u g) (z + (k : ℂ)) := by
      rw [hu_eq.fderiv_eq]
      have h1 := ((hu_smooth g).contDiffAt (hopen.mem_nhds hzk) |>.differentiableAt (by simp) |>.hasFDerivAt).comp z
        ((hasFDerivAt_id z).add_const (k : ℂ))
      change fderiv ℝ ((u g) ∘ fun w : ℂ => w + (k : ℂ)) z = _
      simpa using h1.fderiv
    have hv_fd : fderiv ℝ (v (g * ModularGroup.T ^ k)) z = fderiv ℝ (v g) (z + (k : ℂ)) := by
      rw [hv_eq.fderiv_eq]
      have hR := hasFDerivAt_epsteinLambda_real hN1
        (rowAction N (0, b) g).1 (rowAction N (0, b) g).2 hs0' hs1' hzk
      have h1 := hR.comp z ((hasFDerivAt_id z).add_const (k : ℂ))
      have h1' : fderiv ℝ (fun w : ℂ => v g (w + (k : ℂ))) z =
          Complex.reCLM.smulRight (vX g (z + (k : ℂ))) +
          Complex.imCLM.smulRight (vY g (z + (k : ℂ))) := by
        change fderiv ℝ ((fun z => epsteinLambda N (rowAction N (0, b) g).1
          (rowAction N (0, b) g).2 z (s : ℂ)) ∘ fun w : ℂ => w + (k : ℂ)) z = _
        simpa using h1.fderiv
      rw [h1', hR.fderiv]
    have hvX_eq : vX (g * ModularGroup.T ^ k) z = vX g (z + (k : ℂ)) := by
      have hL := (hasFDerivAt_epsteinLambda_real hN1 (rowAction N (0, b) (g * ModularGroup.T ^ k)).1
        (rowAction N (0, b) (g * ModularGroup.T ^ k)).2 hs0' hs1' hz).fderiv
      have hR := (hasFDerivAt_epsteinLambda_real hN1 (rowAction N (0, b) g).1
        (rowAction N (0, b) g).2 hs0' hs1' hzk).fderiv
      have h := congr_arg (fun L : ℂ →L[ℝ] ℂ => L 1) hv_fd
      rw [hL, hR] at h
      simpa [ContinuousLinearMap.smulRight_apply] using h
    have hvY_eq : vY (g * ModularGroup.T ^ k) z = vY g (z + (k : ℂ)) := by
      have hL := (hasFDerivAt_epsteinLambda_real hN1 (rowAction N (0, b) (g * ModularGroup.T ^ k)).1
        (rowAction N (0, b) (g * ModularGroup.T ^ k)).2 hs0' hs1' hz).fderiv
      have hR := (hasFDerivAt_epsteinLambda_real hN1 (rowAction N (0, b) g).1
        (rowAction N (0, b) g).2 hs0' hs1' hzk).fderiv
      have h := congr_arg (fun L : ℂ →L[ℝ] ℂ => L I) hv_fd
      rw [hL, hR] at h
      simpa [ContinuousLinearMap.smulRight_apply] using h
    dsimp only [P, Q, wronskianP, wronskianQ]
    change u (g * ModularGroup.T ^ k) z * vY (g * ModularGroup.T ^ k) z -
        fderiv ℝ (u (g * ModularGroup.T ^ k)) z I * v (g * ModularGroup.T ^ k) z =
        u g (z + (k : ℂ)) * vY g (z + (k : ℂ)) - fderiv ℝ (u g) (z + (k : ℂ)) I * v g (z + (k : ℂ)) ∧
      u (g * ModularGroup.T ^ k) z * vX (g * ModularGroup.T ^ k) z -
        fderiv ℝ (u (g * ModularGroup.T ^ k)) z 1 * v (g * ModularGroup.T ^ k) z =
        u g (z + (k : ℂ)) * vX g (z + (k : ℂ)) - fderiv ℝ (u g) (z + (k : ℂ)) 1 * v g (z + (k : ℂ))
    rw [hu_eq.self_of_nhds, hv_eq.self_of_nhds, hu_fd, hvX_eq, hvY_eq]
    exact ⟨rfl, rfl⟩
  have harc_S : ∀ (g : SL(2, ℤ)) (θ : ℝ), 0 < Real.sin θ →
      (((Real.cos θ : ℝ) : ℂ) * Q (g * ModularGroup.S) ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) +
       ((Real.sin θ : ℝ) : ℂ) * P (g * ModularGroup.S) ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I)) =
      -(((Real.cos (π - θ) : ℝ) : ℂ) * Q g ((Real.cos (π - θ) : ℂ) + (Real.sin (π - θ) : ℂ) * I) +
        ((Real.sin (π - θ) : ℝ) : ℂ) * P g ((Real.cos (π - θ) : ℂ) + (Real.sin (π - θ) : ℂ) * I)) :=
    fun g _ hsin => wronskian_arc_S hN b hb hs0 hs1 hf_smooth g hsin
  -- Step 4: Sum `hgreen` over `q : SL(2, ℤ) ⧸ Γ(N)` and cancel sides & arc
  have hsum_green :
      (∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
        ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), P (Quotient.out q) ((x : ℂ) + (Y : ℂ) * I)) +
      (∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
        ∫ y in (Real.sqrt 3 / 2 : ℝ)..Y,
          (Q (Quotient.out q) (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) -
           Q (Quotient.out q) (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I))) -
      (∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
        ∫ θ in (π / 3 : ℝ)..(2 * π / 3 : ℝ),
          (((Real.cos θ : ℝ) : ℂ) * Q (Quotient.out q) ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) +
           ((Real.sin θ : ℝ) : ℂ) * P (Quotient.out q) ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I))) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun q _ => hgreen (Quotient.out q)
  have hout_mul : ∀ (q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N) (h : SL(2, ℤ)),
      (Quotient.out q * h)⁻¹ * Quotient.out (q * QuotientGroup.mk h) ∈ CongruenceSubgroup.Gamma N := by
    intro q h
    have heq : (QuotientGroup.mk (Quotient.out q * h) : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N) =
        QuotientGroup.mk (Quotient.out (q * QuotientGroup.mk h)) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq']
    exact QuotientGroup.eq.mp heq
  have hside_zero :
      (∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
        ∫ y in (Real.sqrt 3 / 2 : ℝ)..Y,
          (Q (Quotient.out q) (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) -
           Q (Quotient.out q) (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I))) = 0 := by
    have hsq3_pos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
    have hsq3_le_Y : Real.sqrt 3 / 2 ≤ Y := by
      have hsq4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have : Real.sqrt 3 / 2 < 1 := by
        have h1 : Real.sqrt 3 < 2 := by
          calc Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
            _ = 2 := hsq4
        linarith
      linarith
    have hsplit : ∀ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
        (∫ y in (Real.sqrt 3 / 2 : ℝ)..Y,
          (Q (Quotient.out q) (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) -
           Q (Quotient.out q) (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I))) =
        (∫ y in (Real.sqrt 3 / 2 : ℝ)..Y, Q (Quotient.out q) (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) -
        (∫ y in (Real.sqrt 3 / 2 : ℝ)..Y, Q (Quotient.out q) (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
      intro q
      have hQ_c : ContinuousOn (Q (Quotient.out q)) {z : ℂ | 0 < z.im} := by
        have hu1 : ContinuousOn (fderiv ℝ (u (Quotient.out q))) {z : ℂ | 0 < z.im} :=
          (hu_fderiv_cd (Quotient.out q)).continuousOn
        have huX : ContinuousOn (fun z => fderiv ℝ (u (Quotient.out q)) z 1) {z : ℂ | 0 < z.im} :=
          (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp_continuousOn hu1
        have hv_c : ContinuousOn (v (Quotient.out q)) {z : ℂ | 0 < z.im} :=
          fun z hz => (continuousAt_epsteinLambda_partials hN1 _ _ hs0' hs1' hz).1.continuousWithinAt
        have hvX_c : ContinuousOn (vX (Quotient.out q)) {z : ℂ | 0 < z.im} :=
          fun z hz => (continuousAt_epsteinLambda_partials hN1 _ _ hs0' hs1' hz).2.1.continuousWithinAt
        exact ((hu_smooth (Quotient.out q)).continuousOn.mul hvX_c).sub (huX.mul hv_c)
      refine intervalIntegral.integral_sub ?_ ?_
      · exact (hQ_c.comp (by fun_prop : Continuous fun y : ℝ => ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I).continuousOn
          (fun y hy => by rw [Set.uIcc_of_le hsq3_le_Y] at hy; simp; linarith [hy.1, hsq3_pos])).intervalIntegrable
      · exact (hQ_c.comp (by fun_prop : Continuous fun y : ℝ => ((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I).continuousOn
          (fun y hy => by rw [Set.uIcc_of_le hsq3_le_Y] at hy; simp; linarith [hy.1, hsq3_pos])).intervalIntegrable
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib]
    have hshift :
        (∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
          ∫ y in (Real.sqrt 3 / 2 : ℝ)..Y, Q (Quotient.out q) (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) =
        ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
          ∫ y in (Real.sqrt 3 / 2 : ℝ)..Y, Q (Quotient.out q) (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) := by
      refine (Fintype.sum_equiv (Equiv.mulRight (QuotientGroup.mk ModularGroup.T)) _ _ fun q => ?_).symm
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le hsq3_le_Y] at hy
      have hypos : 0 < y := lt_of_lt_of_le hsq3_pos hy.1
      have h1 := (hP_rel (hout_mul q ModularGroup.T) (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) (by simp [hypos])).2
      have h2 := (hPQ_T_pow (Quotient.out q) 1 (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) (by simp [hypos])).2
      rw [pow_one] at h2
      have hadd : ((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I + ((1 : ℕ) : ℂ) = ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I := by
        push_cast; ring
      rw [hadd] at h2
      exact (h1.trans h2).symm
    rw [hshift, sub_self]
  have harc_zero :
      (∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
        ∫ θ in (π / 3 : ℝ)..(2 * π / 3 : ℝ),
          (((Real.cos θ : ℝ) : ℂ) * Q (Quotient.out q) ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) +
           ((Real.sin θ : ℝ) : ℂ) * P (Quotient.out q) ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I))) = 0 := by
    let A : (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N) → ℂ := fun q =>
      ∫ θ in (π / 3 : ℝ)..(2 * π / 3 : ℝ),
        (((Real.cos θ : ℝ) : ℂ) * Q (Quotient.out q) ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) +
         ((Real.sin θ : ℝ) : ℂ) * P (Quotient.out q) ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I))
    have hneg : (∑ q, A q) = -(∑ q, A q) := by
      rw [← Finset.sum_neg_distrib]
      refine (Fintype.sum_equiv (Equiv.mulRight (QuotientGroup.mk ModularGroup.S)) _ _ fun q => ?_).symm
      dsimp only [A]
      rw [← intervalIntegral.integral_neg]
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun θ => -(((Real.cos θ : ℝ) : ℂ) * Q (Quotient.out q) ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) +
          ((Real.sin θ : ℝ) : ℂ) * P (Quotient.out q) ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I)))
        π (a := π / 3) (b := 2 * π / 3)
      have hpi1 : π - 2 * π / 3 = π / 3 := by ring
      have hpi2 : π - π / 3 = 2 * π / 3 := by ring
      rw [hpi1, hpi2] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hsin : 0 < Real.sin θ :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hθ.1]) (by linarith [Real.pi_pos, hθ.2])
      have him_pos : 0 < ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I).im := by
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
          Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add]
        exact hsin
      have hrel := hP_rel (hout_mul q ModularGroup.S) ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) him_pos
      rw [Equiv.coe_mulRight, hrel.1, hrel.2]
      exact (harc_S (Quotient.out q) θ hsin).symm
    have h2 : (2 : ℂ) * (∑ q, A q) = 0 := by linear_combination hneg
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have htop_half :
      (∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
        ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), P (Quotient.out q) ((x : ℂ) + (Y : ℂ) * I)) = 0 := by
    rw [hside_zero, harc_zero, add_zero, sub_zero] at hsum_green
    exact hsum_green
  -- Step 5: Average over `q ↦ q * T^k` (`k = 0..N-1`) and shift `[-1/2, N - 1/2]` to `[0, N]`
  have hP_cont_x : ∀ (g : SL(2, ℤ)), Continuous (fun x : ℝ => P g ((x : ℂ) + (Y : ℂ) * I)) := by
    intro g
    have hu1 : ContinuousOn (fderiv ℝ (u g)) {z : ℂ | 0 < z.im} :=
      (hu_fderiv_cd g).continuousOn
    have huY : ContinuousOn (fun z => fderiv ℝ (u g) z I) {z : ℂ | 0 < z.im} :=
      (ContinuousLinearMap.apply ℝ ℂ I).continuous.comp_continuousOn hu1
    have hv_c : ContinuousOn (v g) {z : ℂ | 0 < z.im} :=
      fun z hz => (continuousAt_epsteinLambda_partials hN1 _ _ hs0' hs1' hz).1.continuousWithinAt
    have hvY_c : ContinuousOn (vY g) {z : ℂ | 0 < z.im} :=
      fun z hz => (continuousAt_epsteinLambda_partials hN1 _ _ hs0' hs1' hz).2.2.1.continuousWithinAt
    have hP_c : ContinuousOn (P g) {z : ℂ | 0 < z.im} :=
      ((hu_smooth g).continuousOn.mul hvY_c).sub (huY.mul hv_c)
    rw [← continuousOn_univ]
    exact hP_c.comp (by fun_prop : Continuous fun t : ℝ => (t : ℂ) + (Y : ℂ) * I).continuousOn
      (fun t _ => by simp; linarith)
  have hsum_k : ∀ k : ℕ,
      (∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
        ∫ x in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), P (Quotient.out q) ((x : ℂ) + (Y : ℂ) * I)) = 0 := by
    intro k
    rw [← htop_half]
    refine Fintype.sum_equiv (Equiv.mulRight (QuotientGroup.mk (ModularGroup.T ^ k))) _ _ fun q => ?_
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun x : ℝ => P (Quotient.out q) ((x : ℂ) + (Y : ℂ) * I)) (k : ℝ)
      (a := -1 / 2) (b := 1 / 2)
    have ha : (-1 / 2 : ℝ) + (k : ℝ) = (k : ℝ) - 1 / 2 := by ring
    have hb : (1 / 2 : ℝ) + (k : ℝ) = (k : ℝ) + 1 / 2 := by ring
    rw [ha, hb] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hypos : 0 < ((x : ℂ) + (Y : ℂ) * I).im := by simp; linarith
    have h1 := (hP_rel (hout_mul q (ModularGroup.T ^ k)) ((x : ℂ) + (Y : ℂ) * I) hypos).1
    have h2 := (hPQ_T_pow (Quotient.out q) k ((x : ℂ) + (Y : ℂ) * I) hypos).1
    have hadd : (x : ℂ) + (Y : ℂ) * I + (k : ℂ) = ((x + (k : ℝ) : ℝ) : ℂ) + (Y : ℂ) * I := by
      push_cast; ring
    rw [hadd] at h2
    exact (h1.trans h2).symm
  have hsum_all : (∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
      ∫ x in (-1 / 2 : ℝ)..((N : ℝ) - 1 / 2), P (Quotient.out q) ((x : ℂ) + (Y : ℂ) * I)) = 0 := by
    have h0 : (∑ k ∈ Finset.range N, ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
        ∫ x in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), P (Quotient.out q) ((x : ℂ) + (Y : ℂ) * I)) = 0 :=
      Finset.sum_eq_zero fun k _ => hsum_k k
    rw [Finset.sum_comm] at h0
    have hmerge : ∀ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
        (∑ k ∈ Finset.range N,
          ∫ x in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), P (Quotient.out q) ((x : ℂ) + (Y : ℂ) * I)) =
        ∫ x in (-1 / 2 : ℝ)..((N : ℝ) - 1 / 2), P (Quotient.out q) ((x : ℂ) + (Y : ℂ) * I) := by
      intro q
      have hind : ∀ m : ℕ,
          (∑ k ∈ Finset.range m,
            ∫ x in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), P (Quotient.out q) ((x : ℂ) + (Y : ℂ) * I)) =
          ∫ x in (-1 / 2 : ℝ)..((m : ℝ) - 1 / 2), P (Quotient.out q) ((x : ℂ) + (Y : ℂ) * I) := by
        intro m
        induction m with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_sub]
          have h12 : (-1 / 2 : ℝ) = -(1 / 2 : ℝ) := by ring
          rw [h12, intervalIntegral.integral_same]
        | succ m ihm =>
          rw [Finset.sum_range_succ, ihm]
          have h1 := intervalIntegral.integral_add_adjacent_intervals
            ((hP_cont_x (Quotient.out q)).intervalIntegrable (μ := volume) (-1 / 2) ((m : ℝ) - 1 / 2))
            ((hP_cont_x (Quotient.out q)).intervalIntegrable (μ := volume) ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2))
          have hcast : ((m + 1 : ℕ) : ℝ) - 1 / 2 = (m : ℝ) + 1 / 2 := by push_cast; ring
          rw [hcast]; exact h1
      exact hind N
    simp_rw [hmerge] at h0
    exact h0
  rw [← hsum_all]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hper : Function.Periodic (fun x : ℝ => P (Quotient.out q) ((x : ℂ) + (Y : ℂ) * I)) (N : ℝ) := by
    intro x
    have hypos : 0 < ((x : ℂ) + (Y : ℂ) * I).im := by simp; linarith
    have hTN : (Quotient.out q)⁻¹ * (Quotient.out q * ModularGroup.T ^ N) ∈ CongruenceSubgroup.Gamma N := by
      simpa using T_pow_mem_gamma N
    have h1 := (hP_rel hTN ((x : ℂ) + (Y : ℂ) * I) hypos).1
    have h2 := (hPQ_T_pow (Quotient.out q) N ((x : ℂ) + (Y : ℂ) * I) hypos).1
    have hadd : (x : ℂ) + (Y : ℂ) * I + (N : ℂ) = ((x + (N : ℝ) : ℝ) : ℂ) + (Y : ℂ) * I := by
      push_cast; ring
    rw [hadd] at h2
    exact h2.symm.trans h1
  have hshift := hper.intervalIntegral_add_eq 0 (-1 / 2)
  have h0N : (0 : ℝ) + (N : ℝ) = (N : ℝ) := zero_add _
  have h1N : (-1 / 2 : ℝ) + (N : ℝ) = (N : ℝ) - 1 / 2 := by ring
  rw [h0N, h1N] at hshift
  exact hshift

end GreenIdentity

/- ==========================================================================
   Section 5: Smooth bump average (`Y → ∞`) isolating the zero-mode Wronskian
   ========================================================================== -/

section BumpAverage

/-- Compactly supported `C¹` polynomial bump on `[1, 2]` with `∫_1^2 bumpEta = 1`. -/
private def bumpEta (t : ℝ) : ℝ :=
  30 * (t - 1) ^ 2 * (2 - t) ^ 2

private def bumpEtaDeriv (t : ℝ) : ℝ :=
  60 * (t - 1) * (2 - t) * (3 - 2 * t)

private lemma bumpEta_one : bumpEta 1 = 0 := by simp [bumpEta]
private lemma bumpEta_two : bumpEta 2 = 0 := by simp [bumpEta]

private lemma hasDerivAt_bumpEta (t : ℝ) : HasDerivAt bumpEta (bumpEtaDeriv t) t := by
  unfold bumpEta bumpEtaDeriv
  have h1 : HasDerivAt (fun x : ℝ => (x - 1) ^ 2) (2 * (t - 1)) t := by
    have h := ((hasDerivAt_id t).sub_const 1).fun_pow 2
    refine h.congr_deriv ?_; simp only [id_eq]; ring
  have h2 : HasDerivAt (fun x : ℝ => (2 - x) ^ 2) (-(2 * (2 - t))) t := by
    have h := ((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t)).fun_pow 2
    refine h.congr_deriv ?_; simp only [Pi.sub_apply, id_eq]; ring
  have h3 := (h1.const_mul (30 : ℝ)).mul h2
  refine h3.congr_deriv ?_; ring

private lemma integral_bumpEta : (∫ t in (1 : ℝ)..(2 : ℝ), bumpEta t) = 1 := by
  let F : ℝ → ℝ := fun t => 30 * ((t - 1) ^ 3 / 3 - (t - 1) ^ 4 / 2 + (t - 1) ^ 5 / 5)
  have hF : ∀ t ∈ Set.uIcc (1 : ℝ) 2, HasDerivAt F (bumpEta t) t := by
    intro t _
    unfold F bumpEta
    have h3 : HasDerivAt (fun x : ℝ => (x - 1) ^ 3 / 3) ((t - 1) ^ 2) t := by
      have h := (((hasDerivAt_id t).sub_const 1).fun_pow 3).div_const 3
      refine h.congr_deriv ?_; simp only [id_eq]; ring
    have h4 : HasDerivAt (fun x : ℝ => (x - 1) ^ 4 / 2) (2 * (t - 1) ^ 3) t := by
      have h := (((hasDerivAt_id t).sub_const 1).fun_pow 4).div_const 2
      refine h.congr_deriv ?_; simp only [id_eq]; ring
    have h5 : HasDerivAt (fun x : ℝ => (x - 1) ^ 5 / 5) ((t - 1) ^ 4) t := by
      have h := (((hasDerivAt_id t).sub_const 1).fun_pow 5).div_const 5
      refine h.congr_deriv ?_; simp only [id_eq]; ring
    refine (((h3.sub h4).add h5).const_mul 30).congr_deriv ?_; ring
  have hint : IntervalIntegrable bumpEta volume 1 2 :=
    (by unfold bumpEta; fun_prop : Continuous bumpEta).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  dsimp only [F]; norm_num

private lemma abs_bumpEta_le {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    |bumpEta t| ≤ 30 := by
  unfold bumpEta
  rw [abs_of_nonneg (by positivity)]
  have h1 : (t - 1) ^ 2 ≤ 1 := by nlinarith
  have h2 : (2 - t) ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (t - 1), sq_nonneg (2 - t)]

private lemma abs_bumpEtaDeriv_le {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    |bumpEtaDeriv t| ≤ 60 := by
  unfold bumpEtaDeriv
  have h1 : 0 ≤ t - 1 := by linarith
  have h2 : 0 ≤ 2 - t := by linarith
  have h3 : |3 - 2 * t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hprod : (t - 1) * (2 - t) ≤ 1 := by nlinarith
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 60),
    abs_of_nonneg h1, abs_of_nonneg h2]
  nlinarith [mul_nonneg h1 h2]

/-- Finite `L²` strip integral over `[0, N] × (1, ∞)` for `f ∘ mobiusC g`. -/
private lemma lintegral_period_strip_lt_top {N : ℕ} {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (hL2 : ∀ g : SL(2, ℤ),
      IntegrableOn (fun z : ℍ => ‖f ((g • z : ℍ) : ℂ)‖ ^ 2) ModularGroup.fd)
    (g : SL(2, ℤ)) :
    ∫⁻ p : ℝ × ℝ in (Set.Icc (0 : ℝ) (N : ℝ) ×ˢ Set.Ioi (1 : ℝ)),
      ENNReal.ofReal (‖f (mobiusC g ((p.1 : ℂ) + (p.2 : ℂ) * I))‖ ^ 2 / p.2 ^ 2) < ⊤ := by
  have hstrip_k : ∀ k : ℕ,
      ∫⁻ p : ℝ × ℝ in (Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) ×ˢ Set.Ioi (1 : ℝ)),
        ENNReal.ofReal (‖f (mobiusC g ((p.1 : ℂ) + (p.2 : ℂ) * I))‖ ^ 2 / p.2 ^ 2) < ⊤ := by
    intro k
    let gk : SL(2, ℤ) := g * ModularGroup.T ^ k
    have hL2k : IntegrableOn (fun z : ℍ => ‖f (mobiusC gk (z : ℂ))‖ ^ 2) ModularGroup.fd := by
      refine (hL2 gk).congr_fun (fun z _ => ?_) (by
        have h1 : IsClosed {z : ℍ | 1 ≤ Complex.normSq (z : ℂ)} :=
          isClosed_le continuous_const (Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe)
        have h2 : IsClosed {z : ℍ | |(z : ℂ).re| ≤ 1 / 2} :=
          isClosed_le (continuous_abs.comp (Complex.continuous_re.comp UpperHalfPlane.continuous_coe))
            continuous_const
        exact (h1.inter h2).measurableSet)
      rw [mobiusC_eq_smul]
    have hfin := lintegral_strip_lt_top (contDiffOn_comp_mobiusC hf gk).continuousOn hL2k
    have hshift_mob : ∀ (x y : ℝ), 0 < y →
        f (mobiusC gk ((x : ℂ) + (y : ℂ) * I)) =
          f (mobiusC g (((x + (k : ℝ) : ℝ) : ℂ) + (y : ℂ) * I)) := by
      intro x y hy
      have hz_im : 0 < ((x : ℂ) + (y : ℂ) * I).im := by simp [hy]
      rw [mobiusC_mul g (ModularGroup.T ^ k) hz_im, mobiusC_T_pow]
      congr 2; push_cast; ring
    let sh : ℝ × ℝ ≃ᵐ ℝ × ℝ := (MeasurableEquiv.addRight (k : ℝ)).prodCongr (MeasurableEquiv.refl ℝ)
    have hsh : ∀ p : ℝ × ℝ, sh p = (p.1 + (k : ℝ), p.2) := fun _ => rfl
    have hmp : MeasurePreserving sh volume volume :=
      (measurePreserving_add_right volume (k : ℝ)).prod (MeasurePreserving.id volume)
    have himg : sh '' (Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Set.Ioi (1 : ℝ)) =
        Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) ×ˢ Set.Ioi (1 : ℝ) := by
      ext ⟨a, b⟩
      simp only [Set.mem_image, Set.mem_prod, Set.mem_Icc, Set.mem_Ioi, hsh, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨x, y⟩, ⟨⟨hx1, hx2⟩, hy⟩, rfl, rfl⟩
        exact ⟨⟨by linarith, by linarith⟩, hy⟩
      · rintro ⟨⟨ha1, ha2⟩, hb⟩
        exact ⟨(a - (k : ℝ), b), ⟨⟨by linarith, by linarith⟩, hb⟩, by ring, rfl⟩
    rw [← himg, ← hmp.setLIntegral_comp_emb sh.measurableEmbedding]
    refine lt_of_le_of_lt (le_of_eq ?_) hfin
    refine setLIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Ioi) fun p hp => ?_
    have hy : 0 < p.2 := lt_trans zero_lt_one hp.2
    rw [hsh p, ← hshift_mob p.1 p.2 hy]
  have hcov : Set.Icc (0 : ℝ) (N : ℝ) ×ˢ Set.Ioi (1 : ℝ) ⊆
      ⋃ k ∈ Finset.range (N + 1), Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) ×ˢ Set.Ioi (1 : ℝ) := by
    rintro ⟨x, y⟩ ⟨⟨hx0, hxN⟩, hy⟩
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_prod, Set.mem_Icc, Set.mem_Ioi]
    let k : ℕ := Nat.floor (x + 1 / 2)
    have hk_le : (k : ℝ) ≤ x + 1 / 2 := Nat.floor_le (by linarith)
    have hk_lt : x + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one (x + 1 / 2)
    have hk_bound : k < N + 1 := by
      have h1 : (k : ℝ) < (N : ℝ) + 1 := by linarith
      exact_mod_cast h1
    exact ⟨k, hk_bound, ⟨by linarith, by linarith⟩, hy⟩
  have hbiUnion_le : ∀ (S : Finset ℕ),
      ∫⁻ p in ⋃ k ∈ S, Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) ×ˢ Set.Ioi (1 : ℝ),
        ENNReal.ofReal (‖f (mobiusC g ((p.1 : ℂ) + (p.2 : ℂ) * I))‖ ^ 2 / p.2 ^ 2) ≤
      ∑ k ∈ S, ∫⁻ p in Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) ×ˢ Set.Ioi (1 : ℝ),
        ENNReal.ofReal (‖f (mobiusC g ((p.1 : ℂ) + (p.2 : ℂ) * I))‖ ^ 2 / p.2 ^ 2) := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
      exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)
  calc ∫⁻ p in (Set.Icc (0 : ℝ) (N : ℝ) ×ˢ Set.Ioi (1 : ℝ)),
          ENNReal.ofReal (‖f (mobiusC g ((p.1 : ℂ) + (p.2 : ℂ) * I))‖ ^ 2 / p.2 ^ 2)
      ≤ ∫⁻ p in ⋃ k ∈ Finset.range (N + 1),
          Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) ×ˢ Set.Ioi (1 : ℝ),
          ENNReal.ofReal (‖f (mobiusC g ((p.1 : ℂ) + (p.2 : ℂ) * I))‖ ^ 2 / p.2 ^ 2) :=
        lintegral_mono_set hcov
    _ ≤ ∑ k ∈ Finset.range (N + 1),
          ∫⁻ p in Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) ×ˢ Set.Ioi (1 : ℝ),
            ENNReal.ofReal (‖f (mobiusC g ((p.1 : ℂ) + (p.2 : ℂ) * I))‖ ^ 2 / p.2 ^ 2) :=
        hbiUnion_le _
    _ < ⊤ := ENNReal.sum_lt_top.mpr fun k _ => hstrip_k k

/-- Differentiation under the integral sign for `constTerm N u`. -/
private lemma hasDerivAt_constTerm_eq_integral {N : ℕ} {u : ℂ → ℂ}
    (hu : ContDiffOn ℝ ∞ u {z : ℂ | 0 < z.im}) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (constTerm N u) (∫ x in (0 : ℝ)..(N : ℝ), fderiv ℝ u ((x : ℂ) + (y : ℂ) * I) I) y := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hu1_cd : ContDiffOn ℝ ∞ (fderiv ℝ u) {z : ℂ | 0 < z.im} :=
    fun z hz => ((hu.contDiffAt (hopen.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).contDiffWithinAt
  have hu1_c : ContinuousOn (fun z => fderiv ℝ u z I) {z : ℂ | 0 < z.im} :=
    (ContinuousLinearMap.apply ℝ ℂ I).continuous.comp_continuousOn hu1_cd.continuousOn
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (N : ℝ) ×ˢ Set.Icc (y / 2) (3 * y / 2)
  have hK_cont : ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ u ((p.1 : ℂ) + (p.2 : ℂ) * I) I) K :=
    hu1_c.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I).continuousOn
      fun p hp => by simp; linarith [hp.2.1]
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK_cont
  have hball_sub : ∀ t ∈ Metric.ball y (y / 2), t ∈ Set.Icc (y / 2) (3 * y / 2) := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    exact ⟨by linarith, by linarith⟩
  have hF_meas : ∀ᶠ (t : ℝ) in 𝓝 y, AEStronglyMeasurable (fun x : ℝ => u ((x : ℂ) + (t : ℂ) * I))
      (volume.restrict (Set.uIoc (0 : ℝ) (N : ℝ))) := by
    filter_upwards [Metric.ball_mem_nhds y (half_pos hy)] with t ht
    have htpos : 0 < t := by linarith [(hball_sub t ht).1]
    exact (continuousOn_univ.mp (hu.continuousOn.comp
      (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + (t : ℂ) * I).continuousOn
      (fun x _ => by simp [htpos]))).aestronglyMeasurable
  have hF_int : IntervalIntegrable (fun x : ℝ => u ((x : ℂ) + (y : ℂ) * I)) volume 0 (N : ℝ) :=
    (hu.continuousOn.comp (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + (y : ℂ) * I).continuousOn
      (fun x _ => by simp [hy])).intervalIntegrable
  have hF'_meas : AEStronglyMeasurable (fun x : ℝ => fderiv ℝ u ((x : ℂ) + (y : ℂ) * I) I)
      (volume.restrict (Set.uIoc (0 : ℝ) (N : ℝ))) :=
    (continuousOn_univ.mp (hu1_c.comp
      (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + (y : ℂ) * I).continuousOn
      (fun x _ => by simp [hy]))).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂volume, x ∈ Set.uIoc (0 : ℝ) (N : ℝ) →
      ∀ t ∈ Metric.ball y (y / 2), ‖fderiv ℝ u ((x : ℂ) + (t : ℂ) * I) I‖ ≤ M := by
    refine ae_of_all _ fun x hx t ht => ?_
    rw [Set.uIoc_of_le (Nat.cast_nonneg N)] at hx
    exact hM (x, t) ⟨⟨hx.1.le, hx.2⟩, hball_sub t ht⟩
  have hderiv : ∀ᵐ x ∂volume, x ∈ Set.uIoc (0 : ℝ) (N : ℝ) →
      ∀ t ∈ Metric.ball y (y / 2),
        HasDerivAt (fun r : ℝ => u ((x : ℂ) + (r : ℂ) * I))
          (fderiv ℝ u ((x : ℂ) + (t : ℂ) * I) I) t := by
    refine ae_of_all _ fun x _ t ht => ?_
    have htpos : 0 < t := by linarith [(hball_sub t ht).1]
    have hz : 0 < ((x : ℂ) + (t : ℂ) * I).im := by simp [htpos]
    have hline : HasDerivAt (fun r : ℝ => (x : ℂ) + (r : ℂ) * I) I t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (x : ℂ)
    exact ((hu.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hline
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds y (half_pos hy)) hF_meas hF_int hF'_meas hbound
    intervalIntegrable_const hderiv).2

/-- Decomposition of `∫_0^N wronskianP dx` into the constant zero-mode Wronskian plus the `K`-mode tail. -/
private lemma wronskian_zero_mode_split {N : ℕ} (hN : 1 ≤ N) (b : ZMod N) {s : ℝ}
    (hs0 : 1 / 2 < s) (hs1 : s < 1) {f : ℂ → ℂ}
    (hf_smooth : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (g : SL(2, ℤ))
    (hconst : ∀ y : ℝ, 0 < y →
      constTerm N (fun z => f (mobiusC g z)) y = cuspCoeff N f g * ((y ^ (1 - s) : ℝ) : ℂ))
    {Y : ℝ} (hY : 1 < Y) :
    let a_g := (rowAction N (0, b) g).1
    let b_g := (rowAction N (0, b) g).2
    (∫ x in (0 : ℝ)..(N : ℝ), wronskianP N b s f g ((x : ℂ) + (Y : ℂ) * I)) =
      ((2 * s - 1 : ℝ) : ℂ) * epsteinC1 N a_g b_g (s : ℂ) * cuspCoeff N f g +
      ∫ x in (0 : ℝ)..(N : ℝ),
        (f (mobiusC g ((x : ℂ) + (Y : ℂ) * I)) * epsteinKY N a_g b_g s ((x : ℂ) + (Y : ℂ) * I) -
         fderiv ℝ (f ∘ mobiusC g) ((x : ℂ) + (Y : ℂ) * I) I *
           epsteinK N a_g b_g ((x : ℂ) + (Y : ℂ) * I) (s : ℂ)) := by
  intro a_g b_g
  have hYpos : 0 < Y := lt_trans zero_lt_one hY
  have hs0' : 0 ≤ s := by linarith
  have hs1' : s ≤ 1 := by linarith
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  let u : ℂ → ℂ := f ∘ mobiusC g
  have hu_smooth : ContDiffOn ℝ ∞ u {z : ℂ | 0 < z.im} := contDiffOn_comp_mobiusC hf_smooth g
  have hu_c : Continuous (fun x : ℝ => u ((x : ℂ) + (Y : ℂ) * I)) :=
    continuousOn_univ.mp (hu_smooth.continuousOn.comp
      (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + (Y : ℂ) * I).continuousOn
      (fun x _ => by simp [hYpos]))
  have hu1_cd : ContDiffOn ℝ ∞ (fderiv ℝ u) {z : ℂ | 0 < z.im} :=
    fun z hz => ((hu_smooth.contDiffAt (hopen.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).contDiffWithinAt
  have huY_c : Continuous (fun x : ℝ => fderiv ℝ u ((x : ℂ) + (Y : ℂ) * I) I) :=
    continuousOn_univ.mp (((ContinuousLinearMap.apply ℝ ℂ I).continuous.comp_continuousOn
      hu1_cd.continuousOn).comp
      (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + (Y : ℂ) * I).continuousOn
      (fun x _ => by simp [hYpos]))
  have hK_c : Continuous (fun x : ℝ => epsteinK N a_g b_g ((x : ℂ) + (Y : ℂ) * I) (s : ℂ)) := by
    have hL_c : ContinuousOn (fun z => epsteinLambda N a_g b_g z (s : ℂ)) {z : ℂ | 0 < z.im} :=
      fun z hz => (continuousAt_epsteinLambda_partials hN a_g b_g hs0' hs1' hz).1.continuousWithinAt
    have heq : (fun x : ℝ => epsteinK N a_g b_g ((x : ℂ) + (Y : ℂ) * I) (s : ℂ)) =
        fun x : ℝ => epsteinLambda N a_g b_g ((x : ℂ) + (Y : ℂ) * I) (s : ℂ) -
          epsteinC1 N a_g b_g (s : ℂ) * ((Y : ℂ) ^ (s : ℂ)) -
          epsteinC2 N a_g (s : ℂ) * ((Y : ℂ) ^ (1 - (s : ℂ))) := by
      ext x; simp [epsteinLambda]; ring
    rw [heq]
    exact ((continuousOn_univ.mp (hL_c.comp
      (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + (Y : ℂ) * I).continuousOn
      (fun x _ => by simp [hYpos]))).sub continuous_const).sub continuous_const
  have hKY_c : Continuous (fun x : ℝ => epsteinKY N a_g b_g s ((x : ℂ) + (Y : ℂ) * I)) := by
    have hLY_c : ContinuousOn (epsteinLambdaY N a_g b_g s) {z : ℂ | 0 < z.im} :=
      fun z hz => (continuousAt_epsteinLambda_partials hN a_g b_g hs0' hs1' hz).2.2.1.continuousWithinAt
    have heq : (fun x : ℝ => epsteinKY N a_g b_g s ((x : ℂ) + (Y : ℂ) * I)) =
        fun x : ℝ => epsteinLambdaY N a_g b_g s ((x : ℂ) + (Y : ℂ) * I) -
          epsteinC1 N a_g b_g (s : ℂ) * (((s * Y ^ (s - 1) : ℝ) : ℂ)) -
          epsteinC2 N a_g (s : ℂ) * ((((1 - s) * Y ^ (-s) : ℝ) : ℂ)) := by
      ext x; simp [epsteinLambdaY]; ring
    rw [heq]
    exact ((continuousOn_univ.mp (hLY_c.comp
      (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + (Y : ℂ) * I).continuousOn
      (fun x _ => by simp [hYpos]))).sub continuous_const).sub continuous_const
  -- Evaluate `∫_0^N u` and `∫_0^N u_y`
  have hint_u : (∫ x in (0 : ℝ)..(N : ℝ), u ((x : ℂ) + (Y : ℂ) * I)) =
      cuspCoeff N f g * ((Y ^ (1 - s) : ℝ) : ℂ) := hconst Y hYpos
  have hint_uY : (∫ x in (0 : ℝ)..(N : ℝ), fderiv ℝ u ((x : ℂ) + (Y : ℂ) * I) I) =
      cuspCoeff N f g * (((1 - s) * Y ^ (-s) : ℝ) : ℂ) := by
    have hd1 := hasDerivAt_constTerm_eq_integral (N := N) hu_smooth hYpos
    have hd2 : HasDerivAt (fun y : ℝ => cuspCoeff N f g * ((y ^ (1 - s) : ℝ) : ℂ))
        (cuspCoeff N f g * (((1 - s) * Y ^ (-s) : ℝ) : ℂ)) Y := by
      have hr : HasDerivAt (fun y : ℝ => y ^ (1 - s)) ((1 - s) * Y ^ (-s)) Y := by
        simpa [sub_sub_cancel_left] using Real.hasDerivAt_rpow_const (p := 1 - s) (Or.inl hYpos.ne')
      exact hr.ofReal_comp.const_mul (cuspCoeff N f g)
    have hev : constTerm N u =ᶠ[𝓝 Y] fun y : ℝ => cuspCoeff N f g * ((y ^ (1 - s) : ℝ) : ℂ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hYpos] with y hy
      exact hconst y hy
    exact (hd1.congr_of_eventuallyEq hev.symm).unique hd2
  -- Expand `wronskianP` into zero-mode + `K`-mode
  let cY1 : ℂ := epsteinC1 N a_g b_g (s : ℂ) * (((s * Y ^ (s - 1) : ℝ) : ℂ)) +
    epsteinC2 N a_g (s : ℂ) * ((((1 - s) * Y ^ (-s) : ℝ) : ℂ))
  let cY0 : ℂ := epsteinC1 N a_g b_g (s : ℂ) * ((Y ^ s : ℝ) : ℂ) +
    epsteinC2 N a_g (s : ℂ) * ((Y ^ (1 - s) : ℝ) : ℂ)
  have hpoint : ∀ x : ℝ, wronskianP N b s f g ((x : ℂ) + (Y : ℂ) * I) =
      (u ((x : ℂ) + (Y : ℂ) * I) * cY1 - fderiv ℝ u ((x : ℂ) + (Y : ℂ) * I) I * cY0) +
      (u ((x : ℂ) + (Y : ℂ) * I) * epsteinKY N a_g b_g s ((x : ℂ) + (Y : ℂ) * I) -
       fderiv ℝ u ((x : ℂ) + (Y : ℂ) * I) I * epsteinK N a_g b_g ((x : ℂ) + (Y : ℂ) * I) (s : ℂ)) := by
    intro x
    have h1s : (1 : ℂ) - (s : ℂ) = ((1 - s : ℝ) : ℂ) := by push_cast; ring
    have hcp1 : ((Y : ℂ) ^ (s : ℂ)) = ((Y ^ s : ℝ) : ℂ) := (Complex.ofReal_cpow hYpos.le s).symm
    have hcp2 : ((Y : ℂ) ^ (1 - (s : ℂ))) = ((Y ^ (1 - s) : ℝ) : ℂ) := by
      rw [h1s]; exact (Complex.ofReal_cpow hYpos.le (1 - s)).symm
    unfold wronskianP epsteinLambda epsteinLambdaY
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
      Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add, hcp1, hcp2,
      u, Function.comp_apply]
    dsimp only [a_g, b_g, cY1, cY0]
    ring
  simp_rw [hpoint]
  have hi_zero : IntervalIntegrable
      (fun x : ℝ => u ((x : ℂ) + (Y : ℂ) * I) * cY1 - fderiv ℝ u ((x : ℂ) + (Y : ℂ) * I) I * cY0)
      volume 0 (N : ℝ) :=
    ((hu_c.mul continuous_const).sub (huY_c.mul continuous_const)).intervalIntegrable _ _
  have hi_K : IntervalIntegrable
      (fun x : ℝ => u ((x : ℂ) + (Y : ℂ) * I) * epsteinKY N a_g b_g s ((x : ℂ) + (Y : ℂ) * I) -
        fderiv ℝ u ((x : ℂ) + (Y : ℂ) * I) I * epsteinK N a_g b_g ((x : ℂ) + (Y : ℂ) * I) (s : ℂ))
      volume 0 (N : ℝ) :=
    ((hu_c.mul hKY_c).sub (huY_c.mul hK_c)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi_zero hi_K]
  congr 1
  have hi_u1 : IntervalIntegrable (fun x : ℝ => u ((x : ℂ) + (Y : ℂ) * I) * cY1) volume 0 (N : ℝ) :=
    (hu_c.mul continuous_const).intervalIntegrable _ _
  have hi_uY0 : IntervalIntegrable (fun x : ℝ => fderiv ℝ u ((x : ℂ) + (Y : ℂ) * I) I * cY0) volume 0 (N : ℝ) :=
    (huY_c.mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi_u1 hi_uY0,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, hint_u, hint_uY]
  have hpow1 : Y ^ (1 - s) * Y ^ (s - 1) = 1 := by
    rw [← Real.rpow_add hYpos, show (1 - s) + (s - 1) = 0 by ring, Real.rpow_zero]
  have hpow2 : Y ^ (-s) * Y ^ s = 1 := by
    rw [← Real.rpow_add hYpos]; simp
  have hpow1C : ((Y ^ (1 - s) : ℝ) : ℂ) * ((Y ^ (s - 1) : ℝ) : ℂ) = 1 := by exact_mod_cast hpow1
  have hpow2C : ((Y ^ (-s) : ℝ) : ℂ) * ((Y ^ s : ℝ) : ℂ) = 1 := by exact_mod_cast hpow2
  dsimp only [cY1, cY0]
  push_cast
  linear_combination (epsteinC1 N a_g b_g (s : ℂ) * cuspCoeff N f g * (s : ℂ)) * hpow1C -
    (epsteinC1 N a_g b_g (s : ℂ) * cuspCoeff N f g * (1 - (s : ℂ))) * hpow2C

/-- 1D integration-by-parts identity moving `∂_y` from `u` onto `η_R * K` on `[R, 2R]`. -/
private lemma bump_K_ibp_eq {N : ℕ} (hN : 1 ≤ N) (a b : ZMod N) {s : ℝ}
    (hs0 : 1 / 2 < s) (hs1 : s < 1) {u : ℂ → ℂ}
    (hu_smooth : ContDiffOn ℝ ∞ u {z : ℂ | 0 < z.im})
    {R : ℝ} (hR : 2 ≤ R) :
    let η : ℝ → ℝ := fun Y => R⁻¹ * bumpEta (Y / R)
    let η' : ℝ → ℝ := fun Y => R⁻¹ * R⁻¹ * bumpEtaDeriv (Y / R)
    (∫ Y in R..(2 * R), ((η Y : ℝ) : ℂ) *
      ∫ x in (0 : ℝ)..(N : ℝ),
        (u ((x : ℂ) + (Y : ℂ) * I) * epsteinKY N a b s ((x : ℂ) + (Y : ℂ) * I) -
         fderiv ℝ u ((x : ℂ) + (Y : ℂ) * I) I * epsteinK N a b ((x : ℂ) + (Y : ℂ) * I) (s : ℂ))) =
    ∫ Y in R..(2 * R), ∫ x in (0 : ℝ)..(N : ℝ),
      u ((x : ℂ) + (Y : ℂ) * I) *
        (((2 * η Y : ℝ) : ℂ) * epsteinKY N a b s ((x : ℂ) + (Y : ℂ) * I) +
         ((η' Y : ℝ) : ℂ) * epsteinK N a b ((x : ℂ) + (Y : ℂ) * I) (s : ℂ)) := by
  intro η η'
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hs0' : 0 ≤ s := by linarith
  have hs1' : s ≤ 1 := by linarith
  have hRpos : 0 < R := by linarith
  have hR_le : R ≤ 2 * R := by linarith
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hu1_cd : ContDiffOn ℝ ∞ (fderiv ℝ u) {z : ℂ | 0 < z.im} :=
    fun z hz => ((hu_smooth.contDiffAt (hopen.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).contDiffWithinAt
  have hu1_c : ContinuousOn (fun z => fderiv ℝ u z I) {z : ℂ | 0 < z.im} :=
    (ContinuousLinearMap.apply ℝ ℂ I).continuous.comp_continuousOn hu1_cd.continuousOn
  have hK_c : ContinuousOn (fun z => epsteinK N a b z (s : ℂ)) {z : ℂ | 0 < z.im} := by
    intro z hz
    have hL := (continuousAt_epsteinLambda_partials hN a b hs0' hs1' hz).1
    have h1 : ContinuousAt (fun w : ℂ => epsteinC1 N a b (s : ℂ) * ((w.im : ℂ) ^ (s : ℂ))) z := by
      have hev : (fun w : ℂ => ((w.im : ℂ) ^ (s : ℂ))) =ᶠ[𝓝 z] fun w => ((w.im ^ s : ℝ) : ℂ) := by
        filter_upwards [hopen.mem_nhds hz] with w hw; exact (Complex.ofReal_cpow hw.le s).symm
      exact continuousAt_const.mul
        ((Complex.continuous_ofReal.continuousAt.comp
          ((Real.continuousAt_rpow_const z.im s (Or.inl hz.ne')).comp Complex.continuous_im.continuousAt)).congr hev.symm)
    have h2 : ContinuousAt (fun w : ℂ => epsteinC2 N a (s : ℂ) * ((w.im : ℂ) ^ (1 - (s : ℂ)))) z := by
      have hev : (fun w : ℂ => ((w.im : ℂ) ^ (1 - (s : ℂ)))) =ᶠ[𝓝 z] fun w => ((w.im ^ (1 - s) : ℝ) : ℂ) := by
        filter_upwards [hopen.mem_nhds hz] with w hw
        have h1s : (1 : ℂ) - (s : ℂ) = ((1 - s : ℝ) : ℂ) := by push_cast; ring
        rw [h1s]; exact (Complex.ofReal_cpow hw.le (1 - s)).symm
      exact continuousAt_const.mul
        ((Complex.continuous_ofReal.continuousAt.comp
          ((Real.continuousAt_rpow_const z.im (1 - s) (Or.inl hz.ne')).comp Complex.continuous_im.continuousAt)).congr hev.symm)
    have heq : (fun w : ℂ => epsteinK N a b w (s : ℂ)) =
        fun w : ℂ => epsteinLambda N a b w (s : ℂ) -
          epsteinC1 N a b (s : ℂ) * ((w.im : ℂ) ^ (s : ℂ)) -
          epsteinC2 N a (s : ℂ) * ((w.im : ℂ) ^ (1 - (s : ℂ))) := by
      ext w; simp [epsteinLambda]; ring
    rw [heq]
    exact ((hL.sub h1).sub h2).continuousWithinAt
  have hKY_c : ContinuousOn (epsteinKY N a b s) {z : ℂ | 0 < z.im} := by
    intro z hz
    have hLY := (continuousAt_epsteinLambda_partials hN a b hs0' hs1' hz).2.2.1
    have h1 : ContinuousAt (fun w : ℂ => epsteinC1 N a b (s : ℂ) * (((s * w.im ^ (s - 1) : ℝ) : ℂ))) z :=
      continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.mul ((Real.continuousAt_rpow_const z.im (s - 1) (Or.inl hz.ne')).comp
          Complex.continuous_im.continuousAt)))
    have h2 : ContinuousAt (fun w : ℂ => epsteinC2 N a (s : ℂ) * ((((1 - s) * w.im ^ (-s) : ℝ) : ℂ))) z :=
      continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.mul ((Real.continuousAt_rpow_const z.im (-s) (Or.inl hz.ne')).comp
          Complex.continuous_im.continuousAt)))
    have heq : epsteinKY N a b s = fun w : ℂ => epsteinLambdaY N a b s w -
        epsteinC1 N a b (s : ℂ) * (((s * w.im ^ (s - 1) : ℝ) : ℂ)) -
        epsteinC2 N a (s : ℂ) * ((((1 - s) * w.im ^ (-s) : ℝ) : ℂ)) := by
      ext w; simp [epsteinLambdaY]; ring
    rw [heq]
    exact ((hLY.sub h1).sub h2).continuousWithinAt
  have hK_deriv_y : ∀ x y : ℝ, 0 < y →
      HasDerivAt (fun t : ℝ => epsteinK N a b ((x : ℂ) + (t : ℂ) * I) (s : ℂ))
        (epsteinKY N a b s ((x : ℂ) + (y : ℂ) * I)) y := by
    intro x y hy
    have hL := hasDerivAt_epsteinLambda_y hN a b hs0' hs1' hy (x := x)
    have h1 : HasDerivAt (fun t : ℝ => epsteinC1 N a b (s : ℂ) * (((t : ℂ) ^ (s : ℂ))))
        (epsteinC1 N a b (s : ℂ) * (((s * y ^ (s - 1) : ℝ) : ℂ))) y := by
      have hev : (fun t : ℝ => ((t : ℂ) ^ (s : ℂ))) =ᶠ[𝓝 y] fun t => ((t ^ s : ℝ) : ℂ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht; exact (Complex.ofReal_cpow ht.le s).symm
      exact ((Real.hasDerivAt_rpow_const (p := s) (Or.inl hy.ne')).ofReal_comp.congr_of_eventuallyEq
        hev).const_mul (epsteinC1 N a b (s : ℂ))
    have h2 : HasDerivAt (fun t : ℝ => epsteinC2 N a (s : ℂ) * (((t : ℂ) ^ (1 - (s : ℂ)))))
        (epsteinC2 N a (s : ℂ) * ((((1 - s) * y ^ (-s) : ℝ) : ℂ))) y := by
      have hev : (fun t : ℝ => ((t : ℂ) ^ (1 - (s : ℂ)))) =ᶠ[𝓝 y] fun t => ((t ^ (1 - s) : ℝ) : ℂ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
        have h1s : (1 : ℂ) - (s : ℂ) = ((1 - s : ℝ) : ℂ) := by push_cast; ring
        rw [h1s]; exact (Complex.ofReal_cpow ht.le (1 - s)).symm
      have hr : HasDerivAt (fun t : ℝ => t ^ (1 - s)) ((1 - s) * y ^ (-s)) y := by
        simpa [sub_sub_cancel_left] using Real.hasDerivAt_rpow_const (p := 1 - s) (Or.inl hy.ne')
      exact (hr.ofReal_comp.congr_of_eventuallyEq hev).const_mul (epsteinC2 N a (s : ℂ))
    have heq : (fun t : ℝ => epsteinK N a b ((x : ℂ) + (t : ℂ) * I) (s : ℂ)) =
        fun t : ℝ => epsteinLambda N a b ((x : ℂ) + (t : ℂ) * I) (s : ℂ) -
          epsteinC1 N a b (s : ℂ) * ((t : ℂ) ^ (s : ℂ)) -
          epsteinC2 N a (s : ℂ) * ((t : ℂ) ^ (1 - (s : ℂ))) := by
      ext t; simp [epsteinLambda]; ring
    rw [heq]
    refine ((hL.sub h1).sub h2).congr_deriv ?_
    simp [epsteinLambdaY]; ring
  have hη_deriv : ∀ Y : ℝ, HasDerivAt η (η' Y) Y := by
    intro Y
    have h1 : HasDerivAt (fun t : ℝ => t / R) R⁻¹ Y := by
      simpa using (hasDerivAt_id Y).div_const R
    have h2 := ((hasDerivAt_bumpEta (Y / R)).comp Y h1).const_mul R⁻¹
    refine h2.congr_deriv ?_; dsimp only [η']; ring
  have hmap_cont : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) := by fun_prop
  have hη_cont : Continuous η := by dsimp only [η]; unfold bumpEta; fun_prop
  have hη'_cont : Continuous η' := by dsimp only [η']; unfold bumpEtaDeriv; fun_prop
  let μx : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (N : ℝ))
  let μY : Measure ℝ := volume.restrict (Set.Ioc R (2 * R))
  have hprod_int : ∀ (φ : ℂ → ℂ), ContinuousOn φ {z : ℂ | 0 < z.im} →
      ∀ (ψ : ℝ → ℝ), Continuous ψ →
      Integrable (fun p : ℝ × ℝ => ((ψ p.2 : ℝ) : ℂ) * φ ((p.1 : ℂ) + (p.2 : ℂ) * I)) (μx.prod μY) := by
    intro φ hφ ψ hψ
    rw [Measure.prod_restrict]
    have hc : ContinuousOn (fun p : ℝ × ℝ => ((ψ p.2 : ℝ) : ℂ) * φ ((p.1 : ℂ) + (p.2 : ℂ) * I))
        (Set.Icc (0 : ℝ) (N : ℝ) ×ˢ Set.Icc R (2 * R)) :=
      (Complex.continuous_ofReal.comp (hψ.comp continuous_snd)).continuousOn.mul
        (hφ.comp hmap_cont.continuousOn fun p hp => by simp; linarith [hp.2.1])
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hterm_c : ContinuousOn (fun z : ℂ =>
      u z * epsteinKY N a b s z - fderiv ℝ u z I * epsteinK N a b z (s : ℂ))
      {z : ℂ | 0 < z.im} :=
    (hu_smooth.continuousOn.mul hKY_c).sub (hu1_c.mul hK_c)
  have hL_pull : (∫ Y in R..(2 * R), ((η Y : ℝ) : ℂ) *
      ∫ x in (0 : ℝ)..(N : ℝ),
        (u ((x : ℂ) + (Y : ℂ) * I) * epsteinKY N a b s ((x : ℂ) + (Y : ℂ) * I) -
         fderiv ℝ u ((x : ℂ) + (Y : ℂ) * I) I * epsteinK N a b ((x : ℂ) + (Y : ℂ) * I) (s : ℂ))) =
      ∫ Y in Set.Ioc R (2 * R), ∫ x in Set.Ioc (0 : ℝ) (N : ℝ),
        ((η Y : ℝ) : ℂ) *
          (u ((x : ℂ) + (Y : ℂ) * I) * epsteinKY N a b s ((x : ℂ) + (Y : ℂ) * I) -
           fderiv ℝ u ((x : ℂ) + (Y : ℂ) * I) I * epsteinK N a b ((x : ℂ) + (Y : ℂ) * I) (s : ℂ)) := by
    rw [intervalIntegral.integral_of_le hR_le]
    refine setIntegral_congr_fun measurableSet_Ioc fun Y _ => ?_
    rw [intervalIntegral.integral_of_le hNpos.le, ← integral_const_mul]
  have hR_rew : (∫ Y in R..(2 * R), ∫ x in (0 : ℝ)..(N : ℝ),
      u ((x : ℂ) + (Y : ℂ) * I) *
        (((2 * η Y : ℝ) : ℂ) * epsteinKY N a b s ((x : ℂ) + (Y : ℂ) * I) +
         ((η' Y : ℝ) : ℂ) * epsteinK N a b ((x : ℂ) + (Y : ℂ) * I) (s : ℂ))) =
      ∫ Y in Set.Ioc R (2 * R), ∫ x in Set.Ioc (0 : ℝ) (N : ℝ),
        (((2 * η Y : ℝ) : ℂ) * (u ((x : ℂ) + (Y : ℂ) * I) * epsteinKY N a b s ((x : ℂ) + (Y : ℂ) * I)) +
         ((η' Y : ℝ) : ℂ) * (u ((x : ℂ) + (Y : ℂ) * I) * epsteinK N a b ((x : ℂ) + (Y : ℂ) * I) (s : ℂ))) := by
    rw [intervalIntegral.integral_of_le hR_le]
    refine setIntegral_congr_fun measurableSet_Ioc fun Y _ => ?_
    rw [intervalIntegral.integral_of_le hNpos.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ => by ring
  rw [hL_pull, hR_rew]
  have hI1 := hprod_int _ hterm_c η hη_cont
  have hI2 : Integrable (fun p : ℝ × ℝ =>
      ((2 * η p.2 : ℝ) : ℂ) * (u ((p.1 : ℂ) + (p.2 : ℂ) * I) * epsteinKY N a b s ((p.1 : ℂ) + (p.2 : ℂ) * I)) +
      ((η' p.2 : ℝ) : ℂ) * (u ((p.1 : ℂ) + (p.2 : ℂ) * I) * epsteinK N a b ((p.1 : ℂ) + (p.2 : ℂ) * I) (s : ℂ)))
      (μx.prod μY) :=
    ((hprod_int _ (hu_smooth.continuousOn.mul hKY_c) (fun Y => 2 * η Y) (continuous_const.mul hη_cont)).add
      (hprod_int _ (hu_smooth.continuousOn.mul hK_c) η' hη'_cont))
  rw [← MeasureTheory.integral_prod_symm _ hI1, MeasureTheory.integral_prod _ hI1,
    ← MeasureTheory.integral_prod_symm _ hI2, MeasureTheory.integral_prod _ hI2]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  dsimp only [μY]
  rw [← intervalIntegral.integral_of_le hR_le, ← intervalIntegral.integral_of_le hR_le]
  have hIBP_x :
      (∫ Y in R..(2 * R),
        (((η Y : ℝ) : ℂ) * epsteinK N a b ((x : ℂ) + (Y : ℂ) * I) (s : ℂ)) *
          fderiv ℝ u ((x : ℂ) + (Y : ℂ) * I) I) =
      -(∫ Y in R..(2 * R),
        (((η' Y : ℝ) : ℂ) * epsteinK N a b ((x : ℂ) + (Y : ℂ) * I) (s : ℂ) +
         ((η Y : ℝ) : ℂ) * epsteinKY N a b s ((x : ℂ) + (Y : ℂ) * I)) *
          u ((x : ℂ) + (Y : ℂ) * I)) := by
    have hd1 : ∀ Y ∈ Set.uIcc R (2 * R),
        HasDerivAt (fun t : ℝ => ((η t : ℝ) : ℂ) * epsteinK N a b ((x : ℂ) + (t : ℂ) * I) (s : ℂ))
          (((η' Y : ℝ) : ℂ) * epsteinK N a b ((x : ℂ) + (Y : ℂ) * I) (s : ℂ) +
           ((η Y : ℝ) : ℂ) * epsteinKY N a b s ((x : ℂ) + (Y : ℂ) * I)) Y := by
      intro Y hY
      rw [Set.uIcc_of_le hR_le] at hY
      exact (hη_deriv Y).ofReal_comp.mul (hK_deriv_y x Y (by linarith [hY.1]))
    have hd2 : ∀ Y ∈ Set.uIcc R (2 * R),
        HasDerivAt (fun t : ℝ => u ((x : ℂ) + (t : ℂ) * I))
          (fderiv ℝ u ((x : ℂ) + (Y : ℂ) * I) I) Y := by
      intro Y hY
      rw [Set.uIcc_of_le hR_le] at hY
      have hYpos : 0 < Y := by linarith [hY.1]
      have hz : 0 < ((x : ℂ) + (Y : ℂ) * I).im := by simp [hYpos]
      have hline : HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * I) I Y := by
        simpa using ((hasDerivAt_id Y).ofReal_comp.mul_const I).const_add (x : ℂ)
      change HasDerivAt (u ∘ fun t : ℝ => (x : ℂ) + (t : ℂ) * I) (fderiv ℝ u ((x : ℂ) + (Y : ℂ) * I) I) Y
      exact ((hu_smooth.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt Y hline
    have hi1 : IntervalIntegrable (fun Y : ℝ =>
        ((η' Y : ℝ) : ℂ) * epsteinK N a b ((x : ℂ) + (Y : ℂ) * I) (s : ℂ) +
        ((η Y : ℝ) : ℂ) * epsteinKY N a b s ((x : ℂ) + (Y : ℂ) * I)) volume R (2 * R) := by
      have hc1 : ContinuousOn (fun Y : ℝ => ((η' Y : ℝ) : ℂ) * epsteinK N a b ((x : ℂ) + (Y : ℂ) * I) (s : ℂ))
          (Set.uIcc R (2 * R)) :=
        (Complex.continuous_ofReal.comp hη'_cont).continuousOn.mul
          (hK_c.comp (by fun_prop : Continuous fun Y : ℝ => (x : ℂ) + (Y : ℂ) * I).continuousOn
            fun Y hY => by rw [Set.uIcc_of_le hR_le] at hY; simp; linarith [hY.1])
      have hc2 : ContinuousOn (fun Y : ℝ => ((η Y : ℝ) : ℂ) * epsteinKY N a b s ((x : ℂ) + (Y : ℂ) * I))
          (Set.uIcc R (2 * R)) :=
        (Complex.continuous_ofReal.comp hη_cont).continuousOn.mul
          (hKY_c.comp (by fun_prop : Continuous fun Y : ℝ => (x : ℂ) + (Y : ℂ) * I).continuousOn
            fun Y hY => by rw [Set.uIcc_of_le hR_le] at hY; simp; linarith [hY.1])
      exact (hc1.add hc2).intervalIntegrable
    have hi2 : IntervalIntegrable (fun Y : ℝ => fderiv ℝ u ((x : ℂ) + (Y : ℂ) * I) I) volume R (2 * R) :=
      (hu1_c.comp (by fun_prop : Continuous fun Y : ℝ => (x : ℂ) + (Y : ℂ) * I).continuousOn
        fun Y hY => by rw [Set.uIcc_of_le hR_le] at hY; simp; linarith [hY.1]).intervalIntegrable
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hd1 hd2 hi1 hi2
    have hηR : η R = 0 := by dsimp only [η]; rw [div_self hRpos.ne', bumpEta_one, mul_zero]
    have hη2R : η (2 * R) = 0 := by
      dsimp only [η]
      rw [mul_div_cancel_right₀ 2 hRpos.ne', bumpEta_two, mul_zero]
    rw [hη2R, hηR] at hibp
    simpa using hibp
  have ha : IntervalIntegrable (fun Y : ℝ => ((η Y : ℝ) : ℂ) * u ((x : ℂ) + (Y : ℂ) * I) *
      epsteinKY N a b s ((x : ℂ) + (Y : ℂ) * I)) volume R (2 * R) :=
    (((Complex.continuous_ofReal.comp hη_cont).continuousOn.mul
      (hu_smooth.continuousOn.comp (by fun_prop : Continuous fun Y : ℝ => (x : ℂ) + (Y : ℂ) * I).continuousOn
        fun Y hY => by rw [Set.uIcc_of_le hR_le] at hY; simp; linarith [hY.1])).mul
      (hKY_c.comp (by fun_prop : Continuous fun Y : ℝ => (x : ℂ) + (Y : ℂ) * I).continuousOn
        fun Y hY => by rw [Set.uIcc_of_le hR_le] at hY; simp; linarith [hY.1])).intervalIntegrable
  have hsplitL : (∫ Y in R..(2 * R), ((η Y : ℝ) : ℂ) *
      (u ((x : ℂ) + (Y : ℂ) * I) * epsteinKY N a b s ((x : ℂ) + (Y : ℂ) * I) -
       fderiv ℝ u ((x : ℂ) + (Y : ℂ) * I) I * epsteinK N a b ((x : ℂ) + (Y : ℂ) * I) (s : ℂ))) =
      (∫ Y in R..(2 * R), ((η Y : ℝ) : ℂ) * u ((x : ℂ) + (Y : ℂ) * I) *
        epsteinKY N a b s ((x : ℂ) + (Y : ℂ) * I)) -
      (∫ Y in R..(2 * R), (((η Y : ℝ) : ℂ) * epsteinK N a b ((x : ℂ) + (Y : ℂ) * I) (s : ℂ)) *
        fderiv ℝ u ((x : ℂ) + (Y : ℂ) * I) I) := by
    have hrew : (fun Y : ℝ => ((η Y : ℝ) : ℂ) *
        (u ((x : ℂ) + (Y : ℂ) * I) * epsteinKY N a b s ((x : ℂ) + (Y : ℂ) * I) -
         fderiv ℝ u ((x : ℂ) + (Y : ℂ) * I) I * epsteinK N a b ((x : ℂ) + (Y : ℂ) * I) (s : ℂ))) =
        fun Y : ℝ => ((η Y : ℝ) : ℂ) * u ((x : ℂ) + (Y : ℂ) * I) *
          epsteinKY N a b s ((x : ℂ) + (Y : ℂ) * I) -
        (((η Y : ℝ) : ℂ) * epsteinK N a b ((x : ℂ) + (Y : ℂ) * I) (s : ℂ)) *
          fderiv ℝ u ((x : ℂ) + (Y : ℂ) * I) I := by ext Y; ring
    rw [hrew]
    have hb : IntervalIntegrable (fun Y : ℝ => (((η Y : ℝ) : ℂ) *
        epsteinK N a b ((x : ℂ) + (Y : ℂ) * I) (s : ℂ)) *
        fderiv ℝ u ((x : ℂ) + (Y : ℂ) * I) I) volume R (2 * R) :=
      (((Complex.continuous_ofReal.comp hη_cont).continuousOn.mul
        (hK_c.comp (by fun_prop : Continuous fun Y : ℝ => (x : ℂ) + (Y : ℂ) * I).continuousOn
          fun Y hY => by rw [Set.uIcc_of_le hR_le] at hY; simp; linarith [hY.1])).mul
        (hu1_c.comp (by fun_prop : Continuous fun Y : ℝ => (x : ℂ) + (Y : ℂ) * I).continuousOn
          fun Y hY => by rw [Set.uIcc_of_le hR_le] at hY; simp; linarith [hY.1])).intervalIntegrable
    exact intervalIntegral.integral_sub ha hb
  rw [hsplitL, hIBP_x, sub_neg_eq_add]
  have hb : IntervalIntegrable (fun Y : ℝ =>
      (((η' Y : ℝ) : ℂ) * epsteinK N a b ((x : ℂ) + (Y : ℂ) * I) (s : ℂ) +
       ((η Y : ℝ) : ℂ) * epsteinKY N a b s ((x : ℂ) + (Y : ℂ) * I)) *
        u ((x : ℂ) + (Y : ℂ) * I)) volume R (2 * R) :=
    ((((Complex.continuous_ofReal.comp hη'_cont).continuousOn.mul
        (hK_c.comp (by fun_prop : Continuous fun Y : ℝ => (x : ℂ) + (Y : ℂ) * I).continuousOn
          fun Y hY => by rw [Set.uIcc_of_le hR_le] at hY; simp; linarith [hY.1])).add
      ((Complex.continuous_ofReal.comp hη_cont).continuousOn.mul
        (hKY_c.comp (by fun_prop : Continuous fun Y : ℝ => (x : ℂ) + (Y : ℂ) * I).continuousOn
          fun Y hY => by rw [Set.uIcc_of_le hR_le] at hY; simp; linarith [hY.1]))).mul
      (hu_smooth.continuousOn.comp (by fun_prop : Continuous fun Y : ℝ => (x : ℂ) + (Y : ℂ) * I).continuousOn
        fun Y hY => by rw [Set.uIcc_of_le hR_le] at hY; simp; linarith [hY.1])).intervalIntegrable
  rw [← intervalIntegral.integral_add ha hb]
  refine intervalIntegral.integral_congr fun Y _ => ?_
  push_cast; ring

/-- `L²` domination bound for the double integral of the exponentially decaying `K`-Bessel tail. -/
private lemma bump_K_double_integral_bound {N : ℕ} (hN : 1 ≤ N)
    {u : ℂ → ℂ} (hu_smooth : ContDiffOn ℝ ∞ u {z : ℂ | 0 < z.im})
    {W : ℝ × ℝ → ℂ} {CK α R M_L2 : ℝ}
    (hCK_pos : 0 < CK) (_hα : 0 < α) (hR : 2 ≤ R)
    (hstrip_lt : ∫⁻ p : ℝ × ℝ in (Set.Icc (0 : ℝ) (N : ℝ) ×ˢ Set.Ioi (1 : ℝ)),
      ENNReal.ofReal (‖u ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 / p.2 ^ 2) < ⊤)
    (hM_L2 : M_L2 = (∫⁻ p : ℝ × ℝ in (Set.Icc (0 : ℝ) (N : ℝ) ×ˢ Set.Ioi (1 : ℝ)),
      ENNReal.ofReal (‖u ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 / p.2 ^ 2)).toReal)
    (hW_int : Integrable (fun p : ℝ × ℝ => u ((p.1 : ℂ) + (p.2 : ℂ) * I) * W p)
      ((volume.restrict (Set.Ioc (0 : ℝ) (N : ℝ))).prod (volume.restrict (Set.Ioc R (2 * R)))))
    (hW_bd : ∀ x Y : ℝ, R ≤ Y → Y ≤ 2 * R → ‖W (x, Y)‖ ≤ 120 * CK * Real.exp (-α * R)) :
    ‖∫ p : ℝ × ℝ, u ((p.1 : ℂ) + (p.2 : ℂ) * I) * W p
      ∂((volume.restrict (Set.Ioc (0 : ℝ) (N : ℝ))).prod (volume.restrict (Set.Ioc R (2 * R))))‖ ≤
    (120 * CK * Real.exp (-α * R)) * ((N : ℝ) * R + 4 * R ^ 2 * M_L2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hRpos : 0 < R := by linarith
  let μx : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (N : ℝ))
  let μY : Measure ℝ := volume.restrict (Set.Ioc R (2 * R))
  have hmap_cont : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) := by fun_prop
  have h1_int : Integrable (fun _ : ℝ × ℝ => (1 : ℝ)) (μx.prod μY) := by
    rw [Measure.prod_restrict]
    exact integrableOn_const (by
      rw [Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne)
  have hL2_int : Integrable (fun p : ℝ × ℝ => ‖u ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 / p.2 ^ 2)
      (μx.prod μY) := by
    rw [Measure.prod_restrict]
    have hc : ContinuousOn (fun p : ℝ × ℝ => ‖u ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 / p.2 ^ 2)
        (Set.Icc (0 : ℝ) (N : ℝ) ×ˢ Set.Icc R (2 * R)) :=
      ContinuousOn.div (((hu_smooth.continuousOn.comp hmap_cont.continuousOn
        fun p hp => by simp; linarith [hp.2.1]).norm).pow 2)
        (continuous_snd.continuousOn.pow 2) (fun p hp => pow_ne_zero 2 (by linarith [hp.2.1]))
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hdom_int : Integrable (fun p : ℝ × ℝ =>
      (120 * CK * Real.exp (-α * R)) *
        (1 + 4 * R ^ 2 * (‖u ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 / p.2 ^ 2))) (μx.prod μY) :=
    (h1_int.add (hL2_int.const_mul (4 * R ^ 2))).const_mul (120 * CK * Real.exp (-α * R))
  have h1 : ‖∫ p : ℝ × ℝ, u ((p.1 : ℂ) + (p.2 : ℂ) * I) * W p ∂(μx.prod μY)‖ ≤
      ∫ p : ℝ × ℝ, (120 * CK * Real.exp (-α * R)) *
        (1 + 4 * R ^ 2 * (‖u ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 / p.2 ^ 2)) ∂(μx.prod μY) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_ae hW_int.norm hdom_int ?_
    rw [Measure.prod_restrict]
    refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp => ?_
    dsimp only
    rw [norm_mul]
    have hw := hW_bd p.1 p.2 hp.2.1.le hp.2.2
    have hu_sq : ‖u ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ≤
        1 + 4 * R ^ 2 * (‖u ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 / p.2 ^ 2) := by
      have ha : ‖u ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ≤ 1 + ‖u ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 := by
        nlinarith [sq_nonneg (‖u ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ - 1)]
      have hp2_pos : 0 < p.2 ^ 2 := sq_pos_of_pos (by linarith [hp.2.1])
      have hY_le : p.2 ^ 2 ≤ 4 * R ^ 2 := by nlinarith [hp.2.1, hp.2.2]
      have hrat : 1 ≤ 4 * R ^ 2 / p.2 ^ 2 := (one_le_div hp2_pos).mpr hY_le
      have hmul_sq : ‖u ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 ≤
          4 * R ^ 2 * (‖u ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 / p.2 ^ 2) := by
        have heq : 4 * R ^ 2 * (‖u ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 / p.2 ^ 2) =
            (4 * R ^ 2 / p.2 ^ 2) * ‖u ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 := by ring
        rw [heq]; nlinarith [sq_nonneg ‖u ((p.1 : ℂ) + (p.2 : ℂ) * I)‖]
      linarith
    have hmul := mul_le_mul hu_sq hw (norm_nonneg _) (by positivity)
    linarith
  have h2 : (∫ p : ℝ × ℝ, (120 * CK * Real.exp (-α * R)) *
        (1 + 4 * R ^ 2 * (‖u ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 / p.2 ^ 2)) ∂(μx.prod μY)) ≤
      (120 * CK * Real.exp (-α * R)) * ((N : ℝ) * R + 4 * R ^ 2 * M_L2) := by
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [integral_add h1_int (hL2_int.const_mul _), integral_const_mul]
    have hvol : (∫ _ : ℝ × ℝ, (1 : ℝ) ∂(μx.prod μY)) = (N : ℝ) * R := by
      rw [integral_const, smul_eq_mul, mul_one, Measure.prod_restrict, Measure.real_def,
        Measure.restrict_apply_univ, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc, sub_zero,
        show 2 * R - R = R by ring, ← ENNReal.ofReal_mul hNpos.le,
        ENNReal.toReal_ofReal (by positivity)]
    have hL2_le : (∫ p : ℝ × ℝ, ‖u ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 / p.2 ^ 2 ∂(μx.prod μY)) ≤ M_L2 := by
      have hof := ofReal_integral_eq_lintegral_ofReal hL2_int (ae_of_all _ fun p => by positivity)
      have hsub : Set.Ioc (0 : ℝ) (N : ℝ) ×ˢ Set.Ioc R (2 * R) ⊆
          Set.Icc (0 : ℝ) (N : ℝ) ×ˢ Set.Ioi (1 : ℝ) :=
        Set.prod_mono Set.Ioc_subset_Icc_self (fun Y hY => show (1 : ℝ) < Y by linarith [hY.1])
      have hle_enn : ENNReal.ofReal (∫ p : ℝ × ℝ, ‖u ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 / p.2 ^ 2 ∂(μx.prod μY)) ≤
          ∫⁻ p in (Set.Icc (0 : ℝ) (N : ℝ) ×ˢ Set.Ioi (1 : ℝ)),
            ENNReal.ofReal (‖u ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 / p.2 ^ 2) := by
        rw [hof, Measure.prod_restrict]
        exact lintegral_mono_set hsub
      have hto := ENNReal.toReal_mono hstrip_lt.ne hle_enn
      rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => by positivity), ← hM_L2] at hto
      exact hto
    rw [hvol]
    nlinarith
  exact h1.trans h2

/-- The bump-averaged `K`-mode Wronskian tail is `O(1 / R)` as `R → ∞`. -/
private lemma bump_K_tail_bound {N : ℕ} (hN : 1 ≤ N) (b : ZMod N) {s : ℝ}
    (hs0 : 1 / 2 < s) (hs1 : s < 1) {f : ℂ → ℂ}
    (hf_smooth : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (hL2 : ∀ g : SL(2, ℤ),
      IntegrableOn (fun z : ℍ => ‖f ((g • z : ℍ) : ℂ)‖ ^ 2) ModularGroup.fd)
    (g : SL(2, ℤ)) :
    let a_g := (rowAction N (0, b) g).1
    let b_g := (rowAction N (0, b) g).2
    ∃ D : ℝ, 0 ≤ D ∧ ∀ R : ℝ, 2 ≤ R →
      ‖∫ Y in R..(2 * R), ((R⁻¹ * bumpEta (Y / R) : ℝ) : ℂ) *
        ∫ x in (0 : ℝ)..(N : ℝ),
          (f (mobiusC g ((x : ℂ) + (Y : ℂ) * I)) * epsteinKY N a_g b_g s ((x : ℂ) + (Y : ℂ) * I) -
           fderiv ℝ (f ∘ mobiusC g) ((x : ℂ) + (Y : ℂ) * I) I *
             epsteinK N a_g b_g ((x : ℂ) + (Y : ℂ) * I) (s : ℂ))‖ ≤ D / R := by
  intro a_g b_g
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hs0' : 0 ≤ s := by linarith
  have hs1' : s ≤ 1 := by linarith
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  let u : ℂ → ℂ := f ∘ mobiusC g
  have hu_smooth : ContDiffOn ℝ ∞ u {z : ℂ | 0 < z.im} := contDiffOn_comp_mobiusC hf_smooth g
  have hK_c : ContinuousOn (fun z => epsteinK N a_g b_g z (s : ℂ)) {z : ℂ | 0 < z.im} := by
    intro z hz
    have hL := (continuousAt_epsteinLambda_partials hN a_g b_g hs0' hs1' hz).1
    have h1 : ContinuousAt (fun w : ℂ => epsteinC1 N a_g b_g (s : ℂ) * ((w.im : ℂ) ^ (s : ℂ))) z := by
      have hev : (fun w : ℂ => ((w.im : ℂ) ^ (s : ℂ))) =ᶠ[𝓝 z] fun w => ((w.im ^ s : ℝ) : ℂ) := by
        filter_upwards [hopen.mem_nhds hz] with w hw; exact (Complex.ofReal_cpow hw.le s).symm
      exact continuousAt_const.mul
        ((Complex.continuous_ofReal.continuousAt.comp
          ((Real.continuousAt_rpow_const z.im s (Or.inl hz.ne')).comp Complex.continuous_im.continuousAt)).congr hev.symm)
    have h2 : ContinuousAt (fun w : ℂ => epsteinC2 N a_g (s : ℂ) * ((w.im : ℂ) ^ (1 - (s : ℂ)))) z := by
      have hev : (fun w : ℂ => ((w.im : ℂ) ^ (1 - (s : ℂ)))) =ᶠ[𝓝 z] fun w => ((w.im ^ (1 - s) : ℝ) : ℂ) := by
        filter_upwards [hopen.mem_nhds hz] with w hw
        have h1s : (1 : ℂ) - (s : ℂ) = ((1 - s : ℝ) : ℂ) := by push_cast; ring
        rw [h1s]; exact (Complex.ofReal_cpow hw.le (1 - s)).symm
      exact continuousAt_const.mul
        ((Complex.continuous_ofReal.continuousAt.comp
          ((Real.continuousAt_rpow_const z.im (1 - s) (Or.inl hz.ne')).comp Complex.continuous_im.continuousAt)).congr hev.symm)
    have heq : (fun w : ℂ => epsteinK N a_g b_g w (s : ℂ)) =
        fun w : ℂ => epsteinLambda N a_g b_g w (s : ℂ) -
          epsteinC1 N a_g b_g (s : ℂ) * ((w.im : ℂ) ^ (s : ℂ)) -
          epsteinC2 N a_g (s : ℂ) * ((w.im : ℂ) ^ (1 - (s : ℂ))) := by
      ext w; simp [epsteinLambda]; ring
    rw [heq]
    exact ((hL.sub h1).sub h2).continuousWithinAt
  have hKY_c : ContinuousOn (epsteinKY N a_g b_g s) {z : ℂ | 0 < z.im} := by
    intro z hz
    have hLY := (continuousAt_epsteinLambda_partials hN a_g b_g hs0' hs1' hz).2.2.1
    have h1 : ContinuousAt (fun w : ℂ => epsteinC1 N a_g b_g (s : ℂ) * (((s * w.im ^ (s - 1) : ℝ) : ℂ))) z :=
      continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.mul ((Real.continuousAt_rpow_const z.im (s - 1) (Or.inl hz.ne')).comp
          Complex.continuous_im.continuousAt)))
    have h2 : ContinuousAt (fun w : ℂ => epsteinC2 N a_g (s : ℂ) * ((((1 - s) * w.im ^ (-s) : ℝ) : ℂ))) z :=
      continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.mul ((Real.continuousAt_rpow_const z.im (-s) (Or.inl hz.ne')).comp
          Complex.continuous_im.continuousAt)))
    have heq : epsteinKY N a_g b_g s = fun w : ℂ => epsteinLambdaY N a_g b_g s w -
        epsteinC1 N a_g b_g (s : ℂ) * (((s * w.im ^ (s - 1) : ℝ) : ℂ)) -
        epsteinC2 N a_g (s : ℂ) * ((((1 - s) * w.im ^ (-s) : ℝ) : ℂ)) := by
      ext w; simp [epsteinLambdaY]; ring
    rw [heq]
    exact ((hLY.sub h1).sub h2).continuousWithinAt
  obtain ⟨CK, hCK_pos, hCK⟩ := epsteinK_decay hN a_g b_g hs0' hs1'
  have hstrip_lt : ∫⁻ p : ℝ × ℝ in (Set.Icc (0 : ℝ) (N : ℝ) ×ˢ Set.Ioi (1 : ℝ)),
      ENNReal.ofReal (‖u ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 / p.2 ^ 2) < ⊤ :=
    lintegral_period_strip_lt_top hf_smooth hL2 g
  let M_L2 : ℝ := (∫⁻ p : ℝ × ℝ in (Set.Icc (0 : ℝ) (N : ℝ) ×ˢ Set.Ioi (1 : ℝ)),
    ENNReal.ofReal (‖u ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 / p.2 ^ 2)).toReal
  have hM_L2_nn : 0 ≤ M_L2 := ENNReal.toReal_nonneg
  let α : ℝ := π / (4 * (N : ℝ))
  have hα : 0 < α := by positivity
  let D : ℝ := 120 * CK * ((N : ℝ) * ((Nat.factorial 2 : ℝ) / α ^ 2) +
    4 * M_L2 * ((Nat.factorial 3 : ℝ) / α ^ 3))
  have hD_nn : 0 ≤ D := by positivity
  refine ⟨D, hD_nn, fun R hR => ?_⟩
  have hRpos : 0 < R := by linarith
  have hR_le : R ≤ 2 * R := by linarith
  let η : ℝ → ℝ := fun Y => R⁻¹ * bumpEta (Y / R)
  let η' : ℝ → ℝ := fun Y => R⁻¹ * R⁻¹ * bumpEtaDeriv (Y / R)
  have hmap_cont : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) := by fun_prop
  have hη_cont : Continuous η := by dsimp only [η]; unfold bumpEta; fun_prop
  have hη'_cont : Continuous η' := by dsimp only [η']; unfold bumpEtaDeriv; fun_prop
  let μx : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (N : ℝ))
  let μY : Measure ℝ := volume.restrict (Set.Ioc R (2 * R))
  have hprod_int : ∀ (φ : ℂ → ℂ), ContinuousOn φ {z : ℂ | 0 < z.im} →
      ∀ (ψ : ℝ → ℝ), Continuous ψ →
      Integrable (fun p : ℝ × ℝ => ((ψ p.2 : ℝ) : ℂ) * φ ((p.1 : ℂ) + (p.2 : ℂ) * I)) (μx.prod μY) := by
    intro φ hφ ψ hψ
    rw [Measure.prod_restrict]
    have hc : ContinuousOn (fun p : ℝ × ℝ => ((ψ p.2 : ℝ) : ℂ) * φ ((p.1 : ℂ) + (p.2 : ℂ) * I))
        (Set.Icc (0 : ℝ) (N : ℝ) ×ˢ Set.Icc R (2 * R)) :=
      (Complex.continuous_ofReal.comp (hψ.comp continuous_snd)).continuousOn.mul
        (hφ.comp hmap_cont.continuousOn fun p hp => by simp; linarith [hp.2.1])
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  change ‖∫ Y in R..(2 * R), ((η Y : ℝ) : ℂ) *
    ∫ x in (0 : ℝ)..(N : ℝ),
      (u ((x : ℂ) + (Y : ℂ) * I) * epsteinKY N a_g b_g s ((x : ℂ) + (Y : ℂ) * I) -
       fderiv ℝ u ((x : ℂ) + (Y : ℂ) * I) I * epsteinK N a_g b_g ((x : ℂ) + (Y : ℂ) * I) (s : ℂ))‖ ≤ D / R
  rw [bump_K_ibp_eq hN a_g b_g hs0 hs1 hu_smooth hR]
  -- Bound the double integral using `‖u‖ ≤ 1 + 4 R² ‖u‖² / Y²` and `epsteinK_decay`
  have hweight_bd : ∀ (x Y : ℝ), R ≤ Y → Y ≤ 2 * R →
      ‖((2 * η Y : ℝ) : ℂ) * epsteinKY N a_g b_g s ((x : ℂ) + (Y : ℂ) * I) +
       ((η' Y : ℝ) : ℂ) * epsteinK N a_g b_g ((x : ℂ) + (Y : ℂ) * I) (s : ℂ)‖ ≤
      120 * CK * Real.exp (-α * R) := by
    intro x Y hYR hY2R
    have ht1 : 1 ≤ Y / R := (one_le_div hRpos).mpr hYR
    have ht2 : Y / R ≤ 2 := (div_le_iff₀ hRpos).mpr hY2R
    have hη_bd : |η Y| ≤ 30 := by
      dsimp only [η]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hRpos)]
      have hinv : R⁻¹ ≤ 1 := (inv_le_one_iff₀.mpr (Or.inr (by linarith)))
      nlinarith [abs_bumpEta_le ht1 ht2, abs_nonneg (bumpEta (Y / R))]
    have hη'_bd : |η' Y| ≤ 60 := by
      dsimp only [η']
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hRpos)]
      have hinv : R⁻¹ ≤ 1 := (inv_le_one_iff₀.mpr (Or.inr (by linarith)))
      have hinv2 : R⁻¹ * R⁻¹ ≤ 1 := by nlinarith [inv_pos.mpr hRpos]
      nlinarith [abs_bumpEtaDeriv_le ht1 ht2, abs_nonneg (bumpEtaDeriv (Y / R))]
    have hdec := hCK x Y (by linarith)
    have hexp_le : Real.exp (-π * Y / (4 * (N : ℝ))) ≤ Real.exp (-α * R) := by
      apply Real.exp_le_exp.mpr
      have h1 : -π * Y / (4 * (N : ℝ)) = -α * Y := by dsimp only [α]; ring
      rw [h1]; nlinarith
    have h1 : ‖((2 * η Y : ℝ) : ℂ) * epsteinKY N a_g b_g s ((x : ℂ) + (Y : ℂ) * I)‖ ≤
        60 * CK * Real.exp (-α * R) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hd : ‖epsteinKY N a_g b_g s ((x : ℂ) + (Y : ℂ) * I)‖ ≤ CK * Real.exp (-α * R) :=
        hdec.2.trans (mul_le_mul_of_nonneg_left hexp_le hCK_pos.le)
      nlinarith [norm_nonneg (epsteinKY N a_g b_g s ((x : ℂ) + (Y : ℂ) * I))]
    have h2 : ‖((η' Y : ℝ) : ℂ) * epsteinK N a_g b_g ((x : ℂ) + (Y : ℂ) * I) (s : ℂ)‖ ≤
        60 * CK * Real.exp (-α * R) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hd : ‖epsteinK N a_g b_g ((x : ℂ) + (Y : ℂ) * I) (s : ℂ)‖ ≤ CK * Real.exp (-α * R) :=
        hdec.1.trans (mul_le_mul_of_nonneg_left hexp_le hCK_pos.le)
      nlinarith [norm_nonneg (epsteinK N a_g b_g ((x : ℂ) + (Y : ℂ) * I) (s : ℂ))]
    exact (norm_add_le _ _).trans (by linarith)
  have hI2_int : Integrable (fun p : ℝ × ℝ =>
      u ((p.1 : ℂ) + (p.2 : ℂ) * I) *
        (((2 * η p.2 : ℝ) : ℂ) * epsteinKY N a_g b_g s ((p.1 : ℂ) + (p.2 : ℂ) * I) +
         ((η' p.2 : ℝ) : ℂ) * epsteinK N a_g b_g ((p.1 : ℂ) + (p.2 : ℂ) * I) (s : ℂ))) (μx.prod μY) := by
    have ha := hprod_int _ (hu_smooth.continuousOn.mul hKY_c) (fun Y => 2 * η Y) (continuous_const.mul hη_cont)
    have hb := hprod_int _ (hu_smooth.continuousOn.mul hK_c) η' hη'_cont
    refine (ha.add hb).congr (ae_of_all _ fun p => by simp only [Pi.add_apply, Pi.mul_apply]; ring)
  have hdouble_eq :
      (∫ Y in R..(2 * R), ∫ x in (0 : ℝ)..(N : ℝ),
        u ((x : ℂ) + (Y : ℂ) * I) *
          (((2 * η Y : ℝ) : ℂ) * epsteinKY N a_g b_g s ((x : ℂ) + (Y : ℂ) * I) +
           ((η' Y : ℝ) : ℂ) * epsteinK N a_g b_g ((x : ℂ) + (Y : ℂ) * I) (s : ℂ))) =
      ∫ p : ℝ × ℝ,
        u ((p.1 : ℂ) + (p.2 : ℂ) * I) *
          (((2 * η p.2 : ℝ) : ℂ) * epsteinKY N a_g b_g s ((p.1 : ℂ) + (p.2 : ℂ) * I) +
           ((η' p.2 : ℝ) : ℂ) * epsteinK N a_g b_g ((p.1 : ℂ) + (p.2 : ℂ) * I) (s : ℂ)) ∂(μx.prod μY) := by
    rw [MeasureTheory.integral_prod_symm _ hI2_int, intervalIntegral.integral_of_le hR_le]
    refine setIntegral_congr_fun measurableSet_Ioc fun Y _ => ?_
    rw [intervalIntegral.integral_of_le hNpos.le]
  rw [hdouble_eq]
  have hnorm_le := bump_K_double_integral_bound hN hu_smooth hCK_pos hα hR hstrip_lt rfl
    hI2_int hweight_bd
  refine hnorm_le.trans ?_
  rw [le_div_iff₀ hRpos]
  have hp2 := pow_mul_exp_neg_le hα hRpos.le 2
  have hp3 := pow_mul_exp_neg_le hα hRpos.le 3
  have hL : (120 * CK * Real.exp (-α * R)) * ((N : ℝ) * R + 4 * R ^ 2 * M_L2) * R =
      120 * CK * ((N : ℝ) * (R ^ 2 * Real.exp (-α * R)) + 4 * M_L2 * (R ^ 3 * Real.exp (-α * R))) := by
    ring
  rw [hL]
  dsimp only [D]
  have h1 := mul_le_mul_of_nonneg_left hp2 hNpos.le
  have h2 := mul_le_mul_of_nonneg_left hp3 (by positivity : 0 ≤ 4 * M_L2)
  have h3 : (N : ℝ) * (R ^ 2 * Real.exp (-α * R)) + 4 * M_L2 * (R ^ 3 * Real.exp (-α * R)) ≤
      (N : ℝ) * ((Nat.factorial 2 : ℝ) / α ^ 2) + 4 * M_L2 * ((Nat.factorial 3 : ℝ) / α ^ 3) := by
    linarith
  exact mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 120 * CK)

/-- Final output of Sections 4–5: for every `b ≠ 0` in `ZMod N`, the `epsteinC1`-weighted sum of
cusp coefficients over `Q = SL(2, ℤ) ⧸ Γ(N)` vanishes identically! -/
private lemma sum_epsteinC1_mul_cuspCoeff_eq_zero {N : ℕ} [NeZero N]
    [Fintype (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N)]
    (hN : 2 ≤ N) (b : ZMod N) (hb : b ≠ 0)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 4) {f : ℂ → ℂ}
    (hf_smooth : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (hf_inv : ∀ (γ : CongruenceSubgroup.Gamma N) (z : ℍ),
      f (((γ : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (hL2 : ∀ g : SL(2, ℤ),
      IntegrableOn (fun z : ℍ => ‖f ((g • z : ℍ) : ℂ)‖ ^ 2) ModularGroup.fd)
    (hf_eig : ∀ (z : ℍ),
      (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = lam • f (z : ℂ)) :
    let s : ℝ := (1 + Real.sqrt (1 - 4 * lam)) / 2
    ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
      epsteinC1 N (rowAction N (0, b) (Quotient.out q)).1
        (rowAction N (0, b) (Quotient.out q)).2 (s : ℂ) *
        cuspCoeff N f (Quotient.out q) = 0 := by
  intro s
  have hN1 : 1 ≤ N := by omega
  have hs0 : 1 / 2 < s := by
    have hsq : 0 < Real.sqrt (1 - 4 * lam) := Real.sqrt_pos.mpr (by linarith)
    dsimp only [s]; linarith
  have hs1 : s < 1 := by
    have hsq : Real.sqrt (1 - 4 * lam) < 1 := by
      calc Real.sqrt (1 - 4 * lam) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
        _ = 1 := Real.sqrt_one
    dsimp only [s]; linarith
  have hs_eq : s * (1 - s) = lam := by
    have hsq : Real.sqrt (1 - 4 * lam) ^ 2 = 1 - 4 * lam := Real.sq_sqrt (by linarith)
    dsimp only [s]; nlinarith
  have hf_eig_s : ∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = (s * (1 - s)) • f (z : ℂ) := by
    intro z; rw [hs_eq]; exact hf_eig z
  let Sval : ℂ := ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
    epsteinC1 N (rowAction N (0, b) (Quotient.out q)).1
      (rowAction N (0, b) (Quotient.out q)).2 (s : ℂ) *
      cuspCoeff N f (Quotient.out q)
  have htail_ex : ∀ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
      ∃ D : ℝ, 0 ≤ D ∧ ∀ R : ℝ, 2 ≤ R →
        ‖∫ Y in R..(2 * R), ((R⁻¹ * bumpEta (Y / R) : ℝ) : ℂ) *
          ∫ x in (0 : ℝ)..(N : ℝ),
            (f (mobiusC (Quotient.out q) ((x : ℂ) + (Y : ℂ) * I)) *
              epsteinKY N (rowAction N (0, b) (Quotient.out q)).1
                (rowAction N (0, b) (Quotient.out q)).2 s ((x : ℂ) + (Y : ℂ) * I) -
             fderiv ℝ (f ∘ mobiusC (Quotient.out q)) ((x : ℂ) + (Y : ℂ) * I) I *
              epsteinK N (rowAction N (0, b) (Quotient.out q)).1
                (rowAction N (0, b) (Quotient.out q)).2 ((x : ℂ) + (Y : ℂ) * I) (s : ℂ))‖ ≤ D / R :=
    fun q => bump_K_tail_bound hN1 b hs0 hs1 hf_smooth hL2 (Quotient.out q)
  choose D hD_nn hD_bd using htail_ex
  let Dtot : ℝ := ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N, D q
  have hDtot_nn : 0 ≤ Dtot := Finset.sum_nonneg fun q _ => hD_nn q
  have hbound : ∀ R : ℝ, 2 ≤ R → ‖((2 * s - 1 : ℝ) : ℂ) * Sval‖ ≤ Dtot / R := by
    intro R hR
    have hRpos : 0 < R := by linarith
    have hR_le : R ≤ 2 * R := by linarith
    have hint_eta : (∫ Y in R..(2 * R), ((R⁻¹ * bumpEta (Y / R) : ℝ) : ℂ)) = 1 := by
      have hreal : (∫ Y in R..(2 * R), R⁻¹ * bumpEta (Y / R)) = 1 := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div bumpEta hRpos.ne',
          div_self hRpos.ne', mul_div_cancel_right₀ 2 hRpos.ne', integral_bumpEta, smul_eq_mul, mul_one,
          inv_mul_cancel₀ hRpos.ne']
      have hc := Complex.ofRealCLM.intervalIntegral_comp_comm
        ((by unfold bumpEta; fun_prop : Continuous fun Y : ℝ => R⁻¹ * bumpEta (Y / R)).intervalIntegrable (μ := volume) R (2 * R))
      change ∫ Y in R..(2 * R), Complex.ofRealCLM (R⁻¹ * bumpEta (Y / R)) = 1
      rw [hc, hreal]; simp
    have hsum_zero : ∀ Y ∈ Set.uIcc R (2 * R),
        ((2 * s - 1 : ℝ) : ℂ) * Sval +
        ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
          ∫ x in (0 : ℝ)..(N : ℝ),
            (f (mobiusC (Quotient.out q) ((x : ℂ) + (Y : ℂ) * I)) *
              epsteinKY N (rowAction N (0, b) (Quotient.out q)).1
                (rowAction N (0, b) (Quotient.out q)).2 s ((x : ℂ) + (Y : ℂ) * I) -
             fderiv ℝ (f ∘ mobiusC (Quotient.out q)) ((x : ℂ) + (Y : ℂ) * I) I *
              epsteinK N (rowAction N (0, b) (Quotient.out q)).1
                (rowAction N (0, b) (Quotient.out q)).2 ((x : ℂ) + (Y : ℂ) * I) (s : ℂ)) = 0 := by
      intro Y hY
      rw [Set.uIcc_of_le hR_le] at hY
      have hY1 : 1 < Y := by linarith [hY.1]
      have hgr := sum_wronskian_period_eq_zero hN b hb hs0 hs1 hf_smooth hf_inv hf_eig_s hY1
      have hsp : ∀ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
          (∫ x in (0 : ℝ)..(N : ℝ), wronskianP N b s f (Quotient.out q) ((x : ℂ) + (Y : ℂ) * I)) =
          ((2 * s - 1 : ℝ) : ℂ) * epsteinC1 N (rowAction N (0, b) (Quotient.out q)).1
            (rowAction N (0, b) (Quotient.out q)).2 (s : ℂ) * cuspCoeff N f (Quotient.out q) +
          ∫ x in (0 : ℝ)..(N : ℝ),
            (f (mobiusC (Quotient.out q) ((x : ℂ) + (Y : ℂ) * I)) *
              epsteinKY N (rowAction N (0, b) (Quotient.out q)).1
                (rowAction N (0, b) (Quotient.out q)).2 s ((x : ℂ) + (Y : ℂ) * I) -
             fderiv ℝ (f ∘ mobiusC (Quotient.out q)) ((x : ℂ) + (Y : ℂ) * I) I *
              epsteinK N (rowAction N (0, b) (Quotient.out q)).1
                (rowAction N (0, b) (Quotient.out q)).2 ((x : ℂ) + (Y : ℂ) * I) (s : ℂ)) :=
        fun q => wronskian_zero_mode_split hN1 b hs0 hs1 hf_smooth (Quotient.out q)
          (constTerm_eq_cuspCoeff_mul hlam0 hlam1 hf_smooth hf_inv hL2 hf_eig (Quotient.out q)) hY1
      simp_rw [hsp] at hgr
      rw [Finset.sum_add_distrib] at hgr
      have hfac : (∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
          ((2 * s - 1 : ℝ) : ℂ) * epsteinC1 N (rowAction N (0, b) (Quotient.out q)).1
            (rowAction N (0, b) (Quotient.out q)).2 (s : ℂ) * cuspCoeff N f (Quotient.out q)) =
          ((2 * s - 1 : ℝ) : ℂ) * Sval := by
        dsimp only [Sval]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [hfac] at hgr
      exact hgr
    have hEq_int : ((2 * s - 1 : ℝ) : ℂ) * Sval =
        -(∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
          ∫ Y in R..(2 * R), ((R⁻¹ * bumpEta (Y / R) : ℝ) : ℂ) *
            ∫ x in (0 : ℝ)..(N : ℝ),
              (f (mobiusC (Quotient.out q) ((x : ℂ) + (Y : ℂ) * I)) *
                epsteinKY N (rowAction N (0, b) (Quotient.out q)).1
                  (rowAction N (0, b) (Quotient.out q)).2 s ((x : ℂ) + (Y : ℂ) * I) -
               fderiv ℝ (f ∘ mobiusC (Quotient.out q)) ((x : ℂ) + (Y : ℂ) * I) I *
                epsteinK N (rowAction N (0, b) (Quotient.out q)).1
                  (rowAction N (0, b) (Quotient.out q)).2 ((x : ℂ) + (Y : ℂ) * I) (s : ℂ))) := by
      have hcont_tail : ∀ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
          IntervalIntegrable (fun Y : ℝ => ((R⁻¹ * bumpEta (Y / R) : ℝ) : ℂ) *
            ∫ x in (0 : ℝ)..(N : ℝ),
              (f (mobiusC (Quotient.out q) ((x : ℂ) + (Y : ℂ) * I)) *
                epsteinKY N (rowAction N (0, b) (Quotient.out q)).1
                  (rowAction N (0, b) (Quotient.out q)).2 s ((x : ℂ) + (Y : ℂ) * I) -
               fderiv ℝ (f ∘ mobiusC (Quotient.out q)) ((x : ℂ) + (Y : ℂ) * I) I *
                epsteinK N (rowAction N (0, b) (Quotient.out q)).1
                  (rowAction N (0, b) (Quotient.out q)).2 ((x : ℂ) + (Y : ℂ) * I) (s : ℂ))) volume R (2 * R) := by
        intro q
        have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
        let u := f ∘ mobiusC (Quotient.out q)
        let a_q := (rowAction N (0, b) (Quotient.out q)).1
        let b_q := (rowAction N (0, b) (Quotient.out q)).2
        have hu_s : ContDiffOn ℝ ∞ u {z : ℂ | 0 < z.im} := contDiffOn_comp_mobiusC hf_smooth _
        have hu1_cd : ContDiffOn ℝ ∞ (fderiv ℝ u) {z : ℂ | 0 < z.im} :=
          fun z hz => ((hu_s.contDiffAt (hopen.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).contDiffWithinAt
        have hu1_c : ContinuousOn (fun z => fderiv ℝ u z I) {z : ℂ | 0 < z.im} :=
          (ContinuousLinearMap.apply ℝ ℂ I).continuous.comp_continuousOn hu1_cd.continuousOn
        have hW_c : ContinuousOn (wronskianP N b s f (Quotient.out q)) {z : ℂ | 0 < z.im} := by
          have hv : ContinuousOn (fun z : ℂ => epsteinLambda N a_q b_q z (s : ℂ)) {z : ℂ | 0 < z.im} :=
            fun z hz => (continuousAt_epsteinLambda_partials hN1 a_q b_q (by linarith) (by linarith) hz).1.continuousWithinAt
          have hvY : ContinuousOn (epsteinLambdaY N a_q b_q s) {z : ℂ | 0 < z.im} :=
            fun z hz => (continuousAt_epsteinLambda_partials hN1 a_q b_q (by linarith) (by linarith) hz).2.2.1.continuousWithinAt
          exact (hu_s.continuousOn.mul hvY).sub (hu1_c.mul hv)
        have hmap_c : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) := by fun_prop
        have hprod_W : Integrable (fun p : ℝ × ℝ => wronskianP N b s f (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I))
            ((volume.restrict (Set.Ioc (0 : ℝ) (N : ℝ))).prod (volume.restrict (Set.Ioc R (2 * R)))) := by
          rw [Measure.prod_restrict]
          exact ((hW_c.comp hmap_c.continuousOn fun p hp => by simp; linarith [hp.2.1]).integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc)).mono_set
            (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
        have hW_int : IntervalIntegrable (fun Y : ℝ => ∫ x in (0 : ℝ)..(N : ℝ),
            wronskianP N b s f (Quotient.out q) ((x : ℂ) + (Y : ℂ) * I)) volume R (2 * R) := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR_le]
          have h1 := hprod_W.integral_prod_right
          have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
          refine h1.congr (ae_of_all _ fun Y => ?_)
          exact (intervalIntegral.integral_of_le hNnn).symm
        have htail_int : IntervalIntegrable (fun Y : ℝ =>
            ∫ x in (0 : ℝ)..(N : ℝ),
              (f (mobiusC (Quotient.out q) ((x : ℂ) + (Y : ℂ) * I)) *
                epsteinKY N a_q b_q s ((x : ℂ) + (Y : ℂ) * I) -
               fderiv ℝ u ((x : ℂ) + (Y : ℂ) * I) I * epsteinK N a_q b_q ((x : ℂ) + (Y : ℂ) * I) (s : ℂ)))
            volume R (2 * R) := by
          refine (hW_int.sub (intervalIntegrable_const
            (c := ((2 * s - 1 : ℝ) : ℂ) * epsteinC1 N a_q b_q (s : ℂ) * cuspCoeff N f (Quotient.out q)))).congr_ae ?_
          refine ae_restrict_of_forall_mem measurableSet_uIoc fun Y hY => ?_
          rw [Set.uIoc_of_le hR_le] at hY
          have hsp := wronskian_zero_mode_split hN1 b hs0 hs1 hf_smooth (Quotient.out q)
            (constTerm_eq_cuspCoeff_mul hlam0 hlam1 hf_smooth hf_inv hL2 hf_eig (Quotient.out q))
            (by linarith [hY.1] : 1 < Y)
          exact (eq_sub_of_add_eq' hsp.symm).symm
        exact htail_int.continuousOn_mul
          (Complex.continuous_ofReal.comp
            (by unfold bumpEta; fun_prop : Continuous fun Y : ℝ => R⁻¹ * bumpEta (Y / R))).continuousOn
      have hLHS : (∫ Y in R..(2 * R), ((R⁻¹ * bumpEta (Y / R) : ℝ) : ℂ) * (((2 * s - 1 : ℝ) : ℂ) * Sval)) =
          ((2 * s - 1 : ℝ) : ℂ) * Sval := by
        rw [intervalIntegral.integral_mul_const, hint_eta, one_mul]
      have hsum_eq : (∫ Y in R..(2 * R),
          (((R⁻¹ * bumpEta (Y / R) : ℝ) : ℂ) * (((2 * s - 1 : ℝ) : ℂ) * Sval) +
            ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
              ((R⁻¹ * bumpEta (Y / R) : ℝ) : ℂ) *
                ∫ x in (0 : ℝ)..(N : ℝ),
                  (f (mobiusC (Quotient.out q) ((x : ℂ) + (Y : ℂ) * I)) *
                    epsteinKY N (rowAction N (0, b) (Quotient.out q)).1
                      (rowAction N (0, b) (Quotient.out q)).2 s ((x : ℂ) + (Y : ℂ) * I) -
                   fderiv ℝ (f ∘ mobiusC (Quotient.out q)) ((x : ℂ) + (Y : ℂ) * I) I *
                    epsteinK N (rowAction N (0, b) (Quotient.out q)).1
                      (rowAction N (0, b) (Quotient.out q)).2 ((x : ℂ) + (Y : ℂ) * I) (s : ℂ)))) = 0 := by
        have hzero : ∀ Y ∈ Set.uIcc R (2 * R),
            (((R⁻¹ * bumpEta (Y / R) : ℝ) : ℂ) * (((2 * s - 1 : ℝ) : ℂ) * Sval) +
              ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
                ((R⁻¹ * bumpEta (Y / R) : ℝ) : ℂ) *
                  ∫ x in (0 : ℝ)..(N : ℝ),
                    (f (mobiusC (Quotient.out q) ((x : ℂ) + (Y : ℂ) * I)) *
                      epsteinKY N (rowAction N (0, b) (Quotient.out q)).1
                        (rowAction N (0, b) (Quotient.out q)).2 s ((x : ℂ) + (Y : ℂ) * I) -
                     fderiv ℝ (f ∘ mobiusC (Quotient.out q)) ((x : ℂ) + (Y : ℂ) * I) I *
                      epsteinK N (rowAction N (0, b) (Quotient.out q)).1
                        (rowAction N (0, b) (Quotient.out q)).2 ((x : ℂ) + (Y : ℂ) * I) (s : ℂ))) = 0 := by
          intro Y hY
          rw [← Finset.mul_sum, ← mul_add, hsum_zero Y hY, mul_zero]
        rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
      have hi_c : IntervalIntegrable (fun Y : ℝ => ((R⁻¹ * bumpEta (Y / R) : ℝ) : ℂ) *
          (((2 * s - 1 : ℝ) : ℂ) * Sval)) volume R (2 * R) :=
        ((Complex.continuous_ofReal.comp
          (by unfold bumpEta; fun_prop : Continuous fun Y : ℝ => R⁻¹ * bumpEta (Y / R))).mul
          continuous_const).intervalIntegrable R (2 * R)
      have hi_s : IntervalIntegrable (fun Y : ℝ => ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
          ((R⁻¹ * bumpEta (Y / R) : ℝ) : ℂ) *
            ∫ x in (0 : ℝ)..(N : ℝ),
              (f (mobiusC (Quotient.out q) ((x : ℂ) + (Y : ℂ) * I)) *
                epsteinKY N (rowAction N (0, b) (Quotient.out q)).1
                  (rowAction N (0, b) (Quotient.out q)).2 s ((x : ℂ) + (Y : ℂ) * I) -
               fderiv ℝ (f ∘ mobiusC (Quotient.out q)) ((x : ℂ) + (Y : ℂ) * I) I *
                epsteinK N (rowAction N (0, b) (Quotient.out q)).1
                  (rowAction N (0, b) (Quotient.out q)).2 ((x : ℂ) + (Y : ℂ) * I) (s : ℂ))) volume R (2 * R) := by
        have hrew : (fun Y : ℝ => ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
            ((R⁻¹ * bumpEta (Y / R) : ℝ) : ℂ) *
              ∫ x in (0 : ℝ)..(N : ℝ),
                (f (mobiusC (Quotient.out q) ((x : ℂ) + (Y : ℂ) * I)) *
                  epsteinKY N (rowAction N (0, b) (Quotient.out q)).1
                    (rowAction N (0, b) (Quotient.out q)).2 s ((x : ℂ) + (Y : ℂ) * I) -
                 fderiv ℝ (f ∘ mobiusC (Quotient.out q)) ((x : ℂ) + (Y : ℂ) * I) I *
                  epsteinK N (rowAction N (0, b) (Quotient.out q)).1
                    (rowAction N (0, b) (Quotient.out q)).2 ((x : ℂ) + (Y : ℂ) * I) (s : ℂ))) =
            ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N, (fun Y : ℝ =>
              ((R⁻¹ * bumpEta (Y / R) : ℝ) : ℂ) *
                ∫ x in (0 : ℝ)..(N : ℝ),
                  (f (mobiusC (Quotient.out q) ((x : ℂ) + (Y : ℂ) * I)) *
                    epsteinKY N (rowAction N (0, b) (Quotient.out q)).1
                      (rowAction N (0, b) (Quotient.out q)).2 s ((x : ℂ) + (Y : ℂ) * I) -
                   fderiv ℝ (f ∘ mobiusC (Quotient.out q)) ((x : ℂ) + (Y : ℂ) * I) I *
                    epsteinK N (rowAction N (0, b) (Quotient.out q)).1
                      (rowAction N (0, b) (Quotient.out q)).2 ((x : ℂ) + (Y : ℂ) * I) (s : ℂ))) := by
          ext Y; simp
        rw [hrew]
        exact IntervalIntegrable.sum _ fun q _ => hcont_tail q
      rw [intervalIntegral.integral_add hi_c hi_s, hLHS,
        intervalIntegral.integral_finsetSum fun q _ => hcont_tail q] at hsum_eq
      exact eq_neg_of_add_eq_zero_left hsum_eq
    rw [hEq_int, norm_neg]
    calc ‖∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N, _‖
        ≤ ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N, D q / R :=
          Finset.sum_le_sum fun q _ => hD_bd q R hR
      _ = Dtot / R := (Finset.sum_div _ _ _).symm
  have hnorm0 : ‖((2 * s - 1 : ℝ) : ℂ) * Sval‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖((2 * s - 1 : ℝ) : ℂ) * Sval‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    let R : ℝ := max 2 (Dtot / ‖((2 * s - 1 : ℝ) : ℂ) * Sval‖ + 1)
    have hR2 : 2 ≤ R := le_max_left _ _
    have hRpos : 0 < R := by linarith
    have h1 := hbound R hR2
    have h2 : Dtot / R < ‖((2 * s - 1 : ℝ) : ℂ) * Sval‖ := by
      rw [div_lt_iff₀ hRpos]
      have hR_gt : Dtot / ‖((2 * s - 1 : ℝ) : ℂ) * Sval‖ < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hmul := (div_lt_iff₀ hpos).mp hR_gt
      linarith
    linarith
  have hprod0 : ((2 * s - 1 : ℝ) : ℂ) * Sval = 0 := norm_eq_zero.mp hnorm0
  have h2s1_ne : ((2 * s - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  exact (mul_eq_zero.mp hprod0).resolve_left h2s1_ne

end BumpAverage

/- ==========================================================================
   Section 6: Character orthogonality and triviality of the residual spectrum
   ========================================================================== -/

section CharacterOrthogonality

private lemma cuspCoeff_mul_gamma_right {N : ℕ} {f : ℂ → ℂ}
    (hinv : ∀ (γ : CongruenceSubgroup.Gamma N) (z : ℍ),
      f (((γ : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (g : SL(2, ℤ)) (γ : CongruenceSubgroup.Gamma N) :
    cuspCoeff N f (g * (γ : SL(2, ℤ))) = cuspCoeff N f g := by
  have hconj : g * (γ : SL(2, ℤ)) * g⁻¹ ∈ CongruenceSubgroup.Gamma N :=
    (CongruenceSubgroup.Gamma_normal N).conj_mem (γ : SL(2, ℤ)) γ.2 g
  have heq : g * (γ : SL(2, ℤ)) = (g * (γ : SL(2, ℤ)) * g⁻¹) * g := by group
  rw [heq]
  exact cuspCoeff_mul_gamma hinv ⟨g * (γ : SL(2, ℤ)) * g⁻¹, hconj⟩ g

private lemma cuspCoeff_mul_T_pow {N : ℕ} {f : ℂ → ℂ}
    (hinv : ∀ (γ : CongruenceSubgroup.Gamma N) (z : ℍ),
      f (((γ : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (g : SL(2, ℤ)) (k : ℕ) :
    cuspCoeff N f (g * ModularGroup.T ^ k) = cuspCoeff N f g := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, cuspCoeff_mul_T hinv, ih]

private lemma T_pow_entries (k : ℕ) :
    (ModularGroup.T ^ k : SL(2, ℤ)) 0 0 = 1 ∧
    (ModularGroup.T ^ k : SL(2, ℤ)) 0 1 = (k : ℤ) ∧
    (ModularGroup.T ^ k : SL(2, ℤ)) 1 0 = 0 ∧
    (ModularGroup.T ^ k : SL(2, ℤ)) 1 1 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : ∀ i j : Fin 2,
        ((ModularGroup.T ^ (k + 1) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i j =
        ((ModularGroup.T ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i 0 *
          (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 0 j +
        ((ModularGroup.T ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i 1 *
          (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 1 j := by
      intro i j
      rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    have hT00 : (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 := by simp [ModularGroup.T]
    have hT01 : (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 1 := by simp [ModularGroup.T]
    have hT10 : (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by simp [ModularGroup.T]
    have hT11 : (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by simp [ModularGroup.T]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hmul 0 0, ih.1, ih.2.1, hT00, hT10]; ring
    · rw [hmul 0 1, ih.1, ih.2.1, hT01, hT11]; push_cast; ring
    · rw [hmul 1 0, ih.2.2.1, ih.2.2.2, hT00, hT10]; ring
    · rw [hmul 1 1, ih.2.2.1, ih.2.2.2, hT01, hT11]; ring

/-- Explicit `SL(2, ℤ)` lift of `diag(u⁻¹, u) mod N` with bottom-left entry `N`. -/
private noncomputable def liftSL2 (N : ℕ) [NeZero N] (u : (ZMod N)ˣ) : SL(2, ℤ) :=
  let a : ℤ := (((u⁻¹ : (ZMod N)ˣ) : ZMod N).val : ℤ)
  let d : ℤ := ((u : ZMod N).val : ℤ)
  have hdvd : (N : ℤ) ∣ a * d - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [a, d, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one,
      ZMod.natCast_zmod_val]
    have hmul : ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (u : ZMod N) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [hmul, sub_self]
  let k : ℤ := Classical.choose hdvd
  ⟨!![a, k; (N : ℤ), d], by
    have hk : a * d - 1 = (N : ℤ) * k := Classical.choose_spec hdvd
    simp only [Matrix.det_fin_two_of]
    linarith⟩

private lemma liftSL2_entries (N : ℕ) [NeZero N] (u : (ZMod N)ˣ) :
    ((liftSL2 N u 0 0 : ℤ) : ZMod N) = ((u⁻¹ : (ZMod N)ˣ) : ZMod N) ∧
    ((liftSL2 N u 1 0 : ℤ) : ZMod N) = 0 ∧
    ((liftSL2 N u 1 1 : ℤ) : ZMod N) = (u : ZMod N) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [liftSL2]
  · simp [liftSL2]
  · simp [liftSL2]

private lemma sl2_inv_entries (h : SL(2, ℤ)) :
    (h⁻¹ : SL(2, ℤ)) 0 0 = h 1 1 ∧
    (h⁻¹ : SL(2, ℤ)) 0 1 = -h 0 1 ∧
    (h⁻¹ : SL(2, ℤ)) 1 0 = -h 1 0 ∧
    (h⁻¹ : SL(2, ℤ)) 1 1 = h 0 0 := by
  have hdet : h 0 0 * h 1 1 - h 0 1 * h 1 0 = 1 := by
    have hd := h.2
    rw [Matrix.det_fin_two] at hd
    exact hd
  let h' : SL(2, ℤ) := ⟨!![h 1 1, -h 0 1; -h 1 0, h 0 0], by
    simp only [Matrix.det_fin_two_of]
    linarith⟩
  have hmul : h * h' = 1 := by
    ext i j
    change ((h : Matrix (Fin 2) (Fin 2) ℤ) * (h' : Matrix (Fin 2) (Fin 2) ℤ)) i j =
      (1 : Matrix (Fin 2) (Fin 2) ℤ) i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [h'] <;> linarith
  have hinv_eq : h⁻¹ = h' := inv_eq_of_mul_eq_one_right hmul
  rw [hinv_eq]
  simp [h']

/-- Any `g : SL(2, ℤ)` with `(g 1 0 : ZMod N) = 0` and `(g 1 1 : ZMod N) = u` factors uniquely
modulo `Γ(N)` as `liftSL2 N u * T ^ t.val`. -/
private lemma exists_liftSL2_mul_T_pow_mul_gamma {N : ℕ} [NeZero N] {u : (ZMod N)ˣ}
    {g : SL(2, ℤ)} (h10 : (g 1 0 : ZMod N) = 0) (h11 : (g 1 1 : ZMod N) = (u : ZMod N)) :
    ∃ (t : ZMod N) (γ : CongruenceSubgroup.Gamma N),
      g = liftSL2 N u * ModularGroup.T ^ t.val * (γ : SL(2, ℤ)) := by
  have hdet_g : (g 0 0 : ZMod N) * (g 1 1 : ZMod N) = 1 := by
    have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      have hd := g.2
      rw [Matrix.det_fin_two] at hd
      exact hd
    have hc := congrArg (Int.cast : ℤ → ZMod N) hdet
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_one, h10, mul_zero, sub_zero] at hc
    exact hc
  have hg00 : (g 0 0 : ZMod N) = ((u⁻¹ : (ZMod N)ˣ) : ZMod N) := by
    have h1 : (g 0 0 : ZMod N) * (u : ZMod N) = 1 := by rw [← h11]; exact hdet_g
    calc (g 0 0 : ZMod N)
        = (g 0 0 : ZMod N) * ((u : ZMod N) * ((u⁻¹ : (ZMod N)ˣ) : ZMod N)) := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      _ = ((g 0 0 : ZMod N) * (u : ZMod N)) * ((u⁻¹ : (ZMod N)ˣ) : ZMod N) := by ring
      _ = ((u⁻¹ : (ZMod N)ˣ) : ZMod N) := by rw [h1, one_mul]
  let g' : SL(2, ℤ) := (liftSL2 N u)⁻¹ * g
  have hL := liftSL2_entries N u
  have hLi := sl2_inv_entries (liftSL2 N u)
  have hmul' : ∀ i j : Fin 2, (g' i j : ZMod N) =
      (((liftSL2 N u)⁻¹ : SL(2, ℤ)) i 0 : ZMod N) * (g 0 j : ZMod N) +
      (((liftSL2 N u)⁻¹ : SL(2, ℤ)) i 1 : ZMod N) * (g 1 j : ZMod N) := by
    intro i j
    change (((((liftSL2 N u)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
      (g : Matrix (Fin 2) (Fin 2) ℤ)) i j : ZMod N) = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    push_cast; rfl
  have hg'00 : (g' 0 0 : ZMod N) = 1 := by
    rw [hmul' 0 0, hLi.1, hLi.2.1, Int.cast_neg, hL.2.2, hg00, h10, mul_zero, add_zero,
      ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hg'10 : (g' 1 0 : ZMod N) = 0 := by
    rw [hmul' 1 0, hLi.2.2.1, hLi.2.2.2, Int.cast_neg, hL.2.1, neg_zero, zero_mul, h10, mul_zero,
      add_zero]
  have hg'11 : (g' 1 1 : ZMod N) = 1 := by
    rw [hmul' 1 1, hLi.2.2.1, hLi.2.2.2, Int.cast_neg, hL.2.1, neg_zero, zero_mul, zero_add,
      hL.1, h11, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  let t : ZMod N := (g' 0 1 : ZMod N)
  let γ : SL(2, ℤ) := (ModularGroup.T ^ t.val)⁻¹ * g'
  have hT := T_pow_entries t.val
  have hTi := sl2_inv_entries (ModularGroup.T ^ t.val)
  have hmulγ : ∀ i j : Fin 2, (γ i j : ZMod N) =
      (((ModularGroup.T ^ t.val)⁻¹ : SL(2, ℤ)) i 0 : ZMod N) * (g' 0 j : ZMod N) +
      (((ModularGroup.T ^ t.val)⁻¹ : SL(2, ℤ)) i 1 : ZMod N) * (g' 1 j : ZMod N) := by
    intro i j
    change (((((ModularGroup.T ^ t.val)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
      (g' : Matrix (Fin 2) (Fin 2) ℤ)) i j : ZMod N) = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    push_cast; rfl
  have hγ_mem : γ ∈ CongruenceSubgroup.Gamma N := by
    rw [CongruenceSubgroup.Gamma_mem]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hmulγ 0 0, hTi.1, hTi.2.1, Int.cast_neg, hT.2.2.2, hg'00, hg'10]; simp
    · rw [hmulγ 0 1, hTi.1, hTi.2.1, Int.cast_neg, hT.2.2.2, hT.2.1, hg'11]
      simp [t]
    · rw [hmulγ 1 0, hTi.2.2.1, hTi.2.2.2, Int.cast_neg, hT.2.2.1, hT.1, hg'10]; simp
    · rw [hmulγ 1 1, hTi.2.2.1, hTi.2.2.2, Int.cast_neg, hT.2.2.1, hT.1, hg'11]; simp
  refine ⟨t, ⟨γ, hγ_mem⟩, ?_⟩
  change g = liftSL2 N u * ModularGroup.T ^ t.val * ((ModularGroup.T ^ t.val)⁻¹ * ((liftSL2 N u)⁻¹ * g))
  group

private lemma cuspCoeff_eq_liftSL2 {N : ℕ} [NeZero N] {f : ℂ → ℂ}
    (hinv : ∀ (γ : CongruenceSubgroup.Gamma N) (z : ℍ),
      f (((γ : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    {u : (ZMod N)ˣ} {g : SL(2, ℤ)}
    (h10 : (g 1 0 : ZMod N) = 0) (h11 : (g 1 1 : ZMod N) = (u : ZMod N)) :
    cuspCoeff N f g = cuspCoeff N f (liftSL2 N u) := by
  obtain ⟨t, γ, rfl⟩ := exists_liftSL2_mul_T_pow_mul_gamma h10 h11
  rw [cuspCoeff_mul_gamma_right hinv, cuspCoeff_mul_T_pow hinv]

private lemma cuspCoeff_liftSL2_neg {N : ℕ} [NeZero N] {f : ℂ → ℂ}
    (hinv : ∀ (γ : CongruenceSubgroup.Gamma N) (z : ℍ),
      f (((γ : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (u : (ZMod N)ˣ) :
    cuspCoeff N f (liftSL2 N (-u)) = cuspCoeff N f (liftSL2 N u) := by
  have hL := liftSL2_entries N u
  have h10 : ((-liftSL2 N u : SL(2, ℤ)) 1 0 : ZMod N) = 0 := by
    simp [Matrix.SpecialLinearGroup.coe_neg, hL.2.1]
  have h11 : ((-liftSL2 N u : SL(2, ℤ)) 1 1 : ZMod N) = ((-u : (ZMod N)ˣ) : ZMod N) := by
    simp [Matrix.SpecialLinearGroup.coe_neg, hL.2.2]
  rw [← cuspCoeff_eq_liftSL2 hinv h10 h11, cuspCoeff_neg]

private lemma rowAction_liftSL2_mul_T_pow {N : ℕ} [NeZero N] (b u : (ZMod N)ˣ) (k : ℕ) :
    rowAction N (0, (b : ZMod N)) (liftSL2 N u * ModularGroup.T ^ k) =
      (0, ((b * u : (ZMod N)ˣ) : ZMod N)) := by
  have hL := liftSL2_entries N u
  have hT := T_pow_entries k
  have hmul : ∀ i j : Fin 2, ((liftSL2 N u * ModularGroup.T ^ k : SL(2, ℤ)) i j : ZMod N) =
      ((liftSL2 N u : SL(2, ℤ)) i 0 : ZMod N) * ((ModularGroup.T ^ k : SL(2, ℤ)) 0 j : ZMod N) +
      ((liftSL2 N u : SL(2, ℤ)) i 1 : ZMod N) * ((ModularGroup.T ^ k : SL(2, ℤ)) 1 j : ZMod N) := by
    intro i j
    change (((liftSL2 N u : Matrix (Fin 2) (Fin 2) ℤ) *
      ((ModularGroup.T ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) i j : ZMod N) = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    push_cast; rfl
  apply Prod.ext
  · simp only [rowAction, zero_mul, zero_add]
    rw [hmul 1 0, hL.2.1, hT.2.2.1]
    simp
  · simp only [rowAction, zero_mul, zero_add]
    rw [hmul 1 1, hL.2.1, hL.2.2, hT.2.2.2]
    simp [Units.val_mul]

/-- Collapse the `SL(2, ℤ) ⧸ Γ(N)` sum from Section 5 onto the unit group `(ZMod N)ˣ`. -/
private lemma sum_hurwitz_mul_cuspCoeff_eq_zero {N : ℕ} [NeZero N]
    [Fintype (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N)]
    (hN : 2 ≤ N) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 4) {f : ℂ → ℂ}
    (hf_smooth : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (hf_inv : ∀ (γ : CongruenceSubgroup.Gamma N) (z : ℍ),
      f (((γ : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (hL2 : ∀ g : SL(2, ℤ),
      IntegrableOn (fun z : ℍ => ‖f ((g • z : ℍ) : ℂ)‖ ^ 2) ModularGroup.fd)
    (hf_eig : ∀ (z : ℍ),
      (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = lam • f (z : ℂ))
    (b : (ZMod N)ˣ) :
    let s : ℝ := (1 + Real.sqrt (1 - 4 * lam)) / 2
    ∑ u : (ZMod N)ˣ,
      HurwitzZeta.completedHurwitzZetaEven (ZMod.toAddCircle ((b * u : (ZMod N)ˣ) : ZMod N)) (2 * (s : ℂ)) *
        cuspCoeff N f (liftSL2 N u) = 0 := by
  intro s
  have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr (by omega)
  have hb0 : (b : ZMod N) ≠ 0 := b.isUnit.ne_zero
  have hsum0 := sum_epsteinC1_mul_cuspCoeff_eq_zero hN (b : ZMod N) hb0 hlam0 hlam1
    hf_smooth hf_inv hL2 hf_eig
  change ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
      epsteinC1 N (rowAction N (0, (b : ZMod N)) (Quotient.out q)).1
        (rowAction N (0, (b : ZMod N)) (Quotient.out q)).2 (s : ℂ) *
        cuspCoeff N f (Quotient.out q) = 0 at hsum0
  let S : Finset (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N) :=
    Finset.univ.filter (fun q => ((Quotient.out q : SL(2, ℤ)) 1 0 : ZMod N) = 0)
  have hfilter : (∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
      epsteinC1 N (rowAction N (0, (b : ZMod N)) (Quotient.out q)).1
        (rowAction N (0, (b : ZMod N)) (Quotient.out q)).2 (s : ℂ) *
        cuspCoeff N f (Quotient.out q)) =
      ∑ q ∈ S,
        epsteinC1 N (rowAction N (0, (b : ZMod N)) (Quotient.out q)).1
          (rowAction N (0, (b : ZMod N)) (Quotient.out q)).2 (s : ℂ) *
          cuspCoeff N f (Quotient.out q) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun q _ hq => ?_
    have h10 : ((Quotient.out q : SL(2, ℤ)) 1 0 : ZMod N) ≠ 0 := by
      simpa [S] using hq
    have hra : (rowAction N (0, (b : ZMod N)) (Quotient.out q)).1 ≠ 0 := by
      simp only [rowAction, zero_mul, zero_add]
      intro hmul
      apply h10
      have := congrArg (fun x => ((b⁻¹ : (ZMod N)ˣ) : ZMod N) * x) hmul
      simp only [mul_zero, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at this
      exact this
    simp [epsteinC1, hra]
  let φ : (ZMod N)ˣ × ZMod N → SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N :=
    fun p => QuotientGroup.mk (liftSL2 N p.1 * ModularGroup.T ^ p.2.val)
  have hφ_rel : ∀ p : (ZMod N)ˣ × ZMod N,
      (liftSL2 N p.1 * ModularGroup.T ^ p.2.val)⁻¹ * Quotient.out (φ p) ∈
        CongruenceSubgroup.Gamma N := fun p => by
    have hq : QuotientGroup.mk (Quotient.out (φ p)) =
        QuotientGroup.mk (liftSL2 N p.1 * ModularGroup.T ^ p.2.val) :=
      QuotientGroup.out_eq' (φ p)
    exact (QuotientGroup.eq.mp hq.symm)
  have hbij : (∑ p : (ZMod N)ˣ × ZMod N,
      epsteinC1 N (rowAction N (0, (b : ZMod N)) (Quotient.out (φ p))).1
        (rowAction N (0, (b : ZMod N)) (Quotient.out (φ p))).2 (s : ℂ) *
        cuspCoeff N f (Quotient.out (φ p))) =
      ∑ q ∈ S,
        epsteinC1 N (rowAction N (0, (b : ZMod N)) (Quotient.out q)).1
          (rowAction N (0, (b : ZMod N)) (Quotient.out q)).2 (s : ℂ) *
          cuspCoeff N f (Quotient.out q) := by
    refine Finset.sum_bij (fun p _ => φ p) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p _
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have hrel := hφ_rel p
      have hrow := rowAction_eq_of_gamma_rel (0 : ZMod N) (1 : ZMod N) hrel
      have h1 : (rowAction N (0, (1 : ZMod N)) (Quotient.out (φ p))).1 =
          ((Quotient.out (φ p) : SL(2, ℤ)) 1 0 : ZMod N) := by simp [rowAction]
      have h2 : (rowAction N (0, (1 : ZMod N)) (liftSL2 N p.1 * ModularGroup.T ^ p.2.val)).1 = 0 := by
        simpa using congrArg Prod.fst (rowAction_liftSL2_mul_T_pow 1 p.1 p.2.val)
      rw [← h1, hrow, h2]
    · intro p₁ _ p₂ _ hEq
      have hrel : (liftSL2 N p₁.1 * ModularGroup.T ^ p₁.2.val)⁻¹ *
          (liftSL2 N p₂.1 * ModularGroup.T ^ p₂.2.val) ∈ CongruenceSubgroup.Gamma N :=
        QuotientGroup.eq.mp hEq
      have hrow1 := rowAction_eq_of_gamma_rel (0 : ZMod N) (1 : ZMod N) hrel
      have hu12 : p₁.1 = p₂.1 := by
        have h1 := congrArg Prod.snd hrow1
        have hr2 := rowAction_liftSL2_mul_T_pow (1 : (ZMod N)ˣ) p₂.1 p₂.2.val
        have hr1 := rowAction_liftSL2_mul_T_pow (1 : (ZMod N)ˣ) p₁.1 p₁.2.val
        simp only [Units.val_one, one_mul] at hr1 hr2
        rw [hr2, hr1] at h1
        exact Units.ext h1.symm
      cases p₁ with
      | mk u₁ t₁ =>
      cases p₂ with
      | mk u₂ t₂ =>
      dsimp only at hu12 hrel
      subst hu12
      have hTrel : (ModularGroup.T ^ t₁.val)⁻¹ * (ModularGroup.T ^ t₂.val) ∈
          CongruenceSubgroup.Gamma N := by
        have heq : (ModularGroup.T ^ t₁.val)⁻¹ * (ModularGroup.T ^ t₂.val) =
            (liftSL2 N u₁ * ModularGroup.T ^ t₁.val)⁻¹ * (liftSL2 N u₁ * ModularGroup.T ^ t₂.val) := by
          group
        rw [heq]; exact hrel
      rw [CongruenceSubgroup.Gamma_mem] at hTrel
      have h01 := hTrel.2.1
      have hTi := sl2_inv_entries (ModularGroup.T ^ t₁.val)
      have hT1 := T_pow_entries t₁.val
      have hT2 := T_pow_entries t₂.val
      have hmul01 : ((((ModularGroup.T ^ t₁.val)⁻¹ * ModularGroup.T ^ t₂.val : SL(2, ℤ)) 0 1 : ℤ) : ZMod N) =
          t₂ - t₁ := by
        change (((((ModularGroup.T ^ t₁.val)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
          ((ModularGroup.T ^ t₂.val : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) 0 1 : ZMod N) = _
        rw [Matrix.mul_apply, Fin.sum_univ_two, hTi.1, hTi.2.1, hT1.2.2.2, hT1.2.1, hT2.2.1, hT2.2.2.2]
        push_cast
        simp [sub_eq_add_neg]
      rw [hmul01, sub_eq_zero] at h01
      subst h01
      rfl
    · intro q hq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      let g := Quotient.out q
      have hq_g : (g 1 0 : ZMod N) = 0 := hq
      have hdet_g : (g 0 0 : ZMod N) * (g 1 1 : ZMod N) = 1 := by
        have hd := g.2
        rw [Matrix.det_fin_two] at hd
        have hc := congrArg (Int.cast : ℤ → ZMod N) hd
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_one] at hc
        rw [hq_g, mul_zero, sub_zero] at hc
        exact hc
      let u : (ZMod N)ˣ := Units.mkOfMulEqOne (g 1 1 : ZMod N) (g 0 0 : ZMod N) (by rw [mul_comm]; exact hdet_g)
      have hu11 : (g 1 1 : ZMod N) = (u : ZMod N) := rfl
      obtain ⟨t, γ, hg_eq⟩ := exists_liftSL2_mul_T_pow_mul_gamma hq_g hu11
      refine ⟨(u, t), Finset.mem_univ _, ?_⟩
      change QuotientGroup.mk (liftSL2 N u * ModularGroup.T ^ t.val) = q
      rw [← QuotientGroup.out_eq' q]
      change QuotientGroup.mk (liftSL2 N u * ModularGroup.T ^ t.val) = QuotientGroup.mk g
      rw [QuotientGroup.eq, hg_eq]
      have heq : (liftSL2 N u * ModularGroup.T ^ t.val)⁻¹ *
          (liftSL2 N u * ModularGroup.T ^ t.val * (γ : SL(2, ℤ))) = (γ : SL(2, ℤ)) := by group
      rw [heq]
      exact γ.2
  have hterm : ∀ p : (ZMod N)ˣ × ZMod N,
      epsteinC1 N (rowAction N (0, (b : ZMod N)) (Quotient.out (φ p))).1
        (rowAction N (0, (b : ZMod N)) (Quotient.out (φ p))).2 (s : ℂ) *
        cuspCoeff N f (Quotient.out (φ p)) =
      (2 * ((N : ℂ) ^ (-2 * (s : ℂ)))) *
        (HurwitzZeta.completedHurwitzZetaEven (ZMod.toAddCircle ((b * p.1 : (ZMod N)ˣ) : ZMod N)) (2 * (s : ℂ)) *
          cuspCoeff N f (liftSL2 N p.1)) := by
    intro p
    have hrel := hφ_rel p
    have hrow := rowAction_eq_of_gamma_rel (0 : ZMod N) (b : ZMod N) hrel
    rw [hrow, rowAction_liftSL2_mul_T_pow b p.1 p.2.val]
    have hout_eq : Quotient.out (φ p) = (liftSL2 N p.1 * ModularGroup.T ^ p.2.val) *
        ((liftSL2 N p.1 * ModularGroup.T ^ p.2.val)⁻¹ * Quotient.out (φ p)) := by group
    have hcc : cuspCoeff N f (Quotient.out (φ p)) = cuspCoeff N f (liftSL2 N p.1) := by
      rw [hout_eq, cuspCoeff_mul_gamma_right hf_inv _ ⟨_, hrel⟩, cuspCoeff_mul_T_pow hf_inv]
    rw [hcc, epsteinC1, if_pos rfl, ← ZMod.toAddCircle_apply]
    ring
  rw [hfilter, ← hbij] at hsum0
  simp_rw [hterm] at hsum0
  rw [Fintype.sum_prod_type] at hsum0
  simp_rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum] at hsum0
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hfac_ne : (N : ℂ) * (2 * ((N : ℂ) ^ (-2 * (s : ℂ)))) ≠ 0 :=
    mul_ne_zero hNne (mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hNne)))
  rw [← mul_assoc] at hsum0
  exact (mul_eq_zero.mp hsum0).resolve_left hfac_ne

/-- Nonvanishing of the even Dirichlet character twist of `completedHurwitzZetaEven` for `Re(w) > 1`. -/
private lemma sum_char_mul_completedHurwitzZetaEven_ne_zero {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ (-1) = 1) {w : ℂ} (hw : 1 < w.re) :
    ∑ v : (ZMod N)ˣ,
      χ (v : ZMod N) * HurwitzZeta.completedHurwitzZetaEven (ZMod.toAddCircle (v : ZMod N)) w ≠ 0 := by
  have hEven : Function.Even (χ : ZMod N → ℂ) := by
    intro x
    rw [show -x = (-1 : ZMod N) * x by ring, map_mul, hχ, one_mul]
  have hw0 : w ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hw; linarith
  have hLne : LSeries (fun n : ℕ => χ n) w ≠ 0 :=
    DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ hw
  have hLeq : LSeries (fun n : ℕ => χ n) w =
      ((N : ℂ) ^ (-w) / Complex.Gammaℝ w) *
        ∑ v : (ZMod N)ˣ,
          χ (v : ZMod N) * HurwitzZeta.completedHurwitzZetaEven (ZMod.toAddCircle (v : ZMod N)) w := by
    rw [← ZMod.LFunction_eq_LSeries χ hw, ZMod.LFunction_def_even hEven w]
    have hsum_eq : (∑ j : ZMod N, χ j * HurwitzZeta.hurwitzZetaEven (ZMod.toAddCircle j) w) =
        (∑ v : (ZMod N)ˣ,
          χ (v : ZMod N) * HurwitzZeta.completedHurwitzZetaEven (ZMod.toAddCircle (v : ZMod N)) w) /
          Complex.Gammaℝ w := by
      have hsub : (∑ j : ZMod N, χ j * HurwitzZeta.hurwitzZetaEven (ZMod.toAddCircle j) w) =
          ∑ j ∈ Finset.univ.image (Units.val : (ZMod N)ˣ → ZMod N),
            χ j * HurwitzZeta.hurwitzZetaEven (ZMod.toAddCircle j) w := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
        have hnu : ¬ IsUnit j := by
          intro ⟨u, hu⟩
          exact hj (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hu⟩)
        rw [MulChar.map_nonunit χ hnu, zero_mul]
      rw [hsub, Finset.sum_image (fun a _ b _ h => Units.ext h), Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [HurwitzZeta.hurwitzZetaEven_def_of_ne_or_ne (Or.inr hw0), mul_div_assoc]
    rw [hsum_eq]
    ring
  intro hzero
  rw [hzero, mul_zero] at hLeq
  exact hLne hLeq

/-- Vanishing of `cuspCoeff N f 1` for every level `N ≥ 2` and eigenvalue `0 < lam < 1 / 4`. -/
private lemma cuspCoeff_one_eq_zero {N : ℕ} [NeZero N]
    (hN : 2 ≤ N) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 4) {f : ℂ → ℂ}
    (hf_smooth : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (hf_inv : ∀ (γ : CongruenceSubgroup.Gamma N) (z : ℍ),
      f (((γ : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (hL2 : ∀ g : SL(2, ℤ),
      IntegrableOn (fun z : ℍ => ‖f ((g • z : ℍ) : ℂ)‖ ^ 2) ModularGroup.fd)
    (hf_eig : ∀ (z : ℍ),
      (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = lam • f (z : ℂ)) :
    cuspCoeff N f 1 = 0 := by
  have hfin : (CongruenceSubgroup.Gamma N).FiniteIndex := CongruenceSubgroup.instFiniteIndexGamma N
  let _ : Fintype (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N) := Subgroup.fintypeQuotientOfFiniteIndex
  let s : ℝ := (1 + Real.sqrt (1 - 4 * lam)) / 2
  have hs0 : 1 / 2 < s := by
    have hsq : 0 < Real.sqrt (1 - 4 * lam) := Real.sqrt_pos.mpr (by linarith)
    dsimp only [s]; linarith
  have hw_re : 1 < (2 * (s : ℂ)).re := by
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat, Complex.ofReal_im,
      mul_zero, sub_zero]
    linarith
  have hchar_zero : ∀ χ : DirichletCharacter ℂ N,
      ∑ u : (ZMod N)ˣ, χ ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * cuspCoeff N f (liftSL2 N u) = 0 := by
    intro χ
    have hsq : χ (-1) ^ 2 = 1 := by
      rw [sq, ← map_mul]
      norm_num
    rcases sq_eq_one_iff.mp hsq with hχ_even | hχ_odd
    · have hsum_b : (∑ b : (ZMod N)ˣ, χ (b : ZMod N) *
          ∑ u : (ZMod N)ˣ,
            HurwitzZeta.completedHurwitzZetaEven (ZMod.toAddCircle ((b * u : (ZMod N)ˣ) : ZMod N)) (2 * (s : ℂ)) *
              cuspCoeff N f (liftSL2 N u)) = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [sum_hurwitz_mul_cuspCoeff_eq_zero hN hlam0 hlam1 hf_smooth hf_inv hL2 hf_eig b, mul_zero]
      have hfactor : (∑ b : (ZMod N)ˣ, χ (b : ZMod N) *
          ∑ u : (ZMod N)ˣ,
            HurwitzZeta.completedHurwitzZetaEven (ZMod.toAddCircle ((b * u : (ZMod N)ˣ) : ZMod N)) (2 * (s : ℂ)) *
              cuspCoeff N f (liftSL2 N u)) =
          (∑ v : (ZMod N)ˣ,
            χ (v : ZMod N) * HurwitzZeta.completedHurwitzZetaEven (ZMod.toAddCircle (v : ZMod N)) (2 * (s : ℂ))) *
          (∑ u : (ZMod N)ˣ, χ ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * cuspCoeff N f (liftSL2 N u)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_mul]
        refine Fintype.sum_equiv (Equiv.mulRight u) _ _ fun b => ?_
        change χ (b : ZMod N) * (HurwitzZeta.completedHurwitzZetaEven (ZMod.toAddCircle ((b * u : (ZMod N)ˣ) : ZMod N)) (2 * (s : ℂ)) *
            cuspCoeff N f (liftSL2 N u)) =
          χ ((b * u : (ZMod N)ˣ) : ZMod N) * HurwitzZeta.completedHurwitzZetaEven (ZMod.toAddCircle ((b * u : (ZMod N)ˣ) : ZMod N)) (2 * (s : ℂ)) *
            (χ ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * cuspCoeff N f (liftSL2 N u))
        have hχ_split : χ (b : ZMod N) =
            χ ((b * u : (ZMod N)ˣ) : ZMod N) * χ ((u⁻¹ : (ZMod N)ˣ) : ZMod N) := by
          rw [← map_mul, ← Units.val_mul, mul_assoc, mul_inv_cancel, mul_one]
        rw [hχ_split]
        ring
      rw [hfactor] at hsum_b
      exact (mul_eq_zero.mp hsum_b).resolve_left
        (sum_char_mul_completedHurwitzZetaEven_ne_zero χ hχ_even hw_re)
    · let Tsum : ℂ := ∑ u : (ZMod N)ˣ, χ ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * cuspCoeff N f (liftSL2 N u)
      have hneg : Tsum = -Tsum := by
        dsimp only [Tsum]
        rw [← Finset.sum_neg_distrib]
        refine Fintype.sum_equiv (Equiv.neg (ZMod N)ˣ) _ _ fun u => ?_
        simp only [Equiv.neg_apply, cuspCoeff_liftSL2_neg hf_inv]
        have hinv : (((-u)⁻¹ : (ZMod N)ˣ) : ZMod N) = (-1 : ZMod N) * ((u⁻¹ : (ZMod N)ˣ) : ZMod N) := by
          rw [inv_neg, Units.val_neg, neg_one_mul]
        rw [hinv, map_mul, hχ_odd]
        ring
      have h2 : (2 : ℂ) * Tsum = 0 := by linear_combination hneg
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have horth : (∑ χ : DirichletCharacter ℂ N,
      ∑ u : (ZMod N)ˣ, χ ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * cuspCoeff N f (liftSL2 N u)) = 0 :=
    Finset.sum_eq_zero fun χ _ => hchar_zero χ
  rw [Finset.sum_comm] at horth
  simp_rw [← Finset.sum_mul, DirichletCharacter.sum_characters_eq] at horth
  have hsingle : (∑ u : (ZMod N)ˣ,
      (if ((u⁻¹ : (ZMod N)ˣ) : ZMod N) = 1 then (N.totient : ℂ) else 0) *
        cuspCoeff N f (liftSL2 N u)) = (N.totient : ℂ) * cuspCoeff N f (liftSL2 N 1) := by
    rw [Finset.sum_eq_single (1 : (ZMod N)ˣ)]
    · simp
    · intro u _ hu
      have hne : ((u⁻¹ : (ZMod N)ˣ) : ZMod N) ≠ 1 := by
        intro h1
        apply hu
        have h1' : u⁻¹ = 1 := Units.ext h1
        simpa using congrArg Inv.inv h1'
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ 1) h
  rw [hsingle] at horth
  have htot_ne : (N.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne'
  have hlift1 : cuspCoeff N f (liftSL2 N 1) = 0 := (mul_eq_zero.mp horth).resolve_left htot_ne
  have h10 : ((1 : SL(2, ℤ)) 1 0 : ZMod N) = 0 := by simp
  have h11 : ((1 : SL(2, ℤ)) 1 1 : ZMod N) = ((1 : (ZMod N)ˣ) : ZMod N) := by simp
  rw [cuspCoeff_eq_liftSL2 hf_inv h10 h11, hlift1]

/-- Final assembly for `wp-selberg-s-1-4-conjecture.R3.H1`. -/
private theorem selberg_residual_spectrum_trivial :
    OMA.R_wp_selberg_s_1_4_conjecture_R3.H1 := by
  intro N hN f eigenvalue hlam0 hlam1 hf_smooth _hf_ne hf_inv hL2 hf_eig g y hy
  let f_g : ℂ → ℂ := fun z => f (mobiusC g z)
  let M : ℕ := 2 * N
  have hM2 : 2 ≤ M := by dsimp only [M]; omega
  have hMne : M ≠ 0 := by omega
  let _ : NeZero M := ⟨hMne⟩
  have hfg_smooth : ContDiffOn ℝ ∞ f_g {z : ℂ | 0 < z.im} :=
    contDiffOn_comp_mobiusC hf_smooth g
  have hfg_inv_N : ∀ (γ : CongruenceSubgroup.Gamma N) (z : ℍ),
      f_g (((γ : SL(2, ℤ)) • z : ℍ) : ℂ) = f_g (z : ℂ) :=
    gamma_inv_comp_mobiusC hf_inv g
  have hfg_inv_M : ∀ (γ : CongruenceSubgroup.Gamma M) (z : ℍ),
      f_g (((γ : SL(2, ℤ)) • z : ℍ) : ℂ) = f_g (z : ℂ) := by
    intro γ z
    exact hfg_inv_N ⟨(γ : SL(2, ℤ)), gamma_le_of_dvd ⟨2, by dsimp only [M]; ring⟩ γ.2⟩ z
  have hfg_L2 : ∀ h : SL(2, ℤ),
      IntegrableOn (fun z : ℍ => ‖f_g ((h • z : ℍ) : ℂ)‖ ^ 2) ModularGroup.fd := by
    intro h
    have heq : (fun z : ℍ => ‖f_g ((h • z : ℍ) : ℂ)‖ ^ 2) =
        (fun z : ℍ => ‖f (((g * h) • z : ℍ) : ℂ)‖ ^ 2) := by
      ext z
      dsimp only [f_g]
      rw [mobiusC_eq_smul g (h • z), mul_smul]
    rw [heq]
    exact hL2 (g * h)
  have hfg_eig : ∀ z : ℍ,
      (-(z.im ^ 2)) • Laplacian.laplacian f_g (z : ℂ) = eigenvalue • f_g (z : ℂ) := by
    intro z
    rw [hypLaplacian_comp_mobiusC hf_smooth g z, hf_eig (g • z), ← mobiusC_eq_smul g z]
  have hcc0 : cuspCoeff M f_g 1 = 0 :=
    cuspCoeff_one_eq_zero hM2 hlam0 hlam1 hfg_smooth hfg_inv_M hfg_L2 hfg_eig
  have hctM : constTerm M f_g y = 0 := by
    have h1 := constTerm_eq_cuspCoeff_mul hlam0 hlam1 hfg_smooth hfg_inv_M hfg_L2 hfg_eig 1 y hy
    simpa [hcc0, mobiusC] using h1
  have hper : Function.Periodic (fun x : ℝ => f_g ((x : ℂ) + (y : ℂ) * I)) (N : ℝ) :=
    periodic_of_gamma_inv hfg_inv_N y hy
  have hcont_x : Continuous (fun x : ℝ => f_g ((x : ℂ) + (y : ℂ) * I)) :=
    hfg_smooth.continuousOn.comp_continuous (by fun_prop) (fun x => by simp [hy])
  have hdouble : constTerm M f_g y = 2 * constTerm N f_g y := by
    simp only [constTerm, M, Nat.cast_mul, Nat.cast_ofNat]
    have hsplit : (∫ x in (0 : ℝ)..(2 * (N : ℝ)), f_g ((x : ℂ) + (y : ℂ) * I)) =
        (∫ x in (0 : ℝ)..(N : ℝ), f_g ((x : ℂ) + (y : ℂ) * I)) +
        (∫ x in (N : ℝ)..(2 * (N : ℝ)), f_g ((x : ℂ) + (y : ℂ) * I)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont_x.intervalIntegrable (μ := volume) 0 (N : ℝ))
        (hcont_x.intervalIntegrable (μ := volume) (N : ℝ) (2 * (N : ℝ)))).symm
    have hsecond : (∫ x in (N : ℝ)..(2 * (N : ℝ)), f_g ((x : ℂ) + (y : ℂ) * I)) =
        ∫ x in (0 : ℝ)..(N : ℝ), f_g ((x : ℂ) + (y : ℂ) * I) := by
      have h2N : (2 : ℝ) * (N : ℝ) = (N : ℝ) + (N : ℝ) := by ring
      rw [h2N]
      simpa [zero_add] using hper.intervalIntegral_add_eq (N : ℝ) 0
    rw [hsplit, hsecond, two_mul]
  rw [hdouble] at hctM
  exact (mul_eq_zero.mp hctM).resolve_left two_ne_zero

end CharacterOrthogonality

end SelbergResidualSpectrumSub2

theorem OMA.solution : OMA.R_wp_selberg_s_1_4_conjecture_R3.H1 :=
  SelbergResidualSpectrumSub2.selberg_residual_spectrum_trivial
