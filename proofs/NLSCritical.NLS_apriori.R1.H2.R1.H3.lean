import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1
import Mathlib


/-!
Reduction `NLSCritical.NLS_apriori.R1.H2.R1.H3.R1` of the 3D interaction Morawetz inequality
`NLSCritical.NLS_apriori.R1.H2.R1.H3` for the energy-critical defocusing NLS.
Credit: @ssydyc2

- `H1`: Energy conservation for local Schwartz solutions on `[-l, l]`.
- `H2`: A priori 3D interaction Morawetz `L^4_{t,x}` estimate in terms of initial `L^2` mass
  and any uniform energy upper bound `E` on `[-l, l]` (CKSTT 2004 / Tao Prop. 5.29).
- `main`: applies `H2` with `E = NLSCritical.energy (s.u 0)` justified by `H1`.
-/

namespace OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H3_R1

/-- Conservation of Hamiltonian energy for local Schwartz solutions of the 3D energy-critical
defocusing NLS on `[-l, l]`. -/
def H1 : Prop :=
  ∀ l > 0, ∀ s : NLSCritical.LocalSchwartzSolution l,
    ∀ t ∈ Set.Icc (-l) l, NLSCritical.energy (s.u t) = NLSCritical.energy (s.u 0)

/-- A priori 3D interaction Morawetz estimate for local Schwartz solutions under a uniform
energy bound on `[-l, l]`: purely differential/IBP estimate requiring no Strichartz machinery. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ l > 0, ∀ s : NLSCritical.LocalSchwartzSolution l,
    ∀ E : ℝ, (∀ t ∈ Set.Icc (-l) l, NLSCritical.energy (s.u t) ≤ E) →
      ∫ t in Set.Icc (-l) l, ∫ x, ‖s.u t x‖ ^ 4 ≤
        C * (∫ x, ‖s.u 0 x‖ ^ 2) ^ (3 / 2 : ℝ) * E ^ (1 / 2 : ℝ)

theorem main : H1 → H2 → OMA.R_NLSCritical_NLS_apriori_R1_H2_R1.H3 := by
  intro hE hIM
  rcases hIM with ⟨C, hC, hbound⟩
  exact ⟨C, hC, fun l hl s =>
    hbound l hl s (NLSCritical.energy (s.u 0)) (fun t ht => (hE l hl s t ht).le)⟩

end OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H3_R1


/-!
Proof of `NLSCritical.NLS_apriori.R1.H2.R1.H3.R1.H1`:
Conservation of Hamiltonian energy for local Schwartz solutions of the 3D energy-critical
defocusing NLS on `[-l, l]`.

Method (elementary convexity + Dini-derivative argument, requiring no Strichartz estimates):
1. 3D coordinate partial derivatives, smooth radial cutoff, 1st-order complex IBP, and
   differentiation under compactly supported integrals.
2. 3D Gagliardo-Nirenberg-Sobolev inequality `∫ ‖f‖^6 ≤ 4096 * (∑_j ∫ ‖∂_j f‖^2)^3` for
   Schwartz functions via 1D FTC and Loomis-Whitney (nested `lintegral` Cauchy-Schwarz).
3. Continuity on `[-l, l]` of `NLSCritical.energy (s.u t)` and of smooth gradient/nonlinear
   pairings, deduced from `s.C0H1` and the 3D Sobolev inequality.
4. Weak time-derivative `HasDerivAt` of `τ ↦ ∫ Re(φ * u(τ))` via cutoff `χ_R`, 1st-order
   spatial IBP, `s.C0H1`, `s.L10_loc`, and dominated convergence as `R → ∞`.
5. Convexity of the energy functional gives `E(t₁) - E(t₀) ≥ g_{t₀}(t₁) - g_{t₀}(t₀)` with
   `HasDerivAt g_{t₀} 0 t₀` for every `t₀ ∈ (-l, l)`, forcing both one-sided Dini derivatives
   to trap `E` to be constant on `(-l, l)` and hence on `[-l, l]` by continuity.
-/

namespace OMA.Energy3D

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators ContDiff Laplacian

abbrev R3 := EuclideanSpace ℝ (Fin 3)

noncomputable def e3 (j : Fin 3) : R3 := EuclideanSpace.single j (1 : ℝ)

noncomputable def pd (j : Fin 3) (f : R3 → ℝ) (x : R3) : ℝ := fderiv ℝ f x (e3 j)

noncomputable def pdc (j : Fin 3) (f : R3 → ℂ) (x : R3) : ℂ := fderiv ℝ f x (e3 j)

/- Section 1: 3D partial derivatives, cutoffs, IBP, and compactly supported time derivatives -/

lemma norm_e3 (j : Fin 3) : ‖e3 j‖ = 1 := by
  simp [e3, PiLp.norm_single]

lemma hasCompactSupport_fderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : R3 → F} (hf : HasCompactSupport f) (v : R3) :
    HasCompactSupport (fun x => fderiv ℝ f x v) :=
  (hf.fderiv ℝ).comp_left (g := fun L : R3 →L[ℝ] F => L v) rfl

lemma contDiff_infty_fderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : R3 → F} (hf : ContDiff ℝ ∞ f) (v : R3) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ f x v) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma pdc_re (j : Fin 3) {f : R3 → ℂ} {x : R3} (hf : DifferentiableAt ℝ f x) :
    pd j (fun y => (f y).re) x = (pdc j f x).re := by
  have h : HasFDerivAt (fun y => (f y).re) (Complex.reCLM.comp (fderiv ℝ f x)) x :=
    Complex.reCLM.hasFDerivAt.comp x hf.hasFDerivAt
  change fderiv ℝ (fun y => (f y).re) x (e3 j) = (fderiv ℝ f x (e3 j)).re
  rw [h.fderiv]; rfl

lemma pdc_im (j : Fin 3) {f : R3 → ℂ} {x : R3} (hf : DifferentiableAt ℝ f x) :
    pd j (fun y => (f y).im) x = (pdc j f x).im := by
  have h : HasFDerivAt (fun y => (f y).im) (Complex.imCLM.comp (fderiv ℝ f x)) x :=
    Complex.imCLM.hasFDerivAt.comp x hf.hasFDerivAt
  change fderiv ℝ (fun y => (f y).im) x (e3 j) = (fderiv ℝ f x (e3 j)).im
  rw [h.fderiv]; rfl

lemma pdc_ofReal_mul (j : Fin 3) {a : R3 → ℝ} {f : R3 → ℂ} {x : R3}
    (ha : DifferentiableAt ℝ a x) (hf : DifferentiableAt ℝ f x) :
    pdc j (fun y => (a y : ℂ) * f y) x = (pd j a x : ℂ) * f x + (a x : ℂ) * pdc j f x := by
  have ha_c : HasFDerivAt (fun y => (a y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ a x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x ha.hasFDerivAt
  have h : HasFDerivAt (fun y => (a y : ℂ) * f y)
      ((a x : ℂ) • fderiv ℝ f x + f x • (Complex.ofRealCLM.comp (fderiv ℝ a x))) x :=
    ha_c.mul hf.hasFDerivAt
  change fderiv ℝ (fun y => (a y : ℂ) * f y) x (e3 j) = _
  rw [h.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    smul_eq_mul]
  change (a x : ℂ) * pdc j f x + f x * (pd j a x : ℂ) = _
  ring

lemma laplacian_eq_sum_pdc {u : R3 → ℂ} (hu : ContDiff ℝ 2 u) (x : R3) :
    Δ u x = ∑ j : Fin 3, pdc j (pdc j u) x := by
  have hlap := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin 3) ℝ)) x
  rw [hlap]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply]
  have hfd_u : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := 1) (by norm_num)
  have hcomp : fderiv ℝ (fun y => fderiv ℝ u y (e3 j)) x =
      (ContinuousLinearMap.apply ℝ ℂ (e3 j)).comp (fderiv ℝ (fderiv ℝ u) x) :=
    ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).hasFDerivAt.comp x
      (hfd_u.differentiable (by simp) x).hasFDerivAt).fderiv
  change fderiv ℝ (fderiv ℝ u) x (e3 j) (e3 j) = fderiv ℝ (fun y => fderiv ℝ u y (e3 j)) x (e3 j)
  rw [hcomp]; rfl

lemma ibp_line_real {g f : R3 → ℝ} (hg : ContDiff ℝ 1 g) (hg_supp : HasCompactSupport g)
    (hf : ContDiff ℝ 1 f) (j : Fin 3) (x₀ : R3) :
    ∫ s : ℝ, g (x₀ + s • e3 j) * pd j f (x₀ + s • e3 j) =
      - ∫ s : ℝ, pd j g (x₀ + s • e3 j) * f (x₀ + s • e3 j) := by
  have hdg_cont : Continuous (pd j g) := (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdf_cont : Continuous (pd j f) := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdg_supp : HasCompactSupport (pd j g) := hasCompactSupport_fderiv_apply hg_supp (e3 j)
  have hline_at : ∀ s : ℝ, HasDerivAt (fun r : ℝ => x₀ + r • e3 j) (e3 j) s := fun s => by
    simpa using (hasDerivAt_id s).smul_const (e3 j) |>.const_add x₀
  have hcont_line : Continuous (fun s : ℝ => x₀ + s • e3 j) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hsupp_slice : ∀ {φ : R3 → ℝ}, HasCompactSupport φ →
      HasCompactSupport (fun s : ℝ => φ (x₀ + s • e3 j)) := by
    intro φ hφ
    obtain ⟨R, hR⟩ := hφ.isBounded.subset_closedBall (0 : R3)
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(max R 0 + ‖x₀‖)) (b := max R 0 + ‖x₀‖)) ?_
    intro s hs
    have hmem : x₀ + s • e3 j ∈ tsupport φ := subset_tsupport φ hs
    have hleR : ‖x₀ + s • e3 j‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
    have habs : |s| ≤ ‖x₀ + s • e3 j‖ + ‖x₀‖ := by
      have h1 : |s| = ‖s • e3 j‖ := by rw [norm_smul, Real.norm_eq_abs, norm_e3, mul_one]
      calc |s| = ‖s • e3 j‖ := h1
        _ = ‖(x₀ + s • e3 j) - x₀‖ := by congr 1; abel
        _ ≤ ‖x₀ + s • e3 j‖ + ‖x₀‖ := norm_sub_le _ _
    exact abs_le.mp (by linarith [le_max_left R 0])
  have ha_supp := hsupp_slice hg_supp
  have ha'_supp := hsupp_slice hdg_supp
  exact MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun s _ => (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (hline_at s))
    (fun s _ => (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (hline_at s))
    (((hg.continuous.comp hcont_line).mul (hdf_cont.comp hcont_line)).integrable_of_hasCompactSupport
      ha_supp.mul_right)
    (((hdg_cont.comp hcont_line).mul (hf.continuous.comp hcont_line)).integrable_of_hasCompactSupport
      ha'_supp.mul_right)
    (((hg.continuous.comp hcont_line).mul (hf.continuous.comp hcont_line)).integrable_of_hasCompactSupport
      ha_supp.mul_right)

lemma ibp_coord_real {g f : R3 → ℝ} (hg : ContDiff ℝ 1 g) (hg_supp : HasCompactSupport g)
    (hf : ContDiff ℝ 1 f) (j : Fin 3) :
    ∫ x : R3, g x * pd j f x = - ∫ x : R3, pd j g x * f x := by
  have hdg_cont : Continuous (pd j g) := (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdf_cont : Continuous (pd j f) := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdg_supp : HasCompactSupport (pd j g) := hasCompactSupport_fderiv_apply hg_supp (e3 j)
  have hint_lhs : Integrable (fun x : R3 => g x * pd j f x) volume :=
    (hg.continuous.mul hdf_cont).integrable_of_hasCompactSupport hg_supp.mul_right
  have hint_rhs : Integrable (fun x : R3 => pd j g x * f x) volume :=
    (hdg_cont.mul hf.continuous).integrable_of_hasCompactSupport hdg_supp.mul_right
  let e_j : R3 ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) j)
  have he_mp : MeasurePreserving e_j (volume : Measure R3) ((volume : Measure ℝ).prod volume) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) j)
  have hrewrite : ∀ (F : R3 → ℝ), Integrable F volume →
      ∫ x : R3, F x = ∫ y : Fin 2 → ℝ, ∫ s : ℝ, F (e_j.symm (s, y)) := fun F hF => by
    rw [← he_mp.symm.integral_comp e_j.symm.measurableEmbedding F]
    have hF' : Integrable (fun p : ℝ × (Fin 2 → ℝ) => F (e_j.symm p)) (volume.prod volume) :=
      (he_mp.symm.integrable_comp_emb e_j.symm.measurableEmbedding).mpr hF
    rw [integral_prod_symm _ hF']
  rw [hrewrite _ hint_lhs, hrewrite _ hint_rhs, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hslice : ∀ s : ℝ, e_j.symm (s, y) = e_j.symm (0, y) + s • e3 j := fun s => by
    ext i
    dsimp only [e_j, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
      MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp,
      MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp [e3]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
      simp [e3, Fin.succAbove_ne]
  have hL : ∫ s : ℝ, g (e_j.symm (s, y)) * pd j f (e_j.symm (s, y)) =
      ∫ s : ℝ, g (e_j.symm (0, y) + s • e3 j) * pd j f (e_j.symm (0, y) + s • e3 j) :=
    integral_congr_ae (Eventually.of_forall fun s => by dsimp only; rw [hslice s])
  have hR : ∫ s : ℝ, pd j g (e_j.symm (s, y)) * f (e_j.symm (s, y)) =
      ∫ s : ℝ, pd j g (e_j.symm (0, y) + s • e3 j) * f (e_j.symm (0, y) + s • e3 j) :=
    integral_congr_ae (Eventually.of_forall fun s => by dsimp only; rw [hslice s])
  dsimp only
  rw [hL, hR]
  exact ibp_line_real hg hg_supp hf j (e_j.symm (0, y))

lemma ibp_coord_complex_re {g f : R3 → ℂ} (hg : ContDiff ℝ 1 g) (hg_supp : HasCompactSupport g)
    (hf : ContDiff ℝ 1 f) (j : Fin 3) :
    ∫ x : R3, (g x * pdc j f x).re = - ∫ x : R3, (pdc j g x * f x).re := by
  have hg_re : ContDiff ℝ 1 (fun x => (g x).re) := Complex.reCLM.contDiff.comp hg
  have hg_im : ContDiff ℝ 1 (fun x => (g x).im) := Complex.imCLM.contDiff.comp hg
  have hf_re : ContDiff ℝ 1 (fun x => (f x).re) := Complex.reCLM.contDiff.comp hf
  have hf_im : ContDiff ℝ 1 (fun x => (f x).im) := Complex.imCLM.contDiff.comp hf
  have hgs_re : HasCompactSupport (fun x => (g x).re) := hg_supp.comp_left rfl
  have hgs_im : HasCompactSupport (fun x => (g x).im) := hg_supp.comp_left rfl
  have hdg_re_c : Continuous (pd j (fun x => (g x).re)) :=
    (hg_re.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdg_im_c : Continuous (pd j (fun x => (g x).im)) :=
    (hg_im.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdf_re_c : Continuous (pd j (fun x => (f x).re)) :=
    (hf_re.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdf_im_c : Continuous (pd j (fun x => (f x).im)) :=
    (hf_im.continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 := ibp_coord_real hg_re hgs_re hf_re j
  have h2 := ibp_coord_real hg_im hgs_im hf_im j
  have hint1 : Integrable (fun x : R3 => (g x).re * pd j (fun y => (f y).re) x) volume :=
    (hg_re.continuous.mul hdf_re_c).integrable_of_hasCompactSupport hgs_re.mul_right
  have hint2 : Integrable (fun x : R3 => (g x).im * pd j (fun y => (f y).im) x) volume :=
    (hg_im.continuous.mul hdf_im_c).integrable_of_hasCompactSupport hgs_im.mul_right
  have hint3 : Integrable (fun x : R3 => pd j (fun y => (g y).re) x * (f x).re) volume :=
    (hdg_re_c.mul hf_re.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hgs_re (e3 j)).mul_right
  have hint4 : Integrable (fun x : R3 => pd j (fun y => (g y).im) x * (f x).im) volume :=
    (hdg_im_c.mul hf_im.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hgs_im (e3 j)).mul_right
  have hL : (fun x : R3 => (g x * pdc j f x).re) =
      fun x => (g x).re * pd j (fun y => (f y).re) x - (g x).im * pd j (fun y => (f y).im) x := by
    ext x
    rw [Complex.mul_re, pdc_re j (hf.differentiable (by simp) x),
      pdc_im j (hf.differentiable (by simp) x)]
  have hR : (fun x : R3 => (pdc j g x * f x).re) =
      fun x => pd j (fun y => (g y).re) x * (f x).re - pd j (fun y => (g y).im) x * (f x).im := by
    ext x
    rw [Complex.mul_re, pdc_re j (hg.differentiable (by simp) x),
      pdc_im j (hg.differentiable (by simp) x)]
  rw [hL, hR, integral_sub hint1 hint2, integral_sub hint3 hint4, h1, h2]
  ring

/- Smooth radial cutoff χ_R -/

noncomputable def cutoffBump : ContDiffBump (0 : R3) where
  rIn := 1
  rOut := 2
  rIn_pos := one_pos
  rIn_lt_rOut := by norm_num

noncomputable def cutoffFun (R : ℝ) (x : R3) : ℝ :=
  cutoffBump (R⁻¹ • x)

lemma contDiff_cutoffFun (R : ℝ) : ContDiff ℝ ∞ (cutoffFun R) :=
  (cutoffBump.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.const_smul R⁻¹)

lemma cutoffFun_nonneg (R : ℝ) (x : R3) : 0 ≤ cutoffFun R x := cutoffBump.nonneg
lemma cutoffFun_le_one (R : ℝ) (x : R3) : cutoffFun R x ≤ 1 := cutoffBump.le_one

lemma cutoffFun_eq_one_of_norm_le {R : ℝ} (hR : 0 < R) {x : R3} (hx : ‖x‖ ≤ R) :
    cutoffFun R x = 1 := by
  apply cutoffBump.one_of_mem_closedBall
  simp only [cutoffBump, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hR, inv_mul_le_iff₀ hR, mul_one]
  exact hx

lemma cutoffFun_eq_zero_of_le_norm {R : ℝ} (hR : 0 < R) {x : R3} (hx : 2 * R ≤ ‖x‖) :
    cutoffFun R x = 0 := by
  apply cutoffBump.zero_of_le_dist
  simp only [cutoffBump, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR,
    le_inv_mul_iff₀ hR]
  linarith

lemma hasCompactSupport_cutoffFun {R : ℝ} (hR : 0 < R) : HasCompactSupport (cutoffFun R) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) (2 * R)) ?_
  intro x hx
  simp only [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt; push Not at hgt
  exact hx (cutoffFun_eq_zero_of_le_norm hR hgt.le)

lemma pd_cutoffFun_eq {R : ℝ} (j : Fin 3) (x : R3) :
    pd j (cutoffFun R) x = R⁻¹ * pd j cutoffBump (R⁻¹ • x) := by
  have h1 : HasFDerivAt (fun y : R3 => R⁻¹ • y) (R⁻¹ • ContinuousLinearMap.id ℝ R3) x :=
    (hasFDerivAt_id x).const_smul R⁻¹
  have h2 : HasFDerivAt cutoffBump (fderiv ℝ cutoffBump (R⁻¹ • x)) (R⁻¹ • x) :=
    ((cutoffBump.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasFDerivAt
  have hcomp : fderiv ℝ (fun y : R3 => cutoffBump (R⁻¹ • y)) x =
      (fderiv ℝ cutoffBump (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ R3) :=
    (h2.comp x h1).fderiv
  change fderiv ℝ (fun y => cutoffBump (R⁻¹ • y)) x (e3 j) = _
  rw [hcomp]
  simp [pd, smul_eq_mul]

lemma cutoffFun_pd_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ (R : ℝ), 0 < R → ∀ (j : Fin 3) (x : R3),
      |pd j (cutoffFun R) x| ≤ M / R := by
  have hχ : ContDiff ℝ ∞ cutoffBump := cutoffBump.contDiff (n := (⊤ : ℕ∞))
  have hb1 : ∀ j : Fin 3, ∃ C : ℝ, ∀ y : R3, |pd j cutoffBump y| ≤ C := fun j => by
    have hc := (contDiff_infty_fderiv_apply hχ (e3 j)).continuous
    have hs := hasCompactSupport_fderiv_apply cutoffBump.hasCompactSupport (e3 j)
    obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc
    exact ⟨C, fun y => by dsimp only [pd]; simpa [Real.norm_eq_abs] using hC y⟩
  choose C1 hC1 using hb1
  let M : ℝ := 1 + ∑ j : Fin 3, max (C1 j) 0
  have hMpos : 0 < M := by
    have h1 : 0 ≤ ∑ j : Fin 3, max (C1 j) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
    linarith
  refine ⟨M, hMpos, fun R hR j x => ?_⟩
  have hC1_le : C1 j ≤ M := by
    have hle : max (C1 j) 0 ≤ ∑ a : Fin 3, max (C1 a) 0 :=
      Finset.single_le_sum (fun a _ => le_max_right (C1 a) 0) (Finset.mem_univ j)
    linarith [le_max_left (C1 j) 0]
  rw [pd_cutoffFun_eq, abs_mul, abs_inv, abs_of_pos hR, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((hC1 j _).trans hC1_le) (inv_nonneg.mpr hR.le)

lemma ibp_decay_complex_re {g f : R3 → ℂ} (hg : ContDiff ℝ 1 g) (hf : ContDiff ℝ 1 f)
    (j : Fin 3)
    (h1 : Integrable (fun x : R3 => ‖g x‖ * ‖pdc j f x‖) volume)
    (h2 : Integrable (fun x : R3 => ‖pdc j g x‖ * ‖f x‖) volume)
    (h3 : Integrable (fun x : R3 => ‖g x‖ * ‖f x‖) volume) :
    ∫ x : R3, (g x * pdc j f x).re = - ∫ x : R3, (pdc j g x * f x).re := by
  obtain ⟨M, hMpos, hM⟩ := cutoffFun_pd_bound
  let Rseq : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hR_pos : ∀ n : ℕ, 0 < Rseq n := fun n => by dsimp only [Rseq]; positivity
  have hR_ge1 : ∀ n : ℕ, 1 ≤ Rseq n := fun n => by dsimp only [Rseq]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hstep : ∀ n : ℕ,
      ∫ x : R3, ((cutoffFun (Rseq n) x : ℂ) * g x * pdc j f x).re =
        (- ∫ x : R3, ((cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x).re) -
          (∫ x : R3, ((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re) := fun n => by
    have hcut_cd : ContDiff ℝ 1 (fun x => (cutoffFun (Rseq n) x : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((contDiff_cutoffFun (Rseq n)).of_le (by simp))
    have hcg_cd : ContDiff ℝ 1 (fun x => (cutoffFun (Rseq n) x : ℂ) * g x) := hcut_cd.mul hg
    have hcg_supp : HasCompactSupport (fun x => (cutoffFun (Rseq n) x : ℂ) * g x) :=
      ((hasCompactSupport_cutoffFun (hR_pos n)).comp_left Complex.ofReal_zero).mul_right
    have hibp := ibp_coord_complex_re hcg_cd hcg_supp hf j
    have hprod_eq : ∀ x : R3,
        (pdc j (fun y => (cutoffFun (Rseq n) y : ℂ) * g y) x * f x).re =
          ((cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x).re +
          ((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re := fun x => by
      rw [pdc_ofReal_mul j (((contDiff_cutoffFun (Rseq n)).differentiable (by simp)) x)
        (hg.differentiable (by simp) x)]
      have hring : ((pd j (cutoffFun (Rseq n)) x : ℂ) * g x +
          (cutoffFun (Rseq n) x : ℂ) * pdc j g x) * f x =
          (cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x +
          (pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x := by ring
      rw [hring, Complex.add_re]
    have ha_int : Integrable (fun x : R3 => ((cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x).re) volume := by
      have hc : Continuous (fun x : R3 => ((cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x).re) :=
        Complex.continuous_re.comp (((hcut_cd.continuous.mul
          ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)).mul hf.continuous))
      exact h2.mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        calc |((cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x).re|
            ≤ ‖(cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x‖ := Complex.abs_re_le_norm _
          _ = |cutoffFun (Rseq n) x| * ‖pdc j g x‖ * ‖f x‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ 1 * ‖pdc j g x‖ * ‖f x‖ := by
              rw [abs_of_nonneg (cutoffFun_nonneg _ _)]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (cutoffFun_le_one _ _) (norm_nonneg _)) (norm_nonneg _)
          _ = ‖pdc j g x‖ * ‖f x‖ := by ring)
    have hb_int : Integrable (fun x : R3 => ((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re) volume := by
      have hc : Continuous (fun x : R3 => ((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re) :=
        Complex.continuous_re.comp
          (((Complex.continuous_ofReal.comp
            ((contDiff_infty_fderiv_apply (contDiff_cutoffFun (Rseq n)) (e3 j)).continuous)).mul
            hg.continuous).mul hf.continuous)
      exact (h3.const_mul M).mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        calc |((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re|
            ≤ ‖(pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x‖ := Complex.abs_re_le_norm _
          _ = |pd j (cutoffFun (Rseq n)) x| * ‖g x‖ * ‖f x‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ (M / Rseq n) * ‖g x‖ * ‖f x‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hM (Rseq n) (hR_pos n) j x) (norm_nonneg _)) (norm_nonneg _)
          _ ≤ M * (‖g x‖ * ‖f x‖) := by
              have hdiv : M / Rseq n ≤ M := div_le_self hMpos.le (hR_ge1 n)
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_right hdiv (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    rw [hibp]
    have heq : ∫ x : R3, (pdc j (fun y => (cutoffFun (Rseq n) y : ℂ) * g y) x * f x).re =
        (∫ x : R3, ((cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x).re) +
        (∫ x : R3, ((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re) := by
      simp_rw [hprod_eq]
      exact integral_add ha_int hb_int
    rw [heq]; ring
  have hcut_tendsto : ∀ x : R3, Tendsto (fun n : ℕ => cutoffFun (Rseq n) x) atTop (𝓝 1) := fun x => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil ‖x‖)] with n hn
    symm
    exact cutoffFun_eq_one_of_norm_le (hR_pos n) (by
      have h1 : (Nat.ceil ‖x‖ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have h2 : ‖x‖ ≤ (Nat.ceil ‖x‖ : ℝ) := Nat.le_ceil ‖x‖
      dsimp only [Rseq]; linarith)
  have hL_lim : Tendsto (fun n : ℕ => ∫ x : R3, ((cutoffFun (Rseq n) x : ℂ) * g x * pdc j f x).re)
      atTop (𝓝 (∫ x : R3, (g x * pdc j f x).re)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖g x‖ * ‖pdc j f x‖)
      (fun n => (Complex.continuous_re.comp
        (((Complex.continuous_ofReal.comp (contDiff_cutoffFun (Rseq n)).continuous).mul hg.continuous).mul
          ((hf.continuous_fderiv (by simp)).clm_apply continuous_const))).aestronglyMeasurable)
      h1
      (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        calc |((cutoffFun (Rseq n) x : ℂ) * g x * pdc j f x).re|
            ≤ ‖(cutoffFun (Rseq n) x : ℂ) * g x * pdc j f x‖ := Complex.abs_re_le_norm _
          _ = |cutoffFun (Rseq n) x| * ‖g x‖ * ‖pdc j f x‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ 1 * ‖g x‖ * ‖pdc j f x‖ := by
              rw [abs_of_nonneg (cutoffFun_nonneg _ _)]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (cutoffFun_le_one _ _) (norm_nonneg _)) (norm_nonneg _)
          _ = ‖g x‖ * ‖pdc j f x‖ := by ring)
      (Eventually.of_forall fun x => by
        have h : Tendsto (fun n : ℕ => ((cutoffFun (Rseq n) x : ℂ) * g x * pdc j f x))
            atTop (𝓝 ((1 : ℂ) * g x * pdc j f x)) :=
          (((Complex.continuous_ofReal.tendsto 1).comp (hcut_tendsto x)).mul_const (g x)).mul_const (pdc j f x)
        have h1 : Tendsto (fun n : ℕ => ((cutoffFun (Rseq n) x : ℂ) * g x * pdc j f x).re)
            atTop (𝓝 (((1 : ℂ) * g x * pdc j f x).re)) :=
          (Complex.continuous_re.tendsto _).comp h
        simpa only [one_mul] using h1)
  have hR1_lim : Tendsto (fun n : ℕ => ∫ x : R3, ((cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x).re)
      atTop (𝓝 (∫ x : R3, (pdc j g x * f x).re)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖pdc j g x‖ * ‖f x‖)
      (fun n => (Complex.continuous_re.comp
        (((Complex.continuous_ofReal.comp (contDiff_cutoffFun (Rseq n)).continuous).mul
          ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)).mul hf.continuous)).aestronglyMeasurable)
      h2
      (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        calc |((cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x).re|
            ≤ ‖(cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x‖ := Complex.abs_re_le_norm _
          _ = |cutoffFun (Rseq n) x| * ‖pdc j g x‖ * ‖f x‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ 1 * ‖pdc j g x‖ * ‖f x‖ := by
              rw [abs_of_nonneg (cutoffFun_nonneg _ _)]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (cutoffFun_le_one _ _) (norm_nonneg _)) (norm_nonneg _)
          _ = ‖pdc j g x‖ * ‖f x‖ := by ring)
      (Eventually.of_forall fun x => by
        have h : Tendsto (fun n : ℕ => ((cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x))
            atTop (𝓝 ((1 : ℂ) * pdc j g x * f x)) :=
          (((Complex.continuous_ofReal.tendsto 1).comp (hcut_tendsto x)).mul_const (pdc j g x)).mul_const (f x)
        have h1 : Tendsto (fun n : ℕ => ((cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x).re)
            atTop (𝓝 (((1 : ℂ) * pdc j g x * f x).re)) :=
          (Complex.continuous_re.tendsto _).comp h
        simpa only [one_mul] using h1)
  have hR2_lim : Tendsto (fun n : ℕ => ∫ x : R3, ((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re)
      atTop (𝓝 0) := by
    have hbound : ∀ n : ℕ, |∫ x : R3, ((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re| ≤
        (M / Rseq n) * ∫ x : R3, ‖g x‖ * ‖f x‖ := fun n => by
      calc |∫ x : R3, ((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re|
          ≤ ∫ x : R3, |((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun x : R3 => ((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re)
        _ ≤ ∫ x : R3, (M / Rseq n) * (‖g x‖ * ‖f x‖) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
              (h3.const_mul (M / Rseq n)) (Eventually.of_forall fun x => ?_)
            calc |((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re|
                ≤ ‖(pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x‖ := Complex.abs_re_le_norm _
              _ = |pd j (cutoffFun (Rseq n)) x| * (‖g x‖ * ‖f x‖) := by
                  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
              _ ≤ (M / Rseq n) * (‖g x‖ * ‖f x‖) :=
                  mul_le_mul_of_nonneg_right (hM (Rseq n) (hR_pos n) j x)
                    (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = (M / Rseq n) * ∫ x : R3, ‖g x‖ * ‖f x‖ := integral_const_mul _ _
    have hzero : Tendsto (fun n : ℕ => (M / Rseq n) * ∫ x : R3, ‖g x‖ * ‖f x‖) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ => M / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [zero_mul] using hinv.mul_const (∫ x : R3, ‖g x‖ * ‖f x‖)
    exact squeeze_zero_norm (fun n => by simpa only [Real.norm_eq_abs] using hbound n) hzero
  have hcomb : Tendsto (fun n : ℕ =>
      (- ∫ x : R3, ((cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x).re) -
        (∫ x : R3, ((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re))
      atTop (𝓝 (- ∫ x : R3, (pdc j g x * f x).re)) := by
    simpa only [sub_zero] using hR1_lim.neg.sub hR2_lim
  exact tendsto_nhds_unique hL_lim (by simpa only [← hstep] using hcomb)

lemma sol_contDiff_space {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {t : ℝ} (ht : t ∈ Icc (-l) l) : ContDiff ℝ ∞ (s.u t) := by
  have hcomp : ContDiffOn ℝ ∞ (Function.uncurry s.u ∘ fun x : R3 => (t, x)) univ :=
    s.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨ht, mem_univ x⟩)
  exact contDiffOn_univ.mp hcomp

lemma sol_contDiffAt_open {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {t : ℝ} (ht : t ∈ Ioo (-l) l) (x : R3) :
    ContDiffAt ℝ ∞ (Function.uncurry s.u) (t, x) := by
  have hmem : Icc (-l) l ×ˢ (univ : Set R3) ∈ 𝓝 (t, x) := by
    have hopen : IsOpen (Ioo (-l) l ×ˢ (univ : Set R3)) := isOpen_Ioo.prod isOpen_univ
    exact Filter.mem_of_superset (hopen.mem_nhds ⟨ht, mem_univ x⟩)
      (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)
  exact (s.smooth (t, x) ⟨Ioo_subset_Icc_self ht, mem_univ x⟩).contDiffAt hmem

lemma contDiffOn_spatial_pdc {l : ℝ} (hl : 0 < l) {F : ℝ × R3 → ℂ}
    (hF : ContDiffOn ℝ ∞ F (Icc (-l) l ×ˢ univ)) (j : Fin 3) :
    ContDiffOn ℝ ∞ (fun p : ℝ × R3 => pdc j (fun y => F (p.1, y)) p.2) (Icc (-l) l ×ˢ univ) := by
  have hud : UniqueDiffOn ℝ (Icc (-l) l ×ˢ (univ : Set R3)) :=
    (uniqueDiffOn_Icc (by linarith)).prod uniqueDiffOn_univ
  have hfd : ContDiffOn ℝ ∞ (fderivWithin ℝ F (Icc (-l) l ×ˢ univ)) (Icc (-l) l ×ˢ univ) :=
    hF.fderivWithin hud (by simp)
  have hclm : ContDiffOn ℝ ∞
      (fun p : ℝ × R3 => fderivWithin ℝ F (Icc (-l) l ×ˢ univ) p ((0 : ℝ), e3 j))
      (Icc (-l) l ×ˢ univ) := hfd.clm_apply contDiffOn_const
  refine hclm.congr fun p hp => ?_
  have hline : HasFDerivWithinAt (fun y : R3 => (p.1, y))
      (ContinuousLinearMap.inr ℝ ℝ R3) univ p.2 :=
    (hasFDerivAt_const p.1 p.2 |>.prodMk (hasFDerivAt_id p.2)).hasFDerivWithinAt
  have hFp : HasFDerivWithinAt F (fderivWithin ℝ F (Icc (-l) l ×ˢ univ) p)
      (Icc (-l) l ×ˢ univ) p :=
    (hF.differentiableOn (by simp) p hp).hasFDerivWithinAt
  have hcomp : HasFDerivAt (fun y : R3 => F (p.1, y))
      ((fderivWithin ℝ F (Icc (-l) l ×ˢ univ) p).comp (ContinuousLinearMap.inr ℝ ℝ R3)) p.2 := by
    rw [← hasFDerivWithinAt_univ]
    have hmap : Set.MapsTo (fun y : R3 => (p.1, y)) univ (Icc (-l) l ×ˢ (univ : Set R3)) :=
      fun y _ => ⟨hp.1, mem_univ y⟩
    exact hFp.comp p.2 hline hmap
  change fderiv ℝ (fun y => F (p.1, y)) p.2 (e3 j) = _
  rw [hcomp.fderiv]
  rfl

lemma continuousOn_integral_compact {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} {l : ℝ} {K : Set E} (hK_comp : IsCompact K)
    (hK_meas : MeasurableSet K) (hK_fin : μ K ≠ ⊤)
    {F : ℝ → E → ℝ} (hF_cont : ContinuousOn (Function.uncurry F) (Icc (-l) l ×ˢ univ))
    (hsupp : ∀ t ∈ Icc (-l) l, ∀ x : E, x ∉ K → F t x = 0) :
    ContinuousOn (fun t => ∫ x : E, F t x ∂μ) (Icc (-l) l) := by
  have hcomp_IK : IsCompact (Icc (-l) l ×ˢ K) := isCompact_Icc.prod hK_comp
  obtain ⟨M, hM⟩ := hcomp_IK.exists_bound_of_continuousOn
    (hF_cont.mono (Set.prod_mono Subset.rfl (subset_univ _)))
  let bound : E → ℝ := Set.indicator K (fun _ => max M 0)
  have hbound_int : Integrable bound μ :=
    (integrableOn_const (hs := hK_fin)).integrable_indicator hK_meas
  refine MeasureTheory.continuousOn_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
  · intro t ht
    have hc : Continuous (F t) := continuousOn_univ.mp
      (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x _ => ⟨ht, mem_univ x⟩))
    exact hc.aestronglyMeasurable
  · intro t ht
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ K
    · simp only [bound, Set.indicator_of_mem hx]
      exact (hM (t, x) ⟨ht, hx⟩).trans (le_max_left M 0)
    · simp only [bound, Set.indicator_of_notMem hx, hsupp t ht x hx, norm_zero, le_refl]
  · refine Eventually.of_forall fun x => ?_
    exact hF_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨ht, mem_univ x⟩)

lemma hasDerivAt_integral_compact {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} {l : ℝ} {K : Set E} (hK_comp : IsCompact K)
    (hK_meas : MeasurableSet K) (hK_fin : μ K ≠ ⊤)
    {F F' : ℝ → E → ℝ}
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc (-l) l ×ˢ univ))
    (hF'_cont : ContinuousOn (Function.uncurry F') (Icc (-l) l ×ˢ univ))
    (hsupp : ∀ t ∈ Icc (-l) l, ∀ x : E, x ∉ K → F t x = 0 ∧ F' t x = 0)
    (hderiv : ∀ t ∈ Ioo (-l) l, ∀ x : E, HasDerivAt (fun τ => F τ x) (F' t x) t)
    {t : ℝ} (ht : t ∈ Ioo (-l) l) :
    HasDerivAt (fun τ => ∫ x : E, F τ x ∂μ) (∫ x : E, F' t x ∂μ) t := by
  let δ : ℝ := min (t - (-l)) (l - t) / 2
  have hδ : 0 < δ := div_pos (lt_min (by linarith [ht.1]) (by linarith [ht.2])) two_pos
  have hball_sub : Metric.ball t δ ⊆ Ioo (-l) l := by
    intro τ hτ
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hτ
    have h1 : δ ≤ (t - (-l)) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have h2 : δ ≤ (l - t) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    exact ⟨by linarith, by linarith⟩
  have hcb_sub : Metric.closedBall t δ ⊆ Icc (-l) l := by
    intro τ hτ
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hτ
    have h1 : δ ≤ (t - (-l)) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have h2 : δ ≤ (l - t) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    exact ⟨by linarith, by linarith⟩
  have hcomp_K : IsCompact (Metric.closedBall t δ ×ˢ K) := (isCompact_closedBall t δ).prod hK_comp
  obtain ⟨M, hM⟩ := hcomp_K.exists_bound_of_continuousOn
    (hF'_cont.mono (Set.prod_mono hcb_sub (subset_univ _)))
  let bound : E → ℝ := Set.indicator K (fun _ => max M 0)
  have hbound_int : Integrable bound μ :=
    (integrableOn_const (hs := hK_fin)).integrable_indicator hK_meas
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t hδ)
    (F := F) (F' := F') (bound := bound) ?_ ?_ ?_ ?_ hbound_int ?_).2
  · refine Filter.eventually_of_mem (Metric.ball_mem_nhds t hδ) fun τ hτ => ?_
    have hc : Continuous (F τ) := continuousOn_univ.mp
      (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x _ => ⟨Ioo_subset_Icc_self (hball_sub hτ), mem_univ x⟩))
    exact hc.aestronglyMeasurable
  · have hc : Continuous (F t) := continuousOn_univ.mp
      (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x _ => ⟨Ioo_subset_Icc_self ht, mem_univ x⟩))
    obtain ⟨M0, hM0⟩ := hK_comp.exists_bound_of_continuousOn hc.continuousOn
    let b0 : E → ℝ := Set.indicator K (fun _ => max M0 0)
    have hb0 : Integrable b0 μ :=
      (integrableOn_const (hs := hK_fin)).integrable_indicator hK_meas
    refine hb0.mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ K
    · simp only [b0, Set.indicator_of_mem hx]
      exact (hM0 x hx).trans (le_max_left _ _)
    · simp only [b0, Set.indicator_of_notMem hx, (hsupp t (Ioo_subset_Icc_self ht) x hx).1,
        norm_zero, le_refl]
  · have hc : Continuous (F' t) := continuousOn_univ.mp
      (hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x _ => ⟨Ioo_subset_Icc_self ht, mem_univ x⟩))
    exact hc.aestronglyMeasurable
  · refine Eventually.of_forall fun x τ hτ => ?_
    have hτ_cb : τ ∈ Metric.closedBall t δ := Metric.ball_subset_closedBall hτ
    by_cases hx : x ∈ K
    · simp only [bound, Set.indicator_of_mem hx]
      exact (hM (τ, x) ⟨hτ_cb, hx⟩).trans (le_max_left _ _)
    · simp only [bound, Set.indicator_of_notMem hx,
        (hsupp τ (hcb_sub hτ_cb) x hx).2, norm_zero, le_refl]
  · refine Eventually.of_forall fun x τ hτ => hderiv τ (hball_sub hτ) x

/- Section 2: 3D Gagliardo-Nirenberg-Sobolev inequality for Schwartz functions -/

noncomputable def schwartzPdc (j : Fin 3) (f : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  SchwartzMap.evalCLM ℝ R3 ℂ (e3 j) (SchwartzMap.fderivCLM ℝ R3 ℂ f)

lemma schwartzPdc_apply (j : Fin 3) (f : SchwartzMap R3 ℂ) (x : R3) :
    schwartzPdc j f x = pdc j f x := rfl

lemma schwartz_integrable_pow (f : SchwartzMap R3 ℂ) (k : ℕ) (hk : 1 ≤ k) :
    Integrable (fun x : R3 => ‖f x‖ ^ k) volume := by
  obtain ⟨C, hC⟩ := f.decay' 0 0
  have h1 : Integrable (fun x : R3 => ‖f x‖) volume := f.integrable.norm
  refine (h1.const_mul (C ^ (k - 1))).mono' (h1.aestronglyMeasurable.pow k)
    (Eventually.of_forall fun x => ?_)
  have hfx : ‖f x‖ ≤ C := by change ‖f.toFun x‖ ≤ C; simpa using hC x
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k)]
  have hpow : ‖f x‖ ^ k = ‖f x‖ ^ (k - 1) * ‖f x‖ := by
    cases k with
    | zero => omega
    | succ m => simp [pow_succ]
  rw [hpow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hfx (k - 1)) (norm_nonneg _)

lemma schwartz_integrable_mul_norm (f g : SchwartzMap R3 ℂ) :
    Integrable (fun x : R3 => ‖f x‖ * ‖g x‖) volume := by
  obtain ⟨C, hC⟩ := f.decay' 0 0
  have h1 : Integrable (fun x : R3 => ‖g x‖) volume := g.integrable.norm
  refine (h1.const_mul C).mono' (f.continuous.norm.aestronglyMeasurable.mul h1.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  have hfx : ‖f x‖ ≤ C := by change ‖f.toFun x‖ ≤ C; simpa using hC x
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right hfx (norm_nonneg _)

noncomputable def r3EquivProd : R3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow))

lemma r3EquivProd_mp :
    MeasurePreserving r3EquivProd (volume : Measure R3)
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ))

noncomputable def mkR3 (a b c : ℝ) : R3 := r3EquivProd.symm (a, (b, c))

lemma mkR3_coord (a b c : ℝ) :
    (mkR3 a b c).ofLp 0 = a ∧ (mkR3 a b c).ofLp 1 = b ∧ (mkR3 a b c).ofLp 2 = c := by
  refine ⟨?_, ?_, ?_⟩
  · change (Fin.cons a ![b, c] : Fin 3 → ℝ) 0 = a; simp
  · change (Fin.cons a ![b, c] : Fin 3 → ℝ) 1 = b; simp
  · change (Fin.cons a ![b, c] : Fin 3 → ℝ) 2 = c; simp

lemma mkR3_add_e3 (a b c s : ℝ) :
    mkR3 (a + s) b c = mkR3 a b c + s • e3 0 ∧
    mkR3 a (b + s) c = mkR3 a b c + s • e3 1 ∧
    mkR3 a b (c + s) = mkR3 a b c + s • e3 2 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i <;>
      simp [e3, (mkR3_coord (a + s) b c).1, (mkR3_coord (a + s) b c).2.1,
        (mkR3_coord (a + s) b c).2.2, (mkR3_coord a b c).1, (mkR3_coord a b c).2.1,
        (mkR3_coord a b c).2.2]
  · ext i; fin_cases i <;>
      simp [e3, (mkR3_coord a (b + s) c).1, (mkR3_coord a (b + s) c).2.1,
        (mkR3_coord a (b + s) c).2.2, (mkR3_coord a b c).1, (mkR3_coord a b c).2.1,
        (mkR3_coord a b c).2.2]
  · ext i; fin_cases i <;>
      simp [e3, (mkR3_coord a b (c + s)).1, (mkR3_coord a b (c + s)).2.1,
        (mkR3_coord a b (c + s)).2.2, (mkR3_coord a b c).1, (mkR3_coord a b c).2.1,
        (mkR3_coord a b c).2.2]

lemma lintegral_r3_eq_triple (F : R3 → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x : R3, F x = ∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ c : ℝ, F (mkR3 a b c) := by
  rw [← r3EquivProd_mp.symm.lintegral_comp_emb r3EquivProd.symm.measurableEmbedding F]
  have h1 : Measurable (fun p : ℝ × (ℝ × ℝ) => F (r3EquivProd.symm p)) :=
    hF.comp r3EquivProd.symm.measurable
  rw [lintegral_prod _ h1.aemeasurable]
  refine lintegral_congr fun a => ?_
  have h2 : Measurable (fun q : ℝ × ℝ => F (r3EquivProd.symm (a, q))) :=
    h1.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ h2.aemeasurable]
  rfl

lemma lintegral_cs {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫⁻ x, f x ^ (1 / 2 : ℝ) * g x ^ (1 / 2 : ℝ) ∂μ ≤
      (∫⁻ x, f x ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, g x ∂μ) ^ (1 / 2 : ℝ) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    (hf.pow_const (1 / 2 : ℝ)) (hg.pow_const (1 / 2 : ℝ))
  have h1 : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a := fun a => by
    rw [← ENNReal.rpow_mul]; norm_num
  simp_rw [h1] at h
  exact h

lemma loomis_whitney_lintegral {H0 H1 H2 : ℝ → ℝ → ℝ≥0∞}
    (h0 : Measurable (Function.uncurry H0))
    (h1 : Measurable (Function.uncurry H1))
    (h2 : Measurable (Function.uncurry H2)) :
    (∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ c : ℝ,
      H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ)) ≤
    (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) *
    (∫⁻ a : ℝ, ∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
    (∫⁻ a : ℝ, ∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) := by
  have hm0_c : ∀ b : ℝ, Measurable (fun c : ℝ => H0 b c) := fun b =>
    h0.comp (measurable_const.prodMk measurable_id)
  have hm1_c : ∀ a : ℝ, Measurable (fun c : ℝ => H1 a c) := fun a =>
    h1.comp (measurable_const.prodMk measurable_id)
  have hm0_b : Measurable (fun b : ℝ => ∫⁻ c : ℝ, H0 b c) :=
    h0.lintegral_prod_right'
  have hm1_a : Measurable (fun a : ℝ => ∫⁻ c : ℝ, H1 a c) :=
    h1.lintegral_prod_right'
  have hm2_b : ∀ a : ℝ, Measurable (fun b : ℝ => H2 a b) := fun a =>
    h2.comp (measurable_const.prodMk measurable_id)
  have hm2_a : Measurable (fun a : ℝ => ∫⁻ b : ℝ, H2 a b) :=
    h2.lintegral_prod_right'
  have hstep1 : ∀ a b : ℝ,
      (∫⁻ c : ℝ, H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ)) ≤
      H2 a b ^ (1 / 2 : ℝ) * (∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) *
        (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) := fun a b => by
    have hprod_m : Measurable (fun c : ℝ => H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ)) :=
      ((hm0_c b).pow_const _).mul ((hm1_c a).pow_const _)
    have hrw : (fun c : ℝ => H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ)) =
        fun c => H2 a b ^ (1 / 2 : ℝ) * (H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ)) := by
      funext c; ring
    rw [hrw, lintegral_const_mul _ hprod_m, mul_assoc]
    exact mul_le_mul' le_rfl (lintegral_cs (hm0_c b).aemeasurable (hm1_c a).aemeasurable)
  have hstep2 : ∀ a : ℝ,
      (∫⁻ b : ℝ, ∫⁻ c : ℝ,
        H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ)) ≤
      (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
        (∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) *
        (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) := fun a => by
    have hprod_m : Measurable (fun b : ℝ => H2 a b ^ (1 / 2 : ℝ) * (∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ)) :=
      ((hm2_b a).pow_const _).mul (hm0_b.pow_const _)
    calc (∫⁻ b : ℝ, ∫⁻ c : ℝ,
            H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ))
        ≤ ∫⁻ b : ℝ, H2 a b ^ (1 / 2 : ℝ) * (∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) *
            (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) := lintegral_mono (hstep1 a)
      _ = (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
            ∫⁻ b : ℝ, H2 a b ^ (1 / 2 : ℝ) * (∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) := by
          rw [← lintegral_const_mul _ hprod_m]
          refine lintegral_congr fun b => by ring
      _ ≤ (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
            ((∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) *
              (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ)) :=
          mul_le_mul' le_rfl (lintegral_cs (hm2_b a).aemeasurable hm0_b.aemeasurable)
      _ = (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
            (∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) *
            (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) := by ring
  have hprod_m3 : Measurable (fun a : ℝ => (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) * (∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ)) :=
    (hm1_a.pow_const _).mul (hm2_a.pow_const _)
  calc (∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ c : ℝ,
          H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ))
      ≤ ∫⁻ a : ℝ, (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
          (∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) *
          (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) := lintegral_mono hstep2
    _ = (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) *
          ∫⁻ a : ℝ, (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) * (∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) := by
        rw [← lintegral_const_mul _ hprod_m3]
        refine lintegral_congr fun a => by ring
    _ ≤ (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) *
          ((∫⁻ a : ℝ, ∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
            (∫⁻ a : ℝ, ∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ)) :=
        mul_le_mul' le_rfl (lintegral_cs hm1_a.aemeasurable hm2_a.aemeasurable)
    _ = (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) *
          (∫⁻ a : ℝ, ∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
          (∫⁻ a : ℝ, ∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) := by ring

lemma schwartz_norm_pow4_le_line (f : SchwartzMap R3 ℂ) (j : Fin 3) (x : R3) :
    ENNReal.ofReal (‖f x‖ ^ 4) ≤
      ∫⁻ s : ℝ, ENNReal.ofReal (4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖) := by
  have hcd : ContDiff ℝ ∞ (f : R3 → ℂ) := f.smooth ⊤
  have hline : ∀ s : ℝ, HasDerivAt (fun r : ℝ => x + r • e3 j) (e3 j) s := fun s => by
    simpa using (hasDerivAt_id s).smul_const (e3 j) |>.const_add x
  have hderiv_pow4 : ∀ s : ℝ,
      HasDerivAt (fun r : ℝ => ‖f (x + r • e3 j)‖ ^ 4)
        (4 * ‖f (x + s • e3 j)‖ ^ 2 *
          (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re) s := fun s => by
    have hf_d : HasDerivAt (fun r : ℝ => f (x + r • e3 j)) (pdc j f (x + s • e3 j)) s :=
      (hcd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (hline s)
    have hre : HasDerivAt (fun r : ℝ => (f (x + r • e3 j)).re) (pdc j f (x + s • e3 j)).re s :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hf_d
    have him : HasDerivAt (fun r : ℝ => (f (x + r • e3 j)).im) (pdc j f (x + s • e3 j)).im s :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hf_d
    have hnsq : HasDerivAt (fun r : ℝ => ‖f (x + r • e3 j)‖ ^ 2)
        (2 * (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re) s := by
      have h1 : HasDerivAt (fun r : ℝ => (f (x + r • e3 j)).re ^ 2 + (f (x + r • e3 j)).im ^ 2)
          ((2 : ℕ) * (f (x + s • e3 j)).re ^ (2 - 1) * (pdc j f (x + s • e3 j)).re +
           (2 : ℕ) * (f (x + s • e3 j)).im ^ (2 - 1) * (pdc j f (x + s • e3 j)).im) s :=
        (hre.pow 2).add (him.pow 2)
      have hfun : (fun r : ℝ => ‖f (x + r • e3 j)‖ ^ 2) =
          fun r => (f (x + r • e3 j)).re ^ 2 + (f (x + r • e3 j)).im ^ 2 := by
        ext r; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hfun]
      convert h1 using 1
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    have h4 : HasDerivAt (fun r : ℝ => (‖f (x + r • e3 j)‖ ^ 2) ^ 2)
        ((2 : ℕ) * (‖f (x + s • e3 j)‖ ^ 2) ^ (2 - 1) *
          (2 * (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re)) s :=
      hnsq.pow 2
    have hfun4 : (fun r : ℝ => ‖f (x + r • e3 j)‖ ^ 4) =
        fun r => (‖f (x + r • e3 j)‖ ^ 2) ^ 2 := by
      ext r; ring
    rw [hfun4]
    convert h4 using 1
    norm_num; ring
  have hbound_R : ∀ R : ℝ, 0 ≤ R →
      ENNReal.ofReal (‖f x‖ ^ 4 - ‖f (x + (-R) • e3 j)‖ ^ 4) ≤
        ∫⁻ s : ℝ, ENNReal.ofReal (4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖) := by
    intro R hR
    let g' : ℝ → ℝ := fun s =>
      4 * ‖f (x + s • e3 j)‖ ^ 2 * (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re
    have hg'_cont : Continuous g' := by
      have hcl : Continuous (fun s : ℝ => x + s • e3 j) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hfc : Continuous (fun s : ℝ => f (x + s • e3 j)) := f.continuous.comp hcl
      have hdfc : Continuous (fun s : ℝ => pdc j f (x + s • e3 j)) :=
        ((contDiff_infty_fderiv_apply hcd (e3 j)).continuous).comp hcl
      exact (continuous_const.mul (hfc.norm.pow 2)).mul
        (Complex.continuous_re.comp ((Complex.conjCLE.continuous.comp hfc).mul hdfc))
    have hftc : ∫ s in (-R)..0, g' s = ‖f x‖ ^ 4 - ‖f (x + (-R) • e3 j)‖ ^ 4 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hderiv_pow4 s) (hg'_cont.intervalIntegrable (-R) 0)
      simpa only [zero_smul, add_zero] using h
    have hpw : ∀ s : ℝ, g' s ≤ 4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖ := fun s => by
      dsimp only [g']
      have hre : (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re ≤
          ‖f (x + s • e3 j)‖ * ‖pdc j f (x + s • e3 j)‖ := by
        calc (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re
            ≤ ‖starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)‖ :=
              (le_abs_self _).trans (Complex.abs_re_le_norm _)
          _ = ‖f (x + s • e3 j)‖ * ‖pdc j f (x + s • e3 j)‖ := by rw [norm_mul, Complex.norm_conj]
      calc 4 * ‖f (x + s • e3 j)‖ ^ 2 *
              (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re
          ≤ 4 * ‖f (x + s • e3 j)‖ ^ 2 * (‖f (x + s • e3 j)‖ * ‖pdc j f (x + s • e3 j)‖) :=
            mul_le_mul_of_nonneg_left hre (by positivity)
        _ = 4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖ := by ring
    have hmaj_cont : Continuous (fun s : ℝ => 4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖) := by
      have hcl : Continuous (fun s : ℝ => x + s • e3 j) :=
        continuous_const.add (continuous_id.smul continuous_const)
      exact (continuous_const.mul ((f.continuous.comp hcl).norm.pow 3)).mul
        (((contDiff_infty_fderiv_apply hcd (e3 j)).continuous.comp hcl).norm)
    have hle_real : ‖f x‖ ^ 4 - ‖f (x + (-R) • e3 j)‖ ^ 4 ≤
        ∫ s in (-R)..0, 4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖ := by
      rw [← hftc]
      exact intervalIntegral.integral_mono_on (by linarith)
        (hg'_cont.intervalIntegrable (-R) 0) (hmaj_cont.intervalIntegrable (-R) 0)
        (fun s _ => hpw s)
    calc ENNReal.ofReal (‖f x‖ ^ 4 - ‖f (x + (-R) • e3 j)‖ ^ 4)
        ≤ ENNReal.ofReal (∫ s in (-R)..0, 4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖) :=
          ENNReal.ofReal_le_ofReal hle_real
      _ = ENNReal.ofReal (∫ s in Ioc (-R) 0, 4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖) := by
          rw [intervalIntegral.integral_of_le (by linarith)]
      _ = ∫⁻ s in Ioc (-R) 0, ENNReal.ofReal (4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖) :=
          ofReal_integral_eq_lintegral_ofReal
            (hmaj_cont.integrableOn_Ioc)
            (Eventually.of_forall fun _ => by positivity)
      _ ≤ ∫⁻ s : ℝ, ENNReal.ofReal (4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖) :=
          setLIntegral_le_lintegral _ _
  have hlim_zero : Tendsto (fun n : ℕ => ‖f (x + (-(n : ℝ)) • e3 j)‖) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := f.decay' 1 0
    have hbound : ∀ n : ℕ, ‖x‖ + 1 ≤ (n : ℝ) →
        ‖f (x + (-(n : ℝ)) • e3 j)‖ ≤ C / ((n : ℝ) - ‖x‖) := fun n hn => by
      have hdec := hC (x + (-(n : ℝ)) • e3 j)
      have hnorm_ge : (n : ℝ) - ‖x‖ ≤ ‖x + (-(n : ℝ)) • e3 j‖ := by
        have h1 : (n : ℝ) = ‖(-(n : ℝ)) • e3 j‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (Nat.cast_nonneg n), norm_e3, mul_one]
        have h2 : ‖(-(n : ℝ)) • e3 j‖ ≤ ‖x + (-(n : ℝ)) • e3 j‖ + ‖x‖ := by
          calc ‖(-(n : ℝ)) • e3 j‖ = ‖(x + (-(n : ℝ)) • e3 j) - x‖ := by congr 1; abel
            _ ≤ ‖x + (-(n : ℝ)) • e3 j‖ + ‖x‖ := norm_sub_le _ _
        linarith
      have hpos : 0 < (n : ℝ) - ‖x‖ := by linarith
      have hmul : ((n : ℝ) - ‖x‖) * ‖f (x + (-(n : ℝ)) • e3 j)‖ ≤ C := by
        have hdec' : ‖x + (-(n : ℝ)) • e3 j‖ * ‖f (x + (-(n : ℝ)) • e3 j)‖ ≤ C := by
          change ‖x + (-(n : ℝ)) • e3 j‖ * ‖f.toFun (x + (-(n : ℝ)) • e3 j)‖ ≤ C
          simpa only [pow_one, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
            LinearIsometryEquiv.norm_map] using hdec
        calc ((n : ℝ) - ‖x‖) * ‖f (x + (-(n : ℝ)) • e3 j)‖
            ≤ ‖x + (-(n : ℝ)) • e3 j‖ * ‖f (x + (-(n : ℝ)) • e3 j)‖ :=
              mul_le_mul_of_nonneg_right hnorm_ge (norm_nonneg _)
          _ ≤ C := hdec'
      exact (le_div_iff₀' hpos).mpr hmul
    have hdiv0 : Tendsto (fun n : ℕ => C / ((n : ℝ) - ‖x‖)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine squeeze_zero_norm' ?_ hdiv0
    filter_upwards [eventually_ge_atTop (Nat.ceil (‖x‖ + 1))] with n hn
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hbound n (by linarith [Nat.le_ceil (‖x‖ + 1), Nat.cast_le (α := ℝ).mpr hn])
  have hsub_lim : Tendsto (fun n : ℕ => ENNReal.ofReal (‖f x‖ ^ 4 - ‖f (x + (-(n : ℝ)) • e3 j)‖ ^ 4))
      atTop (𝓝 (ENNReal.ofReal (‖f x‖ ^ 4))) := by
    have h4 : Tendsto (fun n : ℕ => ‖f x‖ ^ 4 - ‖f (x + (-(n : ℝ)) • e3 j)‖ ^ 4) atTop (𝓝 (‖f x‖ ^ 4)) := by
      simpa using tendsto_const_nhds.sub (hlim_zero.pow 4)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h4
  exact le_of_tendsto hsub_lim (Eventually.of_forall fun (n : ℕ) => hbound_R (n : ℝ) (Nat.cast_nonneg n))

lemma sobolev_lintegral_bound (f : SchwartzMap R3 ℂ) :
    (∫⁻ x : R3, ENNReal.ofReal (‖f x‖ ^ 6)) ≤
      (∫⁻ x : R3, ENNReal.ofReal (4 * ‖f x‖ ^ 3 * ‖pdc 0 f x‖)) ^ (1 / 2 : ℝ) *
      (∫⁻ x : R3, ENNReal.ofReal (4 * ‖f x‖ ^ 3 * ‖pdc 1 f x‖)) ^ (1 / 2 : ℝ) *
      (∫⁻ x : R3, ENNReal.ofReal (4 * ‖f x‖ ^ 3 * ‖pdc 2 f x‖)) ^ (1 / 2 : ℝ) := by
  have hcd : ContDiff ℝ ∞ (f : R3 → ℂ) := f.smooth ⊤
  let G : Fin 3 → R3 → ℝ≥0∞ := fun j x => ENNReal.ofReal (4 * ‖f x‖ ^ 3 * ‖pdc j f x‖)
  have hG_meas : ∀ j : Fin 3, Measurable (G j) := fun j =>
    ENNReal.continuous_ofReal.measurable.comp
      (((continuous_const.mul (f.continuous.norm.pow 3)).mul
        ((contDiff_infty_fderiv_apply hcd (e3 j)).continuous.norm)).measurable)
  let H0 : ℝ → ℝ → ℝ≥0∞ := fun b c => ∫⁻ a : ℝ, G 0 (mkR3 a b c)
  let H1 : ℝ → ℝ → ℝ≥0∞ := fun a c => ∫⁻ b : ℝ, G 1 (mkR3 a b c)
  let H2 : ℝ → ℝ → ℝ≥0∞ := fun a b => ∫⁻ c : ℝ, G 2 (mkR3 a b c)
  have hmk_meas : Measurable (fun p : ℝ × (ℝ × ℝ) => mkR3 p.1 p.2.1 p.2.2) :=
    r3EquivProd.symm.measurable
  have hH0_meas : Measurable (Function.uncurry H0) := by
    have hm : Measurable (fun p : (ℝ × ℝ) × ℝ => G 0 (mkR3 p.2 p.1.1 p.1.2)) :=
      (hG_meas 0).comp (hmk_meas.comp
        (measurable_snd.prodMk ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.comp measurable_fst))))
    exact hm.lintegral_prod_right'
  have hH1_meas : Measurable (Function.uncurry H1) := by
    have hm : Measurable (fun p : (ℝ × ℝ) × ℝ => G 1 (mkR3 p.1.1 p.2 p.1.2)) :=
      (hG_meas 1).comp (hmk_meas.comp
        ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
    exact hm.lintegral_prod_right'
  have hH2_meas : Measurable (Function.uncurry H2) := by
    have hm : Measurable (fun p : (ℝ × ℝ) × ℝ => G 2 (mkR3 p.1.1 p.1.2 p.2)) :=
      (hG_meas 2).comp (hmk_meas.comp
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    exact hm.lintegral_prod_right'
  have hpt_bound : ∀ a b c : ℝ,
      ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 6) ≤
        H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ) := fun a b c => by
    have h0 : ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 4) ≤ H0 b c := by
      have h := schwartz_norm_pow4_le_line f 0 (mkR3 a b c)
      refine h.trans (le_of_eq ?_)
      dsimp only [H0, G]
      have hrw : ∀ s : ℝ, mkR3 a b c + s • e3 0 = mkR3 (a + s) b c := fun s =>
        (mkR3_add_e3 a b c s).1.symm
      simp_rw [hrw]
      exact MeasureTheory.lintegral_add_left_eq_self (fun r : ℝ => ENNReal.ofReal (4 * ‖f (mkR3 r b c)‖ ^ 3 * ‖pdc 0 f (mkR3 r b c)‖)) a
    have h1 : ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 4) ≤ H1 a c := by
      have h := schwartz_norm_pow4_le_line f 1 (mkR3 a b c)
      refine h.trans (le_of_eq ?_)
      dsimp only [H1, G]
      have hrw : ∀ s : ℝ, mkR3 a b c + s • e3 1 = mkR3 a (b + s) c := fun s =>
        (mkR3_add_e3 a b c s).2.1.symm
      simp_rw [hrw]
      exact MeasureTheory.lintegral_add_left_eq_self (fun r : ℝ => ENNReal.ofReal (4 * ‖f (mkR3 a r c)‖ ^ 3 * ‖pdc 1 f (mkR3 a r c)‖)) b
    have h2 : ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 4) ≤ H2 a b := by
      have h := schwartz_norm_pow4_le_line f 2 (mkR3 a b c)
      refine h.trans (le_of_eq ?_)
      dsimp only [H2, G]
      have hrw : ∀ s : ℝ, mkR3 a b c + s • e3 2 = mkR3 a b (c + s) := fun s =>
        (mkR3_add_e3 a b c s).2.2.symm
      simp_rw [hrw]
      exact MeasureTheory.lintegral_add_left_eq_self (fun r : ℝ => ENNReal.ofReal (4 * ‖f (mkR3 a b r)‖ ^ 3 * ‖pdc 2 f (mkR3 a b r)‖)) c
    have hpow : ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 6) =
        ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 4) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 4) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 4) ^ (1 / 2 : ℝ) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
        ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
        show (1 / 2 : ℝ) + 1 / 2 + 1 / 2 = 3 / 2 by norm_num,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← Real.rpow_natCast ‖f (mkR3 a b c)‖ 4, ← Real.rpow_mul (norm_nonneg _)]
      congr 1
      rw [← Real.rpow_natCast ‖f (mkR3 a b c)‖ 6]
      congr 1; norm_num
    rw [hpow]
    exact mul_le_mul' (mul_le_mul' (ENNReal.rpow_le_rpow h0 (by norm_num))
      (ENNReal.rpow_le_rpow h1 (by norm_num))) (ENNReal.rpow_le_rpow h2 (by norm_num))
  have hH0_tot : (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) = ∫⁻ x : R3, G 0 x := by
    rw [lintegral_r3_eq_triple (G 0) (hG_meas 0)]
    have hm0 : Measurable (fun p : (ℝ × ℝ) × ℝ => G 0 (mkR3 p.1.1 p.1.2 p.2)) :=
      (hG_meas 0).comp (hmk_meas.comp
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    have hm1 : AEMeasurable (Function.uncurry fun a b : ℝ => ∫⁻ c : ℝ, G 0 (mkR3 a b c))
        (volume.prod volume) := hm0.lintegral_prod_right'.aemeasurable
    rw [lintegral_lintegral_swap hm1]
    refine lintegral_congr fun b => ?_
    have hm2 : AEMeasurable (Function.uncurry fun a c : ℝ => G 0 (mkR3 a b c))
        (volume.prod volume) :=
      ((hG_meas 0).comp (hmk_meas.comp
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))).aemeasurable
    exact (lintegral_lintegral_swap hm2).symm
  have hH1_tot : (∫⁻ a : ℝ, ∫⁻ c : ℝ, H1 a c) = ∫⁻ x : R3, G 1 x := by
    rw [lintegral_r3_eq_triple (G 1) (hG_meas 1)]
    refine lintegral_congr fun a => ?_
    have hm2 : AEMeasurable (Function.uncurry fun b c : ℝ => G 1 (mkR3 a b c))
        (volume.prod volume) :=
      ((hG_meas 1).comp (hmk_meas.comp
        (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))).aemeasurable
    exact (lintegral_lintegral_swap hm2).symm
  have hH2_tot : (∫⁻ a : ℝ, ∫⁻ b : ℝ, H2 a b) = ∫⁻ x : R3, G 2 x := by
    rw [lintegral_r3_eq_triple (G 2) (hG_meas 2)]
  have hf6_m : Measurable (fun x : R3 => ENNReal.ofReal (‖f x‖ ^ 6)) :=
    ENNReal.continuous_ofReal.measurable.comp (f.continuous.norm.pow 6).measurable
  rw [lintegral_r3_eq_triple (fun x : R3 => ENNReal.ofReal (‖f x‖ ^ 6)) hf6_m]
  calc (∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ c : ℝ, ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 6))
      ≤ ∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ c : ℝ,
          H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ) :=
        lintegral_mono fun a => lintegral_mono fun b => lintegral_mono fun c => hpt_bound a b c
    _ ≤ (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) *
        (∫⁻ a : ℝ, ∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
        (∫⁻ a : ℝ, ∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) :=
        loomis_whitney_lintegral hH0_meas hH1_meas hH2_meas
    _ = _ := by rw [hH0_tot, hH1_tot, hH2_tot]

lemma sobolev_L6_le_H1 (f : SchwartzMap R3 ℂ) :
    ∫ x : R3, ‖f x‖ ^ 6 ≤ 4096 * (∑ j : Fin 3, ∫ x : R3, ‖pdc j f x‖ ^ 2) ^ 3 := by
  have hcd : ContDiff ℝ ∞ (f : R3 → ℂ) := f.smooth ⊤
  let G : Fin 3 → R3 → ℝ≥0∞ := fun j x => ENNReal.ofReal (4 * ‖f x‖ ^ 3 * ‖pdc j f x‖)
  have hlw : (∫⁻ x : R3, ENNReal.ofReal (‖f x‖ ^ 6)) ≤
      (∫⁻ x : R3, G 0 x) ^ (1 / 2 : ℝ) *
      (∫⁻ x : R3, G 1 x) ^ (1 / 2 : ℝ) *
      (∫⁻ x : R3, G 2 x) ^ (1 / 2 : ℝ) := sobolev_lintegral_bound f
  have hGj_le : ∀ j : Fin 3,
      (∫⁻ x : R3, G j x) ≤
        ENNReal.ofReal 4 *
          (∫⁻ x : R3, ENNReal.ofReal (‖f x‖ ^ 6)) ^ (1 / 2 : ℝ) *
          (∫⁻ x : R3, ENNReal.ofReal (‖pdc j f x‖ ^ 2)) ^ (1 / 2 : ℝ) := fun j => by
    have hrw : ∀ x : R3, G j x =
        ENNReal.ofReal 4 *
          (ENNReal.ofReal (‖f x‖ ^ 6) ^ (1 / 2 : ℝ) * ENNReal.ofReal (‖pdc j f x‖ ^ 2) ^ (1 / 2 : ℝ)) := fun x => by
      dsimp only [G]
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h1 : (‖f x‖ ^ 6) ^ (1 / 2 : ℝ) = ‖f x‖ ^ 3 := by
        rw [← Real.rpow_natCast ‖f x‖ 6, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_natCast ‖f x‖ 3]
        congr 1; norm_num
      have h2 : (‖pdc j f x‖ ^ 2) ^ (1 / 2 : ℝ) = ‖pdc j f x‖ := by
        rw [← Real.rpow_natCast ‖pdc j f x‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        norm_num
      rw [h1, h2]; ring
    simp_rw [hrw]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
    exact mul_le_mul' le_rfl (lintegral_cs
      (ENNReal.continuous_ofReal.measurable.comp (f.continuous.norm.pow 6).measurable).aemeasurable
      (ENNReal.continuous_ofReal.measurable.comp
        ((contDiff_infty_fderiv_apply hcd (e3 j)).continuous.norm.pow 2).measurable).aemeasurable)
  -- Convert lintegrals to Bochner integrals and finish algebraically
  have hf6_int : Integrable (fun x : R3 => ‖f x‖ ^ 6) volume := schwartz_integrable_pow f 6 (by norm_num)
  have hdu2_int : ∀ j : Fin 3, Integrable (fun x : R3 => ‖pdc j f x‖ ^ 2) volume := fun j =>
    schwartz_integrable_pow (schwartzPdc j f) 2 (by norm_num)
  set I6 : ℝ := ∫ x : R3, ‖f x‖ ^ 6
  set D : Fin 3 → ℝ := fun j => ∫ x : R3, ‖pdc j f x‖ ^ 2
  have hI6_nn : 0 ≤ I6 := integral_nonneg fun _ => by positivity
  have hD_nn : ∀ j : Fin 3, 0 ≤ D j := fun j => integral_nonneg fun _ => by positivity
  have hI6_eq : ∫⁻ x : R3, ENNReal.ofReal (‖f x‖ ^ 6) = ENNReal.ofReal I6 :=
    (ofReal_integral_eq_lintegral_ofReal hf6_int (Eventually.of_forall fun _ => by positivity)).symm
  have hD_eq : ∀ j : Fin 3, ∫⁻ x : R3, ENNReal.ofReal (‖pdc j f x‖ ^ 2) = ENNReal.ofReal (D j) := fun j =>
    (ofReal_integral_eq_lintegral_ofReal (hdu2_int j) (Eventually.of_forall fun _ => by positivity)).symm
  have hGj_real : ∀ j : Fin 3,
      (∫⁻ x : R3, G j x) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (2 * I6 ^ (1 / 4 : ℝ) * D j ^ (1 / 4 : ℝ)) := fun j => by
    have h := ENNReal.rpow_le_rpow (hGj_le j) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rw [hI6_eq, hD_eq j] at h
    refine h.trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num,
      ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg hI6_nn (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (hD_nn j) (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h4]
  have hcomb_enn : ENNReal.ofReal I6 ≤
      ENNReal.ofReal (8 * I6 ^ (3 / 4 : ℝ) * (D 0 ^ (1 / 4 : ℝ) * D 1 ^ (1 / 4 : ℝ) * D 2 ^ (1 / 4 : ℝ))) := by
    rw [← hI6_eq]
    calc (∫⁻ x : R3, ENNReal.ofReal (‖f x‖ ^ 6))
        ≤ (∫⁻ x : R3, G 0 x) ^ (1 / 2 : ℝ) *
          (∫⁻ x : R3, G 1 x) ^ (1 / 2 : ℝ) *
          (∫⁻ x : R3, G 2 x) ^ (1 / 2 : ℝ) := hlw
      _ ≤ ENNReal.ofReal (2 * I6 ^ (1 / 4 : ℝ) * D 0 ^ (1 / 4 : ℝ)) *
          ENNReal.ofReal (2 * I6 ^ (1 / 4 : ℝ) * D 1 ^ (1 / 4 : ℝ)) *
          ENNReal.ofReal (2 * I6 ^ (1 / 4 : ℝ) * D 2 ^ (1 / 4 : ℝ)) :=
          mul_le_mul' (mul_le_mul' (hGj_real 0) (hGj_real 1)) (hGj_real 2)
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hp3 : I6 ^ (1 / 4 : ℝ) * I6 ^ (1 / 4 : ℝ) * I6 ^ (1 / 4 : ℝ) = I6 ^ (3 / 4 : ℝ) := by
            rcases eq_or_lt_of_le hI6_nn with h0 | hpos
            · rw [← h0]; norm_num
            · rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]; norm_num
          calc 2 * I6 ^ (1 / 4 : ℝ) * D 0 ^ (1 / 4 : ℝ) *
                (2 * I6 ^ (1 / 4 : ℝ) * D 1 ^ (1 / 4 : ℝ)) *
                (2 * I6 ^ (1 / 4 : ℝ) * D 2 ^ (1 / 4 : ℝ))
              = 8 * (I6 ^ (1 / 4 : ℝ) * I6 ^ (1 / 4 : ℝ) * I6 ^ (1 / 4 : ℝ)) *
                (D 0 ^ (1 / 4 : ℝ) * D 1 ^ (1 / 4 : ℝ) * D 2 ^ (1 / 4 : ℝ)) := by ring
            _ = _ := by rw [hp3]
  have hcomb : I6 ≤ 8 * I6 ^ (3 / 4 : ℝ) * (D 0 ^ (1 / 4 : ℝ) * D 1 ^ (1 / 4 : ℝ) * D 2 ^ (1 / 4 : ℝ)) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomb_enn
    rwa [ENNReal.toReal_ofReal hI6_nn, ENNReal.toReal_ofReal (by positivity)] at h
  have hI6_le_prod : I6 ≤ 4096 * (D 0 * D 1 * D 2) := by
    rcases eq_or_lt_of_le hI6_nn with h0 | hpos
    · rw [← h0]; positivity
    · have h14 : I6 ^ (1 / 4 : ℝ) ≤ 8 * (D 0 ^ (1 / 4 : ℝ) * D 1 ^ (1 / 4 : ℝ) * D 2 ^ (1 / 4 : ℝ)) := by
        have hmul : I6 ^ (1 / 4 : ℝ) * I6 ^ (3 / 4 : ℝ) = I6 := by
          rw [← Real.rpow_add hpos]; norm_num
        have hpos34 : 0 < I6 ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hpos _
        nlinarith [hcomb, hmul]
      have hpow4 := pow_le_pow_left₀ (by positivity) h14 4
      have h4_eq : ∀ y : ℝ, 0 ≤ y → (y ^ (1 / 4 : ℝ)) ^ 4 = y := fun y hy => by
        rw [← Real.rpow_natCast (y ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hy]; norm_num
      calc I6 = (I6 ^ (1 / 4 : ℝ)) ^ 4 := (h4_eq I6 hI6_nn).symm
        _ ≤ (8 * (D 0 ^ (1 / 4 : ℝ) * D 1 ^ (1 / 4 : ℝ) * D 2 ^ (1 / 4 : ℝ))) ^ 4 := hpow4
        _ = 4096 * ((D 0 ^ (1 / 4 : ℝ)) ^ 4 * (D 1 ^ (1 / 4 : ℝ)) ^ 4 * (D 2 ^ (1 / 4 : ℝ)) ^ 4) := by ring
        _ = 4096 * (D 0 * D 1 * D 2) := by
            rw [h4_eq (D 0) (hD_nn 0), h4_eq (D 1) (hD_nn 1), h4_eq (D 2) (hD_nn 2)]
  set S : ℝ := ∑ j : Fin 3, D j
  have hS_ge : ∀ j : Fin 3, D j ≤ S := fun j =>
    Finset.single_le_sum (fun i _ => hD_nn i) (Finset.mem_univ j)
  have hprod_le : D 0 * D 1 * D 2 ≤ S ^ 3 := by
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => hD_nn i
    calc D 0 * D 1 * D 2 ≤ S * S * S :=
          mul_le_mul (mul_le_mul (hS_ge 0) (hS_ge 1) (hD_nn 1) hS_nn) (hS_ge 2) (hD_nn 2) (by positivity)
      _ = S ^ 3 := by ring
  exact hI6_le_prod.trans (mul_le_mul_of_nonneg_left hprod_le (by norm_num))

/- Section 3: Algebraic inequalities, L^2 norm helpers, and continuity from C0H1 -/

lemma lp_norm_sq_eq_integral {F : Type*} [NormedAddCommGroup F] (g : Lp F 2 (volume : Measure R3)) :
    ∫ x : R3, ‖g x‖ ^ 2 = ‖g‖ ^ 2 := by
  have hint : Integrable (fun x : R3 => ‖g x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  have hlint : ∫⁻ x : R3, ENNReal.ofReal (‖g x‖ ^ 2) = ENNReal.ofReal (∫ x : R3, ‖g x‖ ^ 2) :=
    (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => by positivity)).symm
  have hel : eLpNorm g 2 volume = (∫⁻ x : R3, ENNReal.ofReal (‖g x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [ENNReal.toReal_ofNat, ← ofReal_norm_eq_enorm (g x),
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
  have hnorm : ‖g‖ = (∫ x : R3, ‖g x‖ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [Lp.norm_def, hel, hlint,
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num),
      ENNReal.toReal_ofReal (by positivity)]
  rw [hnorm, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ => sq_nonneg _)]
  norm_num

lemma young_pow5_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 5 * b ≤ (5 / 6) * a ^ 6 + (1 / 6) * b ^ 6 := by
  have hfact : (5 / 6) * a ^ 6 + (1 / 6) * b ^ 6 - a ^ 5 * b =
      (1 / 6) * (b - a) ^ 2 * (b ^ 4 + 2 * b ^ 3 * a + 3 * b ^ 2 * a ^ 2 + 4 * b * a ^ 3 + 5 * a ^ 4) := by
    ring
  have hnn : 0 ≤ (1 / 6) * (b - a) ^ 2 *
      (b ^ 4 + 2 * b ^ 3 * a + 3 * b ^ 2 * a ^ 2 + 4 * b * a ^ 3 + 5 * a ^ 4) := by
    positivity
  linarith

lemma young_pow5_scaled {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 < δ) :
    a ^ 5 * b ≤ (5 / 6) * δ ^ 6 * a ^ 6 + (1 / 6) * δ ^ (-30 : ℤ) * b ^ 6 := by
  have h := young_pow5_mul (a := δ * a) (b := δ⁻¹ ^ 5 * b) (by positivity) (by positivity)
  have hL : (δ * a) ^ 5 * (δ⁻¹ ^ 5 * b) = a ^ 5 * b := by
    have hne : δ ≠ 0 := hδ.ne'
    field_simp
  have hR1 : (δ * a) ^ 6 = δ ^ 6 * a ^ 6 := by ring
  have hR2 : (δ⁻¹ ^ 5 * b) ^ 6 = δ ^ (-30 : ℤ) * b ^ 6 := by
    rw [mul_pow, ← pow_mul, inv_pow, zpow_neg, show (30 : ℤ) = ((30 : ℕ) : ℤ) from rfl, zpow_natCast]
  rw [hL, hR1, hR2] at h
  linarith

lemma abs_pow6_sub_pow6_le (z w : ℂ) :
    |‖z‖ ^ 6 - ‖w‖ ^ 6| ≤ 1500 * ‖w‖ ^ 5 * ‖z - w‖ + 1500 * ‖z - w‖ ^ 6 := by
  set a : ℝ := ‖z‖
  set b : ℝ := ‖w‖
  set d : ℝ := ‖z - w‖
  have ha0 : 0 ≤ a := norm_nonneg z
  have hb0 : 0 ≤ b := norm_nonneg w
  have hd0 : 0 ≤ d := norm_nonneg (z - w)
  have hab : |a - b| ≤ d := abs_norm_sub_norm_le z w
  have ha_le : a ≤ b + d := by linarith [(abs_le.mp hab).2]
  have hfact : a ^ 6 - b ^ 6 =
      (a - b) * (a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 + a * b ^ 4 + b ^ 5) := by ring
  have hsum_nn : 0 ≤ a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 + a * b ^ 4 + b ^ 5 := by
    positivity
  have hsum_le : a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 + a * b ^ 4 + b ^ 5 ≤
      6 * (2 * b + d) ^ 5 := by
    have h1 : a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 + a * b ^ 4 + b ^ 5 ≤
        6 * (a + b) ^ 5 := by
      have hexp : 6 * (a + b) ^ 5 -
          (a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 + a * b ^ 4 + b ^ 5) =
          5 * a ^ 5 + 29 * a ^ 4 * b + 59 * a ^ 3 * b ^ 2 + 59 * a ^ 2 * b ^ 3 + 29 * a * b ^ 4 + 5 * b ^ 5 := by
        ring
      have hnn : 0 ≤ 5 * a ^ 5 + 29 * a ^ 4 * b + 59 * a ^ 3 * b ^ 2 + 59 * a ^ 2 * b ^ 3 +
          29 * a * b ^ 4 + 5 * b ^ 5 := by positivity
      linarith
    have h2 : (a + b) ^ 5 ≤ (2 * b + d) ^ 5 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 5
    linarith
  have h2bd : (2 * b + d) ^ 5 ≤ 243 * (b ^ 5 + d ^ 5) := by
    rcases le_total b d with hbd | hdb
    · calc (2 * b + d) ^ 5 ≤ (3 * d) ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
        _ = 243 * d ^ 5 := by ring
        _ ≤ 243 * (b ^ 5 + d ^ 5) := by nlinarith [pow_nonneg hb0 5]
    · calc (2 * b + d) ^ 5 ≤ (3 * b) ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
        _ = 243 * b ^ 5 := by ring
        _ ≤ 243 * (b ^ 5 + d ^ 5) := by nlinarith [pow_nonneg hd0 5]
  rw [hfact, abs_mul, abs_of_nonneg hsum_nn]
  calc |a - b| * (a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 + a * b ^ 4 + b ^ 5)
      ≤ d * (6 * (2 * b + d) ^ 5) := mul_le_mul hab hsum_le hsum_nn hd0
    _ ≤ d * (6 * (243 * (b ^ 5 + d ^ 5))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2bd (by norm_num)) hd0
    _ = 1458 * b ^ 5 * d + 1458 * d ^ 6 := by ring
    _ ≤ 1500 * b ^ 5 * d + 1500 * d ^ 6 := by
        have h1 : 0 ≤ b ^ 5 * d := by positivity
        have h2 : 0 ≤ d ^ 6 := by positivity
        linarith

lemma norm_pow4_mul_sub_le (z w : ℂ) :
    ‖((‖z‖ ^ 4 : ℝ) : ℂ) * z - ((‖w‖ ^ 4 : ℝ) : ℂ) * w‖ ≤
      450 * ‖w‖ ^ 4 * ‖z - w‖ + 450 * ‖z - w‖ ^ 5 := by
  set a : ℝ := ‖z‖
  set b : ℝ := ‖w‖
  set d : ℝ := ‖z - w‖
  have ha0 : 0 ≤ a := norm_nonneg z
  have hb0 : 0 ≤ b := norm_nonneg w
  have hd0 : 0 ≤ d := norm_nonneg (z - w)
  have hab : |a - b| ≤ d := abs_norm_sub_norm_le z w
  have ha_le : a ≤ b + d := by linarith [(abs_le.mp hab).2]
  have hsplit : ((‖z‖ ^ 4 : ℝ) : ℂ) * z - ((‖w‖ ^ 4 : ℝ) : ℂ) * w =
      ((‖z‖ ^ 4 : ℝ) : ℂ) * (z - w) + (((‖z‖ ^ 4 - ‖w‖ ^ 4 : ℝ) : ℂ) * w) := by
    push_cast; ring
  rw [hsplit]
  have htri := norm_add_le (((a ^ 4 : ℝ) : ℂ) * (z - w)) ((((a ^ 4 - b ^ 4 : ℝ) : ℂ) * w))
  have h1 : ‖((a ^ 4 : ℝ) : ℂ) * (z - w)‖ = a ^ 4 * d := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h2 : ‖(((a ^ 4 - b ^ 4 : ℝ) : ℂ) * w)‖ = |a ^ 4 - b ^ 4| * b := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h4fact : |a ^ 4 - b ^ 4| ≤ 4 * (2 * b + d) ^ 3 * d := by
    have heq : a ^ 4 - b ^ 4 = (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := by ring
    have hnn : 0 ≤ a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 := by positivity
    have hle : a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 ≤ 4 * (2 * b + d) ^ 3 := by
      have hsub1 : a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 ≤ 4 * (a + b) ^ 3 := by
        have hexp : 4 * (a + b) ^ 3 - (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) =
            3 * a ^ 3 + 11 * a ^ 2 * b + 11 * a * b ^ 2 + 3 * b ^ 3 := by ring
        have hp : 0 ≤ 3 * a ^ 3 + 11 * a ^ 2 * b + 11 * a * b ^ 2 + 3 * b ^ 3 := by positivity
        linarith
      have hsub2 : (a + b) ^ 3 ≤ (2 * b + d) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      linarith
    rw [heq, abs_mul, abs_of_nonneg hnn]
    calc |a - b| * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3)
        ≤ d * (4 * (2 * b + d) ^ 3) := mul_le_mul hab hle hnn hd0
      _ = 4 * (2 * b + d) ^ 3 * d := by ring
  have hsum4 : a ^ 4 + 4 * (2 * b + d) ^ 3 * b ≤ 450 * (b ^ 4 + d ^ 4) := by
    have h1a : a ^ 4 ≤ (2 * b + d) ^ 4 := pow_le_pow_left₀ ha0 (by linarith) 4
    have h2b : 4 * (2 * b + d) ^ 3 * b ≤ 4 * (2 * b + d) ^ 4 := by
      have h3 : (2 * b + d) ^ 3 * b ≤ (2 * b + d) ^ 3 * (2 * b + d) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      calc 4 * (2 * b + d) ^ 3 * b = 4 * ((2 * b + d) ^ 3 * b) := by ring
        _ ≤ 4 * ((2 * b + d) ^ 3 * (2 * b + d)) := by linarith
        _ = 4 * (2 * b + d) ^ 4 := by ring
    have h3c : (2 * b + d) ^ 4 ≤ 81 * (b ^ 4 + d ^ 4) := by
      rcases le_total b d with hbd | hdb
      · calc (2 * b + d) ^ 4 ≤ (3 * d) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
          _ = 81 * d ^ 4 := by ring
          _ ≤ 81 * (b ^ 4 + d ^ 4) := by nlinarith [pow_nonneg hb0 4]
      · calc (2 * b + d) ^ 4 ≤ (3 * b) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
          _ = 81 * b ^ 4 := by ring
          _ ≤ 81 * (b ^ 4 + d ^ 4) := by nlinarith [pow_nonneg hd0 4]
    have hbd_nn : 0 ≤ b ^ 4 + d ^ 4 := by positivity
    linarith
  calc ‖((a ^ 4 : ℝ) : ℂ) * (z - w) + (((a ^ 4 - b ^ 4 : ℝ) : ℂ) * w)‖
      ≤ a ^ 4 * d + |a ^ 4 - b ^ 4| * b := by rw [← h1, ← h2]; exact htri
    _ ≤ a ^ 4 * d + 4 * (2 * b + d) ^ 3 * d * b :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right h4fact hb0)
    _ = (a ^ 4 + 4 * (2 * b + d) ^ 3 * b) * d := by ring
    _ ≤ (450 * (b ^ 4 + d ^ 4)) * d := mul_le_mul_of_nonneg_right hsum4 hd0
    _ = 450 * b ^ 4 * d + 450 * d ^ 5 := by ring

lemma c0h1_grad_L2_le {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {v : C(ℝ, R3 →₂[volume] (R3 →L[ℝ] ℂ))}
    (hv : ∀ t ∈ Icc (-l) l, ∀ᵐ x, fderiv ℝ (s.u t) x = v t x)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (-l) l) (ht₂ : t₂ ∈ Icc (-l) l) (j : Fin 3) :
    ∫ x : R3, ‖pdc j (s.u t₁) x - pdc j (s.u t₂) x‖ ^ 2 ≤ ‖v t₁ - v t₂‖ ^ 2 := by
  obtain ⟨f₁, hf₁⟩ := s.schwartz t₁ ht₁
  obtain ⟨f₂, hf₂⟩ := s.schwartz t₂ ht₂
  have hint_lhs : Integrable (fun x : R3 => ‖pdc j (s.u t₁) x - pdc j (s.u t₂) x‖ ^ 2) volume := by
    have heq : (fun x : R3 => pdc j (s.u t₁) x - pdc j (s.u t₂) x) =
        fun x => (schwartzPdc j (f₁ - f₂)) x := by
      ext x
      have hsub : (fun y : R3 => (f₁ - f₂) y) = fun y => s.u t₁ y - s.u t₂ y := by
        ext y; change f₁ y - f₂ y = s.u t₁ y - s.u t₂ y; rw [hf₁, hf₂]
      change pdc j (s.u t₁) x - pdc j (s.u t₂) x = fderiv ℝ (fun y => (f₁ - f₂) y) x (e3 j)
      rw [hsub]
      have hd1 := (sol_contDiff_space s ht₁).differentiable (by simp) x
      have hd2 := (sol_contDiff_space s ht₂).differentiable (by simp) x
      rw [fderiv_fun_sub hd1 hd2]; rfl
    have heq2 : (fun x : R3 => ‖pdc j (s.u t₁) x - pdc j (s.u t₂) x‖ ^ 2) =
        fun x => ‖(schwartzPdc j (f₁ - f₂)) x‖ ^ 2 := by
      ext x; rw [congrFun heq x]
    rw [heq2]
    exact schwartz_integrable_pow (schwartzPdc j (f₁ - f₂)) 2 (by norm_num)
  have hint_rhs : Integrable (fun x : R3 => ‖(v t₁ - v t₂) x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (v t₁ - v t₂))).mp
      (Lp.memLp (v t₁ - v t₂))
  rw [← lp_norm_sq_eq_integral (v t₁ - v t₂)]
  refine integral_mono_ae hint_lhs hint_rhs ?_
  filter_upwards [hv t₁ ht₁, hv t₂ ht₂, Lp.coeFn_sub (v t₁) (v t₂)] with x hx1 hx2 hsub
  have hle : ‖pdc j (s.u t₁) x - pdc j (s.u t₂) x‖ ≤ ‖(v t₁ - v t₂) x‖ := by
    have heq : pdc j (s.u t₁) x - pdc j (s.u t₂) x = ((v t₁ - v t₂) x) (e3 j) := by
      dsimp only [pdc]
      rw [hx1, hx2, hsub, Pi.sub_apply, ContinuousLinearMap.sub_apply]
    rw [heq]
    calc ‖((v t₁ - v t₂) x) (e3 j)‖ ≤ ‖(v t₁ - v t₂) x‖ * ‖e3 j‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖(v t₁ - v t₂) x‖ := by rw [norm_e3, mul_one]
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

lemma c0h1_grad_L2_self_le {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {v : C(ℝ, R3 →₂[volume] (R3 →L[ℝ] ℂ))}
    (hv : ∀ t ∈ Icc (-l) l, ∀ᵐ x, fderiv ℝ (s.u t) x = v t x)
    {t : ℝ} (ht : t ∈ Icc (-l) l) (j : Fin 3) :
    ∫ x : R3, ‖pdc j (s.u t) x‖ ^ 2 ≤ ‖v t‖ ^ 2 := by
  obtain ⟨f, hf⟩ := s.schwartz t ht
  have hint_lhs : Integrable (fun x : R3 => ‖pdc j (s.u t) x‖ ^ 2) volume := by
    have heq : pdc j (s.u t) = schwartzPdc j f := by ext x; rw [hf]; rfl
    rw [heq]; exact schwartz_integrable_pow (schwartzPdc j f) 2 (by norm_num)
  have hint_rhs : Integrable (fun x : R3 => ‖(v t) x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (v t))).mp (Lp.memLp (v t))
  rw [← lp_norm_sq_eq_integral (v t)]
  refine integral_mono_ae hint_lhs hint_rhs ?_
  filter_upwards [hv t ht] with x hx
  have hle : ‖pdc j (s.u t) x‖ ≤ ‖v t x‖ := by
    dsimp only [pdc]; rw [hx]
    calc ‖(v t x) (e3 j)‖ ≤ ‖v t x‖ * ‖e3 j‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖v t x‖ := by rw [norm_e3, mul_one]
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

lemma c0h1_u_diff_L6_le {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {v : C(ℝ, R3 →₂[volume] (R3 →L[ℝ] ℂ))}
    (hv : ∀ t ∈ Icc (-l) l, ∀ᵐ x, fderiv ℝ (s.u t) x = v t x)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (-l) l) (ht₂ : t₂ ∈ Icc (-l) l) :
    ∫ x : R3, ‖s.u t₁ x - s.u t₂ x‖ ^ 6 ≤ 4096 * (3 * ‖v t₁ - v t₂‖ ^ 2) ^ 3 := by
  obtain ⟨f₁, hf₁⟩ := s.schwartz t₁ ht₁
  obtain ⟨f₂, hf₂⟩ := s.schwartz t₂ ht₂
  have hsob := sobolev_L6_le_H1 (f₁ - f₂)
  have hfeq : ∀ x : R3, (f₁ - f₂) x = s.u t₁ x - s.u t₂ x := fun x => by
    change f₁ x - f₂ x = s.u t₁ x - s.u t₂ x; rw [hf₁, hf₂]
  have hpdc_eq : ∀ j : Fin 3, ∀ x : R3,
      pdc j (⇑(f₁ - f₂)) x = pdc j (s.u t₁) x - pdc j (s.u t₂) x := fun j x => by
    have hfun : (⇑(f₁ - f₂) : R3 → ℂ) = fun y => s.u t₁ y - s.u t₂ y := funext hfeq
    change fderiv ℝ (⇑(f₁ - f₂)) x (e3 j) = _
    rw [hfun, fderiv_fun_sub ((sol_contDiff_space s ht₁).differentiable (by simp) x)
      ((sol_contDiff_space s ht₂).differentiable (by simp) x)]
    rfl
  have hL : (∫ x : R3, ‖(f₁ - f₂) x‖ ^ 6) = ∫ x : R3, ‖s.u t₁ x - s.u t₂ x‖ ^ 6 :=
    integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [hfeq x])
  have hR : (∑ j : Fin 3, ∫ x : R3, ‖pdc j (⇑(f₁ - f₂)) x‖ ^ 2) =
      ∑ j : Fin 3, ∫ x : R3, ‖pdc j (s.u t₁) x - pdc j (s.u t₂) x‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ =>
      integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [hpdc_eq j x])
  rw [hL, hR] at hsob
  have hsum_le : (∑ j : Fin 3, ∫ x : R3, ‖pdc j (s.u t₁) x - pdc j (s.u t₂) x‖ ^ 2) ≤
      3 * ‖v t₁ - v t₂‖ ^ 2 := by
    calc (∑ j : Fin 3, ∫ x : R3, ‖pdc j (s.u t₁) x - pdc j (s.u t₂) x‖ ^ 2)
        ≤ ∑ _j : Fin 3, ‖v t₁ - v t₂‖ ^ 2 :=
          Finset.sum_le_sum fun j _ => c0h1_grad_L2_le s hv ht₁ ht₂ j
      _ = 3 * ‖v t₁ - v t₂‖ ^ 2 := by simp
  exact hsob.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) hsum_le 3)
    (by norm_num))

lemma abs_int_sq_sub_le {f g : R3 → ℂ}
    (hf : Integrable (fun x : R3 => ‖f x‖ ^ 2) volume)
    (hg : Integrable (fun x : R3 => ‖g x‖ ^ 2) volume)
    (hd : Integrable (fun x : R3 => ‖f x - g x‖ ^ 2) volume)
    {c : ℝ} (hc : 0 < c) :
    |(∫ x : R3, ‖f x‖ ^ 2) - (∫ x : R3, ‖g x‖ ^ 2)| ≤
      c * (∫ x : R3, ‖g x‖ ^ 2) + (1 + 1 / c) * (∫ x : R3, ‖f x - g x‖ ^ 2) := by
  rw [← integral_sub hf hg]
  calc |∫ x : R3, (‖f x‖ ^ 2 - ‖g x‖ ^ 2)|
      ≤ ∫ x : R3, |‖f x‖ ^ 2 - ‖g x‖ ^ 2| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun x : R3 => ‖f x‖ ^ 2 - ‖g x‖ ^ 2)
    _ ≤ ∫ x : R3, (c * ‖g x‖ ^ 2 + (1 + 1 / c) * ‖f x - g x‖ ^ 2) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
          ((hg.const_mul c).add (hd.const_mul (1 + 1 / c))) (Eventually.of_forall fun x => ?_)
        set a := ‖f x‖
        set b := ‖g x‖
        set d := ‖f x - g x‖
        have hab : |a - b| ≤ d := abs_norm_sub_norm_le _ _
        have ha_le : a ≤ b + d := by linarith [(abs_le.mp hab).2]
        have hsq : |a ^ 2 - b ^ 2| ≤ 2 * b * d + d ^ 2 := by
          rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul,
            abs_of_nonneg (by positivity : 0 ≤ a + b)]
          calc |a - b| * (a + b) ≤ d * (2 * b + d) :=
                mul_le_mul hab (by linarith) (by positivity) (norm_nonneg _)
            _ = 2 * b * d + d ^ 2 := by ring
        have hamgm : 2 * b * d ≤ c * b ^ 2 + (1 / c) * d ^ 2 := by
          have h0 : 0 ≤ (c * b - d) ^ 2 / c := div_nonneg (sq_nonneg _) hc.le
          have hexp : c * b ^ 2 + (1 / c) * d ^ 2 - 2 * b * d = (c * b - d) ^ 2 / c := by
            field_simp; ring
          linarith
        linarith
    _ = c * (∫ x : R3, ‖g x‖ ^ 2) + (1 + 1 / c) * (∫ x : R3, ‖f x - g x‖ ^ 2) := by
        rw [integral_add (hg.const_mul c) (hd.const_mul (1 + 1 / c)),
          integral_const_mul, integral_const_mul]

lemma continuousOn_kinetic_coord {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l) (j : Fin 3) :
    ContinuousOn (fun t : ℝ => ∫ x : R3, ‖pdc j (s.u t) x‖ ^ 2) (Icc (-l) l) := by
  obtain ⟨v, hv⟩ := s.C0H1
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨f₀, hf₀⟩ := s.schwartz t₀ ht₀
  have hdu0_int : Integrable (fun x : R3 => ‖pdc j (s.u t₀) x‖ ^ 2) volume := by
    have heq : pdc j (s.u t₀) = schwartzPdc j f₀ := by ext x; rw [hf₀]; rfl
    rw [heq]; exact schwartz_integrable_pow (schwartzPdc j f₀) 2 (by norm_num)
  set K0 : ℝ := ‖v t₀‖
  have hK0_nn : 0 ≤ K0 := norm_nonneg _
  have hv_cont := Metric.continuousAt_iff.mp (v.continuous.continuousAt (x := t₀))
  set r0 : ℝ := min 1 (ε / (2 * (2 * K0 + 2)))
  have hr0_pos : 0 < r0 := lt_min one_pos (div_pos hε (by positivity))
  obtain ⟨δt, hδt_pos, hδt⟩ := hv_cont r0 hr0_pos
  refine ⟨δt, hδt_pos, fun t ht hdist => ?_⟩
  have hvd : ‖v t - v t₀‖ < r0 := by simpa [dist_eq_norm] using hδt hdist
  have hvd_le1 : ‖v t - v t₀‖ ≤ 1 := hvd.le.trans (min_le_left _ _)
  have hvd_kin : ‖v t - v t₀‖ ≤ ε / (2 * (2 * K0 + 2)) := hvd.le.trans (min_le_right _ _)
  obtain ⟨f, hf⟩ := s.schwartz t ht
  have hdu_int : Integrable (fun x : R3 => ‖pdc j (s.u t) x‖ ^ 2) volume := by
    have heq : pdc j (s.u t) = schwartzPdc j f := by ext x; rw [hf]; rfl
    rw [heq]; exact schwartz_integrable_pow (schwartzPdc j f) 2 (by norm_num)
  have hdiff_j := c0h1_grad_L2_le s hv ht ht₀ j
  have h0_j := c0h1_grad_L2_self_le s hv ht₀ j
  have hdiff_int_j : Integrable (fun x : R3 => ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖ ^ 2) volume := by
    have heq : (fun x : R3 => ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖ ^ 2) =
        fun x => ‖(schwartzPdc j (f - f₀)) x‖ ^ 2 := by
      ext x
      have hsub : (fun y : R3 => (f - f₀) y) = fun y => s.u t y - s.u t₀ y := by
        ext y; change f y - f₀ y = s.u t y - s.u t₀ y; rw [hf, hf₀]
      have hp : pdc j (s.u t) x - pdc j (s.u t₀) x = (schwartzPdc j (f - f₀)) x := by
        change pdc j (s.u t) x - pdc j (s.u t₀) x = fderiv ℝ (fun y => (f - f₀) y) x (e3 j)
        rw [hsub, fderiv_fun_sub ((sol_contDiff_space s ht).differentiable (by simp) x)
          ((sol_contDiff_space s ht₀).differentiable (by simp) x)]
        rfl
      rw [hp]
    rw [heq]; exact schwartz_integrable_pow (schwartzPdc j (f - f₀)) 2 (by norm_num)
  rw [Real.dist_eq]
  set D0 : ℝ := |(∫ x : R3, ‖pdc j (s.u t) x‖ ^ 2) - (∫ x : R3, ‖pdc j (s.u t₀) x‖ ^ 2)|
  have hcs : ∀ c : ℝ, 0 < c → D0 ≤ c * K0 ^ 2 + (1 + 1 / c) * ‖v t - v t₀‖ ^ 2 := fun c hc =>
    (abs_int_sq_sub_le hdu_int hdu0_int hdiff_int_j hc).trans
      (add_le_add (mul_le_mul_of_nonneg_left h0_j hc.le)
        (mul_le_mul_of_nonneg_left hdiff_j (by positivity)))
  have hle_bound : D0 ≤ (2 * K0 + 2) * ‖v t - v t₀‖ := by
    by_cases h0 : ‖v t - v t₀‖ = 0
    · have hD0_le : ∀ c : ℝ, 0 < c → D0 ≤ c * K0 ^ 2 := fun c hc => by
        have h := hcs c hc
        rw [h0] at h
        nlinarith
      have hD0_z : D0 = 0 := by
        by_contra hne
        have hpos : 0 < D0 := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
        have h1 := hD0_le (D0 / (2 * (K0 ^ 2 + 1))) (div_pos hpos (by positivity))
        have hlt : D0 / (2 * (K0 ^ 2 + 1)) * K0 ^ 2 < D0 := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
        linarith
      rw [hD0_z]; positivity
    · have hpos : 0 < ‖v t - v t₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      by_cases hK0 : K0 = 0
      · have h := hcs 1 one_pos
        rw [hK0] at h
        nlinarith [hvd_le1, hK0_nn]
      · have hK0_pos : 0 < K0 := lt_of_le_of_ne hK0_nn (Ne.symm hK0)
        have h := hcs (‖v t - v t₀‖ / K0) (div_pos hpos hK0_pos)
        have hsimp : (‖v t - v t₀‖ / K0) * K0 ^ 2 +
            (1 + 1 / (‖v t - v t₀‖ / K0)) * ‖v t - v t₀‖ ^ 2 =
            2 * K0 * ‖v t - v t₀‖ + ‖v t - v t₀‖ ^ 2 := by
          have h1 : ‖v t - v t₀‖ ≠ 0 := hpos.ne'
          have h2 : K0 ≠ 0 := hK0_pos.ne'
          field_simp; ring
        rw [hsimp] at h
        nlinarith [hvd_le1]
  calc D0 ≤ (2 * K0 + 2) * ‖v t - v t₀‖ := hle_bound
    _ ≤ (2 * K0 + 2) * (ε / (2 * (2 * K0 + 2))) := mul_le_mul_of_nonneg_left hvd_kin (by positivity)
    _ = ε / 2 := by
        have hne : (2 * K0 + 2 : ℝ) ≠ 0 := by positivity
        field_simp
    _ < ε := half_lt_self hε

lemma continuousOn_potential {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l) :
    ContinuousOn (fun t : ℝ => ∫ x : R3, ‖s.u t x‖ ^ 6) (Icc (-l) l) := by
  obtain ⟨v, hv⟩ := s.C0H1
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨f₀, hf₀⟩ := s.schwartz t₀ ht₀
  have hu06_int : Integrable (fun x : R3 => ‖s.u t₀ x‖ ^ 6) volume := by
    rw [hf₀]; exact schwartz_integrable_pow f₀ 6 (by norm_num)
  set I0 : ℝ := ∫ x : R3, ‖s.u t₀ x‖ ^ 6
  have hI0_nn : 0 ≤ I0 := integral_nonneg fun _ => by positivity
  set A : ℝ := 1500 * (I0 + 1)
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  set δ0 : ℝ := min 1 ((ε / (3 * A)) ^ (1 / 6 : ℝ))
  have hδ0_pos : 0 < δ0 := lt_min one_pos (Real.rpow_pos_of_pos (div_pos hε (by positivity)) _)
  have hδ0_pow6 : δ0 ^ 6 ≤ ε / (3 * A) := by
    calc δ0 ^ 6 ≤ ((ε / (3 * A)) ^ (1 / 6 : ℝ)) ^ 6 :=
          pow_le_pow_left₀ hδ0_pos.le (min_le_right _ _) 6
      _ = ε / (3 * A) := by
          rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (div_pos hε (by positivity)).le]; norm_num
  set Cpot : ℝ := 1500 * ((1 / 6) * δ0 ^ (-30 : ℤ) + 1) * (4096 * 27)
  have hCpot_pos : 0 < Cpot := by dsimp only [Cpot]; positivity
  have hv_cont := Metric.continuousAt_iff.mp (v.continuous.continuousAt (x := t₀))
  set r0 : ℝ := (ε / (3 * Cpot)) ^ (1 / 6 : ℝ)
  have hr0_pos : 0 < r0 := Real.rpow_pos_of_pos (div_pos hε (by positivity)) _
  obtain ⟨δt, hδt_pos, hδt⟩ := hv_cont r0 hr0_pos
  refine ⟨δt, hδt_pos, fun t ht hdist => ?_⟩
  have hvd : ‖v t - v t₀‖ < r0 := by simpa [dist_eq_norm] using hδt hdist
  have hvd_pow6 : ‖v t - v t₀‖ ^ 6 < ε / (3 * Cpot) := by
    calc ‖v t - v t₀‖ ^ 6 < r0 ^ 6 := pow_lt_pow_left₀ hvd (norm_nonneg _) (by norm_num)
      _ = ε / (3 * Cpot) := by
          rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (div_pos hε (by positivity)).le]; norm_num
  obtain ⟨f, hf⟩ := s.schwartz t ht
  have hu6_int : Integrable (fun x : R3 => ‖s.u t x‖ ^ 6) volume := by
    rw [hf]; exact schwartz_integrable_pow f 6 (by norm_num)
  have hdiff6_int : Integrable (fun x : R3 => ‖s.u t x - s.u t₀ x‖ ^ 6) volume := by
    have heq : (fun x : R3 => ‖s.u t x - s.u t₀ x‖ ^ 6) = fun x => ‖(f - f₀) x‖ ^ 6 := by
      ext x; change ‖s.u t x - s.u t₀ x‖ ^ 6 = ‖f x - f₀ x‖ ^ 6; rw [hf, hf₀]
    rw [heq]; exact schwartz_integrable_pow (f - f₀) 6 (by norm_num)
  rw [Real.dist_eq, ← integral_sub hu6_int hu06_int]
  have hdom_int : Integrable (fun x : R3 =>
      1500 * ((5 / 6) * δ0 ^ 6 * ‖s.u t₀ x‖ ^ 6 + ((1 / 6) * δ0 ^ (-30 : ℤ) + 1) * ‖s.u t x - s.u t₀ x‖ ^ 6)) volume :=
    ((hu06_int.const_mul _).add (hdiff6_int.const_mul _)).const_mul 1500
  have hint_le : |∫ x : R3, (‖s.u t x‖ ^ 6 - ‖s.u t₀ x‖ ^ 6)| ≤
      1500 * ((5 / 6) * δ0 ^ 6 * I0 + ((1 / 6) * δ0 ^ (-30 : ℤ) + 1) * ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6) := by
    calc |∫ x : R3, (‖s.u t x‖ ^ 6 - ‖s.u t₀ x‖ ^ 6)|
        ≤ ∫ x : R3, |‖s.u t x‖ ^ 6 - ‖s.u t₀ x‖ ^ 6| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun x : R3 => ‖s.u t x‖ ^ 6 - ‖s.u t₀ x‖ ^ 6)
      _ ≤ ∫ x : R3, 1500 * ((5 / 6) * δ0 ^ 6 * ‖s.u t₀ x‖ ^ 6 +
            ((1 / 6) * δ0 ^ (-30 : ℤ) + 1) * ‖s.u t x - s.u t₀ x‖ ^ 6) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hdom_int
            (Eventually.of_forall fun x => ?_)
          have h1 := abs_pow6_sub_pow6_le (s.u t x) (s.u t₀ x)
          have h2 := young_pow5_scaled (norm_nonneg (s.u t₀ x)) (norm_nonneg (s.u t x - s.u t₀ x)) hδ0_pos
          linarith
      _ = 1500 * ((5 / 6) * δ0 ^ 6 * I0 +
            ((1 / 6) * δ0 ^ (-30 : ℤ) + 1) * ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6) := by
          rw [integral_const_mul, integral_add (hu06_int.const_mul _) (hdiff6_int.const_mul _),
            integral_const_mul, integral_const_mul]
  have h1 : 1500 * ((5 / 6) * δ0 ^ 6 * I0) ≤ ε / 3 := by
    calc 1500 * ((5 / 6) * δ0 ^ 6 * I0)
        ≤ A * δ0 ^ 6 := by dsimp only [A]; nlinarith [pow_nonneg hδ0_pos.le 6]
      _ ≤ A * (ε / (3 * A)) := mul_le_mul_of_nonneg_left hδ0_pow6 hA_pos.le
      _ = ε / 3 := by field_simp
  have h2 : 1500 * (((1 / 6) * δ0 ^ (-30 : ℤ) + 1) * ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6) < ε / 3 := by
    have hsob : ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6 ≤ 4096 * 27 * ‖v t - v t₀‖ ^ 6 := by
      calc ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6
          ≤ 4096 * (3 * ‖v t - v t₀‖ ^ 2) ^ 3 := c0h1_u_diff_L6_le s hv ht ht₀
        _ = 4096 * 27 * ‖v t - v t₀‖ ^ 6 := by ring
    calc 1500 * (((1 / 6) * δ0 ^ (-30 : ℤ) + 1) * ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6)
        ≤ Cpot * ‖v t - v t₀‖ ^ 6 := by
          have hcoef : (1500 : ℝ) * (((1 / 6) * δ0 ^ (-30 : ℤ) + 1) *
              (4096 * 27 * ‖v t - v t₀‖ ^ 6)) = Cpot * ‖v t - v t₀‖ ^ 6 := by
            dsimp only [Cpot]; ring
          rw [← hcoef]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsob (by positivity)) (by norm_num)
      _ < Cpot * (ε / (3 * Cpot)) := mul_lt_mul_of_pos_left hvd_pow6 hCpot_pos
      _ = ε / 3 := by field_simp
  linarith

lemma continuousOn_energy {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l) :
    ContinuousOn (fun t : ℝ => NLSCritical.energy (s.u t)) (Icc (-l) l) := by
  have hcomb : ContinuousOn (fun t : ℝ =>
      (1 / 2) * (∑ j : Fin 3, ∫ x : R3, ‖pdc j (s.u t) x‖ ^ 2) +
      (1 / 6) * (∫ x : R3, ‖s.u t x‖ ^ 6)) (Icc (-l) l) :=
    (continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun j _ =>
      continuousOn_kinetic_coord s j)).add (continuousOn_const.mul (continuousOn_potential s))
  refine hcomb.congr fun t ht => ?_
  obtain ⟨f, hf⟩ := s.schwartz t ht
  have hdu_i : ∀ j : Fin 3, Integrable (fun x : R3 => ‖pdc j (s.u t) x‖ ^ 2) volume := fun j => by
    have heq : pdc j (s.u t) = schwartzPdc j f := by ext x; rw [hf]; rfl
    rw [heq]; exact schwartz_integrable_pow (schwartzPdc j f) 2 (by norm_num)
  have hu6_i : Integrable (fun x : R3 => ‖s.u t x‖ ^ 6) volume := by
    rw [hf]; exact schwartz_integrable_pow f 6 (by norm_num)
  unfold NLSCritical.energy
  change ∫ x : R3, (1 / 2) * (∑ j : Fin 3, ‖pdc j (s.u t) x‖ ^ 2) + (1 / 6) * ‖s.u t x‖ ^ 6 = _
  rw [integral_add ((integrable_finsetSum _ fun j _ => hdu_i j).const_mul _) (hu6_i.const_mul _),
    integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ => hdu_i j]

/- Continuity of weak pairings with a fixed smooth L^2 ∩ L^6 test function φ -/

lemma continuousOn_grad_pairing {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {ψ : R3 → ℂ} (hψ_c : Continuous ψ) (hψ2 : Integrable (fun x : R3 => ‖ψ x‖ ^ 2) volume)
    (j : Fin 3) :
    ContinuousOn (fun t : ℝ => ∫ x : R3, (ψ x * pdc j (s.u t) x).re) (Icc (-l) l) := by
  obtain ⟨v, hv⟩ := s.C0H1
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set M2 : ℝ := ∫ x : R3, ‖ψ x‖ ^ 2
  have hM2_nn : 0 ≤ M2 := integral_nonneg fun _ => sq_nonneg _
  have hv_cont := Metric.continuousAt_iff.mp (v.continuous.continuousAt (x := t₀))
  set r0 : ℝ := ε / (Real.sqrt (M2 + 1) + 1)
  have hr0_pos : 0 < r0 := div_pos hε (by positivity)
  obtain ⟨δt, hδt_pos, hδt⟩ := hv_cont r0 hr0_pos
  refine ⟨δt, hδt_pos, fun t ht hdist => ?_⟩
  have hvd : ‖v t - v t₀‖ < r0 := by simpa [dist_eq_norm] using hδt hdist
  have hprod_int : ∀ τ ∈ Icc (-l) l, Integrable (fun x : R3 => (ψ x * pdc j (s.u τ) x).re) volume := by
    intro τ hτ
    obtain ⟨f, hf⟩ := s.schwartz τ hτ
    have hdu_i : Integrable (fun x : R3 => ‖pdc j (s.u τ) x‖ ^ 2) volume := by
      have heq : pdc j (s.u τ) = schwartzPdc j f := by ext x; rw [hf]; rfl
      rw [heq]; exact schwartz_integrable_pow (schwartzPdc j f) 2 (by norm_num)
    have hc : Continuous (fun x : R3 => (ψ x * pdc j (s.u τ) x).re) :=
      Complex.continuous_re.comp (hψ_c.mul
        ((contDiff_infty_fderiv_apply (sol_contDiff_space s hτ) (e3 j)).continuous))
    refine ((hψ2.const_mul (1 / 2)).add (hdu_i.const_mul (1 / 2))).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    calc |(ψ x * pdc j (s.u τ) x).re|
        ≤ ‖ψ x‖ * ‖pdc j (s.u τ) x‖ := by
          rw [← norm_mul]; exact Complex.abs_re_le_norm _
      _ ≤ (1 / 2) * ‖ψ x‖ ^ 2 + (1 / 2) * ‖pdc j (s.u τ) x‖ ^ 2 := by
          nlinarith [sq_nonneg (‖ψ x‖ - ‖pdc j (s.u τ) x‖)]
  rw [Real.dist_eq, ← integral_sub (hprod_int t ht) (hprod_int t₀ ht₀)]
  have hdiff_int : Integrable (fun x : R3 => ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖ ^ 2) volume := by
    obtain ⟨f, hf⟩ := s.schwartz t ht
    obtain ⟨f₀, hf₀⟩ := s.schwartz t₀ ht₀
    have heq : (fun x : R3 => ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖ ^ 2) =
        fun x => ‖(schwartzPdc j (f - f₀)) x‖ ^ 2 := by
      ext x
      have hsub : (fun y : R3 => (f - f₀) y) = fun y => s.u t y - s.u t₀ y := by
        ext y; change f y - f₀ y = s.u t y - s.u t₀ y; rw [hf, hf₀]
      have hp : pdc j (s.u t) x - pdc j (s.u t₀) x = (schwartzPdc j (f - f₀)) x := by
        change pdc j (s.u t) x - pdc j (s.u t₀) x = fderiv ℝ (fun y => (f - f₀) y) x (e3 j)
        rw [hsub, fderiv_fun_sub ((sol_contDiff_space s ht).differentiable (by simp) x)
          ((sol_contDiff_space s ht₀).differentiable (by simp) x)]
        rfl
      rw [hp]
    rw [heq]; exact schwartz_integrable_pow (schwartzPdc j (f - f₀)) 2 (by norm_num)
  have hcs_c : ∀ c : ℝ, 0 < c →
      |∫ x : R3, ((ψ x * pdc j (s.u t) x).re - (ψ x * pdc j (s.u t₀) x).re)| ≤
        (c / 2) * M2 + (1 / (2 * c)) * ‖v t - v t₀‖ ^ 2 := fun c hc => by
    calc |∫ x : R3, ((ψ x * pdc j (s.u t) x).re - (ψ x * pdc j (s.u t₀) x).re)|
        ≤ ∫ x : R3, |(ψ x * (pdc j (s.u t) x - pdc j (s.u t₀) x)).re| := by
          have hrw : ∀ x : R3, (ψ x * pdc j (s.u t) x).re - (ψ x * pdc j (s.u t₀) x).re =
              (ψ x * (pdc j (s.u t) x - pdc j (s.u t₀) x)).re := fun x => by
            rw [mul_sub, Complex.sub_re]
          simp_rw [hrw]
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun x : R3 => (ψ x * (pdc j (s.u t) x - pdc j (s.u t₀) x)).re)
      _ ≤ ∫ x : R3, ((c / 2) * ‖ψ x‖ ^ 2 + (1 / (2 * c)) * ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖ ^ 2) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            ((hψ2.const_mul (c / 2)).add (hdiff_int.const_mul (1 / (2 * c))))
            (Eventually.of_forall fun x => ?_)
          have h1 : |(ψ x * (pdc j (s.u t) x - pdc j (s.u t₀) x)).re| ≤
              ‖ψ x‖ * ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖ := by
            rw [← norm_mul]; exact Complex.abs_re_le_norm _
          have h2 : 0 ≤ (c * ‖ψ x‖ - ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖) ^ 2 / (2 * c) :=
            div_nonneg (sq_nonneg _) (by positivity)
          have hexp : (c / 2) * ‖ψ x‖ ^ 2 + (1 / (2 * c)) * ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖ ^ 2 -
              ‖ψ x‖ * ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖ =
              (c * ‖ψ x‖ - ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖) ^ 2 / (2 * c) := by
            field_simp; ring
          linarith
      _ = (c / 2) * M2 + (1 / (2 * c)) * ∫ x : R3, ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖ ^ 2 := by
          rw [integral_add (hψ2.const_mul _) (hdiff_int.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ (c / 2) * M2 + (1 / (2 * c)) * ‖v t - v t₀‖ ^ 2 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (c0h1_grad_L2_le s hv ht ht₀ j) (by positivity))
  set sM : ℝ := Real.sqrt (M2 + 1)
  have hsM_pos : 0 < sM := Real.sqrt_pos.mpr (by positivity)
  by_cases h0 : ‖v t - v t₀‖ = 0
  · have hle : ∀ c : ℝ, 0 < c →
        |∫ x : R3, ((ψ x * pdc j (s.u t) x).re - (ψ x * pdc j (s.u t₀) x).re)| ≤ (c / 2) * M2 := fun c hc => by
      simpa [h0] using hcs_c c hc
    have h := hle (ε / (M2 + 1)) (div_pos hε (by positivity))
    calc |∫ x : R3, ((ψ x * pdc j (s.u t) x).re - (ψ x * pdc j (s.u t₀) x).re)|
        ≤ (ε / (M2 + 1) / 2) * M2 := h
      _ < ε := by
          rw [div_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
  · have hpos : 0 < ‖v t - v t₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have h := hcs_c (‖v t - v t₀‖ / sM) (div_pos hpos hsM_pos)
    have hsq : sM ^ 2 = M2 + 1 := Real.sq_sqrt (by positivity)
    have hval : (‖v t - v t₀‖ / sM / 2) * M2 + (1 / (2 * (‖v t - v t₀‖ / sM))) * ‖v t - v t₀‖ ^ 2 ≤
        sM * ‖v t - v t₀‖ := by
      have h1 : (‖v t - v t₀‖ / sM / 2) * M2 ≤ (‖v t - v t₀‖ / sM / 2) * sM ^ 2 := by
        refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : (‖v t - v t₀‖ / sM / 2) * sM ^ 2 +
          (1 / (2 * (‖v t - v t₀‖ / sM))) * ‖v t - v t₀‖ ^ 2 = sM * ‖v t - v t₀‖ := by
        have hne1 : sM ≠ 0 := hsM_pos.ne'
        have hne2 : ‖v t - v t₀‖ ≠ 0 := hpos.ne'
        field_simp; ring
      linarith
    calc |∫ x : R3, ((ψ x * pdc j (s.u t) x).re - (ψ x * pdc j (s.u t₀) x).re)|
        ≤ sM * ‖v t - v t₀‖ := h.trans hval
      _ < sM * r0 := mul_lt_mul_of_pos_left hvd hsM_pos
      _ ≤ ε := by
          dsimp only [r0]
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith

lemma nl_pairing_pt_bound (p b d δ0 : ℝ) (hp0 : 0 ≤ p) (hb0 : 0 ≤ b) (hd0 : 0 ≤ d)
    (hδ0 : 0 < δ0) (hδ0_le1 : δ0 ≤ 1) :
    450 * (p * b ^ 4 * d + p * d ^ 5) ≤
      450 * ((5 / 6) * δ0 ^ 6 * (p ^ 6 + b ^ 6) + (1 / 6) * δ0 ^ 6 * p ^ 6 +
        ((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ)) * d ^ 6) := by
  have hpb4 : p * b ^ 4 ≤ p ^ 5 + b ^ 5 := by
    rcases le_total p b with hle | hge
    · have h1 : p * b ^ 4 ≤ b ^ 5 := by
        calc p * b ^ 4 ≤ b * b ^ 4 := mul_le_mul_of_nonneg_right hle (by positivity)
          _ = b ^ 5 := by ring
      linarith [pow_nonneg hp0 5]
    · have h1 : p * b ^ 4 ≤ p ^ 5 := by
        calc p * b ^ 4 ≤ p * p ^ 4 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hge 4) hp0
          _ = p ^ 5 := by ring
      linarith [pow_nonneg hb0 5]
  have hterm1 : p * b ^ 4 * d ≤
      (5 / 6) * δ0 ^ 6 * (p ^ 6 + b ^ 6) + (1 / 3) * δ0 ^ (-30 : ℤ) * d ^ 6 := by
    have h1 := young_pow5_scaled hp0 hd0 hδ0
    have h2 := young_pow5_scaled hb0 hd0 hδ0
    have h3 : p * b ^ 4 * d ≤ p ^ 5 * d + b ^ 5 * d := by
      nlinarith [mul_le_mul_of_nonneg_right hpb4 hd0]
    linarith
  have hterm2 : p * d ^ 5 ≤
      (1 / 6) * δ0 ^ 6 * p ^ 6 + (5 / 6) * δ0 ^ (-6 : ℤ) * d ^ 6 := by
    have h := young_pow5_mul (a := δ0⁻¹ * d) (b := δ0 ^ 5 * p) (by positivity) (by positivity)
    have hL : (δ0⁻¹ * d) ^ 5 * (δ0 ^ 5 * p) = p * d ^ 5 := by
      have hne : δ0 ≠ 0 := hδ0.ne'
      field_simp
    have hR1 : (δ0⁻¹ * d) ^ 6 = δ0 ^ (-6 : ℤ) * d ^ 6 := by
      rw [mul_pow, inv_pow, zpow_neg, show (6 : ℤ) = ((6 : ℕ) : ℤ) from rfl, zpow_natCast]
    have hR2 : (δ0 ^ 5 * p) ^ 6 ≤ δ0 ^ 6 * p ^ 6 := by
      have h30 : δ0 ^ 30 ≤ δ0 ^ 6 := pow_le_pow_of_le_one hδ0.le hδ0_le1 (by norm_num)
      have hexp : (δ0 ^ 5 * p) ^ 6 = δ0 ^ 30 * p ^ 6 := by ring
      rw [hexp]
      exact mul_le_mul_of_nonneg_right h30 (by positivity)
    rw [hL, hR1] at h
    linarith
  linarith

lemma continuousOn_nl_pairing {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {φ : R3 → ℂ} (hφ_c : Continuous φ) (hφ6 : Integrable (fun x : R3 => ‖φ x‖ ^ 6) volume) :
    ContinuousOn (fun t : ℝ => ∫ x : R3, (φ x * (((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x)).re)
      (Icc (-l) l) := by
  obtain ⟨v, hv⟩ := s.C0H1
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨f₀, hf₀⟩ := s.schwartz t₀ ht₀
  have hu06_int : Integrable (fun x : R3 => ‖s.u t₀ x‖ ^ 6) volume := by
    rw [hf₀]; exact schwartz_integrable_pow f₀ 6 (by norm_num)
  set P6 : ℝ := ∫ x : R3, ‖φ x‖ ^ 6
  set I0 : ℝ := ∫ x : R3, ‖s.u t₀ x‖ ^ 6
  have hP6_nn : 0 ≤ P6 := integral_nonneg fun _ => by positivity
  have hI0_nn : 0 ≤ I0 := integral_nonneg fun _ => by positivity
  set A : ℝ := 450 * ((5 / 6) * (P6 + I0) + (1 / 6) * P6 + 1)
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  set δ0 : ℝ := min 1 ((ε / (2 * A)) ^ (1 / 6 : ℝ))
  have hδ0_pos : 0 < δ0 := lt_min one_pos (Real.rpow_pos_of_pos (div_pos hε (by positivity)) _)
  have hδ0_pow6 : δ0 ^ 6 ≤ ε / (2 * A) := by
    calc δ0 ^ 6 ≤ ((ε / (2 * A)) ^ (1 / 6 : ℝ)) ^ 6 :=
          pow_le_pow_left₀ hδ0_pos.le (min_le_right _ _) 6
      _ = ε / (2 * A) := by
          rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (div_pos hε (by positivity)).le]; norm_num
  set Cnl : ℝ := 450 * ((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ) + 1) * (4096 * 27)
  have hCnl_pos : 0 < Cnl := by dsimp only [Cnl]; positivity
  have hv_cont := Metric.continuousAt_iff.mp (v.continuous.continuousAt (x := t₀))
  set r0 : ℝ := (ε / (3 * Cnl)) ^ (1 / 6 : ℝ)
  have hr0_pos : 0 < r0 := Real.rpow_pos_of_pos (div_pos hε (by positivity)) _
  obtain ⟨δt, hδt_pos, hδt⟩ := hv_cont r0 hr0_pos
  refine ⟨δt, hδt_pos, fun t ht hdist => ?_⟩
  have hvd : ‖v t - v t₀‖ < r0 := by simpa [dist_eq_norm] using hδt hdist
  have hvd_pow6 : ‖v t - v t₀‖ ^ 6 < ε / (3 * Cnl) := by
    calc ‖v t - v t₀‖ ^ 6 < r0 ^ 6 := pow_lt_pow_left₀ hvd (norm_nonneg _) (by norm_num)
      _ = ε / (3 * Cnl) := by
          rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (div_pos hε (by positivity)).le]; norm_num
  have hnl_int : ∀ τ ∈ Icc (-l) l,
      Integrable (fun x : R3 => (φ x * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re) volume := by
    intro τ hτ
    obtain ⟨f, hf⟩ := s.schwartz τ hτ
    have hu6_i : Integrable (fun x : R3 => ‖s.u τ x‖ ^ 6) volume := by
      rw [hf]; exact schwartz_integrable_pow f 6 (by norm_num)
    have hc : Continuous (fun x : R3 => (φ x * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re) :=
      Complex.continuous_re.comp (hφ_c.mul
        ((Complex.continuous_ofReal.comp ((sol_contDiff_space s hτ).continuous.norm.pow 4)).mul
          (sol_contDiff_space s hτ).continuous))
    refine ((hφ6.const_mul (1 / 6)).add (hu6_i.const_mul (5 / 6))).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    calc |(φ x * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re|
        ≤ ‖φ x‖ * ‖s.u τ x‖ ^ 5 := by
          calc |(φ x * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re|
              ≤ ‖φ x * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)‖ := Complex.abs_re_le_norm _
            _ = ‖φ x‖ * ‖s.u τ x‖ ^ 5 := by
                rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring
      _ ≤ (1 / 6) * ‖φ x‖ ^ 6 + (5 / 6) * ‖s.u τ x‖ ^ 6 := by
          have h := young_pow5_mul (norm_nonneg (s.u τ x)) (norm_nonneg (φ x))
          linarith
  obtain ⟨f, hf⟩ := s.schwartz t ht
  have hdiff6_int : Integrable (fun x : R3 => ‖s.u t x - s.u t₀ x‖ ^ 6) volume := by
    have heq : (fun x : R3 => ‖s.u t x - s.u t₀ x‖ ^ 6) = fun x => ‖(f - f₀) x‖ ^ 6 := by
      ext x; change ‖s.u t x - s.u t₀ x‖ ^ 6 = ‖f x - f₀ x‖ ^ 6; rw [hf, hf₀]
    rw [heq]; exact schwartz_integrable_pow (f - f₀) 6 (by norm_num)
  rw [Real.dist_eq, ← integral_sub (hnl_int t ht) (hnl_int t₀ ht₀)]
  have hdom1 : Integrable (fun x : R3 => (5 / 6) * δ0 ^ 6 * (‖φ x‖ ^ 6 + ‖s.u t₀ x‖ ^ 6)) volume :=
    (hφ6.add hu06_int).const_mul _
  have hdom2 : Integrable (fun x : R3 => (1 / 6) * δ0 ^ 6 * ‖φ x‖ ^ 6) volume :=
    hφ6.const_mul _
  have hdom3 : Integrable (fun x : R3 =>
      ((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ)) * ‖s.u t x - s.u t₀ x‖ ^ 6) volume :=
    hdiff6_int.const_mul _
  have hdom : Integrable (fun x : R3 =>
      450 * ((5 / 6) * δ0 ^ 6 * (‖φ x‖ ^ 6 + ‖s.u t₀ x‖ ^ 6) +
        (1 / 6) * δ0 ^ 6 * ‖φ x‖ ^ 6 +
        ((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ)) * ‖s.u t x - s.u t₀ x‖ ^ 6)) volume :=
    ((hdom1.add hdom2).add hdom3).const_mul 450
  have hint_le : |∫ x : R3, ((φ x * (((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x)).re -
        (φ x * (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x)).re)| ≤
      450 * ((5 / 6) * δ0 ^ 6 * (P6 + I0) + (1 / 6) * δ0 ^ 6 * P6 +
        ((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ)) * ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6) := by
    calc |∫ x : R3, ((φ x * (((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x)).re -
            (φ x * (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x)).re)|
        ≤ ∫ x : R3, |(φ x * ((((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x) -
            (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x))).re| := by
          have hrw : ∀ x : R3,
              (φ x * (((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x)).re -
              (φ x * (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x)).re =
              (φ x * ((((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x) -
                (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x))).re := fun x => by
            rw [mul_sub, Complex.sub_re]
          simp_rw [hrw]
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun x : R3 => (φ x * ((((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x) -
              (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x))).re)
      _ ≤ ∫ x : R3, 450 * ((5 / 6) * δ0 ^ 6 * (‖φ x‖ ^ 6 + ‖s.u t₀ x‖ ^ 6) +
            (1 / 6) * δ0 ^ 6 * ‖φ x‖ ^ 6 +
            ((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ)) * ‖s.u t x - s.u t₀ x‖ ^ 6) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hdom
            (Eventually.of_forall fun x => ?_)
          have hstep1 : |(φ x * ((((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x) -
                (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x))).re| ≤
              450 * (‖φ x‖ * ‖s.u t₀ x‖ ^ 4 * ‖s.u t x - s.u t₀ x‖ +
                ‖φ x‖ * ‖s.u t x - s.u t₀ x‖ ^ 5) := by
            calc |(φ x * ((((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x) -
                    (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x))).re|
                ≤ ‖φ x‖ * ‖(((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x) -
                    (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x)‖ := by
                  rw [← norm_mul]; exact Complex.abs_re_le_norm _
              _ ≤ ‖φ x‖ * (450 * ‖s.u t₀ x‖ ^ 4 * ‖s.u t x - s.u t₀ x‖ +
                    450 * ‖s.u t x - s.u t₀ x‖ ^ 5) :=
                  mul_le_mul_of_nonneg_left (norm_pow4_mul_sub_le (s.u t x) (s.u t₀ x)) (norm_nonneg _)
              _ = _ := by ring
          exact hstep1.trans (nl_pairing_pt_bound ‖φ x‖ ‖s.u t₀ x‖ ‖s.u t x - s.u t₀ x‖ δ0
            (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hδ0_pos (min_le_left _ _))
      _ = _ := by
          have hdom12 : Integrable (fun x : R3 =>
              (5 / 6) * δ0 ^ 6 * (‖φ x‖ ^ 6 + ‖s.u t₀ x‖ ^ 6) + (1 / 6) * δ0 ^ 6 * ‖φ x‖ ^ 6) volume :=
            hdom1.add hdom2
          rw [integral_const_mul, integral_add hdom12 hdom3, integral_add hdom1 hdom2,
            integral_const_mul, integral_const_mul, integral_const_mul, integral_add hφ6 hu06_int]
  have h1 : 450 * ((5 / 6) * δ0 ^ 6 * (P6 + I0) + (1 / 6) * δ0 ^ 6 * P6) ≤ ε / 2 := by
    calc 450 * ((5 / 6) * δ0 ^ 6 * (P6 + I0) + (1 / 6) * δ0 ^ 6 * P6)
        = 450 * ((5 / 6) * (P6 + I0) + (1 / 6) * P6) * δ0 ^ 6 := by ring
      _ ≤ A * δ0 ^ 6 := by dsimp only [A]; nlinarith [pow_nonneg hδ0_pos.le 6]
      _ ≤ A * (ε / (2 * A)) := mul_le_mul_of_nonneg_left hδ0_pow6 hA_pos.le
      _ = ε / 2 := by field_simp
  have h2 : 450 * (((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ)) *
      ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6) < ε / 3 := by
    have hsob : ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6 ≤ 4096 * 27 * ‖v t - v t₀‖ ^ 6 := by
      calc ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6
          ≤ 4096 * (3 * ‖v t - v t₀‖ ^ 2) ^ 3 := c0h1_u_diff_L6_le s hv ht ht₀
        _ = 4096 * 27 * ‖v t - v t₀‖ ^ 6 := by ring
    calc 450 * (((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ)) *
            ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6)
        ≤ Cnl * ‖v t - v t₀‖ ^ 6 := by
          have hle_c : 450 * ((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ)) * (4096 * 27) ≤ Cnl := by
            dsimp only [Cnl]; linarith
          calc 450 * (((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ)) *
                  ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6)
              ≤ 450 * (((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ)) *
                  (4096 * 27 * ‖v t - v t₀‖ ^ 6)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsob (by positivity)) (by norm_num)
            _ = (450 * ((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ)) * (4096 * 27)) *
                  ‖v t - v t₀‖ ^ 6 := by ring
            _ ≤ Cnl * ‖v t - v t₀‖ ^ 6 := mul_le_mul_of_nonneg_right hle_c (by positivity)
      _ < Cnl * (ε / (3 * Cnl)) := mul_lt_mul_of_pos_left hvd_pow6 hCnl_pos
      _ = ε / 3 := by field_simp
  linarith

/- Section 4: Weak time derivative of τ ↦ ∫ Re(φ * u(τ)) for smooth L^2 ∩ L^6 test function φ -/

lemma cutoff_pairing_hasDerivAt {l : ℝ} (hl : 0 < l) (s : NLSCritical.LocalSchwartzSolution l)
    {φ : R3 → ℂ} (hφ_cd : ContDiff ℝ ∞ φ) {R : ℝ} (hRpos : 0 < R)
    {τ : ℝ} (hτ : τ ∈ Ioo (-l) l) :
    HasDerivAt (fun σ => ∫ x : R3, ((cutoffFun R x : ℂ) * φ x * s.u σ x).re)
      ((- ∑ j : Fin 3, ∫ x : R3, (Complex.I * pdc j (fun y => (cutoffFun R y : ℂ) * φ y) x *
          pdc j (s.u τ) x).re) -
        ∫ x : R3, (Complex.I * ((cutoffFun R x : ℂ) * φ x) *
          (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re) τ := by
  have hu_cd : ContDiffOn ℝ ∞ (Function.uncurry s.u) (Icc (-l) l ×ˢ univ) := s.smooth
  have hdu_cd : ∀ j : Fin 3, ContDiffOn ℝ ∞
      (fun p : ℝ × R3 => pdc j (s.u p.1) p.2) (Icc (-l) l ×ˢ univ) := fun j =>
    contDiffOn_spatial_pdc hl hu_cd j
  have hd2u_cd : ∀ j : Fin 3, ContDiffOn ℝ ∞
      (fun p : ℝ × R3 => pdc j (pdc j (s.u p.1)) p.2) (Icc (-l) l ×ˢ univ) := fun j =>
    contDiffOn_spatial_pdc hl (hdu_cd j) j
  have hcut_φ_cd : ContDiff ℝ ∞ (fun y : R3 => (cutoffFun R y : ℂ) * φ y) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_cutoffFun R)).mul hφ_cd
  have hcut_φ_supp : HasCompactSupport (fun y : R3 => (cutoffFun R y : ℂ) * φ y) :=
    ((hasCompactSupport_cutoffFun hRpos).comp_left Complex.ofReal_zero).mul_right
  let F : ℝ → R3 → ℝ := fun σ x => ((cutoffFun R x : ℂ) * φ x * s.u σ x).re
  let F' : ℝ → R3 → ℝ := fun σ x =>
    ((cutoffFun R x : ℂ) * φ x *
      (Complex.I * (∑ j : Fin 3, pdc j (pdc j (s.u σ)) x) -
        Complex.I * (((‖s.u σ x‖ ^ 4 : ℝ) : ℂ) * s.u σ x))).re
  have hcut_c : Continuous (fun p : ℝ × R3 => (cutoffFun R p.2 : ℂ) * φ p.2) :=
    hcut_φ_cd.continuous.comp continuous_snd
  have hF_c : ContinuousOn (Function.uncurry F) (Icc (-l) l ×ˢ univ) := by
    have heq : Function.uncurry F = fun p : ℝ × R3 => ((cutoffFun R p.2 : ℂ) * φ p.2 * s.u p.1 p.2).re := by
      funext ⟨σ, x⟩; rfl
    rw [heq]
    exact Complex.continuous_re.comp_continuousOn (hcut_c.continuousOn.mul hu_cd.continuousOn)
  have hF'_c : ContinuousOn (Function.uncurry F') (Icc (-l) l ×ˢ univ) := by
    have heq : Function.uncurry F' = fun p : ℝ × R3 =>
        ((cutoffFun R p.2 : ℂ) * φ p.2 *
          (Complex.I * (∑ j : Fin 3, pdc j (pdc j (s.u p.1)) p.2) -
            Complex.I * (((‖s.u p.1 p.2‖ ^ 4 : ℝ) : ℂ) * s.u p.1 p.2))).re := by
      funext ⟨σ, x⟩; rfl
    rw [heq]
    have hlap_c : ContinuousOn (fun p : ℝ × R3 => ∑ j : Fin 3, pdc j (pdc j (s.u p.1)) p.2)
        (Icc (-l) l ×ˢ univ) :=
      continuousOn_finsetSum Finset.univ fun j _ => (hd2u_cd j).continuousOn
    have hnl_c : ContinuousOn (fun p : ℝ × R3 => (((‖s.u p.1 p.2‖ ^ 4 : ℝ) : ℂ) * s.u p.1 p.2))
        (Icc (-l) l ×ˢ univ) :=
      (Complex.continuous_ofReal.comp_continuousOn ((hu_cd.continuousOn.norm).pow 4)).mul hu_cd.continuousOn
    exact Complex.continuous_re.comp_continuousOn
      (hcut_c.continuousOn.mul ((continuousOn_const.mul hlap_c).sub (continuousOn_const.mul hnl_c)))
  have hderiv_pt : ∀ σ ∈ Ioo (-l) l, ∀ x : R3, HasDerivAt (fun r => F r x) (F' σ x) σ := by
    intro σ hσ x
    have hcd := sol_contDiffAt_open s hσ x
    have hu_t : HasDerivAt (fun r => s.u r x) (deriv (s.u · x) σ) σ := by
      have hline : HasDerivAt (fun r : ℝ => (r, x)) ((1 : ℝ), (0 : R3)) σ :=
        (hasDerivAt_id σ).prodMk (hasDerivAt_const σ x)
      exact (((hcd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt σ hline).differentiableAt).hasDerivAt
    have hpde := s.solution σ (Ioo_subset_Icc_self hσ) x
    have hdtu : deriv (s.u · x) σ =
        Complex.I * (∑ j : Fin 3, pdc j (pdc j (s.u σ)) x) -
          Complex.I * (((‖s.u σ x‖ ^ 4 : ℝ) : ℂ) * s.u σ x) := by
      have hmul : Complex.I * deriv (s.u · x) σ =
          (((‖s.u σ x‖ ^ 4 : ℝ) : ℂ) * s.u σ x) - Δ (s.u σ) x := by
        have := eq_sub_of_add_eq hpde; simpa using this
      have h1 : (-Complex.I) * (Complex.I * deriv (s.u · x) σ) =
          (-Complex.I) * ((((‖s.u σ x‖ ^ 4 : ℝ) : ℂ) * s.u σ x) - Δ (s.u σ) x) := congrArg _ hmul
      rw [← mul_assoc] at h1
      simp only [neg_mul, Complex.I_mul_I, neg_neg, one_mul] at h1
      have hu2 : ContDiff ℝ 2 (s.u σ) :=
        (sol_contDiff_space s (Ioo_subset_Icc_self hσ)).of_le (WithTop.coe_le_coe.mpr le_top)
      rw [h1, laplacian_eq_sum_pdc hu2 x]; ring
    have hd1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt σ
      (hu_t.const_mul ((cutoffFun R x : ℂ) * φ x))
    rw [hdtu] at hd1
    exact hd1
  have hfin : (volume : Measure R3) (Metric.closedBall (0 : R3) (2 * R)) ≠ ⊤ :=
    measure_closedBall_lt_top.ne
  have hd_int : HasDerivAt (fun σ => ∫ x : R3, F σ x) (∫ x : R3, F' τ x) τ :=
    hasDerivAt_integral_compact (isCompact_closedBall (0 : R3) (2 * R))
      measurableSet_closedBall hfin
      hF_c hF'_c
      (fun σ _ x hx => by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
        have hz := cutoffFun_eq_zero_of_le_norm hRpos hx.le
        exact ⟨by simp [F, hz], by simp [F', hz]⟩)
      hderiv_pt hτ
  have hint_eq : ∫ x : R3, F' τ x =
      (- ∑ j : Fin 3, ∫ x : R3, (Complex.I * pdc j (fun y => (cutoffFun R y : ℂ) * φ y) x *
          pdc j (s.u τ) x).re) -
        ∫ x : R3, (Complex.I * ((cutoffFun R x : ℂ) * φ x) *
          (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re := by
    have hu_s := sol_contDiff_space s (Ioo_subset_Icc_self hτ)
    have hterm_int : ∀ j : Fin 3, Integrable (fun x : R3 =>
        (Complex.I * ((cutoffFun R x : ℂ) * φ x) * pdc j (pdc j (s.u τ)) x).re) volume := fun j => by
      have hc : Continuous (fun x : R3 =>
          (Complex.I * ((cutoffFun R x : ℂ) * φ x) * pdc j (pdc j (s.u τ)) x).re) :=
        Complex.continuous_re.comp ((continuous_const.mul hcut_φ_cd.continuous).mul
          (contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply hu_s (e3 j)) (e3 j)).continuous)
      have hsupp : HasCompactSupport (fun x : R3 =>
          (Complex.I * ((cutoffFun R x : ℂ) * φ x) * pdc j (pdc j (s.u τ)) x).re) :=
        ((hcut_φ_supp.mul_left).mul_right).comp_left rfl
      exact hc.integrable_of_hasCompactSupport hsupp
    have hnl_int : Integrable (fun x : R3 =>
        (Complex.I * ((cutoffFun R x : ℂ) * φ x) * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re) volume := by
      have hc : Continuous (fun x : R3 =>
          (Complex.I * ((cutoffFun R x : ℂ) * φ x) * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re) :=
        Complex.continuous_re.comp ((continuous_const.mul hcut_φ_cd.continuous).mul
          ((Complex.continuous_ofReal.comp (hu_s.continuous.norm.pow 4)).mul hu_s.continuous))
      have hsupp : HasCompactSupport (fun x : R3 =>
          (Complex.I * ((cutoffFun R x : ℂ) * φ x) * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re) :=
        ((hcut_φ_supp.mul_left).mul_right).comp_left rfl
      exact hc.integrable_of_hasCompactSupport hsupp
    have hsplit : (fun x : R3 => F' τ x) = fun x =>
        (∑ j : Fin 3, (Complex.I * ((cutoffFun R x : ℂ) * φ x) * pdc j (pdc j (s.u τ)) x).re) -
        (Complex.I * ((cutoffFun R x : ℂ) * φ x) * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re := by
      ext x
      dsimp only [F']
      have hring : (cutoffFun R x : ℂ) * φ x *
          (Complex.I * (∑ j : Fin 3, pdc j (pdc j (s.u τ)) x) -
            Complex.I * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)) =
          (∑ j : Fin 3, Complex.I * ((cutoffFun R x : ℂ) * φ x) * pdc j (pdc j (s.u τ)) x) -
          Complex.I * ((cutoffFun R x : ℂ) * φ x) * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x) := by
        rw [mul_sub, ← mul_assoc, mul_comm ((cutoffFun R x : ℂ) * φ x) Complex.I, Finset.mul_sum]
        congr 1; ring
      rw [hring, Complex.sub_re, Complex.re_sum]
    rw [hsplit, integral_sub (integrable_finsetSum _ fun j _ => hterm_int j) hnl_int,
      integral_finsetSum _ fun j _ => hterm_int j]
    have hibp : ∀ j : Fin 3,
        ∫ x : R3, (Complex.I * ((cutoffFun R x : ℂ) * φ x) * pdc j (pdc j (s.u τ)) x).re =
          - ∫ x : R3, (Complex.I * pdc j (fun y => (cutoffFun R y : ℂ) * φ y) x *
              pdc j (s.u τ) x).re := fun j => by
      have hg_cd : ContDiff ℝ 1 (fun y : R3 => Complex.I * ((cutoffFun R y : ℂ) * φ y)) :=
        (contDiff_const.mul hcut_φ_cd).of_le (by simp)
      have hg_supp : HasCompactSupport (fun y : R3 => Complex.I * ((cutoffFun R y : ℂ) * φ y)) :=
        hcut_φ_supp.mul_left
      have hf_cd : ContDiff ℝ 1 (pdc j (s.u τ)) :=
        (contDiff_infty_fderiv_apply hu_s (e3 j)).of_le (by simp)
      have h1 := ibp_coord_complex_re hg_cd hg_supp hf_cd j
      have hpd_const : ∀ x : R3,
          pdc j (fun y : R3 => Complex.I * ((cutoffFun R y : ℂ) * φ y)) x =
            Complex.I * pdc j (fun y : R3 => (cutoffFun R y : ℂ) * φ y) x := fun x => by
        have hd := (hcut_φ_cd.differentiable (by simp) x).hasFDerivAt.const_mul Complex.I
        change fderiv ℝ (fun y : R3 => Complex.I * ((cutoffFun R y : ℂ) * φ y)) x (e3 j) = _
        rw [hd.fderiv]; rfl
      simpa only [hpd_const] using h1
    simp_rw [hibp, Finset.sum_neg_distrib]
  rwa [hint_eq] at hd_int

lemma cutoff_pairing_continuousOn {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {φ : R3 → ℂ} (hφ_cd : ContDiff ℝ ∞ φ) {R : ℝ} (hRpos : 0 < R) :
    ContinuousOn (fun τ =>
      (- ∑ j : Fin 3, ∫ x : R3, (Complex.I * pdc j (fun y => (cutoffFun R y : ℂ) * φ y) x *
          pdc j (s.u τ) x).re) -
        ∫ x : R3, (Complex.I * ((cutoffFun R x : ℂ) * φ x) *
          (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re) (Icc (-l) l) := by
  have hcut_φ_cd : ContDiff ℝ ∞ (fun y : R3 => (cutoffFun R y : ℂ) * φ y) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_cutoffFun R)).mul hφ_cd
  have hcut_φ_supp : HasCompactSupport (fun y : R3 => (cutoffFun R y : ℂ) * φ y) :=
    ((hasCompactSupport_cutoffFun hRpos).comp_left Complex.ofReal_zero).mul_right
  have h1 : ContinuousOn (fun τ => - ∑ j : Fin 3,
      ∫ x : R3, (Complex.I * pdc j (fun y => (cutoffFun R y : ℂ) * φ y) x *
        pdc j (s.u τ) x).re) (Icc (-l) l) := by
    refine (continuousOn_finsetSum Finset.univ fun j _ => ?_).neg
    have hψ_c : Continuous (fun x : R3 => Complex.I * pdc j (fun y => (cutoffFun R y : ℂ) * φ y) x) :=
      continuous_const.mul (contDiff_infty_fderiv_apply hcut_φ_cd (e3 j)).continuous
    have hψ_supp : HasCompactSupport (fun x : R3 =>
        Complex.I * pdc j (fun y => (cutoffFun R y : ℂ) * φ y) x) :=
      (hasCompactSupport_fderiv_apply hcut_φ_supp (e3 j)).mul_left
    have hψ2_c : Continuous (fun x : R3 => ‖Complex.I * pdc j (fun y => (cutoffFun R y : ℂ) * φ y) x‖ ^ 2) :=
      (continuous_norm.pow 2).comp hψ_c
    have hψ2_s : HasCompactSupport (fun x : R3 => ‖Complex.I * pdc j (fun y => (cutoffFun R y : ℂ) * φ y) x‖ ^ 2) :=
      hψ_supp.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
    have hψ2 : Integrable (fun x : R3 => ‖Complex.I * pdc j (fun y => (cutoffFun R y : ℂ) * φ y) x‖ ^ 2) volume :=
      hψ2_c.integrable_of_hasCompactSupport hψ2_s
    exact continuousOn_grad_pairing s hψ_c hψ2 j
  have h2 : ContinuousOn (fun τ =>
      ∫ x : R3, (Complex.I * ((cutoffFun R x : ℂ) * φ x) *
        (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re) (Icc (-l) l) := by
    have hψ_c : Continuous (fun x : R3 => Complex.I * ((cutoffFun R x : ℂ) * φ x)) :=
      continuous_const.mul hcut_φ_cd.continuous
    have hψ_supp : HasCompactSupport (fun x : R3 => Complex.I * ((cutoffFun R x : ℂ) * φ x)) :=
      hcut_φ_supp.mul_left
    have hψ6_c : Continuous (fun x : R3 => ‖Complex.I * ((cutoffFun R x : ℂ) * φ x)‖ ^ 6) :=
      (continuous_norm.pow 6).comp hψ_c
    have hψ6_s : HasCompactSupport (fun x : R3 => ‖Complex.I * ((cutoffFun R x : ℂ) * φ x)‖ ^ 6) :=
      hψ_supp.comp_left (g := fun z : ℂ => ‖z‖ ^ 6) (by simp)
    have hψ6 : Integrable (fun x : R3 => ‖Complex.I * ((cutoffFun R x : ℂ) * φ x)‖ ^ 6) volume :=
      hψ6_c.integrable_of_hasCompactSupport hψ6_s
    exact continuousOn_nl_pairing s hψ_c hψ6
  exact h1.sub h2

lemma weak_pairing_hasDerivAt {l : ℝ} (hl : 0 < l) (s : NLSCritical.LocalSchwartzSolution l)
    {φ : R3 → ℂ} (hφ_cd : ContDiff ℝ ∞ φ)
    (hφ2 : Integrable (fun x : R3 => ‖φ x‖ ^ 2) volume)
    (hφ6 : Integrable (fun x : R3 => ‖φ x‖ ^ 6) volume)
    (hdφ2 : ∀ j : Fin 3, Integrable (fun x : R3 => ‖pdc j φ x‖ ^ 2) volume)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (-l) l) :
    HasDerivAt (fun τ : ℝ => ∫ x : R3, (φ x * s.u τ x).re)
      ((- ∑ j : Fin 3, ∫ x : R3, (Complex.I * pdc j φ x * pdc j (s.u t₀) x).re) -
        ∫ x : R3, (Complex.I * φ x * (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x)).re) t₀ := by
  obtain ⟨v, hv⟩ := s.C0H1
  obtain ⟨Mχ, hMχ_pos, hMχ⟩ := cutoffFun_pd_bound
  obtain ⟨Kv, hKv⟩ := isCompact_Icc.exists_bound_of_continuousOn v.continuous.continuousOn
  set K1 : ℝ := max Kv 0
  have hK1_nn : 0 ≤ K1 := le_max_right _ _
  have hv_le : ∀ τ ∈ Icc (-l) l, ‖v τ‖ ≤ K1 := fun τ hτ => (hKv τ hτ).trans (le_max_left _ _)
  let h : ℝ → ℝ := fun τ =>
    (- ∑ j : Fin 3, ∫ x : R3, (Complex.I * pdc j φ x * pdc j (s.u τ) x).re) -
      ∫ x : R3, (Complex.I * φ x * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re
  have hh_cont : ContinuousOn h (Icc (-l) l) := by
    have h1 : ContinuousOn (fun τ => - ∑ j : Fin 3, ∫ x : R3, (Complex.I * pdc j φ x * pdc j (s.u τ) x).re)
        (Icc (-l) l) := by
      refine (continuousOn_finsetSum Finset.univ fun j _ => ?_).neg
      have hψ_c : Continuous (fun x : R3 => Complex.I * pdc j φ x) :=
        continuous_const.mul (contDiff_infty_fderiv_apply hφ_cd (e3 j)).continuous
      have hψ2 : Integrable (fun x : R3 => ‖Complex.I * pdc j φ x‖ ^ 2) volume := by
        simpa [norm_mul] using hdφ2 j
      exact continuousOn_grad_pairing s hψ_c hψ2 j
    have h2 : ContinuousOn (fun τ => ∫ x : R3, (Complex.I * φ x * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re)
        (Icc (-l) l) := by
      have hψ_c : Continuous (fun x : R3 => Complex.I * φ x) := continuous_const.mul hφ_cd.continuous
      have hψ6 : Integrable (fun x : R3 => ‖Complex.I * φ x‖ ^ 6) volume := by
        simpa [norm_mul] using hφ6
      exact continuousOn_nl_pairing s hψ_c hψ6
    exact h1.sub h2
  let gR : ℝ → ℝ → ℝ := fun R τ => ∫ x : R3, ((cutoffFun R x : ℂ) * φ x * s.u τ x).re
  let hR : ℝ → ℝ → ℝ := fun R τ =>
    (- ∑ j : Fin 3, ∫ x : R3, (Complex.I * pdc j (fun y => (cutoffFun R y : ℂ) * φ y) x *
        pdc j (s.u τ) x).re) -
      ∫ x : R3, (Complex.I * ((cutoffFun R x : ℂ) * φ x) *
        (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re
  have hgR_deriv : ∀ R : ℝ, 1 ≤ R → ∀ τ ∈ Ioo (-l) l, HasDerivAt (gR R) (hR R τ) τ := fun R hR1 _ hτ =>
    cutoff_pairing_hasDerivAt hl s hφ_cd (by linarith) hτ
  have hhR_cont : ∀ R : ℝ, 1 ≤ R → ContinuousOn (hR R) (Icc (-l) l) := fun R hR1 =>
    cutoff_pairing_continuousOn s hφ_cd (by linarith)
  -- Step 2: For any t₁ ∈ Ioo (-l) l, pass R_n = n + 1 → ∞ in gR(t₁) - gR(t₀) = ∫_{t₀}^{t₁} hR(τ) dτ
  have hint_id : ∀ t₁ ∈ Ioo (-l) l,
      (∫ x : R3, (φ x * s.u t₁ x).re) - (∫ x : R3, (φ x * s.u t₀ x).re) =
        ∫ τ in t₀..t₁, h τ := by
    intro t₁ ht₁
    let Rseq : ℕ → ℝ := fun n => (n : ℝ) + 1
    have hRpos : ∀ n : ℕ, 0 < Rseq n := fun n => by dsimp only [Rseq]; positivity
    have hRge1 : ∀ n : ℕ, 1 ≤ Rseq n := fun n => by dsimp only [Rseq]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have huIcc_sub : uIcc t₀ t₁ ⊆ Ioo (-l) l := fun τ hτ =>
      ⟨lt_of_lt_of_le (lt_min ht₀.1 ht₁.1) hτ.1, lt_of_le_of_lt hτ.2 (max_lt ht₀.2 ht₁.2)⟩
    have hftc : ∀ n : ℕ, gR (Rseq n) t₁ - gR (Rseq n) t₀ = ∫ τ in t₀..t₁, hR (Rseq n) τ := fun n => by
      symm
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ hτ => hgR_deriv (Rseq n) (hRge1 n) τ (huIcc_sub hτ))
        ((hhR_cont (Rseq n) (hRge1 n)).mono (huIcc_sub.trans Ioo_subset_Icc_self)).intervalIntegrable
    have hcut_lim : ∀ x : R3, Tendsto (fun n : ℕ => cutoffFun (Rseq n) x) atTop (𝓝 1) := fun x => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (Nat.ceil ‖x‖)] with n hn
      symm
      exact cutoffFun_eq_one_of_norm_le (hRpos n) (by
        have h1 : (Nat.ceil ‖x‖ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have h2 : ‖x‖ ≤ (Nat.ceil ‖x‖ : ℝ) := Nat.le_ceil ‖x‖
        dsimp only [Rseq]; linarith)
    have hpd_cut_lim : ∀ j : Fin 3, ∀ x : R3,
        Tendsto (fun n : ℕ => pd j (cutoffFun (Rseq n)) x) atTop (𝓝 0) := fun j x => by
      have hzero : Tendsto (fun n : ℕ => Mχ / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact squeeze_zero_norm (fun n => by
        simpa [Real.norm_eq_abs] using hMχ (Rseq n) (hRpos n) j x) hzero
    have hg_lim : ∀ t ∈ Icc (-l) l,
        Tendsto (fun n : ℕ => gR (Rseq n) t) atTop (𝓝 (∫ x : R3, (φ x * s.u t x).re)) := fun t ht => by
      obtain ⟨f, hf⟩ := s.schwartz t ht
      have hu2 : Integrable (fun x : R3 => ‖s.u t x‖ ^ 2) volume := by
        rw [hf]; exact schwartz_integrable_pow f 2 (by norm_num)
      refine tendsto_integral_of_dominated_convergence
        (fun x => (1 / 2) * ‖φ x‖ ^ 2 + (1 / 2) * ‖s.u t x‖ ^ 2)
        (fun n => (Complex.continuous_re.comp
          (((Complex.continuous_ofReal.comp (contDiff_cutoffFun (Rseq n)).continuous).mul hφ_cd.continuous).mul
            (sol_contDiff_space s ht).continuous)).aestronglyMeasurable)
        ((hφ2.const_mul _).add (hu2.const_mul _))
        (fun n => Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]
          calc |((cutoffFun (Rseq n) x : ℂ) * φ x * s.u t x).re|
              ≤ ‖(cutoffFun (Rseq n) x : ℂ) * φ x * s.u t x‖ := Complex.abs_re_le_norm _
            _ = cutoffFun (Rseq n) x * (‖φ x‖ * ‖s.u t x‖) := by
                rw [norm_mul, norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (cutoffFun_nonneg _ _), mul_assoc]
            _ ≤ 1 * (‖φ x‖ * ‖s.u t x‖) :=
                mul_le_mul_of_nonneg_right (cutoffFun_le_one _ _) (by positivity)
            _ ≤ (1 / 2) * ‖φ x‖ ^ 2 + (1 / 2) * ‖s.u t x‖ ^ 2 := by
                nlinarith [sq_nonneg (‖φ x‖ - ‖s.u t x‖)])
        (Eventually.of_forall fun x => by
          have h1 : Tendsto (fun n : ℕ => ((cutoffFun (Rseq n) x : ℂ) * φ x * s.u t x))
              atTop (𝓝 ((1 : ℂ) * φ x * s.u t x)) :=
            (((Complex.continuous_ofReal.tendsto 1).comp (hcut_lim x)).mul_const (φ x)).mul_const (s.u t x)
          have h2 : Tendsto (fun n : ℕ => ((cutoffFun (Rseq n) x : ℂ) * φ x * s.u t x).re)
              atTop (𝓝 (((1 : ℂ) * φ x * s.u t x).re)) :=
            (Complex.continuous_re.tendsto _).comp h1
          simpa only [one_mul] using h2)
    have hh_pt_lim : ∀ τ ∈ Icc (-l) l, Tendsto (fun n : ℕ => hR (Rseq n) τ) atTop (𝓝 (h τ)) := by
      intro τ hτ
      obtain ⟨f, hf⟩ := s.schwartz τ hτ
      have hdu2 : ∀ j : Fin 3, Integrable (fun x : R3 => ‖pdc j (s.u τ) x‖ ^ 2) volume := fun j => by
        have heq : pdc j (s.u τ) = schwartzPdc j f := by ext x; rw [hf]; rfl
        rw [heq]; exact schwartz_integrable_pow (schwartzPdc j f) 2 (by norm_num)
      have hu10 : Integrable (fun x : R3 => ‖s.u τ x‖ ^ 10) volume := by
        rw [hf]; exact schwartz_integrable_pow f 10 (by norm_num)
      have hgrad_lim : ∀ j : Fin 3,
          Tendsto (fun n : ℕ => ∫ x : R3, (Complex.I *
              pdc j (fun y => (cutoffFun (Rseq n) y : ℂ) * φ y) x * pdc j (s.u τ) x).re)
            atTop (𝓝 (∫ x : R3, (Complex.I * pdc j φ x * pdc j (s.u τ) x).re)) := fun j => by
        have hdom : Integrable (fun x : R3 =>
            Mχ ^ 2 * ‖φ x‖ ^ 2 + ‖pdc j φ x‖ ^ 2 + (1 / 2) * ‖pdc j (s.u τ) x‖ ^ 2) volume :=
          ((hφ2.const_mul (Mχ ^ 2)).add (hdφ2 j)).add ((hdu2 j).const_mul (1 / 2))
        refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) hdom (fun n => ?_) ?_
        · have hcut_φ_cd : ContDiff ℝ ∞ (fun y : R3 => (cutoffFun (Rseq n) y : ℂ) * φ y) :=
            (Complex.ofRealCLM.contDiff.comp (contDiff_cutoffFun (Rseq n))).mul hφ_cd
          exact (Complex.continuous_re.comp
            ((continuous_const.mul (contDiff_infty_fderiv_apply hcut_φ_cd (e3 j)).continuous).mul
              (contDiff_infty_fderiv_apply (sol_contDiff_space s hτ) (e3 j)).continuous)).aestronglyMeasurable
        · refine Eventually.of_forall fun x => ?_
          rw [pdc_ofReal_mul j ((contDiff_cutoffFun (Rseq n)).differentiable (by simp) x)
            (hφ_cd.differentiable (by simp) x), Real.norm_eq_abs]
          have hnorm_pdc : ‖(pd j (cutoffFun (Rseq n)) x : ℂ) * φ x +
              (cutoffFun (Rseq n) x : ℂ) * pdc j φ x‖ ≤ Mχ * ‖φ x‖ + ‖pdc j φ x‖ := by
            calc ‖(pd j (cutoffFun (Rseq n)) x : ℂ) * φ x + (cutoffFun (Rseq n) x : ℂ) * pdc j φ x‖
                ≤ ‖(pd j (cutoffFun (Rseq n)) x : ℂ) * φ x‖ + ‖(cutoffFun (Rseq n) x : ℂ) * pdc j φ x‖ :=
                  norm_add_le _ _
              _ = |pd j (cutoffFun (Rseq n)) x| * ‖φ x‖ + cutoffFun (Rseq n) x * ‖pdc j φ x‖ := by
                  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                    Real.norm_eq_abs, Real.norm_of_nonneg (cutoffFun_nonneg _ _)]
              _ ≤ (Mχ / Rseq n) * ‖φ x‖ + 1 * ‖pdc j φ x‖ :=
                  add_le_add (mul_le_mul_of_nonneg_right (hMχ (Rseq n) (hRpos n) j x) (norm_nonneg _))
                    (mul_le_mul_of_nonneg_right (cutoffFun_le_one _ _) (norm_nonneg _))
              _ ≤ Mχ * ‖φ x‖ + ‖pdc j φ x‖ := by
                  have hdiv : Mχ / Rseq n ≤ Mχ := div_le_self hMχ_pos.le (hRge1 n)
                  nlinarith [norm_nonneg (φ x)]
          have hle1 : |(Complex.I * ((pd j (cutoffFun (Rseq n)) x : ℂ) * φ x +
              (cutoffFun (Rseq n) x : ℂ) * pdc j φ x) * pdc j (s.u τ) x).re| ≤
              (Mχ * ‖φ x‖ + ‖pdc j φ x‖) * ‖pdc j (s.u τ) x‖ := by
            calc |(Complex.I * ((pd j (cutoffFun (Rseq n)) x : ℂ) * φ x +
                    (cutoffFun (Rseq n) x : ℂ) * pdc j φ x) * pdc j (s.u τ) x).re|
                ≤ ‖Complex.I * ((pd j (cutoffFun (Rseq n)) x : ℂ) * φ x +
                    (cutoffFun (Rseq n) x : ℂ) * pdc j φ x) * pdc j (s.u τ) x‖ :=
                  Complex.abs_re_le_norm _
              _ = ‖(pd j (cutoffFun (Rseq n)) x : ℂ) * φ x +
                    (cutoffFun (Rseq n) x : ℂ) * pdc j φ x‖ * ‖pdc j (s.u τ) x‖ := by
                  rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
              _ ≤ (Mχ * ‖φ x‖ + ‖pdc j φ x‖) * ‖pdc j (s.u τ) x‖ :=
                  mul_le_mul_of_nonneg_right hnorm_pdc (norm_nonneg _)
          have hsq : (Mχ * ‖φ x‖ + ‖pdc j φ x‖) * ‖pdc j (s.u τ) x‖ ≤
              Mχ ^ 2 * ‖φ x‖ ^ 2 + ‖pdc j φ x‖ ^ 2 + (1 / 2) * ‖pdc j (s.u τ) x‖ ^ 2 := by
            nlinarith [sq_nonneg (Mχ * ‖φ x‖ + ‖pdc j φ x‖ - ‖pdc j (s.u τ) x‖),
              sq_nonneg (Mχ * ‖φ x‖ - ‖pdc j φ x‖)]
          linarith
        · refine Eventually.of_forall fun x => ?_
          have hpt : ∀ n : ℕ, pdc j (fun y => (cutoffFun (Rseq n) y : ℂ) * φ y) x =
              (pd j (cutoffFun (Rseq n)) x : ℂ) * φ x + (cutoffFun (Rseq n) x : ℂ) * pdc j φ x := fun n =>
            pdc_ofReal_mul j ((contDiff_cutoffFun (Rseq n)).differentiable (by simp) x)
              (hφ_cd.differentiable (by simp) x)
          simp_rw [hpt]
          have h1 : Tendsto (fun n : ℕ =>
              (pd j (cutoffFun (Rseq n)) x : ℂ) * φ x + (cutoffFun (Rseq n) x : ℂ) * pdc j φ x)
              atTop (𝓝 (pdc j φ x)) := by
            have ha := ((Complex.continuous_ofReal.tendsto 0).comp (hpd_cut_lim j x)).mul_const (φ x)
            have hb := ((Complex.continuous_ofReal.tendsto 1).comp (hcut_lim x)).mul_const (pdc j φ x)
            simpa using ha.add hb
          exact (Complex.continuous_re.tendsto _).comp ((h1.const_mul Complex.I).mul_const (pdc j (s.u τ) x))
      have hnl_lim :
          Tendsto (fun n : ℕ => ∫ x : R3, (Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
              (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re)
            atTop (𝓝 (∫ x : R3, (Complex.I * φ x * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re)) := by
        refine tendsto_integral_of_dominated_convergence
          (fun x => (1 / 2) * ‖φ x‖ ^ 2 + (1 / 2) * ‖s.u τ x‖ ^ 10)
          (fun n => (Complex.continuous_re.comp
            ((continuous_const.mul ((Complex.continuous_ofReal.comp
              (contDiff_cutoffFun (Rseq n)).continuous).mul hφ_cd.continuous)).mul
              ((Complex.continuous_ofReal.comp ((sol_contDiff_space s hτ).continuous.norm.pow 4)).mul
                (sol_contDiff_space s hτ).continuous))).aestronglyMeasurable)
          ((hφ2.const_mul _).add (hu10.const_mul _))
          (fun n => Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs]
            calc |(Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                    (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re|
                ≤ ‖Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                    (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)‖ := Complex.abs_re_le_norm _
              _ = cutoffFun (Rseq n) x * (‖φ x‖ * ‖s.u τ x‖ ^ 5) := by
                  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_mul, norm_mul,
                    Complex.norm_real, Complex.norm_real,
                    Real.norm_of_nonneg (cutoffFun_nonneg _ _),
                    Real.norm_of_nonneg (by positivity : 0 ≤ ‖s.u τ x‖ ^ 4)]; ring
              _ ≤ 1 * (‖φ x‖ * ‖s.u τ x‖ ^ 5) :=
                  mul_le_mul_of_nonneg_right (cutoffFun_le_one _ _) (by positivity)
              _ ≤ (1 / 2) * ‖φ x‖ ^ 2 + (1 / 2) * ‖s.u τ x‖ ^ 10 := by
                  have h := sq_nonneg (‖φ x‖ - ‖s.u τ x‖ ^ 5)
                  have hp : (‖s.u τ x‖ ^ 5) ^ 2 = ‖s.u τ x‖ ^ 10 := by ring
                  nlinarith)
          (Eventually.of_forall fun x => by
            have h1 : Tendsto (fun n : ℕ => Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x))
                atTop (𝓝 (Complex.I * ((1 : ℂ) * φ x) * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x))) :=
              ((((Complex.continuous_ofReal.tendsto 1).comp (hcut_lim x)).mul_const (φ x)).const_mul
                Complex.I).mul_const ((((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x))
            have h2 : Tendsto (fun n : ℕ => (Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re)
                atTop (𝓝 ((Complex.I * ((1 : ℂ) * φ x) * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re)) :=
              (Complex.continuous_re.tendsto _).comp h1
            simpa only [one_mul] using h2)
      exact (tendsto_finset_sum Finset.univ fun j _ => hgrad_lim j).neg.sub hnl_lim
    -- Uniform L^1_t dominating bound on |hR (Rseq n) τ| over Icc (-l) l using C0H1 + L10_loc
    set Cφ : ℝ := (∑ j : Fin 3, (Mχ ^ 2 * (∫ x : R3, ‖φ x‖ ^ 2) + (∫ x : R3, ‖pdc j φ x‖ ^ 2) +
        (1 / 2) * K1 ^ 2)) + (1 / 2) * (∫ x : R3, ‖φ x‖ ^ 2)
    let bound : ℝ → ℝ := fun τ => Cφ + (1 / 2) * (∫ x : R3, ‖s.u τ x‖ ^ 10)
    have hbound_int : IntervalIntegrable bound volume t₀ t₁ := by
      have hsub : uIoc t₀ t₁ ⊆ Icc (-l) l :=
        uIoc_subset_uIcc.trans (huIcc_sub.trans Ioo_subset_Icc_self)
      have hL10 : IntervalIntegrable (fun τ => ∫ x : R3, ‖s.u τ x‖ ^ 10) volume t₀ t₁ := by
        rw [intervalIntegrable_iff]
        exact s.L10_loc.mono_set hsub
      exact intervalIntegrable_const.add (hL10.const_mul (1 / 2))
    have hbound_le : ∀ n : ℕ, ∀ τ ∈ Icc (-l) l, ‖hR (Rseq n) τ‖ ≤ bound τ := by
      intro n τ hτ
      obtain ⟨f, hf⟩ := s.schwartz τ hτ
      have hdu2 : ∀ j : Fin 3, Integrable (fun x : R3 => ‖pdc j (s.u τ) x‖ ^ 2) volume := fun j => by
        have heq : pdc j (s.u τ) = schwartzPdc j f := by ext x; rw [hf]; rfl
        rw [heq]; exact schwartz_integrable_pow (schwartzPdc j f) 2 (by norm_num)
      have hu10 : Integrable (fun x : R3 => ‖s.u τ x‖ ^ 10) volume := by
        rw [hf]; exact schwartz_integrable_pow f 10 (by norm_num)
      have hgrad_le : ∀ j : Fin 3,
          |∫ x : R3, (Complex.I * pdc j (fun y => (cutoffFun (Rseq n) y : ℂ) * φ y) x *
              pdc j (s.u τ) x).re| ≤
            Mχ ^ 2 * (∫ x : R3, ‖φ x‖ ^ 2) + (∫ x : R3, ‖pdc j φ x‖ ^ 2) + (1 / 2) * K1 ^ 2 := fun j => by
        have hdom_x : Integrable (fun x : R3 =>
            Mχ ^ 2 * ‖φ x‖ ^ 2 + ‖pdc j φ x‖ ^ 2 + (1 / 2) * ‖pdc j (s.u τ) x‖ ^ 2) volume :=
          ((hφ2.const_mul (Mχ ^ 2)).add (hdφ2 j)).add ((hdu2 j).const_mul (1 / 2))
        calc |∫ x : R3, (Complex.I * pdc j (fun y => (cutoffFun (Rseq n) y : ℂ) * φ y) x *
                pdc j (s.u τ) x).re|
            ≤ ∫ x : R3, |(Complex.I * pdc j (fun y => (cutoffFun (Rseq n) y : ℂ) * φ y) x *
                pdc j (s.u τ) x).re| := by
              simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (fun x : R3 => (Complex.I * pdc j (fun y => (cutoffFun (Rseq n) y : ℂ) * φ y) x *
                  pdc j (s.u τ) x).re)
          _ ≤ ∫ x : R3, (Mχ ^ 2 * ‖φ x‖ ^ 2 + ‖pdc j φ x‖ ^ 2 + (1 / 2) * ‖pdc j (s.u τ) x‖ ^ 2) := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hdom_x
                (Eventually.of_forall fun x => ?_)
              dsimp only
              rw [pdc_ofReal_mul j ((contDiff_cutoffFun (Rseq n)).differentiable (by simp) x)
                (hφ_cd.differentiable (by simp) x)]
              have hnorm_pdc : ‖(pd j (cutoffFun (Rseq n)) x : ℂ) * φ x +
                  (cutoffFun (Rseq n) x : ℂ) * pdc j φ x‖ ≤ Mχ * ‖φ x‖ + ‖pdc j φ x‖ := by
                calc ‖(pd j (cutoffFun (Rseq n)) x : ℂ) * φ x + (cutoffFun (Rseq n) x : ℂ) * pdc j φ x‖
                    ≤ ‖(pd j (cutoffFun (Rseq n)) x : ℂ) * φ x‖ + ‖(cutoffFun (Rseq n) x : ℂ) * pdc j φ x‖ :=
                      norm_add_le _ _
                  _ = |pd j (cutoffFun (Rseq n)) x| * ‖φ x‖ + cutoffFun (Rseq n) x * ‖pdc j φ x‖ := by
                      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                        Real.norm_eq_abs, Real.norm_of_nonneg (cutoffFun_nonneg _ _)]
                  _ ≤ (Mχ / Rseq n) * ‖φ x‖ + 1 * ‖pdc j φ x‖ :=
                      add_le_add (mul_le_mul_of_nonneg_right (hMχ (Rseq n) (hRpos n) j x) (norm_nonneg _))
                        (mul_le_mul_of_nonneg_right (cutoffFun_le_one _ _) (norm_nonneg _))
                  _ ≤ Mχ * ‖φ x‖ + ‖pdc j φ x‖ := by
                      have hdiv : Mχ / Rseq n ≤ Mχ := div_le_self hMχ_pos.le (hRge1 n)
                      nlinarith [norm_nonneg (φ x)]
              have hle1 : |(Complex.I * ((pd j (cutoffFun (Rseq n)) x : ℂ) * φ x +
                  (cutoffFun (Rseq n) x : ℂ) * pdc j φ x) * pdc j (s.u τ) x).re| ≤
                  (Mχ * ‖φ x‖ + ‖pdc j φ x‖) * ‖pdc j (s.u τ) x‖ := by
                calc |(Complex.I * ((pd j (cutoffFun (Rseq n)) x : ℂ) * φ x +
                        (cutoffFun (Rseq n) x : ℂ) * pdc j φ x) * pdc j (s.u τ) x).re|
                    ≤ ‖Complex.I * ((pd j (cutoffFun (Rseq n)) x : ℂ) * φ x +
                        (cutoffFun (Rseq n) x : ℂ) * pdc j φ x) * pdc j (s.u τ) x‖ :=
                      Complex.abs_re_le_norm _
                  _ = ‖(pd j (cutoffFun (Rseq n)) x : ℂ) * φ x +
                        (cutoffFun (Rseq n) x : ℂ) * pdc j φ x‖ * ‖pdc j (s.u τ) x‖ := by
                      rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
                  _ ≤ (Mχ * ‖φ x‖ + ‖pdc j φ x‖) * ‖pdc j (s.u τ) x‖ :=
                      mul_le_mul_of_nonneg_right hnorm_pdc (norm_nonneg _)
              nlinarith [sq_nonneg (Mχ * ‖φ x‖ + ‖pdc j φ x‖ - ‖pdc j (s.u τ) x‖),
                sq_nonneg (Mχ * ‖φ x‖ - ‖pdc j φ x‖)]
          _ = Mχ ^ 2 * (∫ x : R3, ‖φ x‖ ^ 2) + (∫ x : R3, ‖pdc j φ x‖ ^ 2) +
              (1 / 2) * (∫ x : R3, ‖pdc j (s.u τ) x‖ ^ 2) := by
              have hadd1 : Integrable (fun x : R3 => Mχ ^ 2 * ‖φ x‖ ^ 2 + ‖pdc j φ x‖ ^ 2) volume :=
                (hφ2.const_mul (Mχ ^ 2)).add (hdφ2 j)
              rw [integral_add hadd1 ((hdu2 j).const_mul (1 / 2)),
                integral_add (hφ2.const_mul (Mχ ^ 2)) (hdφ2 j),
                integral_const_mul, integral_const_mul]
          _ ≤ Mχ ^ 2 * (∫ x : R3, ‖φ x‖ ^ 2) + (∫ x : R3, ‖pdc j φ x‖ ^ 2) + (1 / 2) * K1 ^ 2 := by
              have h1 := c0h1_grad_L2_self_le s hv hτ j
              have h2 : ‖v τ‖ ^ 2 ≤ K1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hv_le τ hτ) 2
              linarith
      have hnl_le :
          |∫ x : R3, (Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
              (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re| ≤
            (1 / 2) * (∫ x : R3, ‖φ x‖ ^ 2) + (1 / 2) * (∫ x : R3, ‖s.u τ x‖ ^ 10) := by
        calc |∫ x : R3, (Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re|
            ≤ ∫ x : R3, |(Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re| := by
              simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (fun x : R3 => (Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                  (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re)
          _ ≤ ∫ x : R3, ((1 / 2) * ‖φ x‖ ^ 2 + (1 / 2) * ‖s.u τ x‖ ^ 10) := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
                ((hφ2.const_mul _).add (hu10.const_mul _)) (Eventually.of_forall fun x => ?_)
              calc |(Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                      (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re|
                  ≤ ‖Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                      (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)‖ := Complex.abs_re_le_norm _
                _ = cutoffFun (Rseq n) x * (‖φ x‖ * ‖s.u τ x‖ ^ 5) := by
                    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_mul, norm_mul,
                      Complex.norm_real, Complex.norm_real,
                      Real.norm_of_nonneg (cutoffFun_nonneg _ _),
                      Real.norm_of_nonneg (by positivity : 0 ≤ ‖s.u τ x‖ ^ 4)]; ring
                _ ≤ 1 * (‖φ x‖ * ‖s.u τ x‖ ^ 5) :=
                    mul_le_mul_of_nonneg_right (cutoffFun_le_one _ _) (by positivity)
                _ ≤ (1 / 2) * ‖φ x‖ ^ 2 + (1 / 2) * ‖s.u τ x‖ ^ 10 := by
                    have h := sq_nonneg (‖φ x‖ - ‖s.u τ x‖ ^ 5)
                    have hp : (‖s.u τ x‖ ^ 5) ^ 2 = ‖s.u τ x‖ ^ 10 := by ring
                    nlinarith
          _ = (1 / 2) * (∫ x : R3, ‖φ x‖ ^ 2) + (1 / 2) * (∫ x : R3, ‖s.u τ x‖ ^ 10) := by
              rw [integral_add (hφ2.const_mul _) (hu10.const_mul _),
                integral_const_mul, integral_const_mul]
      rw [Real.norm_eq_abs]
      dsimp only [hR, bound, Cφ]
      calc |(- ∑ j : Fin 3, ∫ x : R3, (Complex.I * pdc j (fun y => (cutoffFun (Rseq n) y : ℂ) * φ y) x *
                pdc j (s.u τ) x).re) -
              ∫ x : R3, (Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re|
          ≤ |∑ j : Fin 3, ∫ x : R3, (Complex.I * pdc j (fun y => (cutoffFun (Rseq n) y : ℂ) * φ y) x *
                pdc j (s.u τ) x).re| +
            |∫ x : R3, (Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re| := by
            have := abs_sub (- ∑ j : Fin 3, ∫ x : R3, (Complex.I * pdc j (fun y => (cutoffFun (Rseq n) y : ℂ) * φ y) x *
                pdc j (s.u τ) x).re)
              (∫ x : R3, (Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re)
            simpa only [abs_neg] using this
        _ ≤ (∑ j : Fin 3, |∫ x : R3, (Complex.I * pdc j (fun y => (cutoffFun (Rseq n) y : ℂ) * φ y) x *
                pdc j (s.u τ) x).re|) +
            |∫ x : R3, (Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re| :=
            add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl
        _ ≤ (∑ j : Fin 3, (Mχ ^ 2 * (∫ x : R3, ‖φ x‖ ^ 2) + (∫ x : R3, ‖pdc j φ x‖ ^ 2) +
                (1 / 2) * K1 ^ 2)) + (1 / 2) * (∫ x : R3, ‖φ x‖ ^ 2) +
              (1 / 2) * (∫ x : R3, ‖s.u τ x‖ ^ 10) := by
            have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hgrad_le j
            linarith
    have hint_lim : Tendsto (fun n : ℕ => ∫ τ in t₀..t₁, hR (Rseq n) τ) atTop
        (𝓝 (∫ τ in t₀..t₁, h τ)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
      · exact Eventually.of_forall fun n =>
          (((hhR_cont (Rseq n) (hRge1 n)).mono
            (uIoc_subset_uIcc.trans (huIcc_sub.trans Ioo_subset_Icc_self))).aestronglyMeasurable
            measurableSet_uIoc)
      · exact Eventually.of_forall fun n => Eventually.of_forall fun τ hτ =>
          hbound_le n τ (huIcc_sub (uIoc_subset_uIcc hτ) |> Ioo_subset_Icc_self)
      · exact Eventually.of_forall fun τ hτ =>
          hh_pt_lim τ (huIcc_sub (uIoc_subset_uIcc hτ) |> Ioo_subset_Icc_self)
    have hdiff_lim : Tendsto (fun n : ℕ => gR (Rseq n) t₁ - gR (Rseq n) t₀) atTop
        (𝓝 ((∫ x : R3, (φ x * s.u t₁ x).re) - (∫ x : R3, (φ x * s.u t₀ x).re))) :=
      (hg_lim t₁ (Ioo_subset_Icc_self ht₁)).sub (hg_lim t₀ (Ioo_subset_Icc_self ht₀))
    exact tendsto_nhds_unique hdiff_lim (by simpa only [hftc] using hint_lim)
  -- Step 3: Apply FTC to ∫ τ in t₀..t, h τ since h is continuous at t₀
  have hIoo_nhds : Ioo (-l) l ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds ht₀
  have hftc_deriv : HasDerivAt (fun t => ∫ τ in t₀..t, h τ) (h t₀) t₀ := by
    have hcont_at : ContinuousAt h t₀ :=
      (hh_cont t₀ (Ioo_subset_Icc_self ht₀)).continuousAt
        (Filter.mem_of_superset hIoo_nhds Ioo_subset_Icc_self)
    have hint_loc : ∀ᶠ t in 𝓝 t₀, IntervalIntegrable h volume t₀ t := by
      filter_upwards [hIoo_nhds] with t ht
      have hsub : uIcc t₀ t ⊆ Icc (-l) l := fun τ hτ =>
        ⟨(lt_of_lt_of_le (lt_min ht₀.1 ht.1) hτ.1).le, (lt_of_le_of_lt hτ.2 (max_lt ht₀.2 ht.2)).le⟩
      exact (hh_cont.mono hsub).intervalIntegrable
    exact intervalIntegral.integral_hasDerivAt_right (hint_loc.self_of_nhds)
      ((hh_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t₀ ht₀) hcont_at
  have hcongr : (fun t => ∫ x : R3, (φ x * s.u t x).re) =ᶠ[𝓝 t₀]
      fun t => (∫ τ in t₀..t, h τ) + (∫ x : R3, (φ x * s.u t₀ x).re) := by
    filter_upwards [hIoo_nhds] with t ht
    linarith [hint_id t ht]
  exact (hftc_deriv.add_const (∫ x : R3, (φ x * s.u t₀ x).re)).congr_of_eventuallyEq hcongr

/- Section 5: Convexity lower bound, Dini-derivative constancy, and final solution -/

lemma energy_convexity_tangent {l : ℝ} (hl : 0 < l) (s : NLSCritical.LocalSchwartzSolution l)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (-l) l) :
    ∃ g : ℝ → ℝ, HasDerivAt g 0 t₀ ∧
      ∀ t₁ ∈ Icc (-l) l, g t₁ - g t₀ ≤ NLSCritical.energy (s.u t₁) - NLSCritical.energy (s.u t₀) := by
  obtain ⟨f₀, hf₀⟩ := s.schwartz t₀ (Ioo_subset_Icc_self ht₀)
  have hu0_cd : ContDiff ℝ ∞ (s.u t₀) := sol_contDiff_space s (Ioo_subset_Icc_self ht₀)
  -- Define test function ψ(x) = |u(t₀,x)|^4 ū(t₀,x) - Δū(t₀,x)
  let ψ : R3 → ℂ := fun x =>
    (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ x)) -
      starRingEnd ℂ (∑ j : Fin 3, pdc j (pdc j (s.u t₀)) x)
  have hψ_cd : ContDiff ℝ ∞ ψ := by
    have hrho2 : ContDiff ℝ ∞ (fun x : R3 => ‖s.u t₀ x‖ ^ 4) := by
      have h1 : ContDiff ℝ ∞ (fun x : R3 => (s.u t₀ x).re ^ 2 + (s.u t₀ x).im ^ 2) :=
        ((Complex.reCLM.contDiff.comp hu0_cd).pow 2).add ((Complex.imCLM.contDiff.comp hu0_cd).pow 2)
      have heq : (fun x : R3 => ‖s.u t₀ x‖ ^ 4) =
          fun x => ((s.u t₀ x).re ^ 2 + (s.u t₀ x).im ^ 2) ^ 2 := by
        ext x
        have hns : ‖s.u t₀ x‖ ^ 2 = (s.u t₀ x).re ^ 2 + (s.u t₀ x).im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        calc ‖s.u t₀ x‖ ^ 4 = (‖s.u t₀ x‖ ^ 2) ^ 2 := by ring
          _ = _ := by rw [hns]
      rw [heq]; exact h1.pow 2
    have hnl : ContDiff ℝ ∞ (fun x : R3 => ((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ x)) :=
      (Complex.ofRealCLM.contDiff.comp hrho2).mul (Complex.conjCLE.contDiff.comp hu0_cd)
    have hlap : ContDiff ℝ ∞ (fun x : R3 => starRingEnd ℂ (∑ j : Fin 3, pdc j (pdc j (s.u t₀)) x)) :=
      Complex.conjCLE.contDiff.comp (ContDiff.sum fun j _ =>
        contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply hu0_cd (e3 j)) (e3 j))
    exact hnl.sub hlap
  -- Schwartz integrability of ψ and pdc k ψ
  have hf0_d2 : ∀ j : Fin 3, pdc j (pdc j (s.u t₀)) = schwartzPdc j (schwartzPdc j f₀) := fun j => by
    ext x
    have h1 : pdc j (s.u t₀) = schwartzPdc j f₀ := by ext y; rw [hf₀]; rfl
    change pdc j (pdc j (s.u t₀)) x = pdc j (schwartzPdc j f₀) x
    rw [h1]
  have hf0_d3 : ∀ j k : Fin 3,
      pdc k (pdc j (pdc j (s.u t₀))) = schwartzPdc k (schwartzPdc j (schwartzPdc j f₀)) := fun j k => by
    ext x; change pdc k (pdc j (pdc j (s.u t₀))) x = pdc k (schwartzPdc j (schwartzPdc j f₀)) x
    rw [hf0_d2 j]
  have hψ_pow_int : ∀ m : ℕ, 1 ≤ m → Integrable (fun x : R3 => ‖ψ x‖ ^ m) volume := fun m hm => by
    have hnl_int : Integrable (fun x : R3 => ‖s.u t₀ x‖ ^ (5 * m)) volume := by
      rw [hf₀]; exact schwartz_integrable_pow f₀ (5 * m) (by omega)
    have hd2_int : ∀ j : Fin 3, Integrable (fun x : R3 => ‖pdc j (pdc j (s.u t₀)) x‖ ^ m) volume := fun j => by
      rw [hf0_d2 j]; exact schwartz_integrable_pow (schwartzPdc j (schwartzPdc j f₀)) m hm
    have hdom : Integrable (fun x : R3 =>
        (4 : ℝ) ^ m * (‖s.u t₀ x‖ ^ (5 * m) + ∑ j : Fin 3, ‖pdc j (pdc j (s.u t₀)) x‖ ^ m)) volume :=
      (hnl_int.add (integrable_finsetSum _ fun j _ => hd2_int j)).const_mul ((4 : ℝ) ^ m)
    refine hdom.mono' (hψ_cd.continuous.norm.pow m).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) m)]
    have hle1 : ‖ψ x‖ ≤ ‖s.u t₀ x‖ ^ 5 + ∑ j : Fin 3, ‖pdc j (pdc j (s.u t₀)) x‖ := by
      dsimp only [ψ]
      calc ‖(((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ x)) -
              starRingEnd ℂ (∑ j : Fin 3, pdc j (pdc j (s.u t₀)) x)‖
          ≤ ‖(((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ x))‖ +
            ‖starRingEnd ℂ (∑ j : Fin 3, pdc j (pdc j (s.u t₀)) x)‖ := norm_sub_le _ _
        _ = ‖s.u t₀ x‖ ^ 5 + ‖∑ j : Fin 3, pdc j (pdc j (s.u t₀)) x‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
              Complex.norm_conj, Complex.norm_conj]; ring
        _ ≤ ‖s.u t₀ x‖ ^ 5 + ∑ j : Fin 3, ‖pdc j (pdc j (s.u t₀)) x‖ :=
            add_le_add le_rfl (norm_sum_le _ _)
    have hmax : ∃ a ∈ ({‖s.u t₀ x‖ ^ 5, ‖pdc 0 (pdc 0 (s.u t₀)) x‖,
        ‖pdc 1 (pdc 1 (s.u t₀)) x‖, ‖pdc 2 (pdc 2 (s.u t₀)) x‖} : Finset ℝ),
        ‖ψ x‖ ≤ 4 * a := by
      set s4 : Finset ℝ := {‖s.u t₀ x‖ ^ 5, ‖pdc 0 (pdc 0 (s.u t₀)) x‖,
        ‖pdc 1 (pdc 1 (s.u t₀)) x‖, ‖pdc 2 (pdc 2 (s.u t₀)) x‖}
      have hne : s4.Nonempty := by simp [s4]
      obtain ⟨a, ha_mem, ha_max⟩ := s4.exists_max_image id hne
      refine ⟨a, ha_mem, ?_⟩
      have h0 : ‖s.u t₀ x‖ ^ 5 ≤ a := ha_max _ (by simp [s4])
      have h1 : ‖pdc 0 (pdc 0 (s.u t₀)) x‖ ≤ a := ha_max _ (by simp [s4])
      have h2 : ‖pdc 1 (pdc 1 (s.u t₀)) x‖ ≤ a := ha_max _ (by simp [s4])
      have h3 : ‖pdc 2 (pdc 2 (s.u t₀)) x‖ ≤ a := ha_max _ (by simp [s4])
      have hsum3 : ∑ j : Fin 3, ‖pdc j (pdc j (s.u t₀)) x‖ =
          ‖pdc 0 (pdc 0 (s.u t₀)) x‖ + ‖pdc 1 (pdc 1 (s.u t₀)) x‖ + ‖pdc 2 (pdc 2 (s.u t₀)) x‖ := by
        simp [Fin.sum_univ_three]
      linarith
    obtain ⟨a, ha_mem, hle4a⟩ := hmax
    have ha_nn : 0 ≤ a := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
      rcases ha_mem with rfl | rfl | rfl | rfl <;> positivity
    have ham_le : a ^ m ≤ ‖s.u t₀ x‖ ^ (5 * m) + ∑ j : Fin 3, ‖pdc j (pdc j (s.u t₀)) x‖ ^ m := by
      have hsum3 : ∑ j : Fin 3, ‖pdc j (pdc j (s.u t₀)) x‖ ^ m =
          ‖pdc 0 (pdc 0 (s.u t₀)) x‖ ^ m + ‖pdc 1 (pdc 1 (s.u t₀)) x‖ ^ m +
          ‖pdc 2 (pdc 2 (s.u t₀)) x‖ ^ m := by simp [Fin.sum_univ_three]
      rw [hsum3]
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
      rcases ha_mem with rfl | rfl | rfl | rfl
      · rw [← pow_mul]; linarith [pow_nonneg (norm_nonneg (pdc 0 (pdc 0 (s.u t₀)) x)) m,
          pow_nonneg (norm_nonneg (pdc 1 (pdc 1 (s.u t₀)) x)) m,
          pow_nonneg (norm_nonneg (pdc 2 (pdc 2 (s.u t₀)) x)) m]
      · linarith [pow_nonneg (norm_nonneg (s.u t₀ x)) (5 * m),
          pow_nonneg (norm_nonneg (pdc 1 (pdc 1 (s.u t₀)) x)) m,
          pow_nonneg (norm_nonneg (pdc 2 (pdc 2 (s.u t₀)) x)) m]
      · linarith [pow_nonneg (norm_nonneg (s.u t₀ x)) (5 * m),
          pow_nonneg (norm_nonneg (pdc 0 (pdc 0 (s.u t₀)) x)) m,
          pow_nonneg (norm_nonneg (pdc 2 (pdc 2 (s.u t₀)) x)) m]
      · linarith [pow_nonneg (norm_nonneg (s.u t₀ x)) (5 * m),
          pow_nonneg (norm_nonneg (pdc 0 (pdc 0 (s.u t₀)) x)) m,
          pow_nonneg (norm_nonneg (pdc 1 (pdc 1 (s.u t₀)) x)) m]
    calc ‖ψ x‖ ^ m ≤ (4 * a) ^ m := pow_le_pow_left₀ (norm_nonneg _) hle4a m
      _ = 4 ^ m * a ^ m := mul_pow 4 a m
      _ ≤ 4 ^ m * (‖s.u t₀ x‖ ^ (5 * m) + ∑ j : Fin 3, ‖pdc j (pdc j (s.u t₀)) x‖ ^ m) :=
          mul_le_mul_of_nonneg_left ham_le (by positivity)
  have hdψ2 : ∀ k : Fin 3, Integrable (fun x : R3 => ‖pdc k ψ x‖ ^ 2) volume := fun k => by
    -- Compute pdc k ψ explicitly
    have hpd_nl : ∀ x : R3,
        pdc k (fun y : R3 => ((‖s.u t₀ y‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ y)) x =
          ((4 * ‖s.u t₀ x‖ ^ 2 * (starRingEnd ℂ (s.u t₀ x) * pdc k (s.u t₀) x).re : ℝ) : ℂ) *
            starRingEnd ℂ (s.u t₀ x) +
          ((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (pdc k (s.u t₀) x) := fun x => by
      have hu_d := (hu0_cd.differentiable (by simp) x).hasFDerivAt
      have hre := Complex.reCLM.hasFDerivAt.comp x hu_d
      have him := Complex.imCLM.hasFDerivAt.comp x hu_d
      have hrho_d : HasFDerivAt (fun y : R3 => ‖s.u t₀ y‖ ^ 2)
          ((2 * (s.u t₀ x).re) • (Complex.reCLM.comp (fderiv ℝ (s.u t₀) x)) +
           (2 * (s.u t₀ x).im) • (Complex.imCLM.comp (fderiv ℝ (s.u t₀) x))) x := by
        have h1 : HasFDerivAt (fun y : R3 => (s.u t₀ y).re ^ 2 + (s.u t₀ y).im ^ 2)
            ((2 • (s.u t₀ x).re ^ (2 - 1)) • (Complex.reCLM.comp (fderiv ℝ (s.u t₀) x)) +
             (2 • (s.u t₀ x).im ^ (2 - 1)) • (Complex.imCLM.comp (fderiv ℝ (s.u t₀) x))) x :=
          (hre.pow 2).add (him.pow 2)
        have hfun : (fun y : R3 => ‖s.u t₀ y‖ ^ 2) = fun y => (s.u t₀ y).re ^ 2 + (s.u t₀ y).im ^ 2 := by
          ext y; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [hfun]
        convert h1 using 1
        ext v; simp [two_smul]; ring
      have hrho2_d : HasFDerivAt (fun y : R3 => ‖s.u t₀ y‖ ^ 4)
          ((2 * ‖s.u t₀ x‖ ^ 2) •
            ((2 * (s.u t₀ x).re) • (Complex.reCLM.comp (fderiv ℝ (s.u t₀) x)) +
             (2 * (s.u t₀ x).im) • (Complex.imCLM.comp (fderiv ℝ (s.u t₀) x)))) x := by
        have h1 : HasFDerivAt (fun y : R3 => (‖s.u t₀ y‖ ^ 2) ^ 2)
            ((2 • (‖s.u t₀ x‖ ^ 2) ^ (2 - 1)) •
              ((2 * (s.u t₀ x).re) • (Complex.reCLM.comp (fderiv ℝ (s.u t₀) x)) +
               (2 * (s.u t₀ x).im) • (Complex.imCLM.comp (fderiv ℝ (s.u t₀) x)))) x :=
          hrho_d.pow 2
        have hfun : (fun y : R3 => ‖s.u t₀ y‖ ^ 4) = fun y => (‖s.u t₀ y‖ ^ 2) ^ 2 := by
          ext y; ring
        rw [hfun]
        convert h1 using 1
        ext v; simp [two_smul]; ring
      have hconj_d : HasFDerivAt (fun y : R3 => starRingEnd ℂ (s.u t₀ y))
          (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (s.u t₀) x)) x :=
        Complex.conjCLE.hasFDerivAt.comp x hu_d
      have hprod : HasFDerivAt (fun y : R3 => ((‖s.u t₀ y‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ y))
          (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) • (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (s.u t₀) x)) +
           starRingEnd ℂ (s.u t₀ x) • (Complex.ofRealCLM.comp
             ((2 * ‖s.u t₀ x‖ ^ 2) •
               ((2 * (s.u t₀ x).re) • (Complex.reCLM.comp (fderiv ℝ (s.u t₀) x)) +
                (2 * (s.u t₀ x).im) • (Complex.imCLM.comp (fderiv ℝ (s.u t₀) x)))))) x :=
        (Complex.ofRealCLM.hasFDerivAt.comp x hrho2_d).mul hconj_d
      change fderiv ℝ _ x (e3 k) = _
      rw [hprod.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        Complex.reCLM_apply, Complex.imCLM_apply, ContinuousLinearMap.coe_coe,
        Complex.conjCLE_apply, smul_eq_mul]
      have hre_eq : (2 * ‖s.u t₀ x‖ ^ 2) *
          (2 * (s.u t₀ x).re * (pdc k (s.u t₀) x).re + 2 * (s.u t₀ x).im * (pdc k (s.u t₀) x).im) =
          4 * ‖s.u t₀ x‖ ^ 2 * (starRingEnd ℂ (s.u t₀ x) * pdc k (s.u t₀) x).re := by
        simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      change ((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (pdc k (s.u t₀) x) +
        starRingEnd ℂ (s.u t₀ x) * (((2 * ‖s.u t₀ x‖ ^ 2) *
          (2 * (s.u t₀ x).re * (pdc k (s.u t₀) x).re + 2 * (s.u t₀ x).im * (pdc k (s.u t₀) x).im) : ℝ) : ℂ) = _
      rw [hre_eq]; ring
    have hpd_lap : ∀ x : R3,
        pdc k (fun y : R3 => starRingEnd ℂ (∑ j : Fin 3, pdc j (pdc j (s.u t₀)) y)) x =
          starRingEnd ℂ (∑ j : Fin 3, pdc k (pdc j (pdc j (s.u t₀))) x) := fun x => by
      have hsum_d : HasFDerivAt (fun y : R3 => ∑ j : Fin 3, pdc j (pdc j (s.u t₀)) y)
          (∑ j : Fin 3, fderiv ℝ (pdc j (pdc j (s.u t₀))) x) x :=
        HasFDerivAt.fun_sum fun j _ =>
          ((contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply hu0_cd (e3 j)) (e3 j)).differentiable
            (by simp) x).hasFDerivAt
      have hconj : HasFDerivAt (fun y : R3 => starRingEnd ℂ (∑ j : Fin 3, pdc j (pdc j (s.u t₀)) y))
          (Complex.conjCLE.toContinuousLinearMap.comp (∑ j : Fin 3, fderiv ℝ (pdc j (pdc j (s.u t₀))) x)) x :=
        Complex.conjCLE.hasFDerivAt.comp x hsum_d
      change fderiv ℝ _ x (e3 k) = _
      rw [hconj.fderiv]
      simp only [ContinuousLinearMap.comp_apply, sum_apply, ContinuousLinearMap.coe_coe,
        Complex.conjCLE_apply]
      rfl
    have hpd_ψ : ∀ x : R3, ‖pdc k ψ x‖ ≤
        5 * ‖s.u t₀ x‖ ^ 4 * ‖pdc k (s.u t₀) x‖ + ∑ j : Fin 3, ‖pdc k (pdc j (pdc j (s.u t₀))) x‖ := fun x => by
      have h1 : DifferentiableAt ℝ (fun y : R3 => ((‖s.u t₀ y‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ y)) x := by
        have hrho2 : ContDiff ℝ ∞ (fun y : R3 => ‖s.u t₀ y‖ ^ 4) := by
          have hc : ContDiff ℝ ∞ (fun y : R3 => (s.u t₀ y).re ^ 2 + (s.u t₀ y).im ^ 2) :=
            ((Complex.reCLM.contDiff.comp hu0_cd).pow 2).add ((Complex.imCLM.contDiff.comp hu0_cd).pow 2)
          have heq : (fun y : R3 => ‖s.u t₀ y‖ ^ 4) =
              fun y => ((s.u t₀ y).re ^ 2 + (s.u t₀ y).im ^ 2) ^ 2 := by
            ext y
            have hns : ‖s.u t₀ y‖ ^ 2 = (s.u t₀ y).re ^ 2 + (s.u t₀ y).im ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
            calc ‖s.u t₀ y‖ ^ 4 = (‖s.u t₀ y‖ ^ 2) ^ 2 := by ring
              _ = _ := by rw [hns]
          rw [heq]; exact hc.pow 2
        exact ((Complex.ofRealCLM.contDiff.comp hrho2).mul
          (Complex.conjCLE.contDiff.comp hu0_cd)).differentiable (by simp) x
      have h2 : DifferentiableAt ℝ (fun y : R3 => starRingEnd ℂ (∑ j : Fin 3, pdc j (pdc j (s.u t₀)) y)) x :=
        (Complex.conjCLE.contDiff.comp (ContDiff.sum fun j _ =>
          contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply hu0_cd (e3 j)) (e3 j))).differentiable
          (by simp) x
      have hsub : pdc k ψ x =
          pdc k (fun y : R3 => ((‖s.u t₀ y‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ y)) x -
          pdc k (fun y : R3 => starRingEnd ℂ (∑ j : Fin 3, pdc j (pdc j (s.u t₀)) y)) x := by
        change fderiv ℝ (fun y : R3 => ((‖s.u t₀ y‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ y) -
          starRingEnd ℂ (∑ j : Fin 3, pdc j (pdc j (s.u t₀)) y)) x (e3 k) = _
        rw [fderiv_fun_sub h1 h2]; rfl
      rw [hsub, hpd_nl x, hpd_lap x]
      calc ‖((4 * ‖s.u t₀ x‖ ^ 2 * (starRingEnd ℂ (s.u t₀ x) * pdc k (s.u t₀) x).re : ℝ) : ℂ) *
              starRingEnd ℂ (s.u t₀ x) +
            ((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (pdc k (s.u t₀) x) -
            starRingEnd ℂ (∑ j : Fin 3, pdc k (pdc j (pdc j (s.u t₀))) x)‖
          ≤ ‖((4 * ‖s.u t₀ x‖ ^ 2 * (starRingEnd ℂ (s.u t₀ x) * pdc k (s.u t₀) x).re : ℝ) : ℂ) *
              starRingEnd ℂ (s.u t₀ x)‖ +
            ‖((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (pdc k (s.u t₀) x)‖ +
            ‖starRingEnd ℂ (∑ j : Fin 3, pdc k (pdc j (pdc j (s.u t₀))) x)‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ 4 * ‖s.u t₀ x‖ ^ 4 * ‖pdc k (s.u t₀) x‖ + ‖s.u t₀ x‖ ^ 4 * ‖pdc k (s.u t₀) x‖ +
            ∑ j : Fin 3, ‖pdc k (pdc j (pdc j (s.u t₀))) x‖ := by
            have ha : ‖((4 * ‖s.u t₀ x‖ ^ 2 * (starRingEnd ℂ (s.u t₀ x) * pdc k (s.u t₀) x).re : ℝ) : ℂ) *
                starRingEnd ℂ (s.u t₀ x)‖ ≤ 4 * ‖s.u t₀ x‖ ^ 4 * ‖pdc k (s.u t₀) x‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
                abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * ‖s.u t₀ x‖ ^ 2)]
              have hre : |(starRingEnd ℂ (s.u t₀ x) * pdc k (s.u t₀) x).re| ≤
                  ‖s.u t₀ x‖ * ‖pdc k (s.u t₀) x‖ := by
                calc |(starRingEnd ℂ (s.u t₀ x) * pdc k (s.u t₀) x).re|
                    ≤ ‖starRingEnd ℂ (s.u t₀ x) * pdc k (s.u t₀) x‖ := Complex.abs_re_le_norm _
                  _ = ‖s.u t₀ x‖ * ‖pdc k (s.u t₀) x‖ := by rw [norm_mul, Complex.norm_conj]
              calc 4 * ‖s.u t₀ x‖ ^ 2 * |(starRingEnd ℂ (s.u t₀ x) * pdc k (s.u t₀) x).re| * ‖s.u t₀ x‖
                  ≤ 4 * ‖s.u t₀ x‖ ^ 2 * (‖s.u t₀ x‖ * ‖pdc k (s.u t₀) x‖) * ‖s.u t₀ x‖ :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hre (by positivity)) (norm_nonneg _)
                _ = 4 * ‖s.u t₀ x‖ ^ 4 * ‖pdc k (s.u t₀) x‖ := by ring
            have hb : ‖((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (pdc k (s.u t₀) x)‖ =
                ‖s.u t₀ x‖ ^ 4 * ‖pdc k (s.u t₀) x‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_conj]
            have hc : ‖starRingEnd ℂ (∑ j : Fin 3, pdc k (pdc j (pdc j (s.u t₀))) x)‖ ≤
                ∑ j : Fin 3, ‖pdc k (pdc j (pdc j (s.u t₀))) x‖ := by
              rw [Complex.norm_conj]; exact norm_sum_le _ _
            linarith
        _ = 5 * ‖s.u t₀ x‖ ^ 4 * ‖pdc k (s.u t₀) x‖ + ∑ j : Fin 3, ‖pdc k (pdc j (pdc j (s.u t₀))) x‖ := by
            ring
    obtain ⟨Cf, hCf⟩ := f₀.decay' 0 0
    have hf0_le : ∀ x : R3, ‖s.u t₀ x‖ ≤ Cf := fun x => by
      rw [hf₀]; change ‖f₀.toFun x‖ ≤ Cf; simpa using hCf x
    have hCf_nn : 0 ≤ Cf := (norm_nonneg (s.u t₀ 0)).trans (hf0_le 0)
    have hdk_int : Integrable (fun x : R3 => ‖pdc k (s.u t₀) x‖ ^ 2) volume := by
      have heq : pdc k (s.u t₀) = schwartzPdc k f₀ := by ext x; rw [hf₀]; rfl
      rw [heq]; exact schwartz_integrable_pow (schwartzPdc k f₀) 2 (by norm_num)
    have hd3_int : ∀ j : Fin 3, Integrable (fun x : R3 => ‖pdc k (pdc j (pdc j (s.u t₀))) x‖ ^ 2) volume := fun j => by
      rw [hf0_d3 j k]; exact schwartz_integrable_pow (schwartzPdc k (schwartzPdc j (schwartzPdc j f₀))) 2 (by norm_num)
    have hdom : Integrable (fun x : R3 =>
        4 * (25 * Cf ^ 8 * ‖pdc k (s.u t₀) x‖ ^ 2 +
          ∑ j : Fin 3, ‖pdc k (pdc j (pdc j (s.u t₀))) x‖ ^ 2)) volume :=
      ((hdk_int.const_mul (25 * Cf ^ 8)).add (integrable_finsetSum _ fun j _ => hd3_int j)).const_mul 4
    refine hdom.mono' ((contDiff_infty_fderiv_apply hψ_cd (e3 k)).continuous.norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := hpd_ψ x
    have h2 : 5 * ‖s.u t₀ x‖ ^ 4 * ‖pdc k (s.u t₀) x‖ ≤ 5 * Cf ^ 4 * ‖pdc k (s.u t₀) x‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hf0_le x) 4) (by norm_num))
        (norm_nonneg _)
    set a0 := 5 * Cf ^ 4 * ‖pdc k (s.u t₀) x‖
    set a1 := ‖pdc k (pdc 0 (pdc 0 (s.u t₀))) x‖
    set a2 := ‖pdc k (pdc 1 (pdc 1 (s.u t₀))) x‖
    set a3 := ‖pdc k (pdc 2 (pdc 2 (s.u t₀))) x‖
    have hsum3 : ∑ j : Fin 3, ‖pdc k (pdc j (pdc j (s.u t₀))) x‖ = a1 + a2 + a3 := by
      simp [Fin.sum_univ_three, a1, a2, a3]
    have hsum3sq : ∑ j : Fin 3, ‖pdc k (pdc j (pdc j (s.u t₀))) x‖ ^ 2 = a1 ^ 2 + a2 ^ 2 + a3 ^ 2 := by
      simp [Fin.sum_univ_three, a1, a2, a3]
    have hle4 : ‖pdc k ψ x‖ ≤ a0 + a1 + a2 + a3 := by rw [hsum3] at h1; linarith
    have hsq4 : (a0 + a1 + a2 + a3) ^ 2 ≤ 4 * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) := by
      nlinarith [sq_nonneg (a0 - a1), sq_nonneg (a0 - a2), sq_nonneg (a0 - a3),
        sq_nonneg (a1 - a2), sq_nonneg (a1 - a3), sq_nonneg (a2 - a3)]
    have ha0sq : a0 ^ 2 = 25 * Cf ^ 8 * ‖pdc k (s.u t₀) x‖ ^ 2 := by dsimp only [a0]; ring
    rw [hsum3sq]
    calc ‖pdc k ψ x‖ ^ 2 ≤ (a0 + a1 + a2 + a3) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle4 2
      _ ≤ 4 * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) := hsq4
      _ = 4 * (25 * Cf ^ 8 * ‖pdc k (s.u t₀) x‖ ^ 2 + (a1 ^ 2 + a2 ^ 2 + a3 ^ 2)) := by rw [ha0sq]; ring
  -- Now set g(τ) = ∫ Re(ψ * u(τ))
  refine ⟨fun τ => ∫ x : R3, (ψ x * s.u τ x).re, ?_, ?_⟩
  · -- Prove HasDerivAt g 0 t₀ using weak_pairing_hasDerivAt + 1st-order IBP at t₀
    have hd := weak_pairing_hasDerivAt hl s hψ_cd (hψ_pow_int 2 (by norm_num))
      (hψ_pow_int 6 (by norm_num)) hdψ2 ht₀
    have hzero : (- ∑ j : Fin 3, ∫ x : R3, (Complex.I * pdc j ψ x * pdc j (s.u t₀) x).re) -
        ∫ x : R3, (Complex.I * ψ x * (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x)).re = 0 := by
      have hibp : ∀ j : Fin 3,
          - ∫ x : R3, (Complex.I * pdc j ψ x * pdc j (s.u t₀) x).re =
            ∫ x : R3, (Complex.I * ψ x * pdc j (pdc j (s.u t₀)) x).re := fun j => by
        have hψ2 := hψ_pow_int 2 (by norm_num)
        have hdu2 : Integrable (fun x : R3 => ‖pdc j (s.u t₀) x‖ ^ 2) volume := by
          have heq : pdc j (s.u t₀) = schwartzPdc j f₀ := by ext x; rw [hf₀]; rfl
          rw [heq]; exact schwartz_integrable_pow (schwartzPdc j f₀) 2 (by norm_num)
        have hd2u2 : Integrable (fun x : R3 => ‖pdc j (pdc j (s.u t₀)) x‖ ^ 2) volume := by
          rw [hf0_d2 j]; exact schwartz_integrable_pow (schwartzPdc j (schwartzPdc j f₀)) 2 (by norm_num)
        have hpdI : ∀ x : R3, pdc j (fun y => Complex.I * ψ y) x = Complex.I * pdc j ψ x := fun x => by
          have h := (hψ_cd.differentiable (by simp) x).hasFDerivAt.const_mul Complex.I
          change fderiv ℝ (fun y => Complex.I * ψ y) x (e3 j) = _
          rw [h.fderiv]; rfl
        have hmul_int : ∀ (a b : R3 → ℂ), Continuous a → Continuous b →
            Integrable (fun x : R3 => ‖a x‖ ^ 2) volume →
            Integrable (fun x : R3 => ‖b x‖ ^ 2) volume →
            Integrable (fun x : R3 => ‖a x‖ * ‖b x‖) volume := fun a b ha hb ha2 hb2 =>
          ((ha2.const_mul (1 / 2)).add (hb2.const_mul (1 / 2))).mono'
            (ha.norm.aestronglyMeasurable.mul hb.norm.aestronglyMeasurable)
            (Eventually.of_forall fun x => by
              rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
              dsimp only [Pi.add_apply]
              nlinarith [sq_nonneg (‖a x‖ - ‖b x‖)])
        have hIψ_c : Continuous (fun x => Complex.I * ψ x) := continuous_const.mul hψ_cd.continuous
        have hIψ2 : Integrable (fun x : R3 => ‖Complex.I * ψ x‖ ^ 2) volume := by simpa [norm_mul] using hψ2
        have hIdψ_c : Continuous (fun x => pdc j (fun y => Complex.I * ψ y) x) := by
          simp_rw [hpdI]; exact continuous_const.mul (contDiff_infty_fderiv_apply hψ_cd (e3 j)).continuous
        have hIdψ2 : Integrable (fun x : R3 => ‖pdc j (fun y => Complex.I * ψ y) x‖ ^ 2) volume := by
          simp_rw [hpdI]; simpa [norm_mul] using hdψ2 j
        have h1 := ibp_decay_complex_re
          ((contDiff_const.mul hψ_cd).of_le (by simp))
          ((contDiff_infty_fderiv_apply hu0_cd (e3 j)).of_le (by simp)) j
          (hmul_int _ _ hIψ_c (contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply hu0_cd (e3 j)) (e3 j)).continuous hIψ2 hd2u2)
          (hmul_int _ _ hIdψ_c (contDiff_infty_fderiv_apply hu0_cd (e3 j)).continuous hIdψ2 hdu2)
          (hmul_int _ _ hIψ_c (contDiff_infty_fderiv_apply hu0_cd (e3 j)).continuous hIψ2 hdu2)
        simp_rw [hpdI] at h1
        exact h1.symm
      rw [← Finset.sum_neg_distrib]
      simp_rw [hibp]
      have hterm_int : ∀ j : Fin 3,
          Integrable (fun x : R3 => (Complex.I * ψ x * pdc j (pdc j (s.u t₀)) x).re) volume := fun j => by
        have hψ2 := hψ_pow_int 2 (by norm_num)
        have hd2u2 : Integrable (fun x : R3 => ‖pdc j (pdc j (s.u t₀)) x‖ ^ 2) volume := by
          rw [hf0_d2 j]; exact schwartz_integrable_pow (schwartzPdc j (schwartzPdc j f₀)) 2 (by norm_num)
        have hc : Continuous (fun x : R3 => (Complex.I * ψ x * pdc j (pdc j (s.u t₀)) x).re) :=
          Complex.continuous_re.comp ((continuous_const.mul hψ_cd.continuous).mul
            (contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply hu0_cd (e3 j)) (e3 j)).continuous)
        exact ((hψ2.const_mul (1 / 2)).add (hd2u2.const_mul (1 / 2))).mono' hc.aestronglyMeasurable
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs]
            calc |(Complex.I * ψ x * pdc j (pdc j (s.u t₀)) x).re|
                ≤ ‖Complex.I * ψ x * pdc j (pdc j (s.u t₀)) x‖ := Complex.abs_re_le_norm _
              _ = ‖ψ x‖ * ‖pdc j (pdc j (s.u t₀)) x‖ := by rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
              _ ≤ (1 / 2) * ‖ψ x‖ ^ 2 + (1 / 2) * ‖pdc j (pdc j (s.u t₀)) x‖ ^ 2 := by
                  nlinarith [sq_nonneg (‖ψ x‖ - ‖pdc j (pdc j (s.u t₀)) x‖)])
      have hnl_int : Integrable (fun x : R3 =>
          (Complex.I * ψ x * (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x)).re) volume := by
        have hψ2 := hψ_pow_int 2 (by norm_num)
        have hu10 : Integrable (fun x : R3 => ‖s.u t₀ x‖ ^ 10) volume := by
          rw [hf₀]; exact schwartz_integrable_pow f₀ 10 (by norm_num)
        have hc : Continuous (fun x : R3 => (Complex.I * ψ x * (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x)).re) :=
          Complex.continuous_re.comp ((continuous_const.mul hψ_cd.continuous).mul
            ((Complex.continuous_ofReal.comp (hu0_cd.continuous.norm.pow 4)).mul hu0_cd.continuous))
        exact ((hψ2.const_mul (1 / 2)).add (hu10.const_mul (1 / 2))).mono' hc.aestronglyMeasurable
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs]
            calc |(Complex.I * ψ x * (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x)).re|
                ≤ ‖Complex.I * ψ x * (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x)‖ := Complex.abs_re_le_norm _
              _ = ‖ψ x‖ * ‖s.u t₀ x‖ ^ 5 := by
                  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_mul,
                    Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring
              _ ≤ (1 / 2) * ‖ψ x‖ ^ 2 + (1 / 2) * ‖s.u t₀ x‖ ^ 10 := by
                  have h := sq_nonneg (‖ψ x‖ - ‖s.u t₀ x‖ ^ 5)
                  have hp : (‖s.u t₀ x‖ ^ 5) ^ 2 = ‖s.u t₀ x‖ ^ 10 := by ring
                  nlinarith)
      rw [← integral_finsetSum _ fun j _ => hterm_int j,
        ← integral_sub (integrable_finsetSum _ fun j _ => hterm_int j) hnl_int]
      have hzero_pt : ∀ x : R3,
          (∑ j : Fin 3, (Complex.I * ψ x * pdc j (pdc j (s.u t₀)) x).re) -
            (Complex.I * ψ x * (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x)).re = 0 := fun x => by
        have hconj_ψ : starRingEnd ℂ (ψ x) =
            (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x) - (∑ j : Fin 3, pdc j (pdc j (s.u t₀)) x) := by
          dsimp only [ψ]
          rw [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_conj, Complex.conj_conj]
        have hsum_eq : (∑ j : Fin 3, (Complex.I * ψ x * pdc j (pdc j (s.u t₀)) x).re) -
            (Complex.I * ψ x * (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x)).re =
            ((-Complex.I) * (ψ x * starRingEnd ℂ (ψ x))).re := by
          rw [← Complex.re_sum, ← Finset.mul_sum, ← Complex.sub_re, ← mul_sub, hconj_ψ]
          congr 1; ring
        rw [hsum_eq, Complex.mul_conj]
        simp [Complex.mul_re]
      simp_rw [hzero_pt, integral_zero]
    rwa [hzero] at hd
  · -- Prove convexity lower bound g(t₁) - g(t₀) ≤ E(t₁) - E(t₀) for all t₁ ∈ Icc (-l) l
    intro t₁ ht₁
    obtain ⟨f₁, hf₁⟩ := s.schwartz t₁ ht₁
    have hu1_cd : ContDiff ℝ ∞ (s.u t₁) := sol_contDiff_space s ht₁
    -- Split energy E(t₁) and E(t₀)
    have he_split : ∀ τ ∈ Icc (-l) l, NLSCritical.energy (s.u τ) =
        (1 / 2) * (∑ j : Fin 3, ∫ x : R3, ‖pdc j (s.u τ) x‖ ^ 2) +
        (1 / 6) * (∫ x : R3, ‖s.u τ x‖ ^ 6) := fun τ hτ => by
      obtain ⟨f, hf⟩ := s.schwartz τ hτ
      have hdu_i : ∀ j : Fin 3, Integrable (fun x : R3 => ‖pdc j (s.u τ) x‖ ^ 2) volume := fun j => by
        have heq : pdc j (s.u τ) = schwartzPdc j f := by ext x; rw [hf]; rfl
        rw [heq]; exact schwartz_integrable_pow (schwartzPdc j f) 2 (by norm_num)
      have hu6_i : Integrable (fun x : R3 => ‖s.u τ x‖ ^ 6) volume := by
        rw [hf]; exact schwartz_integrable_pow f 6 (by norm_num)
      unfold NLSCritical.energy
      change ∫ x : R3, (1 / 2) * (∑ j : Fin 3, ‖pdc j (s.u τ) x‖ ^ 2) + (1 / 6) * ‖s.u τ x‖ ^ 6 = _
      rw [integral_add ((integrable_finsetSum _ fun j _ => hdu_i j).const_mul _) (hu6_i.const_mul _),
        integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ => hdu_i j]
    -- Integrability of g(t₁) and g(t₀)
    have hg_int : ∀ τ ∈ Icc (-l) l, Integrable (fun x : R3 => (ψ x * s.u τ x).re) volume := fun τ hτ => by
      obtain ⟨f, hf⟩ := s.schwartz τ hτ
      have hu2 : Integrable (fun x : R3 => ‖s.u τ x‖ ^ 2) volume := by
        rw [hf]; exact schwartz_integrable_pow f 2 (by norm_num)
      have hψ2 := hψ_pow_int 2 (by norm_num)
      have hc : Continuous (fun x : R3 => (ψ x * s.u τ x).re) :=
        Complex.continuous_re.comp (hψ_cd.continuous.mul (sol_contDiff_space s hτ).continuous)
      exact ((hψ2.const_mul (1 / 2)).add (hu2.const_mul (1 / 2))).mono' hc.aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]
          calc |(ψ x * s.u τ x).re| ≤ ‖ψ x‖ * ‖s.u τ x‖ := by
                rw [← norm_mul]; exact Complex.abs_re_le_norm _
            _ ≤ (1 / 2) * ‖ψ x‖ ^ 2 + (1 / 2) * ‖s.u τ x‖ ^ 2 := by
                nlinarith [sq_nonneg (‖ψ x‖ - ‖s.u τ x‖)])
    -- Rewrite g(t₁) - g(t₀) as potential linear part + kinetic linear part (via IBP)
    let w : R3 → ℂ := fun x => s.u t₁ x - s.u t₀ x
    have hw_eq : w = fun x => (f₁ - f₀) x := by ext x; dsimp only [w]; change s.u t₁ x - s.u t₀ x = f₁ x - f₀ x; rw [hf₁, hf₀]
    have hw_cd : ContDiff ℝ ∞ w := hu1_cd.sub hu0_cd
    have hpot_lin_int : Integrable (fun x : R3 =>
        ((((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ x)) * w x).re) volume := by
      have hu10 : Integrable (fun x : R3 => ‖s.u t₀ x‖ ^ 10) volume := by
        rw [hf₀]; exact schwartz_integrable_pow f₀ 10 (by norm_num)
      have hw2 : Integrable (fun x : R3 => ‖w x‖ ^ 2) volume := by
        rw [hw_eq]; exact schwartz_integrable_pow (f₁ - f₀) 2 (by norm_num)
      have hc : Continuous (fun x : R3 => ((((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ x)) * w x).re) :=
        Complex.continuous_re.comp (((Complex.continuous_ofReal.comp (hu0_cd.continuous.norm.pow 4)).mul
          (Complex.conjCLE.continuous.comp hu0_cd.continuous)).mul hw_cd.continuous)
      exact ((hu10.const_mul (1 / 2)).add (hw2.const_mul (1 / 2))).mono' hc.aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]
          calc |((((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ x)) * w x).re|
              ≤ ‖(((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ x)) * w x‖ := Complex.abs_re_le_norm _
            _ = ‖s.u t₀ x‖ ^ 5 * ‖w x‖ := by
                rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
                  Complex.norm_conj]; ring
            _ ≤ (1 / 2) * ‖s.u t₀ x‖ ^ 10 + (1 / 2) * ‖w x‖ ^ 2 := by
                have h := sq_nonneg (‖s.u t₀ x‖ ^ 5 - ‖w x‖)
                have hp : (‖s.u t₀ x‖ ^ 5) ^ 2 = ‖s.u t₀ x‖ ^ 10 := by ring
                nlinarith)
    have hlap_lin_int : ∀ j : Fin 3, Integrable (fun x : R3 =>
        (starRingEnd ℂ (pdc j (pdc j (s.u t₀)) x) * w x).re) volume := fun j => by
      have hd2u2 : Integrable (fun x : R3 => ‖pdc j (pdc j (s.u t₀)) x‖ ^ 2) volume := by
        rw [hf0_d2 j]; exact schwartz_integrable_pow (schwartzPdc j (schwartzPdc j f₀)) 2 (by norm_num)
      have hw2 : Integrable (fun x : R3 => ‖w x‖ ^ 2) volume := by
        rw [hw_eq]; exact schwartz_integrable_pow (f₁ - f₀) 2 (by norm_num)
      have hc : Continuous (fun x : R3 => (starRingEnd ℂ (pdc j (pdc j (s.u t₀)) x) * w x).re) :=
        Complex.continuous_re.comp ((Complex.conjCLE.continuous.comp
          (contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply hu0_cd (e3 j)) (e3 j)).continuous).mul
          hw_cd.continuous)
      exact ((hd2u2.const_mul (1 / 2)).add (hw2.const_mul (1 / 2))).mono' hc.aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]
          calc |(starRingEnd ℂ (pdc j (pdc j (s.u t₀)) x) * w x).re|
              ≤ ‖pdc j (pdc j (s.u t₀)) x‖ * ‖w x‖ := by
                calc |(starRingEnd ℂ (pdc j (pdc j (s.u t₀)) x) * w x).re|
                    ≤ ‖starRingEnd ℂ (pdc j (pdc j (s.u t₀)) x) * w x‖ := Complex.abs_re_le_norm _
                  _ = ‖pdc j (pdc j (s.u t₀)) x‖ * ‖w x‖ := by rw [norm_mul, Complex.norm_conj]
            _ ≤ (1 / 2) * ‖pdc j (pdc j (s.u t₀)) x‖ ^ 2 + (1 / 2) * ‖w x‖ ^ 2 := by
                nlinarith [sq_nonneg (‖pdc j (pdc j (s.u t₀)) x‖ - ‖w x‖)])
    have hkin_ibp : ∀ j : Fin 3,
        - ∫ x : R3, (starRingEnd ℂ (pdc j (pdc j (s.u t₀)) x) * w x).re =
          ∫ x : R3, (starRingEnd ℂ (pdc j (s.u t₀) x) * pdc j w x).re := fun j => by
      have hconj_pd : ∀ x : R3,
          pdc j (fun y => starRingEnd ℂ (pdc j (s.u t₀) y)) x =
            starRingEnd ℂ (pdc j (pdc j (s.u t₀)) x) := fun x => by
        have h : HasFDerivAt (fun y => starRingEnd ℂ (pdc j (s.u t₀) y))
            (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (pdc j (s.u t₀)) x)) x :=
          Complex.conjCLE.hasFDerivAt.comp x
            (((contDiff_infty_fderiv_apply hu0_cd (e3 j)).differentiable (by simp) x).hasFDerivAt)
        change fderiv ℝ _ x (e3 j) = _
        rw [h.fderiv]; rfl
      have h1 : Integrable (fun x : R3 => ‖starRingEnd ℂ (pdc j (s.u t₀) x)‖ * ‖pdc j w x‖) volume := by
        have ha : pdc j (s.u t₀) = schwartzPdc j f₀ := by ext x; rw [hf₀]; rfl
        have hb : pdc j w = schwartzPdc j (f₁ - f₀) := by ext x; rw [hw_eq]; rfl
        simp_rw [Complex.norm_conj, ha, hb]
        exact schwartz_integrable_mul_norm (schwartzPdc j f₀) (schwartzPdc j (f₁ - f₀))
      have h2 : Integrable (fun x : R3 => ‖pdc j (fun y => starRingEnd ℂ (pdc j (s.u t₀) y)) x‖ * ‖w x‖) volume := by
        simp_rw [hconj_pd, Complex.norm_conj, hf0_d2 j, hw_eq]
        exact schwartz_integrable_mul_norm (schwartzPdc j (schwartzPdc j f₀)) (f₁ - f₀)
      have h3 : Integrable (fun x : R3 => ‖starRingEnd ℂ (pdc j (s.u t₀) x)‖ * ‖w x‖) volume := by
        have ha : pdc j (s.u t₀) = schwartzPdc j f₀ := by ext x; rw [hf₀]; rfl
        simp_rw [Complex.norm_conj, ha, hw_eq]
        exact schwartz_integrable_mul_norm (schwartzPdc j f₀) (f₁ - f₀)
      have hconj_cd : ContDiff ℝ 1 (fun y : R3 => starRingEnd ℂ (pdc j (s.u t₀) y)) :=
        (Complex.conjCLE.contDiff.comp (contDiff_infty_fderiv_apply hu0_cd (e3 j))).of_le (by simp)
      have hibp := ibp_decay_complex_re hconj_cd (hw_cd.of_le (by simp)) j h1 h2 h3
      simp_rw [hconj_pd] at hibp
      exact hibp.symm
    have hg_diff_eq :
        (∫ x : R3, (ψ x * s.u t₁ x).re) - (∫ x : R3, (ψ x * s.u t₀ x).re) =
          (∑ j : Fin 3, ∫ x : R3, (starRingEnd ℂ (pdc j (s.u t₀) x) * pdc j w x).re) +
          ∫ x : R3, ((((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ x)) * w x).re := by
      rw [← integral_sub (hg_int t₁ ht₁) (hg_int t₀ (Ioo_subset_Icc_self ht₀))]
      have hpt : (fun x : R3 => (ψ x * s.u t₁ x).re - (ψ x * s.u t₀ x).re) =
          fun x => ((((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ x)) * w x).re -
            ∑ j : Fin 3, (starRingEnd ℂ (pdc j (pdc j (s.u t₀)) x) * w x).re := by
        ext x
        rw [← Complex.sub_re, ← mul_sub]
        dsimp only [ψ, w]
        rw [sub_mul, Complex.sub_re, map_sum, Finset.sum_mul, Complex.re_sum]
      rw [hpt, integral_sub hpot_lin_int (integrable_finsetSum _ fun j _ => hlap_lin_int j),
        integral_finsetSum _ fun j _ => hlap_lin_int j]
      have hsum_neg : - ∑ j : Fin 3, ∫ x : R3, (starRingEnd ℂ (pdc j (pdc j (s.u t₀)) x) * w x).re =
          ∑ j : Fin 3, ∫ x : R3, (starRingEnd ℂ (pdc j (s.u t₀) x) * pdc j w x).re := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => hkin_ibp j
      linarith
    -- Kinetic convexity: Re(conj b * (a - b)) ≤ (1/2) |a|^2 - (1/2) |b|^2
    have hkin_conv : (∑ j : Fin 3, ∫ x : R3, (starRingEnd ℂ (pdc j (s.u t₀) x) * pdc j w x).re) ≤
        (1 / 2) * (∑ j : Fin 3, ∫ x : R3, ‖pdc j (s.u t₁) x‖ ^ 2) -
        (1 / 2) * (∑ j : Fin 3, ∫ x : R3, ‖pdc j (s.u t₀) x‖ ^ 2) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hdu1 : Integrable (fun x : R3 => ‖pdc j (s.u t₁) x‖ ^ 2) volume := by
        have heq : pdc j (s.u t₁) = schwartzPdc j f₁ := by ext x; rw [hf₁]; rfl
        rw [heq]; exact schwartz_integrable_pow (schwartzPdc j f₁) 2 (by norm_num)
      have hdu0 : Integrable (fun x : R3 => ‖pdc j (s.u t₀) x‖ ^ 2) volume := by
        have heq : pdc j (s.u t₀) = schwartzPdc j f₀ := by ext x; rw [hf₀]; rfl
        rw [heq]; exact schwartz_integrable_pow (schwartzPdc j f₀) 2 (by norm_num)
      have hlin : Integrable (fun x : R3 => (starRingEnd ℂ (pdc j (s.u t₀) x) * pdc j w x).re) volume := by
        have ha : pdc j (s.u t₀) = schwartzPdc j f₀ := by ext x; rw [hf₀]; rfl
        have hb : pdc j w = schwartzPdc j (f₁ - f₀) := by ext x; rw [hw_eq]; rfl
        have hc : Continuous (fun x : R3 => (starRingEnd ℂ (pdc j (s.u t₀) x) * pdc j w x).re) :=
          Complex.continuous_re.comp ((Complex.conjCLE.continuous.comp
            (contDiff_infty_fderiv_apply hu0_cd (e3 j)).continuous).mul
            (contDiff_infty_fderiv_apply hw_cd (e3 j)).continuous)
        have hdom : Integrable (fun x : R3 => ‖schwartzPdc j f₀ x‖ * ‖schwartzPdc j (f₁ - f₀) x‖) volume :=
          schwartz_integrable_mul_norm (schwartzPdc j f₀) (schwartzPdc j (f₁ - f₀))
        exact hdom.mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, ← ha, ← hb]
          calc |(starRingEnd ℂ (pdc j (s.u t₀) x) * pdc j w x).re|
              ≤ ‖starRingEnd ℂ (pdc j (s.u t₀) x) * pdc j w x‖ := Complex.abs_re_le_norm _
            _ = ‖pdc j (s.u t₀) x‖ * ‖pdc j w x‖ := by rw [norm_mul, Complex.norm_conj])
      rw [← integral_sub hdu1 hdu0, ← integral_const_mul]
      refine integral_mono hlin ((hdu1.sub hdu0).const_mul (1 / 2)) fun x => ?_
      have hpw_pd : pdc j w x = pdc j (s.u t₁) x - pdc j (s.u t₀) x := by
        dsimp only [pdc, w]
        rw [fderiv_fun_sub (hu1_cd.differentiable (by simp) x) (hu0_cd.differentiable (by simp) x)]; rfl
      rw [hpw_pd]
      set a := pdc j (s.u t₁) x
      set b := pdc j (s.u t₀) x
      have hnsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hnsq a, hnsq b]
      simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
      nlinarith [sq_nonneg (a.re - b.re), sq_nonneg (a.im - b.im)]
    -- Potential convexity: Re(|b|^4 conj b * (a - b)) ≤ (1/6) |a|^6 - (1/6) |b|^6
    have hpot_conv : (∫ x : R3, ((((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ x)) * w x).re) ≤
        (1 / 6) * (∫ x : R3, ‖s.u t₁ x‖ ^ 6) - (1 / 6) * (∫ x : R3, ‖s.u t₀ x‖ ^ 6) := by
      have hu1_6 : Integrable (fun x : R3 => ‖s.u t₁ x‖ ^ 6) volume := by
        rw [hf₁]; exact schwartz_integrable_pow f₁ 6 (by norm_num)
      have hu0_6 : Integrable (fun x : R3 => ‖s.u t₀ x‖ ^ 6) volume := by
        rw [hf₀]; exact schwartz_integrable_pow f₀ 6 (by norm_num)
      rw [← mul_sub, ← integral_sub hu1_6 hu0_6, ← integral_const_mul]
      refine integral_mono hpot_lin_int ((hu1_6.sub hu0_6).const_mul (1 / 6)) fun x => ?_
      dsimp only [w]
      set a := s.u t₁ x
      set b := s.u t₀ x
      have hre_le : ((((‖b‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ b) * (a - b)).re ≤ ‖b‖ ^ 5 * ‖a‖ - ‖b‖ ^ 6 := by
        have h1 : (((‖b‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ b) * (a - b) =
            ((‖b‖ ^ 4 : ℝ) : ℂ) * (starRingEnd ℂ b * a) - ((‖b‖ ^ 6 : ℝ) : ℂ) := by
          have hbb : starRingEnd ℂ b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          calc (((‖b‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ b) * (a - b)
              = ((‖b‖ ^ 4 : ℝ) : ℂ) * (starRingEnd ℂ b * a) -
                ((‖b‖ ^ 4 : ℝ) : ℂ) * (starRingEnd ℂ b * b) := by ring
            _ = _ := by rw [hbb]; push_cast; ring
        rw [h1, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]
        have hba : (starRingEnd ℂ b * a).re ≤ ‖b‖ * ‖a‖ := by
          calc (starRingEnd ℂ b * a).re ≤ ‖starRingEnd ℂ b * a‖ :=
                (le_abs_self _).trans (Complex.abs_re_le_norm _)
            _ = ‖b‖ * ‖a‖ := by rw [norm_mul, Complex.norm_conj]
        nlinarith [pow_nonneg (norm_nonneg b) 4]
      have hy := young_pow5_mul (norm_nonneg b) (norm_nonneg a)
      linarith
    rw [he_split t₁ ht₁, he_split t₀ (Ioo_subset_Icc_self ht₀), hg_diff_eq]
    linarith

lemma const_of_continuous_and_lower_deriv_zero {l : ℝ} (hl : 0 < l) {E : ℝ → ℝ}
    (hE_cont : ContinuousOn E (Icc (-l) l))
    (hlow : ∀ t₀ ∈ Ioo (-l) l, ∃ g : ℝ → ℝ, HasDerivAt g 0 t₀ ∧
      ∀ t₁ ∈ Icc (-l) l, g t₁ - g t₀ ≤ E t₁ - E t₀) :
    ∀ t ∈ Icc (-l) l, E t = E 0 := by
  -- First prove E a = E b for all -l < a < b < l via one-sided Dini derivatives
  have hle_open : ∀ a b : ℝ, -l < a → a < b → b < l → E a ≤ E b := by
    intro a b ha hab hb
    suffices ∀ ε : ℝ, 0 < ε → E a + ε * a ≤ E b + ε * b by
      by_contra hlt; push Not at hlt
      have hpos : 0 < (E a - E b) / (2 * (b - a)) := div_pos (by linarith) (by linarith)
      have h := this ((E a - E b) / (2 * (b - a))) hpos
      have hmul : (E a - E b) / (2 * (b - a)) * (b - a) = (E a - E b) / 2 := by
        have hne : b - a ≠ 0 := by linarith
        field_simp
      linarith
    intro ε hε
    by_contra hlt; push Not at hlt
    let G : ℝ → ℝ := fun t => E t + ε * t
    have hG_cont : ContinuousOn G (Icc a b) :=
      (hE_cont.mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩).add
        (continuousOn_const.mul continuousOn_id)
    let S : Set ℝ := {t ∈ Icc a b | G a ≤ G t}
    have hS_ne : S.Nonempty := ⟨a, ⟨le_rfl, hab.le⟩, le_rfl⟩
    have hS_bdd : BddAbove S := ⟨b, fun _ ht => ht.1.2⟩
    have hS_closed : IsClosed S := by
      have heq : S = Icc a b ∩ G ⁻¹' Ici (G a) := by ext t; rfl
      rw [heq]
      exact hG_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    set tstar : ℝ := sSup S
    have htstar_mem : tstar ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have htstar_lt_b : tstar < b := by
      rcases eq_or_lt_of_le htstar_mem.1.2 with heq | hlt'
      · have hGa : G a ≤ G b := heq ▸ htstar_mem.2
        dsimp only [G] at hGa; linarith
      · exact hlt'
    have htstar_Ioo : tstar ∈ Ioo (-l) l := ⟨by linarith [htstar_mem.1.1], by linarith⟩
    obtain ⟨g, hg_deriv, hg_le⟩ := hlow tstar htstar_Ioo
    have hslope := hg_deriv.tendsto_slope_zero_right
    have hev : ∀ᶠ h : ℝ in 𝓝[>] 0, -ε < h⁻¹ * (g (tstar + h) - g tstar) :=
      hslope.eventually (Ioi_mem_nhds (by linarith))
    have hev2 : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Ioo 0 (b - tstar) :=
      Ioo_mem_nhdsGT (by linarith)
    obtain ⟨h, hh1, hh2⟩ := (hev.and hev2).exists
    have ht_mem : tstar + h ∈ Icc a b := ⟨by linarith [htstar_mem.1.1, hh2.1], by linarith [hh2.2]⟩
    have ht_notS : tstar + h ∉ S := fun hmem => by
      have hle : tstar + h ≤ tstar := le_csSup hS_bdd hmem
      linarith [hh2.1]
    have hGt_lt : G (tstar + h) < G a := by
      by_contra hge; push Not at hge; exact ht_notS ⟨ht_mem, hge⟩
    have hGt_lt_star : G (tstar + h) < G tstar := hGt_lt.trans_le htstar_mem.2
    have hE_lt : E (tstar + h) - E tstar < -ε * h := by
      dsimp only [G] at hGt_lt_star; linarith
    have hg_lt : g (tstar + h) - g tstar < -ε * h :=
      (hg_le (tstar + h) ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩).trans_lt hE_lt
    have hmul : h⁻¹ * (g (tstar + h) - g tstar) < -ε := by
      have hpos : 0 < h := hh2.1
      have hinv : h⁻¹ * (-ε * h) = -ε := by field_simp
      rw [← hinv]
      exact mul_lt_mul_of_pos_left hg_lt (inv_pos.mpr hpos)
    linarith
  have hge_open : ∀ a b : ℝ, -l < a → a < b → b < l → E b ≤ E a := by
    intro a b ha hab hb
    suffices ∀ ε : ℝ, 0 < ε → E b - ε * b ≤ E a - ε * a by
      by_contra hlt; push Not at hlt
      have hpos : 0 < (E b - E a) / (2 * (b - a)) := div_pos (by linarith) (by linarith)
      have h := this ((E b - E a) / (2 * (b - a))) hpos
      have hmul : (E b - E a) / (2 * (b - a)) * (b - a) = (E b - E a) / 2 := by
        have hne : b - a ≠ 0 := by linarith
        field_simp
      linarith
    intro ε hε
    by_contra hlt; push Not at hlt
    let H : ℝ → ℝ := fun t => E t - ε * t
    have hH_cont : ContinuousOn H (Icc a b) :=
      (hE_cont.mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩).sub
        (continuousOn_const.mul continuousOn_id)
    let T : Set ℝ := {t ∈ Icc a b | H b ≤ H t}
    have hT_ne : T.Nonempty := ⟨b, ⟨hab.le, le_rfl⟩, le_rfl⟩
    have hT_bdd : BddBelow T := ⟨a, fun _ ht => ht.1.1⟩
    have hT_closed : IsClosed T := by
      have heq : T = Icc a b ∩ H ⁻¹' Ici (H b) := by ext t; rfl
      rw [heq]
      exact hH_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    set tstar : ℝ := sInf T
    have htstar_mem : tstar ∈ T := hT_closed.csInf_mem hT_ne hT_bdd
    have ha_lt_tstar : a < tstar := by
      rcases eq_or_lt_of_le htstar_mem.1.1 with heq | hlt'
      · have hHb : H b ≤ H a := heq ▸ htstar_mem.2
        dsimp only [H] at hHb; linarith
      · exact hlt'
    have htstar_Ioo : tstar ∈ Ioo (-l) l := ⟨by linarith, by linarith [htstar_mem.1.2]⟩
    obtain ⟨g, hg_deriv, hg_le⟩ := hlow tstar htstar_Ioo
    have hslope := hg_deriv.tendsto_slope_zero_left
    have hev : ∀ᶠ h : ℝ in 𝓝[<] 0, h⁻¹ * (g (tstar + h) - g tstar) < ε :=
      hslope.eventually (Iio_mem_nhds hε)
    have hev2 : ∀ᶠ h : ℝ in 𝓝[<] 0, h ∈ Ioo (a - tstar) 0 :=
      Ioo_mem_nhdsLT (by linarith)
    obtain ⟨h, hh1, hh2⟩ := (hev.and hev2).exists
    have ht_mem : tstar + h ∈ Icc a b := ⟨by linarith [hh2.1], by linarith [htstar_mem.1.2, hh2.2]⟩
    have ht_notT : tstar + h ∉ T := fun hmem => by
      have hge : tstar ≤ tstar + h := csInf_le hT_bdd hmem
      linarith [hh2.2]
    have hHt_lt : H (tstar + h) < H b := by
      by_contra hge; push Not at hge; exact ht_notT ⟨ht_mem, hge⟩
    have hHt_lt_star : H (tstar + h) < H tstar := hHt_lt.trans_le htstar_mem.2
    have hE_lt : E (tstar + h) - E tstar < ε * h := by
      dsimp only [H] at hHt_lt_star; linarith
    have hg_lt : g (tstar + h) - g tstar < ε * h :=
      (hg_le (tstar + h) ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩).trans_lt hE_lt
    have hmul : ε < h⁻¹ * (g (tstar + h) - g tstar) := by
      have hneg : h < 0 := hh2.2
      have hne : h ≠ 0 := hneg.ne
      have hinv : h⁻¹ * (ε * h) = ε := by field_simp
      rw [← hinv]
      exact mul_lt_mul_of_neg_left hg_lt (inv_lt_zero.mpr hneg)
    linarith
  have heq_open : ∀ t ∈ Ioo (-l) l, E t = E 0 := fun t ht => by
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · exact le_antisymm (hle_open t 0 ht.1 hlt hl) (hge_open t 0 ht.1 hlt hl)
    · rfl
    · exact le_antisymm (hge_open 0 t (by linarith) hgt ht.2) (hle_open 0 t (by linarith) hgt ht.2)
  intro t ht
  rcases eq_or_lt_of_le ht.1 with htneg | hgt_neg
  · -- t = -l: extend by continuity from Ioo (-l) l
    rw [← htneg]
    let seq : ℕ → ℝ := fun n => -l + l / ((n : ℝ) + 2)
    have hseq_mem : ∀ n : ℕ, seq n ∈ Ioo (-l) l := fun n => by
      dsimp only [seq]
      have h1 : 0 < l / ((n : ℝ) + 2) := div_pos hl (by positivity)
      have h2 : l / ((n : ℝ) + 2) < l := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      exact ⟨by linarith, by linarith⟩
    have hseq_lim : Tendsto seq atTop (𝓝[Icc (-l) l] (-l)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => Ioo_subset_Icc_self (hseq_mem n)⟩
      have h0 : Tendsto (fun n : ℕ => l / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [seq] using tendsto_const_nhds.add h0
    have hElim : Tendsto (fun n : ℕ => E (seq n)) atTop (𝓝 (E (-l))) :=
      (hE_cont (-l) (htneg ▸ ht)).tendsto.comp hseq_lim
    have hEconst : Tendsto (fun n : ℕ => E (seq n)) atTop (𝓝 (E 0)) := by
      have h : (fun n : ℕ => E (seq n)) = fun _ => E 0 := funext fun n => heq_open (seq n) (hseq_mem n)
      rw [h]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hElim hEconst
  · rcases eq_or_lt_of_le ht.2 with htl | hlt_pos
    · -- t = l: extend by continuity from Ioo (-l) l
      rw [htl]
      let seq : ℕ → ℝ := fun n => l - l / ((n : ℝ) + 2)
      have hseq_mem : ∀ n : ℕ, seq n ∈ Ioo (-l) l := fun n => by
        dsimp only [seq]
        have h1 : 0 < l / ((n : ℝ) + 2) := div_pos hl (by positivity)
        have h2 : l / ((n : ℝ) + 2) < l := by
          rw [div_lt_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
        exact ⟨by linarith, by linarith⟩
      have hseq_lim : Tendsto seq atTop (𝓝[Icc (-l) l] l) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n => Ioo_subset_Icc_self (hseq_mem n)⟩
        have h0 : Tendsto (fun n : ℕ => l / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [seq] using tendsto_const_nhds.sub h0
      have hElim : Tendsto (fun n : ℕ => E (seq n)) atTop (𝓝 (E l)) :=
        (hE_cont l (htl ▸ ht)).tendsto.comp hseq_lim
      have hEconst : Tendsto (fun n : ℕ => E (seq n)) atTop (𝓝 (E 0)) := by
        have h : (fun n : ℕ => E (seq n)) = fun _ => E 0 := funext fun n => heq_open (seq n) (hseq_mem n)
        rw [h]; exact tendsto_const_nhds
      exact tendsto_nhds_unique hElim hEconst
    · exact heq_open t ⟨hgt_neg, hlt_pos⟩

lemma energy_conservation {l : ℝ} (hl : 0 < l) (s : NLSCritical.LocalSchwartzSolution l)
    {t : ℝ} (ht : t ∈ Icc (-l) l) :
    NLSCritical.energy (s.u t) = NLSCritical.energy (s.u 0) :=
  const_of_continuous_and_lower_deriv_zero hl (continuousOn_energy s)
    (fun _ ht₀ => energy_convexity_tangent hl s ht₀) t ht

end OMA.Energy3D

theorem sub_H1 : OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H3_R1.H1 :=
  fun _ hl s t ht => OMA.Energy3D.energy_conservation hl s ht


/-!
Proof of `NLSCritical.NLS_apriori.R1.H2.R1.H3.R1.H2`:
A priori 3D interaction Morawetz L^4_{t,x} estimate for local Schwartz solutions of the
energy-critical defocusing NLS under a uniform energy bound on [-l, l].

Structure:
1. 3D coordinate partial derivatives, smooth radial cutoffs, 1st-order IBP, and mixed partials.
2. Mass conservation for LocalSchwartzSolution under a uniform energy bound.
3. Regularized Morawetz weight a_eps(z) = sqrt(|z|^2 + eps^2) and pointwise Hessian positivity.
4. Regularized cutoff interaction Morawetz identity and R -> infinity limit.
5. eps -> 0 limit via local cube lower bound + Fatou's lemma, concluding `OMA.solution`.
-/

namespace OMA.IM3D

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators ContDiff Laplacian

abbrev R3 := EuclideanSpace ℝ (Fin 3)

noncomputable def e3 (j : Fin 3) : R3 := EuclideanSpace.single j (1 : ℝ)

noncomputable def pd (j : Fin 3) (f : R3 → ℝ) (x : R3) : ℝ := fderiv ℝ f x (e3 j)

noncomputable def pdc (j : Fin 3) (f : R3 → ℂ) (x : R3) : ℂ := fderiv ℝ f x (e3 j)

noncomputable def rho (u : R3 → ℂ) (x : R3) : ℝ := ‖u x‖ ^ 2

noncomputable def mom (u : R3 → ℂ) (j : Fin 3) (x : R3) : ℝ :=
  (starRingEnd ℂ (u x) * pdc j u x).im

/- Section 1: Partial derivatives, IBP, cutoffs, and solution smoothness -/

lemma norm_e3 (j : Fin 3) : ‖e3 j‖ = 1 := by
  simp [e3, PiLp.norm_single]

lemma hasCompactSupport_fderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : R3 → F} (hf : HasCompactSupport f) (v : R3) :
    HasCompactSupport (fun x => fderiv ℝ f x v) :=
  (hf.fderiv ℝ).comp_left (g := fun L : R3 →L[ℝ] F => L v) rfl

lemma contDiff_fderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : R3 → F} {n : ℕ} (hf : ContDiff ℝ (n + 1 : ℕ) f) (v : R3) :
    ContDiff ℝ n (fun x => fderiv ℝ f x v) := by
  have h1 : ContDiff ℝ (n : WithTop ℕ∞) (fderiv ℝ f) :=
    hf.fderiv_right (m := n) (by exact_mod_cast le_rfl)
  exact h1.clm_apply contDiff_const

lemma contDiff_infty_fderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : R3 → F} (hf : ContDiff ℝ ∞ f) (v : R3) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ f x v) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma pd_eq_deriv {f : R3 → ℝ} (hf : DifferentiableAt ℝ f x) (j : Fin 3) :
    pd j f x = deriv (fun s : ℝ => f (x + s • e3 j)) 0 := by
  have hline : HasDerivAt (fun s : ℝ => x + s • e3 j) (e3 j) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (e3 j) |>.const_add x
  have hfd : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • e3 j) := by
    rw [zero_smul, add_zero]; exact hf.hasFDerivAt
  exact (hfd.comp_hasDerivAt 0 hline).deriv.symm

lemma pdc_eq_deriv {f : R3 → ℂ} (hf : DifferentiableAt ℝ f x) (j : Fin 3) :
    pdc j f x = deriv (fun s : ℝ => f (x + s • e3 j)) 0 := by
  have hline : HasDerivAt (fun s : ℝ => x + s • e3 j) (e3 j) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (e3 j) |>.const_add x
  have hfd : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • e3 j) := by
    rw [zero_smul, add_zero]; exact hf.hasFDerivAt
  exact (hfd.comp_hasDerivAt 0 hline).deriv.symm

lemma pd_add {f g : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (j : Fin 3) :
    pd j (fun y => f y + g y) x = pd j f x + pd j g x := by
  simp only [pd, fderiv_fun_add hf hg, ContinuousLinearMap.add_apply]

lemma pd_sub {f g : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (j : Fin 3) :
    pd j (fun y => f y - g y) x = pd j f x - pd j g x := by
  simp only [pd, fderiv_fun_sub hf hg, ContinuousLinearMap.sub_apply]

lemma pd_const_mul {f : R3 → ℝ} {x : R3} (c : ℝ) (hf : DifferentiableAt ℝ f x) (j : Fin 3) :
    pd j (fun y => c * f y) x = c * pd j f x := by
  simp only [pd, fderiv_const_mul hf, ContinuousLinearMap.smul_apply, smul_eq_mul]

lemma pd_mul {f g : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (j : Fin 3) :
    pd j (fun y => f y * g y) x = pd j f x * g x + f x * pd j g x := by
  have h : fderiv ℝ (fun y => f y * g y) x = f x • fderiv ℝ g x + g x • fderiv ℝ f x :=
    (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  simp only [pd, h, add_apply, smul_apply, smul_eq_mul]
  ring

lemma pd_finset_sum {ι : Type*} (s : Finset ι) {f : ι → R3 → ℝ} {x : R3}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (j : Fin 3) :
    pd j (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, pd j (f i) x := by
  simp only [pd, fderiv_fun_sum hf, sum_apply]

lemma pd_swap {f : R3 → ℝ} {x : R3} (hf : ContDiffAt ℝ 2 f x) (j k : Fin 3) :
    pd j (pd k f) x = pd k (pd j f) x := by
  have hsym := hf.isSymmSndFDerivAt (by simp)
  have h1 : ∀ a b : Fin 3, pd a (pd b f) x = fderiv ℝ (fderiv ℝ f) x (e3 a) (e3 b) := by
    intro a b
    have hfd_at : DifferentiableAt ℝ (fderiv ℝ f) x := by
      have hcd : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (m := 1) (by norm_num)
      exact hcd.differentiableAt (by simp)
    have hcomp : fderiv ℝ (fun y => fderiv ℝ f y (e3 b)) x =
        (ContinuousLinearMap.apply ℝ ℝ (e3 b)).comp (fderiv ℝ (fderiv ℝ f) x) :=
      ((ContinuousLinearMap.apply ℝ ℝ (e3 b)).hasFDerivAt.comp x hfd_at.hasFDerivAt).fderiv
    change fderiv ℝ (fun y => fderiv ℝ f y (e3 b)) x (e3 a) = _
    rw [hcomp]
    rfl
  rw [h1 j k, h1 k j, hsym.eq (e3 j) (e3 k)]

lemma pdc_swap {f : R3 → ℂ} {x : R3} (hf : ContDiffAt ℝ 2 f x) (j k : Fin 3) :
    pdc j (pdc k f) x = pdc k (pdc j f) x := by
  have hsym := hf.isSymmSndFDerivAt (by simp)
  have h1 : ∀ a b : Fin 3, pdc a (pdc b f) x = fderiv ℝ (fderiv ℝ f) x (e3 a) (e3 b) := by
    intro a b
    have hfd_at : DifferentiableAt ℝ (fderiv ℝ f) x := by
      have hcd : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (m := 1) (by norm_num)
      exact hcd.differentiableAt (by simp)
    have hcomp : fderiv ℝ (fun y => fderiv ℝ f y (e3 b)) x =
        (ContinuousLinearMap.apply ℝ ℂ (e3 b)).comp (fderiv ℝ (fderiv ℝ f) x) :=
      ((ContinuousLinearMap.apply ℝ ℂ (e3 b)).hasFDerivAt.comp x hfd_at.hasFDerivAt).fderiv
    change fderiv ℝ (fun y => fderiv ℝ f y (e3 b)) x (e3 a) = _
    rw [hcomp]
    rfl
  rw [h1 j k, h1 k j, hsym.eq (e3 j) (e3 k)]

lemma laplacian_eq_sum_pdc {u : R3 → ℂ} (hu : ContDiff ℝ 2 u) (x : R3) :
    Δ u x = ∑ j : Fin 3, pdc j (pdc j u) x := by
  have hlap := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin 3) ℝ)) x
  rw [hlap]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply]
  have hfd_u : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := 1) (by norm_num)
  have hcomp : fderiv ℝ (fun y => fderiv ℝ u y (e3 j)) x =
      (ContinuousLinearMap.apply ℝ ℂ (e3 j)).comp (fderiv ℝ (fderiv ℝ u) x) :=
    ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).hasFDerivAt.comp x
      (hfd_u.differentiable (by simp) x).hasFDerivAt).fderiv
  change fderiv ℝ (fderiv ℝ u) x (e3 j) (e3 j) = fderiv ℝ (fun y => fderiv ℝ u y (e3 j)) x (e3 j)
  rw [hcomp]; rfl

/- 1st-order 3D real integration by parts -/

lemma ibp_line_real {g f : R3 → ℝ} (hg : ContDiff ℝ 1 g) (hg_supp : HasCompactSupport g)
    (hf : ContDiff ℝ 1 f) (j : Fin 3) (x₀ : R3) :
    ∫ s : ℝ, g (x₀ + s • e3 j) * pd j f (x₀ + s • e3 j) =
      - ∫ s : ℝ, pd j g (x₀ + s • e3 j) * f (x₀ + s • e3 j) := by
  have hdg_cont : Continuous (pd j g) := (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdf_cont : Continuous (pd j f) := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdg_supp : HasCompactSupport (pd j g) := hasCompactSupport_fderiv_apply hg_supp (e3 j)
  have hline_at : ∀ s : ℝ, HasDerivAt (fun r : ℝ => x₀ + r • e3 j) (e3 j) s := fun s => by
    simpa using (hasDerivAt_id s).smul_const (e3 j) |>.const_add x₀
  have hcont_line : Continuous (fun s : ℝ => x₀ + s • e3 j) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hsupp_slice : ∀ {φ : R3 → ℝ}, HasCompactSupport φ →
      HasCompactSupport (fun s : ℝ => φ (x₀ + s • e3 j)) := by
    intro φ hφ
    obtain ⟨R, hR⟩ := hφ.isBounded.subset_closedBall (0 : R3)
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(max R 0 + ‖x₀‖)) (b := max R 0 + ‖x₀‖)) ?_
    intro s hs
    have hmem : x₀ + s • e3 j ∈ tsupport φ := subset_tsupport φ hs
    have hleR : ‖x₀ + s • e3 j‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
    have habs : |s| ≤ ‖x₀ + s • e3 j‖ + ‖x₀‖ := by
      have h1 : |s| = ‖s • e3 j‖ := by rw [norm_smul, Real.norm_eq_abs, norm_e3, mul_one]
      calc |s| = ‖s • e3 j‖ := h1
        _ = ‖(x₀ + s • e3 j) - x₀‖ := by congr 1; abel
        _ ≤ ‖x₀ + s • e3 j‖ + ‖x₀‖ := norm_sub_le _ _
    exact abs_le.mp (by linarith [le_max_left R 0])
  have ha_supp := hsupp_slice hg_supp
  have ha'_supp := hsupp_slice hdg_supp
  exact MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun s _ => (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (hline_at s))
    (fun s _ => (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (hline_at s))
    (((hg.continuous.comp hcont_line).mul (hdf_cont.comp hcont_line)).integrable_of_hasCompactSupport
      ha_supp.mul_right)
    (((hdg_cont.comp hcont_line).mul (hf.continuous.comp hcont_line)).integrable_of_hasCompactSupport
      ha'_supp.mul_right)
    (((hg.continuous.comp hcont_line).mul (hf.continuous.comp hcont_line)).integrable_of_hasCompactSupport
      ha_supp.mul_right)

lemma ibp_coord_real {g f : R3 → ℝ} (hg : ContDiff ℝ 1 g) (hg_supp : HasCompactSupport g)
    (hf : ContDiff ℝ 1 f) (j : Fin 3) :
    ∫ x : R3, g x * pd j f x = - ∫ x : R3, pd j g x * f x := by
  have hdg_cont : Continuous (pd j g) := (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdf_cont : Continuous (pd j f) := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdg_supp : HasCompactSupport (pd j g) := hasCompactSupport_fderiv_apply hg_supp (e3 j)
  have hint_lhs : Integrable (fun x : R3 => g x * pd j f x) volume :=
    (hg.continuous.mul hdf_cont).integrable_of_hasCompactSupport hg_supp.mul_right
  have hint_rhs : Integrable (fun x : R3 => pd j g x * f x) volume :=
    (hdg_cont.mul hf.continuous).integrable_of_hasCompactSupport hdg_supp.mul_right
  let e_j : R3 ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) j)
  have he_mp : MeasurePreserving e_j (volume : Measure R3) ((volume : Measure ℝ).prod volume) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) j)
  have hrewrite : ∀ (F : R3 → ℝ), Integrable F volume →
      ∫ x : R3, F x = ∫ y : Fin 2 → ℝ, ∫ s : ℝ, F (e_j.symm (s, y)) := fun F hF => by
    rw [← he_mp.symm.integral_comp e_j.symm.measurableEmbedding F]
    have hF' : Integrable (fun p : ℝ × (Fin 2 → ℝ) => F (e_j.symm p)) (volume.prod volume) :=
      (he_mp.symm.integrable_comp_emb e_j.symm.measurableEmbedding).mpr hF
    rw [integral_prod_symm _ hF']
  rw [hrewrite _ hint_lhs, hrewrite _ hint_rhs, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hslice : ∀ s : ℝ, e_j.symm (s, y) = e_j.symm (0, y) + s • e3 j := fun s => by
    ext i
    dsimp only [e_j, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
      MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp,
      MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp [e3]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
      simp [e3, Fin.succAbove_ne]
  have hL : ∫ s : ℝ, g (e_j.symm (s, y)) * pd j f (e_j.symm (s, y)) =
      ∫ s : ℝ, g (e_j.symm (0, y) + s • e3 j) * pd j f (e_j.symm (0, y) + s • e3 j) :=
    integral_congr_ae (Eventually.of_forall fun s => by dsimp only; rw [hslice s])
  have hR : ∫ s : ℝ, pd j g (e_j.symm (s, y)) * f (e_j.symm (s, y)) =
      ∫ s : ℝ, pd j g (e_j.symm (0, y) + s • e3 j) * f (e_j.symm (0, y) + s • e3 j) :=
    integral_congr_ae (Eventually.of_forall fun s => by dsimp only; rw [hslice s])
  dsimp only
  rw [hL, hR]
  exact ibp_line_real hg hg_supp hf j (e_j.symm (0, y))

/- Smooth radial cutoff χ_R and its 1st, 2nd, 3rd derivative bounds -/

noncomputable def cutoffBump : ContDiffBump (0 : R3) where
  rIn := 1
  rOut := 2
  rIn_pos := one_pos
  rIn_lt_rOut := by norm_num

noncomputable def cutoffFun (R : ℝ) (x : R3) : ℝ :=
  cutoffBump (R⁻¹ • x)

lemma contDiff_cutoffFun (R : ℝ) : ContDiff ℝ ∞ (cutoffFun R) :=
  (cutoffBump.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.const_smul R⁻¹)

lemma cutoffFun_nonneg (R : ℝ) (x : R3) : 0 ≤ cutoffFun R x := cutoffBump.nonneg
lemma cutoffFun_le_one (R : ℝ) (x : R3) : cutoffFun R x ≤ 1 := cutoffBump.le_one

lemma cutoffFun_eq_one_of_norm_le {R : ℝ} (hR : 0 < R) {x : R3} (hx : ‖x‖ ≤ R) :
    cutoffFun R x = 1 := by
  apply cutoffBump.one_of_mem_closedBall
  simp only [cutoffBump, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hR, inv_mul_le_iff₀ hR, mul_one]
  exact hx

lemma cutoffFun_eq_zero_of_le_norm {R : ℝ} (hR : 0 < R) {x : R3} (hx : 2 * R ≤ ‖x‖) :
    cutoffFun R x = 0 := by
  apply cutoffBump.zero_of_le_dist
  simp only [cutoffBump, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR,
    le_inv_mul_iff₀ hR]
  linarith

lemma hasCompactSupport_cutoffFun {R : ℝ} (hR : 0 < R) : HasCompactSupport (cutoffFun R) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) (2 * R)) ?_
  intro x hx
  simp only [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt; push Not at hgt
  exact hx (cutoffFun_eq_zero_of_le_norm hR hgt.le)

lemma pd_cutoffFun_eq {R : ℝ} (j : Fin 3) (x : R3) :
    pd j (cutoffFun R) x = R⁻¹ * pd j cutoffBump (R⁻¹ • x) := by
  have h1 : HasFDerivAt (fun y : R3 => R⁻¹ • y) (R⁻¹ • ContinuousLinearMap.id ℝ R3) x :=
    (hasFDerivAt_id x).const_smul R⁻¹
  have h2 : HasFDerivAt cutoffBump (fderiv ℝ cutoffBump (R⁻¹ • x)) (R⁻¹ • x) :=
    ((cutoffBump.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasFDerivAt
  have hcomp : fderiv ℝ (fun y : R3 => cutoffBump (R⁻¹ • y)) x =
      (fderiv ℝ cutoffBump (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ R3) :=
    (h2.comp x h1).fderiv
  change fderiv ℝ (fun y => cutoffBump (R⁻¹ • y)) x (e3 j) = _
  rw [hcomp]
  simp [pd, map_smul, smul_eq_mul]

lemma pd2_cutoffFun_eq {R : ℝ} (j k : Fin 3) (x : R3) :
    pd k (pd j (cutoffFun R)) x = R⁻¹ ^ 2 * pd k (pd j cutoffBump) (R⁻¹ • x) := by
  have hfun : pd j (cutoffFun R) = fun y => R⁻¹ * pd j cutoffBump (R⁻¹ • y) :=
    funext (pd_cutoffFun_eq j)
  rw [hfun]
  have hcd : ContDiff ℝ ∞ (pd j cutoffBump) :=
    contDiff_infty_fderiv_apply (cutoffBump.contDiff (n := (⊤ : ℕ∞))) (e3 j)
  have h1 : HasFDerivAt (fun y : R3 => R⁻¹ • y) (R⁻¹ • ContinuousLinearMap.id ℝ R3) x :=
    (hasFDerivAt_id x).const_smul R⁻¹
  have h2 : HasFDerivAt (pd j cutoffBump) (fderiv ℝ (pd j cutoffBump) (R⁻¹ • x)) (R⁻¹ • x) :=
    (hcd.differentiable (by simp) _).hasFDerivAt
  have hcomp : fderiv ℝ (fun y : R3 => R⁻¹ * pd j cutoffBump (R⁻¹ • y)) x =
      R⁻¹ • ((fderiv ℝ (pd j cutoffBump) (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ R3)) :=
    ((h2.comp x h1).const_mul R⁻¹).fderiv
  change fderiv ℝ (fun y => R⁻¹ * pd j cutoffBump (R⁻¹ • y)) x (e3 k) = _
  rw [hcomp]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, pd]
  ring

lemma pd3_cutoffFun_eq {R : ℝ} (j k m : Fin 3) (x : R3) :
    pd m (pd k (pd j (cutoffFun R))) x = R⁻¹ ^ 3 * pd m (pd k (pd j cutoffBump)) (R⁻¹ • x) := by
  have hfun : pd k (pd j (cutoffFun R)) = fun y => R⁻¹ ^ 2 * pd k (pd j cutoffBump) (R⁻¹ • y) :=
    funext (pd2_cutoffFun_eq j k)
  rw [hfun]
  have hcd : ContDiff ℝ ∞ (pd k (pd j cutoffBump)) :=
    contDiff_infty_fderiv_apply
      (contDiff_infty_fderiv_apply (cutoffBump.contDiff (n := (⊤ : ℕ∞))) (e3 j)) (e3 k)
  have h1 : HasFDerivAt (fun y : R3 => R⁻¹ • y) (R⁻¹ • ContinuousLinearMap.id ℝ R3) x :=
    (hasFDerivAt_id x).const_smul R⁻¹
  have h2 : HasFDerivAt (pd k (pd j cutoffBump))
      (fderiv ℝ (pd k (pd j cutoffBump)) (R⁻¹ • x)) (R⁻¹ • x) :=
    (hcd.differentiable (by simp) _).hasFDerivAt
  have hcomp : fderiv ℝ (fun y : R3 => R⁻¹ ^ 2 * pd k (pd j cutoffBump) (R⁻¹ • y)) x =
      (R⁻¹ ^ 2) • ((fderiv ℝ (pd k (pd j cutoffBump)) (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ R3)) :=
    ((h2.comp x h1).const_mul (R⁻¹ ^ 2)).fderiv
  change fderiv ℝ (fun y => R⁻¹ ^ 2 * pd k (pd j cutoffBump) (R⁻¹ • y)) x (e3 m) = _
  rw [hcomp]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, pd]
  ring

lemma pd_cutoffFun_eq_zero_of_not_annulus {R : ℝ} (hR : 0 < R) (j : Fin 3) {x : R3}
    (hor : ‖x‖ < R ∨ 2 * R < ‖x‖) : pd j (cutoffFun R) x = 0 := by
  have hev : ∃ c : ℝ, cutoffFun R =ᶠ[𝓝 x] fun _ => c := by
    rcases hor with hlt | hgt
    · refine ⟨1, Filter.eventually_of_mem
        ((Metric.isOpen_ball (x := (0 : R3)) (ε := R)).mem_nhds
          (by simpa [Metric.mem_ball, dist_zero_right] using hlt)) fun y hy => ?_⟩
      exact cutoffFun_eq_one_of_norm_le hR
        (by rw [Metric.mem_ball, dist_zero_right] at hy; exact hy.le)
    · refine ⟨0, Filter.eventually_of_mem
        ((Metric.isClosed_closedBall (x := (0 : R3)) (ε := 2 * R)).isOpen_compl.mem_nhds
          (by simp [Metric.mem_closedBall, dist_zero_right, not_le.mpr hgt])) fun y hy => ?_⟩
      exact cutoffFun_eq_zero_of_le_norm hR
        (by simp [Metric.mem_closedBall, dist_zero_right] at hy; linarith)
  obtain ⟨c, hc⟩ := hev
  change fderiv ℝ (cutoffFun R) x (e3 j) = 0
  rw [hc.fderiv_eq, fderiv_const_apply]
  simp

lemma cutoffFun_pd_bounds :
    ∃ M : ℝ, 0 < M ∧ ∀ (R : ℝ), 0 < R → ∀ (j k m : Fin 3) (x : R3),
      |pd j (cutoffFun R) x| ≤ M / R ∧
      |pd k (pd j (cutoffFun R)) x| ≤ M / R ^ 2 ∧
      |pd m (pd k (pd j (cutoffFun R))) x| ≤ M / R ^ 3 := by
  have hχ : ContDiff ℝ ∞ cutoffBump := cutoffBump.contDiff (n := (⊤ : ℕ∞))
  have hb1 : ∀ j : Fin 3, ∃ C : ℝ, ∀ y : R3, |pd j cutoffBump y| ≤ C := fun j => by
    have hc := (contDiff_infty_fderiv_apply hχ (e3 j)).continuous
    have hs := hasCompactSupport_fderiv_apply cutoffBump.hasCompactSupport (e3 j)
    obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc
    exact ⟨C, fun y => by dsimp only [pd]; simpa [Real.norm_eq_abs] using hC y⟩
  have hb2 : ∀ j k : Fin 3, ∃ C : ℝ, ∀ y : R3, |pd k (pd j cutoffBump) y| ≤ C := fun j k => by
    have hc : Continuous (pd k (pd j cutoffBump)) :=
      (contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply hχ (e3 j)) (e3 k)).continuous
    have hs : HasCompactSupport (pd k (pd j cutoffBump)) := hasCompactSupport_fderiv_apply
      (hasCompactSupport_fderiv_apply cutoffBump.hasCompactSupport (e3 j)) (e3 k)
    obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc
    exact ⟨C, fun y => by simpa [Real.norm_eq_abs] using hC y⟩
  have hb3 : ∀ j k m : Fin 3, ∃ C : ℝ, ∀ y : R3, |pd m (pd k (pd j cutoffBump)) y| ≤ C :=
    fun j k m => by
    have hc : Continuous (pd m (pd k (pd j cutoffBump))) := (contDiff_infty_fderiv_apply
      (contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply hχ (e3 j)) (e3 k)) (e3 m)).continuous
    have hs : HasCompactSupport (pd m (pd k (pd j cutoffBump))) :=
      hasCompactSupport_fderiv_apply (hasCompactSupport_fderiv_apply
        (hasCompactSupport_fderiv_apply cutoffBump.hasCompactSupport (e3 j)) (e3 k)) (e3 m)
    obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc
    exact ⟨C, fun y => by simpa [Real.norm_eq_abs] using hC y⟩
  choose C1 hC1 using hb1
  choose C2 hC2 using hb2
  choose C3 hC3 using hb3
  let M : ℝ := 1 + (∑ j : Fin 3, max (C1 j) 0) +
    (∑ j : Fin 3, ∑ k : Fin 3, max (C2 j k) 0) +
    (∑ j : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3, max (C3 j k m) 0)
  have hMpos : 0 < M := by
    have h1 : 0 ≤ ∑ j : Fin 3, max (C1 j) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
    have h2 : 0 ≤ ∑ j : Fin 3, ∑ k : Fin 3, max (C2 j k) 0 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
    have h3 : 0 ≤ ∑ j : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3, max (C3 j k m) 0 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => le_max_right _ _
    linarith
  refine ⟨M, hMpos, fun R hR j k m x => ?_⟩
  have hC1_le : C1 j ≤ M := by
    have hle : max (C1 j) 0 ≤ ∑ a : Fin 3, max (C1 a) 0 :=
      Finset.single_le_sum (fun a _ => le_max_right (C1 a) 0) (Finset.mem_univ j)
    have h2 : 0 ≤ ∑ a : Fin 3, ∑ b : Fin 3, max (C2 a b) 0 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
    have h3 : 0 ≤ ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, max (C3 a b c) 0 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => le_max_right _ _
    linarith [le_max_left (C1 j) 0]
  have hC2_le : C2 j k ≤ M := by
    have hle1 : max (C2 j k) 0 ≤ ∑ b : Fin 3, max (C2 j b) 0 :=
      Finset.single_le_sum (fun b _ => le_max_right (C2 j b) 0) (Finset.mem_univ k)
    have hle2 : ∑ b : Fin 3, max (C2 j b) 0 ≤ ∑ a : Fin 3, ∑ b : Fin 3, max (C2 a b) 0 :=
      Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun _ _ => le_max_right _ _)
        (Finset.mem_univ j)
    have h1 : 0 ≤ ∑ a : Fin 3, max (C1 a) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
    have h3 : 0 ≤ ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, max (C3 a b c) 0 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => le_max_right _ _
    linarith [le_max_left (C2 j k) 0]
  have hC3_le : C3 j k m ≤ M := by
    have hle1 : max (C3 j k m) 0 ≤ ∑ c : Fin 3, max (C3 j k c) 0 :=
      Finset.single_le_sum (fun c _ => le_max_right (C3 j k c) 0) (Finset.mem_univ m)
    have hle2 : ∑ c : Fin 3, max (C3 j k c) 0 ≤ ∑ b : Fin 3, ∑ c : Fin 3, max (C3 j b c) 0 :=
      Finset.single_le_sum (fun b _ => Finset.sum_nonneg fun _ _ => le_max_right _ _)
        (Finset.mem_univ k)
    have hle3 : ∑ b : Fin 3, ∑ c : Fin 3, max (C3 j b c) 0 ≤
        ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, max (C3 a b c) 0 :=
      Finset.single_le_sum
        (fun a _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _)
        (Finset.mem_univ j)
    have h1 : 0 ≤ ∑ a : Fin 3, max (C1 a) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
    have h2 : 0 ≤ ∑ a : Fin 3, ∑ b : Fin 3, max (C2 a b) 0 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
    linarith [le_max_left (C3 j k m) 0]
  refine ⟨?_, ?_, ?_⟩
  · rw [pd_cutoffFun_eq, abs_mul, abs_inv, abs_of_pos hR, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((hC1 j _).trans hC1_le) (inv_nonneg.mpr hR.le)
  · rw [pd2_cutoffFun_eq, abs_mul, abs_pow, abs_inv, abs_of_pos hR, div_eq_inv_mul, ← inv_pow]
    exact mul_le_mul_of_nonneg_left ((hC2 j k _).trans hC2_le) (pow_nonneg (inv_nonneg.mpr hR.le) 2)
  · rw [pd3_cutoffFun_eq, abs_mul, abs_pow, abs_inv, abs_of_pos hR, div_eq_inv_mul, ← inv_pow]
    exact mul_le_mul_of_nonneg_left ((hC3 j k m _).trans hC3_le)
      (pow_nonneg (inv_nonneg.mpr hR.le) 3)

/- Smoothness and mixed partial helpers for LocalSchwartzSolution -/

lemma sol_contDiff_space {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {t : ℝ} (ht : t ∈ Icc (-l) l) : ContDiff ℝ ∞ (s.u t) := by
  have hcomp : ContDiffOn ℝ ∞ (Function.uncurry s.u ∘ fun x : R3 => (t, x)) univ :=
    s.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨ht, mem_univ x⟩)
  exact contDiffOn_univ.mp hcomp

lemma sol_contDiffAt_open {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {t : ℝ} (ht : t ∈ Ioo (-l) l) (x : R3) :
    ContDiffAt ℝ ∞ (Function.uncurry s.u) (t, x) := by
  have hmem : Icc (-l) l ×ˢ (univ : Set R3) ∈ 𝓝 (t, x) := by
    have hopen : IsOpen (Ioo (-l) l ×ˢ (univ : Set R3)) := isOpen_Ioo.prod isOpen_univ
    exact Filter.mem_of_superset (hopen.mem_nhds ⟨ht, mem_univ x⟩)
      (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)
  exact (s.smooth (t, x) ⟨Ioo_subset_Icc_self ht, mem_univ x⟩).contDiffAt hmem

lemma contDiffOn_spatial_pdc {l : ℝ} (hl : 0 < l) {F : ℝ × R3 → ℂ}
    (hF : ContDiffOn ℝ ∞ F (Icc (-l) l ×ˢ univ)) (j : Fin 3) :
    ContDiffOn ℝ ∞ (fun p : ℝ × R3 => pdc j (fun y => F (p.1, y)) p.2) (Icc (-l) l ×ˢ univ) := by
  have hud : UniqueDiffOn ℝ (Icc (-l) l ×ˢ (univ : Set R3)) :=
    (uniqueDiffOn_Icc (by linarith)).prod uniqueDiffOn_univ
  have hfd : ContDiffOn ℝ ∞ (fderivWithin ℝ F (Icc (-l) l ×ˢ univ)) (Icc (-l) l ×ˢ univ) :=
    hF.fderivWithin hud (by simp)
  have hclm : ContDiffOn ℝ ∞
      (fun p : ℝ × R3 => fderivWithin ℝ F (Icc (-l) l ×ˢ univ) p ((0 : ℝ), e3 j))
      (Icc (-l) l ×ˢ univ) := hfd.clm_apply contDiffOn_const
  refine hclm.congr fun p hp => ?_
  have hline : HasFDerivWithinAt (fun y : R3 => (p.1, y))
      (ContinuousLinearMap.inr ℝ ℝ R3) univ p.2 :=
    (hasFDerivAt_const p.1 p.2 |>.prodMk (hasFDerivAt_id p.2)).hasFDerivWithinAt
  have hFp : HasFDerivWithinAt F (fderivWithin ℝ F (Icc (-l) l ×ˢ univ) p)
      (Icc (-l) l ×ˢ univ) p :=
    (hF.differentiableOn (by simp) p hp).hasFDerivWithinAt
  have hcomp : HasFDerivAt (fun y : R3 => F (p.1, y))
      ((fderivWithin ℝ F (Icc (-l) l ×ˢ univ) p).comp (ContinuousLinearMap.inr ℝ ℝ R3)) p.2 := by
    rw [← hasFDerivWithinAt_univ]
    have hmap : Set.MapsTo (fun y : R3 => (p.1, y)) univ (Icc (-l) l ×ˢ (univ : Set R3)) :=
      fun y _ => ⟨hp.1, mem_univ y⟩
    exact hFp.comp p.2 hline hmap
  change fderiv ℝ (fun y => F (p.1, y)) p.2 (e3 j) = _
  rw [hcomp.fderiv]
  rfl

lemma contDiffOn_time_deriv {l : ℝ} (hl : 0 < l) {F : ℝ × R3 → ℂ}
    (hF : ContDiffOn ℝ ∞ F (Icc (-l) l ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × R3 => fderivWithin ℝ F (Icc (-l) l ×ˢ univ) p ((1 : ℝ), 0))
      (Icc (-l) l ×ˢ univ) := by
  have hud : UniqueDiffOn ℝ (Icc (-l) l ×ˢ (univ : Set R3)) :=
    (uniqueDiffOn_Icc (by linarith)).prod uniqueDiffOn_univ
  exact (hF.fderivWithin hud (by simp)).clm_apply contDiffOn_const

lemma deriv_eq_fderivWithin_time {l : ℝ} {F : ℝ × R3 → ℂ}
    (hF : ContDiffOn ℝ ∞ F (Icc (-l) l ×ˢ univ)) {t : ℝ} (ht : t ∈ Ioo (-l) l) (x : R3) :
    HasDerivAt (fun τ => F (τ, x))
      (fderivWithin ℝ F (Icc (-l) l ×ˢ univ) (t, x) ((1 : ℝ), 0)) t := by
  have hmem : Icc (-l) l ×ˢ (univ : Set R3) ∈ 𝓝 (t, x) :=
    Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
      (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hcd : ContDiffAt ℝ ∞ F (t, x) :=
    (hF (t, x) ⟨Ioo_subset_Icc_self ht, mem_univ x⟩).contDiffAt hmem
  have hdiff : DifferentiableAt ℝ F (t, x) := hcd.differentiableAt (by simp)
  have hfw : fderivWithin ℝ F (Icc (-l) l ×ˢ univ) (t, x) = fderiv ℝ F (t, x) :=
    fderivWithin_of_mem_nhds hmem
  rw [hfw]
  have hline : HasDerivAt (fun τ : ℝ => (τ, x)) ((1 : ℝ), (0 : R3)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact hdiff.hasFDerivAt.comp_hasDerivAt t hline

lemma time_spatial_comm {F : ℝ × R3 → ℂ} {t : ℝ} {x : R3}
    (hF : ContDiffAt ℝ 2 F (t, x)) (j : Fin 3) :
    HasDerivAt (fun τ => pdc j (fun y => F (τ, y)) x)
      (pdc j (fun y => deriv (fun τ => F (τ, y)) t) x) t := by
  have hev : ∀ᶠ p : ℝ × R3 in 𝓝 (t, x), DifferentiableAt ℝ F p := by
    have h1 : ContDiffAt ℝ 1 F (t, x) := hF.of_le (by norm_num)
    exact (h1.eventually (by norm_num)).mono fun p hp => hp.differentiableAt (by simp)
  have hfd_pdc : ∀ᶠ τ in 𝓝 t, pdc j (fun y => F (τ, y)) x = fderiv ℝ F (τ, x) (0, e3 j) := by
    have hcont : ContinuousAt (fun τ : ℝ => (τ, x)) t := (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [hcont.eventually hev] with τ hτ
    have hline : HasFDerivAt (fun y : R3 => (τ, y)) (ContinuousLinearMap.inr ℝ ℝ R3) x :=
      (hasFDerivAt_const τ x).prodMk (hasFDerivAt_id x)
    have hcomp : fderiv ℝ (fun y : R3 => F (τ, y)) x =
        (fderiv ℝ F (τ, x)).comp (ContinuousLinearMap.inr ℝ ℝ R3) :=
      (hτ.hasFDerivAt.comp x hline).fderiv
    change fderiv ℝ (fun y => F (τ, y)) x (e3 j) = _
    rw [hcomp]; rfl
  have hfd_dt : (fun y => deriv (fun τ => F (τ, y)) t) =ᶠ[𝓝 x] fun y => fderiv ℝ F (t, y) (1, 0) := by
    have hcont : ContinuousAt (fun y : R3 => (t, y)) x := (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [hcont.eventually hev] with y hy
    have hline : HasDerivAt (fun τ : ℝ => (τ, y)) ((1 : ℝ), (0 : R3)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
    exact (hy.hasFDerivAt.comp_hasDerivAt t hline).deriv
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ F) (t, x) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hL : HasDerivAt (fun τ => fderiv ℝ F (τ, x) (0, e3 j))
      (fderiv ℝ (fderiv ℝ F) (t, x) (1, 0) (0, e3 j)) t := by
    have hline : HasDerivAt (fun τ : ℝ => (τ, x)) ((1 : ℝ), (0 : R3)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have hcomp := ((ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), e3 j)).hasFDerivAt.comp (t, x)
      hfd_diff.hasFDerivAt).comp_hasDerivAt t hline
    simpa [Function.comp_def] using hcomp
  have hR : pdc j (fun y => deriv (fun τ => F (τ, y)) t) x =
      fderiv ℝ (fderiv ℝ F) (t, x) (0, e3 j) (1, 0) := by
    change fderiv ℝ (fun y => deriv (fun τ => F (τ, y)) t) x (e3 j) = _
    rw [Filter.EventuallyEq.fderiv_eq hfd_dt]
    have hline : HasFDerivAt (fun y : R3 => (t, y)) (ContinuousLinearMap.inr ℝ ℝ R3) x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    have hcomp : fderiv ℝ (fun y : R3 => fderiv ℝ F (t, y) (1, 0)) x =
        (((ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : R3))).comp (fderiv ℝ (fderiv ℝ F) (t, x))).comp
          (ContinuousLinearMap.inr ℝ ℝ R3)) :=
      (((ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : R3))).hasFDerivAt.comp (t, x)
        hfd_diff.hasFDerivAt).comp x hline).fderiv
    change fderiv ℝ (fun y => fderiv ℝ F (t, y) (1, 0)) x (e3 j) = _
    rw [hcomp]; rfl
  have hsym := (hF.isSymmSndFDerivAt (by simp)).eq ((1 : ℝ), (0 : R3)) ((0 : ℝ), e3 j)
  rw [hR, ← hsym]
  exact hL.congr_of_eventuallyEq hfd_pdc

/- Energy bounds and Schwartz integrability helpers -/

lemma energy_components_le {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {E : ℝ} (hE : ∀ t ∈ Icc (-l) l, NLSCritical.energy (s.u t) ≤ E)
    {t : ℝ} (ht : t ∈ Icc (-l) l) :
    0 ≤ E ∧
    Integrable (fun x : R3 => ‖s.u t x‖ ^ 2) volume ∧
    Integrable (fun x : R3 => ‖s.u t x‖ ^ 6) volume ∧
    (∀ j : Fin 3, Integrable (fun x : R3 => ‖pdc j (s.u t) x‖ ^ 2) volume) ∧
    (∑ j : Fin 3, ∫ x : R3, ‖pdc j (s.u t) x‖ ^ 2) ≤ 2 * E ∧
    (∫ x : R3, ‖s.u t x‖ ^ 6) ≤ 6 * E := by
  obtain ⟨f, hf⟩ := s.schwartz t ht
  have hint_u2 : Integrable (fun x : R3 => ‖s.u t x‖ ^ 2) volume := by
    rw [hf]
    have h1 : Integrable (fun x : R3 => ‖f x‖) volume := f.integrable.norm
    obtain ⟨C, hC⟩ := f.decay' 0 0
    refine (h1.const_mul C).mono' (h1.aestronglyMeasurable.pow 2) (Eventually.of_forall fun x => ?_)
    have hfx : ‖f x‖ ≤ C := by change ‖f.toFun x‖ ≤ C; simpa using hC x
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right hfx (norm_nonneg _)
  have hint_u6 : Integrable (fun x : R3 => ‖s.u t x‖ ^ 6) volume := by
    rw [hf]
    obtain ⟨C, hC⟩ := f.decay' 0 0
    have h1 : Integrable (fun x : R3 => ‖f x‖) volume := f.integrable.norm
    refine (h1.const_mul (C ^ 5)).mono' (h1.aestronglyMeasurable.pow 6) (Eventually.of_forall fun x => ?_)
    have hfx : ‖f x‖ ≤ C := by change ‖f.toFun x‖ ≤ C; simpa using hC x
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 6)]
    calc ‖f x‖ ^ 6 = ‖f x‖ ^ 5 * ‖f x‖ := by ring
      _ ≤ C ^ 5 * ‖f x‖ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hfx 5) (norm_nonneg _)
  have hint_du2 : ∀ j : Fin 3, Integrable (fun x : R3 => ‖pdc j (s.u t) x‖ ^ 2) volume := fun j => by
    set g : SchwartzMap R3 ℂ := SchwartzMap.evalCLM ℝ R3 ℂ (e3 j) (SchwartzMap.fderivCLM ℝ R3 ℂ f)
    have hfeq : pdc j (s.u t) = g := by
      ext x; rw [hf]; rfl
    rw [hfeq]
    obtain ⟨C, hC⟩ := g.decay' 0 0
    have h1 : Integrable (fun x : R3 => ‖g x‖) volume := g.integrable.norm
    refine (h1.const_mul C).mono' (h1.aestronglyMeasurable.pow 2) (Eventually.of_forall fun x => ?_)
    have hgx : ‖g x‖ ≤ C := by change ‖g.toFun x‖ ≤ C; simpa using hC x
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right hgx (norm_nonneg _)
  have hint_kin : Integrable (fun x : R3 => (1 / 2 : ℝ) * ∑ j : Fin 3, ‖pdc j (s.u t) x‖ ^ 2) volume :=
    (integrable_finset_sum _ fun j _ => hint_du2 j).const_mul (1 / 2)
  have hint_pot : Integrable (fun x : R3 => (1 / 6 : ℝ) * ‖s.u t x‖ ^ 6) volume :=
    hint_u6.const_mul (1 / 6)
  have he : NLSCritical.energy (s.u t) =
      (1 / 2) * (∑ j : Fin 3, ∫ x : R3, ‖pdc j (s.u t) x‖ ^ 2) +
      (1 / 6) * (∫ x : R3, ‖s.u t x‖ ^ 6) := by
    unfold NLSCritical.energy
    change ∫ x : R3, (1 / 2) * (∑ j : Fin 3, ‖pdc j (s.u t) x‖ ^ 2) + (1 / 6) * ‖s.u t x‖ ^ 6 = _
    rw [integral_add hint_kin hint_pot, integral_const_mul, integral_const_mul,
      integral_finset_sum _ fun j _ => hint_du2 j]
  have hkin_nn : 0 ≤ ∑ j : Fin 3, ∫ x : R3, ‖pdc j (s.u t) x‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hpot_nn : 0 ≤ ∫ x : R3, ‖s.u t x‖ ^ 6 :=
    integral_nonneg fun _ => pow_nonneg (norm_nonneg _) 6
  have hEt := hE t ht
  rw [he] at hEt
  refine ⟨by linarith, hint_u2, hint_u6, hint_du2, by linarith, by linarith⟩

/- Section 2: Mass conservation -/

lemma volume_cube_R3 (x : R3) {ε : ℝ} (hε : 0 < ε) :
    volume {y : R3 | ∀ i : Fin 3, |y.ofLp i - x.ofLp i| ≤ ε} = ENNReal.ofReal (8 * ε ^ 3) := by
  have heq : {y : R3 | ∀ i : Fin 3, |y.ofLp i - x.ofLp i| ≤ ε} =
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) ''
        (Set.univ.pi fun i : Fin 3 => Icc (x.ofLp i - ε) (x.ofLp i + ε)) := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left,
      mem_Icc]
    constructor
    · intro hy
      refine ⟨y.ofLp, fun i => ?_, rfl⟩
      have := abs_le.mp (hy i); exact ⟨by linarith, by linarith⟩
    · rintro ⟨w, hw, rfl⟩ i
      have hi := hw i
      simp only [MeasurableEquiv.coe_toLp, WithLp.ofLp_toLp]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [heq, MeasurableEquiv.image_eq_preimage_symm]
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  rw [hmp.measure_preimage_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding _]
  change (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ))
    (Set.univ.pi fun i : Fin 3 => Icc (x.ofLp i - ε) (x.ofLp i + ε)) = ENNReal.ofReal (8 * ε ^ 3)
  rw [Measure.pi_pi]
  have hlen : ∀ i : Fin 3, volume (Icc (x.ofLp i - ε) (x.ofLp i + ε)) = ENNReal.ofReal (2 * ε) :=
    fun i => by rw [Real.volume_Icc]; congr 1; ring
  simp_rw [hlen]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity)]
  congr 1; ring

lemma volume_closedBall_R3_le {r : ℝ} (hr : 0 ≤ r) :
    (volume (Metric.closedBall (0 : R3) r)).toReal ≤ (2 * r) ^ 3 := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · have hsub : Metric.closedBall (0 : R3) r ⊆
        {y : R3 | ∀ i : Fin 3, |y.ofLp i - (0 : R3).ofLp i| ≤ r} := by
      intro y hy i
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      have hi : |y.ofLp i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
      simpa using hi.trans hy
    have hvol_le : volume (Metric.closedBall (0 : R3) r) ≤ ENNReal.ofReal (8 * r ^ 3) :=
      (measure_mono hsub).trans (le_of_eq (volume_cube_R3 0 hr_pos))
    calc (volume (Metric.closedBall (0 : R3) r)).toReal
        ≤ (ENNReal.ofReal (8 * r ^ 3)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
      _ = 8 * r ^ 3 := ENNReal.toReal_ofReal (by positivity)
      _ = (2 * r) ^ 3 := by ring

lemma pointwise_mass_continuity {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {t : ℝ} (ht : t ∈ Ioo (-l) l) (x : R3) :
    HasDerivAt (fun τ => rho (s.u τ) x)
      (-2 * ∑ j : Fin 3, pd j (mom (s.u t) j) x) t := by
  have hcd := sol_contDiffAt_open s ht x
  have hu_t : HasDerivAt (fun τ => s.u τ x) (deriv (s.u · x) t) t := by
    have hline : HasDerivAt (fun τ : ℝ => (τ, x)) ((1 : ℝ), (0 : R3)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact (((hcd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hline).differentiableAt).hasDerivAt
  have hrho_eq : (fun τ => rho (s.u τ) x) = fun τ => Complex.normSq (s.u τ x) := by
    ext τ; simp [rho, Complex.normSq_eq_norm_sq]
  have hderiv_rho : HasDerivAt (fun τ => rho (s.u τ) x)
      (2 * (starRingEnd ℂ (s.u t x) * deriv (s.u · x) t).re) t := by
    have hre : HasDerivAt (fun τ => (s.u τ x).re) (deriv (s.u · x) t).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hu_t
    have him : HasDerivAt (fun τ => (s.u τ x).im) (deriv (s.u · x) t).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hu_t
    have hsq : HasDerivAt (fun τ => (s.u τ x).re ^ 2 + (s.u τ x).im ^ 2)
        (2 * (s.u t x).re * (deriv (s.u · x) t).re + 2 * (s.u t x).im * (deriv (s.u · x) t).im) t := by
      have h1 : HasDerivAt (fun τ => (s.u τ x).re * (s.u τ x).re)
          ((deriv (s.u · x) t).re * (s.u t x).re + (s.u t x).re * (deriv (s.u · x) t).re) t :=
        hre.mul hre
      have h2 : HasDerivAt (fun τ => (s.u τ x).im * (s.u τ x).im)
          ((deriv (s.u · x) t).im * (s.u t x).im + (s.u t x).im * (deriv (s.u · x) t).im) t :=
        him.mul him
      have hf : (fun τ => (s.u τ x).re ^ 2 + (s.u τ x).im ^ 2) =
          fun τ => (s.u τ x).re * (s.u τ x).re + (s.u τ x).im * (s.u τ x).im := by
        ext τ; ring
      have hd : 2 * (s.u t x).re * (deriv (s.u · x) t).re + 2 * (s.u t x).im * (deriv (s.u · x) t).im =
          ((deriv (s.u · x) t).re * (s.u t x).re + (s.u t x).re * (deriv (s.u · x) t).re) +
          ((deriv (s.u · x) t).im * (s.u t x).im + (s.u t x).im * (deriv (s.u · x) t).im) := by ring
      rw [hf, hd]
      exact h1.add h2
    have hfun : (fun τ => rho (s.u τ) x) = fun τ => (s.u τ x).re ^ 2 + (s.u τ x).im ^ 2 := by
      ext τ; rw [rho, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hfun]
    convert hsq using 1
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hpde := s.solution t (Ioo_subset_Icc_self ht) x
  have hdtu : deriv (s.u · x) t =
      Complex.I * Δ (s.u t) x - Complex.I * ((‖s.u t x‖ ^ 4 : ℝ) * s.u t x) := by
    have hmul : Complex.I * deriv (s.u · x) t = (‖s.u t x‖ ^ 4 : ℂ) * s.u t x - Δ (s.u t) x :=
      eq_sub_of_add_eq hpde
    have h1 : (-Complex.I) * (Complex.I * deriv (s.u · x) t) =
        (-Complex.I) * ((‖s.u t x‖ ^ 4 : ℂ) * s.u t x - Δ (s.u t) x) := congrArg _ hmul
    rw [← mul_assoc] at h1
    simp only [neg_mul, Complex.I_mul_I, neg_neg, one_mul] at h1
    rw [h1]; push_cast; ring
  have hdiv_mom : ∀ j : Fin 3, pd j (mom (s.u t) j) x =
      (starRingEnd ℂ (s.u t x) * pdc j (pdc j (s.u t)) x).im := fun j => by
    have hu_cd := sol_contDiff_space s (Ioo_subset_Icc_self ht)
    have hdu_cd : ContDiff ℝ ∞ (pdc j (s.u t)) := contDiff_infty_fderiv_apply hu_cd (e3 j)
    have hu_d : HasFDerivAt (s.u t) (fderiv ℝ (s.u t) x) x :=
      (hu_cd.differentiable (by simp) x).hasFDerivAt
    have hconj_d : HasFDerivAt (fun y => starRingEnd ℂ (s.u t y))
        (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (s.u t) x)) x :=
      Complex.conjCLE.hasFDerivAt.comp x hu_d
    have hdu_d : HasFDerivAt (pdc j (s.u t)) (fderiv ℝ (pdc j (s.u t)) x) x :=
      (hdu_cd.differentiable (by simp) x).hasFDerivAt
    have him_d : HasFDerivAt (fun y => (starRingEnd ℂ (s.u t y) * pdc j (s.u t) y).im)
        (Complex.imCLM.comp (starRingEnd ℂ (s.u t x) • fderiv ℝ (pdc j (s.u t)) x +
          pdc j (s.u t) x • (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (s.u t) x)))) x :=
      Complex.imCLM.hasFDerivAt.comp x (hconj_d.mul hdu_d)
    change fderiv ℝ (fun y => (starRingEnd ℂ (s.u t y) * pdc j (s.u t) y).im) x (e3 j) = _
    rw [him_d.fderiv]
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, Complex.imCLM_apply,
      ContinuousLinearMap.coe_coe, Complex.conjCLE_apply, smul_eq_mul]
    have hself : (pdc j (s.u t) x * starRingEnd ℂ (pdc j (s.u t) x)).im = 0 := by
      simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    change (starRingEnd ℂ (s.u t x) * pdc j (pdc j (s.u t)) x +
      pdc j (s.u t) x * starRingEnd ℂ (pdc j (s.u t) x)).im = _
    rw [Complex.add_im, hself, add_zero]
  convert hderiv_rho using 1
  have hu2 : ContDiff ℝ 2 (s.u t) :=
    (sol_contDiff_space s (Ioo_subset_Icc_self ht)).of_le (WithTop.coe_le_coe.mpr le_top)
  rw [hdtu, laplacian_eq_sum_pdc hu2 x]
  simp_rw [hdiv_mom]
  rw [mul_sub, Complex.sub_re]
  have hnl : (starRingEnd ℂ (s.u t x) * (Complex.I * ((‖s.u t x‖ ^ 4 : ℝ) * s.u t x))).re = 0 := by
    have hre : starRingEnd ℂ (s.u t x) * (Complex.I * ((‖s.u t x‖ ^ 4 : ℝ) * s.u t x)) =
        Complex.I * (((‖s.u t x‖ ^ 4 : ℝ) * ‖s.u t x‖ ^ 2 : ℝ) : ℂ) := by
      have hmul : starRingEnd ℂ (s.u t x) * s.u t x = ((‖s.u t x‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc starRingEnd ℂ (s.u t x) * (Complex.I * ((‖s.u t x‖ ^ 4 : ℝ) * s.u t x))
          = Complex.I * ((‖s.u t x‖ ^ 4 : ℝ) * (starRingEnd ℂ (s.u t x) * s.u t x)) := by ring
        _ = Complex.I * (((‖s.u t x‖ ^ 4 : ℝ) * ‖s.u t x‖ ^ 2 : ℝ) : ℂ) := by
          rw [hmul]; push_cast; ring
    rw [hre, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hnl, sub_zero]
  have hlin : (starRingEnd ℂ (s.u t x) * (Complex.I * ∑ j : Fin 3, pdc j (pdc j (s.u t)) x)).re =
      - ∑ j : Fin 3, (starRingEnd ℂ (s.u t x) * pdc j (pdc j (s.u t)) x).im := by
    rw [Finset.mul_sum, Finset.mul_sum, Complex.re_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : starRingEnd ℂ (s.u t x) * (Complex.I * pdc j (pdc j (s.u t)) x) =
        Complex.I * (starRingEnd ℂ (s.u t x) * pdc j (pdc j (s.u t)) x) := by ring
    rw [h1, Complex.I_mul_re]
  rw [hlin]; ring

/- Continuity and differentiation of compactly supported smooth integrals in time -/

lemma continuousOn_integral_compact {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} {l : ℝ} {K : Set E} (hK_comp : IsCompact K)
    (hK_meas : MeasurableSet K) (hK_fin : μ K ≠ ⊤)
    {F : ℝ → E → ℝ} (hF_cont : ContinuousOn (Function.uncurry F) (Icc (-l) l ×ˢ univ))
    (hsupp : ∀ t ∈ Icc (-l) l, ∀ x : E, x ∉ K → F t x = 0) :
    ContinuousOn (fun t => ∫ x : E, F t x ∂μ) (Icc (-l) l) := by
  have hcomp_IK : IsCompact (Icc (-l) l ×ˢ K) := isCompact_Icc.prod hK_comp
  obtain ⟨M, hM⟩ := hcomp_IK.exists_bound_of_continuousOn
    (hF_cont.mono (Set.prod_mono Subset.rfl (subset_univ _)))
  let bound : E → ℝ := Set.indicator K (fun _ => max M 0)
  have hbound_int : Integrable bound μ :=
    (integrableOn_const (hs := hK_fin)).integrable_indicator hK_meas
  refine MeasureTheory.continuousOn_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
  · intro t ht
    have hc : Continuous (F t) := continuousOn_univ.mp
      (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x _ => ⟨ht, mem_univ x⟩))
    exact hc.aestronglyMeasurable
  · intro t ht
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ K
    · simp only [bound, Set.indicator_of_mem hx]
      exact (hM (t, x) ⟨ht, hx⟩).trans (le_max_left M 0)
    · simp only [bound, Set.indicator_of_notMem hx, hsupp t ht x hx, norm_zero, le_refl]
  · refine Eventually.of_forall fun x => ?_
    exact hF_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨ht, mem_univ x⟩)

lemma hasDerivAt_integral_compact {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} {l : ℝ} {K : Set E} (hK_comp : IsCompact K)
    (hK_meas : MeasurableSet K) (hK_fin : μ K ≠ ⊤)
    {F F' : ℝ → E → ℝ}
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc (-l) l ×ˢ univ))
    (hF'_cont : ContinuousOn (Function.uncurry F') (Icc (-l) l ×ˢ univ))
    (hsupp : ∀ t ∈ Icc (-l) l, ∀ x : E, x ∉ K → F t x = 0 ∧ F' t x = 0)
    (hderiv : ∀ t ∈ Ioo (-l) l, ∀ x : E, HasDerivAt (fun τ => F τ x) (F' t x) t)
    {t : ℝ} (ht : t ∈ Ioo (-l) l) :
    HasDerivAt (fun τ => ∫ x : E, F τ x ∂μ) (∫ x : E, F' t x ∂μ) t := by
  let δ : ℝ := min (t - (-l)) (l - t) / 2
  have hδ : 0 < δ := div_pos (lt_min (by linarith [ht.1]) (by linarith [ht.2])) two_pos
  have hball_sub : Metric.ball t δ ⊆ Ioo (-l) l := by
    intro τ hτ
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hτ
    have h1 : δ ≤ (t - (-l)) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have h2 : δ ≤ (l - t) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    exact ⟨by linarith, by linarith⟩
  have hcb_sub : Metric.closedBall t δ ⊆ Icc (-l) l := by
    intro τ hτ
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hτ
    have h1 : δ ≤ (t - (-l)) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have h2 : δ ≤ (l - t) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    exact ⟨by linarith, by linarith⟩
  have hcomp_K : IsCompact (Metric.closedBall t δ ×ˢ K) := (isCompact_closedBall t δ).prod hK_comp
  obtain ⟨M, hM⟩ := hcomp_K.exists_bound_of_continuousOn
    (hF'_cont.mono (Set.prod_mono hcb_sub (subset_univ _)))
  let bound : E → ℝ := Set.indicator K (fun _ => max M 0)
  have hbound_int : Integrable bound μ :=
    (integrableOn_const (hs := hK_fin)).integrable_indicator hK_meas
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t hδ)
    (F := F) (F' := F') (bound := bound) ?_ ?_ ?_ ?_ hbound_int ?_).2
  · refine Filter.eventually_of_mem (Metric.ball_mem_nhds t hδ) fun τ hτ => ?_
    have hc : Continuous (F τ) := continuousOn_univ.mp
      (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x _ => ⟨Ioo_subset_Icc_self (hball_sub hτ), mem_univ x⟩))
    exact hc.aestronglyMeasurable
  · have hc : Continuous (F t) := continuousOn_univ.mp
      (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x _ => ⟨Ioo_subset_Icc_self ht, mem_univ x⟩))
    obtain ⟨M0, hM0⟩ := hK_comp.exists_bound_of_continuousOn hc.continuousOn
    let b0 : E → ℝ := Set.indicator K (fun _ => max M0 0)
    have hb0 : Integrable b0 μ :=
      (integrableOn_const (hs := hK_fin)).integrable_indicator hK_meas
    refine hb0.mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ K
    · simp only [b0, Set.indicator_of_mem hx]
      exact (hM0 x hx).trans (le_max_left _ _)
    · simp only [b0, Set.indicator_of_notMem hx, (hsupp t (Ioo_subset_Icc_self ht) x hx).1,
        norm_zero, le_refl]
  · have hc : Continuous (F' t) := continuousOn_univ.mp
      (hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x _ => ⟨Ioo_subset_Icc_self ht, mem_univ x⟩))
    exact hc.aestronglyMeasurable
  · refine Eventually.of_forall fun x τ hτ => ?_
    have hτ_cb : τ ∈ Metric.closedBall t δ := Metric.ball_subset_closedBall hτ
    by_cases hx : x ∈ K
    · simp only [bound, Set.indicator_of_mem hx]
      exact (hM (τ, x) ⟨hτ_cb, hx⟩).trans (le_max_left _ _)
    · simp only [bound, Set.indicator_of_notMem hx,
        (hsupp τ (hcb_sub hτ_cb) x hx).2, norm_zero, le_refl]
  · refine Eventually.of_forall fun x τ hτ => hderiv τ (hball_sub hτ) x

lemma mass_conservation {l : ℝ} (hl : 0 < l) (s : NLSCritical.LocalSchwartzSolution l)
    {E : ℝ} (hE : ∀ t ∈ Icc (-l) l, NLSCritical.energy (s.u t) ≤ E)
    {t : ℝ} (ht : t ∈ Icc (-l) l) :
    ∫ x : R3, ‖s.u t x‖ ^ 2 = ∫ x : R3, ‖s.u 0 x‖ ^ 2 := by
  obtain ⟨Mχ, hMχ_pos, hMχ⟩ := cutoffFun_pd_bounds
  have h0_mem : (0 : ℝ) ∈ Icc (-l) l := ⟨by linarith, by linarith⟩
  have hE0 : 0 ≤ E := (energy_components_le s hE h0_mem).1
  have hu_cd : ContDiffOn ℝ ∞ (Function.uncurry s.u) (Icc (-l) l ×ˢ univ) := s.smooth
  have hdu_cd : ∀ j : Fin 3, ContDiffOn ℝ ∞
      (fun p : ℝ × R3 => pdc j (s.u p.1) p.2) (Icc (-l) l ×ˢ univ) := fun j =>
    contDiffOn_spatial_pdc hl hu_cd j
  have hdu2_cd : ∀ j : Fin 3, ContDiffOn ℝ ∞
      (fun p : ℝ × R3 => pdc j (pdc j (s.u p.1)) p.2) (Icc (-l) l ×ˢ univ) := fun j =>
    contDiffOn_spatial_pdc hl (hdu_cd j) j
  have hmom_cont : ∀ j : Fin 3, ContinuousOn (fun p : ℝ × R3 => mom (s.u p.1) j p.2)
      (Icc (-l) l ×ˢ univ) := fun j => by
    have h1 : ContinuousOn (fun p : ℝ × R3 => starRingEnd ℂ (s.u p.1 p.2)) (Icc (-l) l ×ˢ univ) :=
      Complex.conjCLE.continuous.comp_continuousOn hu_cd.continuousOn
    have h2 : ContinuousOn (fun p : ℝ × R3 => pdc j (s.u p.1) p.2) (Icc (-l) l ×ˢ univ) :=
      (hdu_cd j).continuousOn
    exact Complex.continuous_im.comp_continuousOn (h1.mul h2)
  have hdmom_cont : ContinuousOn (fun p : ℝ × R3 =>
      -2 * ∑ j : Fin 3, (starRingEnd ℂ (s.u p.1 p.2) * pdc j (pdc j (s.u p.1)) p.2).im)
      (Icc (-l) l ×ˢ univ) := by
    refine continuousOn_const.mul (continuousOn_finset_sum _ fun j _ => ?_)
    have h1 : ContinuousOn (fun p : ℝ × R3 => starRingEnd ℂ (s.u p.1 p.2)) (Icc (-l) l ×ˢ univ) :=
      Complex.conjCLE.continuous.comp_continuousOn hu_cd.continuousOn
    exact Complex.continuous_im.comp_continuousOn (h1.mul (hdu2_cd j).continuousOn)
  have hrho_cont : ContinuousOn (fun p : ℝ × R3 => rho (s.u p.1) p.2) (Icc (-l) l ×ˢ univ) :=
    (hu_cd.continuousOn.norm).pow 2
  -- Define cutoff mass M_R(τ) and its derivative M_R'(τ)
  let MR : ℝ → ℝ → ℝ := fun R τ => ∫ x : R3, cutoffFun R x * rho (s.u τ) x
  let dMR : ℝ → ℝ → ℝ := fun R τ =>
    2 * ∑ j : Fin 3, ∫ x : R3, pd j (cutoffFun R) x * mom (s.u τ) j x
  have hMR_cont : ∀ R > 0, ContinuousOn (MR R) (Icc (-l) l) := fun R hR =>
    continuousOn_integral_compact (isCompact_closedBall (0 : R3) (2 * R))
      measurableSet_closedBall measure_closedBall_lt_top.ne
      (((contDiff_cutoffFun R).continuous.comp continuous_snd).continuousOn.mul hrho_cont)
      (fun τ _ x hx => by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
        rw [cutoffFun_eq_zero_of_le_norm hR hx.le, zero_mul])
  have hdMR_cont : ∀ R > 0, ContinuousOn (dMR R) (Icc (-l) l) := fun R hR => by
    refine continuousOn_const.mul (continuousOn_finset_sum _ fun j _ => ?_)
    have hpd_cont : Continuous (pd j (cutoffFun R)) :=
      (contDiff_infty_fderiv_apply (contDiff_cutoffFun R) (e3 j)).continuous
    exact continuousOn_integral_compact (isCompact_closedBall (0 : R3) (2 * R))
      measurableSet_closedBall measure_closedBall_lt_top.ne
      ((hpd_cont.comp continuous_snd).continuousOn.mul (hmom_cont j))
      (fun τ _ x hx => by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
        rw [pd_cutoffFun_eq_zero_of_not_annulus hR j (Or.inr hx), zero_mul])
  have hMR_deriv : ∀ R > 0, ∀ τ ∈ Ioo (-l) l, HasDerivAt (MR R) (dMR R τ) τ := fun R hR τ hτ => by
    let F : ℝ → R3 → ℝ := fun σ x => cutoffFun R x * rho (s.u σ) x
    let F' : ℝ → R3 → ℝ := fun σ x =>
      cutoffFun R x * (-2 * ∑ j : Fin 3, (starRingEnd ℂ (s.u σ x) * pdc j (pdc j (s.u σ)) x).im)
    have hdiv_eq : ∀ σ ∈ Ioo (-l) l, ∀ x : R3,
        F' σ x = cutoffFun R x * (-2 * ∑ j : Fin 3, pd j (mom (s.u σ) j) x) := fun σ hσ x => by
      dsimp only [F']
      congr 2
      refine Finset.sum_congr rfl fun j _ => ?_
      have hu_s := sol_contDiff_space s (Ioo_subset_Icc_self hσ)
      have hdu_s : ContDiff ℝ ∞ (pdc j (s.u σ)) := contDiff_infty_fderiv_apply hu_s (e3 j)
      have hu_d := (hu_s.differentiable (by simp) x).hasFDerivAt
      have hconj_d := Complex.conjCLE.hasFDerivAt.comp x hu_d
      have hdu_d := (hdu_s.differentiable (by simp) x).hasFDerivAt
      have him_d : HasFDerivAt (fun y => (starRingEnd ℂ (s.u σ y) * pdc j (s.u σ) y).im)
          (Complex.imCLM.comp (starRingEnd ℂ (s.u σ x) • fderiv ℝ (pdc j (s.u σ)) x +
            pdc j (s.u σ) x • (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (s.u σ) x)))) x :=
        Complex.imCLM.hasFDerivAt.comp x (hconj_d.mul hdu_d)
      symm
      change fderiv ℝ (fun y => (starRingEnd ℂ (s.u σ y) * pdc j (s.u σ) y).im) x (e3 j) = _
      rw [him_d.fderiv]
      simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, Complex.imCLM_apply,
        ContinuousLinearMap.coe_coe, Complex.conjCLE_apply, smul_eq_mul]
      have hself : (pdc j (s.u σ) x * starRingEnd ℂ (pdc j (s.u σ) x)).im = 0 := by
        simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
      change (starRingEnd ℂ (s.u σ x) * pdc j (pdc j (s.u σ)) x +
        pdc j (s.u σ) x * starRingEnd ℂ (pdc j (s.u σ) x)).im = _
      rw [Complex.add_im, hself, add_zero]
    have hF_c : ContinuousOn (Function.uncurry F) (Icc (-l) l ×ˢ univ) :=
      ((contDiff_cutoffFun R).continuous.comp continuous_snd).continuousOn.mul hrho_cont
    have hF'_c : ContinuousOn (Function.uncurry F') (Icc (-l) l ×ˢ univ) :=
      ((contDiff_cutoffFun R).continuous.comp continuous_snd).continuousOn.mul hdmom_cont
    have hd1 : HasDerivAt (MR R) (∫ x : R3, F' τ x) τ :=
      hasDerivAt_integral_compact (isCompact_closedBall (0 : R3) (2 * R))
        measurableSet_closedBall measure_closedBall_lt_top.ne
        hF_c hF'_c
        (fun σ _ x hx => by
          rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
          have hz := cutoffFun_eq_zero_of_le_norm hR hx.le
          exact ⟨by simp [F, hz], by simp [F', hz]⟩)
        (fun σ hσ x => by
          rw [hdiv_eq σ hσ x]
          exact (pointwise_mass_continuity s hσ x).const_mul (cutoffFun R x))
        hτ
    have hint_eq : ∫ x : R3, F' τ x = dMR R τ := by
      have hrewrite : (fun x : R3 => F' τ x) =
          fun x : R3 => -2 * ∑ j : Fin 3, cutoffFun R x * pd j (mom (s.u τ) j) x := by
        ext x; rw [hdiv_eq τ hτ x, ← mul_assoc, mul_comm (cutoffFun R x) (-2), mul_assoc,
          Finset.mul_sum]
      rw [hrewrite, integral_const_mul]
      have hu_s := sol_contDiff_space s (Ioo_subset_Icc_self hτ)
      have hmom_cd : ∀ j : Fin 3, ContDiff ℝ 1 (mom (s.u τ) j) := fun j => by
        have h1 : ContDiff ℝ ∞ (fun y => starRingEnd ℂ (s.u τ y)) :=
          Complex.conjCLE.contDiff.comp hu_s
        have h2 : ContDiff ℝ ∞ (pdc j (s.u τ)) := contDiff_infty_fderiv_apply hu_s (e3 j)
        exact (Complex.imCLM.contDiff.comp (h1.mul h2)).of_le (by simp)
      have hint_term : ∀ j : Fin 3, Integrable (fun x : R3 => cutoffFun R x * pd j (mom (s.u τ) j) x) volume :=
        fun j => by
          have hc : Continuous (pd j (mom (s.u τ) j)) :=
            ((hmom_cd j).continuous_fderiv (by simp)).clm_apply continuous_const
          exact ((contDiff_cutoffFun R).continuous.mul hc).integrable_of_hasCompactSupport
            (hasCompactSupport_cutoffFun hR).mul_right
      rw [integral_finset_sum _ fun j _ => hint_term j]
      have hibp : ∀ j : Fin 3, ∫ x : R3, cutoffFun R x * pd j (mom (s.u τ) j) x =
          - ∫ x : R3, pd j (cutoffFun R) x * mom (s.u τ) j x := fun j =>
        ibp_coord_real ((contDiff_cutoffFun R).of_le (by simp))
          (hasCompactSupport_cutoffFun hR) (hmom_cd j) j
      simp_rw [hibp, Finset.sum_neg_distrib]
      dsimp only [dMR]; ring
    rwa [hint_eq] at hd1
  -- Uniform bound |dMR R τ| ≤ Mχ * (8 * E + 128) for all R > 0 and τ ∈ Icc (-l) l
  have hdMR_unif : ∀ R > 0, ∀ τ ∈ Icc (-l) l, |dMR R τ| ≤ Mχ * (8 * E + 128) := by
    intro R hR τ hτ
    obtain ⟨_, hint_u2, hint_u6, hint_du2, hkin_le, hpot_le⟩ := energy_components_le s hE hτ
    have hmom_le : ∀ j : Fin 3, ∀ x : R3, |mom (s.u τ) j x| ≤ ‖s.u τ x‖ * ‖pdc j (s.u τ) x‖ := by
      intro j x
      calc |mom (s.u τ) j x|
          ≤ ‖starRingEnd ℂ (s.u τ x) * pdc j (s.u τ) x‖ := Complex.abs_im_le_norm _
        _ = ‖s.u τ x‖ * ‖pdc j (s.u τ) x‖ := by rw [norm_mul, Complex.norm_conj]
    have hterm_le : ∀ j : Fin 3,
        |∫ x : R3, pd j (cutoffFun R) x * mom (s.u τ) j x| ≤
          Mχ * ((1 / 6) * ∫ x : R3, ‖s.u τ x‖ ^ 6) + Mχ * (64 / 3) +
          (Mχ / 2) * ∫ x : R3, ‖pdc j (s.u τ) x‖ ^ 2 := by
      intro j
      let B : Set R3 := Metric.closedBall (0 : R3) (2 * R)
      have hint_ind : Integrable (Set.indicator B (fun _ : R3 => (1 / (3 * R ^ 3) : ℝ))) volume :=
        (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
          measurableSet_closedBall
      have hint_dom : Integrable (fun x : R3 =>
          Mχ * ((1 / 6) * ‖s.u τ x‖ ^ 6 + Set.indicator B (fun _ => 1 / (3 * R ^ 3)) x +
            (1 / 2) * ‖pdc j (s.u τ) x‖ ^ 2)) volume :=
        (((hint_u6.const_mul (1 / 6)).add hint_ind).add ((hint_du2 j).const_mul (1 / 2))).const_mul Mχ
      have hpw : ∀ x : R3, ‖pd j (cutoffFun R) x * mom (s.u τ) j x‖ ≤
          Mχ * ((1 / 6) * ‖s.u τ x‖ ^ 6 + Set.indicator B (fun _ => 1 / (3 * R ^ 3)) x +
            (1 / 2) * ‖pdc j (s.u τ) x‖ ^ 2) := fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        by_cases hx : x ∈ B
        · have hpd_le : |pd j (cutoffFun R) x| ≤ Mχ / R := (hMχ R hR j j j x).1
          have ha : 0 ≤ ‖s.u τ x‖ := norm_nonneg _
          have hb : 0 ≤ ‖pdc j (s.u τ) x‖ := norm_nonneg _
          have hcs : (1 / R) * (‖s.u τ x‖ * ‖pdc j (s.u τ) x‖) ≤
              (1 / 2) * (‖s.u τ x‖ ^ 2 / R ^ 2) + (1 / 2) * ‖pdc j (s.u τ) x‖ ^ 2 := by
            have hsq : 0 ≤ (‖s.u τ x‖ / R - ‖pdc j (s.u τ) x‖) ^ 2 := sq_nonneg _
            have hexp : (‖s.u τ x‖ / R - ‖pdc j (s.u τ) x‖) ^ 2 =
                ‖s.u τ x‖ ^ 2 / R ^ 2 - 2 * ((1 / R) * (‖s.u τ x‖ * ‖pdc j (s.u τ) x‖)) +
                  ‖pdc j (s.u τ) x‖ ^ 2 := by field_simp; ring
            linarith
          have hyoung : ‖s.u τ x‖ ^ 2 / R ^ 2 ≤ (1 / 3) * ‖s.u τ x‖ ^ 6 + 2 / (3 * R ^ 3) := by
            have hpoly : 0 ≤ (R * ‖s.u τ x‖ ^ 2 - 1) ^ 2 * (R * ‖s.u τ x‖ ^ 2 + 2) :=
              mul_nonneg (sq_nonneg _) (by positivity)
            have hR3 : 0 < 3 * R ^ 3 := by positivity
            have hrew : (1 / 3) * ‖s.u τ x‖ ^ 6 + 2 / (3 * R ^ 3) - ‖s.u τ x‖ ^ 2 / R ^ 2 =
                (R * ‖s.u τ x‖ ^ 2 - 1) ^ 2 * (R * ‖s.u τ x‖ ^ 2 + 2) / (3 * R ^ 3) := by
              field_simp; ring
            have hnn : 0 ≤ (1 / 3) * ‖s.u τ x‖ ^ 6 + 2 / (3 * R ^ 3) - ‖s.u τ x‖ ^ 2 / R ^ 2 := by
              rw [hrew]; exact div_nonneg hpoly hR3.le
            linarith
          simp only [Set.indicator_of_mem hx]
          calc |pd j (cutoffFun R) x| * |mom (s.u τ) j x|
              ≤ (Mχ / R) * (‖s.u τ x‖ * ‖pdc j (s.u τ) x‖) :=
                mul_le_mul hpd_le (hmom_le j x) (abs_nonneg _) (div_nonneg hMχ_pos.le hR.le)
            _ = Mχ * ((1 / R) * (‖s.u τ x‖ * ‖pdc j (s.u τ) x‖)) := by ring
            _ ≤ Mχ * ((1 / 2) * (‖s.u τ x‖ ^ 2 / R ^ 2) + (1 / 2) * ‖pdc j (s.u τ) x‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hcs hMχ_pos.le
            _ ≤ Mχ * ((1 / 6) * ‖s.u τ x‖ ^ 6 + 1 / (3 * R ^ 3) + (1 / 2) * ‖pdc j (s.u τ) x‖ ^ 2) := by
                have hhalf : (1 / 2 : ℝ) * (2 / (3 * R ^ 3)) = 1 / (3 * R ^ 3) := by ring
                have hstep : (1 / 2) * (‖s.u τ x‖ ^ 2 / R ^ 2) ≤ (1 / 6) * ‖s.u τ x‖ ^ 6 + 1 / (3 * R ^ 3) := by
                  linarith
                exact mul_le_mul_of_nonneg_left (by linarith) hMχ_pos.le
        · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
          rw [pd_cutoffFun_eq_zero_of_not_annulus hR j (Or.inr hx), abs_zero, zero_mul]
          have h1 : 0 ≤ Set.indicator B (fun _ : R3 => (1 / (3 * R ^ 3) : ℝ)) x :=
            Set.indicator_nonneg (fun _ _ => by positivity) x
          have h2 : 0 ≤ (1 / 6 : ℝ) * ‖s.u τ x‖ ^ 6 := by positivity
          have h3 : 0 ≤ (1 / 2 : ℝ) * ‖pdc j (s.u τ) x‖ ^ 2 := by positivity
          exact mul_nonneg hMχ_pos.le (by linarith)
      have hvol : ∫ x : R3, Set.indicator B (fun _ => (1 / (3 * R ^ 3) : ℝ)) x ≤ 64 / 3 := by
        rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
        have hv := volume_closedBall_R3_le (r := 2 * R) (by linarith)
        have hcalc : (2 * (2 * R)) ^ 3 * (1 / (3 * R ^ 3)) = 64 / 3 := by field_simp; ring
        calc (volume B).toReal * (1 / (3 * R ^ 3))
            ≤ (2 * (2 * R)) ^ 3 * (1 / (3 * R ^ 3)) :=
              mul_le_mul_of_nonneg_right hv (by positivity)
          _ = 64 / 3 := hcalc
      calc |∫ x : R3, pd j (cutoffFun R) x * mom (s.u τ) j x|
          = ‖∫ x : R3, pd j (cutoffFun R) x * mom (s.u τ) j x‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ x : R3, ‖pd j (cutoffFun R) x * mom (s.u τ) j x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x : R3, Mχ * ((1 / 6) * ‖s.u τ x‖ ^ 6 + Set.indicator B (fun _ => 1 / (3 * R ^ 3)) x +
              (1 / 2) * ‖pdc j (s.u τ) x‖ ^ 2) :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hint_dom
              (Eventually.of_forall hpw)
        _ = Mχ * ((1 / 6) * (∫ x : R3, ‖s.u τ x‖ ^ 6) +
              (∫ x : R3, Set.indicator B (fun _ => (1 / (3 * R ^ 3) : ℝ)) x) +
              (1 / 2) * (∫ x : R3, ‖pdc j (s.u τ) x‖ ^ 2)) := by
            have h12 : Integrable (fun x : R3 => (1 / 6) * ‖s.u τ x‖ ^ 6 +
                Set.indicator B (fun _ => (1 / (3 * R ^ 3) : ℝ)) x) volume :=
              (hint_u6.const_mul (1 / 6)).add hint_ind
            rw [integral_const_mul, integral_add h12 ((hint_du2 j).const_mul (1 / 2)),
              integral_add (hint_u6.const_mul (1 / 6)) hint_ind, integral_const_mul, integral_const_mul]
        _ ≤ Mχ * ((1 / 6) * ∫ x : R3, ‖s.u τ x‖ ^ 6) + Mχ * (64 / 3) +
              (Mχ / 2) * ∫ x : R3, ‖pdc j (s.u τ) x‖ ^ 2 := by
            nlinarith [hMχ_pos]
    calc |dMR R τ|
        = 2 * |∑ j : Fin 3, ∫ x : R3, pd j (cutoffFun R) x * mom (s.u τ) j x| := by
          dsimp only [dMR]; rw [abs_mul, abs_of_pos two_pos]
      _ ≤ 2 * ∑ j : Fin 3, |∫ x : R3, pd j (cutoffFun R) x * mom (s.u τ) j x| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) zero_le_two
      _ ≤ 2 * ∑ j : Fin 3, (Mχ * ((1 / 6) * ∫ x : R3, ‖s.u τ x‖ ^ 6) + Mχ * (64 / 3) +
            (Mχ / 2) * ∫ x : R3, ‖pdc j (s.u τ) x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hterm_le j) zero_le_two
      _ = Mχ * (∫ x : R3, ‖s.u τ x‖ ^ 6) + 128 * Mχ +
            Mχ * ∑ j : Fin 3, ∫ x : R3, ‖pdc j (s.u τ) x‖ ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
          push_cast; ring
      _ ≤ Mχ * (6 * E) + 128 * Mχ + Mχ * (2 * E) := by nlinarith [hMχ_pos]
      _ = Mχ * (8 * E + 128) := by ring
  -- Pointwise limit dMR (n+1) τ → 0 for each τ ∈ Icc (-l) l
  have hdMR_tendsto : ∀ τ ∈ Icc (-l) l,
      Tendsto (fun n : ℕ => |dMR ((n : ℝ) + 1) τ|) atTop (𝓝 0) := by
    intro τ hτ
    obtain ⟨_, hint_u2, _, hint_du2, hkin_le, _⟩ := energy_components_le s hE hτ
    have hbound : ∀ n : ℕ, |dMR ((n : ℝ) + 1) τ| ≤
        (Mχ * (3 * (∫ x : R3, ‖s.u τ x‖ ^ 2) + 2 * E)) / ((n : ℝ) + 1) := by
      intro n
      set R : ℝ := (n : ℝ) + 1
      have hR : 0 < R := by positivity
      have hterm : ∀ j : Fin 3, |∫ x : R3, pd j (cutoffFun R) x * mom (s.u τ) j x| ≤
          (Mχ / (2 * R)) * ((∫ x : R3, ‖s.u τ x‖ ^ 2) + ∫ x : R3, ‖pdc j (s.u τ) x‖ ^ 2) := by
        intro j
        have hint_dom : Integrable (fun x : R3 =>
            (Mχ / (2 * R)) * (‖s.u τ x‖ ^ 2 + ‖pdc j (s.u τ) x‖ ^ 2)) volume :=
          (hint_u2.add (hint_du2 j)).const_mul _
        have hpw : ∀ x : R3, ‖pd j (cutoffFun R) x * mom (s.u τ) j x‖ ≤
            (Mχ / (2 * R)) * (‖s.u τ x‖ ^ 2 + ‖pdc j (s.u τ) x‖ ^ 2) := fun x => by
          rw [Real.norm_eq_abs, abs_mul]
          have hpd_le : |pd j (cutoffFun R) x| ≤ Mχ / R := (hMχ R hR j j j x).1
          have hmom_le : |mom (s.u τ) j x| ≤ ‖s.u τ x‖ * ‖pdc j (s.u τ) x‖ := by
            calc |mom (s.u τ) j x|
                ≤ ‖starRingEnd ℂ (s.u τ x) * pdc j (s.u τ) x‖ := Complex.abs_im_le_norm _
              _ = ‖s.u τ x‖ * ‖pdc j (s.u τ) x‖ := by rw [norm_mul, Complex.norm_conj]
          have hamgm : ‖s.u τ x‖ * ‖pdc j (s.u τ) x‖ ≤ (1 / 2) * (‖s.u τ x‖ ^ 2 + ‖pdc j (s.u τ) x‖ ^ 2) := by
            nlinarith [sq_nonneg (‖s.u τ x‖ - ‖pdc j (s.u τ) x‖)]
          calc |pd j (cutoffFun R) x| * |mom (s.u τ) j x|
              ≤ (Mχ / R) * ((1 / 2) * (‖s.u τ x‖ ^ 2 + ‖pdc j (s.u τ) x‖ ^ 2)) :=
                mul_le_mul hpd_le (hmom_le.trans hamgm) (abs_nonneg _) (div_nonneg hMχ_pos.le hR.le)
            _ = (Mχ / (2 * R)) * (‖s.u τ x‖ ^ 2 + ‖pdc j (s.u τ) x‖ ^ 2) := by ring
        calc |∫ x : R3, pd j (cutoffFun R) x * mom (s.u τ) j x|
            = ‖∫ x : R3, pd j (cutoffFun R) x * mom (s.u τ) j x‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ x : R3, ‖pd j (cutoffFun R) x * mom (s.u τ) j x‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ x : R3, (Mχ / (2 * R)) * (‖s.u τ x‖ ^ 2 + ‖pdc j (s.u τ) x‖ ^ 2) :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hint_dom
                (Eventually.of_forall hpw)
          _ = (Mχ / (2 * R)) * ((∫ x : R3, ‖s.u τ x‖ ^ 2) + ∫ x : R3, ‖pdc j (s.u τ) x‖ ^ 2) := by
              rw [integral_const_mul, integral_add hint_u2 (hint_du2 j)]
      calc |dMR R τ|
          = 2 * |∑ j : Fin 3, ∫ x : R3, pd j (cutoffFun R) x * mom (s.u τ) j x| := by
            dsimp only [dMR]; rw [abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * ∑ j : Fin 3, |∫ x : R3, pd j (cutoffFun R) x * mom (s.u τ) j x| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) zero_le_two
        _ ≤ 2 * ∑ j : Fin 3, (Mχ / (2 * R)) * ((∫ x : R3, ‖s.u τ x‖ ^ 2) + ∫ x : R3, ‖pdc j (s.u τ) x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hterm j) zero_le_two
        _ = (Mχ / R) * (3 * (∫ x : R3, ‖s.u τ x‖ ^ 2) + ∑ j : Fin 3, ∫ x : R3, ‖pdc j (s.u τ) x‖ ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
        _ ≤ (Mχ / R) * (3 * (∫ x : R3, ‖s.u τ x‖ ^ 2) + 2 * E) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hMχ_pos.le hR.le)
        _ = (Mχ * (3 * (∫ x : R3, ‖s.u τ x‖ ^ 2) + 2 * E)) / R := by ring
    refine squeeze_zero (fun _ => abs_nonneg _) hbound ?_
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [div_eq_mul_inv] using hinv.const_mul (Mχ * (3 * (∫ x : R3, ‖s.u τ x‖ ^ 2) + 2 * E))
  -- Integrate dMR on Icc (-l) l via FTC and apply DCT
  have hdiff_le : ∀ n : ℕ, |MR ((n : ℝ) + 1) t - MR ((n : ℝ) + 1) 0| ≤
      ∫ τ in Icc (-l) l, |dMR ((n : ℝ) + 1) τ| := by
    intro n
    set R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := by positivity
    have hd_int : IntervalIntegrable (dMR R) volume (-l) l :=
      (hdMR_cont R hR).intervalIntegrable_of_Icc (by linarith)
    have hftc : ∀ a b : ℝ, -l ≤ a → a ≤ b → b ≤ l →
        MR R b - MR R a = ∫ τ in a..b, dMR R τ := fun a b ha hab hb => by
      have hsub_icc : Icc a b ⊆ Icc (-l) l := fun x hx => ⟨ha.trans hx.1, hx.2.trans hb⟩
      have hsub_ioo : Ioo a b ⊆ Ioo (-l) l := fun x hx => ⟨lt_of_le_of_lt ha hx.1, lt_of_lt_of_le hx.2 hb⟩
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
        ((hMR_cont R hR).mono hsub_icc) (fun τ hτ => hMR_deriv R hR τ (hsub_ioo hτ))
        (hd_int.mono_set (by rw [uIcc_of_le hab, uIcc_of_le (by linarith)]; exact hsub_icc))).symm
    have habs_int : IntegrableOn (fun τ => |dMR R τ|) (Icc (-l) l) volume :=
      (hdMR_cont R hR).abs.integrableOn_Icc
    rcases le_total 0 t with ht0 | ht0
    · rw [hftc 0 t (by linarith) ht0 ht.2, intervalIntegral.integral_of_le ht0]
      calc |∫ τ in Ioc 0 t, dMR R τ|
          = ‖∫ τ in Ioc 0 t, dMR R τ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ τ in Ioc 0 t, |dMR R τ| := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun τ => dMR R τ)
        _ ≤ ∫ τ in Icc (-l) l, |dMR R τ| :=
            setIntegral_mono_set habs_int (Eventually.of_forall fun _ => abs_nonneg _)
              (Eventually.of_forall fun τ hτ => ⟨by linarith [hτ.1], hτ.2.trans ht.2⟩)
    · rw [← abs_neg, neg_sub, hftc t 0 ht.1 ht0 (by linarith), intervalIntegral.integral_of_le ht0]
      calc |∫ τ in Ioc t 0, dMR R τ|
          = ‖∫ τ in Ioc t 0, dMR R τ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ τ in Ioc t 0, |dMR R τ| := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun τ => dMR R τ)
        _ ≤ ∫ τ in Icc (-l) l, |dMR R τ| :=
            setIntegral_mono_set habs_int (Eventually.of_forall fun _ => abs_nonneg _)
              (Eventually.of_forall fun τ hτ => ⟨ht.1.trans hτ.1.le, by linarith [hτ.2]⟩)
  have hint_zero : Tendsto (fun n : ℕ => ∫ τ in Icc (-l) l, |dMR ((n : ℝ) + 1) τ|) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ in Icc (-l) l, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun _ => Mχ * (8 * E + 128)) ?_ ?_ ?_ ?_
    · intro n
      exact ((hdMR_cont ((n : ℝ) + 1) (by positivity)).abs).aestronglyMeasurable measurableSet_Icc
    · exact integrableOn_const (hs := measure_Icc_lt_top.ne)
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact hdMR_unif ((n : ℝ) + 1) (by positivity) τ hτ
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      exact hdMR_tendsto τ hτ
  have hMR_lim : ∀ τ ∈ Icc (-l) l,
      Tendsto (fun n : ℕ => MR ((n : ℝ) + 1) τ) atTop (𝓝 (∫ x : R3, ‖s.u τ x‖ ^ 2)) := by
    intro τ hτ
    have hint_u2 := (energy_components_le s hE hτ).2.1
    refine tendsto_integral_of_dominated_convergence (fun x => ‖s.u τ x‖ ^ 2) ?_ hint_u2 ?_ ?_
    · intro n
      exact ((contDiff_cutoffFun _).continuous.mul
        ((sol_contDiff_space s hτ).continuous.norm.pow 2)).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun x => ?_
      rw [rho, Real.norm_of_nonneg (mul_nonneg (cutoffFun_nonneg _ _) (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) (cutoffFun_le_one _ _)
    · refine Eventually.of_forall fun x => ?_
      have hev : ∀ᶠ n : ℕ in atTop, cutoffFun ((n : ℝ) + 1) x * rho (s.u τ) x = ‖s.u τ x‖ ^ 2 := by
        obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        have hxle : ‖x‖ ≤ (n : ℝ) + 1 := by
          have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        rw [cutoffFun_eq_one_of_norm_le (by positivity) hxle, one_mul, rho]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  have hdiff_lim : Tendsto (fun n : ℕ => MR ((n : ℝ) + 1) t - MR ((n : ℝ) + 1) 0) atTop
      (𝓝 ((∫ x : R3, ‖s.u t x‖ ^ 2) - ∫ x : R3, ‖s.u 0 x‖ ^ 2)) :=
    (hMR_lim t ht).sub (hMR_lim 0 ⟨by linarith, by linarith⟩)
  have hdiff_zero : Tendsto (fun n : ℕ => |MR ((n : ℝ) + 1) t - MR ((n : ℝ) + 1) 0|) atTop (𝓝 0) :=
    squeeze_zero (fun _ => abs_nonneg _) hdiff_le hint_zero
  have habs_zero : |(∫ x : R3, ‖s.u t x‖ ^ 2) - ∫ x : R3, ‖s.u 0 x‖ ^ 2| = 0 :=
    tendsto_nhds_unique hdiff_lim.abs hdiff_zero
  exact sub_eq_zero.mp (abs_eq_zero.mp habs_zero)

/- Section 3: Regularized Morawetz weight a_eps(z) = sqrt(|z|^2 + eps^2) -/

noncomputable def rEps (ε : ℝ) (z : R3) : ℝ := Real.sqrt (‖z‖ ^ 2 + ε ^ 2)

noncomputable def gradA (ε : ℝ) (j : Fin 3) (z : R3) : ℝ := z.ofLp j / rEps ε z

noncomputable def hessA (ε : ℝ) (j k : Fin 3) (z : R3) : ℝ :=
  (if j = k then (1 : ℝ) else 0) / rEps ε z - z.ofLp j * z.ofLp k / rEps ε z ^ 3

noncomputable def lapA (ε : ℝ) (z : R3) : ℝ :=
  2 / rEps ε z + ε ^ 2 / rEps ε z ^ 3

noncomputable def negBilapA (ε : ℝ) (z : R3) : ℝ :=
  15 * ε ^ 4 / rEps ε z ^ 7

lemma rEps_pos {ε : ℝ} (hε : 0 < ε) (z : R3) : 0 < rEps ε z :=
  Real.sqrt_pos.mpr (by positivity)

lemma rEps_ge_eps {ε : ℝ} (hε : 0 < ε) (z : R3) : ε ≤ rEps ε z := by
  calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.le).symm
    _ ≤ Real.sqrt (‖z‖ ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖z‖])

lemma rEps_sq (ε : ℝ) (z : R3) : rEps ε z ^ 2 = ‖z‖ ^ 2 + ε ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma norm_sq_eq_sum_coords (z : R3) : ‖z‖ ^ 2 = ∑ j : Fin 3, z.ofLp j ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

lemma coord_abs_le_rEps {ε : ℝ} (hε : 0 < ε) (j : Fin 3) (z : R3) : |z.ofLp j| ≤ rEps ε z := by
  have h1 : z.ofLp j ^ 2 ≤ rEps ε z ^ 2 := by
    rw [rEps_sq, norm_sq_eq_sum_coords]
    have hle : z.ofLp j ^ 2 ≤ ∑ i : Fin 3, z.ofLp i ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg (z.ofLp i)) (Finset.mem_univ j)
    linarith [sq_nonneg ε]
  have h2 : |z.ofLp j| ≤ |rEps ε z| := sq_le_sq.mp h1
  rwa [abs_of_pos (rEps_pos hε z)] at h2

lemma contDiff_rEps {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (rEps ε) := by
  have hsq : ContDiff ℝ ∞ (fun z : R3 => ‖z‖ ^ 2 + ε ^ 2) :=
    (contDiff_norm_sq ℝ).add contDiff_const
  exact hsq.sqrt fun z => ne_of_gt (by positivity)

lemma pd_coord (j k : Fin 3) (z : R3) :
    pd k (fun y : R3 => y.ofLp j) z = if j = k then (1 : ℝ) else 0 := by
  have hclm : HasFDerivAt (fun y : R3 => y.ofLp j) (EuclideanSpace.proj j : R3 →L[ℝ] ℝ) z :=
    (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).hasFDerivAt
  change fderiv ℝ (fun y : R3 => y.ofLp j) z (e3 k) = _
  rw [hclm.fderiv]
  change (e3 k).ofLp j = if j = k then (1 : ℝ) else 0
  simp [e3, PiLp.single_apply]

lemma pd_rEps {ε : ℝ} (hε : 0 < ε) (j : Fin 3) (z : R3) :
    pd j (rEps ε) z = gradA ε j z := by
  have hnorm_inner : (fun y : R3 => ‖y‖ ^ 2 + ε ^ 2) =
      (fun t => inner ℝ (id t) (id t)) + fun _ => ε ^ 2 := by
    ext y; simp [real_inner_self_eq_norm_sq]
  have hsq_d : HasFDerivAt (fun y : R3 => ‖y‖ ^ 2 + ε ^ 2)
      (2 • innerSL ℝ z) z := by
    have h1 := ((hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)).add (hasFDerivAt_const (ε ^ 2) z)
    have hdiff : DifferentiableAt ℝ (fun y : R3 => ‖y‖ ^ 2 + ε ^ 2) z := by
      rw [hnorm_inner]; exact h1.differentiableAt
    have hfder : fderiv ℝ (fun y : R3 => ‖y‖ ^ 2 + ε ^ 2) z = 2 • innerSL ℝ z := by
      rw [hnorm_inner, h1.fderiv]
      ext v
      simp [two_smul, innerSL_apply_apply, real_inner_comm]
    exact hfder ▸ hdiff.hasFDerivAt
  have hsqrt_d : HasFDerivAt (rEps ε)
      ((1 / (2 * Real.sqrt (‖z‖ ^ 2 + ε ^ 2))) • (2 • innerSL ℝ z)) z :=
    (Real.hasDerivAt_sqrt (ne_of_gt (by positivity : 0 < ‖z‖ ^ 2 + ε ^ 2))).comp_hasFDerivAt z hsq_d
  change fderiv ℝ (rEps ε) z (e3 j) = _
  rw [hsqrt_d.fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  have hinner : inner ℝ z (e3 j) = z.ofLp j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [e3, dotProduct, star_trivial, EuclideanSpace.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hinner]
  dsimp only [gradA, rEps]
  have hr : 0 < Real.sqrt (‖z‖ ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  field_simp; ring

lemma pd_rEps_inv_pow {ε : ℝ} (hε : 0 < ε) (m : ℕ) (j : Fin 3) (z : R3) :
    pd j (fun y : R3 => rEps ε y ^ (-(m : ℤ))) z =
      -(m : ℝ) * z.ofLp j / rEps ε z ^ (m + 2) := by
  have hr_pos : 0 < rEps ε z := rEps_pos hε z
  have hr_d : HasFDerivAt (rEps ε) (fderiv ℝ (rEps ε) z) z :=
    ((contDiff_rEps hε).differentiable (by simp) z).hasFDerivAt
  have hzpow : HasDerivAt (fun s : ℝ => s ^ (-(m : ℤ)))
      (((-(m : ℤ) : ℤ) : ℝ) * (rEps ε z) ^ (-(m : ℤ) - 1)) (rEps ε z) :=
    hasDerivAt_zpow (-(m : ℤ)) (rEps ε z) (Or.inl hr_pos.ne')
  have hcomp : HasFDerivAt (fun y : R3 => rEps ε y ^ (-(m : ℤ)))
      ((((-(m : ℤ) : ℤ) : ℝ) * rEps ε z ^ (-(m : ℤ) - 1)) • fderiv ℝ (rEps ε) z) z :=
    hzpow.comp_hasFDerivAt z hr_d
  change fderiv ℝ (fun y : R3 => rEps ε y ^ (-(m : ℤ))) z (e3 j) = _
  rw [hcomp.fderiv]
  simp only [smul_apply, smul_eq_mul]
  change (((-(m : ℤ) : ℤ) : ℝ) * rEps ε z ^ (-(m : ℤ) - 1)) * pd j (rEps ε) z = _
  rw [pd_rEps hε j z]
  dsimp only [gradA]
  have hexp : rEps ε z ^ (-(m : ℤ) - 1) = (rEps ε z ^ (m + 1))⁻¹ := by
    have hsub : (-(m : ℤ) - 1 : ℤ) = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hsub, zpow_neg, zpow_natCast]
  rw [hexp]
  have hr_ne : rEps ε z ≠ 0 := hr_pos.ne'
  push_cast
  field_simp
  ring

lemma pd_gradA {ε : ℝ} (hε : 0 < ε) (j k : Fin 3) (z : R3) :
    pd k (gradA ε j) z = hessA ε j k z := by
  have hrew : gradA ε j = fun y : R3 => y.ofLp j * rEps ε y ^ (-((1 : ℕ) : ℤ)) := by
    ext y; simp [gradA, div_eq_mul_inv]
  rw [hrew]
  have h1 : DifferentiableAt ℝ (fun y : R3 => y.ofLp j) z :=
    (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).differentiableAt
  have h2 : DifferentiableAt ℝ (fun y : R3 => rEps ε y ^ (-((1 : ℕ) : ℤ))) z :=
    ((contDiff_rEps hε).differentiable (by simp) z).zpow (Or.inl (rEps_pos hε z).ne')
  rw [pd_mul h1 h2 k, pd_coord j k z, pd_rEps_inv_pow hε 1 k z]
  dsimp only [hessA]
  have hr_ne : rEps ε z ≠ 0 := (rEps_pos hε z).ne'
  simp only [Nat.cast_one, zpow_neg, zpow_one]
  field_simp; ring

lemma sum_hessA_diag {ε : ℝ} (hε : 0 < ε) (z : R3) :
    ∑ j : Fin 3, hessA ε j j z = lapA ε z := by
  have hr_ne : rEps ε z ≠ 0 := (rEps_pos hε z).ne'
  simp only [hessA, ↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
  have hsq : ∑ j : Fin 3, z.ofLp j * z.ofLp j = rEps ε z ^ 2 - ε ^ 2 := by
    have h1 : ∑ j : Fin 3, z.ofLp j * z.ofLp j = ‖z‖ ^ 2 := by
      rw [norm_sq_eq_sum_coords]; refine Finset.sum_congr rfl fun j _ => (sq _).symm
    linarith [rEps_sq ε z]
  rw [hsq]
  dsimp only [lapA]
  push_cast; field_simp; ring

lemma lapA_pos {ε : ℝ} (hε : 0 < ε) (z : R3) : 0 < lapA ε z := by
  dsimp only [lapA]
  have hr := rEps_pos hε z
  positivity

lemma negBilapA_nonneg {ε : ℝ} (hε : 0 < ε) (z : R3) : 0 ≤ negBilapA ε z := by
  dsimp only [negBilapA]
  have hr := rEps_pos hε z
  positivity

lemma pd_lapA {ε : ℝ} (hε : 0 < ε) (k : Fin 3) (z : R3) :
    pd k (lapA ε) z = -2 * z.ofLp k / rEps ε z ^ 3 - 3 * ε ^ 2 * z.ofLp k / rEps ε z ^ 5 := by
  have hrew : lapA ε = fun y : R3 =>
      2 * rEps ε y ^ (-((1 : ℕ) : ℤ)) + ε ^ 2 * rEps ε y ^ (-((3 : ℕ) : ℤ)) := by
    ext y; simp [lapA, div_eq_mul_inv, zpow_neg]
  rw [hrew]
  have hr_d := (contDiff_rEps hε).differentiable (by simp) z
  have h1 : DifferentiableAt ℝ (fun y : R3 => rEps ε y ^ (-((1 : ℕ) : ℤ))) z :=
    hr_d.zpow (Or.inl (rEps_pos hε z).ne')
  have h3 : DifferentiableAt ℝ (fun y : R3 => rEps ε y ^ (-((3 : ℕ) : ℤ))) z :=
    hr_d.zpow (Or.inl (rEps_pos hε z).ne')
  rw [pd_add (h1.const_mul 2) (h3.const_mul (ε ^ 2)) k, pd_const_mul 2 h1 k,
    pd_const_mul (ε ^ 2) h3 k, pd_rEps_inv_pow hε 1 k z, pd_rEps_inv_pow hε 3 k z]
  push_cast; ring

lemma sum_pd2_lapA {ε : ℝ} (hε : 0 < ε) (z : R3) :
    ∑ k : Fin 3, pd k (pd k (lapA ε)) z = - negBilapA ε z := by
  have hr_ne : rEps ε z ≠ 0 := (rEps_pos hε z).ne'
  have hterm : ∀ k : Fin 3, pd k (pd k (lapA ε)) z =
      -2 / rEps ε z ^ 3 + 6 * z.ofLp k ^ 2 / rEps ε z ^ 5 -
      3 * ε ^ 2 / rEps ε z ^ 5 + 15 * ε ^ 2 * z.ofLp k ^ 2 / rEps ε z ^ 7 := fun k => by
    have hfun : pd k (lapA ε) = fun y : R3 =>
        (-2) * (y.ofLp k * rEps ε y ^ (-((3 : ℕ) : ℤ))) -
        (3 * ε ^ 2) * (y.ofLp k * rEps ε y ^ (-((5 : ℕ) : ℤ))) := by
      ext y; rw [pd_lapA hε k y]; simp [zpow_neg, div_eq_mul_inv]; ring
    rw [hfun]
    have hproj : DifferentiableAt ℝ (fun y : R3 => y.ofLp k) z :=
      (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).differentiableAt
    have hr_d := (contDiff_rEps hε).differentiable (by simp) z
    have h3 : DifferentiableAt ℝ (fun y : R3 => rEps ε y ^ (-((3 : ℕ) : ℤ))) z :=
      hr_d.zpow (Or.inl hr_ne)
    have h5 : DifferentiableAt ℝ (fun y : R3 => rEps ε y ^ (-((5 : ℕ) : ℤ))) z :=
      hr_d.zpow (Or.inl hr_ne)
    have hp3 : DifferentiableAt ℝ (fun y : R3 => y.ofLp k * rEps ε y ^ (-((3 : ℕ) : ℤ))) z :=
      hproj.mul h3
    have hp5 : DifferentiableAt ℝ (fun y : R3 => y.ofLp k * rEps ε y ^ (-((5 : ℕ) : ℤ))) z :=
      hproj.mul h5
    rw [pd_sub (hp3.const_mul (-2)) (hp5.const_mul (3 * ε ^ 2)) k,
      pd_const_mul (-2) hp3 k, pd_const_mul (3 * ε ^ 2) hp5 k,
      pd_mul hproj h3 k, pd_mul hproj h5 k, pd_coord k k z,
      pd_rEps_inv_pow hε 3 k z, pd_rEps_inv_pow hε 5 k z]
    simp only [↓reduceIte, zpow_neg, zpow_natCast]
    push_cast; field_simp; ring
  simp_rw [hterm]
  have hsq : ∑ k : Fin 3, z.ofLp k ^ 2 = rEps ε z ^ 2 - ε ^ 2 := by
    linarith [rEps_sq ε z, norm_sq_eq_sum_coords z]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum]
  rw [hsq]
  dsimp only [negBilapA]
  push_cast; field_simp; ring

lemma contDiff_gradA {ε : ℝ} (hε : 0 < ε) (j : Fin 3) : ContDiff ℝ ∞ (gradA ε j) :=
  (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).contDiff.div (contDiff_rEps hε) fun z => (rEps_pos hε z).ne'

lemma contDiff_hessA {ε : ℝ} (hε : 0 < ε) (j k : Fin 3) : ContDiff ℝ ∞ (hessA ε j k) := by
  have h1 : ContDiff ℝ ∞ (fun z : R3 => (if j = k then (1 : ℝ) else 0) / rEps ε z) :=
    contDiff_const.div (contDiff_rEps hε) fun z => (rEps_pos hε z).ne'
  have h2 : ContDiff ℝ ∞ (fun z : R3 => z.ofLp j * z.ofLp k / rEps ε z ^ 3) :=
    ((EuclideanSpace.proj j : R3 →L[ℝ] ℝ).contDiff.mul
      (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).contDiff).div
      ((contDiff_rEps hε).pow 3) fun z => pow_ne_zero 3 (rEps_pos hε z).ne'
  exact h1.sub h2

lemma sum_gradA_sq_le_one {ε : ℝ} (hε : 0 < ε) (z : R3) :
    ∑ j : Fin 3, gradA ε j z ^ 2 ≤ 1 := by
  have hr_pos := rEps_pos hε z
  have hrew : ∑ j : Fin 3, gradA ε j z ^ 2 = ‖z‖ ^ 2 / rEps ε z ^ 2 := by
    simp only [gradA, div_pow, ← Finset.sum_div, norm_sq_eq_sum_coords]
  rw [hrew, div_le_one (pow_pos hr_pos 2), rEps_sq]
  linarith [sq_nonneg ε]

lemma abs_gradA_le_one {ε : ℝ} (hε : 0 < ε) (j : Fin 3) (z : R3) :
    |gradA ε j z| ≤ 1 := by
  dsimp only [gradA]
  rw [abs_div, abs_of_pos (rEps_pos hε z), div_le_one (rEps_pos hε z)]
  exact coord_abs_le_rEps hε j z

lemma abs_hessA_le {ε : ℝ} (hε : 0 < ε) (j k : Fin 3) (z : R3) :
    |hessA ε j k z| ≤ 2 / ε := by
  have hr_pos := rEps_pos hε z
  have hr_ge := rEps_ge_eps hε z
  have h1 : |(if j = k then (1 : ℝ) else 0) / rEps ε z| ≤ 1 / ε := by
    rw [abs_div, abs_of_pos hr_pos]
    have hnum : |if j = k then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
    calc |if j = k then (1 : ℝ) else 0| / rEps ε z
        ≤ 1 / rEps ε z := div_le_div_of_nonneg_right hnum hr_pos.le
      _ ≤ 1 / ε := one_div_le_one_div_of_le hε hr_ge
  have h2 : |z.ofLp j * z.ofLp k / rEps ε z ^ 3| ≤ 1 / ε := by
    rw [abs_div, abs_mul, abs_pow, abs_of_pos hr_pos]
    have hj := coord_abs_le_rEps hε j z
    have hk := coord_abs_le_rEps hε k z
    calc |z.ofLp j| * |z.ofLp k| / rEps ε z ^ 3
        ≤ (rEps ε z * rEps ε z) / rEps ε z ^ 3 :=
          div_le_div_of_nonneg_right (mul_le_mul hj hk (abs_nonneg _) hr_pos.le) (by positivity)
      _ = 1 / rEps ε z := by have := hr_pos.ne'; field_simp
      _ ≤ 1 / ε := one_div_le_one_div_of_le hε hr_ge
  calc |hessA ε j k z|
      ≤ |(if j = k then (1 : ℝ) else 0) / rEps ε z| + |z.ofLp j * z.ofLp k / rEps ε z ^ 3| :=
        abs_sub _ _
    _ ≤ 1 / ε + 1 / ε := add_le_add h1 h2
    _ = 2 / ε := by ring

lemma abs_pd_hessA_le {ε : ℝ} (hε : 0 < ε) (j k m : Fin 3) (z : R3) :
    |pd m (hessA ε j k) z| ≤ 7 / ε ^ 2 := by
  have hr_pos := rEps_pos hε z
  have hr_ne := hr_pos.ne'
  have hr_ge := rEps_ge_eps hε z
  have hrew : hessA ε j k = fun y : R3 =>
      (if j = k then (1 : ℝ) else 0) * rEps ε y ^ (-((1 : ℕ) : ℤ)) -
      (y.ofLp j * y.ofLp k) * rEps ε y ^ (-((3 : ℕ) : ℤ)) := by
    ext y; simp [hessA, div_eq_mul_inv, zpow_neg]
  have hpd_eq : pd m (hessA ε j k) z =
      -(if j = k then (1 : ℝ) else 0) * z.ofLp m / rEps ε z ^ 3 -
      ((if j = m then (1 : ℝ) else 0) * z.ofLp k + z.ofLp j * (if k = m then (1 : ℝ) else 0)) / rEps ε z ^ 3 +
      3 * z.ofLp j * z.ofLp k * z.ofLp m / rEps ε z ^ 5 := by
    rw [hrew]
    have hpj : DifferentiableAt ℝ (fun y : R3 => y.ofLp j) z :=
      (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).differentiableAt
    have hpk : DifferentiableAt ℝ (fun y : R3 => y.ofLp k) z :=
      (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).differentiableAt
    have hr_d := (contDiff_rEps hε).differentiable (by simp) z
    have h1 : DifferentiableAt ℝ (fun y : R3 => rEps ε y ^ (-((1 : ℕ) : ℤ))) z := hr_d.zpow (Or.inl hr_ne)
    have h3 : DifferentiableAt ℝ (fun y : R3 => rEps ε y ^ (-((3 : ℕ) : ℤ))) z := hr_d.zpow (Or.inl hr_ne)
    have hjk_d : DifferentiableAt ℝ (fun y : R3 => y.ofLp j * y.ofLp k) z := hpj.mul hpk
    have hjk3_d : DifferentiableAt ℝ (fun y : R3 => (y.ofLp j * y.ofLp k) * rEps ε y ^ (-((3 : ℕ) : ℤ))) z :=
      hjk_d.mul h3
    rw [pd_sub (h1.const_mul _) hjk3_d m,
      pd_const_mul _ h1 m, pd_mul hjk_d h3 m, pd_mul hpj hpk m,
      pd_coord j m z, pd_coord k m z, pd_rEps_inv_pow hε 1 m z, pd_rEps_inv_pow hε 3 m z]
    simp only [Nat.cast_one, zpow_neg, zpow_natCast, zpow_one]
    push_cast; field_simp; ring
  rw [hpd_eq]
  have hj := coord_abs_le_rEps hε j z
  have hk := coord_abs_le_rEps hε k z
  have hm := coord_abs_le_rEps hε m z
  have hinv2 : 1 / rEps ε z ^ 2 ≤ 1 / ε ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos hε) (pow_le_pow_left₀ hε.le hr_ge 2)
  have ht1 : |-(if j = k then (1 : ℝ) else 0) * z.ofLp m / rEps ε z ^ 3| ≤ 1 / ε ^ 2 := by
    rw [abs_div, abs_mul, abs_neg, abs_pow, abs_of_pos hr_pos]
    have hc : |if j = k then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
    calc |if j = k then (1 : ℝ) else 0| * |z.ofLp m| / rEps ε z ^ 3
        ≤ (1 * rEps ε z) / rEps ε z ^ 3 :=
          div_le_div_of_nonneg_right (mul_le_mul hc hm (abs_nonneg _) zero_le_one) (by positivity)
      _ = 1 / rEps ε z ^ 2 := by field_simp
      _ ≤ 1 / ε ^ 2 := hinv2
  have ht2 : |((if j = m then (1 : ℝ) else 0) * z.ofLp k +
      z.ofLp j * (if k = m then (1 : ℝ) else 0)) / rEps ε z ^ 3| ≤ 2 / ε ^ 2 := by
    rw [abs_div, abs_pow, abs_of_pos hr_pos]
    have hc1 : |if j = m then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
    have hc2 : |if k = m then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
    have hnum : |(if j = m then (1 : ℝ) else 0) * z.ofLp k +
        z.ofLp j * (if k = m then (1 : ℝ) else 0)| ≤ 2 * rEps ε z := by
      calc _ ≤ |(if j = m then (1 : ℝ) else 0) * z.ofLp k| +
              |z.ofLp j * (if k = m then (1 : ℝ) else 0)| := abs_add_le _ _
        _ = |if j = m then (1 : ℝ) else 0| * |z.ofLp k| +
              |z.ofLp j| * |if k = m then (1 : ℝ) else 0| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * rEps ε z + rEps ε z * 1 :=
              add_le_add (mul_le_mul hc1 hk (abs_nonneg _) zero_le_one)
                (mul_le_mul hj hc2 (abs_nonneg _) hr_pos.le)
        _ = 2 * rEps ε z := by ring
    calc _ ≤ (2 * rEps ε z) / rEps ε z ^ 3 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = 2 * (1 / rEps ε z ^ 2) := by field_simp
      _ ≤ 2 * (1 / ε ^ 2) := mul_le_mul_of_nonneg_left hinv2 zero_le_two
      _ = 2 / ε ^ 2 := by ring
  have ht3 : |3 * z.ofLp j * z.ofLp k * z.ofLp m / rEps ε z ^ 5| ≤ 3 / ε ^ 2 := by
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_pow, abs_of_pos hr_pos]
    have hprod : |z.ofLp j| * |z.ofLp k| * |z.ofLp m| ≤ rEps ε z ^ 3 := by
      calc |z.ofLp j| * |z.ofLp k| * |z.ofLp m|
          ≤ rEps ε z * rEps ε z * rEps ε z :=
            mul_le_mul (mul_le_mul hj hk (abs_nonneg _) hr_pos.le) hm (abs_nonneg _) (by positivity)
        _ = rEps ε z ^ 3 := by ring
    calc 3 * |z.ofLp j| * |z.ofLp k| * |z.ofLp m| / rEps ε z ^ 5
        = 3 * (|z.ofLp j| * |z.ofLp k| * |z.ofLp m|) / rEps ε z ^ 5 := by ring
      _ ≤ 3 * rEps ε z ^ 3 / rEps ε z ^ 5 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (by norm_num)) (by positivity)
      _ = 3 * (1 / rEps ε z ^ 2) := by field_simp
      _ ≤ 3 * (1 / ε ^ 2) := mul_le_mul_of_nonneg_left hinv2 (by norm_num)
      _ = 3 / ε ^ 2 := by ring
  calc |-(if j = k then (1 : ℝ) else 0) * z.ofLp m / rEps ε z ^ 3 -
          ((if j = m then (1 : ℝ) else 0) * z.ofLp k +
            z.ofLp j * (if k = m then (1 : ℝ) else 0)) / rEps ε z ^ 3 +
          3 * z.ofLp j * z.ofLp k * z.ofLp m / rEps ε z ^ 5|
      ≤ |-(if j = k then (1 : ℝ) else 0) * z.ofLp m / rEps ε z ^ 3 -
          ((if j = m then (1 : ℝ) else 0) * z.ofLp k +
            z.ofLp j * (if k = m then (1 : ℝ) else 0)) / rEps ε z ^ 3| +
        |3 * z.ofLp j * z.ofLp k * z.ofLp m / rEps ε z ^ 5| := abs_add_le _ _
    _ ≤ |-(if j = k then (1 : ℝ) else 0) * z.ofLp m / rEps ε z ^ 3| +
        |((if j = m then (1 : ℝ) else 0) * z.ofLp k +
          z.ofLp j * (if k = m then (1 : ℝ) else 0)) / rEps ε z ^ 3| +
        |3 * z.ofLp j * z.ofLp k * z.ofLp m / rEps ε z ^ 5| := by
        linarith [abs_sub (-(if j = k then (1 : ℝ) else 0) * z.ofLp m / rEps ε z ^ 3)
          (((if j = m then (1 : ℝ) else 0) * z.ofLp k +
            z.ofLp j * (if k = m then (1 : ℝ) else 0)) / rEps ε z ^ 3)]
    _ ≤ 1 / ε ^ 2 + 2 / ε ^ 2 + 3 / ε ^ 2 := by linarith
    _ ≤ 7 / ε ^ 2 := by
        have hpos : 0 < 1 / ε ^ 2 := by positivity
        rw [show (1 : ℝ) / ε ^ 2 + 2 / ε ^ 2 + 3 / ε ^ 2 = 6 * (1 / ε ^ 2) by ring,
            show (7 : ℝ) / ε ^ 2 = 7 * (1 / ε ^ 2) by ring]
        linarith

/- Pointwise Hessian positivity and Cauchy-Schwarz for the Morawetz quadratic form -/

lemma hessA_real_quad_nonneg {ε : ℝ} (hε : 0 < ε) (z : R3) (w : Fin 3 → ℝ) :
    0 ≤ ∑ j : Fin 3, ∑ k : Fin 3, hessA ε j k z * w j * w k := by
  have hr_pos := rEps_pos hε z
  have hr_ne := hr_pos.ne'
  have hexp : ∑ j : Fin 3, ∑ k : Fin 3, hessA ε j k z * w j * w k =
      ((∑ j : Fin 3, w j ^ 2) * rEps ε z ^ 2 - (∑ j : Fin 3, z.ofLp j * w j) ^ 2) /
        rEps ε z ^ 3 := by
    have h1 : ∀ j : Fin 3, ∑ k : Fin 3, hessA ε j k z * w j * w k =
        w j ^ 2 / rEps ε z - (z.ofLp j * w j) * (∑ k : Fin 3, z.ofLp k * w k) / rEps ε z ^ 3 := by
      intro j
      simp only [hessA, sub_mul]
      rw [Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_eq_single j]
        · simp [sq]; ring
        · intro k _ hkj; simp [Ne.symm hkj]
        · intro h; exact absurd (Finset.mem_univ j) h
      · rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_mul, ← sq]
    field_simp
  rw [hexp]
  refine div_nonneg ?_ (by positivity)
  have hcs : (∑ j : Fin 3, z.ofLp j * w j) ^ 2 ≤
      (∑ j : Fin 3, z.ofLp j ^ 2) * (∑ j : Fin 3, w j ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => z.ofLp j) w
  have hnorm : ∑ j : Fin 3, z.ofLp j ^ 2 ≤ rEps ε z ^ 2 := by
    rw [rEps_sq, norm_sq_eq_sum_coords]; linarith [sq_nonneg ε]
  nlinarith [Finset.sum_nonneg (s := Finset.univ) (f := fun j : Fin 3 => w j ^ 2) (fun _ _ => sq_nonneg _)]

lemma morawetz_hessian_nonneg {ε : ℝ} (hε : 0 < ε) (z : R3)
    (u₁ u₂ : ℂ) (v₁ v₂ : Fin 3 → ℂ) :
    0 ≤ (∑ j : Fin 3, ∑ k : Fin 3, hessA ε j k z * (starRingEnd ℂ (v₁ j) * v₁ k).re) * ‖u₂‖ ^ 2 +
        (∑ j : Fin 3, ∑ k : Fin 3, hessA ε j k z * (starRingEnd ℂ (v₂ j) * v₂ k).re) * ‖u₁‖ ^ 2 -
        2 * ∑ j : Fin 3, ∑ k : Fin 3, hessA ε j k z *
          (starRingEnd ℂ u₁ * v₁ j).im * (starRingEnd ℂ u₂ * v₂ k).im := by
  let a₁ : Fin 3 → ℝ := fun j => (starRingEnd ℂ u₁ * v₁ j).re
  let b₁ : Fin 3 → ℝ := fun j => (starRingEnd ℂ u₁ * v₁ j).im
  let a₂ : Fin 3 → ℝ := fun j => (starRingEnd ℂ u₂ * v₂ j).re
  let b₂ : Fin 3 → ℝ := fun j => (starRingEnd ℂ u₂ * v₂ j).im
  let Q : (Fin 3 → ℝ) → ℝ := fun w => ∑ j : Fin 3, ∑ k : Fin 3, hessA ε j k z * w j * w k
  let B : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun w₁ w₂ =>
    ∑ j : Fin 3, ∑ k : Fin 3, hessA ε j k z * w₁ j * w₂ k
  have hQ_nn : ∀ w, 0 ≤ Q w := hessA_real_quad_nonneg hε z
  have hsym : ∀ w₁ w₂, B w₁ w₂ = B w₂ w₁ := fun w₁ w₂ => by
    dsimp only [B]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have hh : hessA ε k j z = hessA ε j k z := by
      dsimp only [hessA]; by_cases hjk : j = k <;> simp [hjk, Ne.symm, mul_comm]
    rw [hh]; ring
  have hquad_u : ∀ (u : ℂ) (v : Fin 3 → ℂ),
      (∑ j : Fin 3, ∑ k : Fin 3, hessA ε j k z * (starRingEnd ℂ (v j) * v k).re) * ‖u‖ ^ 2 =
        Q (fun j => (starRingEnd ℂ u * v j).re) + Q (fun j => (starRingEnd ℂ u * v j).im) := by
    intro u v
    dsimp only [Q]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hident : (starRingEnd ℂ (v j) * v k).re * ‖u‖ ^ 2 =
        (starRingEnd ℂ u * v j).re * (starRingEnd ℂ u * v k).re +
        (starRingEnd ℂ u * v j).im * (starRingEnd ℂ u * v k).im := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    calc hessA ε j k z * (starRingEnd ℂ (v j) * v k).re * ‖u‖ ^ 2
        = hessA ε j k z * ((starRingEnd ℂ (v j) * v k).re * ‖u‖ ^ 2) := by ring
      _ = hessA ε j k z * ((starRingEnd ℂ u * v j).re * (starRingEnd ℂ u * v k).re +
          (starRingEnd ℂ u * v j).im * (starRingEnd ℂ u * v k).im) := by rw [hident]
      _ = hessA ε j k z * (starRingEnd ℂ u * v j).re * (starRingEnd ℂ u * v k).re +
          hessA ε j k z * (starRingEnd ℂ u * v j).im * (starRingEnd ℂ u * v k).im := by ring
  -- Cauchy-Schwarz for positive semidefinite symmetric bilinear form B:
  -- B(b₁, b₂)^2 ≤ Q(b₁) * Q(b₂)
  have hQ_comb : ∀ s t : ℝ, 0 ≤ s ^ 2 * Q b₁ + 2 * s * t * B b₁ b₂ + t ^ 2 * Q b₂ := by
    intro s t
    have hnn := hQ_nn (fun j => s * b₁ j + t * b₂ j)
    have hexp : Q (fun j => s * b₁ j + t * b₂ j) =
        s ^ 2 * Q b₁ + 2 * s * t * B b₁ b₂ + t ^ 2 * Q b₂ := by
      have hB2 : B b₁ b₂ + B b₂ b₁ = 2 * B b₁ b₂ := by rw [hsym b₂ b₁]; ring
      dsimp only [Q, B] at hB2 ⊢
      have hsplit : ∑ j : Fin 3, ∑ k : Fin 3,
          hessA ε j k z * (s * b₁ j + t * b₂ j) * (s * b₁ k + t * b₂ k) =
          s ^ 2 * (∑ j : Fin 3, ∑ k : Fin 3, hessA ε j k z * b₁ j * b₁ k) +
          s * t * ((∑ j : Fin 3, ∑ k : Fin 3, hessA ε j k z * b₁ j * b₂ k) +
                   (∑ j : Fin 3, ∑ k : Fin 3, hessA ε j k z * b₂ j * b₁ k)) +
          t ^ 2 * (∑ j : Fin 3, ∑ k : Fin 3, hessA ε j k z * b₂ j * b₂ k) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      rw [hsplit, hB2]; ring
    linarith
  have hcs : B b₁ b₂ ^ 2 ≤ Q b₁ * Q b₂ := by
    by_cases hq1 : Q b₁ = 0
    · have hlin : ∀ t : ℝ, 0 ≤ 2 * t * B b₁ b₂ + t ^ 2 * Q b₂ := by
        intro t; have := hQ_comb 1 t; rw [hq1] at this; linarith
      have hB0 : B b₁ b₂ = 0 := by
        by_contra hne
        have h1 := hQ_comb (-B b₁ b₂ * (Q b₂ + 1)) 1
        rw [hq1] at h1
        -- Simpler: pick s = -(Q b₂ + 1) / (2 * B b₁ b₂) and t = 1
        have h2 := hQ_comb (-(Q b₂ + 1) / (2 * B b₁ b₂)) 1
        rw [hq1] at h2
        have hsimp : 2 * (-(Q b₂ + 1) / (2 * B b₁ b₂)) * 1 * B b₁ b₂ = -(Q b₂ + 1) := by
          field_simp
        linarith
      rw [hB0, hq1]; norm_num
    · have hq1_pos : 0 < Q b₁ := lt_of_le_of_ne (hQ_nn b₁) (Ne.symm hq1)
      have hdisc := hQ_comb (-B b₁ b₂) (Q b₁)
      nlinarith
  -- Now finish:
  -- LHS * ‖u₁‖^2 * ‖u₂‖^2 wait: we need Q(v₁)*‖u₂‖^2 + Q(v₂)*‖u₁‖^2 ≥ 2 B(b₁, b₂)
  -- Wait: if u₁ = 0 or u₂ = 0, then b₁ = 0 or b₂ = 0 so B(b₁, b₂) = 0 and LHS ≥ 0!
  -- If u₁ ≠ 0 and u₂ ≠ 0, multiply by ‖u₁‖^2 * ‖u₂‖^2 > 0!
  have hQ_v_nn : ∀ v : Fin 3 → ℂ,
      0 ≤ ∑ j : Fin 3, ∑ k : Fin 3, hessA ε j k z * (starRingEnd ℂ (v j) * v k).re := fun v => by
    have hsplit : ∑ j : Fin 3, ∑ k : Fin 3, hessA ε j k z * (starRingEnd ℂ (v j) * v k).re =
        Q (fun j => (v j).re) + Q (fun j => (v j).im) := by
      dsimp only [Q]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    rw [hsplit]
    exact add_nonneg (hQ_nn _) (hQ_nn _)
  by_cases hu1 : ‖u₁‖ = 0
  · have hu1_0 : u₁ = 0 := norm_eq_zero.mp hu1
    have hB0 : B b₁ b₂ = 0 := by
      dsimp only [B, b₁]; simp [hu1_0]
    change 0 ≤ _ - 2 * B b₁ b₂
    rw [hB0, mul_zero, sub_zero]
    exact add_nonneg (mul_nonneg (hQ_v_nn v₁) (sq_nonneg _)) (mul_nonneg (hQ_v_nn v₂) (sq_nonneg _))
  · by_cases hu2 : ‖u₂‖ = 0
    · have hu2_0 : u₂ = 0 := norm_eq_zero.mp hu2
      have hB0 : B b₁ b₂ = 0 := by
        dsimp only [B, b₂]; simp [hu2_0]
      change 0 ≤ _ - 2 * B b₁ b₂
      rw [hB0, mul_zero, sub_zero]
      exact add_nonneg (mul_nonneg (hQ_v_nn v₁) (sq_nonneg _)) (mul_nonneg (hQ_v_nn v₂) (sq_nonneg _))
    · have h1 : 0 < ‖u₁‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu1))
      have h2 : 0 < ‖u₂‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu2))
      have hprod_pos : 0 < ‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 := mul_pos h1 h2
      suffices hmul : 0 ≤ ((∑ j : Fin 3, ∑ k : Fin 3, hessA ε j k z * (starRingEnd ℂ (v₁ j) * v₁ k).re) * ‖u₂‖ ^ 2 +
          (∑ j : Fin 3, ∑ k : Fin 3, hessA ε j k z * (starRingEnd ℂ (v₂ j) * v₂ k).re) * ‖u₁‖ ^ 2 -
          2 * B b₁ b₂) * (‖u₁‖ ^ 2 * ‖u₂‖ ^ 2) by
        exact nonneg_of_mul_nonneg_left hmul hprod_pos
      have hq1 := hquad_u u₁ v₁
      have hq2 := hquad_u u₂ v₂
      have hrew : ((∑ j : Fin 3, ∑ k : Fin 3, hessA ε j k z * (starRingEnd ℂ (v₁ j) * v₁ k).re) * ‖u₂‖ ^ 2 +
          (∑ j : Fin 3, ∑ k : Fin 3, hessA ε j k z * (starRingEnd ℂ (v₂ j) * v₂ k).re) * ‖u₁‖ ^ 2 -
          2 * B b₁ b₂) * (‖u₁‖ ^ 2 * ‖u₂‖ ^ 2) =
          (Q a₁ + Q b₁) * (‖u₂‖ ^ 2) ^ 2 + (Q a₂ + Q b₂) * (‖u₁‖ ^ 2) ^ 2 -
          2 * B b₁ b₂ * (‖u₁‖ ^ 2 * ‖u₂‖ ^ 2) := by
        dsimp only [a₁, b₁, a₂, b₂]
        rw [← hq1, ← hq2]; ring
      rw [hrew]
      have hamgm : 2 * B b₁ b₂ * (‖u₁‖ ^ 2 * ‖u₂‖ ^ 2) ≤
          Q b₁ * (‖u₂‖ ^ 2) ^ 2 + Q b₂ * (‖u₁‖ ^ 2) ^ 2 := by
        have hsq_le : (B b₁ b₂ * (‖u₁‖ ^ 2 * ‖u₂‖ ^ 2)) ^ 2 ≤
            (Q b₁ * (‖u₂‖ ^ 2) ^ 2) * (Q b₂ * (‖u₁‖ ^ 2) ^ 2) := by
          have : (B b₁ b₂ * (‖u₁‖ ^ 2 * ‖u₂‖ ^ 2)) ^ 2 = B b₁ b₂ ^ 2 * (‖u₁‖ ^ 2 * ‖u₂‖ ^ 2) ^ 2 := by ring
          have : (Q b₁ * (‖u₂‖ ^ 2) ^ 2) * (Q b₂ * (‖u₁‖ ^ 2) ^ 2) = (Q b₁ * Q b₂) * (‖u₁‖ ^ 2 * ‖u₂‖ ^ 2) ^ 2 := by ring
          nlinarith [sq_nonneg (‖u₁‖ ^ 2 * ‖u₂‖ ^ 2)]
        have hnn1 : 0 ≤ Q b₁ * (‖u₂‖ ^ 2) ^ 2 := mul_nonneg (hQ_nn b₁) (sq_nonneg _)
        have hnn2 : 0 ≤ Q b₂ * (‖u₁‖ ^ 2) ^ 2 := mul_nonneg (hQ_nn b₂) (sq_nonneg _)
        nlinarith [sq_nonneg (Q b₁ * (‖u₂‖ ^ 2) ^ 2 - Q b₂ * (‖u₁‖ ^ 2) ^ 2),
          Real.mul_self_sqrt (mul_nonneg hnn1 hnn2),
          Real.sqrt_nonneg ((Q b₁ * (‖u₂‖ ^ 2) ^ 2) * (Q b₂ * (‖u₁‖ ^ 2) ^ 2)),
          sq_nonneg (Real.sqrt (Q b₁ * (‖u₂‖ ^ 2) ^ 2) - Real.sqrt (Q b₂ * (‖u₁‖ ^ 2) ^ 2))]
      nlinarith [hQ_nn a₁, hQ_nn a₂, sq_nonneg (‖u₁‖ ^ 2), sq_nonneg (‖u₂‖ ^ 2)]

/- Section 4: Interaction Morawetz identity and R -> infinity limit -/

lemma pd_translate {f : R3 → ℝ} {x y : R3} (hf : DifferentiableAt ℝ f (x - y)) (k : Fin 3) :
    pd k (fun z => f (z - y)) x = pd k f (x - y) := by
  have h1 : HasFDerivAt (fun z : R3 => z - y) (ContinuousLinearMap.id ℝ R3) x :=
    (hasFDerivAt_id x).sub_const y
  have hcomp : fderiv ℝ (fun z : R3 => f (z - y)) x =
      (fderiv ℝ f (x - y)).comp (ContinuousLinearMap.id ℝ R3) :=
    (hf.hasFDerivAt.comp x h1).fderiv
  change fderiv ℝ (fun z => f (z - y)) x (e3 k) = _
  rw [hcomp]; rfl

lemma pd_sub_right {f : R3 → ℝ} {x y : R3} (hf : DifferentiableAt ℝ f (x - y)) (k : Fin 3) :
    pd k (fun z => f (x - z)) y = - pd k f (x - y) := by
  have h1 : HasFDerivAt (fun z : R3 => x - z) (0 - ContinuousLinearMap.id ℝ R3) y :=
    (hasFDerivAt_const x y).sub (hasFDerivAt_id y)
  have hcomp : fderiv ℝ (fun z : R3 => f (x - z)) y =
      (fderiv ℝ f (x - y)).comp (0 - ContinuousLinearMap.id ℝ R3) :=
    (hf.hasFDerivAt.comp y h1).fderiv
  change fderiv ℝ (fun z => f (x - z)) y (e3 k) = _
  rw [hcomp]
  simp [pd]

lemma hessA_neg (ε : ℝ) (j k : Fin 3) (z : R3) : hessA ε j k (-z) = hessA ε j k z := by
  dsimp only [hessA, rEps]
  rw [norm_neg]
  simp [WithLp.ofLp_neg, Pi.neg_apply]

lemma pd3_mul {f g : R3 → ℝ} (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g)
    (j k m : Fin 3) (x : R3) :
    pd m (pd k (pd j (fun y => f y * g y))) x =
      f x * pd m (pd k (pd j g)) x +
      (pd m f x * pd k (pd j g) x + pd k f x * pd m (pd j g) x + pd j f x * pd m (pd k g) x +
       pd m (pd k f) x * pd j g x + pd m (pd j f) x * pd k g x + pd k (pd j f) x * pd m g x +
       pd m (pd k (pd j f)) x * g x) := by
  have hf1 : ∀ a, ContDiff ℝ 2 (pd a f) := fun a => contDiff_fderiv_apply (n := 2) hf (e3 a)
  have hg1 : ∀ a, ContDiff ℝ 2 (pd a g) := fun a => contDiff_fderiv_apply (n := 2) hg (e3 a)
  have hf2 : ∀ a b, ContDiff ℝ 1 (pd b (pd a f)) := fun a b =>
    contDiff_fderiv_apply (n := 1) (hf1 a) (e3 b)
  have hg2 : ∀ a b, ContDiff ℝ 1 (pd b (pd a g)) := fun a b =>
    contDiff_fderiv_apply (n := 1) (hg1 a) (e3 b)
  have h1 : pd j (fun y => f y * g y) = fun y => pd j f y * g y + f y * pd j g y := by
    ext y
    exact pd_mul (hf.differentiable (by norm_num) y) (hg.differentiable (by norm_num) y) j
  have h2 : pd k (pd j (fun y => f y * g y)) = fun y =>
      (pd k (pd j f) y * g y + pd j f y * pd k g y) +
      (pd k f y * pd j g y + f y * pd k (pd j g) y) := by
    ext y
    rw [h1]
    have ha1 : DifferentiableAt ℝ (pd j f) y := (hf1 j).differentiable (by norm_num) y
    have ha2 : DifferentiableAt ℝ g y := hg.differentiable (by norm_num) y
    have hb1 : DifferentiableAt ℝ f y := hf.differentiable (by norm_num) y
    have hb2 : DifferentiableAt ℝ (pd j g) y := (hg1 j).differentiable (by norm_num) y
    have hm1 : DifferentiableAt ℝ (fun z => pd j f z * g z) y := ha1.mul ha2
    have hm2 : DifferentiableAt ℝ (fun z => f z * pd j g z) y := hb1.mul hb2
    rw [pd_add hm1 hm2 k, pd_mul ha1 ha2 k, pd_mul hb1 hb2 k]
  rw [h2]
  have d_f : DifferentiableAt ℝ f x := hf.differentiable (by norm_num) x
  have d_g : DifferentiableAt ℝ g x := hg.differentiable (by norm_num) x
  have d_fj : DifferentiableAt ℝ (pd j f) x := (hf1 j).differentiable (by norm_num) x
  have d_fk : DifferentiableAt ℝ (pd k f) x := (hf1 k).differentiable (by norm_num) x
  have d_gj : DifferentiableAt ℝ (pd j g) x := (hg1 j).differentiable (by norm_num) x
  have d_gk : DifferentiableAt ℝ (pd k g) x := (hg1 k).differentiable (by norm_num) x
  have d_fkj : DifferentiableAt ℝ (pd k (pd j f)) x := (hf2 j k).differentiable (by simp) x
  have d_gkj : DifferentiableAt ℝ (pd k (pd j g)) x := (hg2 j k).differentiable (by simp) x
  have dm1 : DifferentiableAt ℝ (fun y => pd k (pd j f) y * g y) x := d_fkj.mul d_g
  have dm2 : DifferentiableAt ℝ (fun y => pd j f y * pd k g y) x := d_fj.mul d_gk
  have dm3 : DifferentiableAt ℝ (fun y => pd k f y * pd j g y) x := d_fk.mul d_gj
  have dm4 : DifferentiableAt ℝ (fun y => f y * pd k (pd j g) y) x := d_f.mul d_gkj
  have ds1 : DifferentiableAt ℝ (fun y => pd k (pd j f) y * g y + pd j f y * pd k g y) x :=
    dm1.add dm2
  have ds2 : DifferentiableAt ℝ (fun y => pd k f y * pd j g y + f y * pd k (pd j g) y) x :=
    dm3.add dm4
  rw [pd_add ds1 ds2 m, pd_add dm1 dm2 m, pd_add dm3 dm4 m,
    pd_mul d_fkj d_g m, pd_mul d_fj d_gk m, pd_mul d_fk d_gj m, pd_mul d_f d_gkj m]
  ring

lemma ibp_coord_real_3 {φ h : R3 → ℝ} (hφ : ContDiff ℝ 3 φ) (hφ_supp : HasCompactSupport φ)
    (hh : ContDiff ℝ 3 h) (j k : Fin 3) :
    ∫ x : R3, φ x * pd k (pd j (pd k h)) x =
      - ∫ x : R3, pd k (pd j (pd k φ)) x * h x := by
  have hφ1 : ContDiff ℝ 2 (pd k φ) := contDiff_fderiv_apply (n := 2) hφ (e3 k)
  have hφ2 : ContDiff ℝ 1 (pd j (pd k φ)) := contDiff_fderiv_apply (n := 1) hφ1 (e3 j)
  have hh1 : ContDiff ℝ 2 (pd k h) := contDiff_fderiv_apply (n := 2) hh (e3 k)
  have hh2 : ContDiff ℝ 1 (pd j (pd k h)) := contDiff_fderiv_apply (n := 1) hh1 (e3 j)
  have hs1 : HasCompactSupport (pd k φ) := hasCompactSupport_fderiv_apply hφ_supp (e3 k)
  have hs2 : HasCompactSupport (pd j (pd k φ)) := hasCompactSupport_fderiv_apply hs1 (e3 j)
  rw [ibp_coord_real (hφ.of_le (by norm_num)) hφ_supp hh2 k,
    ibp_coord_real (hφ1.of_le (by norm_num)) hs1 (hh1.of_le (by norm_num)) j,
    ibp_coord_real hφ2 hs2 (hh.of_le (by norm_num)) k]
  ring

lemma sum_pd3_gradA {ε : ℝ} (hε : 0 < ε) (z : R3) :
    ∑ j : Fin 3, ∑ k : Fin 3, pd k (pd j (pd k (gradA ε j))) z = - negBilapA ε z := by
  have hswap : ∀ j k : Fin 3,
      pd k (pd j (pd k (gradA ε j))) z = pd k (pd k (hessA ε j j)) z := fun j k => by
    have hfun : pd j (pd k (gradA ε j)) = pd k (hessA ε j j) := by
      ext y
      rw [pd_swap ((contDiff_gradA hε j).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) j k]
      congr 1; ext w; exact pd_gradA hε j j w
    rw [hfun]
  simp_rw [hswap]
  rw [Finset.sum_comm]
  have hlap : ∀ k : Fin 3, ∑ j : Fin 3, pd k (pd k (hessA ε j j)) z = pd k (pd k (lapA ε)) z := by
    intro k
    have hinner : pd k (lapA ε) = fun y => ∑ j : Fin 3, pd k (hessA ε j j) y := by
      ext y
      have heq : lapA ε = fun w => ∑ j : Fin 3, hessA ε j j w := funext fun w => (sum_hessA_diag hε w).symm
      rw [heq]
      exact pd_finset_sum Finset.univ (fun j _ => (contDiff_hessA hε j j).differentiable (by simp) y) k
    rw [hinner]
    exact (pd_finset_sum Finset.univ (fun j _ =>
      (contDiff_infty_fderiv_apply (contDiff_hessA hε j j) (e3 k)).differentiable (by simp) z) k).symm
  simp_rw [hlap]
  exact sum_pd2_lapA hε z

/- Stress tensor and pointwise momentum continuity identity -/

noncomputable def stressTensor (u : R3 → ℂ) (j k : Fin 3) (x : R3) : ℝ :=
  (1 / 2) * pd j (pd k (rho u)) x - 2 * (starRingEnd ℂ (pdc j u x) * pdc k u x).re

lemma contDiff_rho {u : R3 → ℂ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (rho u) := by
  have h : rho u = fun y => (u y).re ^ 2 + (u y).im ^ 2 := by
    ext y; rw [rho, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [h]
  exact ((Complex.reCLM.contDiff.comp hu).pow 2).add ((Complex.imCLM.contDiff.comp hu).pow 2)

lemma pd_rho_eq {u : R3 → ℂ} (hu : ContDiff ℝ ∞ u) (k : Fin 3) (x : R3) :
    pd k (rho u) x = 2 * (starRingEnd ℂ (u x) * pdc k u x).re := by
  have hu_d : HasFDerivAt u (fderiv ℝ u x) x := (hu.differentiable (by simp) x).hasFDerivAt
  have hre_d : HasFDerivAt (fun y => (u y).re) (Complex.reCLM.comp (fderiv ℝ u x)) x :=
    Complex.reCLM.hasFDerivAt.comp x hu_d
  have him_d : HasFDerivAt (fun y => (u y).im) (Complex.imCLM.comp (fderiv ℝ u x)) x :=
    Complex.imCLM.hasFDerivAt.comp x hu_d
  have hfun : rho u = fun y => (u y).re ^ 2 + (u y).im ^ 2 := by
    ext y; rw [rho, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hsq_d : HasFDerivAt (fun y => (u y).re ^ 2 + (u y).im ^ 2)
      ((2 • (u x).re ^ (2 - 1)) • (Complex.reCLM.comp (fderiv ℝ u x)) +
       (2 • (u x).im ^ (2 - 1)) • (Complex.imCLM.comp (fderiv ℝ u x))) x :=
    (hre_d.pow 2).add (him_d.pow 2)
  change fderiv ℝ (rho u) x (e3 k) = _
  rw [hfun, hsq_d.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  change 2 * (u x).re ^ (2 - 1) * (pdc k u x).re +
      2 * (u x).im ^ (2 - 1) * (pdc k u x).im = _
  norm_num; ring

lemma pd_re_conj_mul {f g : R3 → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (m : Fin 3) (x : R3) :
    pd m (fun y => (starRingEnd ℂ (f y) * g y).re) x =
      (starRingEnd ℂ (pdc m f x) * g x + starRingEnd ℂ (f x) * pdc m g x).re := by
  have hf_d := (hf.differentiable (by simp) x).hasFDerivAt
  have hg_d := (hg.differentiable (by simp) x).hasFDerivAt
  have hcf_d := Complex.conjCLE.hasFDerivAt.comp x hf_d
  have hre_d : HasFDerivAt (fun y => (starRingEnd ℂ (f y) * g y).re)
      (Complex.reCLM.comp (starRingEnd ℂ (f x) • fderiv ℝ g x +
        g x • (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f x)))) x :=
    Complex.reCLM.hasFDerivAt.comp x (hcf_d.mul hg_d)
  change fderiv ℝ (fun y => (starRingEnd ℂ (f y) * g y).re) x (e3 m) = _
  rw [hre_d.fderiv]
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, Complex.reCLM_apply,
    ContinuousLinearMap.coe_coe, Complex.conjCLE_apply, smul_eq_mul]
  change (starRingEnd ℂ (f x) * pdc m g x + g x * starRingEnd ℂ (pdc m f x)).re = _
  rw [mul_comm (g x) (starRingEnd ℂ (pdc m f x)), add_comm]

lemma pd_stressTensor_eq {u : R3 → ℂ} (hu : ContDiff ℝ ∞ u) (j k : Fin 3) (x : R3) :
    pd k (stressTensor u j k) x =
      (starRingEnd ℂ (u x) * pdc j (pdc k (pdc k u)) x -
       starRingEnd ℂ (pdc k (pdc k u) x) * pdc j u x).re := by
  have hdu : ∀ a, ContDiff ℝ ∞ (pdc a u) := fun a => contDiff_infty_fderiv_apply hu (e3 a)
  have hd2u : ∀ a b, ContDiff ℝ ∞ (pdc b (pdc a u)) := fun a b =>
    contDiff_infty_fderiv_apply (hdu a) (e3 b)
  have hst : stressTensor u j k = fun y =>
      (starRingEnd ℂ (u y) * pdc j (pdc k u) y).re -
      (starRingEnd ℂ (pdc j u y) * pdc k u y).re := by
    ext y
    dsimp only [stressTensor]
    have h1 : pd k (rho u) = fun w => 2 * (starRingEnd ℂ (u w) * pdc k u w).re :=
      funext (pd_rho_eq hu k)
    rw [h1]
    have hd_re : DifferentiableAt ℝ (fun w => (starRingEnd ℂ (u w) * pdc k u w).re) y :=
      (Complex.reCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp hu).mul (hdu k))).differentiable (by simp) y
    rw [pd_const_mul 2 hd_re j, pd_re_conj_mul hu (hdu k) j y, Complex.add_re]
    ring
  rw [hst]
  have hd1 : DifferentiableAt ℝ (fun y => (starRingEnd ℂ (u y) * pdc j (pdc k u) y).re) x :=
    (Complex.reCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp hu).mul (hd2u k j))).differentiable (by simp) x
  have hd2 : DifferentiableAt ℝ (fun y => (starRingEnd ℂ (pdc j u y) * pdc k u y).re) x :=
    (Complex.reCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp (hdu j)).mul (hdu k))).differentiable (by simp) x
  rw [pd_sub hd1 hd2 k, pd_re_conj_mul hu (hd2u k j) k x, pd_re_conj_mul (hdu j) (hdu k) k x]
  have hcomm1 : pdc k (pdc j u) x = pdc j (pdc k u) x :=
    pdc_swap (hu.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) k j
  have hcomm2 : pdc k (pdc j (pdc k u)) x = pdc j (pdc k (pdc k u)) x :=
    pdc_swap ((hdu k).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) k j
  rw [hcomm1, hcomm2, Complex.add_re, Complex.add_re, Complex.sub_re]
  have hconj_sym : ∀ a b : ℂ, (starRingEnd ℂ a * b).re = (starRingEnd ℂ b * a).re := fun a b => by
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  rw [hconj_sym (pdc k u x) (pdc j (pdc k u) x), hconj_sym (pdc j u x) (pdc k (pdc k u) x)]
  ring

lemma pointwise_momentum_identity {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {t : ℝ} (ht : t ∈ Ioo (-l) l) (j : Fin 3) (x : R3) :
    HasDerivAt (fun τ => mom (s.u τ) j x)
      ((∑ k : Fin 3, pd k (stressTensor (s.u t) j k) x) -
       (2 / 3) * pd j (fun y => ‖s.u t y‖ ^ 6) x) t := by
  have hcd := sol_contDiffAt_open s ht x
  have hu_s := sol_contDiff_space s (Ioo_subset_Icc_self ht)
  have hu_t : HasDerivAt (fun τ => s.u τ x) (deriv (s.u · x) t) t := by
    have hline : HasDerivAt (fun τ : ℝ => (τ, x)) ((1 : ℝ), (0 : R3)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact (((hcd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hline).differentiableAt).hasDerivAt
  have hdu_t : HasDerivAt (fun τ => pdc j (s.u τ) x)
      (pdc j (fun y => deriv (s.u · y) t) x) t :=
    time_spatial_comm (hcd.of_le (WithTop.coe_le_coe.mpr le_top)) j
  have hconj_t : HasDerivAt (fun τ => starRingEnd ℂ (s.u τ x))
      (starRingEnd ℂ (deriv (s.u · x) t)) t :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hu_t
  have hmom_t : HasDerivAt (fun τ => mom (s.u τ) j x)
      ((starRingEnd ℂ (deriv (s.u · x) t) * pdc j (s.u t) x +
        starRingEnd ℂ (s.u t x) * pdc j (fun y => deriv (s.u · y) t) x).im) t := by
    have hmul := hconj_t.mul hdu_t
    have him : HasDerivAt (fun τ => (starRingEnd ℂ (s.u τ x) * pdc j (s.u τ) x).im)
        (Complex.imCLM (starRingEnd ℂ (deriv (s.u · x) t) * pdc j (s.u t) x +
          starRingEnd ℂ (s.u t x) * pdc j (fun y => deriv (s.u · y) t) x)) t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hmul
    exact him
  -- Express deriv (s.u · y) t via PDE for all y
  have hpde_all : (fun y : R3 => deriv (s.u · y) t) = fun y =>
      Complex.I * (∑ k : Fin 3, pdc k (pdc k (s.u t)) y) -
      Complex.I * (((rho (s.u t) y ^ 2 : ℝ) : ℂ) * s.u t y) := by
    ext y
    have hpde := s.solution t (Ioo_subset_Icc_self ht) y
    have hmul : Complex.I * deriv (s.u · y) t = (‖s.u t y‖ ^ 4 : ℂ) * s.u t y - Δ (s.u t) y :=
      eq_sub_of_add_eq hpde
    have h1 : (-Complex.I) * (Complex.I * deriv (s.u · y) t) =
        (-Complex.I) * ((‖s.u t y‖ ^ 4 : ℂ) * s.u t y - Δ (s.u t) y) := congrArg _ hmul
    rw [← mul_assoc] at h1
    simp only [neg_mul, Complex.I_mul_I, neg_neg, one_mul] at h1
    rw [h1, laplacian_eq_sum_pdc (hu_s.of_le (WithTop.coe_le_coe.mpr le_top)) y]
    dsimp only [rho]
    push_cast; ring
  have hdtu_x : deriv (s.u · x) t =
      Complex.I * (∑ k : Fin 3, pdc k (pdc k (s.u t)) x) -
      Complex.I * (((rho (s.u t) x ^ 2 : ℝ) : ℂ) * s.u t x) := congrFun hpde_all x
  -- Compute pdc j (fun y => deriv (s.u · y) t) x
  have hrho_cd : ContDiff ℝ ∞ (rho (s.u t)) := contDiff_rho hu_s
  have hd2u_cd : ∀ k : Fin 3, ContDiff ℝ ∞ (pdc k (pdc k (s.u t))) := fun k =>
    contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply hu_s (e3 k)) (e3 k)
  have hlin_d : HasFDerivAt (fun y : R3 => Complex.I * ∑ k : Fin 3, pdc k (pdc k (s.u t)) y)
      (Complex.I • ∑ k : Fin 3, fderiv ℝ (pdc k (pdc k (s.u t))) x) x := by
    have hsum : HasFDerivAt (fun y : R3 => ∑ k : Fin 3, pdc k (pdc k (s.u t)) y)
        (∑ k : Fin 3, fderiv ℝ (pdc k (pdc k (s.u t))) x) x :=
      HasFDerivAt.fun_sum fun k _ => ((hd2u_cd k).differentiable (by simp) x).hasFDerivAt
    exact hsum.const_mul Complex.I
  have hrho2_d : HasFDerivAt (fun y : R3 => ((rho (s.u t) y ^ 2 : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((2 • rho (s.u t) x ^ (2 - 1)) • fderiv ℝ (rho (s.u t)) x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x
      (((hrho_cd.differentiable (by simp) x).hasFDerivAt).pow 2)
  have hnl_d : HasFDerivAt (fun y : R3 => Complex.I * (((rho (s.u t) y ^ 2 : ℝ) : ℂ) * s.u t y))
      (Complex.I • (((rho (s.u t) x ^ 2 : ℝ) : ℂ) • fderiv ℝ (s.u t) x +
        s.u t x • (Complex.ofRealCLM.comp ((2 • rho (s.u t) x ^ (2 - 1)) • fderiv ℝ (rho (s.u t)) x)))) x :=
    (hrho2_d.mul ((hu_s.differentiable (by simp) x).hasFDerivAt)).const_mul Complex.I
  have hsub_d : HasFDerivAt
      (fun y : R3 => Complex.I * ∑ k : Fin 3, pdc k (pdc k (s.u t)) y -
        Complex.I * (((rho (s.u t) y ^ 2 : ℝ) : ℂ) * s.u t y))
      (Complex.I • (∑ k : Fin 3, fderiv ℝ (pdc k (pdc k (s.u t))) x) -
        Complex.I • (((rho (s.u t) x ^ 2 : ℝ) : ℂ) • fderiv ℝ (s.u t) x +
          s.u t x • (Complex.ofRealCLM.comp ((2 • rho (s.u t) x ^ (2 - 1)) • fderiv ℝ (rho (s.u t)) x)))) x :=
    hlin_d.sub hnl_d
  have hpdc_dtu : pdc j (fun y => deriv (s.u · y) t) x =
      Complex.I * (∑ k : Fin 3, pdc j (pdc k (pdc k (s.u t))) x) -
      Complex.I * (((rho (s.u t) x ^ 2 : ℝ) : ℂ) * pdc j (s.u t) x +
        s.u t x * ((2 * rho (s.u t) x * pd j (rho (s.u t)) x : ℝ) : ℂ)) := by
    rw [hpde_all]
    change fderiv ℝ _ x (e3 j) = _
    rw [hsub_d.fderiv]
    simp only [sub_apply, smul_apply, sum_apply, add_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
    change Complex.I * (∑ k : Fin 3, pdc j (pdc k (pdc k (s.u t))) x) -
      Complex.I * (((rho (s.u t) x ^ 2 : ℝ) : ℂ) * pdc j (s.u t) x +
        s.u t x * (((2 * rho (s.u t) x ^ (2 - 1) * pd j (rho (s.u t)) x : ℝ) : ℂ))) = _
    norm_num
  have hpot_pd : pd j (fun y => ‖s.u t y‖ ^ 6) x = 3 * rho (s.u t) x ^ 2 * pd j (rho (s.u t)) x := by
    have hfun : (fun y : R3 => ‖s.u t y‖ ^ 6) = fun y => rho (s.u t) y ^ 3 := by
      ext y; dsimp only [rho]; ring
    rw [hfun]
    have hpow := ((hrho_cd.differentiable (by simp) x).hasFDerivAt).pow 3
    change fderiv ℝ _ x (e3 j) = _
    rw [hpow.fderiv]
    simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
    change 3 * rho (s.u t) x ^ (3 - 1) * pd j (rho (s.u t)) x = _
    norm_num
  convert hmom_t using 1
  simp_rw [pd_stressTensor_eq hu_s j _ x]
  rw [hdtu_x, hpdc_dtu, hpot_pd]
  have hconj_eq : starRingEnd ℂ (Complex.I * (∑ k : Fin 3, pdc k (pdc k (s.u t)) x) -
      Complex.I * (((rho (s.u t) x ^ 2 : ℝ) : ℂ) * s.u t x)) =
      (-Complex.I) * (∑ k : Fin 3, starRingEnd ℂ (pdc k (pdc k (s.u t)) x)) +
      Complex.I * (((rho (s.u t) x ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (s.u t x)) := by
    rw [map_sub, map_mul, map_mul, map_mul, map_sum, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [hconj_eq]
  have hbar_u : starRingEnd ℂ (s.u t x) * s.u t x = ((rho (s.u t) x : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; rfl
  have hcombine :
      ((-Complex.I) * (∑ k : Fin 3, starRingEnd ℂ (pdc k (pdc k (s.u t)) x)) +
        Complex.I * (((rho (s.u t) x ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (s.u t x))) * pdc j (s.u t) x +
      starRingEnd ℂ (s.u t x) *
        (Complex.I * (∑ k : Fin 3, pdc j (pdc k (pdc k (s.u t))) x) -
          Complex.I * (((rho (s.u t) x ^ 2 : ℝ) : ℂ) * pdc j (s.u t) x +
            s.u t x * ((2 * rho (s.u t) x * pd j (rho (s.u t)) x : ℝ) : ℂ))) =
      Complex.I * (∑ k : Fin 3, (starRingEnd ℂ (s.u t x) * pdc j (pdc k (pdc k (s.u t))) x -
          starRingEnd ℂ (pdc k (pdc k (s.u t)) x) * pdc j (s.u t) x) -
        ((2 * rho (s.u t) x ^ 2 * pd j (rho (s.u t)) x : ℝ) : ℂ)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have h1 : starRingEnd ℂ (s.u t x) * (s.u t x * ((2 * rho (s.u t) x * pd j (rho (s.u t)) x : ℝ) : ℂ)) =
        ((2 * rho (s.u t) x ^ 2 * pd j (rho (s.u t)) x : ℝ) : ℂ) := by
      rw [← mul_assoc, hbar_u]; push_cast; ring
    linear_combination -Complex.I * h1
  rw [hcombine, Complex.I_mul_im, Complex.sub_re, Complex.ofReal_re, Complex.re_sum]
  ring

/- Regularized cutoff interaction Morawetz functional -/

noncomputable def imDensity (ε R : ℝ) (u : R3 → ℂ) (p : R3 × R3) : ℝ :=
  cutoffFun R p.1 * cutoffFun R p.2 *
    (∑ j : Fin 3, gradA ε j (p.1 - p.2) * mom u j p.1) * rho u p.2

noncomputable def imFunc {l : ℝ} (ε R : ℝ) (s : NLSCritical.LocalSchwartzSolution l) (τ : ℝ) : ℝ :=
  ∫ p : R3 × R3, imDensity ε R (s.u τ) p

/- Uniform bound |imFunc ε R s τ| ≤ √2 * M₀^(3/2) * E^(1/2) -/

lemma imFunc_abs_le {l : ℝ} (hl : 0 < l) (s : NLSCritical.LocalSchwartzSolution l)
    {E : ℝ} (hE : ∀ t ∈ Icc (-l) l, NLSCritical.energy (s.u t) ≤ E)
    {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) {τ : ℝ} (hτ : τ ∈ Icc (-l) l) :
    |imFunc ε R s τ| ≤
      Real.sqrt 2 * (∫ x : R3, ‖s.u 0 x‖ ^ 2) ^ (3 / 2 : ℝ) * E ^ (1 / 2 : ℝ) := by
  obtain ⟨hE0, hint_u2, _, hint_du2, hkin_le, _⟩ := energy_components_le s hE hτ
  have hmass : ∫ x : R3, ‖s.u τ x‖ ^ 2 = ∫ x : R3, ‖s.u 0 x‖ ^ 2 :=
    mass_conservation hl s hE hτ
  set M0 : ℝ := ∫ x : R3, ‖s.u 0 x‖ ^ 2
  have hM0_nn : 0 ≤ M0 := integral_nonneg fun _ => sq_nonneg _
  have hcs_x : ∀ c : ℝ, 0 < c →
      |imFunc ε R s τ| ≤ M0 * ((c / 2) * M0 + (1 / (2 * c)) * (2 * E)) := by
    intro c hc
    have hdom_x : Integrable (fun x : R3 =>
        (c / 2) * ‖s.u τ x‖ ^ 2 + (1 / (2 * c)) * ∑ j : Fin 3, ‖pdc j (s.u τ) x‖ ^ 2) volume :=
      (hint_u2.const_mul _).add ((integrable_finsetSum _ fun j _ => hint_du2 j).const_mul _)
    have hdom_prod : Integrable (fun p : R3 × R3 =>
        ((c / 2) * ‖s.u τ p.1‖ ^ 2 + (1 / (2 * c)) * ∑ j : Fin 3, ‖pdc j (s.u τ) p.1‖ ^ 2) *
          ‖s.u τ p.2‖ ^ 2) volume :=
      hdom_x.mul_prod hint_u2
    have hpw : ∀ p : R3 × R3, ‖imDensity ε R (s.u τ) p‖ ≤
        ((c / 2) * ‖s.u τ p.1‖ ^ 2 + (1 / (2 * c)) * ∑ j : Fin 3, ‖pdc j (s.u τ) p.1‖ ^ 2) *
          ‖s.u τ p.2‖ ^ 2 := fun p => by
      dsimp only [imDensity, rho]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (cutoffFun_nonneg R p.1), abs_of_nonneg (cutoffFun_nonneg R p.2),
        abs_of_nonneg (sq_nonneg ‖s.u τ p.2‖)]
      have hcut : cutoffFun R p.1 * cutoffFun R p.2 ≤ 1 := by
        calc cutoffFun R p.1 * cutoffFun R p.2 ≤ 1 * 1 :=
              mul_le_mul (cutoffFun_le_one _ _) (cutoffFun_le_one _ _) (cutoffFun_nonneg _ _) zero_le_one
          _ = 1 := one_mul 1
      have hsum_sq : (∑ j : Fin 3, gradA ε j (p.1 - p.2) * mom (s.u τ) j p.1) ^ 2 ≤
          ‖s.u τ p.1‖ ^ 2 * (∑ j : Fin 3, ‖pdc j (s.u τ) p.1‖ ^ 2) := by
        have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun j : Fin 3 => gradA ε j (p.1 - p.2)) (fun j : Fin 3 => mom (s.u τ) j p.1)
        have hmom_sq : ∀ j : Fin 3, mom (s.u τ) j p.1 ^ 2 ≤ ‖s.u τ p.1‖ ^ 2 * ‖pdc j (s.u τ) p.1‖ ^ 2 := by
          intro j
          have h1 : |mom (s.u τ) j p.1| ≤ ‖s.u τ p.1‖ * ‖pdc j (s.u τ) p.1‖ := by
            calc |mom (s.u τ) j p.1|
                ≤ ‖starRingEnd ℂ (s.u τ p.1) * pdc j (s.u τ) p.1‖ := Complex.abs_im_le_norm _
              _ = ‖s.u τ p.1‖ * ‖pdc j (s.u τ) p.1‖ := by rw [norm_mul, Complex.norm_conj]
          calc mom (s.u τ) j p.1 ^ 2 = |mom (s.u τ) j p.1| ^ 2 := (sq_abs _).symm
            _ ≤ (‖s.u τ p.1‖ * ‖pdc j (s.u τ) p.1‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
            _ = ‖s.u τ p.1‖ ^ 2 * ‖pdc j (s.u τ) p.1‖ ^ 2 := by ring
        calc (∑ j : Fin 3, gradA ε j (p.1 - p.2) * mom (s.u τ) j p.1) ^ 2
            ≤ (∑ j : Fin 3, gradA ε j (p.1 - p.2) ^ 2) * (∑ j : Fin 3, mom (s.u τ) j p.1 ^ 2) := hcs1
          _ ≤ 1 * (∑ j : Fin 3, ‖s.u τ p.1‖ ^ 2 * ‖pdc j (s.u τ) p.1‖ ^ 2) :=
              mul_le_mul (sum_gradA_sq_le_one hε _) (Finset.sum_le_sum fun j _ => hmom_sq j)
                (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
          _ = ‖s.u τ p.1‖ ^ 2 * (∑ j : Fin 3, ‖pdc j (s.u τ) p.1‖ ^ 2) := by
              rw [one_mul, ← Finset.mul_sum]
      have hamgm : |∑ j : Fin 3, gradA ε j (p.1 - p.2) * mom (s.u τ) j p.1| ≤
          (c / 2) * ‖s.u τ p.1‖ ^ 2 + (1 / (2 * c)) * ∑ j : Fin 3, ‖pdc j (s.u τ) p.1‖ ^ 2 := by
        set S : ℝ := ∑ j : Fin 3, ‖pdc j (s.u τ) p.1‖ ^ 2
        have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hrhs_nn : 0 ≤ (c / 2) * ‖s.u τ p.1‖ ^ 2 + (1 / (2 * c)) * S := by positivity
        have hsq : |∑ j : Fin 3, gradA ε j (p.1 - p.2) * mom (s.u τ) j p.1| ^ 2 ≤
            ((c / 2) * ‖s.u τ p.1‖ ^ 2 + (1 / (2 * c)) * S) ^ 2 := by
          rw [sq_abs]
          have hdiff : ((c / 2) * ‖s.u τ p.1‖ ^ 2 + (1 / (2 * c)) * S) ^ 2 -
              ‖s.u τ p.1‖ ^ 2 * S =
              ((c / 2) * ‖s.u τ p.1‖ ^ 2 - (1 / (2 * c)) * S) ^ 2 := by
            have hcne : c ≠ 0 := hc.ne'; field_simp; ring
          linarith [sq_nonneg ((c / 2) * ‖s.u τ p.1‖ ^ 2 - (1 / (2 * c)) * S)]
        exact le_of_sq_le_sq hsq hrhs_nn
      calc cutoffFun R p.1 * cutoffFun R p.2 *
              |∑ j : Fin 3, gradA ε j (p.1 - p.2) * mom (s.u τ) j p.1| * ‖s.u τ p.2‖ ^ 2
          ≤ 1 * ((c / 2) * ‖s.u τ p.1‖ ^ 2 + (1 / (2 * c)) * ∑ j : Fin 3, ‖pdc j (s.u τ) p.1‖ ^ 2) *
              ‖s.u τ p.2‖ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hcut hamgm (abs_nonneg _) zero_le_one) (sq_nonneg _)
        _ = _ := by rw [one_mul]
    calc |imFunc ε R s τ|
        = ‖∫ p : R3 × R3, imDensity ε R (s.u τ) p‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ p : R3 × R3, ‖imDensity ε R (s.u τ) p‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ p : R3 × R3, ((c / 2) * ‖s.u τ p.1‖ ^ 2 +
            (1 / (2 * c)) * ∑ j : Fin 3, ‖pdc j (s.u τ) p.1‖ ^ 2) * ‖s.u τ p.2‖ ^ 2 :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hdom_prod
            (Eventually.of_forall hpw)
      _ = (∫ x : R3, (c / 2) * ‖s.u τ x‖ ^ 2 +
            (1 / (2 * c)) * ∑ j : Fin 3, ‖pdc j (s.u τ) x‖ ^ 2) * (∫ y : R3, ‖s.u τ y‖ ^ 2) := by
          rw [Measure.volume_eq_prod]
          exact integral_prod_mul
            (fun x : R3 => (c / 2) * ‖s.u τ x‖ ^ 2 + (1 / (2 * c)) * ∑ j : Fin 3, ‖pdc j (s.u τ) x‖ ^ 2)
            (fun y : R3 => ‖s.u τ y‖ ^ 2)
      _ = ((c / 2) * M0 + (1 / (2 * c)) * ∑ j : Fin 3, ∫ x : R3, ‖pdc j (s.u τ) x‖ ^ 2) * M0 := by
          rw [integral_add (hint_u2.const_mul _)
            ((integrable_finsetSum _ fun j _ => hint_du2 j).const_mul _),
            integral_const_mul, integral_const_mul,
            integral_finsetSum _ fun j _ => hint_du2 j, hmass]
      _ ≤ ((c / 2) * M0 + (1 / (2 * c)) * (2 * E)) * M0 := by
          have hstep : (1 / (2 * c)) * ∑ j : Fin 3, ∫ x : R3, ‖pdc j (s.u τ) x‖ ^ 2 ≤
              (1 / (2 * c)) * (2 * E) :=
            mul_le_mul_of_nonneg_left hkin_le (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith) hM0_nn
      _ = M0 * ((c / 2) * M0 + (1 / (2 * c)) * (2 * E)) := mul_comm _ _
  by_cases hM0 : M0 = 0
  · have h0 := hcs_x 1 one_pos
    rw [hM0] at h0 ⊢
    simpa [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)] using h0
  · have hM0_pos : 0 < M0 := lt_of_le_of_ne hM0_nn (Ne.symm hM0)
    by_cases hE_zero : E = 0
    · have hle : ∀ c > 0, |imFunc ε R s τ| ≤ (c / 2) * M0 ^ 2 := fun c hc => by
        have h := hcs_x c hc; rw [hE_zero] at h; linarith
      have him0 : |imFunc ε R s τ| ≤ 0 := by
        by_contra hgt; push Not at hgt
        have hc_pos : 0 < |imFunc ε R s τ| / M0 ^ 2 := by positivity
        have h := hle (|imFunc ε R s τ| / M0 ^ 2) hc_pos
        have hsimp : (|imFunc ε R s τ| / M0 ^ 2) / 2 * M0 ^ 2 = |imFunc ε R s τ| / 2 := by
          field_simp
        linarith
      rw [hE_zero, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_zero]
      exact him0
    · have hE_pos : 0 < E := lt_of_le_of_ne hE0 (Ne.symm hE_zero)
      let c : ℝ := Real.sqrt (2 * E / M0)
      have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
      have h := hcs_x c hc_pos
      have hrhs : M0 * ((c / 2) * M0 + (1 / (2 * c)) * (2 * E)) =
          Real.sqrt 2 * M0 ^ (3 / 2 : ℝ) * E ^ (1 / 2 : ℝ) := by
        have hc_sq : c ^ 2 = 2 * E / M0 := Real.sq_sqrt (by positivity)
        have hc_ne : c ≠ 0 := hc_pos.ne'
        have hM_ne : M0 ≠ 0 := hM0_pos.ne'
        have hc_sq' : c ^ 2 * M0 = 2 * E := by rw [hc_sq]; field_simp
        have h1 : (c / 2) * M0 + (1 / (2 * c)) * (2 * E) = c * M0 := by
          have : (1 / (2 * c)) * (2 * E) = (c / 2) * M0 := by
            field_simp; linarith
          linarith
        rw [h1]
        have hpowM : M0 ^ (3 / 2 : ℝ) = M0 * Real.sqrt M0 := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hM0_pos, Real.rpow_one,
            Real.sqrt_eq_rpow]
        have hpowE : E ^ (1 / 2 : ℝ) = Real.sqrt E := (Real.sqrt_eq_rpow E).symm
        rw [hpowM, hpowE]
        have hc_split : c = Real.sqrt 2 * Real.sqrt E / Real.sqrt M0 := by
          dsimp only [c]
          rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
        rw [hc_split]
        have hsqM : Real.sqrt M0 * Real.sqrt M0 = M0 := Real.mul_self_sqrt hM0_nn
        have hsqM_ne : Real.sqrt M0 ≠ 0 := (Real.sqrt_pos.mpr hM0_pos).ne'
        field_simp
        nlinarith [hsqM]
      rwa [hrhs] at h

/- Modular spatial IBP definitions and lemmas for the cutoff interaction Morawetz functional -/

noncomputable def imDtrho (u : R3 → ℂ) (y : R3) : ℝ :=
  -2 * ∑ k : Fin 3, (starRingEnd ℂ (u y) * pdc k (pdc k u) y).im

noncomputable def imDtmom (u : R3 → ℂ) (j : Fin 3) (x : R3) : ℝ :=
  (∑ k : Fin 3, (starRingEnd ℂ (u x) * pdc j (pdc k (pdc k u)) x -
    starRingEnd ℂ (pdc k (pdc k u) x) * pdc j u x).re) -
  (2 / 3) * (3 * rho u x ^ 2 * (2 * (starRingEnd ℂ (u x) * pdc j u x).re))

noncomputable def imD1 (ε R : ℝ) (u : R3 → ℂ) (p : R3 × R3) : ℝ :=
  cutoffFun R p.1 * cutoffFun R p.2 *
    (∑ j : Fin 3, gradA ε j (p.1 - p.2) * imDtmom u j p.1) * rho u p.2

noncomputable def imD2 (ε R : ℝ) (u : R3 → ℂ) (p : R3 × R3) : ℝ :=
  cutoffFun R p.1 * cutoffFun R p.2 *
    (∑ j : Fin 3, gradA ε j (p.1 - p.2) * mom u j p.1) * imDtrho u p.2

noncomputable def imMainBilap (ε R : ℝ) (u : R3 → ℂ) (p : R3 × R3) : ℝ :=
  (1 / 2) * (cutoffFun R p.1 * cutoffFun R p.2 * negBilapA ε (p.1 - p.2) * rho u p.1 * rho u p.2)

noncomputable def imErr3 (ε R : ℝ) (u : R3 → ℂ) (p : R3 × R3) : ℝ :=
  -(1 / 2) * cutoffFun R p.2 * rho u p.1 * rho u p.2 *
    ∑ j : Fin 3, ∑ k : Fin 3,
      (2 * pd k (cutoffFun R) p.1 * pd k (hessA ε j j) (p.1 - p.2) +
       pd j (cutoffFun R) p.1 * pd k (hessA ε j k) (p.1 - p.2) +
       pd k (pd j (cutoffFun R)) p.1 * hessA ε j k (p.1 - p.2) +
       pd k (pd k (cutoffFun R)) p.1 * hessA ε j j (p.1 - p.2) +
       pd j (pd k (cutoffFun R)) p.1 * hessA ε j k (p.1 - p.2) +
       pd k (pd j (pd k (cutoffFun R))) p.1 * gradA ε j (p.1 - p.2))

noncomputable def imMainHess (ε R : ℝ) (u : R3 → ℂ) (p : R3 × R3) : ℝ :=
  2 * cutoffFun R p.1 * cutoffFun R p.2 *
    (∑ j : Fin 3, ∑ k : Fin 3, hessA ε j k (p.1 - p.2) * (starRingEnd ℂ (pdc j u p.1) * pdc k u p.1).re) *
    rho u p.2

noncomputable def imErrSt (ε R : ℝ) (u : R3 → ℂ) (p : R3 × R3) : ℝ :=
  2 * cutoffFun R p.2 *
    (∑ j : Fin 3, ∑ k : Fin 3, pd k (cutoffFun R) p.1 * gradA ε j (p.1 - p.2) *
      (starRingEnd ℂ (pdc j u p.1) * pdc k u p.1).re) * rho u p.2

noncomputable def imMainPot (ε R : ℝ) (u : R3 → ℂ) (p : R3 × R3) : ℝ :=
  (2 / 3) * cutoffFun R p.1 * cutoffFun R p.2 * lapA ε (p.1 - p.2) * ‖u p.1‖ ^ 6 * rho u p.2

noncomputable def imErrPot (ε R : ℝ) (u : R3 → ℂ) (p : R3 × R3) : ℝ :=
  (2 / 3) * cutoffFun R p.2 *
    (∑ j : Fin 3, pd j (cutoffFun R) p.1 * gradA ε j (p.1 - p.2)) * ‖u p.1‖ ^ 6 * rho u p.2

noncomputable def imMainCross (ε R : ℝ) (u : R3 → ℂ) (p : R3 × R3) : ℝ :=
  -2 * cutoffFun R p.1 * cutoffFun R p.2 *
    (∑ j : Fin 3, ∑ k : Fin 3, hessA ε j k (p.1 - p.2) * mom u j p.1 * mom u k p.2)

noncomputable def imErrI2 (ε R : ℝ) (u : R3 → ℂ) (p : R3 × R3) : ℝ :=
  2 * cutoffFun R p.1 *
    (∑ j : Fin 3, ∑ k : Fin 3, pd k (cutoffFun R) p.2 * gradA ε j (p.1 - p.2) *
      mom u j p.1 * mom u k p.2)

lemma pd_cutoffFun_zero_outside {R : ℝ} (hR : 0 < R) (j k m : Fin 3) {x : R3} (hx : 2 * R < ‖x‖) :
    pd j (cutoffFun R) x = 0 ∧ pd k (pd j (cutoffFun R)) x = 0 ∧
    pd m (pd k (pd j (cutoffFun R))) x = 0 := by
  have hev0 : cutoffFun R =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem
      ((Metric.isClosed_closedBall (x := (0 : R3)) (ε := 2 * R)).isOpen_compl.mem_nhds
        (by simp [Metric.mem_closedBall, dist_zero_right, not_le.mpr hx]))
      fun y hy => cutoffFun_eq_zero_of_le_norm hR
        (by simp [Metric.mem_closedBall, dist_zero_right] at hy; linarith)
  have hev1 : pd j (cutoffFun R) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [hev0.eventually_nhds] with y hy
    change fderiv ℝ (cutoffFun R) y (e3 j) = 0
    rw [Filter.EventuallyEq.fderiv_eq hy, fderiv_const_apply]; simp
  have hev2 : pd k (pd j (cutoffFun R)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [hev1.eventually_nhds] with y hy
    change fderiv ℝ (pd j (cutoffFun R)) y (e3 k) = 0
    rw [Filter.EventuallyEq.fderiv_eq hy, fderiv_const_apply]; simp
  have h3 : pd m (pd k (pd j (cutoffFun R))) x = 0 := by
    change fderiv ℝ (pd k (pd j (cutoffFun R))) x (e3 m) = 0
    rw [Filter.EventuallyEq.fderiv_eq hev2, fderiv_const_apply]; simp
  exact ⟨hev1.self_of_nhds, hev2.self_of_nhds, h3⟩

lemma integrable_prod_of_compact_box {R : ℝ} (F : R3 × R3 → ℝ) (hFc : Continuous F)
    (hFs : ∀ p : R3 × R3, 2 * R < ‖p.1‖ ∨ 2 * R < ‖p.2‖ → F p = 0) :
    Integrable F volume := by
  have hK : IsCompact (Metric.closedBall (0 : R3) (2 * R) ×ˢ Metric.closedBall (0 : R3) (2 * R)) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hsupp : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact hK fun p hp => by
      by_contra h
      have hor : 2 * R < ‖p.1‖ ∨ 2 * R < ‖p.2‖ := by
        by_contra h2; push Not at h2
        exact h ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using h2.1,
                 by simpa [Metric.mem_closedBall, dist_zero_right] using h2.2⟩
      exact hp (hFs p hor)
  exact hFc.integrable_of_hasCompactSupport hsupp

lemma spatial_im_D1_ibp {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) {u : R3 → ℂ} (hu : ContDiff ℝ ∞ u) :
    Integrable (imD1 ε R u) volume ∧
    Integrable (imMainHess ε R u) volume ∧
    ∫ p : R3 × R3, imD1 ε R u p =
      (∫ p : R3 × R3, imMainBilap ε R u p) + (∫ p : R3 × R3, imErr3 ε R u p) +
      (∫ p : R3 × R3, imMainHess ε R u p) + (∫ p : R3 × R3, imErrSt ε R u p) +
      (∫ p : R3 × R3, imMainPot ε R u p) + (∫ p : R3 × R3, imErrPot ε R u p) := by
  have hrho_cd : ContDiff ℝ ∞ (rho u) := contDiff_rho hu
  have hdu_cd : ∀ j : Fin 3, ContDiff ℝ ∞ (pdc j u) := fun j => contDiff_infty_fderiv_apply hu (e3 j)
  have hd2u_cd : ∀ j k : Fin 3, ContDiff ℝ ∞ (pdc k (pdc j u)) := fun j k =>
    contDiff_infty_fderiv_apply (hdu_cd j) (e3 k)
  have hd3u_cd : ∀ j k m : Fin 3, ContDiff ℝ ∞ (pdc m (pdc k (pdc j u))) := fun j k m =>
    contDiff_infty_fderiv_apply (hd2u_cd j k) (e3 m)
  have hre_du_cd : ∀ j k : Fin 3, ContDiff ℝ ∞ (fun x => (starRingEnd ℂ (pdc j u x) * pdc k u x).re) :=
    fun j k => Complex.reCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp (hdu_cd j)).mul (hdu_cd k))
  have hu6_cd : ContDiff ℝ ∞ (fun x => ‖u x‖ ^ 6) := by
    have h6 : (fun x : R3 => ‖u x‖ ^ 6) = fun x => rho u x ^ 3 := by ext x; dsimp only [rho]; ring
    rw [h6]; exact hrho_cd.pow 3
  have hdtmom_c : ∀ j : Fin 3, Continuous (imDtmom u j) := fun j => by
    refine (continuous_finset_sum _ fun k _ => ?_).sub ?_
    · exact Complex.continuous_re.comp
        (((Complex.conjCLE.continuous.comp hu.continuous).mul (hd3u_cd k k j).continuous).sub
          ((Complex.conjCLE.continuous.comp (hd2u_cd k k).continuous).mul (hdu_cd j).continuous))
    · refine continuous_const.mul ((continuous_const.mul (hrho_cd.continuous.pow 2)).mul ?_)
      exact continuous_const.mul (Complex.continuous_re.comp
        ((Complex.conjCLE.continuous.comp hu.continuous).mul (hdu_cd j).continuous))
  have hD1_int : Integrable (imD1 ε R u) volume :=
    integrable_prod_of_compact_box (imD1 ε R u)
      (((((contDiff_cutoffFun R).continuous.comp continuous_fst).mul
        ((contDiff_cutoffFun R).continuous.comp continuous_snd)).mul
        (continuous_finset_sum _ fun j _ =>
          ((contDiff_gradA hε j).continuous.comp (continuous_fst.sub continuous_snd)).mul
            ((hdtmom_c j).comp continuous_fst))).mul (hrho_cd.continuous.comp continuous_snd))
      fun p hor => by
        dsimp only [imD1]
        rcases hor with h1 | h2
        · rw [cutoffFun_eq_zero_of_le_norm hR h1.le]; ring
        · rw [cutoffFun_eq_zero_of_le_norm hR h2.le]; ring
  have hInt_MainBilap : Integrable (imMainBilap ε R u) volume :=
    integrable_prod_of_compact_box (imMainBilap ε R u)
      (continuous_const.mul ((((((contDiff_cutoffFun R).continuous.comp continuous_fst).mul
        ((contDiff_cutoffFun R).continuous.comp continuous_snd)).mul
        (((continuous_const.div (((contDiff_rEps hε).continuous.pow 7))
          fun z => pow_ne_zero 7 (rEps_pos hε z).ne').comp (continuous_fst.sub continuous_snd)))).mul
        (hrho_cd.continuous.comp continuous_fst)).mul (hrho_cd.continuous.comp continuous_snd)))
      fun p hor => by
        dsimp only [imMainBilap]
        rcases hor with h1 | h2
        · rw [cutoffFun_eq_zero_of_le_norm hR h1.le]; ring
        · rw [cutoffFun_eq_zero_of_le_norm hR h2.le]; ring
  have hErr3_c : Continuous (imErr3 ε R u) := by
    have hpref : Continuous (fun p : R3 × R3 => -(1 / 2) * cutoffFun R p.2 * rho u p.1 * rho u p.2) :=
      ((continuous_const.mul ((contDiff_cutoffFun R).continuous.comp continuous_snd)).mul
        (hrho_cd.continuous.comp continuous_fst)).mul (hrho_cd.continuous.comp continuous_snd)
    have hterm_c : ∀ j k : Fin 3, Continuous (fun p : R3 × R3 =>
        2 * pd k (cutoffFun R) p.1 * pd k (hessA ε j j) (p.1 - p.2) +
        pd j (cutoffFun R) p.1 * pd k (hessA ε j k) (p.1 - p.2) +
        pd k (pd j (cutoffFun R)) p.1 * hessA ε j k (p.1 - p.2) +
        pd k (pd k (cutoffFun R)) p.1 * hessA ε j j (p.1 - p.2) +
        pd j (pd k (cutoffFun R)) p.1 * hessA ε j k (p.1 - p.2) +
        pd k (pd j (pd k (cutoffFun R))) p.1 * gradA ε j (p.1 - p.2)) := fun j k => by
      have hc1 : Continuous (fun p : R3 × R3 => pd k (cutoffFun R) p.1) :=
        (contDiff_infty_fderiv_apply (contDiff_cutoffFun R) (e3 k)).continuous.comp continuous_fst
      have hc1j : Continuous (fun p : R3 × R3 => pd j (cutoffFun R) p.1) :=
        (contDiff_infty_fderiv_apply (contDiff_cutoffFun R) (e3 j)).continuous.comp continuous_fst
      have hc2kj : Continuous (fun p : R3 × R3 => pd k (pd j (cutoffFun R)) p.1) :=
        (contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply (contDiff_cutoffFun R) (e3 j)) (e3 k)).continuous.comp continuous_fst
      have hc2kk : Continuous (fun p : R3 × R3 => pd k (pd k (cutoffFun R)) p.1) :=
        (contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply (contDiff_cutoffFun R) (e3 k)) (e3 k)).continuous.comp continuous_fst
      have hc2jk : Continuous (fun p : R3 × R3 => pd j (pd k (cutoffFun R)) p.1) :=
        (contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply (contDiff_cutoffFun R) (e3 k)) (e3 j)).continuous.comp continuous_fst
      have hc3 : Continuous (fun p : R3 × R3 => pd k (pd j (pd k (cutoffFun R))) p.1) :=
        (contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply (contDiff_cutoffFun R) (e3 k)) (e3 j)) (e3 k)).continuous.comp continuous_fst
      have hg : Continuous (fun p : R3 × R3 => gradA ε j (p.1 - p.2)) :=
        (contDiff_gradA hε j).continuous.comp (continuous_fst.sub continuous_snd)
      have hhjk : Continuous (fun p : R3 × R3 => hessA ε j k (p.1 - p.2)) :=
        (contDiff_hessA hε j k).continuous.comp (continuous_fst.sub continuous_snd)
      have hhjj : Continuous (fun p : R3 × R3 => hessA ε j j (p.1 - p.2)) :=
        (contDiff_hessA hε j j).continuous.comp (continuous_fst.sub continuous_snd)
      have hphjj : Continuous (fun p : R3 × R3 => pd k (hessA ε j j) (p.1 - p.2)) :=
        (contDiff_infty_fderiv_apply (contDiff_hessA hε j j) (e3 k)).continuous.comp (continuous_fst.sub continuous_snd)
      have hphjk : Continuous (fun p : R3 × R3 => pd k (hessA ε j k) (p.1 - p.2)) :=
        (contDiff_infty_fderiv_apply (contDiff_hessA hε j k) (e3 k)).continuous.comp (continuous_fst.sub continuous_snd)
      exact ((((((continuous_const.mul hc1).mul hphjj).add (hc1j.mul hphjk)).add
        (hc2kj.mul hhjk)).add (hc2kk.mul hhjj)).add (hc2jk.mul hhjk)).add (hc3.mul hg)
    exact hpref.mul (continuous_finset_sum _ fun j _ => continuous_finset_sum _ fun k _ => hterm_c j k)
  have hInt_Err3 : Integrable (imErr3 ε R u) volume :=
    integrable_prod_of_compact_box (imErr3 ε R u) hErr3_c
      fun p hor => by
        dsimp only [imErr3]
        rcases hor with h1 | h2
        · suffices h0 : ∀ j k : Fin 3,
              2 * pd k (cutoffFun R) p.1 * pd k (hessA ε j j) (p.1 - p.2) +
              pd j (cutoffFun R) p.1 * pd k (hessA ε j k) (p.1 - p.2) +
              pd k (pd j (cutoffFun R)) p.1 * hessA ε j k (p.1 - p.2) +
              pd k (pd k (cutoffFun R)) p.1 * hessA ε j j (p.1 - p.2) +
              pd j (pd k (cutoffFun R)) p.1 * hessA ε j k (p.1 - p.2) +
              pd k (pd j (pd k (cutoffFun R))) p.1 * gradA ε j (p.1 - p.2) = 0 by simp [h0]
          intro j k
          have ha := pd_cutoffFun_zero_outside hR k j k h1
          have hb := pd_cutoffFun_zero_outside hR j k k h1
          have hc := pd_cutoffFun_zero_outside hR k k k h1
          rw [ha.1, hb.1, hb.2.1, hc.2.1, ha.2.1, ha.2.2]; ring
        · rw [cutoffFun_eq_zero_of_le_norm hR h2.le]; ring
  have hInt_MainHess : Integrable (imMainHess ε R u) volume :=
    integrable_prod_of_compact_box (imMainHess ε R u)
      ((((continuous_const.mul ((contDiff_cutoffFun R).continuous.comp continuous_fst)).mul
        ((contDiff_cutoffFun R).continuous.comp continuous_snd)).mul
        (continuous_finset_sum _ fun j _ => continuous_finset_sum _ fun k _ =>
          ((contDiff_hessA hε j k).continuous.comp (continuous_fst.sub continuous_snd)).mul
            ((hre_du_cd j k).continuous.comp continuous_fst))).mul
        (hrho_cd.continuous.comp continuous_snd))
      fun p hor => by
        dsimp only [imMainHess]
        rcases hor with h1 | h2
        · rw [cutoffFun_eq_zero_of_le_norm hR h1.le]; ring
        · rw [cutoffFun_eq_zero_of_le_norm hR h2.le]; ring
  have hInt_ErrSt : Integrable (imErrSt ε R u) volume :=
    integrable_prod_of_compact_box (imErrSt ε R u)
      (((continuous_const.mul ((contDiff_cutoffFun R).continuous.comp continuous_snd)).mul
        (continuous_finset_sum _ fun j _ => continuous_finset_sum _ fun k _ =>
          (((contDiff_infty_fderiv_apply (contDiff_cutoffFun R) (e3 k)).continuous.comp continuous_fst).mul
            ((contDiff_gradA hε j).continuous.comp (continuous_fst.sub continuous_snd))).mul
            ((hre_du_cd j k).continuous.comp continuous_fst))).mul
        (hrho_cd.continuous.comp continuous_snd))
      fun p hor => by
        dsimp only [imErrSt]
        rcases hor with h1 | h2
        · have hz : ∀ k : Fin 3, pd k (cutoffFun R) p.1 = 0 := fun k => (pd_cutoffFun_zero_outside hR k k k h1).1
          simp [hz]
        · rw [cutoffFun_eq_zero_of_le_norm hR h2.le]; ring
  have hInt_MainPot : Integrable (imMainPot ε R u) volume :=
    integrable_prod_of_compact_box (imMainPot ε R u)
      ((((((continuous_const.mul ((contDiff_cutoffFun R).continuous.comp continuous_fst)).mul
        ((contDiff_cutoffFun R).continuous.comp continuous_snd)).mul
        (((continuous_const.div (contDiff_rEps hε).continuous fun z => (rEps_pos hε z).ne').add
          (continuous_const.div ((contDiff_rEps hε).continuous.pow 3)
            fun z => pow_ne_zero 3 (rEps_pos hε z).ne')).comp
          (continuous_fst.sub continuous_snd))).mul
        (hu6_cd.continuous.comp continuous_fst)).mul (hrho_cd.continuous.comp continuous_snd)))
      fun p hor => by
        dsimp only [imMainPot]
        rcases hor with h1 | h2
        · rw [cutoffFun_eq_zero_of_le_norm hR h1.le]; ring
        · rw [cutoffFun_eq_zero_of_le_norm hR h2.le]; ring
  have hInt_ErrPot : Integrable (imErrPot ε R u) volume :=
    integrable_prod_of_compact_box (imErrPot ε R u)
      ((((continuous_const.mul ((contDiff_cutoffFun R).continuous.comp continuous_snd)).mul
        (continuous_finset_sum _ fun j _ =>
          ((contDiff_infty_fderiv_apply (contDiff_cutoffFun R) (e3 j)).continuous.comp continuous_fst).mul
            ((contDiff_gradA hε j).continuous.comp (continuous_fst.sub continuous_snd)))).mul
        (hu6_cd.continuous.comp continuous_fst)).mul (hrho_cd.continuous.comp continuous_snd))
      fun p hor => by
        dsimp only [imErrPot]
        rcases hor with h1 | h2
        · have hz : ∀ j : Fin 3, pd j (cutoffFun R) p.1 = 0 := fun j => (pd_cutoffFun_zero_outside hR j j j h1).1
          simp [hz]
        · rw [cutoffFun_eq_zero_of_le_norm hR h2.le]; ring
  refine ⟨hD1_int, hInt_MainHess, ?_⟩
  have hdtmom_eq : ∀ j x, imDtmom u j x =
      (∑ k : Fin 3, ((1 / 2) * pd k (pd j (pd k (rho u))) x -
        2 * pd k (fun y => (starRingEnd ℂ (pdc j u y) * pdc k u y).re) x)) -
      (2 / 3) * pd j (fun y => ‖u y‖ ^ 6) x := fun j x => by
    dsimp only [imDtmom]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [← pd_stressTensor_eq hu j k x]
      unfold stressTensor
      have hd1 : DifferentiableAt ℝ (pd j (pd k (rho u))) x :=
        (contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply hrho_cd (e3 k)) (e3 j)).differentiable (by simp) x
      have hd2 : DifferentiableAt ℝ (fun y => (starRingEnd ℂ (pdc j u y) * pdc k u y).re) x :=
        (hre_du_cd j k).differentiable (by simp) x
      rw [pd_sub (hd1.const_mul (1 / 2)) (hd2.const_mul 2) k,
        pd_const_mul (1 / 2) hd1 k, pd_const_mul 2 hd2 k]
    · congr 1
      have hfun : (fun y : R3 => ‖u y‖ ^ 6) = fun y => rho u y ^ 3 := by
        ext y; dsimp only [rho]; ring
      have hpow := ((hrho_cd.differentiable (by simp) x).hasFDerivAt).pow 3
      symm; change fderiv ℝ (fun y => ‖u y‖ ^ 6) x (e3 j) = _
      rw [hfun, hpow.fderiv]
      simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
      change 3 * rho u x ^ (3 - 1) * pd j (rho u) x = _
      rw [pd_rho_eq hu j x]
  have hpd1_g : ∀ (j k : Fin 3) (x y : R3),
      pd k (fun z => gradA ε j (z - y)) x = hessA ε j k (x - y) := fun j k x y => by
    rw [pd_translate ((contDiff_gradA hε j).differentiable (by simp) _) k, pd_gradA hε j k]
  have hpd2_g : ∀ (j k m : Fin 3) (x y : R3),
      pd m (pd k (fun z => gradA ε j (z - y))) x = pd m (hessA ε j k) (x - y) := fun j k m x y => by
    have hfun : pd k (fun z => gradA ε j (z - y)) = fun z => hessA ε j k (z - y) :=
      funext fun z => hpd1_g j k z y
    rw [hfun, pd_translate ((contDiff_hessA hε j k).differentiable (by simp) _) m]
  have hi12 : Integrable (fun p : R3 × R3 => imMainBilap ε R u p + imErr3 ε R u p) volume :=
    hInt_MainBilap.add hInt_Err3
  have hi123 : Integrable (fun p : R3 × R3 => imMainBilap ε R u p + imErr3 ε R u p + imMainHess ε R u p) volume :=
    hi12.add hInt_MainHess
  have hi1234 : Integrable (fun p : R3 × R3 =>
      imMainBilap ε R u p + imErr3 ε R u p + imMainHess ε R u p + imErrSt ε R u p) volume :=
    hi123.add hInt_ErrSt
  have hi12345 : Integrable (fun p : R3 × R3 =>
      imMainBilap ε R u p + imErr3 ε R u p + imMainHess ε R u p + imErrSt ε R u p + imMainPot ε R u p) volume :=
    hi1234.add hInt_MainPot
  have hsum_int : Integrable (fun p : R3 × R3 =>
      imMainBilap ε R u p + imErr3 ε R u p + imMainHess ε R u p +
      imErrSt ε R u p + imMainPot ε R u p + imErrPot ε R u p) volume :=
    hi12345.add hInt_ErrPot
  rw [← integral_add hInt_MainBilap hInt_Err3, ← integral_add hi12 hInt_MainHess,
    ← integral_add hi123 hInt_ErrSt, ← integral_add hi1234 hInt_MainPot,
    ← integral_add hi12345 hInt_ErrPot]
  rw [Measure.volume_eq_prod, integral_prod_symm _ hD1_int, integral_prod_symm _ hsum_int]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  let φ : Fin 3 → R3 → ℝ := fun j x => cutoffFun R x * gradA ε j (x - y)
  have hφ_cd : ∀ j : Fin 3, ContDiff ℝ ∞ (φ j) := fun j =>
    (contDiff_cutoffFun R).mul ((contDiff_gradA hε j).comp (contDiff_id.sub contDiff_const))
  have hφ_supp : ∀ j : Fin 3, HasCompactSupport (φ j) := fun j =>
    (hasCompactSupport_cutoffFun hR).mul_right
  have hL_eq : ∫ x : R3, imD1 ε R u (x, y) = cutoffFun R y * rho u y *
      ((1 / 2) * (∑ j : Fin 3, ∑ k : Fin 3, ∫ x : R3, φ j x * pd k (pd j (pd k (rho u))) x) -
       2 * (∑ j : Fin 3, ∑ k : Fin 3, ∫ x : R3, φ j x * pd k (fun z => (starRingEnd ℂ (pdc j u z) * pdc k u z).re) x) -
       (2 / 3) * (∑ j : Fin 3, ∫ x : R3, φ j x * pd j (fun z => ‖u z‖ ^ 6) x)) := by
    have hpt : ∀ x : R3, imD1 ε R u (x, y) = cutoffFun R y * rho u y *
        ((1 / 2) * (∑ j : Fin 3, ∑ k : Fin 3, φ j x * pd k (pd j (pd k (rho u))) x) -
         2 * (∑ j : Fin 3, ∑ k : Fin 3, φ j x * pd k (fun z => (starRingEnd ℂ (pdc j u z) * pdc k u z).re) x) -
         (2 / 3) * (∑ j : Fin 3, φ j x * pd j (fun z => ‖u z‖ ^ 6) x)) := fun x => by
      dsimp only [imD1, φ]
      have hsum_eq : cutoffFun R x * (∑ j : Fin 3, gradA ε j (x - y) * imDtmom u j x) =
          (1 / 2) * (∑ j : Fin 3, ∑ k : Fin 3, (cutoffFun R x * gradA ε j (x - y)) * pd k (pd j (pd k (rho u))) x) -
          2 * (∑ j : Fin 3, ∑ k : Fin 3, (cutoffFun R x * gradA ε j (x - y)) * pd k (fun z => (starRingEnd ℂ (pdc j u z) * pdc k u z).re) x) -
          (2 / 3) * (∑ j : Fin 3, (cutoffFun R x * gradA ε j (x - y)) * pd j (fun z => ‖u z‖ ^ 6) x) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hdtmom_eq j x, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        have hinner : ∑ k : Fin 3, (1 / 2 * ((cutoffFun R x * gradA ε j (x - y)) * pd k (pd j (pd k (rho u))) x) -
            2 * ((cutoffFun R x * gradA ε j (x - y)) * pd k (fun z => (starRingEnd ℂ (pdc j u z) * pdc k u z).re) x)) =
            cutoffFun R x * (gradA ε j (x - y) * ∑ k : Fin 3, (1 / 2 * pd k (pd j (pd k (rho u))) x -
              2 * pd k (fun z => (starRingEnd ℂ (pdc j u z) * pdc k u z).re) x)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hinner]; ring
      calc cutoffFun R x * cutoffFun R y * (∑ j : Fin 3, gradA ε j (x - y) * imDtmom u j x) * rho u y
          = cutoffFun R y * rho u y * (cutoffFun R x * ∑ j : Fin 3, gradA ε j (x - y) * imDtmom u j x) := by ring
        _ = _ := by rw [hsum_eq]
    simp_rw [hpt]
    rw [integral_const_mul]
    congr 1
    have hi_b : ∀ j k : Fin 3, Integrable (fun x => φ j x * pd k (pd j (pd k (rho u))) x) volume :=
      fun j k => ((hφ_cd j).continuous.mul
        (contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply hrho_cd (e3 k)) (e3 j)) (e3 k)).continuous).integrable_of_hasCompactSupport
        (hφ_supp j).mul_right
    have hi_s : ∀ j k : Fin 3, Integrable (fun x => φ j x * pd k (fun z => (starRingEnd ℂ (pdc j u z) * pdc k u z).re) x) volume :=
      fun j k => ((hφ_cd j).continuous.mul
        (contDiff_infty_fderiv_apply (hre_du_cd j k) (e3 k)).continuous).integrable_of_hasCompactSupport
        (hφ_supp j).mul_right
    have hi_p : ∀ j : Fin 3, Integrable (fun x => φ j x * pd j (fun z => ‖u z‖ ^ 6) x) volume :=
      fun j => ((hφ_cd j).continuous.mul
        (contDiff_infty_fderiv_apply hu6_cd (e3 j)).continuous).integrable_of_hasCompactSupport
        (hφ_supp j).mul_right
    have hI1 : Integrable (fun x => (1 / 2) * ∑ j : Fin 3, ∑ k : Fin 3, φ j x * pd k (pd j (pd k (rho u))) x) volume :=
      (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi_b j k).const_mul _
    have hI2 : Integrable (fun x => 2 * ∑ j : Fin 3, ∑ k : Fin 3, φ j x * pd k (fun z => (starRingEnd ℂ (pdc j u z) * pdc k u z).re) x) volume :=
      (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi_s j k).const_mul _
    have hI12 : Integrable (fun x =>
        (1 / 2) * (∑ j : Fin 3, ∑ k : Fin 3, φ j x * pd k (pd j (pd k (rho u))) x) -
        2 * (∑ j : Fin 3, ∑ k : Fin 3, φ j x * pd k (fun z => (starRingEnd ℂ (pdc j u z) * pdc k u z).re) x)) volume :=
      hI1.sub hI2
    have hI3 : Integrable (fun x => (2 / 3) * ∑ j : Fin 3, φ j x * pd j (fun z => ‖u z‖ ^ 6) x) volume :=
      (integrable_finsetSum _ fun j _ => hi_p j).const_mul _
    rw [integral_sub hI12 hI3, integral_sub hI1 hI2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi_b j k,
      integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi_s j k,
      integral_finsetSum _ fun j _ => hi_p j]
    simp_rw [integral_finsetSum _ fun k _ => hi_b _ k, integral_finsetSum _ fun k _ => hi_s _ k]
  dsimp only
  rw [hL_eq]
  have hibp_b : ∀ j k : Fin 3, ∫ x : R3, φ j x * pd k (pd j (pd k (rho u))) x =
      - ∫ x : R3, pd k (pd j (pd k (φ j))) x * rho u x := fun j k =>
    ibp_coord_real_3 ((hφ_cd j).of_le (WithTop.coe_le_coe.mpr le_top)) (hφ_supp j)
      (hrho_cd.of_le (WithTop.coe_le_coe.mpr le_top)) j k
  have hibp_s : ∀ j k : Fin 3, ∫ x : R3, φ j x * pd k (fun z => (starRingEnd ℂ (pdc j u z) * pdc k u z).re) x =
      - ∫ x : R3, pd k (φ j) x * (starRingEnd ℂ (pdc j u x) * pdc k u x).re := fun j k =>
    ibp_coord_real ((hφ_cd j).of_le (WithTop.coe_le_coe.mpr le_top)) (hφ_supp j)
      ((hre_du_cd j k).of_le (WithTop.coe_le_coe.mpr le_top)) k
  have hibp_p : ∀ j : Fin 3, ∫ x : R3, φ j x * pd j (fun z => ‖u z‖ ^ 6) x =
      - ∫ x : R3, pd j (φ j) x * ‖u x‖ ^ 6 := fun j =>
    ibp_coord_real ((hφ_cd j).of_le (WithTop.coe_le_coe.mpr le_top)) (hφ_supp j)
      (hu6_cd.of_le (WithTop.coe_le_coe.mpr le_top)) j
  simp_rw [hibp_b, hibp_s, hibp_p, Finset.sum_neg_distrib]
  have hi_b' : ∀ j k : Fin 3, Integrable (fun x => pd k (pd j (pd k (φ j))) x * rho u x) volume :=
    fun j k =>
      ((contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply (hφ_cd j) (e3 k)) (e3 j)) (e3 k)).continuous.mul hrho_cd.continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_fderiv_apply (hasCompactSupport_fderiv_apply (hasCompactSupport_fderiv_apply (hφ_supp j) (e3 k)) (e3 j)) (e3 k)).mul_right
  have hi_s' : ∀ j k : Fin 3, Integrable (fun x => pd k (φ j) x * (starRingEnd ℂ (pdc j u x) * pdc k u x).re) volume :=
    fun j k => ((contDiff_infty_fderiv_apply (hφ_cd j) (e3 k)).continuous.mul (hre_du_cd j k).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply (hφ_supp j) (e3 k)).mul_right
  have hi_p' : ∀ j : Fin 3, Integrable (fun x => pd j (φ j) x * ‖u x‖ ^ 6) volume :=
    fun j => ((contDiff_infty_fderiv_apply (hφ_cd j) (e3 j)).continuous.mul hu6_cd.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply (hφ_supp j) (e3 j)).mul_right
  have hcomb : cutoffFun R y * rho u y *
      ((1 / 2) * -(∑ j : Fin 3, ∑ k : Fin 3, ∫ x : R3, pd k (pd j (pd k (φ j))) x * rho u x) -
       2 * -(∑ j : Fin 3, ∑ k : Fin 3, ∫ x : R3, pd k (φ j) x * (starRingEnd ℂ (pdc j u x) * pdc k u x).re) -
       (2 / 3) * -(∑ j : Fin 3, ∫ x : R3, pd j (φ j) x * ‖u x‖ ^ 6)) =
      ∫ x : R3, cutoffFun R y * rho u y *
        (-(1 / 2) * (∑ j : Fin 3, ∑ k : Fin 3, pd k (pd j (pd k (φ j))) x * rho u x) +
         2 * (∑ j : Fin 3, ∑ k : Fin 3, pd k (φ j) x * (starRingEnd ℂ (pdc j u x) * pdc k u x).re) +
         (2 / 3) * (∑ j : Fin 3, pd j (φ j) x * ‖u x‖ ^ 6)) := by
    have hA : Integrable (fun x => -(1 / 2) * ∑ j : Fin 3, ∑ k : Fin 3, pd k (pd j (pd k (φ j))) x * rho u x) volume :=
      (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi_b' j k).const_mul _
    have hB : Integrable (fun x => 2 * ∑ j : Fin 3, ∑ k : Fin 3, pd k (φ j) x * (starRingEnd ℂ (pdc j u x) * pdc k u x).re) volume :=
      (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi_s' j k).const_mul _
    have hAB : Integrable (fun x =>
        -(1 / 2) * (∑ j : Fin 3, ∑ k : Fin 3, pd k (pd j (pd k (φ j))) x * rho u x) +
        2 * (∑ j : Fin 3, ∑ k : Fin 3, pd k (φ j) x * (starRingEnd ℂ (pdc j u x) * pdc k u x).re)) volume :=
      hA.add hB
    have hC : Integrable (fun x => (2 / 3) * ∑ j : Fin 3, pd j (φ j) x * ‖u x‖ ^ 6) volume :=
      (integrable_finsetSum _ fun j _ => hi_p' j).const_mul _
    rw [integral_const_mul, integral_add hAB hC, integral_add hA hB,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi_b' j k,
      integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi_s' j k,
      integral_finsetSum _ fun j _ => hi_p' j]
    simp_rw [integral_finsetSum _ fun k _ => hi_b' _ k, integral_finsetSum _ fun k _ => hi_s' _ k]
    ring
  rw [hcomb]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hpd1_φ : ∀ j k : Fin 3, pd k (φ j) x =
      pd k (cutoffFun R) x * gradA ε j (x - y) + cutoffFun R x * hessA ε j k (x - y) := fun j k => by
    dsimp only [φ]
    have hg_d : DifferentiableAt ℝ (fun z => gradA ε j (z - y)) x :=
      ((contDiff_gradA hε j).comp (contDiff_id.sub contDiff_const)).differentiable (by simp) x
    rw [pd_mul ((contDiff_cutoffFun R).differentiable (by simp) x) hg_d k, hpd1_g j k x y]
  have hpd3_φ : ∑ j : Fin 3, ∑ k : Fin 3, pd k (pd j (pd k (φ j))) x =
      cutoffFun R x * (- negBilapA ε (x - y)) +
      ∑ j : Fin 3, ∑ k : Fin 3,
        (2 * pd k (cutoffFun R) x * pd k (hessA ε j j) (x - y) +
         pd j (cutoffFun R) x * pd k (hessA ε j k) (x - y) +
         pd k (pd j (cutoffFun R)) x * hessA ε j k (x - y) +
         pd k (pd k (cutoffFun R)) x * hessA ε j j (x - y) +
         pd j (pd k (cutoffFun R)) x * hessA ε j k (x - y) +
         pd k (pd j (pd k (cutoffFun R))) x * gradA ε j (x - y)) := by
    have hpt3 : ∀ j k : Fin 3, pd k (pd j (pd k (φ j))) x =
        cutoffFun R x * pd k (pd j (pd k (fun z => gradA ε j (z - y)))) x +
        (2 * pd k (cutoffFun R) x * pd k (hessA ε j j) (x - y) +
         pd j (cutoffFun R) x * pd k (hessA ε j k) (x - y) +
         pd k (pd j (cutoffFun R)) x * hessA ε j k (x - y) +
         pd k (pd k (cutoffFun R)) x * hessA ε j j (x - y) +
         pd j (pd k (cutoffFun R)) x * hessA ε j k (x - y) +
         pd k (pd j (pd k (cutoffFun R))) x * gradA ε j (x - y)) := fun j k => by
      have hg3 : ContDiff ℝ 3 (fun z => gradA ε j (z - y)) :=
        ((contDiff_gradA hε j).comp (contDiff_id.sub contDiff_const)).of_le (WithTop.coe_le_coe.mpr le_top)
      have h3 := pd3_mul ((contDiff_cutoffFun R).of_le (WithTop.coe_le_coe.mpr le_top)) hg3 k j k x
      have hsw1 : pd j (pd k (fun z => gradA ε j (z - y))) x =
          pd k (pd j (fun z => gradA ε j (z - y))) x :=
        pd_swap (((contDiff_gradA hε j).comp (contDiff_id.sub contDiff_const)).contDiffAt.of_le
          (WithTop.coe_le_coe.mpr le_top)) j k
      dsimp only [φ]
      rw [h3, hsw1, hpd1_g j k x y, hpd1_g j j x y, hpd2_g j j k x y, hpd2_g j k k x y]
      ring
    simp_rw [hpt3, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 2
    have htr : ∀ j k : Fin 3,
        pd k (pd j (pd k (fun z => gradA ε j (z - y)))) x =
          pd k (pd j (pd k (gradA ε j))) (x - y) := fun j k => by
      have h1 : pd k (fun z => gradA ε j (z - y)) = fun z => pd k (gradA ε j) (z - y) :=
        funext fun z => pd_translate ((contDiff_gradA hε j).differentiable (by simp) _) k
      have h2 : pd j (pd k (fun z => gradA ε j (z - y))) =
          fun z => pd j (pd k (gradA ε j)) (z - y) := by
        rw [h1]; exact funext fun z =>
          pd_translate ((contDiff_infty_fderiv_apply (contDiff_gradA hε j) (e3 k)).differentiable (by simp) _) j
      rw [h2]
      exact pd_translate ((contDiff_infty_fderiv_apply
        (contDiff_infty_fderiv_apply (contDiff_gradA hε j) (e3 k)) (e3 j)).differentiable (by simp) _) k
    simp_rw [htr]
    exact sum_pd3_gradA hε (x - y)
  dsimp only [imMainBilap, imErr3, imMainHess, imErrSt, imMainPot, imErrPot]
  have hs1 : ∑ j : Fin 3, ∑ k : Fin 3, pd k (pd j (pd k (φ j))) x * rho u x =
      (∑ j : Fin 3, ∑ k : Fin 3, pd k (pd j (pd k (φ j))) x) * rho u x := by
    simp_rw [← Finset.sum_mul]
  rw [hs1, hpd3_φ]
  have hs2 : ∑ j : Fin 3, ∑ k : Fin 3, pd k (φ j) x * (starRingEnd ℂ (pdc j u x) * pdc k u x).re =
      (∑ j : Fin 3, ∑ k : Fin 3, pd k (cutoffFun R) x * gradA ε j (x - y) *
        (starRingEnd ℂ (pdc j u x) * pdc k u x).re) +
      cutoffFun R x * ∑ j : Fin 3, ∑ k : Fin 3, hessA ε j k (x - y) *
        (starRingEnd ℂ (pdc j u x) * pdc k u x).re := by
    simp_rw [hpd1_φ, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have hs3 : ∑ j : Fin 3, pd j (φ j) x * ‖u x‖ ^ 6 =
      (∑ j : Fin 3, pd j (cutoffFun R) x * gradA ε j (x - y)) * ‖u x‖ ^ 6 +
      cutoffFun R x * lapA ε (x - y) * ‖u x‖ ^ 6 := by
    simp_rw [hpd1_φ, add_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      sum_hessA_diag hε]
  rw [hs2, hs3]
  ring

lemma spatial_im_D2_ibp {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) {u : R3 → ℂ} (hu : ContDiff ℝ ∞ u) :
    Integrable (imD2 ε R u) volume ∧
    Integrable (imMainCross ε R u) volume ∧
    ∫ p : R3 × R3, imD2 ε R u p =
      (∫ p : R3 × R3, imMainCross ε R u p) + (∫ p : R3 × R3, imErrI2 ε R u p) := by
  have hdu_cd : ∀ j : Fin 3, ContDiff ℝ ∞ (pdc j u) := fun j => contDiff_infty_fderiv_apply hu (e3 j)
  have hd2u_cd : ∀ k : Fin 3, ContDiff ℝ ∞ (pdc k (pdc k u)) := fun k =>
    contDiff_infty_fderiv_apply (hdu_cd k) (e3 k)
  have hmom_cd : ∀ j : Fin 3, ContDiff ℝ ∞ (mom u j) := fun j =>
    Complex.imCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp hu).mul (hdu_cd j))
  have hdtrho_c : Continuous (imDtrho u) :=
    continuous_const.mul (continuous_finset_sum _ fun k _ =>
      Complex.continuous_im.comp ((Complex.conjCLE.continuous.comp hu.continuous).mul (hd2u_cd k).continuous))
  have hD2_int : Integrable (imD2 ε R u) volume :=
    integrable_prod_of_compact_box (imD2 ε R u)
      (((((contDiff_cutoffFun R).continuous.comp continuous_fst).mul
        ((contDiff_cutoffFun R).continuous.comp continuous_snd)).mul
        (continuous_finset_sum _ fun j _ =>
          ((contDiff_gradA hε j).continuous.comp (continuous_fst.sub continuous_snd)).mul
            ((hmom_cd j).continuous.comp continuous_fst))).mul (hdtrho_c.comp continuous_snd))
      fun p hor => by
        dsimp only [imD2]
        rcases hor with h1 | h2
        · rw [cutoffFun_eq_zero_of_le_norm hR h1.le]; ring
        · rw [cutoffFun_eq_zero_of_le_norm hR h2.le]; ring
  have hInt_MainCross : Integrable (imMainCross ε R u) volume :=
    integrable_prod_of_compact_box (imMainCross ε R u)
      (((continuous_const.mul ((contDiff_cutoffFun R).continuous.comp continuous_fst)).mul
        ((contDiff_cutoffFun R).continuous.comp continuous_snd)).mul
        (continuous_finset_sum _ fun j _ => continuous_finset_sum _ fun k _ =>
          (((contDiff_hessA hε j k).continuous.comp (continuous_fst.sub continuous_snd)).mul
            ((hmom_cd j).continuous.comp continuous_fst)).mul
            ((hmom_cd k).continuous.comp continuous_snd)))
      fun p hor => by
        dsimp only [imMainCross]
        rcases hor with h1 | h2
        · rw [cutoffFun_eq_zero_of_le_norm hR h1.le]; ring
        · rw [cutoffFun_eq_zero_of_le_norm hR h2.le]; ring
  have hInt_ErrI2 : Integrable (imErrI2 ε R u) volume :=
    integrable_prod_of_compact_box (imErrI2 ε R u)
      ((continuous_const.mul ((contDiff_cutoffFun R).continuous.comp continuous_fst)).mul
        (continuous_finset_sum _ fun j _ => continuous_finset_sum _ fun k _ =>
          ((((contDiff_infty_fderiv_apply (contDiff_cutoffFun R) (e3 k)).continuous.comp continuous_snd).mul
            ((contDiff_gradA hε j).continuous.comp (continuous_fst.sub continuous_snd))).mul
            ((hmom_cd j).continuous.comp continuous_fst)).mul
            ((hmom_cd k).continuous.comp continuous_snd)))
      fun p hor => by
        dsimp only [imErrI2]
        rcases hor with h1 | h2
        · rw [cutoffFun_eq_zero_of_le_norm hR h1.le]; ring
        · have hz : ∀ k : Fin 3, pd k (cutoffFun R) p.2 = 0 := fun k => (pd_cutoffFun_zero_outside hR k k k h2).1
          simp [hz]
  refine ⟨hD2_int, hInt_MainCross, ?_⟩
  have hdtrho_eq : ∀ y, imDtrho u y = -2 * ∑ k : Fin 3, pd k (mom u k) y := fun y => by
    dsimp only [imDtrho]; congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hu_d := (hu.differentiable (by simp) y).hasFDerivAt
    have hconj_d := Complex.conjCLE.hasFDerivAt.comp y hu_d
    have hdu_d := ((hdu_cd k).differentiable (by simp) y).hasFDerivAt
    have him_d : HasFDerivAt (fun w => (starRingEnd ℂ (u w) * pdc k u w).im)
        (Complex.imCLM.comp (starRingEnd ℂ (u y) • fderiv ℝ (pdc k u) y +
          pdc k u y • (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ u y)))) y :=
      Complex.imCLM.hasFDerivAt.comp y (hconj_d.mul hdu_d)
    symm; change fderiv ℝ (fun w => (starRingEnd ℂ (u w) * pdc k u w).im) y (e3 k) = _
    rw [him_d.fderiv]
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, Complex.imCLM_apply,
      ContinuousLinearMap.coe_coe, Complex.conjCLE_apply, smul_eq_mul]
    have hself : (pdc k u y * starRingEnd ℂ (pdc k u y)).im = 0 := by
      simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    change (starRingEnd ℂ (u y) * pdc k (pdc k u) y +
      pdc k u y * starRingEnd ℂ (pdc k u y)).im = _
    rw [Complex.add_im, hself, add_zero]
  have hCE_int : Integrable (fun p : R3 × R3 => imMainCross ε R u p + imErrI2 ε R u p) volume :=
    hInt_MainCross.add hInt_ErrI2
  rw [← integral_add hInt_MainCross hInt_ErrI2, Measure.volume_eq_prod,
    integral_prod _ hD2_int, integral_prod _ hCE_int]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  let ψ : Fin 3 → R3 → ℝ := fun j y => cutoffFun R y * gradA ε j (x - y)
  have hψ_cd : ∀ j : Fin 3, ContDiff ℝ ∞ (ψ j) := fun j =>
    (contDiff_cutoffFun R).mul ((contDiff_gradA hε j).comp (contDiff_const.sub contDiff_id))
  have hψ_supp : ∀ j : Fin 3, HasCompactSupport (ψ j) := fun j =>
    (hasCompactSupport_cutoffFun hR).mul_right
  have hL2 : ∫ y : R3, imD2 ε R u (x, y) = cutoffFun R x *
      (-2 * ∑ j : Fin 3, ∑ k : Fin 3, mom u j x * ∫ y : R3, ψ j y * pd k (mom u k) y) := by
    have hpt : ∀ y : R3, imD2 ε R u (x, y) = cutoffFun R x *
        (-2 * ∑ j : Fin 3, ∑ k : Fin 3, mom u j x * (ψ j y * pd k (mom u k) y)) := fun y => by
      dsimp only [imD2, ψ]; rw [hdtrho_eq y]
      have h1 : (∑ j : Fin 3, gradA ε j (x - y) * mom u j x) * (-2 * ∑ k : Fin 3, pd k (mom u k) y) =
          -2 * ∑ j : Fin 3, ∑ k : Fin 3, gradA ε j (x - y) * mom u j x * pd k (mom u k) y := by
        rw [Finset.sum_mul]
        conv_rhs => rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hstep : (gradA ε j (x - y) * mom u j x) * (-2 * ∑ k : Fin 3, pd k (mom u k) y) =
            (-2 * (gradA ε j (x - y) * mom u j x)) * ∑ k : Fin 3, pd k (mom u k) y := by ring
        rw [hstep, Finset.mul_sum]
        conv_rhs => rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [show cutoffFun R x * cutoffFun R y * (∑ j : Fin 3, gradA ε j (x - y) * mom u j x) *
          (-2 * ∑ k : Fin 3, pd k (mom u k) y) =
          cutoffFun R x * cutoffFun R y * ((∑ j : Fin 3, gradA ε j (x - y) * mom u j x) *
            (-2 * ∑ k : Fin 3, pd k (mom u k) y)) by ring, h1]
      rw [show cutoffFun R x * cutoffFun R y * (-2 * ∑ j : Fin 3, ∑ k : Fin 3,
          gradA ε j (x - y) * mom u j x * pd k (mom u k) y) =
          cutoffFun R x * (-2 * (cutoffFun R y * ∑ j : Fin 3, ∑ k : Fin 3,
            gradA ε j (x - y) * mom u j x * pd k (mom u k) y)) by ring]
      congr 2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hpt]
    have hi : ∀ j k : Fin 3, Integrable (fun y => mom u j x * (ψ j y * pd k (mom u k) y)) volume :=
      fun j k => ((((hψ_cd j).continuous.mul
        (contDiff_infty_fderiv_apply (hmom_cd k) (e3 k)).continuous).integrable_of_hasCompactSupport
          (hψ_supp j).mul_right).const_mul _)
    rw [integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi j k]
    congr 2; refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => hi j k]
    refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
  dsimp only
  rw [hL2]
  have hibp2 : ∀ j k : Fin 3, ∫ y : R3, ψ j y * pd k (mom u k) y =
      - ∫ y : R3, pd k (ψ j) y * mom u k y := fun j k =>
    ibp_coord_real ((hψ_cd j).of_le (WithTop.coe_le_coe.mpr le_top)) (hψ_supp j)
      ((hmom_cd k).of_le (WithTop.coe_le_coe.mpr le_top)) k
  simp_rw [hibp2, mul_neg, Finset.sum_neg_distrib]
  have hi' : ∀ j k : Fin 3, Integrable (fun y => pd k (ψ j) y * mom u j x * mom u k y) volume :=
    fun j k => (((contDiff_infty_fderiv_apply (hψ_cd j) (e3 k)).continuous.mul continuous_const).mul
      (hmom_cd k).continuous).integrable_of_hasCompactSupport
      ((hasCompactSupport_fderiv_apply (hψ_supp j) (e3 k)).mul_right.mul_right)
  have hcomb2 : cutoffFun R x * (-2 * -(∑ j : Fin 3, ∑ k : Fin 3,
      mom u j x * ∫ y : R3, pd k (ψ j) y * mom u k y)) =
      ∫ y : R3, 2 * cutoffFun R x * ∑ j : Fin 3, ∑ k : Fin 3,
        pd k (ψ j) y * mom u j x * mom u k y := by
    rw [integral_const_mul,
      integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi' j k]
    have heq : ∀ j : Fin 3, ∑ k : Fin 3, mom u j x * ∫ y : R3, pd k (ψ j) y * mom u k y =
        ∫ y : R3, ∑ k : Fin 3, pd k (ψ j) y * mom u j x * mom u k y := fun j => by
      rw [integral_finsetSum _ fun k _ => hi' j k]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => by ring)
    simp_rw [← heq]; ring
  rw [hcomb2]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hpd_ψ : ∀ j k : Fin 3, pd k (ψ j) y =
      pd k (cutoffFun R) y * gradA ε j (x - y) - cutoffFun R y * hessA ε j k (x - y) := fun j k => by
    dsimp only [ψ]
    have hg_d : DifferentiableAt ℝ (fun z => gradA ε j (x - z)) y :=
      ((contDiff_gradA hε j).comp (contDiff_const.sub contDiff_id)).differentiable (by simp) y
    rw [pd_mul ((contDiff_cutoffFun R).differentiable (by simp) y) hg_d k,
      pd_sub_right ((contDiff_gradA hε j).differentiable (by simp) _) k, pd_gradA hε j k]
    ring
  dsimp only [imMainCross, imErrI2]
  simp_rw [hpd_ψ, sub_mul, Finset.sum_sub_distrib, mul_sub]
  have hswap : ∀ j k : Fin 3,
      cutoffFun R y * hessA ε j k (x - y) * mom u j x * mom u k y =
      cutoffFun R y * (hessA ε j k (x - y) * mom u j x * mom u k y) := fun _ _ => by ring
  simp_rw [hswap, ← Finset.mul_sum]; ring

lemma spatial_im_lower_bound {ε R Mχ M0 E : ℝ} (hε : 0 < ε) (hR1 : 1 ≤ R)
    (hMχ_pos : 0 < Mχ)
    (hMχ : ∀ (R : ℝ), 0 < R → ∀ (j k m : Fin 3) (x : R3),
      |pd j (cutoffFun R) x| ≤ Mχ / R ∧
      |pd k (pd j (cutoffFun R)) x| ≤ Mχ / R ^ 2 ∧
      |pd m (pd k (pd j (cutoffFun R))) x| ≤ Mχ / R ^ 3)
    (hM0_nn : 0 ≤ M0) (hE0 : 0 ≤ E)
    {u : R3 → ℂ} (hu : ContDiff ℝ ∞ u)
    (hint_u2 : Integrable (fun x : R3 => ‖u x‖ ^ 2) volume)
    (hint_u6 : Integrable (fun x : R3 => ‖u x‖ ^ 6) volume)
    (hint_du2 : ∀ j : Fin 3, Integrable (fun x : R3 => ‖pdc j u x‖ ^ 2) volume)
    (hmass : ∫ x : R3, ‖u x‖ ^ 2 = M0)
    (hkin_le : (∑ j : Fin 3, ∫ x : R3, ‖pdc j u x‖ ^ 2) ≤ 2 * E)
    (hpot_le : (∫ x : R3, ‖u x‖ ^ 6) ≤ 6 * E) :
    (1 / 2) * (∫ p : R3 × R3, cutoffFun R p.1 * cutoffFun R p.2 *
      negBilapA ε (p.1 - p.2) * rho u p.1 * rho u p.2) -
      (9 * (1 / 2) * Mχ * (3 * (7 / ε ^ 2) + 3 * (2 / ε) + 1) * M0 ^ 2 +
       9 * (2 * Mχ) * (2 * E) * M0 +
       3 * ((2 / 3) * Mχ) * (6 * E) * M0 +
       9 * (2 * Mχ) * ((1 / 2) * M0 + E) ^ 2) / R ≤
      ∫ p : R3 × R3, (imD1 ε R u p + imD2 ε R u p) := by
  have hR : 0 < R := by linarith
  obtain ⟨hD1_int, hInt_MainHess, hD1_ibp⟩ := spatial_im_D1_ibp hε hR hu
  obtain ⟨hD2_int, hInt_MainCross, hD2_ibp⟩ := spatial_im_D2_ibp hε hR hu
  rw [integral_add hD1_int hD2_int, hD1_ibp, hD2_ibp]
  have hMainPot_nn : 0 ≤ ∫ p : R3 × R3, imMainPot ε R u p :=
    integral_nonneg fun p => by
      dsimp only [imMainPot, rho]
      have h1 := cutoffFun_nonneg R p.1
      have h2 := cutoffFun_nonneg R p.2
      have h3 := (lapA_pos hε (p.1 - p.2)).le
      positivity
  have hHessCross_nn : 0 ≤ (∫ p : R3 × R3, imMainHess ε R u p) + (∫ p : R3 × R3, imMainCross ε R u p) := by
    have hsym_hess : ∫ p : R3 × R3, imMainHess ε R u p = ∫ p : R3 × R3, imMainHess ε R u p.swap := by
      rw [Measure.volume_eq_prod]
      exact (Measure.measurePreserving_swap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
        (imMainHess ε R u)).symm
    have hInt_swap : Integrable (fun p : R3 × R3 => imMainHess ε R u p.swap) volume := by
      rw [Measure.volume_eq_prod]
      exact (Measure.measurePreserving_swap.integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding).mpr hInt_MainHess
    have h2eq : (∫ p : R3 × R3, imMainHess ε R u p) + (∫ p : R3 × R3, imMainCross ε R u p) =
        ∫ p : R3 × R3, ((1 / 2) * imMainHess ε R u p + (1 / 2) * imMainHess ε R u p.swap + imMainCross ε R u p) := by
      have h12 : Integrable (fun p : R3 × R3 => (1 / 2) * imMainHess ε R u p + (1 / 2) * imMainHess ε R u p.swap) volume :=
        (hInt_MainHess.const_mul (1 / 2)).add (hInt_swap.const_mul (1 / 2))
      rw [integral_add h12 hInt_MainCross,
        integral_add (hInt_MainHess.const_mul (1 / 2)) (hInt_swap.const_mul (1 / 2)),
        integral_const_mul, integral_const_mul, ← hsym_hess]; ring
    rw [h2eq]
    refine integral_nonneg fun p => ?_
    have hcut_nn : 0 ≤ cutoffFun R p.1 * cutoffFun R p.2 :=
      mul_nonneg (cutoffFun_nonneg _ _) (cutoffFun_nonneg _ _)
    have hrew : (1 / 2) * imMainHess ε R u p + (1 / 2) * imMainHess ε R u p.swap + imMainCross ε R u p =
        cutoffFun R p.1 * cutoffFun R p.2 *
          ((∑ j : Fin 3, ∑ k : Fin 3, hessA ε j k (p.1 - p.2) *
              (starRingEnd ℂ (pdc j u p.1) * pdc k u p.1).re) * ‖u p.2‖ ^ 2 +
           (∑ j : Fin 3, ∑ k : Fin 3, hessA ε j k (p.1 - p.2) *
              (starRingEnd ℂ (pdc j u p.2) * pdc k u p.2).re) * ‖u p.1‖ ^ 2 -
           2 * ∑ j : Fin 3, ∑ k : Fin 3, hessA ε j k (p.1 - p.2) *
              (starRingEnd ℂ (u p.1) * pdc j u p.1).im *
              (starRingEnd ℂ (u p.2) * pdc k u p.2).im) := by
      dsimp only [imMainHess, imMainCross, Prod.swap, rho, mom]
      have hneg : ∀ j k : Fin 3, hessA ε j k (p.2 - p.1) = hessA ε j k (p.1 - p.2) := fun j k => by
        rw [show p.2 - p.1 = -(p.1 - p.2) by abel, hessA_neg]
      simp_rw [hneg]; ring
    rw [hrew]
    exact mul_nonneg hcut_nn
      (morawetz_hessian_nonneg hε (p.1 - p.2) (u p.1) (u p.2)
        (fun j => pdc j u p.1) (fun j => pdc j u p.2))
  have hRinv : 1 / R ^ 2 ≤ 1 / R ∧ 1 / R ^ 3 ≤ 1 / R := by
    have h1 : R ≤ R ^ 2 := by nlinarith
    have h2 : R ≤ R ^ 3 := by nlinarith [sq_nonneg R]
    exact ⟨one_div_le_one_div_of_le hR h1, one_div_le_one_div_of_le hR h2⟩
  let K3 : ℝ := 9 * (1 / 2) * Mχ * (3 * (7 / ε ^ 2) + 3 * (2 / ε) + 1) * M0 ^ 2
  let Kst : ℝ := 9 * (2 * Mχ) * (2 * E) * M0
  let Kpot : ℝ := 3 * ((2 / 3) * Mχ) * (6 * E) * M0
  let Ki2 : ℝ := 9 * (2 * Mχ) * ((1 / 2) * M0 + E) ^ 2
  have hErr3_le : |∫ p : R3 × R3, imErr3 ε R u p| ≤ K3 / R := by
    have hdom : Integrable (fun p : R3 × R3 =>
        (9 * (1 / 2) * Mχ * (3 * (7 / ε ^ 2) + 3 * (2 / ε) + 1) / R) *
          (‖u p.1‖ ^ 2 * ‖u p.2‖ ^ 2)) volume :=
      (hint_u2.mul_prod hint_u2).const_mul _
    have hpw : ∀ p : R3 × R3, ‖imErr3 ε R u p‖ ≤
        (9 * (1 / 2) * Mχ * (3 * (7 / ε ^ 2) + 3 * (2 / ε) + 1) / R) *
          (‖u p.1‖ ^ 2 * ‖u p.2‖ ^ 2) := fun p => by
      dsimp only [imErr3, rho]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_nonneg (cutoffFun_nonneg R p.2),
        abs_of_nonneg (sq_nonneg ‖u p.1‖), abs_of_nonneg (sq_nonneg ‖u p.2‖)]
      have hterm : ∀ j k : Fin 3,
          |2 * pd k (cutoffFun R) p.1 * pd k (hessA ε j j) (p.1 - p.2) +
           pd j (cutoffFun R) p.1 * pd k (hessA ε j k) (p.1 - p.2) +
           pd k (pd j (cutoffFun R)) p.1 * hessA ε j k (p.1 - p.2) +
           pd k (pd k (cutoffFun R)) p.1 * hessA ε j j (p.1 - p.2) +
           pd j (pd k (cutoffFun R)) p.1 * hessA ε j k (p.1 - p.2) +
           pd k (pd j (pd k (cutoffFun R))) p.1 * gradA ε j (p.1 - p.2)| ≤
          (Mχ / R) * (3 * (7 / ε ^ 2) + 3 * (2 / ε) + 1) := fun j k => by
        have hb_c1k : |pd k (cutoffFun R) p.1| ≤ Mχ / R := (hMχ R hR k k k p.1).1
        have hb_c1j : |pd j (cutoffFun R) p.1| ≤ Mχ / R := (hMχ R hR j j j p.1).1
        have hb_c2kj : |pd k (pd j (cutoffFun R)) p.1| ≤ Mχ / R := by
          calc _ ≤ Mχ / R ^ 2 := (hMχ R hR j k k p.1).2.1
            _ = Mχ * (1 / R ^ 2) := by ring
            _ ≤ Mχ * (1 / R) := mul_le_mul_of_nonneg_left hRinv.1 hMχ_pos.le
            _ = Mχ / R := by ring
        have hb_c2kk : |pd k (pd k (cutoffFun R)) p.1| ≤ Mχ / R := by
          calc _ ≤ Mχ / R ^ 2 := (hMχ R hR k k k p.1).2.1
            _ = Mχ * (1 / R ^ 2) := by ring
            _ ≤ Mχ * (1 / R) := mul_le_mul_of_nonneg_left hRinv.1 hMχ_pos.le
            _ = Mχ / R := by ring
        have hb_c2jk : |pd j (pd k (cutoffFun R)) p.1| ≤ Mχ / R := by
          calc _ ≤ Mχ / R ^ 2 := (hMχ R hR k j k p.1).2.1
            _ = Mχ * (1 / R ^ 2) := by ring
            _ ≤ Mχ * (1 / R) := mul_le_mul_of_nonneg_left hRinv.1 hMχ_pos.le
            _ = Mχ / R := by ring
        have hb_c3 : |pd k (pd j (pd k (cutoffFun R))) p.1| ≤ Mχ / R := by
          calc _ ≤ Mχ / R ^ 3 := (hMχ R hR k j k p.1).2.2
            _ = Mχ * (1 / R ^ 3) := by ring
            _ ≤ Mχ * (1 / R) := mul_le_mul_of_nonneg_left hRinv.2 hMχ_pos.le
            _ = Mχ / R := by ring
        have ha1 := abs_pd_hessA_le hε j j k (p.1 - p.2)
        have ha2 := abs_pd_hessA_le hε j k k (p.1 - p.2)
        have ha3 := abs_hessA_le hε j k (p.1 - p.2)
        have ha4 := abs_hessA_le hε j j (p.1 - p.2)
        have ha5 := abs_gradA_le_one hε j (p.1 - p.2)
        have ht1 : |2 * pd k (cutoffFun R) p.1 * pd k (hessA ε j j) (p.1 - p.2)| ≤
            2 * (Mχ / R) * (7 / ε ^ 2) := by
          rw [abs_mul, abs_mul, abs_of_pos two_pos]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hb_c1k zero_le_two) ha1 (abs_nonneg _) (by positivity)
        have ht2 : |pd j (cutoffFun R) p.1 * pd k (hessA ε j k) (p.1 - p.2)| ≤
            (Mχ / R) * (7 / ε ^ 2) := by
          rw [abs_mul]; exact mul_le_mul hb_c1j ha2 (abs_nonneg _) (by positivity)
        have ht3 : |pd k (pd j (cutoffFun R)) p.1 * hessA ε j k (p.1 - p.2)| ≤
            (Mχ / R) * (2 / ε) := by
          rw [abs_mul]; exact mul_le_mul hb_c2kj ha3 (abs_nonneg _) (by positivity)
        have ht4 : |pd k (pd k (cutoffFun R)) p.1 * hessA ε j j (p.1 - p.2)| ≤
            (Mχ / R) * (2 / ε) := by
          rw [abs_mul]; exact mul_le_mul hb_c2kk ha4 (abs_nonneg _) (by positivity)
        have ht5 : |pd j (pd k (cutoffFun R)) p.1 * hessA ε j k (p.1 - p.2)| ≤
            (Mχ / R) * (2 / ε) := by
          rw [abs_mul]; exact mul_le_mul hb_c2jk ha3 (abs_nonneg _) (by positivity)
        have ht6 : |pd k (pd j (pd k (cutoffFun R))) p.1 * gradA ε j (p.1 - p.2)| ≤
            (Mχ / R) * 1 := by
          rw [abs_mul]; exact mul_le_mul hb_c3 ha5 (abs_nonneg _) (by positivity)
        have htri : ∀ a b c d e f : ℝ,
            |a + b + c + d + e + f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := fun a b c d e f => by
          linarith [abs_add_le (a + b + c + d + e) f, abs_add_le (a + b + c + d) e,
            abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]
        linarith [htri (2 * pd k (cutoffFun R) p.1 * pd k (hessA ε j j) (p.1 - p.2))
          (pd j (cutoffFun R) p.1 * pd k (hessA ε j k) (p.1 - p.2))
          (pd k (pd j (cutoffFun R)) p.1 * hessA ε j k (p.1 - p.2))
          (pd k (pd k (cutoffFun R)) p.1 * hessA ε j j (p.1 - p.2))
          (pd j (pd k (cutoffFun R)) p.1 * hessA ε j k (p.1 - p.2))
          (pd k (pd j (pd k (cutoffFun R))) p.1 * gradA ε j (p.1 - p.2))]
      have hsum_le : |∑ j : Fin 3, ∑ k : Fin 3,
          (2 * pd k (cutoffFun R) p.1 * pd k (hessA ε j j) (p.1 - p.2) +
           pd j (cutoffFun R) p.1 * pd k (hessA ε j k) (p.1 - p.2) +
           pd k (pd j (cutoffFun R)) p.1 * hessA ε j k (p.1 - p.2) +
           pd k (pd k (cutoffFun R)) p.1 * hessA ε j j (p.1 - p.2) +
           pd j (pd k (cutoffFun R)) p.1 * hessA ε j k (p.1 - p.2) +
           pd k (pd j (pd k (cutoffFun R))) p.1 * gradA ε j (p.1 - p.2))| ≤
          9 * ((Mχ / R) * (3 * (7 / ε ^ 2) + 3 * (2 / ε) + 1)) := by
        let T : Fin 3 → Fin 3 → ℝ := fun j k =>
          2 * pd k (cutoffFun R) p.1 * pd k (hessA ε j j) (p.1 - p.2) +
          pd j (cutoffFun R) p.1 * pd k (hessA ε j k) (p.1 - p.2) +
          pd k (pd j (cutoffFun R)) p.1 * hessA ε j k (p.1 - p.2) +
          pd k (pd k (cutoffFun R)) p.1 * hessA ε j j (p.1 - p.2) +
          pd j (pd k (cutoffFun R)) p.1 * hessA ε j k (p.1 - p.2) +
          pd k (pd j (pd k (cutoffFun R))) p.1 * gradA ε j (p.1 - p.2)
        change |∑ j : Fin 3, ∑ k : Fin 3, T j k| ≤ _
        calc |∑ j : Fin 3, ∑ k : Fin 3, T j k|
            ≤ ∑ j : Fin 3, |∑ k : Fin 3, T j k| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin 3, ∑ k : Fin 3, |T j k| := Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin 3, ∑ _k : Fin 3, ((Mχ / R) * (3 * (7 / ε ^ 2) + 3 * (2 / ε) + 1)) :=
              Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hterm j k
          _ = 9 * ((Mχ / R) * (3 * (7 / ε ^ 2) + 3 * (2 / ε) + 1)) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
      have hfac : (1 / 2) * cutoffFun R p.2 * ‖u p.1‖ ^ 2 * ‖u p.2‖ ^ 2 ≤
          (1 / 2) * (‖u p.1‖ ^ 2 * ‖u p.2‖ ^ 2) := by
        have : cutoffFun R p.2 * (‖u p.1‖ ^ 2 * ‖u p.2‖ ^ 2) ≤ 1 * (‖u p.1‖ ^ 2 * ‖u p.2‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (cutoffFun_le_one R p.2) (by positivity)
        linarith
      calc (1 / 2) * cutoffFun R p.2 * ‖u p.1‖ ^ 2 * ‖u p.2‖ ^ 2 * |_|
          ≤ ((1 / 2) * (‖u p.1‖ ^ 2 * ‖u p.2‖ ^ 2)) *
            (9 * ((Mχ / R) * (3 * (7 / ε ^ 2) + 3 * (2 / ε) + 1))) :=
            mul_le_mul hfac hsum_le (abs_nonneg _) (by positivity)
        _ = _ := by ring
    calc |∫ p : R3 × R3, imErr3 ε R u p| = ‖∫ p : R3 × R3, imErr3 ε R u p‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ p : R3 × R3, ‖imErr3 ε R u p‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ p : R3 × R3, (9 * (1 / 2) * Mχ * (3 * (7 / ε ^ 2) + 3 * (2 / ε) + 1) / R) *
            (‖u p.1‖ ^ 2 * ‖u p.2‖ ^ 2) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hdom
            (Eventually.of_forall hpw)
      _ = (9 * (1 / 2) * Mχ * (3 * (7 / ε ^ 2) + 3 * (2 / ε) + 1) / R) * (M0 * M0) := by
          rw [integral_const_mul, Measure.volume_eq_prod,
            integral_prod_mul (fun x : R3 => ‖u x‖ ^ 2) (fun y : R3 => ‖u y‖ ^ 2), hmass]
      _ = K3 / R := by dsimp only [K3]; ring
  have hErrSt_le : |∫ p : R3 × R3, imErrSt ε R u p| ≤ Kst / R := by
    have hdom : Integrable (fun p : R3 × R3 =>
        (9 * (2 * Mχ) / R) * ((∑ j : Fin 3, ‖pdc j u p.1‖ ^ 2) * ‖u p.2‖ ^ 2)) volume :=
      ((integrable_finsetSum _ fun j _ => hint_du2 j).mul_prod hint_u2).const_mul _
    have hpw : ∀ p : R3 × R3, ‖imErrSt ε R u p‖ ≤
        (9 * (2 * Mχ) / R) * ((∑ j : Fin 3, ‖pdc j u p.1‖ ^ 2) * ‖u p.2‖ ^ 2) := fun p => by
      dsimp only [imErrSt, rho]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos,
        abs_of_nonneg (cutoffFun_nonneg R p.2), abs_of_nonneg (sq_nonneg ‖u p.2‖)]
      have hterm : ∀ j k : Fin 3,
          |pd k (cutoffFun R) p.1 * gradA ε j (p.1 - p.2) *
            (starRingEnd ℂ (pdc j u p.1) * pdc k u p.1).re| ≤
          (Mχ / R) * (∑ m : Fin 3, ‖pdc m u p.1‖ ^ 2) := fun j k => by
        rw [abs_mul, abs_mul]
        have h1 : |pd k (cutoffFun R) p.1| ≤ Mχ / R := (hMχ R hR k k k p.1).1
        have h2 : |gradA ε j (p.1 - p.2)| ≤ 1 := abs_gradA_le_one hε j _
        have h3 : |(starRingEnd ℂ (pdc j u p.1) * pdc k u p.1).re| ≤
            ∑ m : Fin 3, ‖pdc m u p.1‖ ^ 2 := by
          have ha : |(starRingEnd ℂ (pdc j u p.1) * pdc k u p.1).re| ≤
              ‖pdc j u p.1‖ * ‖pdc k u p.1‖ := by
            calc _ ≤ ‖starRingEnd ℂ (pdc j u p.1) * pdc k u p.1‖ := Complex.abs_re_le_norm _
              _ = ‖pdc j u p.1‖ * ‖pdc k u p.1‖ := by rw [norm_mul, Complex.norm_conj]
          have hb : ‖pdc j u p.1‖ * ‖pdc k u p.1‖ ≤ (1 / 2) * (‖pdc j u p.1‖ ^ 2 + ‖pdc k u p.1‖ ^ 2) := by
            nlinarith [sq_nonneg (‖pdc j u p.1‖ - ‖pdc k u p.1‖)]
          have hj : ‖pdc j u p.1‖ ^ 2 ≤ ∑ m : Fin 3, ‖pdc m u p.1‖ ^ 2 :=
            Finset.single_le_sum (f := fun m : Fin 3 => ‖pdc m u p.1‖ ^ 2)
              (fun m _ => sq_nonneg _) (Finset.mem_univ j)
          have hk : ‖pdc k u p.1‖ ^ 2 ≤ ∑ m : Fin 3, ‖pdc m u p.1‖ ^ 2 :=
            Finset.single_le_sum (f := fun m : Fin 3 => ‖pdc m u p.1‖ ^ 2)
              (fun m _ => sq_nonneg _) (Finset.mem_univ k)
          linarith
        calc _ ≤ ((Mχ / R) * 1) * (∑ m : Fin 3, ‖pdc m u p.1‖ ^ 2) :=
              mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) h3 (abs_nonneg _) (by positivity)
          _ = (Mχ / R) * (∑ m : Fin 3, ‖pdc m u p.1‖ ^ 2) := by rw [mul_one]
      have hsum_le : |∑ j : Fin 3, ∑ k : Fin 3, pd k (cutoffFun R) p.1 * gradA ε j (p.1 - p.2) *
          (starRingEnd ℂ (pdc j u p.1) * pdc k u p.1).re| ≤
          9 * ((Mχ / R) * (∑ m : Fin 3, ‖pdc m u p.1‖ ^ 2)) := by
        let T : Fin 3 → Fin 3 → ℝ := fun j k =>
          pd k (cutoffFun R) p.1 * gradA ε j (p.1 - p.2) *
            (starRingEnd ℂ (pdc j u p.1) * pdc k u p.1).re
        change |∑ j : Fin 3, ∑ k : Fin 3, T j k| ≤ _
        calc |∑ j : Fin 3, ∑ k : Fin 3, T j k|
            ≤ ∑ j : Fin 3, |∑ k : Fin 3, T j k| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin 3, ∑ k : Fin 3, |T j k| := Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin 3, ∑ _k : Fin 3, ((Mχ / R) * (∑ m : Fin 3, ‖pdc m u p.1‖ ^ 2)) :=
              Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hterm j k
          _ = _ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
      have h1 : 2 * cutoffFun R p.2 * |_| ≤ 2 * 1 * (9 * ((Mχ / R) * (∑ m : Fin 3, ‖pdc m u p.1‖ ^ 2))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (cutoffFun_le_one R p.2) zero_le_two) hsum_le
          (abs_nonneg _) (by norm_num)
      calc 2 * cutoffFun R p.2 * |_| * ‖u p.2‖ ^ 2
          ≤ (2 * 1 * (9 * ((Mχ / R) * (∑ m : Fin 3, ‖pdc m u p.1‖ ^ 2)))) * ‖u p.2‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = _ := by ring
    calc |∫ p : R3 × R3, imErrSt ε R u p| = ‖∫ p : R3 × R3, imErrSt ε R u p‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ p : R3 × R3, ‖imErrSt ε R u p‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ p : R3 × R3, (9 * (2 * Mχ) / R) * ((∑ j : Fin 3, ‖pdc j u p.1‖ ^ 2) * ‖u p.2‖ ^ 2) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hdom
            (Eventually.of_forall hpw)
      _ = (9 * (2 * Mχ) / R) * ((∑ j : Fin 3, ∫ x : R3, ‖pdc j u x‖ ^ 2) * M0) := by
          rw [integral_const_mul, Measure.volume_eq_prod,
            integral_prod_mul (fun x : R3 => ∑ j : Fin 3, ‖pdc j u x‖ ^ 2) (fun y : R3 => ‖u y‖ ^ 2),
            integral_finsetSum _ fun j _ => hint_du2 j, hmass]
      _ ≤ (9 * (2 * Mχ) / R) * ((2 * E) * M0) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkin_le hM0_nn) (by positivity)
      _ = Kst / R := by dsimp only [Kst]; ring
  have hErrPot_le : |∫ p : R3 × R3, imErrPot ε R u p| ≤ Kpot / R := by
    have hdom : Integrable (fun p : R3 × R3 =>
        (3 * ((2 / 3) * Mχ) / R) * (‖u p.1‖ ^ 6 * ‖u p.2‖ ^ 2)) volume :=
      (hint_u6.mul_prod hint_u2).const_mul _
    have hpw : ∀ p : R3 × R3, ‖imErrPot ε R u p‖ ≤
        (3 * ((2 / 3) * Mχ) / R) * (‖u p.1‖ ^ 6 * ‖u p.2‖ ^ 2) := fun p => by
      dsimp only [imErrPot, rho]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3),
        abs_of_nonneg (cutoffFun_nonneg R p.2),
        abs_of_nonneg (pow_nonneg (norm_nonneg _) 6), abs_of_nonneg (sq_nonneg ‖u p.2‖)]
      have hsum_le : |∑ j : Fin 3, pd j (cutoffFun R) p.1 * gradA ε j (p.1 - p.2)| ≤ 3 * (Mχ / R) := by
        calc _ ≤ ∑ j : Fin 3, |pd j (cutoffFun R) p.1 * gradA ε j (p.1 - p.2)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin 3, (Mχ / R) := Finset.sum_le_sum fun j _ => by
              rw [abs_mul]
              calc _ ≤ (Mχ / R) * 1 := mul_le_mul (hMχ R hR j j j p.1).1 (abs_gradA_le_one hε j _)
                    (abs_nonneg _) (by positivity)
                _ = Mχ / R := mul_one _
          _ = 3 * (Mχ / R) := by simp [Finset.sum_const, nsmul_eq_mul]
      have h1 : (2 / 3) * cutoffFun R p.2 * |_| ≤ (2 / 3) * 1 * (3 * (Mχ / R)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (cutoffFun_le_one R p.2) (by norm_num)) hsum_le
          (abs_nonneg _) (by norm_num)
      calc (2 / 3) * cutoffFun R p.2 * |_| * ‖u p.1‖ ^ 6 * ‖u p.2‖ ^ 2
          ≤ ((2 / 3) * 1 * (3 * (Mχ / R))) * ‖u p.1‖ ^ 6 * ‖u p.2‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (sq_nonneg _)
        _ = _ := by ring
    calc |∫ p : R3 × R3, imErrPot ε R u p| = ‖∫ p : R3 × R3, imErrPot ε R u p‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ p : R3 × R3, ‖imErrPot ε R u p‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ p : R3 × R3, (3 * ((2 / 3) * Mχ) / R) * (‖u p.1‖ ^ 6 * ‖u p.2‖ ^ 2) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hdom
            (Eventually.of_forall hpw)
      _ = (3 * ((2 / 3) * Mχ) / R) * ((∫ x : R3, ‖u x‖ ^ 6) * M0) := by
          rw [integral_const_mul, Measure.volume_eq_prod,
            integral_prod_mul (fun x : R3 => ‖u x‖ ^ 6) (fun y : R3 => ‖u y‖ ^ 2), hmass]
      _ ≤ (3 * ((2 / 3) * Mχ) / R) * ((6 * E) * M0) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpot_le hM0_nn) (by positivity)
      _ = Kpot / R := by dsimp only [Kpot]; ring
  have hErrI2_le : |∫ p : R3 × R3, imErrI2 ε R u p| ≤ Ki2 / R := by
    let W : R3 → ℝ := fun x => (1 / 2) * ‖u x‖ ^ 2 + (1 / 2) * ∑ j : Fin 3, ‖pdc j u x‖ ^ 2
    have hW_int : Integrable W volume :=
      (hint_u2.const_mul _).add ((integrable_finsetSum _ fun j _ => hint_du2 j).const_mul _)
    have hW_le : ∫ x : R3, W x ≤ (1 / 2) * M0 + E := by
      dsimp only [W]
      rw [integral_add (hint_u2.const_mul _)
        ((integrable_finsetSum _ fun j _ => hint_du2 j).const_mul _),
        integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ => hint_du2 j, hmass]
      linarith
    have hW_nn : 0 ≤ ∫ x : R3, W x := integral_nonneg fun x => by
      dsimp only [W]; have : 0 ≤ ∑ j : Fin 3, ‖pdc j u x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _; positivity
    have hdom : Integrable (fun p : R3 × R3 => (9 * (2 * Mχ) / R) * (W p.1 * W p.2)) volume :=
      (hW_int.mul_prod hW_int).const_mul _
    have hmom_W : ∀ (j : Fin 3) (x : R3), |mom u j x| ≤ W x := fun j x => by
      have h1 : |mom u j x| ≤ ‖u x‖ * ‖pdc j u x‖ := by
        calc _ ≤ ‖starRingEnd ℂ (u x) * pdc j u x‖ := Complex.abs_im_le_norm _
          _ = ‖u x‖ * ‖pdc j u x‖ := by rw [norm_mul, Complex.norm_conj]
      have h2 : ‖u x‖ * ‖pdc j u x‖ ≤ (1 / 2) * ‖u x‖ ^ 2 + (1 / 2) * ‖pdc j u x‖ ^ 2 := by
        nlinarith [sq_nonneg (‖u x‖ - ‖pdc j u x‖)]
      have h3 : ‖pdc j u x‖ ^ 2 ≤ ∑ m : Fin 3, ‖pdc m u x‖ ^ 2 :=
        Finset.single_le_sum (f := fun m : Fin 3 => ‖pdc m u x‖ ^ 2)
          (fun m _ => sq_nonneg _) (Finset.mem_univ j)
      dsimp only [W]; linarith
    have hpw : ∀ p : R3 × R3, ‖imErrI2 ε R u p‖ ≤ (9 * (2 * Mχ) / R) * (W p.1 * W p.2) := fun p => by
      dsimp only [imErrI2]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos,
        abs_of_nonneg (cutoffFun_nonneg R p.1)]
      have hsum_le : |∑ j : Fin 3, ∑ k : Fin 3, pd k (cutoffFun R) p.2 * gradA ε j (p.1 - p.2) *
          mom u j p.1 * mom u k p.2| ≤ 9 * ((Mχ / R) * (W p.1 * W p.2)) := by
        let T : Fin 3 → Fin 3 → ℝ := fun j k =>
          pd k (cutoffFun R) p.2 * gradA ε j (p.1 - p.2) * mom u j p.1 * mom u k p.2
        change |∑ j : Fin 3, ∑ k : Fin 3, T j k| ≤ _
        calc |∑ j : Fin 3, ∑ k : Fin 3, T j k|
            ≤ ∑ j : Fin 3, |∑ k : Fin 3, T j k| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin 3, ∑ k : Fin 3, |T j k| := Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin 3, ∑ _k : Fin 3, ((Mχ / R) * (W p.1 * W p.2)) :=
              Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => by
                dsimp only [T]
                rw [abs_mul, abs_mul, abs_mul]
                have h1 := (hMχ R hR k k k p.2).1
                have h2 := abs_gradA_le_one hε j (p.1 - p.2)
                have h3 := hmom_W j p.1
                have h4 := hmom_W k p.2
                calc |pd k (cutoffFun R) p.2| * |gradA ε j (p.1 - p.2)| * |mom u j p.1| * |mom u k p.2|
                    ≤ ((Mχ / R) * 1) * W p.1 * W p.2 :=
                      mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
                        h3 (abs_nonneg _) (by positivity)) h4 (abs_nonneg _) (by
                          have hW1 : 0 ≤ W p.1 := le_trans (abs_nonneg _) h3; positivity)
                  _ = (Mχ / R) * (W p.1 * W p.2) := by ring
          _ = _ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
      calc 2 * cutoffFun R p.1 * |_| ≤ 2 * 1 * (9 * ((Mχ / R) * (W p.1 * W p.2))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (cutoffFun_le_one R p.1) zero_le_two) hsum_le
              (abs_nonneg _) (by norm_num)
        _ = _ := by ring
    calc |∫ p : R3 × R3, imErrI2 ε R u p| = ‖∫ p : R3 × R3, imErrI2 ε R u p‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ p : R3 × R3, ‖imErrI2 ε R u p‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ p : R3 × R3, (9 * (2 * Mχ) / R) * (W p.1 * W p.2) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hdom
            (Eventually.of_forall hpw)
      _ = (9 * (2 * Mχ) / R) * ((∫ x : R3, W x) * (∫ y : R3, W y)) := by
          rw [integral_const_mul, Measure.volume_eq_prod, integral_prod_mul]
      _ ≤ (9 * (2 * Mχ) / R) * (((1 / 2) * M0 + E) * ((1 / 2) * M0 + E)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hW_le hW_le hW_nn (by positivity)) (by positivity)
      _ = Ki2 / R := by dsimp only [Ki2]; ring
  have hMB_eq : ∫ p : R3 × R3, imMainBilap ε R u p =
      (1 / 2) * ∫ p : R3 × R3, cutoffFun R p.1 * cutoffFun R p.2 *
        negBilapA ε (p.1 - p.2) * rho u p.1 * rho u p.2 :=
    integral_const_mul _ _
  rw [hMB_eq]
  have hK_eq : (9 * (1 / 2) * Mχ * (3 * (7 / ε ^ 2) + 3 * (2 / ε) + 1) * M0 ^ 2 +
      9 * (2 * Mχ) * (2 * E) * M0 + 3 * ((2 / 3) * Mχ) * (6 * E) * M0 +
      9 * (2 * Mχ) * ((1 / 2) * M0 + E) ^ 2) / R = K3 / R + Kst / R + Kpot / R + Ki2 / R := by
    dsimp only [K3, Kst, Kpot, Ki2]; ring
  rw [hK_eq]
  linarith [neg_abs_le (∫ p : R3 × R3, imErr3 ε R u p), neg_abs_le (∫ p : R3 × R3, imErrSt ε R u p),
    neg_abs_le (∫ p : R3 × R3, imErrPot ε R u p), neg_abs_le (∫ p : R3 × R3, imErrI2 ε R u p)]

lemma im_hasDerivAt_pointwise {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    (ε R : ℝ) {σ : ℝ} (hσ : σ ∈ Ioo (-l) l) (p : R3 × R3) :
    HasDerivAt (fun t => imDensity ε R (s.u t) p)
      (imD1 ε R (s.u σ) p + imD2 ε R (s.u σ) p) σ := by
  have hu_s := sol_contDiff_space s (Ioo_subset_Icc_self hσ)
  have hd_rho : HasDerivAt (fun t => rho (s.u t) p.2) (imDtrho (s.u σ) p.2) σ := by
    have h := pointwise_mass_continuity s hσ p.2
    convert h using 1
    dsimp only [imDtrho]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    have hdu_s : ContDiff ℝ ∞ (pdc k (s.u σ)) := contDiff_infty_fderiv_apply hu_s (e3 k)
    have hu_d := (hu_s.differentiable (by simp) p.2).hasFDerivAt
    have hconj_d := Complex.conjCLE.hasFDerivAt.comp p.2 hu_d
    have hdu_d := (hdu_s.differentiable (by simp) p.2).hasFDerivAt
    have him_d : HasFDerivAt (fun y => (starRingEnd ℂ (s.u σ y) * pdc k (s.u σ) y).im)
        (Complex.imCLM.comp (starRingEnd ℂ (s.u σ p.2) • fderiv ℝ (pdc k (s.u σ)) p.2 +
          pdc k (s.u σ) p.2 • (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (s.u σ) p.2)))) p.2 :=
      Complex.imCLM.hasFDerivAt.comp p.2 (hconj_d.mul hdu_d)
    symm; change fderiv ℝ (fun y => (starRingEnd ℂ (s.u σ y) * pdc k (s.u σ) y).im) p.2 (e3 k) = _
    rw [him_d.fderiv]
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, Complex.imCLM_apply,
      Complex.conjCLE_apply, smul_eq_mul]
    have hself : (pdc k (s.u σ) p.2 * starRingEnd ℂ (pdc k (s.u σ) p.2)).im = 0 := by
      simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    change (starRingEnd ℂ (s.u σ p.2) * pdc k (pdc k (s.u σ)) p.2 +
      pdc k (s.u σ) p.2 * starRingEnd ℂ (pdc k (s.u σ) p.2)).im = _
    rw [Complex.add_im, hself, add_zero]
  have hd_mom : ∀ j : Fin 3, HasDerivAt (fun t => mom (s.u t) j p.1) (imDtmom (s.u σ) j p.1) σ := fun j => by
    have h := pointwise_momentum_identity s hσ j p.1
    convert h using 1
    dsimp only [imDtmom]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => (pd_stressTensor_eq hu_s j k p.1).symm
    · congr 1
      have hrho_cd : ContDiff ℝ ∞ (rho (s.u σ)) := contDiff_rho hu_s
      have hfun : (fun y : R3 => ‖s.u σ y‖ ^ 6) = fun y => rho (s.u σ) y ^ 3 := by
        ext y; dsimp only [rho]; ring
      have hpow := ((hrho_cd.differentiable (by simp) p.1).hasFDerivAt).pow 3
      symm; change fderiv ℝ (fun y => ‖s.u σ y‖ ^ 6) p.1 (e3 j) = _
      rw [hfun, hpow.fderiv]
      simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
      change 3 * rho (s.u σ) p.1 ^ (3 - 1) * pd j (rho (s.u σ)) p.1 = _
      rw [pd_rho_eq hu_s j p.1]
  have hsum_d : HasDerivAt (fun t => ∑ j : Fin 3, gradA ε j (p.1 - p.2) * mom (s.u t) j p.1)
      (∑ j : Fin 3, gradA ε j (p.1 - p.2) * imDtmom (s.u σ) j p.1) σ :=
    HasDerivAt.fun_sum fun j _ => (hd_mom j).const_mul (gradA ε j (p.1 - p.2))
  have hprod_d := (hsum_d.mul hd_rho).const_mul (cutoffFun R p.1 * cutoffFun R p.2)
  have hf_eq : (fun t => imDensity ε R (s.u t) p) =
      fun t => (cutoffFun R p.1 * cutoffFun R p.2) *
        ((∑ j : Fin 3, gradA ε j (p.1 - p.2) * mom (s.u t) j p.1) * rho (s.u t) p.2) := by
    ext t; dsimp only [imDensity]; ring
  have hd_eq : imD1 ε R (s.u σ) p + imD2 ε R (s.u σ) p =
      (cutoffFun R p.1 * cutoffFun R p.2) *
        ((∑ j : Fin 3, gradA ε j (p.1 - p.2) * imDtmom (s.u σ) j p.1) * rho (s.u σ) p.2 +
         (∑ j : Fin 3, gradA ε j (p.1 - p.2) * mom (s.u σ) j p.1) * imDtrho (s.u σ) p.2) := by
    dsimp only [imD1, imD2]; ring
  rw [hf_eq, hd_eq]
  exact hprod_d

lemma continuousOn_sol_densities {l : ℝ} (hl : 0 < l)
    (s : NLSCritical.LocalSchwartzSolution l) :
    ContinuousOn (fun p : ℝ × R3 => rho (s.u p.1) p.2) (Icc (-l) l ×ˢ univ) ∧
    (∀ j : Fin 3, ContinuousOn (fun p : ℝ × R3 => mom (s.u p.1) j p.2) (Icc (-l) l ×ˢ univ)) ∧
    ContinuousOn (fun p : ℝ × R3 => imDtrho (s.u p.1) p.2) (Icc (-l) l ×ˢ univ) ∧
    (∀ j : Fin 3, ContinuousOn (fun p : ℝ × R3 => imDtmom (s.u p.1) j p.2) (Icc (-l) l ×ˢ univ)) := by
  have hu_cd : ContDiffOn ℝ ∞ (Function.uncurry s.u) (Icc (-l) l ×ˢ univ) := s.smooth
  have hdu_cd : ∀ j : Fin 3, ContDiffOn ℝ ∞
      (fun p : ℝ × R3 => pdc j (s.u p.1) p.2) (Icc (-l) l ×ˢ univ) := fun j =>
    contDiffOn_spatial_pdc hl hu_cd j
  have hd2u_cd : ∀ j k : Fin 3, ContDiffOn ℝ ∞
      (fun p : ℝ × R3 => pdc k (pdc j (s.u p.1)) p.2) (Icc (-l) l ×ˢ univ) := fun j k =>
    contDiffOn_spatial_pdc hl (hdu_cd j) k
  have hd3u_cd : ∀ j k m : Fin 3, ContDiffOn ℝ ∞
      (fun p : ℝ × R3 => pdc m (pdc k (pdc j (s.u p.1))) p.2) (Icc (-l) l ×ˢ univ) := fun j k m =>
    contDiffOn_spatial_pdc hl (hd2u_cd j k) m
  have hrho_c : ContinuousOn (fun p : ℝ × R3 => rho (s.u p.1) p.2) (Icc (-l) l ×ˢ univ) :=
    (hu_cd.continuousOn.norm).pow 2
  refine ⟨hrho_c, ?_, ?_, ?_⟩
  · intro j
    exact Complex.continuous_im.comp_continuousOn
      ((Complex.conjCLE.continuous.comp_continuousOn hu_cd.continuousOn).mul (hdu_cd j).continuousOn)
  · refine continuousOn_const.mul (continuousOn_finsetSum _ fun k _ => ?_)
    exact Complex.continuous_im.comp_continuousOn
      ((Complex.conjCLE.continuous.comp_continuousOn hu_cd.continuousOn).mul (hd2u_cd k k).continuousOn)
  · intro j
    refine (continuousOn_finsetSum _ fun k _ => ?_).sub ?_
    · exact Complex.continuous_re.comp_continuousOn
        (((Complex.conjCLE.continuous.comp_continuousOn hu_cd.continuousOn).mul
            (hd3u_cd k k j).continuousOn).sub
          ((Complex.conjCLE.continuous.comp_continuousOn (hd2u_cd k k).continuousOn).mul
            (hdu_cd j).continuousOn))
    · refine continuousOn_const.mul ((continuousOn_const.mul (hrho_c.pow 2)).mul ?_)
      exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
        ((Complex.conjCLE.continuous.comp_continuousOn hu_cd.continuousOn).mul (hdu_cd j).continuousOn))

lemma continuousOn_im_bilinear {l ε R : ℝ} (hε : 0 < ε)
    {G : Fin 3 → ℝ × R3 → ℝ} {F : ℝ × R3 → ℝ}
    (hG : ∀ j : Fin 3, ContinuousOn (G j) (Icc (-l) l ×ˢ univ))
    (hF : ContinuousOn F (Icc (-l) l ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × (R3 × R3) =>
      cutoffFun R q.2.1 * cutoffFun R q.2.2 *
        (∑ j : Fin 3, gradA ε j (q.2.1 - q.2.2) * G j (q.1, q.2.1)) * F (q.1, q.2.2))
      (Icc (-l) l ×ˢ univ) := by
  have hproj1 : ContinuousOn (fun q : ℝ × (R3 × R3) => (q.1, q.2.1)) (Icc (-l) l ×ˢ univ) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
  have hproj2 : ContinuousOn (fun q : ℝ × (R3 × R3) => (q.1, q.2.2)) (Icc (-l) l ×ˢ univ) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
  have hmap1 : MapsTo (fun q : ℝ × (R3 × R3) => (q.1, q.2.1)) (Icc (-l) l ×ˢ univ) (Icc (-l) l ×ˢ univ) :=
    fun q hq => ⟨hq.1, mem_univ _⟩
  have hmap2 : MapsTo (fun q : ℝ × (R3 × R3) => (q.1, q.2.2)) (Icc (-l) l ×ˢ univ) (Icc (-l) l ×ˢ univ) :=
    fun q hq => ⟨hq.1, mem_univ _⟩
  have hcut12_c : ContinuousOn (fun q : ℝ × (R3 × R3) => cutoffFun R q.2.1 * cutoffFun R q.2.2)
      (Icc (-l) l ×ˢ univ) :=
    ((((contDiff_cutoffFun R).continuous.comp continuous_fst).mul
      ((contDiff_cutoffFun R).continuous.comp continuous_snd)).comp
      (continuous_snd : Continuous (Prod.snd : ℝ × (R3 × R3) → R3 × R3))).continuousOn
  have hgradA_c : ∀ j : Fin 3, ContinuousOn (fun q : ℝ × (R3 × R3) => gradA ε j (q.2.1 - q.2.2))
      (Icc (-l) l ×ˢ univ) := fun j =>
    (((contDiff_gradA hε j).continuous.comp (continuous_fst.sub continuous_snd)).comp
      (continuous_snd : Continuous (Prod.snd : ℝ × (R3 × R3) → R3 × R3))).continuousOn
  have hsum_c : ContinuousOn (fun q : ℝ × (R3 × R3) =>
      ∑ j : Fin 3, gradA ε j (q.2.1 - q.2.2) * G j (q.1, q.2.1)) (Icc (-l) l ×ˢ univ) :=
    continuousOn_finsetSum Finset.univ fun j _ => (hgradA_c j).mul ((hG j).comp hproj1 hmap1)
  exact (hcut12_c.mul hsum_c).mul (hF.comp hproj2 hmap2)

lemma continuousOn_imDensity {l : ℝ} (hl : 0 < l)
    (s : NLSCritical.LocalSchwartzSolution l) {ε R : ℝ} (hε : 0 < ε) :
    ContinuousOn (Function.uncurry fun τ p => imDensity ε R (s.u τ) p) (Icc (-l) l ×ˢ univ) := by
  obtain ⟨hrho_c, hmom_c, _, _⟩ := continuousOn_sol_densities hl s
  have h := continuousOn_im_bilinear (R := R) hε hmom_c hrho_c
  have heq : (Function.uncurry fun τ p => imDensity ε R (s.u τ) p) =
      fun q : ℝ × (R3 × R3) =>
        cutoffFun R q.2.1 * cutoffFun R q.2.2 *
          (∑ j : Fin 3, gradA ε j (q.2.1 - q.2.2) * mom (s.u q.1) j q.2.1) * rho (s.u q.1) q.2.2 := by
    funext ⟨τ, x, y⟩; rfl
  rw [heq]; exact h

lemma continuousOn_imD12 {l : ℝ} (hl : 0 < l)
    (s : NLSCritical.LocalSchwartzSolution l) {ε R : ℝ} (hε : 0 < ε) :
    ContinuousOn (Function.uncurry fun τ p => imD1 ε R (s.u τ) p + imD2 ε R (s.u τ) p)
      (Icc (-l) l ×ˢ univ) := by
  obtain ⟨hrho_c, hmom_c, hdtrho_c, hdtmom_c⟩ := continuousOn_sol_densities hl s
  have h1 := continuousOn_im_bilinear (R := R) hε hdtmom_c hrho_c
  have h2 := continuousOn_im_bilinear (R := R) hε hmom_c hdtrho_c
  have heq : (Function.uncurry fun τ p => imD1 ε R (s.u τ) p + imD2 ε R (s.u τ) p) =
      fun q : ℝ × (R3 × R3) =>
        cutoffFun R q.2.1 * cutoffFun R q.2.2 *
          (∑ j : Fin 3, gradA ε j (q.2.1 - q.2.2) * imDtmom (s.u q.1) j q.2.1) * rho (s.u q.1) q.2.2 +
        cutoffFun R q.2.1 * cutoffFun R q.2.2 *
          (∑ j : Fin 3, gradA ε j (q.2.1 - q.2.2) * mom (s.u q.1) j q.2.1) * imDtrho (s.u q.1) q.2.2 := by
    funext ⟨τ, x, y⟩; rfl
  rw [heq]; exact h1.add h2

lemma interaction_morawetz_deriv_bound {l : ℝ} (hl : 0 < l)
    (s : NLSCritical.LocalSchwartzSolution l)
    {E : ℝ} (hE : ∀ t ∈ Icc (-l) l, NLSCritical.energy (s.u t) ≤ E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 1 ≤ R →
      ContinuousOn (imFunc ε R s) (Icc (-l) l) ∧
      ∃ dIM : ℝ → ℝ, ContinuousOn dIM (Icc (-l) l) ∧
        (∀ τ ∈ Ioo (-l) l, HasDerivAt (imFunc ε R s) (dIM τ) τ) ∧
        (∀ τ ∈ Ioo (-l) l,
          (1 / 2) * (∫ p : R3 × R3, cutoffFun R p.1 * cutoffFun R p.2 *
            negBilapA ε (p.1 - p.2) * rho (s.u τ) p.1 * rho (s.u τ) p.2) - K / R ≤ dIM τ) := by
  obtain ⟨Mχ, hMχ_pos, hMχ⟩ := cutoffFun_pd_bounds
  have h0_mem : (0 : ℝ) ∈ Icc (-l) l := ⟨by linarith, by linarith⟩
  have hE0 : 0 ≤ E := (energy_components_le s hE h0_mem).1
  set M0 : ℝ := ∫ x : R3, ‖s.u 0 x‖ ^ 2
  have hM0_nn : 0 ≤ M0 := integral_nonneg fun _ => sq_nonneg _
  let K : ℝ :=
    9 * (1 / 2) * Mχ * (3 * (7 / ε ^ 2) + 3 * (2 / ε) + 1) * M0 ^ 2 +
    9 * (2 * Mχ) * (2 * E) * M0 +
    3 * ((2 / 3) * Mχ) * (6 * E) * M0 +
    9 * (2 * Mχ) * ((1 / 2) * M0 + E) ^ 2
  have hK_nn : 0 ≤ K := by positivity
  refine ⟨K, hK_nn, fun R hR1 => ?_⟩
  have hR : 0 < R := by linarith
  let KR : Set (R3 × R3) := Metric.closedBall (0 : R3) (2 * R) ×ˢ Metric.closedBall (0 : R3) (2 * R)
  have hKR_comp : IsCompact KR := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hKR_meas : MeasurableSet KR := measurableSet_closedBall.prod measurableSet_closedBall
  have hKR_fin : (volume : Measure (R3 × R3)) KR ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne measure_closedBall_lt_top.ne
  have himDens_c := continuousOn_imDensity hl s (R := R) hε
  have hdIMdens_c := continuousOn_imD12 hl s (R := R) hε
  have hsupp : ∀ τ ∈ Icc (-l) l, ∀ p : R3 × R3, p ∉ KR →
      imDensity ε R (s.u τ) p = 0 ∧ (imD1 ε R (s.u τ) p + imD2 ε R (s.u τ) p) = 0 := fun τ _ p hp => by
    have hor : 2 * R < ‖p.1‖ ∨ 2 * R < ‖p.2‖ := by
      by_contra h; push Not at h
      exact hp ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using h.1,
                by simpa [Metric.mem_closedBall, dist_zero_right] using h.2⟩
    have hcz : cutoffFun R p.1 * cutoffFun R p.2 = 0 := by
      rcases hor with h1 | h2
      · rw [cutoffFun_eq_zero_of_le_norm hR h1.le, zero_mul]
      · rw [cutoffFun_eq_zero_of_le_norm hR h2.le, mul_zero]
    exact ⟨by simp [imDensity, hcz], by simp [imD1, imD2, hcz]⟩
  have hIM_cont : ContinuousOn (imFunc ε R s) (Icc (-l) l) :=
    continuousOn_integral_compact hKR_comp hKR_meas hKR_fin
      (F := fun τ p => imDensity ε R (s.u τ) p) himDens_c
      (fun τ hτ p hp => (hsupp τ hτ p hp).1)
  have hdIM_cont : ContinuousOn (fun τ => ∫ p : R3 × R3, (imD1 ε R (s.u τ) p + imD2 ε R (s.u τ) p))
      (Icc (-l) l) :=
    continuousOn_integral_compact hKR_comp hKR_meas hKR_fin
      (F := fun τ p => imD1 ε R (s.u τ) p + imD2 ε R (s.u τ) p) hdIMdens_c
      (fun τ hτ p hp => (hsupp τ hτ p hp).2)
  refine ⟨hIM_cont, fun τ => ∫ p : R3 × R3, (imD1 ε R (s.u τ) p + imD2 ε R (s.u τ) p),
    hdIM_cont, ?_, ?_⟩
  · intro τ hτ
    exact hasDerivAt_integral_compact hKR_comp hKR_meas hKR_fin
      (F := fun τ p => imDensity ε R (s.u τ) p)
      (F' := fun τ p => imD1 ε R (s.u τ) p + imD2 ε R (s.u τ) p)
      himDens_c hdIMdens_c hsupp
      (fun σ hσ p => im_hasDerivAt_pointwise s ε R hσ p) hτ
  · intro τ hτ
    have hτ_icc : τ ∈ Icc (-l) l := Ioo_subset_Icc_self hτ
    obtain ⟨_, hint_u2, hint_u6, hint_du2, hkin_le, hpot_le⟩ := energy_components_le s hE hτ_icc
    have hmass : ∫ x : R3, ‖s.u τ x‖ ^ 2 = M0 := mass_conservation hl s hE hτ_icc
    exact spatial_im_lower_bound hε hR1 hMχ_pos hMχ hM0_nn hE0 (sol_contDiff_space s hτ_icc)
      hint_u2 hint_u6 hint_du2 hmass hkin_le hpot_le

/- Section 5: R -> infinity limit, eps -> 0 cube + Fatou limit, and OMA.solution -/

lemma continuousOn_G_negBilapA {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {ε R : ℝ} (hε : 0 < ε) :
    ContinuousOn (fun q : ℝ × (R3 × R3) =>
      cutoffFun R q.2.1 * cutoffFun R q.2.2 * negBilapA ε (q.2.1 - q.2.2) *
        rho (s.u q.1) q.2.1 * rho (s.u q.1) q.2.2) (Icc (-l) l ×ˢ univ) := by
  have hrho_c : ContinuousOn (fun q : ℝ × R3 => rho (s.u q.1) q.2) (Icc (-l) l ×ˢ univ) :=
    (s.smooth.continuousOn.norm).pow 2
  have hnb_c : Continuous (fun p : R3 × R3 => negBilapA ε (p.1 - p.2)) :=
    (continuous_const.div ((contDiff_rEps hε).continuous.pow 7)
      fun z => pow_ne_zero 7 (rEps_pos hε z).ne').comp (continuous_fst.sub continuous_snd)
  exact ((((((contDiff_cutoffFun R).continuous.comp (continuous_fst.comp continuous_snd)).mul
    ((contDiff_cutoffFun R).continuous.comp (continuous_snd.comp continuous_snd))).mul
    (hnb_c.comp continuous_snd)).continuousOn).mul
    (hrho_c.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
      fun q hq => ⟨hq.1, mem_univ _⟩)).mul
    (hrho_c.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
      fun q hq => ⟨hq.1, mem_univ _⟩)

lemma lintegral_negBilapA_bound {l : ℝ} (hl : 0 < l) (s : NLSCritical.LocalSchwartzSolution l)
    {E : ℝ} (hE : ∀ t ∈ Icc (-l) l, NLSCritical.energy (s.u t) ≤ E)
    {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ t in Icc (-l) l, ∫⁻ p : R3 × R3,
        ENNReal.ofReal (negBilapA ε (p.1 - p.2) * rho (s.u t) p.1 * rho (s.u t) p.2) ≤
      ENNReal.ofReal (4 * Real.sqrt 2 * (∫ x : R3, ‖s.u 0 x‖ ^ 2) ^ (3 / 2 : ℝ) * E ^ (1 / 2 : ℝ)) := by
  obtain ⟨K, hK_nn, hK⟩ := interaction_morawetz_deriv_bound hl s hE hε
  have h0_mem : (0 : ℝ) ∈ Icc (-l) l := ⟨by linarith, by linarith⟩
  set B : ℝ := 4 * Real.sqrt 2 * (∫ x : R3, ‖s.u 0 x‖ ^ 2) ^ (3 / 2 : ℝ) * E ^ (1 / 2 : ℝ)
  have hB_nn : 0 ≤ B := by
    have hM0 : 0 ≤ ∫ x : R3, ‖s.u 0 x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hE0 : 0 ≤ E := (energy_components_le s hE h0_mem).1
    positivity
  have hR_bound : ∀ n : ℕ,
      ∫⁻ t in Icc (-l) l, ∫⁻ p : R3 × R3,
          ENNReal.ofReal (cutoffFun ((n : ℝ) + 1) p.1 * cutoffFun ((n : ℝ) + 1) p.2 *
            negBilapA ε (p.1 - p.2) * rho (s.u t) p.1 * rho (s.u t) p.2) ≤
        ENNReal.ofReal (B + (4 * l * K) / ((n : ℝ) + 1)) := by
    intro n
    set R : ℝ := (n : ℝ) + 1
    have hR1 : 1 ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hR : 0 < R := by linarith
    obtain ⟨hIM_c, dIM, hdIM_c, hIM_d, hlb⟩ := hK R hR1
    let G : ℝ → R3 × R3 → ℝ := fun t p =>
      cutoffFun R p.1 * cutoffFun R p.2 * negBilapA ε (p.1 - p.2) * rho (s.u t) p.1 * rho (s.u t) p.2
    let KR : Set (R3 × R3) := Metric.closedBall (0 : R3) (2 * R) ×ˢ Metric.closedBall (0 : R3) (2 * R)
    have hKR_comp : IsCompact KR := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    have hKR_meas : MeasurableSet KR := measurableSet_closedBall.prod measurableSet_closedBall
    have hKR_fin : (volume : Measure (R3 × R3)) KR ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne measure_closedBall_lt_top.ne
    have hG_c : ContinuousOn (Function.uncurry G) (Icc (-l) l ×ˢ univ) :=
      continuousOn_G_negBilapA s hε
    have hG_supp : ∀ t ∈ Icc (-l) l, ∀ p : R3 × R3, p ∉ KR → G t p = 0 := fun t _ p hp => by
      have hor : 2 * R < ‖p.1‖ ∨ 2 * R < ‖p.2‖ := by
        by_contra h; push Not at h
        exact hp ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using h.1,
                  by simpa [Metric.mem_closedBall, dist_zero_right] using h.2⟩
      dsimp only [G]
      rcases hor with h1 | h2
      · rw [cutoffFun_eq_zero_of_le_norm hR h1.le]; ring
      · rw [cutoffFun_eq_zero_of_le_norm hR h2.le]; ring
    have hG_int_c : ContinuousOn (fun t => ∫ p : R3 × R3, G t p) (Icc (-l) l) :=
      continuousOn_integral_compact hKR_comp hKR_meas hKR_fin hG_c hG_supp
    have hftc : ∫ t in (-l)..l, dIM t = imFunc ε R s l - imFunc ε R s (-l) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hIM_c hIM_d
        (hdIM_c.intervalIntegrable_of_Icc (by linarith))
    have hboch_le : ∫ t in Icc (-l) l, ∫ p : R3 × R3, G t p ≤ B + (4 * l * K) / R := by
      have hG_i : IntegrableOn (fun t => ∫ p : R3 × R3, G t p) (Icc (-l) l) volume :=
        hG_int_c.integrableOn_Icc
      have hd_i : IntegrableOn dIM (Icc (-l) l) volume := hdIM_c.integrableOn_Icc
      have hmono : ∫ t in Icc (-l) l, ((1 / 2) * (∫ p : R3 × R3, G t p) - K / R) ≤
          ∫ t in Icc (-l) l, dIM t := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioo, MeasureTheory.integral_Icc_eq_integral_Ioo]
        have hsub_i : IntegrableOn (fun t => (1 / 2) * (∫ p : R3 × R3, G t p) - K / R) (Icc (-l) l) volume :=
          (hG_i.const_mul (1 / 2)).sub (integrableOn_const (hs := measure_Icc_lt_top.ne))
        exact setIntegral_mono_on (hsub_i.mono_set Ioo_subset_Icc_self)
          (hd_i.mono_set Ioo_subset_Icc_self) measurableSet_Ioo hlb
      have hIcc_eq_int : ∫ t in Icc (-l) l, dIM t = imFunc ε R s l - imFunc ε R s (-l) := by
        rw [← hftc, intervalIntegral.integral_of_le (by linarith),
          MeasureTheory.integral_Icc_eq_integral_Ioc]
      rw [hIcc_eq_int, integral_sub (hG_i.const_mul _) (integrableOn_const (hs := measure_Icc_lt_top.ne)),
        integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith)] at hmono
      have hb1 := imFunc_abs_le hl s hE hε hR (τ := l) ⟨by linarith, le_rfl⟩
      have hb2 := imFunc_abs_le hl s hE hε hR (τ := -l) ⟨le_rfl, by linarith⟩
      have hdiff_le : imFunc ε R s l - imFunc ε R s (-l) ≤ B / 2 := by
        dsimp only [B]
        linarith [le_abs_self (imFunc ε R s l), neg_abs_le (imFunc ε R s (-l))]
      have hsub_eq : (l - -l) * (K / R) = (2 * l * K) / R := by ring
      have hsub_eq2 : 2 * ((2 * l * K) / R) = (4 * l * K) / R := by ring
      linarith
    have hinner_eq : ∀ t ∈ Icc (-l) l,
        (∫⁻ p : R3 × R3, ENNReal.ofReal (G t p)) = ENNReal.ofReal (∫ p : R3 × R3, G t p) := by
      intro t ht
      have hnb_c : Continuous (fun p : R3 × R3 => negBilapA ε (p.1 - p.2)) :=
        (continuous_const.div ((contDiff_rEps hε).continuous.pow 7)
          fun z => pow_ne_zero 7 (rEps_pos hε z).ne').comp (continuous_fst.sub continuous_snd)
      have hr_c : Continuous (rho (s.u t)) := ((sol_contDiff_space s ht).continuous.norm).pow 2
      have hGt_c : Continuous (G t) :=
        (((((contDiff_cutoffFun R).continuous.comp continuous_fst).mul
          ((contDiff_cutoffFun R).continuous.comp continuous_snd)).mul hnb_c).mul
          (hr_c.comp continuous_fst)).mul (hr_c.comp continuous_snd)
      have hGt_supp : HasCompactSupport (G t) :=
        HasCompactSupport.of_support_subset_isCompact hKR_comp fun p hp => by
          by_contra h; exact hp (hG_supp t ht p h)
      have hGt_int : Integrable (G t) volume := hGt_c.integrable_of_hasCompactSupport hGt_supp
      exact (ofReal_integral_eq_lintegral_ofReal hGt_int
        (Eventually.of_forall fun p => by
          dsimp only [G, rho]
          have h1 := cutoffFun_nonneg R p.1
          have h2 := cutoffFun_nonneg R p.2
          have h3 := negBilapA_nonneg hε (p.1 - p.2)
          positivity)).symm
    have houter : ∫⁻ t in Icc (-l) l, ∫⁻ p : R3 × R3, ENNReal.ofReal (G t p) =
        ENNReal.ofReal (∫ t in Icc (-l) l, ∫ p : R3 × R3, G t p) := by
      rw [setLIntegral_congr_fun measurableSet_Icc hinner_eq]
      exact (ofReal_integral_eq_lintegral_ofReal hG_int_c.integrableOn_Icc
        (Eventually.of_forall fun t => integral_nonneg fun p => by
          dsimp only [G, rho]
          have h1 := cutoffFun_nonneg R p.1
          have h2 := cutoffFun_nonneg R p.2
          have h3 := negBilapA_nonneg hε (p.1 - p.2)
          positivity)).symm
    rw [houter]
    exact ENNReal.ofReal_le_ofReal hboch_le
  let fR : ℕ → ℝ → R3 × R3 → ℝ≥0∞ := fun n t p =>
    ENNReal.ofReal (cutoffFun ((n : ℝ) + 1) p.1 * cutoffFun ((n : ℝ) + 1) p.2 *
      negBilapA ε (p.1 - p.2) * rho (s.u t) p.1 * rho (s.u t) p.2)
  have hfR_meas_p : ∀ n : ℕ, ∀ t ∈ Icc (-l) l, AEMeasurable (fR n t) volume := fun n t ht => by
    have hnb_c : Continuous (fun p : R3 × R3 => negBilapA ε (p.1 - p.2)) :=
      (continuous_const.div ((contDiff_rEps hε).continuous.pow 7)
        fun z => pow_ne_zero 7 (rEps_pos hε z).ne').comp (continuous_fst.sub continuous_snd)
    have hr_c : Continuous (rho (s.u t)) := ((sol_contDiff_space s ht).continuous.norm).pow 2
    exact (ENNReal.continuous_ofReal.comp
      ((((((contDiff_cutoffFun _).continuous.comp continuous_fst).mul
        ((contDiff_cutoffFun _).continuous.comp continuous_snd)).mul hnb_c).mul
        (hr_c.comp continuous_fst)).mul (hr_c.comp continuous_snd))).aemeasurable
  have hfR_meas_t : ∀ n : ℕ, AEMeasurable (fun t => ∫⁻ p : R3 × R3, fR n t p)
      (volume.restrict (Icc (-l) l)) := fun n => by
    set R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := by positivity
    let KR : Set (R3 × R3) := Metric.closedBall (0 : R3) (2 * R) ×ˢ Metric.closedBall (0 : R3) (2 * R)
    have hKR_comp : IsCompact KR := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    have hKR_meas : MeasurableSet KR := measurableSet_closedBall.prod measurableSet_closedBall
    have hKR_fin : (volume : Measure (R3 × R3)) KR ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne measure_closedBall_lt_top.ne
    have hG_c := continuousOn_G_negBilapA (R := R) s hε
    have hcont : ContinuousOn (fun t => ENNReal.ofReal (∫ p : R3 × R3,
        cutoffFun R p.1 * cutoffFun R p.2 * negBilapA ε (p.1 - p.2) *
          rho (s.u t) p.1 * rho (s.u t) p.2)) (Icc (-l) l) :=
      ENNReal.continuous_ofReal.comp_continuousOn
        (continuousOn_integral_compact hKR_comp hKR_meas hKR_fin hG_c fun t _ p hp => by
          have hor : 2 * R < ‖p.1‖ ∨ 2 * R < ‖p.2‖ := by
            by_contra h; push Not at h
            exact hp ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using h.1,
                      by simpa [Metric.mem_closedBall, dist_zero_right] using h.2⟩
          rcases hor with h1 | h2
          · rw [cutoffFun_eq_zero_of_le_norm hR h1.le]; ring
          · rw [cutoffFun_eq_zero_of_le_norm hR h2.le]; ring)
    refine (hcont.aemeasurable measurableSet_Icc).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hnb_c : Continuous (fun p : R3 × R3 => negBilapA ε (p.1 - p.2)) :=
      (continuous_const.div ((contDiff_rEps hε).continuous.pow 7)
        fun z => pow_ne_zero 7 (rEps_pos hε z).ne').comp (continuous_fst.sub continuous_snd)
    have hr_c : Continuous (rho (s.u t)) := ((sol_contDiff_space s ht).continuous.norm).pow 2
    have hGt_c : Continuous (fun p : R3 × R3 =>
        cutoffFun R p.1 * cutoffFun R p.2 * negBilapA ε (p.1 - p.2) *
          rho (s.u t) p.1 * rho (s.u t) p.2) :=
      (((((contDiff_cutoffFun R).continuous.comp continuous_fst).mul
        ((contDiff_cutoffFun R).continuous.comp continuous_snd)).mul hnb_c).mul
        (hr_c.comp continuous_fst)).mul (hr_c.comp continuous_snd)
    have hGt_supp : HasCompactSupport (fun p : R3 × R3 =>
        cutoffFun R p.1 * cutoffFun R p.2 * negBilapA ε (p.1 - p.2) *
          rho (s.u t) p.1 * rho (s.u t) p.2) :=
      HasCompactSupport.of_support_subset_isCompact hKR_comp fun p hp => by
        by_contra h
        have hor : 2 * R < ‖p.1‖ ∨ 2 * R < ‖p.2‖ := by
          by_contra hh; push Not at hh
          exact h ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hh.1,
                   by simpa [Metric.mem_closedBall, dist_zero_right] using hh.2⟩
        apply hp; dsimp only
        rcases hor with h1 | h2
        · rw [cutoffFun_eq_zero_of_le_norm hR h1.le]; ring
        · rw [cutoffFun_eq_zero_of_le_norm hR h2.le]; ring
    exact ofReal_integral_eq_lintegral_ofReal (hGt_c.integrable_of_hasCompactSupport hGt_supp)
      (Eventually.of_forall fun p => by
        have h1 := cutoffFun_nonneg R p.1
        have h2 := cutoffFun_nonneg R p.2
        have h3 := negBilapA_nonneg hε (p.1 - p.2)
        dsimp only [rho]; positivity)
  have hliminf_t : ∀ t ∈ Icc (-l) l,
      ∫⁻ p : R3 × R3, ENNReal.ofReal (negBilapA ε (p.1 - p.2) * rho (s.u t) p.1 * rho (s.u t) p.2) ≤
        liminf (fun n : ℕ => ∫⁻ p : R3 × R3, fR n t p) atTop := fun t ht => by
    have hpw : ∀ p : R3 × R3,
        ENNReal.ofReal (negBilapA ε (p.1 - p.2) * rho (s.u t) p.1 * rho (s.u t) p.2) =
          liminf (fun n : ℕ => fR n t p) atTop := fun p => by
      have hev : ∀ᶠ n : ℕ in atTop,
          fR n t p = ENNReal.ofReal (negBilapA ε (p.1 - p.2) * rho (s.u t) p.1 * rho (s.u t) p.2) := by
        obtain ⟨N, hN⟩ := exists_nat_gt (max ‖p.1‖ ‖p.2‖)
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        have hnR : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have h1 : ‖p.1‖ ≤ (n : ℝ) + 1 := by linarith [le_max_left ‖p.1‖ ‖p.2‖]
        have h2 : ‖p.2‖ ≤ (n : ℝ) + 1 := by linarith [le_max_right ‖p.1‖ ‖p.2‖]
        dsimp only [fR]
        rw [cutoffFun_eq_one_of_norm_le (by positivity) h1,
          cutoffFun_eq_one_of_norm_le (by positivity) h2, one_mul, one_mul]
      exact (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)).liminf_eq.symm
    calc ∫⁻ p : R3 × R3, ENNReal.ofReal (negBilapA ε (p.1 - p.2) * rho (s.u t) p.1 * rho (s.u t) p.2)
        = ∫⁻ p : R3 × R3, liminf (fun n : ℕ => fR n t p) atTop := by
          refine lintegral_congr fun p => hpw p
      _ ≤ liminf (fun n : ℕ => ∫⁻ p : R3 × R3, fR n t p) atTop :=
          lintegral_liminf_le' fun n => hfR_meas_p n t ht
  have hlim_rhs : Tendsto (fun n : ℕ => ENNReal.ofReal (B + (4 * l * K) / ((n : ℝ) + 1)))
      atTop (𝓝 (ENNReal.ofReal B)) := by
    have h0 : Tendsto (fun n : ℕ => (4 * l * K) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [div_eq_mul_inv] using hinv.const_mul (4 * l * K)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (by simpa using tendsto_const_nhds.add h0)
  calc ∫⁻ t in Icc (-l) l, ∫⁻ p : R3 × R3,
          ENNReal.ofReal (negBilapA ε (p.1 - p.2) * rho (s.u t) p.1 * rho (s.u t) p.2)
      ≤ ∫⁻ t in Icc (-l) l, liminf (fun n : ℕ => ∫⁻ p : R3 × R3, fR n t p) atTop :=
        setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall hliminf_t)
    _ ≤ liminf (fun n : ℕ => ∫⁻ t in Icc (-l) l, ∫⁻ p : R3 × R3, fR n t p) atTop :=
        lintegral_liminf_le' hfR_meas_t
    _ ≤ liminf (fun n : ℕ => ENNReal.ofReal (B + (4 * l * K) / ((n : ℝ) + 1))) atTop :=
        liminf_le_liminf (Eventually.of_forall hR_bound)
    _ = ENNReal.ofReal B := hlim_rhs.liminf_eq

/- Local cube lower bound for negBilapA as eps -> 0 (no spherical coordinates needed) -/

lemma liminf_negBilapA_cube {f : R3 → ℝ} (hf_c : Continuous f) (hf_nn : ∀ y, 0 ≤ f y) (x : R3) :
    ENNReal.ofReal ((15 / 16) * f x) ≤
      liminf (fun n : ℕ => ∫⁻ y : R3,
        ENNReal.ofReal (negBilapA (((n : ℝ) + 1)⁻¹) (x - y) * f y)) atTop := by
  by_cases hfx : f x = 0
  · simp [hfx]
  · have hfx_pos : 0 < f x := lt_of_le_of_ne (hf_nn x) (Ne.symm hfx)
    -- Show ENNReal.ofReal ((15 / 16) * (f x - η)) ≤ liminf for every 0 < η < f x
    suffices hη : ∀ η : ℝ, 0 < η → η < f x →
        ENNReal.ofReal ((15 / 16) * (f x - η)) ≤
          liminf (fun n : ℕ => ∫⁻ y : R3,
            ENNReal.ofReal (negBilapA (((n : ℝ) + 1)⁻¹) (x - y) * f y)) atTop by
      by_contra hlt; push Not at hlt
      set L := liminf (fun n : ℕ => ∫⁻ y : R3,
        ENNReal.ofReal (negBilapA (((n : ℝ) + 1)⁻¹) (x - y) * f y)) atTop
      have hL_lt_top : L ≠ ⊤ := ne_top_of_lt hlt
      have hL_real : L.toReal < (15 / 16) * f x := by
        rw [← ENNReal.ofReal_toReal hL_lt_top] at hlt
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt
      let η : ℝ := (f x - (16 / 15) * L.toReal) / 2
      have hη_pos : 0 < η := by dsimp only [η]; linarith
      have hη_lt : η < f x := by dsimp only [η]; linarith [ENNReal.toReal_nonneg (a := L)]
      have hle := hη η hη_pos hη_lt
      rw [← ENNReal.ofReal_toReal hL_lt_top] at hle
      have hle' := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
      dsimp only [η] at hle'; linarith
    intro η hη_pos hη_lt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf_c.continuousAt η hη_pos
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
    have hev : ∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal ((15 / 16) * (f x - η)) ≤
          ∫⁻ y : R3, ENNReal.ofReal (negBilapA (((n : ℝ) + 1)⁻¹) (x - y) * f y) := by
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      set ε : ℝ := ((n : ℝ) + 1)⁻¹
      have hε : 0 < ε := by positivity
      have h2ε_lt : 2 * ε < δ := by
        have hn1 : 2 / δ < (n : ℝ) + 1 := by
          have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        dsimp only [ε]
        rw [mul_inv_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have : 2 < δ * ((n : ℝ) + 1) := by
          have := (div_lt_iff₀ hδ_pos).mp hn1; linarith
        linarith
      let Q : Set R3 := {y : R3 | ∀ i : Fin 3, |y.ofLp i - x.ofLp i| ≤ ε}
      have hQ_meas : MeasurableSet Q := by
        have h1 : Q = ⋂ i : Fin 3, {y : R3 | |y.ofLp i - x.ofLp i| ≤ ε} := by ext y; simp [Q]
        rw [h1]
        exact MeasurableSet.iInter fun i =>
          measurableSet_le ((EuclideanSpace.proj i : R3 →L[ℝ] ℝ).continuous.sub continuous_const).abs.measurable
            measurable_const
      have hQ_pw : ∀ y ∈ Q,
          ENNReal.ofReal ((15 / (128 * ε ^ 3)) * (f x - η)) ≤
            ENNReal.ofReal (negBilapA ε (x - y) * f y) := fun y hy => by
        refine ENNReal.ofReal_le_ofReal ?_
        have hnorm_sq : ‖x - y‖ ^ 2 ≤ 3 * ε ^ 2 := by
          rw [norm_sq_eq_sum_coords]
          have hterm : ∀ i : Fin 3, (x - y).ofLp i ^ 2 ≤ ε ^ 2 := fun i => by
            have hi : |(x - y).ofLp i| ≤ ε := by
              have : (x - y).ofLp i = -(y.ofLp i - x.ofLp i) := by
                rw [show (x - y).ofLp i = x.ofLp i - y.ofLp i from rfl]; ring
              rw [this, abs_neg]; exact hy i
            calc (x - y).ofLp i ^ 2 = |(x - y).ofLp i| ^ 2 := (sq_abs _).symm
              _ ≤ ε ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hi 2
          calc ∑ i : Fin 3, (x - y).ofLp i ^ 2 ≤ ∑ _i : Fin 3, ε ^ 2 := Finset.sum_le_sum fun i _ => hterm i
            _ = 3 * ε ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        have hdist : dist y x < δ := by
          rw [dist_eq_norm, norm_sub_rev]
          have hlt4 : ‖x - y‖ ^ 2 < (2 * ε) ^ 2 := by nlinarith [sq_pos_of_pos hε]
          have hlt2 : ‖x - y‖ < 2 * ε := by nlinarith [norm_nonneg (x - y), hε]
          exact hlt2.trans h2ε_lt
        have hfy : f x - η ≤ f y := by
          have := hδ hdist
          rw [Real.dist_eq, abs_lt] at this; linarith
        have hr_le : rEps ε (x - y) ≤ 2 * ε := by
          dsimp only [rEps]
          have : ‖x - y‖ ^ 2 + ε ^ 2 ≤ (2 * ε) ^ 2 := by linarith
          calc Real.sqrt (‖x - y‖ ^ 2 + ε ^ 2) ≤ Real.sqrt ((2 * ε) ^ 2) := Real.sqrt_le_sqrt this
            _ = 2 * ε := Real.sqrt_sq (by positivity)
        have hnb_ge : 15 / (128 * ε ^ 3) ≤ negBilapA ε (x - y) := by
          dsimp only [negBilapA]
          have hr_pow : rEps ε (x - y) ^ 7 ≤ (2 * ε) ^ 7 :=
            pow_le_pow_left₀ (rEps_pos hε _).le hr_le 7
          have hrew : 15 / (128 * ε ^ 3) = 15 * ε ^ 4 / (2 * ε) ^ 7 := by
            have hεne : ε ≠ 0 := hε.ne'; field_simp; ring
          rw [hrew]
          exact div_le_div_of_nonneg_left (by positivity) (pow_pos (rEps_pos hε _) 7) hr_pow
        exact mul_le_mul hnb_ge hfy (by linarith) (negBilapA_nonneg hε _)
      calc ENNReal.ofReal ((15 / 16) * (f x - η))
          = ENNReal.ofReal ((15 / (128 * ε ^ 3)) * (f x - η)) * ENNReal.ofReal (8 * ε ^ 3) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; have hεne : ε ≠ 0 := hε.ne'; field_simp; ring
        _ = ∫⁻ _y in Q, ENNReal.ofReal ((15 / (128 * ε ^ 3)) * (f x - η)) := by
            rw [setLIntegral_const, volume_cube_R3 x hε]
        _ ≤ ∫⁻ y in Q, ENNReal.ofReal (negBilapA ε (x - y) * f y) :=
            setLIntegral_mono_ae' hQ_meas (Eventually.of_forall hQ_pw)
        _ ≤ ∫⁻ y : R3, ENNReal.ofReal (negBilapA ε (x - y) * f y) :=
            setLIntegral_le_lintegral Q _
    calc ENNReal.ofReal ((15 / 16) * (f x - η))
        = liminf (fun _ : ℕ => ENNReal.ofReal ((15 / 16) * (f x - η))) atTop :=
          tendsto_const_nhds.liminf_eq.symm
      _ ≤ liminf (fun n : ℕ => ∫⁻ y : R3,
            ENNReal.ofReal (negBilapA (((n : ℝ) + 1)⁻¹) (x - y) * f y)) atTop :=
          liminf_le_liminf hev

lemma interaction_morawetz_main {l : ℝ} (hl : 0 < l)
    (s : NLSCritical.LocalSchwartzSolution l)
    {E : ℝ} (hE : ∀ t ∈ Icc (-l) l, NLSCritical.energy (s.u t) ≤ E) :
    ∫ t in Icc (-l) l, ∫ x : R3, ‖s.u t x‖ ^ 4 ≤
      7 * (∫ x : R3, ‖s.u 0 x‖ ^ 2) ^ (3 / 2 : ℝ) * E ^ (1 / 2 : ℝ) := by
  set M0 : ℝ := ∫ x : R3, ‖s.u 0 x‖ ^ 2
  have hM0_nn : 0 ≤ M0 := integral_nonneg fun _ => sq_nonneg _
  have h0_mem : (0 : ℝ) ∈ Icc (-l) l := ⟨by linarith, by linarith⟩
  have hE0 : 0 ≤ E := (energy_components_le s hE h0_mem).1
  set B : ℝ := 4 * Real.sqrt 2 * M0 ^ (3 / 2 : ℝ) * E ^ (1 / 2 : ℝ)
  have hB_nn : 0 ≤ B := by positivity
  -- Step 1: For each ε_n = 1/(n+1), Tonelli splits ∫⁻ p into ∫⁻ x, ∫⁻ y
  let H : ℕ → ℝ → R3 → ℝ≥0∞ := fun n t x =>
    ENNReal.ofReal (rho (s.u t) x) *
      ∫⁻ y : R3, ENNReal.ofReal (negBilapA (((n : ℝ) + 1)⁻¹) (x - y) * rho (s.u t) y)
  have hstep1 : ∀ n : ℕ, ∫⁻ t in Icc (-l) l, ∫⁻ x : R3, H n t x ≤ ENNReal.ofReal B := fun n => by
    set ε : ℝ := ((n : ℝ) + 1)⁻¹
    have hε : 0 < ε := by positivity
    have hbd := lintegral_negBilapA_bound hl s hE hε
    refine le_trans ?_ hbd
    refine setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun t ht => ?_)
    have hnb_c : Continuous (fun p : R3 × R3 => negBilapA ε (p.1 - p.2)) :=
      (continuous_const.div ((contDiff_rEps hε).continuous.pow 7)
        fun z => pow_ne_zero 7 (rEps_pos hε z).ne').comp (continuous_fst.sub continuous_snd)
    have hr_c : Continuous (rho (s.u t)) := ((sol_contDiff_space s ht).continuous.norm).pow 2
    have hmeas : AEMeasurable (fun p : R3 × R3 =>
        ENNReal.ofReal (negBilapA ε (p.1 - p.2) * rho (s.u t) p.1 * rho (s.u t) p.2)) volume :=
      (ENNReal.continuous_ofReal.comp ((hnb_c.mul (hr_c.comp continuous_fst)).mul
        (hr_c.comp continuous_snd))).aemeasurable
    rw [Measure.volume_eq_prod, lintegral_prod _ hmeas]
    refine le_of_eq (lintegral_congr fun x => ?_)
    dsimp only [H]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y => ?_
    rw [← ENNReal.ofReal_mul (show 0 ≤ rho (s.u t) x from sq_nonneg _)]
    congr 1; ring
  -- Step 2: Measurability of x ↦ H n t x and t ↦ ∫⁻ x, H n t x
  have hH_meas_x : ∀ n : ℕ, ∀ t ∈ Icc (-l) l, AEMeasurable (H n t) volume := fun n t ht => by
    set ε : ℝ := ((n : ℝ) + 1)⁻¹
    have hε : 0 < ε := by positivity
    have hnb_c : Continuous (fun p : R3 × R3 => negBilapA ε (p.1 - p.2)) :=
      (continuous_const.div ((contDiff_rEps hε).continuous.pow 7)
        fun z => pow_ne_zero 7 (rEps_pos hε z).ne').comp (continuous_fst.sub continuous_snd)
    have hr_c : Continuous (rho (s.u t)) := ((sol_contDiff_space s ht).continuous.norm).pow 2
    have hm1 : Measurable (fun p : R3 × R3 => ENNReal.ofReal (negBilapA ε (p.1 - p.2) * rho (s.u t) p.2)) :=
      (ENNReal.continuous_ofReal.comp (hnb_c.mul (hr_c.comp continuous_snd))).measurable
    exact (ENNReal.continuous_ofReal.comp hr_c).measurable.aemeasurable.mul
      (hm1.lintegral_prod_right').aemeasurable
  have hH_meas_t : ∀ n : ℕ, AEMeasurable (fun t => ∫⁻ x : R3, H n t x)
      (volume.restrict (Icc (-l) l)) := fun n => by
    set ε : ℝ := ((n : ℝ) + 1)⁻¹
    have hε : 0 < ε := by positivity
    have hnb_c : Continuous (fun p : R3 × R3 => negBilapA ε (p.1 - p.2)) :=
      (continuous_const.div ((contDiff_rEps hε).continuous.pow 7)
        fun z => pow_ne_zero 7 (rEps_pos hε z).ne').comp (continuous_fst.sub continuous_snd)
    have hrho_c : ContinuousOn (fun q : ℝ × R3 => rho (s.u q.1) q.2) (Icc (-l) l ×ˢ univ) :=
      (s.smooth.continuousOn.norm).pow 2
    have hcont : ContinuousOn (fun q : ℝ × (R3 × R3) =>
        ENNReal.ofReal (negBilapA ε (q.2.1 - q.2.2) * rho (s.u q.1) q.2.1 * rho (s.u q.1) q.2.2))
        (Icc (-l) l ×ˢ univ) :=
      ENNReal.continuous_ofReal.comp_continuousOn
        (((hnb_c.comp continuous_snd).continuousOn.mul
          (hrho_c.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
            fun q hq => ⟨hq.1, mem_univ _⟩)).mul
          (hrho_c.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
            fun q hq => ⟨hq.1, mem_univ _⟩))
    have hae : AEMeasurable (fun q : ℝ × (R3 × R3) =>
        ENNReal.ofReal (negBilapA ε (q.2.1 - q.2.2) * rho (s.u q.1) q.2.1 * rho (s.u q.1) q.2.2))
        ((volume.restrict (Icc (-l) l)).prod volume) := by
      rw [Measure.restrict_prod_eq_prod_univ]
      exact hcont.aemeasurable (measurableSet_Icc.prod MeasurableSet.univ)
    refine hae.lintegral_prod_right'.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Measure.volume_eq_prod]
    have hr_c : Continuous (rho (s.u t)) := ((sol_contDiff_space s ht).continuous.norm).pow 2
    have hmeas : AEMeasurable (fun p : R3 × R3 =>
        ENNReal.ofReal (negBilapA ε (p.1 - p.2) * rho (s.u t) p.1 * rho (s.u t) p.2)) volume :=
      (ENNReal.continuous_ofReal.comp ((hnb_c.mul (hr_c.comp continuous_fst)).mul
        (hr_c.comp continuous_snd))).aemeasurable
    rw [lintegral_prod _ hmeas]
    refine lintegral_congr fun x => ?_
    dsimp only [H]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y => ?_
    rw [← ENNReal.ofReal_mul (show 0 ≤ rho (s.u t) x from sq_nonneg _)]
    congr 1; ring
  -- Step 3: Fatou in x and t using liminf_negBilapA_cube
  have hmul_liminf_le : ∀ (c : ℝ≥0∞) (g : ℕ → ℝ≥0∞), c ≠ ⊤ →
      c * liminf g atTop ≤ liminf (fun n => c * g n) atTop := by
    intro c g hc
    by_cases hc0 : c = 0
    · simp [hc0]
    · by_contra hlt
      push Not at hlt
      have hdiv_lt : liminf (fun n => c * g n) atTop / c < liminf g atTop := by
        rw [ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hc)]
        simpa [mul_comm] using hlt
      obtain ⟨d, hd1, hd2⟩ := exists_between hdiv_lt
      have hev : ∀ᶠ n : ℕ in atTop, d < g n := eventually_lt_of_lt_liminf hd2
      have hle : ∀ᶠ n : ℕ in atTop, c * d ≤ c * g n := hev.mono fun n hn => mul_le_mul' le_rfl hn.le
      have hcd_le : c * d ≤ liminf (fun n => c * g n) atTop := by
        calc c * d = liminf (fun _ : ℕ => c * d) atTop := tendsto_const_nhds.liminf_eq.symm
          _ ≤ liminf (fun n => c * g n) atTop := liminf_le_liminf hle
      have hlt2 : liminf (fun n => c * g n) atTop < c * d := by
        rw [mul_comm, ← ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hc)]
        exact hd1
      exact not_lt.mpr hcd_le hlt2
  have hl4_lint : ∫⁻ t in Icc (-l) l, ∫⁻ x : R3, ENNReal.ofReal ((15 / 16) * ‖s.u t x‖ ^ 4) ≤
      ENNReal.ofReal B := by
    have hpt : ∀ t ∈ Icc (-l) l, ∀ x : R3,
        ENNReal.ofReal ((15 / 16) * ‖s.u t x‖ ^ 4) ≤ liminf (fun n : ℕ => H n t x) atTop := by
      intro t ht x
      have hr_c : Continuous (rho (s.u t)) := ((sol_contDiff_space s ht).continuous.norm).pow 2
      have hcube := liminf_negBilapA_cube hr_c (fun _ => sq_nonneg _) x
      have hmul : ENNReal.ofReal (rho (s.u t) x) * ENNReal.ofReal ((15 / 16) * rho (s.u t) x) =
          ENNReal.ofReal ((15 / 16) * ‖s.u t x‖ ^ 4) := by
        rw [← ENNReal.ofReal_mul (show 0 ≤ rho (s.u t) x from sq_nonneg _)]; congr 1; dsimp only [rho]; ring
      rw [← hmul]
      calc ENNReal.ofReal (rho (s.u t) x) * ENNReal.ofReal ((15 / 16) * rho (s.u t) x)
          ≤ ENNReal.ofReal (rho (s.u t) x) *
              liminf (fun n : ℕ => ∫⁻ y : R3,
                ENNReal.ofReal (negBilapA (((n : ℝ) + 1)⁻¹) (x - y) * rho (s.u t) y)) atTop :=
            mul_le_mul' le_rfl hcube
        _ ≤ liminf (fun n : ℕ => H n t x) atTop :=
            hmul_liminf_le _ _ ENNReal.ofReal_ne_top
    have hinner : ∀ t ∈ Icc (-l) l,
        ∫⁻ x : R3, ENNReal.ofReal ((15 / 16) * ‖s.u t x‖ ^ 4) ≤
          liminf (fun n : ℕ => ∫⁻ x : R3, H n t x) atTop := fun t ht => by
      calc ∫⁻ x : R3, ENNReal.ofReal ((15 / 16) * ‖s.u t x‖ ^ 4)
          ≤ ∫⁻ x : R3, liminf (fun n : ℕ => H n t x) atTop := lintegral_mono (hpt t ht)
        _ ≤ liminf (fun n : ℕ => ∫⁻ x : R3, H n t x) atTop :=
            lintegral_liminf_le' fun n => hH_meas_x n t ht
    calc ∫⁻ t in Icc (-l) l, ∫⁻ x : R3, ENNReal.ofReal ((15 / 16) * ‖s.u t x‖ ^ 4)
        ≤ ∫⁻ t in Icc (-l) l, liminf (fun n : ℕ => ∫⁻ x : R3, H n t x) atTop :=
          setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall hinner)
      _ ≤ liminf (fun n : ℕ => ∫⁻ t in Icc (-l) l, ∫⁻ x : R3, H n t x) atTop :=
          lintegral_liminf_le' hH_meas_t
      _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal B) atTop :=
          liminf_le_liminf (Eventually.of_forall hstep1)
      _ = ENNReal.ofReal B := tendsto_const_nhds.liminf_eq
  -- Step 4: Convert lintegral back to Bochner integral and simplify constant 64√2/15 ≤ 7
  have hu4_int : ∀ t ∈ Icc (-l) l, Integrable (fun x : R3 => ‖s.u t x‖ ^ 4) volume := fun t ht => by
    obtain ⟨f, hf⟩ := s.schwartz t ht
    rw [hf]
    obtain ⟨C, hC⟩ := f.decay' 0 0
    have h1 : Integrable (fun x : R3 => ‖f x‖) volume := f.integrable.norm
    refine (h1.const_mul (C ^ 3)).mono' (h1.aestronglyMeasurable.pow 4) (Eventually.of_forall fun x => ?_)
    have hfx : ‖f x‖ ≤ C := by change ‖f.toFun x‖ ≤ C; simpa using hC x
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
    calc ‖f x‖ ^ 4 = ‖f x‖ ^ 3 * ‖f x‖ := by ring
      _ ≤ C ^ 3 * ‖f x‖ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hfx 3) (norm_nonneg _)
  have houter_lint : ∫⁻ t in Icc (-l) l, ENNReal.ofReal (∫ x : R3, ‖s.u t x‖ ^ 4) ≤
      ENNReal.ofReal ((16 / 15) * B) := by
    have hpull : ENNReal.ofReal (15 / 16) *
        ∫⁻ t in Icc (-l) l, ENNReal.ofReal (∫ x : R3, ‖s.u t x‖ ^ 4) ≤ ENNReal.ofReal B := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine le_trans ?_ hl4_lint
      refine setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun t ht => ?_)
      rw [ofReal_integral_eq_lintegral_ofReal (hu4_int t ht) (Eventually.of_forall fun _ => by positivity),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine le_of_eq (lintegral_congr fun x => ?_)
      rw [← ENNReal.ofReal_mul (by norm_num)]
    have hmul := mul_le_mul' (le_refl (ENNReal.ofReal (16 / 15))) hpull
    have hinv : ENNReal.ofReal (16 / 15) * ENNReal.ofReal (15 / 16) = 1 := by
      rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
    rw [← mul_assoc, hinv, one_mul, ← ENNReal.ofReal_mul (by norm_num)] at hmul
    exact hmul
  have hmeas_t : AEMeasurable (fun t : ℝ => ∫ x : R3, ‖s.u t x‖ ^ 4)
      (volume.restrict (Icc (-l) l)) := by
    have hc : ContinuousOn (fun q : ℝ × R3 => ENNReal.ofReal (‖s.u q.1 q.2‖ ^ 4)) (Icc (-l) l ×ˢ univ) :=
      ENNReal.continuous_ofReal.comp_continuousOn ((s.smooth.continuousOn.norm).pow 4)
    have hae : AEMeasurable (fun q : ℝ × R3 => ENNReal.ofReal (‖s.u q.1 q.2‖ ^ 4))
        ((volume.restrict (Icc (-l) l)).prod volume) := by
      rw [Measure.restrict_prod_eq_prod_univ]
      exact hc.aemeasurable (measurableSet_Icc.prod MeasurableSet.univ)
    refine hae.lintegral_prod_right'.ennreal_toReal.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [← ofReal_integral_eq_lintegral_ofReal (hu4_int t ht) (Eventually.of_forall fun _ => by positivity),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => by positivity)]
  have hboch_eq : ∫ t in Icc (-l) l, ∫ x : R3, ‖s.u t x‖ ^ 4 =
      (∫⁻ t in Icc (-l) l, ENNReal.ofReal (∫ x : R3, ‖s.u t x‖ ^ 4)).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ => integral_nonneg fun _ => by positivity)
      hmeas_t.aestronglyMeasurable
  rw [hboch_eq]
  calc (∫⁻ t in Icc (-l) l, ENNReal.ofReal (∫ x : R3, ‖s.u t x‖ ^ 4)).toReal
      ≤ (ENNReal.ofReal ((16 / 15) * B)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top houter_lint
    _ = (16 / 15) * B := ENNReal.toReal_ofReal (by positivity)
    _ ≤ 7 * M0 ^ (3 / 2 : ℝ) * E ^ (1 / 2 : ℝ) := by
        dsimp only [B]
        have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by
          have h1 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          nlinarith [Real.sqrt_nonneg 2]
        have hnn : 0 ≤ M0 ^ (3 / 2 : ℝ) * E ^ (1 / 2 : ℝ) := by positivity
        nlinarith

end OMA.IM3D

theorem sub_H2 : OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H3_R1.H2 :=
  ⟨7, by norm_num, fun _ hl s _ hE => OMA.IM3D.interaction_morawetz_main hl s hE⟩

theorem OMA.solution : OMA.R_NLSCritical_NLS_apriori_R1_H2_R1.H3 :=
  OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H3_R1.main sub_H1 sub_H2
