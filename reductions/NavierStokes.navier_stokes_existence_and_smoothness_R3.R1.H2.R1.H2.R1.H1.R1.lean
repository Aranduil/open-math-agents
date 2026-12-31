-- Reduction of NavierStokes.navier_stokes_existence_and_smoothness_R3.R1.H2.R1.H2.R1.H1:
-- (1) Complete unconditional zero-data closure (u_0 = 0 -> v = 0 identically on R^3 x [0, T),
--     without any pressure decay assumption, via H^3 -> L^infty, Cube-Poincare, Helmholtz projection,
--     and time-integrated L^2 energy cascade);
-- (2) Spatial translation placing a nonzero velocity vector at the origin (u_0(0) != 0);
-- (3) O(3) Householder reflection aligning u_0(0) with the positive e_0 axis;
-- (4) Exact parabolic scaling lambda = sqrt(T) normalizing the horizon to T = 1 while
--     preserving the critical L^3(R^3) norm identically;
-- (5) Unconditional L^3 closure on the initial half [0, 1/2] via L^2 cap H^3(R^3) -> L^3(R^3) interpolation;
-- (6) Clean split of the remaining nonzero normalized late-time [1/2, 1) a priori L^3 core by
--     ||u_0||_{L^2} <= 1 vs 1 < ||u_0||_{L^2}.
--
-- Author: Xavier Butler (with AI research assistance).

import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H2_R1
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H2_R1_H1_R1

open NavierStokes Set Filter Topology MeasureTheory Metric InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian RealInnerProductSpace ENNReal

section CoordBridge

private def toR3 (a b c : ℝ) : ℝ³ := WithLp.toLp 2 ![a, b, c]

private def toR3Prod (q : ℝ × ℝ × ℝ) : ℝ³ := toR3 q.1 q.2.1 q.2.2

private def fromR3Prod (x : ℝ³) : ℝ × ℝ × ℝ := (x 0, x 1, x 2)

private lemma toR3_apply_0 (a b c : ℝ) : toR3 a b c 0 = a := rfl
private lemma toR3_apply_1 (a b c : ℝ) : toR3 a b c 1 = b := rfl
private lemma toR3_apply_2 (a b c : ℝ) : toR3 a b c 2 = c := rfl

private lemma toR3Prod_fromR3Prod (x : ℝ³) : toR3Prod (fromR3Prod x) = x := by
  ext i
  fin_cases i <;> rfl

private lemma fromR3Prod_toR3Prod (q : ℝ × ℝ × ℝ) : fromR3Prod (toR3Prod q) = q := by
  rcases q with ⟨a, b, c⟩
  rfl

private lemma continuous_toR3Prod : Continuous toR3Prod := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact continuous_snd.comp continuous_snd

private lemma continuous_toR3 {X : Type*} [TopologicalSpace X] {f g h : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun x : X => toR3 (f x) (g x) (h x)) :=
  continuous_toR3Prod.comp (hf.prodMk (hg.prodMk hh))

private def equivR3 : (ℝ × ℝ × ℝ) ≃ᵐ ℝ³ :=
  { toFun := toR3Prod
    invFun := fromR3Prod
    left_inv := fromR3Prod_toR3Prod
    right_inv := toR3Prod_fromR3Prod
    measurable_toFun := continuous_toR3Prod.measurable
    measurable_invFun := by
      have h0 : Continuous fun x : ℝ³ => x 0 := (EuclideanSpace.proj (0 : Fin 3)).continuous
      have h1 : Continuous fun x : ℝ³ => x 1 := (EuclideanSpace.proj (1 : Fin 3)).continuous
      have h2 : Continuous fun x : ℝ³ => x 2 := (EuclideanSpace.proj (2 : Fin 3)).continuous
      exact (h0.prodMk (h1.prodMk h2)).measurable }

private lemma measurePreserving_equivR3 :
    MeasurePreserving equivR3 (volume.prod (volume.prod volume)) volume := by
  let e1 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
  let e2 : (Fin 2 → ℝ) ≃ᵐ ℝ × (Fin 1 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
  let e3 : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have mp1 : MeasurePreserving e1 volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have mp2 : MeasurePreserving e2 volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
  have mp3 : MeasurePreserving e3 volume volume :=
    volume_preserving_funUnique (Fin 1) ℝ
  have mp23 : MeasurePreserving (e2.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e3))
      volume (volume.prod volume) :=
    (MeasurePreserving.id volume |>.prod mp3).comp mp2
  have mp123 : MeasurePreserving
      (e1.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (e2.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e3))))
      volume (volume.prod (volume.prod volume)) :=
    (MeasurePreserving.id volume |>.prod mp23).comp mp1
  have mp_all := (PiLp.volume_preserving_toLp (Fin 3)).comp mp123.symm
  have heq : (equivR3 : ℝ × ℝ × ℝ → ℝ³) =
      (@WithLp.toLp 2 (Fin 3 → ℝ)) ∘
        (e1.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
          (e2.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e3)))).symm := by
    funext ⟨a, b, c⟩
    ext i
    fin_cases i <;> rfl
  rwa [← heq] at mp_all

private lemma integral_eq_triple {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ³ → E) (hf : Integrable f volume) :
    (∫ x : ℝ³, f x) = ∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ, f (toR3 a b c) := by
  have h1 : (∫ x : ℝ³, f x) = ∫ q : ℝ × ℝ × ℝ, f (toR3Prod q) ∂(volume.prod (volume.prod volume)) :=
    (measurePreserving_equivR3.integral_comp equivR3.measurableEmbedding f).symm
  have hf' : Integrable (fun q : ℝ × ℝ × ℝ => f (toR3Prod q)) (volume.prod (volume.prod volume)) :=
    (measurePreserving_equivR3.integrable_comp_emb equivR3.measurableEmbedding).mpr hf
  rw [h1, integral_prod _ hf']
  apply integral_congr_ae
  filter_upwards [hf'.prod_right_ae] with a ha
  exact integral_prod _ ha

private def cube3 (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ) : Set ℝ³ :=
  {x : ℝ³ | x 0 ∈ Icc a₀ b₀ ∧ x 1 ∈ Icc a₁ b₁ ∧ x 2 ∈ Icc a₂ b₂}

private lemma measurableSet_cube3 (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ) :
    MeasurableSet (cube3 a₀ b₀ a₁ b₁ a₂ b₂) := by
  have h0 : MeasurableSet {x : ℝ³ | x 0 ∈ Icc a₀ b₀} :=
    measurableSet_Icc.preimage (EuclideanSpace.proj (0 : Fin 3)).continuous.measurable
  have h1 : MeasurableSet {x : ℝ³ | x 1 ∈ Icc a₁ b₁} :=
    measurableSet_Icc.preimage (EuclideanSpace.proj (1 : Fin 3)).continuous.measurable
  have h2 : MeasurableSet {x : ℝ³ | x 2 ∈ Icc a₂ b₂} :=
    measurableSet_Icc.preimage (EuclideanSpace.proj (2 : Fin 3)).continuous.measurable
  exact h0.inter (h1.inter h2)

private lemma isCompact_cube3 (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ) :
    IsCompact (cube3 a₀ b₀ a₁ b₁ a₂ b₂) := by
  have himg : cube3 a₀ b₀ a₁ b₁ a₂ b₂ = toR3Prod '' (Icc a₀ b₀ ×ˢ (Icc a₁ b₁ ×ˢ Icc a₂ b₂)) := by
    ext x
    constructor
    · intro hx
      exact ⟨fromR3Prod x, ⟨hx.1, hx.2.1, hx.2.2⟩, toR3Prod_fromR3Prod x⟩
    · rintro ⟨⟨u, v, w⟩, ⟨hu, hv, hw⟩, rfl⟩
      exact ⟨hu, hv, hw⟩
  rw [himg]
  exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image continuous_toR3Prod

private lemma integral_cube3_eq_triple {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ} (h0 : a₀ ≤ b₀) (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂)
    (f : ℝ³ → E) (hf : ContinuousOn f (cube3 a₀ b₀ a₁ b₁ a₂ b₂)) :
    (∫ x in cube3 a₀ b₀ a₁ b₁ a₂ b₂, f x) =
      ∫ a in a₀..b₀, ∫ b in a₁..b₁, ∫ c in a₂..b₂, f (toR3 a b c) := by
  have hint : Integrable ((cube3 a₀ b₀ a₁ b₁ a₂ b₂).indicator f) volume :=
    (integrable_indicator_iff (measurableSet_cube3 a₀ b₀ a₁ b₁ a₂ b₂)).mpr
      (hf.integrableOn_compact (isCompact_cube3 a₀ b₀ a₁ b₁ a₂ b₂))
  rw [← integral_indicator (measurableSet_cube3 a₀ b₀ a₁ b₁ a₂ b₂),
    integral_eq_triple _ hint]
  have hrew : ∀ a b c : ℝ,
      (cube3 a₀ b₀ a₁ b₁ a₂ b₂).indicator f (toR3 a b c) =
        (Icc a₀ b₀).indicator (fun a' => (Icc a₁ b₁).indicator (fun b' =>
          (Icc a₂ b₂).indicator (fun c' => f (toR3 a' b' c')) c) b) a := by
    intro a b c
    by_cases ha : a ∈ Icc a₀ b₀
    · by_cases hb : b ∈ Icc a₁ b₁
      · by_cases hc : c ∈ Icc a₂ b₂
        · have hmem : toR3 a b c ∈ cube3 a₀ b₀ a₁ b₁ a₂ b₂ := ⟨ha, hb, hc⟩
          simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem ha,
            Set.indicator_of_mem hb, Set.indicator_of_mem hc]
        · have hmem : toR3 a b c ∉ cube3 a₀ b₀ a₁ b₁ a₂ b₂ := fun h => hc h.2.2
          simp only [Set.indicator_of_notMem hmem, Set.indicator_of_mem ha,
            Set.indicator_of_mem hb, Set.indicator_of_notMem hc]
      · have hmem : toR3 a b c ∉ cube3 a₀ b₀ a₁ b₁ a₂ b₂ := fun h => hb h.2.1
        simp only [Set.indicator_of_notMem hmem, Set.indicator_of_mem ha, Set.indicator_of_notMem hb]
    · have hmem : toR3 a b c ∉ cube3 a₀ b₀ a₁ b₁ a₂ b₂ := fun h => ha h.1
      simp only [Set.indicator_of_notMem hmem, Set.indicator_of_notMem ha]
  simp_rw [hrew]
  have h1 : (fun a : ℝ => ∫ b : ℝ, ∫ c : ℝ,
      (Icc a₀ b₀).indicator (fun a' => (Icc a₁ b₁).indicator (fun b' =>
        (Icc a₂ b₂).indicator (fun c' => f (toR3 a' b' c')) c) b) a) =
      (Icc a₀ b₀).indicator (fun a => ∫ b in a₁..b₁, ∫ c in a₂..b₂, f (toR3 a b c)) := by
    funext a
    by_cases ha : a ∈ Icc a₀ b₀
    · simp only [Set.indicator_of_mem ha]
      have h2' : (fun b : ℝ => ∫ c : ℝ,
          (Icc a₁ b₁).indicator (fun b' =>
            (Icc a₂ b₂).indicator (fun c' => f (toR3 a b' c')) c) b) =
          (Icc a₁ b₁).indicator (fun b => ∫ c in a₂..b₂, f (toR3 a b c)) := by
        funext b
        by_cases hb : b ∈ Icc a₁ b₁
        · simp only [Set.indicator_of_mem hb, integral_indicator measurableSet_Icc,
            integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h2]
        · simp [Set.indicator_of_notMem hb]
      rw [h2', integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le h1]
    · simp [Set.indicator_of_notMem ha]
  rw [h1, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h0]

private lemma intervalIntegral_swap {a₁ b₁ a₂ b₂ : ℝ} (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂)
    {f : ℝ → ℝ → ℝ} (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    (∫ x in a₁..b₁, ∫ y in a₂..b₂, f x y) = ∫ y in a₂..b₂, ∫ x in a₁..b₁, f x y := by
  rw [intervalIntegral.integral_of_le h1, intervalIntegral.integral_of_le h2]
  simp_rw [intervalIntegral.integral_of_le h2, intervalIntegral.integral_of_le h1]
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict (Ioc a₁ b₁)).prod (volume.restrict (Ioc a₂ b₂))) := by
    rw [Measure.prod_restrict]
    exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact integral_integral_swap hint

private noncomputable def stdBasisR3 : OrthonormalBasis (Fin 3) ℝ ℝ³ :=
  EuclideanSpace.basisFun (Fin 3) ℝ

private noncomputable def eVec (i : Fin 3) : ℝ³ := stdBasisR3 i

private lemma eVec_eq_single (i : Fin 3) : eVec i = EuclideanSpace.single i 1 := by
  simp [eVec, stdBasisR3]

private lemma norm_eVec (i : Fin 3) : ‖eVec i‖ = 1 :=
  stdBasisR3.orthonormal.1 i

private lemma vec_eq_sum_eVec (v : ℝ³) : v = ∑ i : Fin 3, v i • eVec i := by
  have h := (stdBasisR3.sum_repr' v).symm
  convert h using 2 with i
  simp only [eVec, stdBasisR3, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
    one_mul, starRingEnd_apply, star_trivial]

private noncomputable def partialDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 3) (f : ℝ³ → E) (x : ℝ³) : E :=
  fderiv ℝ f x (eVec i)

private lemma norm_partialDeriv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 3) (f : ℝ³ → E) (x : ℝ³) :
    ‖partialDeriv i f x‖ ≤ ‖fderiv ℝ f x‖ := by
  have h := (fderiv ℝ f x).le_opNorm (eVec i)
  rwa [norm_eVec, mul_one] at h

private lemma norm_fderiv_eq_iteratedFDeriv_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ³ → E) (x : ℝ³) :
    ‖fderiv ℝ f x‖ = ‖iteratedFDeriv ℝ 1 f x‖ :=
  (norm_iteratedFDeriv_one (f := f) (x := x)).symm

private lemma contDiff_fderiv_infty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ³ → E} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fderiv ℝ f) :=
  hf.fderiv_right (m := ∞) (by simp)

private lemma contDiff_iteratedFDeriv_infty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ³ → E} (hf : ContDiff ℝ ∞ f) (k : ℕ) : ContDiff ℝ ∞ (iteratedFDeriv ℝ k f) :=
  hf.iteratedFDeriv_right (i := k) (m := ∞) (by
    change ((⊤ : ℕ∞) : WithTop ℕ∞) + ((k : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    rw [← WithTop.coe_add, WithTop.coe_le_coe]
    exact le_top)

private lemma norm_partialDeriv2_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i j : Fin 3) {f : ℝ³ → E} (hf : ContDiff ℝ ∞ f) (x : ℝ³) :
    ‖partialDeriv i (partialDeriv j f) x‖ ≤ ‖iteratedFDeriv ℝ 2 f x‖ := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (contDiff_fderiv_infty hf).differentiable (by simp) x
  have hclm : partialDeriv i (partialDeriv j f) x =
      iteratedFDeriv ℝ 2 f x ![eVec i, eVec j] := by
    rw [iteratedFDeriv_two_apply]
    unfold partialDeriv
    have h1 := fderiv_clm_apply hdiff (differentiableAt_const (eVec j))
    have h2 : fderiv ℝ (fun y : ℝ³ => (fderiv ℝ f y) (eVec j)) x (eVec i) =
        ((fderiv ℝ (fderiv ℝ f) x) (eVec i)) (eVec j) := by
      rw [h1]
      simp
    exact h2
  rw [hclm]
  have h := (iteratedFDeriv ℝ 2 f x).le_opNorm ![eVec i, eVec j]
  have hprod : (∏ k : Fin 2, ‖(![eVec i, eVec j] : Fin 2 → ℝ³) k‖) = 1 := by
    rw [Fin.prod_univ_two]
    simp [norm_eVec]
  rwa [hprod, mul_one] at h

private lemma norm_partialDeriv3_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i j k : Fin 3) {f : ℝ³ → E} (hf : ContDiff ℝ ∞ f) (x : ℝ³) :
    ‖partialDeriv i (partialDeriv j (partialDeriv k f)) x‖ ≤ ‖iteratedFDeriv ℝ 3 f x‖ := by
  have heq_jk : partialDeriv j (partialDeriv k f) =
      fun y : ℝ³ => iteratedFDeriv ℝ 2 f y ![eVec j, eVec k] := by
    funext y
    rw [iteratedFDeriv_two_apply]
    unfold partialDeriv
    have hdiff : DifferentiableAt ℝ (fderiv ℝ f) y :=
      (contDiff_fderiv_infty hf).differentiable (by simp) y
    have hclm := fderiv_clm_apply hdiff (differentiableAt_const (eVec k))
    rw [hclm]
    simp
  have h3_eq : partialDeriv i (partialDeriv j (partialDeriv k f)) x =
      iteratedFDeriv ℝ 3 f x ![eVec i, eVec j, eVec k] := by
    rw [heq_jk]
    unfold partialDeriv
    have hcd2 : ContDiff ℝ ∞ (iteratedFDeriv ℝ 2 f) := contDiff_iteratedFDeriv_infty hf 2
    have hdiff2 : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 f) x := hcd2.differentiable (by simp) x
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℝ³) E ![eVec j, eVec k]
    have hcomp : fderiv ℝ (fun y : ℝ³ => ev (iteratedFDeriv ℝ 2 f y)) x (eVec i) =
        ev (fderiv ℝ (iteratedFDeriv ℝ 2 f) x (eVec i)) := by
      have hfd := ev.hasFDerivAt.comp x hdiff2.hasFDerivAt
      change fderiv ℝ (⇑ev ∘ iteratedFDeriv ℝ 2 f) x (eVec i) = _
      rw [hfd.fderiv]
      rfl
    change fderiv ℝ (fun y : ℝ³ => ev (iteratedFDeriv ℝ 2 f y)) x (eVec i) = _
    rw [hcomp, iteratedFDeriv_succ_apply_left]
    rfl
  rw [h3_eq]
  have h := (iteratedFDeriv ℝ 3 f x).le_opNorm ![eVec i, eVec j, eVec k]
  have hprod : (∏ m : Fin 3, ‖(![eVec i, eVec j, eVec k] : Fin 3 → ℝ³) m‖) = 1 := by
    rw [Fin.prod_univ_three]
    simp [norm_eVec]
  rwa [hprod, mul_one] at h

private lemma divergence_eq_sum_partialDeriv (w : ℝ³ → ℝ³) (x : ℝ³) :
    ∇⬝ w x = ∑ i : Fin 3, partialDeriv i w x i := by
  unfold divergence partialDeriv
  rw [LinearMap.trace_eq_matrix_trace ℝ stdBasisR3.toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply, eVec]
  apply Finset.sum_congr rfl
  intro i _
  simp [stdBasisR3, EuclideanSpace.basisFun_repr]

private lemma laplacian_eq_sum_partialDeriv2 {v : ℝ³ → ℝ³} (hv : ContDiff ℝ ∞ v) (x : ℝ³) :
    Δ v x = ∑ i : Fin 3, partialDeriv i (partialDeriv i v) x := by
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis v stdBasisR3) x]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_two_apply]
  unfold partialDeriv
  have hdiff : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (contDiff_fderiv_infty hv).differentiable (by simp) x
  rw [fderiv_clm_apply hdiff (differentiableAt_const (eVec i))]
  simp [eVec]

private lemma gradient_coord_eq_partialDeriv (P : ℝ³ → ℝ) (x : ℝ³) (i : Fin 3) :
    gradient P x i = partialDeriv i P x := by
  have h1 : gradient P x i = ⟪gradient P x, eVec i⟫_ℝ := by
    rw [eVec_eq_single, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]
  rw [h1, gradient, toDual_symm_apply]
  rfl

private lemma norm_sq_gradient_eq_sum_partialDeriv (P : ℝ³ → ℝ) (x : ℝ³) :
    ‖gradient P x‖ ^ 2 = ∑ i : Fin 3, (partialDeriv i P x) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.norm_eq_abs, sq_abs, gradient_coord_eq_partialDeriv]

private lemma inner_gradient_eq_sum_partialDeriv (w : ℝ³ → ℝ³) (P : ℝ³ → ℝ) (x : ℝ³) :
    ⟪w x, gradient P x⟫_ℝ = ∑ i : Fin 3, w x i * partialDeriv i P x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  simp only [star_trivial, gradient_coord_eq_partialDeriv, mul_comm]

private lemma fderiv_apply_eq_sum_partialDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ³ → E) (w : ℝ³) (x : ℝ³) :
    fderiv ℝ f x w = ∑ i : Fin 3, w i • partialDeriv i f x := by
  conv_lhs => rw [vec_eq_sum_eVec w]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  rfl

private lemma hasDerivAt_toR3_0 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ³ → E} (hf : Differentiable ℝ f) (a b c : ℝ) :
    HasDerivAt (fun t : ℝ => f (toR3 t b c)) (partialDeriv 0 f (toR3 a b c)) a := by
  have hline : HasDerivAt (fun t : ℝ => toR3 t b c) (eVec 0) a := by
    have heq : (fun t : ℝ => toR3 t b c) = fun t : ℝ => toR3 0 b c + t • eVec 0 := by
      funext t
      ext i
      fin_cases i <;> simp [toR3, eVec_eq_single]
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => t • eVec 0) ((1 : ℝ) • eVec 0) a :=
      (hasDerivAt_id a).smul_const (eVec 0)
    simpa [one_smul] using h1.const_add (toR3 0 b c)
  exact (hf (toR3 a b c)).hasFDerivAt.comp_hasDerivAt a hline

private lemma hasDerivAt_toR3_1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ³ → E} (hf : Differentiable ℝ f) (a b c : ℝ) :
    HasDerivAt (fun t : ℝ => f (toR3 a t c)) (partialDeriv 1 f (toR3 a b c)) b := by
  have hline : HasDerivAt (fun t : ℝ => toR3 a t c) (eVec 1) b := by
    have heq : (fun t : ℝ => toR3 a t c) = fun t : ℝ => toR3 a 0 c + t • eVec 1 := by
      funext t
      ext i
      fin_cases i <;> simp [toR3, eVec_eq_single]
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => t • eVec 1) ((1 : ℝ) • eVec 1) b :=
      (hasDerivAt_id b).smul_const (eVec 1)
    simpa [one_smul] using h1.const_add (toR3 a 0 c)
  exact (hf (toR3 a b c)).hasFDerivAt.comp_hasDerivAt b hline

private lemma hasDerivAt_toR3_2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ³ → E} (hf : Differentiable ℝ f) (a b c : ℝ) :
    HasDerivAt (fun t : ℝ => f (toR3 a b t)) (partialDeriv 2 f (toR3 a b c)) c := by
  have hline : HasDerivAt (fun t : ℝ => toR3 a b t) (eVec 2) c := by
    have heq : (fun t : ℝ => toR3 a b t) = fun t : ℝ => toR3 a b 0 + t • eVec 2 := by
      funext t
      ext i
      fin_cases i <;> simp [toR3, eVec_eq_single]
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => t • eVec 2) ((1 : ℝ) • eVec 2) c :=
      (hasDerivAt_id c).smul_const (eVec 2)
    simpa [one_smul] using h1.const_add (toR3 a b 0)
  exact (hf (toR3 a b c)).hasFDerivAt.comp_hasDerivAt c hline

private lemma integral_partialDeriv_cube_eq_zero {L : ℝ} (hL : 0 < L)
    {h : ℝ³ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hbdry : ∀ x : ℝ³, (|x 0| = L ∨ |x 1| = L ∨ |x 2| = L) → h x = 0) (i : Fin 3) :
    (∫ x in cube3 (-L) L (-L) L (-L) L, partialDeriv i h x) = 0 := by
  have hdiff : Differentiable ℝ h := hh.differentiable (by simp)
  have hcont_p : Continuous (partialDeriv i h) :=
    (hh.continuous_fderiv (by simp)).clm_apply continuous_const
  have hLle : -L ≤ L := by linarith
  rw [integral_cube3_eq_triple hLle hLle hLle _ hcont_p.continuousOn]
  fin_cases i
  · dsimp only
    have hF : Continuous (fun p : ℝ × ℝ => ∫ c in (-L)..L, partialDeriv 0 h (toR3 p.1 p.2 c)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (p : ℝ × ℝ) (c : ℝ) => partialDeriv 0 h (toR3 p.1 p.2 c))
        (hcont_p.comp (continuous_toR3 (continuous_fst.comp continuous_fst)
          (continuous_snd.comp continuous_fst) continuous_snd)) (-L) L
    rw [intervalIntegral_swap hLle hLle hF]
    have hinner : ∀ b : ℝ, (∫ a in (-L)..L, ∫ c in (-L)..L, partialDeriv 0 h (toR3 a b c)) = 0 := by
      intro b
      have hG : Continuous (fun p : ℝ × ℝ => partialDeriv 0 h (toR3 p.1 b p.2)) :=
        hcont_p.comp (continuous_toR3 continuous_fst continuous_const continuous_snd)
      rw [intervalIntegral_swap hLle hLle hG]
      have hinner2 : ∀ c : ℝ, (∫ a in (-L)..L, partialDeriv 0 h (toR3 a b c)) = 0 := by
        intro c
        have hcont_a : Continuous (fun a : ℝ => partialDeriv 0 h (toR3 a b c)) :=
          hcont_p.comp (continuous_toR3 continuous_id continuous_const continuous_const)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun a _ => hasDerivAt_toR3_0 hdiff a b c) (hcont_a.intervalIntegrable _ _)]
        rw [hbdry (toR3 L b c) (Or.inl (by simp [toR3_apply_0, abs_of_pos hL])),
          hbdry (toR3 (-L) b c) (Or.inl (by simp [toR3_apply_0, abs_neg, abs_of_pos hL])), sub_self]
      simp [hinner2]
    simp [hinner]
  · dsimp only
    have hinner : ∀ a : ℝ, (∫ b in (-L)..L, ∫ c in (-L)..L, partialDeriv 1 h (toR3 a b c)) = 0 := by
      intro a
      have hG : Continuous (fun p : ℝ × ℝ => partialDeriv 1 h (toR3 a p.1 p.2)) :=
        hcont_p.comp (continuous_toR3 continuous_const continuous_fst continuous_snd)
      rw [intervalIntegral_swap hLle hLle hG]
      have hinner2 : ∀ c : ℝ, (∫ b in (-L)..L, partialDeriv 1 h (toR3 a b c)) = 0 := by
        intro c
        have hcont_b : Continuous (fun b : ℝ => partialDeriv 1 h (toR3 a b c)) :=
          hcont_p.comp (continuous_toR3 continuous_const continuous_id continuous_const)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun b _ => hasDerivAt_toR3_1 hdiff a b c) (hcont_b.intervalIntegrable _ _)]
        rw [hbdry (toR3 a L c) (Or.inr (Or.inl (by simp [toR3_apply_1, abs_of_pos hL]))),
          hbdry (toR3 a (-L) c) (Or.inr (Or.inl (by simp [toR3_apply_1, abs_neg, abs_of_pos hL]))),
          sub_self]
      simp [hinner2]
    simp [hinner]
  · dsimp only
    have hinner : ∀ a b : ℝ, (∫ c in (-L)..L, partialDeriv 2 h (toR3 a b c)) = 0 := by
      intro a b
      have hcont_c : Continuous (fun c : ℝ => partialDeriv 2 h (toR3 a b c)) :=
        hcont_p.comp (continuous_toR3 continuous_const continuous_const continuous_id)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun c _ => hasDerivAt_toR3_2 hdiff a b c) (hcont_c.intervalIntegrable _ _)]
      rw [hbdry (toR3 a b L) (Or.inr (Or.inr (by simp [toR3_apply_2, abs_of_pos hL]))),
        hbdry (toR3 a b (-L)) (Or.inr (Or.inr (by simp [toR3_apply_2, abs_neg, abs_of_pos hL]))),
        sub_self]
    simp [hinner]

end CoordBridge

section L2SobolevPoincare

private lemma continuous_parametric_int {X : Type*} [TopologicalSpace X]
    {f : X → ℝ → ℝ} (hf : Continuous (fun p : X × ℝ => f p.1 p.2)) (a b : ℝ) :
    Continuous (fun x : X => ∫ t in a..b, f x t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := f) hf a b

private lemma integral_fun_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, (f x + g x) ∂μ) = (∫ x, f x ∂μ) + ∫ x, g x ∂μ :=
  integral_add hf hg

private lemma integral_fun_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, (f x - g x) ∂μ) = (∫ x, f x ∂μ) - ∫ x, g x ∂μ :=
  integral_sub hf hg

private lemma integral_sq_eq_eLpNorm_sq {E : Type*} [NormedAddCommGroup E]
    {f : ℝ³ → E} (hf : Continuous f) {C : ℝ} (hC : 0 ≤ C)
    (hbound : eLpNorm f 2 volume ≤ ENNReal.ofReal C) :
    Integrable (fun x : ℝ³ => ‖f x‖ ^ 2) volume ∧ (∫ x : ℝ³, ‖f x‖ ^ 2) ≤ C ^ 2 := by
  have hmem : MemLp f 2 volume :=
    ⟨hf.aestronglyMeasurable, lt_of_le_of_lt hbound ENNReal.ofReal_lt_top⟩
  have hint : Integrable (fun x : ℝ³ => ‖f x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hmem
  refine ⟨hint, ?_⟩
  have hlin : (∫⁻ x : ℝ³, ENNReal.ofReal (‖f x‖ ^ 2)) ≤ ENNReal.ofReal (C ^ 2) := by
    have h2 : eLpNorm f 2 volume = (∫⁻ x : ℝ³, ‖f x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
      simp
    have hpow : (eLpNorm f 2 volume) ^ (2 : ℝ) ≤ (ENNReal.ofReal C) ^ (2 : ℝ) :=
      ENNReal.rpow_le_rpow hbound (by norm_num : (0 : ℝ) ≤ 2)
    rw [h2, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),
      ENNReal.rpow_one, ENNReal.rpow_two, ← ENNReal.ofReal_pow hC 2] at hpow
    have heq : (fun x : ℝ³ => ‖f x‖ₑ ^ (2 : ℝ)) = fun x : ℝ³ => ENNReal.ofReal (‖f x‖ ^ 2) := by
      funext x
      rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
    rw [heq] at hpow
    exact hpow
  have hlin_eq : ENNReal.ofReal (∫ x : ℝ³, ‖f x‖ ^ 2) = ∫⁻ x : ℝ³, ENNReal.ofReal (‖f x‖ ^ 2) :=
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)
  rw [← hlin_eq] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg C)).mp hlin

private lemma cauchy_schwarz_R3 {f g : ℝ³ → ℝ}
    (hf : Integrable (fun x : ℝ³ => (f x) ^ 2) volume)
    (hg : Integrable (fun x : ℝ³ => (g x) ^ 2) volume)
    (hfg : Integrable (fun x : ℝ³ => f x * g x) volume) :
    (∫ x : ℝ³, f x * g x) ^ 2 ≤ (∫ x : ℝ³, (f x) ^ 2) * (∫ x : ℝ³, (g x) ^ 2) := by
  let A : ℝ := ∫ x : ℝ³, (f x) ^ 2
  let B : ℝ := ∫ x : ℝ³, f x * g x
  let C : ℝ := ∫ x : ℝ³, (g x) ^ 2
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C := by
    intro t
    have hfun : (fun x : ℝ³ => (t * f x + g x) ^ 2) =
        fun x : ℝ³ => (t ^ 2 * (f x) ^ 2 + 2 * t * (f x * g x)) + (g x) ^ 2 := by
      funext x; ring
    have hint1 : Integrable (fun x : ℝ³ => t ^ 2 * (f x) ^ 2) volume := hf.const_mul (t ^ 2)
    have hint2 : Integrable (fun x : ℝ³ => 2 * t * (f x * g x)) volume := hfg.const_mul (2 * t)
    have hint12 : Integrable (fun x : ℝ³ => t ^ 2 * (f x) ^ 2 + 2 * t * (f x * g x)) volume :=
      hint1.add hint2
    have hnonneg : 0 ≤ ∫ x : ℝ³, (t * f x + g x) ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    rw [hfun, integral_fun_add hint12 hg, integral_fun_add hint1 hint2,
      integral_const_mul, integral_const_mul] at hnonneg
    dsimp only [A, B, C]
    linarith
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * B * t + C := by
      intro t
      have := hquad t
      rw [← hA0, zero_mul, zero_add] at this
      exact this
    have hB0 : B = 0 := by
      by_contra hB
      have h2B : 2 * B ≠ 0 := mul_ne_zero (by norm_num) hB
      have := hlin (-(C + 1) / (2 * B))
      have heq : 2 * B * (-(C + 1) / (2 * B)) + C = -1 := by field_simp [h2B]; ring
      linarith
    change B ^ 2 ≤ A * C
    rw [hB0, ← hA0]
    norm_num
  · have := hquad (-B / A)
    have hcalc : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = C - B ^ 2 / A := by
      field_simp [ne_of_gt hApos]; ring
    rw [hcalc, sub_nonneg, div_le_iff₀ hApos] at this
    change B ^ 2 ≤ A * C
    linarith

private lemma integrable_mul_of_sq {f g : ℝ³ → ℝ}
    (hf_m : AEStronglyMeasurable f volume) (hg_m : AEStronglyMeasurable g volume)
    (hf : Integrable (fun x : ℝ³ => (f x) ^ 2) volume)
    (hg : Integrable (fun x : ℝ³ => (g x) ^ 2) volume) :
    Integrable (fun x : ℝ³ => f x * g x) volume := by
  refine Integrable.mono' (hf.add hg) (hf_m.mul hg_m) (Eventually.of_forall fun x => ?_)
  change ‖f x * g x‖ ≤ (f x) ^ 2 + (g x) ^ 2
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)]

private lemma integrable_inner_of_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : ℝ³ → E} (hf_c : Continuous f) (hg_c : Continuous g)
    (hf : Integrable (fun x : ℝ³ => ‖f x‖ ^ 2) volume)
    (hg : Integrable (fun x : ℝ³ => ‖g x‖ ^ 2) volume) :
    Integrable (fun x : ℝ³ => ⟪f x, g x⟫_ℝ) volume := by
  refine Integrable.mono' (hf.add hg) (hf_c.inner hg_c).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  change ‖⟪f x, g x⟫_ℝ‖ ≤ ‖f x‖ ^ 2 + ‖g x‖ ^ 2
  have h1 : ‖⟪f x, g x⟫_ℝ‖ ≤ ‖f x‖ * ‖g x‖ := by
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm (f x) (g x)
  nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]

private lemma abs_integral_inner_le_sqrt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : ℝ³ → E} (hf_c : Continuous f) (hg_c : Continuous g)
    (hf : Integrable (fun x : ℝ³ => ‖f x‖ ^ 2) volume)
    (hg : Integrable (fun x : ℝ³ => ‖g x‖ ^ 2) volume) :
    |∫ x : ℝ³, ⟪f x, g x⟫_ℝ| ≤
      Real.sqrt (∫ x : ℝ³, ‖f x‖ ^ 2) * Real.sqrt (∫ x : ℝ³, ‖g x‖ ^ 2) := by
  have hint_fg : Integrable (fun x : ℝ³ => ‖f x‖ * ‖g x‖) volume :=
    integrable_mul_of_sq hf_c.norm.aestronglyMeasurable hg_c.norm.aestronglyMeasurable hf hg
  have h1 : |∫ x : ℝ³, ⟪f x, g x⟫_ℝ| ≤ ∫ x : ℝ³, ‖f x‖ * ‖g x‖ := by
    calc |∫ x : ℝ³, ⟪f x, g x⟫_ℝ|
        = ‖∫ x : ℝ³, ⟪f x, g x⟫_ℝ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x : ℝ³, ‖⟪f x, g x⟫_ℝ‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x : ℝ³, ‖f x‖ * ‖g x‖ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hint_fg
            (Eventually.of_forall fun x => by
              dsimp only
              rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm (f x) (g x))
  have hcs := cauchy_schwarz_R3 hf hg hint_fg
  have hsq : (∫ x : ℝ³, ‖f x‖ * ‖g x‖) ≤
      Real.sqrt (∫ x : ℝ³, ‖f x‖ ^ 2) * Real.sqrt (∫ x : ℝ³, ‖g x‖ ^ 2) := by
    rw [← Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hcs
  exact h1.trans hsq

private lemma norm_le_interval_add_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {g : ℝ → E} (hg : Differentiable ℝ g) (hd : Continuous (deriv g)) (a : ℝ) :
    ‖g a‖ ≤ (∫ t in a..(a + 1), ‖g t‖) + ∫ t in a..(a + 1), ‖deriv g t‖ := by
  have ha1 : a ≤ a + 1 := by linarith
  have hpt : ∀ t ∈ Icc a (a + 1), ‖g a‖ ≤ ‖g t‖ + ∫ s in a..(a + 1), ‖deriv g s‖ := by
    intro t ht
    have hftc : (∫ s in a..t, deriv g s) = g t - g a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => (hg s).hasDerivAt)
        (hd.intervalIntegrable a t)
    have hsub : g a = g t - ∫ s in a..t, deriv g s := by
      rw [hftc]; abel
    have h1 : ‖g a‖ ≤ ‖g t‖ + ‖∫ s in a..t, deriv g s‖ := by
      rw [hsub]; exact norm_sub_le _ _
    have h2 : ‖∫ s in a..t, deriv g s‖ ≤ ∫ s in a..t, ‖deriv g s‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht.1
    have h3 : (∫ s in a..t, ‖deriv g s‖) ≤ ∫ s in a..(a + 1), ‖deriv g s‖ := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ha1]
      exact setIntegral_mono_set (hd.norm.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
        (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.of_forall (Ioc_subset_Ioc_right ht.2))
    linarith
  have hint_g : IntervalIntegrable (fun t => ‖g t‖) volume a (a + 1) :=
    hg.continuous.norm.intervalIntegrable a (a + 1)
  have hint_c : IntervalIntegrable (fun _ : ℝ => ∫ s in a..(a + 1), ‖deriv g s‖) volume a (a + 1) :=
    intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on ha1 intervalIntegrable_const
    (hint_g.add hint_c) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add hint_g hint_c,
    intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hlen : a + 1 - a = 1 := by ring
  rw [hlen, one_mul, one_mul] at hmono
  exact hmono

private lemma unit_cube_L1_le_L2 {E : Type*} [NormedAddCommGroup E]
    {f : ℝ³ → E} (hf : Continuous f) {C : ℝ} (hC : 0 ≤ C)
    (hbd : eLpNorm f 2 volume ≤ ENNReal.ofReal C) (a b c : ℝ) :
    (∫ z in cube3 a (a + 1) b (b + 1) c (c + 1), ‖f z‖) ≤ C := by
  obtain ⟨hint_sq, hsq_le⟩ := integral_sq_eq_eLpNorm_sq hf hC hbd
  let Q := cube3 a (a + 1) b (b + 1) c (c + 1)
  have hvol1 : (∫ _ in Q, (1 : ℝ)) = 1 := by
    rw [integral_cube3_eq_triple (by linarith) (by linarith) (by linarith) _ continuousOn_const]
    simp
  let A := ∫ z in Q, ‖f z‖
  have hQ_cp : IsCompact Q := isCompact_cube3 a (a + 1) b (b + 1) c (c + 1)
  have hI1 : IntegrableOn (fun z => ‖f z‖) Q volume := hf.norm.continuousOn.integrableOn_compact hQ_cp
  have hI2 : IntegrableOn (fun z => ‖f z‖ ^ 2) Q volume := (hf.norm.pow 2).continuousOn.integrableOn_compact hQ_cp
  have hIc : IntegrableOn (fun _ : ℝ³ => A ^ 2) Q volume := continuousOn_const.integrableOn_compact hQ_cp
  have hI2A : IntegrableOn (fun z => 2 * A * ‖f z‖) Q volume := hI1.const_mul (2 * A)
  have hI2sub : IntegrableOn (fun z => ‖f z‖ ^ 2 - 2 * A * ‖f z‖) Q volume := hI2.sub hI2A
  have hnonneg : 0 ≤ ∫ z in Q, (‖f z‖ - A) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hexp : (fun z : ℝ³ => (‖f z‖ - A) ^ 2) = fun z => (‖f z‖ ^ 2 - 2 * A * ‖f z‖) + A ^ 2 := by
    funext z; ring
  have hconst_int : (∫ _ in Q, A ^ 2) = A ^ 2 := by
    rw [show (∫ _ in Q, A ^ 2) = A ^ 2 * (∫ _ in Q, (1 : ℝ)) by rw [← integral_const_mul]; simp,
      hvol1, mul_one]
  rw [hexp, integral_fun_add hI2sub hIc, integral_fun_sub hI2 hI2A,
    integral_const_mul, hconst_int] at hnonneg
  have hA2_le_Q : A ^ 2 ≤ ∫ z in Q, ‖f z‖ ^ 2 := by dsimp only [A] at hnonneg ⊢; linarith
  have hQ_le_all : (∫ z in Q, ‖f z‖ ^ 2) ≤ ∫ z : ℝ³, ‖f z‖ ^ 2 :=
    setIntegral_le_integral hint_sq (Eventually.of_forall fun _ => sq_nonneg _)
  have hA2_le : A ^ 2 ≤ C ^ 2 := hA2_le_Q.trans (hQ_le_all.trans hsq_le)
  have hA_nonneg : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  nlinarith [sq_nonneg (A - C)]

private lemma sobolev_step_yz {f : ℝ³ → ℝ³} (hf : ContDiff ℝ ∞ f) (t0 b c : ℝ) :
    ‖f (toR3 t0 b c)‖ ≤ ∫ t1 in b..(b + 1), ∫ t2 in c..(c + 1),
      ((‖f (toR3 t0 t1 t2)‖ + ‖partialDeriv 2 f (toR3 t0 t1 t2)‖) +
        (‖partialDeriv 1 f (toR3 t0 t1 t2)‖ + ‖partialDeriv 2 (partialDeriv 1 f) (toR3 t0 t1 t2)‖)) := by
  have hcd_p : ∀ (i : Fin 3) {g : ℝ³ → ℝ³}, ContDiff ℝ ∞ g → ContDiff ℝ ∞ (partialDeriv i g) :=
    fun i g hg => (contDiff_fderiv_infty hg).clm_apply contDiff_const
  have hf1 := hcd_p 1 hf
  have hf2 := hcd_p 2 hf
  have hf21 := hcd_p 2 hf1
  have hstep1 : ‖f (toR3 t0 b c)‖ ≤ (∫ t1 in b..(b + 1), ‖f (toR3 t0 t1 c)‖) +
      ∫ t1 in b..(b + 1), ‖partialDeriv 1 f (toR3 t0 t1 c)‖ := by
    have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
    have hg : Differentiable ℝ (fun t => f (toR3 t0 t c)) := fun t => (hasDerivAt_toR3_1 hdiff t0 t c).differentiableAt
    have hd : deriv (fun t => f (toR3 t0 t c)) = fun t => partialDeriv 1 f (toR3 t0 t c) :=
      funext fun t => (hasDerivAt_toR3_1 hdiff t0 t c).deriv
    have hcd : Continuous (deriv (fun t => f (toR3 t0 t c))) := by
      rw [hd]; exact hf1.continuous.comp (continuous_toR3 continuous_const continuous_id continuous_const)
    simpa [hd] using norm_le_interval_add_deriv hg hcd b
  have hinner : ∀ (g : ℝ³ → ℝ³), ContDiff ℝ ∞ g →
      (∫ t1 in b..(b + 1), ‖g (toR3 t0 t1 c)‖) ≤
        ∫ t1 in b..(b + 1), ∫ t2 in c..(c + 1),
          (‖g (toR3 t0 t1 t2)‖ + ‖partialDeriv 2 g (toR3 t0 t1 t2)‖) := by
    intro g hg
    have hg2 := hcd_p 2 hg
    have hmap2 : Continuous (fun p : ℝ × ℝ => toR3 t0 p.1 p.2) :=
      continuous_toR3 continuous_const continuous_fst continuous_snd
    have hcont : Continuous (fun t1 => ∫ t2 in c..(c + 1), (‖g (toR3 t0 t1 t2)‖ + ‖partialDeriv 2 g (toR3 t0 t1 t2)‖)) :=
      continuous_parametric_int ((hg.continuous.norm.comp hmap2).add (hg2.continuous.norm.comp hmap2)) c (c + 1)
    apply intervalIntegral.integral_mono_on (by linarith)
      (hg.continuous.norm.comp (continuous_toR3 continuous_const continuous_id continuous_const) |>.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)
    intro t1 _
    have hdiff : Differentiable ℝ g := hg.differentiable (by simp)
    have hgt : Differentiable ℝ (fun t => g (toR3 t0 t1 t)) := fun t => (hasDerivAt_toR3_2 hdiff t0 t1 t).differentiableAt
    have hd : deriv (fun t => g (toR3 t0 t1 t)) = fun t => partialDeriv 2 g (toR3 t0 t1 t) :=
      funext fun t => (hasDerivAt_toR3_2 hdiff t0 t1 t).deriv
    have hcd : Continuous (deriv (fun t => g (toR3 t0 t1 t))) := by
      rw [hd]; exact hg2.continuous.comp (continuous_toR3 continuous_const continuous_const continuous_id)
    have s2 := norm_le_interval_add_deriv hgt hcd c
    rw [hd] at s2
    have hI1 : IntervalIntegrable (fun t2 => ‖g (toR3 t0 t1 t2)‖) volume c (c + 1) :=
      (hg.continuous.norm.comp (continuous_toR3 continuous_const continuous_const continuous_id)).intervalIntegrable _ _
    have hI2 : IntervalIntegrable (fun t2 => ‖partialDeriv 2 g (toR3 t0 t1 t2)‖) volume c (c + 1) :=
      (hg2.continuous.norm.comp (continuous_toR3 continuous_const continuous_const continuous_id)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add hI1 hI2] at s2
    exact s2
  have hmap2 : Continuous (fun p : ℝ × ℝ => toR3 t0 p.1 p.2) :=
    continuous_toR3 continuous_const continuous_fst continuous_snd
  have hcA : Continuous (fun t1 => ∫ t2 in c..(c + 1), (‖f (toR3 t0 t1 t2)‖ + ‖partialDeriv 2 f (toR3 t0 t1 t2)‖)) :=
    continuous_parametric_int ((hf.continuous.norm.comp hmap2).add (hf2.continuous.norm.comp hmap2)) c (c + 1)
  have hcB : Continuous (fun t1 => ∫ t2 in c..(c + 1),
      (‖partialDeriv 1 f (toR3 t0 t1 t2)‖ + ‖partialDeriv 2 (partialDeriv 1 f) (toR3 t0 t1 t2)‖)) :=
    continuous_parametric_int ((hf1.continuous.norm.comp hmap2).add (hf21.continuous.norm.comp hmap2)) c (c + 1)
  have hcomb : (∫ t1 in b..(b + 1), ∫ t2 in c..(c + 1), (‖f (toR3 t0 t1 t2)‖ + ‖partialDeriv 2 f (toR3 t0 t1 t2)‖)) +
      (∫ t1 in b..(b + 1), ∫ t2 in c..(c + 1),
        (‖partialDeriv 1 f (toR3 t0 t1 t2)‖ + ‖partialDeriv 2 (partialDeriv 1 f) (toR3 t0 t1 t2)‖)) =
      ∫ t1 in b..(b + 1), ∫ t2 in c..(c + 1),
        ((‖f (toR3 t0 t1 t2)‖ + ‖partialDeriv 2 f (toR3 t0 t1 t2)‖) +
          (‖partialDeriv 1 f (toR3 t0 t1 t2)‖ + ‖partialDeriv 2 (partialDeriv 1 f) (toR3 t0 t1 t2)‖)) := by
    rw [← intervalIntegral.integral_add (hcA.intervalIntegrable _ _) (hcB.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro t1 _
    have hmap1 : Continuous (fun t2 => toR3 t0 t1 t2) :=
      continuous_toR3 continuous_const continuous_const continuous_id
    have hJ1 : IntervalIntegrable (fun t2 => ‖f (toR3 t0 t1 t2)‖ + ‖partialDeriv 2 f (toR3 t0 t1 t2)‖) volume c (c + 1) :=
      ((hf.continuous.norm.comp hmap1).add (hf2.continuous.norm.comp hmap1)).intervalIntegrable _ _
    have hJ2 : IntervalIntegrable (fun t2 => ‖partialDeriv 1 f (toR3 t0 t1 t2)‖ + ‖partialDeriv 2 (partialDeriv 1 f) (toR3 t0 t1 t2)‖) volume c (c + 1) :=
      ((hf1.continuous.norm.comp hmap1).add (hf21.continuous.norm.comp hmap1)).intervalIntegrable _ _
    dsimp only
    rw [← intervalIntegral.integral_add hJ1 hJ2]
  have hA := hinner f hf
  have hB := hinner (partialDeriv 1 f) hf1
  linarith

private lemma sobolev_pointwise {u : ℝ³ → ℝ³} (hu : ContDiff ℝ ∞ u) (z : ℝ³) :
    ((‖u z‖ + ‖partialDeriv 2 u z‖) +
      (‖partialDeriv 1 u z‖ + ‖partialDeriv 2 (partialDeriv 1 u) z‖)) +
    ((‖partialDeriv 0 u z‖ + ‖partialDeriv 2 (partialDeriv 0 u) z‖) +
      (‖partialDeriv 1 (partialDeriv 0 u) z‖ + ‖partialDeriv 2 (partialDeriv 1 (partialDeriv 0 u)) z‖)) ≤
    (((‖iteratedFDeriv ℝ 0 u z‖ + 3 * ‖iteratedFDeriv ℝ 1 u z‖) +
      3 * ‖iteratedFDeriv ℝ 2 u z‖) + ‖iteratedFDeriv ℝ 3 u z‖) := by
  have hm0 : ‖u z‖ = ‖iteratedFDeriv ℝ 0 u z‖ := (norm_iteratedFDeriv_zero (f := u) (x := z)).symm
  have hp0 : ‖partialDeriv 0 u z‖ ≤ ‖iteratedFDeriv ℝ 1 u z‖ := by
    rw [← norm_fderiv_eq_iteratedFDeriv_one]; exact norm_partialDeriv_le 0 u z
  have hp1 : ‖partialDeriv 1 u z‖ ≤ ‖iteratedFDeriv ℝ 1 u z‖ := by
    rw [← norm_fderiv_eq_iteratedFDeriv_one]; exact norm_partialDeriv_le 1 u z
  have hp2 : ‖partialDeriv 2 u z‖ ≤ ‖iteratedFDeriv ℝ 1 u z‖ := by
    rw [← norm_fderiv_eq_iteratedFDeriv_one]; exact norm_partialDeriv_le 2 u z
  have hp21 : ‖partialDeriv 2 (partialDeriv 1 u) z‖ ≤ ‖iteratedFDeriv ℝ 2 u z‖ :=
    norm_partialDeriv2_le 2 1 hu z
  have hp20 : ‖partialDeriv 2 (partialDeriv 0 u) z‖ ≤ ‖iteratedFDeriv ℝ 2 u z‖ :=
    norm_partialDeriv2_le 2 0 hu z
  have hp10 : ‖partialDeriv 1 (partialDeriv 0 u) z‖ ≤ ‖iteratedFDeriv ℝ 2 u z‖ :=
    norm_partialDeriv2_le 1 0 hu z
  have hp210 : ‖partialDeriv 2 (partialDeriv 1 (partialDeriv 0 u)) z‖ ≤ ‖iteratedFDeriv ℝ 3 u z‖ :=
    norm_partialDeriv3_le 2 1 0 hu z
  linarith

private lemma double_int_add_le {A B C : ℝ → ℝ → ℝ} {b c : ℝ} (hb : b ≤ b + 1) (hc : c ≤ c + 1)
    (hA : Continuous (fun p : ℝ × ℝ => A p.1 p.2))
    (hB : Continuous (fun p : ℝ × ℝ => B p.1 p.2))
    (hC : Continuous (fun p : ℝ × ℝ => C p.1 p.2))
    (hle : ∀ t1 t2 : ℝ, A t1 t2 + B t1 t2 ≤ C t1 t2) :
    (∫ t1 in b..(b + 1), ∫ t2 in c..(c + 1), A t1 t2) +
    (∫ t1 in b..(b + 1), ∫ t2 in c..(c + 1), B t1 t2) ≤
    ∫ t1 in b..(b + 1), ∫ t2 in c..(c + 1), C t1 t2 := by
  have hIA : Continuous (fun t1 => ∫ t2 in c..(c + 1), A t1 t2) := continuous_parametric_int hA c (c + 1)
  have hIB : Continuous (fun t1 => ∫ t2 in c..(c + 1), B t1 t2) := continuous_parametric_int hB c (c + 1)
  have hIC : Continuous (fun t1 => ∫ t2 in c..(c + 1), C t1 t2) := continuous_parametric_int hC c (c + 1)
  rw [← intervalIntegral.integral_add (hIA.intervalIntegrable b (b + 1)) (hIB.intervalIntegrable b (b + 1))]
  apply intervalIntegral.integral_mono_on hb ((hIA.add hIB).intervalIntegrable b (b + 1))
    (hIC.intervalIntegrable b (b + 1))
  intro t1 _
  have hK1 : Continuous (fun t2 => A t1 t2) := hA.comp (continuous_const.prodMk continuous_id)
  have hK2 : Continuous (fun t2 => B t1 t2) := hB.comp (continuous_const.prodMk continuous_id)
  have hKC : Continuous (fun t2 => C t1 t2) := hC.comp (continuous_const.prodMk continuous_id)
  simp only [Pi.add_apply]
  rw [← intervalIntegral.integral_add (hK1.intervalIntegrable c (c + 1)) (hK2.intervalIntegrable c (c + 1))]
  exact intervalIntegral.integral_mono_on hc
    ((hK1.add hK2).intervalIntegrable c (c + 1))
    (hKC.intervalIntegrable c (c + 1)) (fun t2 _ => hle t1 t2)

private lemma sobolev_step_t0 {u : ℝ³ → ℝ³} (hu : ContDiff ℝ ∞ u) (t0 b c : ℝ) :
    ‖u (toR3 t0 b c)‖ + ‖partialDeriv 0 u (toR3 t0 b c)‖ ≤
      ∫ t1 in b..(b + 1), ∫ t2 in c..(c + 1),
        (((‖iteratedFDeriv ℝ 0 u (toR3 t0 t1 t2)‖ + 3 * ‖iteratedFDeriv ℝ 1 u (toR3 t0 t1 t2)‖) +
          3 * ‖iteratedFDeriv ℝ 2 u (toR3 t0 t1 t2)‖) + ‖iteratedFDeriv ℝ 3 u (toR3 t0 t1 t2)‖) := by
  have hu0 : ContDiff ℝ ∞ (partialDeriv 0 u) := (contDiff_fderiv_infty hu).clm_apply contDiff_const
  have hmap2 : Continuous (fun p : ℝ × ℝ => toR3 t0 p.1 p.2) :=
    continuous_toR3 continuous_const continuous_fst continuous_snd
  have hc1 : ContDiff ℝ ∞ (partialDeriv 1 u) := (contDiff_fderiv_infty hu).clm_apply contDiff_const
  have hc2 : ContDiff ℝ ∞ (partialDeriv 2 u) := (contDiff_fderiv_infty hu).clm_apply contDiff_const
  have hc21 : ContDiff ℝ ∞ (partialDeriv 2 (partialDeriv 1 u)) := (contDiff_fderiv_infty hc1).clm_apply contDiff_const
  have hc10 : ContDiff ℝ ∞ (partialDeriv 1 (partialDeriv 0 u)) := (contDiff_fderiv_infty hu0).clm_apply contDiff_const
  have hc20 : ContDiff ℝ ∞ (partialDeriv 2 (partialDeriv 0 u)) := (contDiff_fderiv_infty hu0).clm_apply contDiff_const
  have hc210 : ContDiff ℝ ∞ (partialDeriv 2 (partialDeriv 1 (partialDeriv 0 u))) := (contDiff_fderiv_infty hc10).clm_apply contDiff_const
  have hFA : Continuous (fun p : ℝ × ℝ =>
      (‖u (toR3 t0 p.1 p.2)‖ + ‖partialDeriv 2 u (toR3 t0 p.1 p.2)‖) +
        (‖partialDeriv 1 u (toR3 t0 p.1 p.2)‖ + ‖partialDeriv 2 (partialDeriv 1 u) (toR3 t0 p.1 p.2)‖)) :=
    ((hu.continuous.norm.comp hmap2).add (hc2.continuous.norm.comp hmap2)).add
      ((hc1.continuous.norm.comp hmap2).add (hc21.continuous.norm.comp hmap2))
  have hFB : Continuous (fun p : ℝ × ℝ =>
      (‖partialDeriv 0 u (toR3 t0 p.1 p.2)‖ + ‖partialDeriv 2 (partialDeriv 0 u) (toR3 t0 p.1 p.2)‖) +
        (‖partialDeriv 1 (partialDeriv 0 u) (toR3 t0 p.1 p.2)‖ +
          ‖partialDeriv 2 (partialDeriv 1 (partialDeriv 0 u)) (toR3 t0 p.1 p.2)‖)) :=
    ((hu0.continuous.norm.comp hmap2).add (hc20.continuous.norm.comp hmap2)).add
      ((hc10.continuous.norm.comp hmap2).add (hc210.continuous.norm.comp hmap2))
  have hG_cont : Continuous (fun z : ℝ³ =>
      ((‖iteratedFDeriv ℝ 0 u z‖ + 3 * ‖iteratedFDeriv ℝ 1 u z‖) +
        3 * ‖iteratedFDeriv ℝ 2 u z‖) + ‖iteratedFDeriv ℝ 3 u z‖) :=
    (((contDiff_iteratedFDeriv_infty hu 0).continuous.norm.add
      (continuous_const.mul (contDiff_iteratedFDeriv_infty hu 1).continuous.norm)).add
      (continuous_const.mul (contDiff_iteratedFDeriv_infty hu 2).continuous.norm)).add
      (contDiff_iteratedFDeriv_infty hu 3).continuous.norm
  exact (add_le_add (sobolev_step_yz hu t0 b c) (sobolev_step_yz hu0 t0 b c)).trans
    (double_int_add_le (by linarith) (by linarith) hFA hFB (hG_cont.comp hmap2)
      (fun t1 t2 => sobolev_pointwise hu (toR3 t0 t1 t2)))

private lemma norm_le_sobolev_H3 {u : ℝ³ → ℝ³} (hu : ContDiff ℝ ∞ u)
    {C0 C1 C2 C3 : ℝ} (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3)
    (h0 : eLpNorm (iteratedFDeriv ℝ 0 u) 2 volume ≤ ENNReal.ofReal C0)
    (h1 : eLpNorm (iteratedFDeriv ℝ 1 u) 2 volume ≤ ENNReal.ofReal C1)
    (h2 : eLpNorm (iteratedFDeriv ℝ 2 u) 2 volume ≤ ENNReal.ofReal C2)
    (h3 : eLpNorm (iteratedFDeriv ℝ 3 u) 2 volume ≤ ENNReal.ofReal C3) (x : ℝ³) :
    ‖u x‖ ≤ C0 + 3 * C1 + 3 * C2 + C3 := by
  let a := x 0
  let b := x 1
  let c := x 2
  have hx_eq : x = toR3 a b c := (toR3Prod_fromR3Prod x).symm
  have hu0 : ContDiff ℝ ∞ (partialDeriv 0 u) := (contDiff_fderiv_infty hu).clm_apply contDiff_const
  let G (z : ℝ³) : ℝ :=
    ((‖iteratedFDeriv ℝ 0 u z‖ + 3 * ‖iteratedFDeriv ℝ 1 u z‖) +
      3 * ‖iteratedFDeriv ℝ 2 u z‖) + ‖iteratedFDeriv ℝ 3 u z‖
  have hG_cont : Continuous G :=
    (((contDiff_iteratedFDeriv_infty hu 0).continuous.norm.add
      (continuous_const.mul (contDiff_iteratedFDeriv_infty hu 1).continuous.norm)).add
      (continuous_const.mul (contDiff_iteratedFDeriv_infty hu 2).continuous.norm)).add
      (contDiff_iteratedFDeriv_infty hu 3).continuous.norm
  have hstep0 : ‖u (toR3 a b c)‖ ≤ (∫ t0 in a..(a + 1), ‖u (toR3 t0 b c)‖) +
      ∫ t0 in a..(a + 1), ‖partialDeriv 0 u (toR3 t0 b c)‖ := by
    have hdiff : Differentiable ℝ u := hu.differentiable (by simp)
    have hg : Differentiable ℝ (fun t => u (toR3 t b c)) := fun t => (hasDerivAt_toR3_0 hdiff t b c).differentiableAt
    have hd : deriv (fun t => u (toR3 t b c)) = fun t => partialDeriv 0 u (toR3 t b c) :=
      funext fun t => (hasDerivAt_toR3_0 hdiff t b c).deriv
    have hcd : Continuous (deriv (fun t => u (toR3 t b c))) := by
      rw [hd]; exact hu0.continuous.comp (continuous_toR3 continuous_id continuous_const continuous_const)
    simpa [hd] using norm_le_interval_add_deriv hg hcd a
  have hu_le_cube : ‖u x‖ ≤ ∫ z in cube3 a (a + 1) b (b + 1) c (c + 1), G z := by
    rw [hx_eq, integral_cube3_eq_triple (by linarith) (by linarith) (by linarith) G hG_cont.continuousOn]
    have hmap3 : Continuous (fun q : (ℝ × ℝ) × ℝ => toR3 q.1.1 q.1.2 q.2) :=
      continuous_toR3 (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst) continuous_snd
    have hIG : Continuous (fun t0 => ∫ t1 in b..(b + 1), ∫ t2 in c..(c + 1), G (toR3 t0 t1 t2)) :=
      continuous_parametric_int (continuous_parametric_int (hG_cont.comp hmap3) c (c + 1)) b (b + 1)
    have hcu : Continuous (fun t0 => ‖u (toR3 t0 b c)‖) :=
      hu.continuous.norm.comp (continuous_toR3 continuous_id continuous_const continuous_const)
    have hcu0 : Continuous (fun t0 => ‖partialDeriv 0 u (toR3 t0 b c)‖) :=
      hu0.continuous.norm.comp (continuous_toR3 continuous_id continuous_const continuous_const)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : a ≤ a + 1)
      ((hcu.add hcu0).intervalIntegrable a (a + 1)) (hIG.intervalIntegrable a (a + 1))
      (fun t0 _ => sobolev_step_t0 hu t0 b c)
    simp only [Pi.add_apply] at hmono
    rw [intervalIntegral.integral_add (hcu.intervalIntegrable (μ := volume) a (a + 1))
      (hcu0.intervalIntegrable (μ := volume) a (a + 1))] at hmono
    linarith
  let Q := cube3 a (a + 1) b (b + 1) c (c + 1)
  have hQ_cp : IsCompact Q := isCompact_cube3 a (a + 1) b (b + 1) c (c + 1)
  have hi0 : IntegrableOn (fun z => ‖iteratedFDeriv ℝ 0 u z‖) Q volume :=
    (contDiff_iteratedFDeriv_infty hu 0).continuous.norm.continuousOn.integrableOn_compact hQ_cp
  have hi1 : IntegrableOn (fun z => 3 * ‖iteratedFDeriv ℝ 1 u z‖) Q volume :=
    ((contDiff_iteratedFDeriv_infty hu 1).continuous.norm.continuousOn.integrableOn_compact hQ_cp).const_mul 3
  have hi2 : IntegrableOn (fun z => 3 * ‖iteratedFDeriv ℝ 2 u z‖) Q volume :=
    ((contDiff_iteratedFDeriv_infty hu 2).continuous.norm.continuousOn.integrableOn_compact hQ_cp).const_mul 3
  have hi3 : IntegrableOn (fun z => ‖iteratedFDeriv ℝ 3 u z‖) Q volume :=
    (contDiff_iteratedFDeriv_infty hu 3).continuous.norm.continuousOn.integrableOn_compact hQ_cp
  have hi01 : IntegrableOn (fun z => ‖iteratedFDeriv ℝ 0 u z‖ + 3 * ‖iteratedFDeriv ℝ 1 u z‖) Q volume :=
    hi0.add hi1
  have hi012 : IntegrableOn (fun z => (‖iteratedFDeriv ℝ 0 u z‖ + 3 * ‖iteratedFDeriv ℝ 1 u z‖) +
      3 * ‖iteratedFDeriv ℝ 2 u z‖) Q volume := hi01.add hi2
  have hG_split : (∫ z in Q, G z) =
      (∫ z in Q, ‖iteratedFDeriv ℝ 0 u z‖) + 3 * (∫ z in Q, ‖iteratedFDeriv ℝ 1 u z‖) +
      3 * (∫ z in Q, ‖iteratedFDeriv ℝ 2 u z‖) + (∫ z in Q, ‖iteratedFDeriv ℝ 3 u z‖) := by
    dsimp only [G]
    rw [integral_fun_add hi012 hi3,
      integral_fun_add hi01 hi2, integral_fun_add hi0 hi1,
      integral_const_mul, integral_const_mul]
  have hb0 := unit_cube_L1_le_L2 (contDiff_iteratedFDeriv_infty hu 0).continuous hC0 h0 a b c
  have hb1 := unit_cube_L1_le_L2 (contDiff_iteratedFDeriv_infty hu 1).continuous hC1 h1 a b c
  have hb2 := unit_cube_L1_le_L2 (contDiff_iteratedFDeriv_infty hu 2).continuous hC2 h2 a b c
  have hb3 := unit_cube_L1_le_L2 (contDiff_iteratedFDeriv_infty hu 3).continuous hC3 h3 a b c
  linarith

private lemma interval_sq_diff_le {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hd : Continuous (deriv g)) {L x y : ℝ} (hL : 0 < L)
    (hx : x ∈ Icc (-L) L) (hy : y ∈ Icc (-L) L) :
    (g x - g y) ^ 2 ≤ (2 * L) * ∫ t in (-L)..L, (deriv g t) ^ 2 := by
  have hLle : -L ≤ L := by linarith
  have hftc : (∫ t in y..x, deriv g t) = g x - g y :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hg t).hasDerivAt)
      (hd.intervalIntegrable y x)
  have hsub_le : ∀ {u v : ℝ}, u ∈ Icc (-L) L → v ∈ Icc (-L) L → u ≤ v →
      (∫ t in u..v, |deriv g t|) ≤ ∫ t in (-L)..L, |deriv g t| := by
    intro u v hu hv huv
    rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le hLle]
    exact setIntegral_mono_set
      (hd.abs.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
      (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall (Ioc_subset_Ioc hu.1 hv.2))
  have habs : |g x - g y| ≤ ∫ t in (-L)..L, |deriv g t| := by
    rw [← hftc]
    rcases le_total y x with hyx | hxy
    · calc |∫ t in y..x, deriv g t|
          = ‖∫ t in y..x, deriv g t‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ t in y..x, ‖deriv g t‖ := intervalIntegral.norm_integral_le_integral_norm hyx
        _ = ∫ t in y..x, |deriv g t| := by simp_rw [Real.norm_eq_abs]
        _ ≤ ∫ t in (-L)..L, |deriv g t| := hsub_le hy hx hyx
    · rw [intervalIntegral.integral_symm x y, abs_neg]
      calc |∫ t in x..y, deriv g t|
          = ‖∫ t in x..y, deriv g t‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ t in x..y, ‖deriv g t‖ := intervalIntegral.norm_integral_le_integral_norm hxy
        _ = ∫ t in x..y, |deriv g t| := by simp_rw [Real.norm_eq_abs]
        _ ≤ ∫ t in (-L)..L, |deriv g t| := hsub_le hx hy hxy
  let A := ∫ t in (-L)..L, |deriv g t|
  have hI1 : IntervalIntegrable (fun t => |deriv g t|) volume (-L) L := hd.abs.intervalIntegrable _ _
  have hI2 : IntervalIntegrable (fun t => (deriv g t) ^ 2) volume (-L) L := (hd.pow 2).intervalIntegrable _ _
  have hnonneg : 0 ≤ ∫ t in (-L)..L, (|deriv g t| - A / (2 * L)) ^ 2 :=
    intervalIntegral.integral_nonneg hLle fun _ _ => sq_nonneg _
  have hexp : (fun t => (|deriv g t| - A / (2 * L)) ^ 2) =
      fun t => ((deriv g t) ^ 2 - (A / L) * |deriv g t|) + (A / (2 * L)) ^ 2 := by
    funext t; rw [sub_sq, sq_abs]; field_simp [ne_of_gt hL]
  rw [hexp, intervalIntegral.integral_add (hI2.sub (hI1.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub hI2 (hI1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hnonneg
  have hlen : L - -L = 2 * L := by ring
  rw [hlen] at hnonneg
  have hA2 : A ^ 2 ≤ (2 * L) * ∫ t in (-L)..L, (deriv g t) ^ 2 := by
    have h1 : A ^ 2 / (2 * L) ≤ ∫ t in (-L)..L, (deriv g t) ^ 2 := by
      dsimp only [A] at hnonneg ⊢
      have hcalc : (A / L) * A - 2 * L * (A / (2 * L)) ^ 2 = A ^ 2 / (2 * L) := by
        field_simp [ne_of_gt hL]; ring
      linarith
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * L)] at h1
    linarith
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hLle fun _ _ => abs_nonneg _
  calc (g x - g y) ^ 2 = |g x - g y| ^ 2 := (sq_abs _).symm
    _ ≤ A ^ 2 := sq_le_sq' (by linarith [abs_nonneg (g x - g y)]) habs
    _ ≤ (2 * L) * ∫ t in (-L)..L, (deriv g t) ^ 2 := hA2

private lemma cube_poincare_I0 {L : ℝ} (hL : 0 < L) {f : ℝ³ → ℝ} (hf : Continuous f) :
    let Q := cube3 (-L) L (-L) L (-L) L
    (∫ x in Q, ∫ _ in Q, ∫ t in (-L)..L, (f (toR3 t (x 1) (x 2))) ^ 2) =
      (2 * L) ^ 4 * ∫ z in Q, (f z) ^ 2 := by
  intro Q
  have hLle : -L ≤ L := by linarith
  have hvolQ : (∫ _ in Q, (1 : ℝ)) = (2 * L) ^ 3 := by
    rw [integral_cube3_eq_triple hLle hLle hLle _ continuousOn_const]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  have hf0 : Continuous (fun x : ℝ³ => ∫ t in (-L)..L, (f (toR3 t (x 1) (x 2))) ^ 2) :=
    continuous_parametric_int
      ((hf.comp (continuous_toR3 continuous_snd
        ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_fst)
        ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_fst))).pow 2) (-L) L
  have hconst : ∀ x : ℝ³, (∫ _ in Q, ∫ t in (-L)..L, (f (toR3 t (x 1) (x 2))) ^ 2) =
      (2 * L) ^ 3 * ∫ t in (-L)..L, (f (toR3 t (x 1) (x 2))) ^ 2 := by
    intro x
    rw [show (∫ _ in Q, ∫ t in (-L)..L, (f (toR3 t (x 1) (x 2))) ^ 2) =
        (∫ t in (-L)..L, (f (toR3 t (x 1) (x 2))) ^ 2) * (∫ _ in Q, (1 : ℝ)) by
          rw [← integral_const_mul]; simp, hvolQ, mul_comm]
  simp_rw [hconst, integral_const_mul]
  rw [integral_cube3_eq_triple hLle hLle hLle _ hf0.continuousOn,
    integral_cube3_eq_triple hLle hLle hLle (fun z => (f z) ^ 2) (hf.pow 2).continuousOn]
  simp only [toR3_apply_1, toR3_apply_2, intervalIntegral.integral_const, smul_eq_mul,
    show L - -L = 2 * L by ring]
  have hRHS : (∫ a' in (-L)..L, ∫ b' in (-L)..L, ∫ c' in (-L)..L, (f (toR3 a' b' c')) ^ 2) =
      ∫ b' in (-L)..L, ∫ c' in (-L)..L, ∫ a' in (-L)..L, (f (toR3 a' b' c')) ^ 2 := by
    have hF1 : Continuous (fun p : ℝ × ℝ => ∫ c' in (-L)..L, (f (toR3 p.1 p.2 c')) ^ 2) :=
      continuous_parametric_int
        ((hf.comp (continuous_toR3 (continuous_fst.comp continuous_fst)
          (continuous_snd.comp continuous_fst) continuous_snd)).pow 2) (-L) L
    rw [intervalIntegral_swap hLle hLle hF1]
    have hsw : ∀ b' : ℝ,
        (∫ a' in (-L)..L, ∫ c' in (-L)..L, (f (toR3 a' b' c')) ^ 2) =
        ∫ c' in (-L)..L, ∫ a' in (-L)..L, (f (toR3 a' b' c')) ^ 2 := fun b' =>
      intervalIntegral_swap hLle hLle
        ((hf.comp (continuous_toR3 continuous_fst continuous_const continuous_snd)).pow 2)
    simp_rw [hsw]
  rw [hRHS]
  ring

private lemma cube_poincare_I1 {L : ℝ} (hL : 0 < L) {f : ℝ³ → ℝ} (hf : Continuous f) :
    let Q := cube3 (-L) L (-L) L (-L) L
    (∫ x in Q, ∫ y in Q, ∫ t in (-L)..L, (f (toR3 (y 0) t (x 2))) ^ 2) =
      (2 * L) ^ 4 * ∫ z in Q, (f z) ^ 2 := by
  intro Q
  have hLle : -L ≤ L := by linarith
  have hF1_y : Continuous (fun p : ℝ³ × ℝ³ => ∫ t in (-L)..L, (f (toR3 (p.2 0) t (p.1 2))) ^ 2) :=
    continuous_parametric_int
      ((hf.comp (continuous_toR3
        ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp (continuous_snd.comp continuous_fst))
        continuous_snd
        ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp (continuous_fst.comp continuous_fst)))).pow 2)
      (-L) L
  have hx_inner : ∀ x : ℝ³,
      (∫ y in Q, ∫ t in (-L)..L, (f (toR3 (y 0) t (x 2))) ^ 2) =
      (2 * L) ^ 2 * ∫ a' in (-L)..L, ∫ t in (-L)..L, (f (toR3 a' t (x 2))) ^ 2 := by
    intro x
    rw [integral_cube3_eq_triple hLle hLle hLle
      (fun y : ℝ³ => ∫ t in (-L)..L, (f (toR3 (y 0) t (x 2))) ^ 2)
      (hF1_y.comp (continuous_const.prodMk continuous_id : Continuous (fun y => (x, y)))).continuousOn]
    simp only [toR3_apply_0, intervalIntegral.integral_const, smul_eq_mul,
      show L - -L = 2 * L by ring]
    simp_rw [intervalIntegral.integral_const_mul]
    ring
  simp_rw [hx_inner, integral_const_mul]
  have hcont_x : Continuous (fun x : ℝ³ => ∫ a' in (-L)..L, ∫ t in (-L)..L, (f (toR3 a' t (x 2))) ^ 2) :=
    continuous_parametric_int
      (continuous_parametric_int
        ((hf.comp (continuous_toR3 (continuous_snd.comp continuous_fst) continuous_snd
          ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp (continuous_fst.comp continuous_fst)))).pow 2)
        (-L) L) (-L) L
  rw [integral_cube3_eq_triple hLle hLle hLle _ hcont_x.continuousOn,
    integral_cube3_eq_triple hLle hLle hLle (fun z => (f z) ^ 2) (hf.pow 2).continuousOn]
  simp only [toR3_apply_2, intervalIntegral.integral_const, smul_eq_mul,
    show L - -L = 2 * L by ring]
  have hF_ac : Continuous (fun p : ℝ × ℝ => ∫ t in (-L)..L, (f (toR3 p.2 t p.1)) ^ 2) :=
    continuous_parametric_int
      ((hf.comp (continuous_toR3 (continuous_snd.comp continuous_fst) continuous_snd
        (continuous_fst.comp continuous_fst))).pow 2) (-L) L
  rw [intervalIntegral_swap hLle hLle hF_ac]
  have hsw : ∀ a' : ℝ,
      (∫ c' in (-L)..L, ∫ t in (-L)..L, (f (toR3 a' t c')) ^ 2) =
      ∫ t in (-L)..L, ∫ c' in (-L)..L, (f (toR3 a' t c')) ^ 2 := fun a' =>
    intervalIntegral_swap hLle hLle
      ((hf.comp (continuous_toR3 continuous_const continuous_snd continuous_fst)).pow 2)
  simp_rw [hsw]
  ring

private lemma cube_poincare_I2 {L : ℝ} (hL : 0 < L) {f : ℝ³ → ℝ} (hf : Continuous f) :
    let Q := cube3 (-L) L (-L) L (-L) L
    (∫ _ in Q, ∫ y in Q, ∫ t in (-L)..L, (f (toR3 (y 0) (y 1) t)) ^ 2) =
      (2 * L) ^ 4 * ∫ z in Q, (f z) ^ 2 := by
  intro Q
  have hLle : -L ≤ L := by linarith
  have hvolQ : (∫ _ in Q, (1 : ℝ)) = (2 * L) ^ 3 := by
    rw [integral_cube3_eq_triple hLle hLle hLle _ continuousOn_const]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  have hf2 : Continuous (fun y : ℝ³ => ∫ t in (-L)..L, (f (toR3 (y 0) (y 1) t)) ^ 2) :=
    continuous_parametric_int
      ((hf.comp (continuous_toR3
        ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_fst)
        ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_fst) continuous_snd)).pow 2) (-L) L
  rw [show (∫ _ in Q, ∫ y in Q, ∫ t in (-L)..L, (f (toR3 (y 0) (y 1) t)) ^ 2) =
      (∫ y in Q, ∫ t in (-L)..L, (f (toR3 (y 0) (y 1) t)) ^ 2) * (∫ _ in Q, (1 : ℝ)) by
        rw [← integral_const_mul]; simp, hvolQ]
  rw [integral_cube3_eq_triple hLle hLle hLle _ hf2.continuousOn,
    integral_cube3_eq_triple hLle hLle hLle (fun z => (f z) ^ 2) (hf.pow 2).continuousOn]
  simp only [toR3_apply_0, toR3_apply_1, intervalIntegral.integral_const, smul_eq_mul,
    show L - -L = 2 * L by ring]
  simp_rw [intervalIntegral.integral_const_mul]
  ring

private lemma cube_poincare {L : ℝ} (hL : 0 < L) {P : ℝ³ → ℝ} (hP : ContDiff ℝ ∞ P) :
    let Q := cube3 (-L) L (-L) L (-L) L
    let c := (∫ x in Q, P x) / (2 * L) ^ 3
    (∫ x in Q, (P x - c) ^ 2) ≤ 12 * L ^ 2 * ∫ x in Q, ‖gradient P x‖ ^ 2 := by
  intro Q c
  have hLle : -L ≤ L := by linarith
  have hdiff : Differentiable ℝ P := hP.differentiable (by simp)
  have hcp0 : Continuous (partialDeriv 0 P) := (contDiff_fderiv_infty hP).continuous.clm_apply continuous_const
  have hcp1 : Continuous (partialDeriv 1 P) := (contDiff_fderiv_infty hP).continuous.clm_apply continuous_const
  have hcp2 : Continuous (partialDeriv 2 P) := (contDiff_fderiv_infty hP).continuous.clm_apply continuous_const
  have hvolQ : (∫ _ in Q, (1 : ℝ)) = (2 * L) ^ 3 := by
    rw [integral_cube3_eq_triple hLle hLle hLle _ continuousOn_const]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  have hQ_cp : IsCompact Q := isCompact_cube3 (-L) L (-L) L (-L) L
  have hpt_jensen : ∀ x ∈ Q,
      (P x - c) ^ 2 ≤ (∫ y in Q, (P x - P y) ^ 2) / (2 * L) ^ 3 := by
    intro x _
    have hmean : (∫ y in Q, (P x - P y)) = (2 * L) ^ 3 * (P x - c) := by
      have hI1 : IntegrableOn (fun _ : ℝ³ => P x) Q volume := continuousOn_const.integrableOn_compact hQ_cp
      have hI2 : IntegrableOn P Q volume := hP.continuous.continuousOn.integrableOn_compact hQ_cp
      rw [integral_fun_sub hI1 hI2,
        show (∫ _ in Q, P x) = P x * (∫ _ in Q, (1 : ℝ)) by rw [← integral_const_mul]; simp, hvolQ]
      dsimp only [c]
      field_simp [pow_ne_zero 3 (by linarith : (2 * L) ≠ 0)]
    have hnonneg : 0 ≤ ∫ y in Q, ((P x - P y) - (P x - c)) ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    have hI2 : IntegrableOn (fun y => (P x - P y) ^ 2) Q volume :=
      ((continuous_const.sub hP.continuous).pow 2).continuousOn.integrableOn_compact hQ_cp
    have hI1 : IntegrableOn (fun y => 2 * (P x - c) * (P x - P y)) Q volume :=
      ((continuous_const.sub hP.continuous).continuousOn.integrableOn_compact hQ_cp).const_mul _
    have hIc : IntegrableOn (fun _ : ℝ³ => (P x - c) ^ 2) Q volume :=
      continuousOn_const.integrableOn_compact hQ_cp
    have hexp : (fun y => ((P x - P y) - (P x - c)) ^ 2) =
        fun y => ((P x - P y) ^ 2 - 2 * (P x - c) * (P x - P y)) + (P x - c) ^ 2 := by
      funext y; ring
    have hI2sub : IntegrableOn (fun y => (P x - P y) ^ 2 - 2 * (P x - c) * (P x - P y)) Q volume :=
      hI2.sub hI1
    rw [hexp, integral_fun_add hI2sub hIc, integral_fun_sub hI2 hI1,
      integral_const_mul, hmean,
      show (∫ _ in Q, (P x - c) ^ 2) = (P x - c) ^ 2 * (∫ _ in Q, (1 : ℝ)) by
        rw [← integral_const_mul]; simp, hvolQ] at hnonneg
    rw [le_div_iff₀ (pow_pos (by linarith : (0 : ℝ) < 2 * L) 3)]
    nlinarith
  have hcont_rhs : Continuous (fun x : ℝ³ => ∫ y in Q, (P x - P y) ^ 2) := by
    have heq : (fun x : ℝ³ => ∫ y in Q, (P x - P y) ^ 2) =
        fun x => (2 * L) ^ 3 * (P x) ^ 2 - 2 * P x * (∫ y in Q, P y) + ∫ y in Q, (P y) ^ 2 := by
      funext x
      have hI1 : IntegrableOn (fun _ : ℝ³ => (P x) ^ 2) Q volume := continuousOn_const.integrableOn_compact hQ_cp
      have hI2 : IntegrableOn (fun y => 2 * P x * P y) Q volume :=
        (hP.continuous.continuousOn.integrableOn_compact hQ_cp).const_mul _
      have hI3 : IntegrableOn (fun y => (P y) ^ 2) Q volume :=
        (hP.continuous.pow 2).continuousOn.integrableOn_compact hQ_cp
      have hI12 : IntegrableOn (fun y => (P x) ^ 2 - 2 * P x * P y) Q volume := hI1.sub hI2
      have hexp : (fun y => (P x - P y) ^ 2) = fun y => ((P x) ^ 2 - 2 * P x * P y) + (P y) ^ 2 := by
        funext y; ring
      rw [hexp, integral_fun_add hI12 hI3, integral_fun_sub hI1 hI2,
        integral_const_mul, show (∫ _ in Q, (P x) ^ 2) = (P x) ^ 2 * (∫ _ in Q, (1 : ℝ)) by
          rw [← integral_const_mul]; simp, hvolQ]
      ring
    rw [heq]
    exact (((continuous_const.mul (hP.continuous.pow 2)).sub
      ((continuous_const.mul hP.continuous).mul continuous_const)).add continuous_const)
  have hstep1 : (∫ x in Q, (P x - c) ^ 2) ≤ (∫ x in Q, ∫ y in Q, (P x - P y) ^ 2) / (2 * L) ^ 3 := by
    rw [← integral_div]
    exact setIntegral_mono_on (((hP.continuous.sub continuous_const).pow 2).continuousOn.integrableOn_compact hQ_cp)
      ((hcont_rhs.div_const _).continuousOn.integrableOn_compact hQ_cp)
      (measurableSet_cube3 (-L) L (-L) L (-L) L) hpt_jensen
  have hpt_pair : ∀ x ∈ Q, ∀ y ∈ Q,
      (P x - P y) ^ 2 ≤ 6 * L *
        (((∫ t in (-L)..L, (partialDeriv 0 P (toR3 t (x 1) (x 2))) ^ 2) +
          (∫ t in (-L)..L, (partialDeriv 1 P (toR3 (y 0) t (x 2))) ^ 2)) +
          (∫ t in (-L)..L, (partialDeriv 2 P (toR3 (y 0) (y 1) t)) ^ 2)) := by
    intro x hx y hy
    let p0 := toR3 (x 0) (x 1) (x 2)
    let p1 := toR3 (y 0) (x 1) (x 2)
    let p2 := toR3 (y 0) (y 1) (x 2)
    let p3 := toR3 (y 0) (y 1) (y 2)
    have hsplit : P x - P y = (P p0 - P p1) + (P p1 - P p2) + (P p2 - P p3) := by
      rw [← toR3Prod_fromR3Prod x, ← toR3Prod_fromR3Prod y]; dsimp only [p0, p3, toR3Prod, fromR3Prod]; ring
    have h3sq : ∀ u v w : ℝ, (u + v + w) ^ 2 ≤ 3 * (u ^ 2 + v ^ 2 + w ^ 2) := by
      intro u v w; nlinarith [sq_nonneg (u - v), sq_nonneg (v - w), sq_nonneg (w - u)]
    have hb0 : (P p0 - P p1) ^ 2 ≤ (2 * L) * ∫ t in (-L)..L, (partialDeriv 0 P (toR3 t (x 1) (x 2))) ^ 2 := by
      have hg : Differentiable ℝ (fun t => P (toR3 t (x 1) (x 2))) :=
        fun t => (hasDerivAt_toR3_0 hdiff t (x 1) (x 2)).differentiableAt
      have hd : deriv (fun t => P (toR3 t (x 1) (x 2))) = fun t => partialDeriv 0 P (toR3 t (x 1) (x 2)) :=
        funext fun t => (hasDerivAt_toR3_0 hdiff t (x 1) (x 2)).deriv
      have hcd : Continuous (deriv (fun t => P (toR3 t (x 1) (x 2)))) := by
        rw [hd]; exact hcp0.comp (continuous_toR3 continuous_id continuous_const continuous_const)
      simpa [p0, p1, hd] using interval_sq_diff_le hg hcd hL hx.1 hy.1
    have hb1 : (P p1 - P p2) ^ 2 ≤ (2 * L) * ∫ t in (-L)..L, (partialDeriv 1 P (toR3 (y 0) t (x 2))) ^ 2 := by
      have hg : Differentiable ℝ (fun t => P (toR3 (y 0) t (x 2))) :=
        fun t => (hasDerivAt_toR3_1 hdiff (y 0) t (x 2)).differentiableAt
      have hd : deriv (fun t => P (toR3 (y 0) t (x 2))) = fun t => partialDeriv 1 P (toR3 (y 0) t (x 2)) :=
        funext fun t => (hasDerivAt_toR3_1 hdiff (y 0) t (x 2)).deriv
      have hcd : Continuous (deriv (fun t => P (toR3 (y 0) t (x 2)))) := by
        rw [hd]; exact hcp1.comp (continuous_toR3 continuous_const continuous_id continuous_const)
      simpa [p1, p2, hd] using interval_sq_diff_le hg hcd hL hx.2.1 hy.2.1
    have hb2 : (P p2 - P p3) ^ 2 ≤ (2 * L) * ∫ t in (-L)..L, (partialDeriv 2 P (toR3 (y 0) (y 1) t)) ^ 2 := by
      have hg : Differentiable ℝ (fun t => P (toR3 (y 0) (y 1) t)) :=
        fun t => (hasDerivAt_toR3_2 hdiff (y 0) (y 1) t).differentiableAt
      have hd : deriv (fun t => P (toR3 (y 0) (y 1) t)) = fun t => partialDeriv 2 P (toR3 (y 0) (y 1) t) :=
        funext fun t => (hasDerivAt_toR3_2 hdiff (y 0) (y 1) t).deriv
      have hcd : Continuous (deriv (fun t => P (toR3 (y 0) (y 1) t))) := by
        rw [hd]; exact hcp2.comp (continuous_toR3 continuous_const continuous_const continuous_id)
      simpa [p2, p3, hd] using interval_sq_diff_le hg hcd hL hx.2.2 hy.2.2
    rw [hsplit]
    linarith [h3sq (P p0 - P p1) (P p1 - P p2) (P p2 - P p3)]
  have hcont0 : Continuous (fun x : ℝ³ => ∫ t in (-L)..L, (partialDeriv 0 P (toR3 t (x 1) (x 2))) ^ 2) :=
    continuous_parametric_int ((hcp0.comp (continuous_toR3 continuous_snd
      ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_fst)
      ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_fst))).pow 2) (-L) L
  have hcont1 : Continuous (fun p : ℝ³ × ℝ³ => ∫ t in (-L)..L, (partialDeriv 1 P (toR3 (p.2 0) t (p.1 2))) ^ 2) :=
    continuous_parametric_int ((hcp1.comp (continuous_toR3
      ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp (continuous_snd.comp continuous_fst))
      continuous_snd
      ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp (continuous_fst.comp continuous_fst)))).pow 2) (-L) L
  have hcont2 : Continuous (fun y : ℝ³ => ∫ t in (-L)..L, (partialDeriv 2 P (toR3 (y 0) (y 1) t)) ^ 2) :=
    continuous_parametric_int ((hcp2.comp (continuous_toR3
      ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_fst)
      ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_fst) continuous_snd)).pow 2) (-L) L
  have hinner_le : ∀ x ∈ Q, (∫ y in Q, (P x - P y) ^ 2) ≤
      6 * L * (((∫ _ in Q, ∫ t in (-L)..L, (partialDeriv 0 P (toR3 t (x 1) (x 2))) ^ 2) +
        (∫ y in Q, ∫ t in (-L)..L, (partialDeriv 1 P (toR3 (y 0) t (x 2))) ^ 2)) +
        (∫ y in Q, ∫ t in (-L)..L, (partialDeriv 2 P (toR3 (y 0) (y 1) t)) ^ 2)) := by
    intro x hx
    have h0i : IntegrableOn (fun _ : ℝ³ => ∫ t in (-L)..L, (partialDeriv 0 P (toR3 t (x 1) (x 2))) ^ 2) Q volume :=
      continuousOn_const.integrableOn_compact hQ_cp
    have h1i : IntegrableOn (fun y : ℝ³ => ∫ t in (-L)..L, (partialDeriv 1 P (toR3 (y 0) t (x 2))) ^ 2) Q volume :=
      (hcont1.comp (continuous_const.prodMk continuous_id : Continuous (fun y => (x, y)))).continuousOn.integrableOn_compact hQ_cp
    have h2i : IntegrableOn (fun y : ℝ³ => ∫ t in (-L)..L, (partialDeriv 2 P (toR3 (y 0) (y 1) t)) ^ 2) Q volume :=
      hcont2.continuousOn.integrableOn_compact hQ_cp
    have h01i : IntegrableOn (fun y : ℝ³ =>
        (∫ t in (-L)..L, (partialDeriv 0 P (toR3 t (x 1) (x 2))) ^ 2) +
        (∫ t in (-L)..L, (partialDeriv 1 P (toR3 (y 0) t (x 2))) ^ 2)) Q volume := h0i.add h1i
    have h012i : IntegrableOn (fun y : ℝ³ =>
        ((∫ t in (-L)..L, (partialDeriv 0 P (toR3 t (x 1) (x 2))) ^ 2) +
        (∫ t in (-L)..L, (partialDeriv 1 P (toR3 (y 0) t (x 2))) ^ 2)) +
        (∫ t in (-L)..L, (partialDeriv 2 P (toR3 (y 0) (y 1) t)) ^ 2)) Q volume := h01i.add h2i
    rw [← integral_fun_add h0i h1i, ← integral_fun_add h01i h2i, ← integral_const_mul]
    exact setIntegral_mono_on
      (((continuous_const.sub hP.continuous).pow 2).continuousOn.integrableOn_compact hQ_cp)
      (h012i.const_mul (6 * L))
      (measurableSet_cube3 (-L) L (-L) L (-L) L) (fun y hy => hpt_pair x hx y hy)
  have hX0 : IntegrableOn (fun x : ℝ³ => ∫ _ in Q, ∫ t in (-L)..L, (partialDeriv 0 P (toR3 t (x 1) (x 2))) ^ 2) Q volume := by
    have heq : (fun x : ℝ³ => ∫ _ in Q, ∫ t in (-L)..L, (partialDeriv 0 P (toR3 t (x 1) (x 2))) ^ 2) =
        fun x => (2 * L) ^ 3 * ∫ t in (-L)..L, (partialDeriv 0 P (toR3 t (x 1) (x 2))) ^ 2 := by
      funext x
      rw [show (∫ _ in Q, ∫ t in (-L)..L, (partialDeriv 0 P (toR3 t (x 1) (x 2))) ^ 2) =
          (∫ t in (-L)..L, (partialDeriv 0 P (toR3 t (x 1) (x 2))) ^ 2) * (∫ _ in Q, (1 : ℝ)) by
            rw [← integral_const_mul]; simp, hvolQ, mul_comm]
    rw [heq]; exact (continuous_const.mul hcont0).continuousOn.integrableOn_compact hQ_cp
  have hX1 : IntegrableOn (fun x : ℝ³ => ∫ y in Q, ∫ t in (-L)..L, (partialDeriv 1 P (toR3 (y 0) t (x 2))) ^ 2) Q volume := by
    have heq : (fun x : ℝ³ => ∫ y in Q, ∫ t in (-L)..L, (partialDeriv 1 P (toR3 (y 0) t (x 2))) ^ 2) =
        fun x => (2 * L) ^ 2 * ∫ a' in (-L)..L, ∫ t in (-L)..L, (partialDeriv 1 P (toR3 a' t (x 2))) ^ 2 := by
      funext x
      rw [integral_cube3_eq_triple hLle hLle hLle
        (fun y : ℝ³ => ∫ t in (-L)..L, (partialDeriv 1 P (toR3 (y 0) t (x 2))) ^ 2)
        (hcont1.comp (continuous_const.prodMk continuous_id : Continuous (fun y => (x, y)))).continuousOn]
      simp only [toR3_apply_0, intervalIntegral.integral_const, smul_eq_mul, show L - -L = 2 * L by ring]
      simp_rw [intervalIntegral.integral_const_mul]
      ring
    rw [heq]
    have hc1x : Continuous (fun x : ℝ³ => ∫ a' in (-L)..L, ∫ t in (-L)..L, (partialDeriv 1 P (toR3 a' t (x 2))) ^ 2) :=
      continuous_parametric_int
        (continuous_parametric_int
          ((hcp1.comp (continuous_toR3 (continuous_snd.comp continuous_fst) continuous_snd
            ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp (continuous_fst.comp continuous_fst)))).pow 2)
          (-L) L) (-L) L
    exact (continuous_const.mul hc1x).continuousOn.integrableOn_compact hQ_cp
  have hX2 : IntegrableOn (fun _ : ℝ³ => ∫ y in Q, ∫ t in (-L)..L, (partialDeriv 2 P (toR3 (y 0) (y 1) t)) ^ 2) Q volume :=
    continuousOn_const.integrableOn_compact hQ_cp
  have hX01 : IntegrableOn (fun x : ℝ³ =>
      (∫ _ in Q, ∫ t in (-L)..L, (partialDeriv 0 P (toR3 t (x 1) (x 2))) ^ 2) +
      (∫ y in Q, ∫ t in (-L)..L, (partialDeriv 1 P (toR3 (y 0) t (x 2))) ^ 2)) Q volume := hX0.add hX1
  have hX012 : IntegrableOn (fun x : ℝ³ =>
      ((∫ _ in Q, ∫ t in (-L)..L, (partialDeriv 0 P (toR3 t (x 1) (x 2))) ^ 2) +
      (∫ y in Q, ∫ t in (-L)..L, (partialDeriv 1 P (toR3 (y 0) t (x 2))) ^ 2)) +
      (∫ y in Q, ∫ t in (-L)..L, (partialDeriv 2 P (toR3 (y 0) (y 1) t)) ^ 2)) Q volume := hX01.add hX2
  have houter := setIntegral_mono_on (hcont_rhs.continuousOn.integrableOn_compact hQ_cp)
    (hX012.const_mul (6 * L))
    (measurableSet_cube3 (-L) L (-L) L (-L) L) hinner_le
  rw [integral_const_mul, integral_fun_add hX01 hX2, integral_fun_add hX0 hX1,
    cube_poincare_I0 hL hcp0, cube_poincare_I1 hL hcp1, cube_poincare_I2 hL hcp2] at houter
  have hgrad_sum : (∫ z in Q, ‖gradient P z‖ ^ 2) =
      (∫ z in Q, (partialDeriv 0 P z) ^ 2) + (∫ z in Q, (partialDeriv 1 P z) ^ 2) +
      (∫ z in Q, (partialDeriv 2 P z) ^ 2) := by
    simp_rw [norm_sq_gradient_eq_sum_partialDeriv, Fin.sum_univ_three]
    have hg0 : IntegrableOn (fun z => (partialDeriv 0 P z) ^ 2) Q volume := (hcp0.pow 2).continuousOn.integrableOn_compact hQ_cp
    have hg1 : IntegrableOn (fun z => (partialDeriv 1 P z) ^ 2) Q volume := (hcp1.pow 2).continuousOn.integrableOn_compact hQ_cp
    have hg2 : IntegrableOn (fun z => (partialDeriv 2 P z) ^ 2) Q volume := (hcp2.pow 2).continuousOn.integrableOn_compact hQ_cp
    have hg01 : IntegrableOn (fun z => (partialDeriv 0 P z) ^ 2 + (partialDeriv 1 P z) ^ 2) Q volume := hg0.add hg1
    rw [integral_fun_add hg01 hg2, integral_fun_add hg0 hg1]
  have hdouble_le : (∫ x in Q, ∫ y in Q, (P x - P y) ^ 2) ≤
      6 * L * (2 * L) ^ 4 * ∫ z in Q, ‖gradient P z‖ ^ 2 := by
    have hrhs_eq :
        6 * L * ((((2 * L) ^ 4 * ∫ z in Q, (partialDeriv 0 P z) ^ 2) +
          ((2 * L) ^ 4 * ∫ z in Q, (partialDeriv 1 P z) ^ 2)) +
          ((2 * L) ^ 4 * ∫ z in Q, (partialDeriv 2 P z) ^ 2)) =
        6 * L * (2 * L) ^ 4 * ∫ z in Q, ‖gradient P z‖ ^ 2 := by
      rw [hgrad_sum]; ring
    exact houter.trans (le_of_eq hrhs_eq)
  calc (∫ x in Q, (P x - c) ^ 2)
      ≤ (∫ x in Q, ∫ y in Q, (P x - P y) ^ 2) / (2 * L) ^ 3 := hstep1
    _ ≤ (6 * L * (2 * L) ^ 4 * ∫ z in Q, ‖gradient P z‖ ^ 2) / (2 * L) ^ 3 :=
        div_le_div_of_nonneg_right hdouble_le (pow_nonneg (by linarith) 3)
    _ = 12 * L ^ 2 * ∫ z in Q, ‖gradient P z‖ ^ 2 := by
        field_simp [ne_of_gt hL]; ring

end L2SobolevPoincare

section CutoffHelmholtzDissipativity

private noncomputable def bump1D : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

private lemma bump1D_contDiff : ContDiff ℝ ∞ (bump1D : ℝ → ℝ) :=
  bump1D.contDiff

private lemma bump1D_eq_one {t : ℝ} (ht : |t| ≤ 1) : bump1D t = 1 := by
  apply bump1D.one_of_mem_closedBall
  simpa [bump1D, Metric.mem_closedBall, Real.dist_eq] using ht

private lemma bump1D_eq_zero {t : ℝ} (ht : 2 ≤ |t|) : bump1D t = 0 := by
  apply bump1D.zero_of_le_dist
  simpa [bump1D, Real.dist_eq] using ht

private lemma deriv_bump1D_eq_zero_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) :
    deriv bump1D t = 0 := by
  have hcont : Continuous (deriv bump1D) :=
    bump1D_contDiff.continuous_deriv (by simp)
  have hclosed : IsClosed {s : ℝ | deriv bump1D s = 0} :=
    isClosed_eq hcont continuous_const
  have hball : Metric.ball (0 : ℝ) 1 ⊆ {s : ℝ | deriv bump1D s = 0} := by
    intro s hs
    have hev : (bump1D : ℝ → ℝ) =ᶠ[𝓝 s] 1 :=
      bump1D.eventuallyEq_one_of_mem_ball (by simpa [bump1D] using hs)
    change deriv bump1D s = 0
    rw [hev.deriv_eq]; simp
  have hmem : t ∈ closure (Metric.ball (0 : ℝ) 1) := by
    rw [closure_ball (0 : ℝ) one_ne_zero, Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact ht
  exact hclosed.closure_subset_iff.mpr hball hmem

private lemma deriv_bump1D_eq_zero_of_two_le_abs {t : ℝ} (ht : 2 ≤ |t|) :
    deriv bump1D t = 0 := by
  have hcont : Continuous (deriv bump1D) :=
    bump1D_contDiff.continuous_deriv (by simp)
  have hclosed : IsClosed {s : ℝ | deriv bump1D s = 0} :=
    isClosed_eq hcont continuous_const
  have hout : {s : ℝ | 2 < |s|} ⊆ {s : ℝ | deriv bump1D s = 0} := by
    intro s hs
    have hopen : IsOpen {u : ℝ | 2 < |u|} := isOpen_lt continuous_const continuous_abs
    have hev : (bump1D : ℝ → ℝ) =ᶠ[𝓝 s] 0 := by
      filter_upwards [hopen.mem_nhds hs] with u hu
      exact bump1D_eq_zero (le_of_lt hu)
    change deriv bump1D s = 0
    rw [hev.deriv_eq]; simp
  have hmem : t ∈ closure {s : ℝ | 2 < |s|} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_cases ht0 : 0 ≤ t
    · refine ⟨t + ε / 2, ?_, ?_⟩
      · show 2 < |t + ε / 2|
        rw [abs_of_nonneg (by linarith)]
        rw [abs_of_nonneg ht0] at ht
        linarith
      · rw [Real.dist_eq, show t - (t + ε / 2) = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
        linarith
    · push Not at ht0
      refine ⟨t - ε / 2, ?_, ?_⟩
      · show 2 < |t - ε / 2|
        rw [abs_of_neg (by linarith)]
        rw [abs_of_neg ht0] at ht
        linarith
      · rw [Real.dist_eq, show t - (t - ε / 2) = ε / 2 by ring, abs_of_pos (by linarith)]
        linarith
  exact hclosed.closure_subset_iff.mpr hout hmem

private lemma exists_deriv_bump1D_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, |deriv bump1D t| ≤ B := by
  have hcont : Continuous (fun t => |deriv bump1D t|) :=
    (bump1D_contDiff.continuous_deriv (by simp)).abs
  obtain ⟨B0, hB0⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max 1 B0, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t => ?_⟩
  by_cases ht : |t| ≤ 2
  · have hmem : t ∈ Icc (-2 : ℝ) 2 := abs_le.mp ht
    have hb := hB0 t hmem
    rw [Real.norm_eq_abs, abs_abs] at hb
    exact hb.trans (le_max_right _ _)
  · push Not at ht
    rw [deriv_bump1D_eq_zero_of_two_le_abs (le_of_lt ht), abs_zero]
    exact le_trans zero_le_one (le_max_left _ _)

private noncomputable def cutoff (R : ℝ) (x : ℝ³) : ℝ :=
  bump1D (x 0 / R) * bump1D (x 1 / R) * bump1D (x 2 / R)

private lemma contDiff_proj_R3 (i : Fin 3) : ContDiff ℝ ∞ (fun x : ℝ³ => x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : ℝ³ →L[ℝ] ℝ).contDiff

private lemma contDiff_cutoff (R : ℝ) : ContDiff ℝ ∞ (cutoff R) := by
  have h0 : ContDiff ℝ ∞ (fun x : ℝ³ => bump1D (x 0 / R)) :=
    bump1D_contDiff.comp ((contDiff_proj_R3 0).div_const R)
  have h1 : ContDiff ℝ ∞ (fun x : ℝ³ => bump1D (x 1 / R)) :=
    bump1D_contDiff.comp ((contDiff_proj_R3 1).div_const R)
  have h2 : ContDiff ℝ ∞ (fun x : ℝ³ => bump1D (x 2 / R)) :=
    bump1D_contDiff.comp ((contDiff_proj_R3 2).div_const R)
  exact (h0.mul h1).mul h2

private lemma cutoff_nonneg (R : ℝ) (x : ℝ³) : 0 ≤ cutoff R x :=
  mul_nonneg (mul_nonneg bump1D.nonneg bump1D.nonneg) bump1D.nonneg

private lemma cutoff_le_one (R : ℝ) (x : ℝ³) : cutoff R x ≤ 1 := by
  unfold cutoff
  have h01 : bump1D (x 0 / R) * bump1D (x 1 / R) ≤ 1 := by
    calc bump1D (x 0 / R) * bump1D (x 1 / R) ≤ 1 * 1 :=
          mul_le_mul bump1D.le_one bump1D.le_one bump1D.nonneg zero_le_one
      _ = 1 := one_mul 1
  calc bump1D (x 0 / R) * bump1D (x 1 / R) * bump1D (x 2 / R) ≤ 1 * 1 :=
        mul_le_mul h01 bump1D.le_one bump1D.nonneg zero_le_one
    _ = 1 := one_mul 1

private lemma cutoff_eq_one_of_mem_cube {R : ℝ} (hR : 0 < R) {x : ℝ³}
    (hx : x ∈ cube3 (-R) R (-R) R (-R) R) : cutoff R x = 1 := by
  have hdiv : ∀ i : Fin 3, |x i / R| ≤ 1 := by
    intro i
    rw [abs_div, abs_of_pos hR, div_le_one hR, abs_le]
    fin_cases i
    · exact hx.1
    · exact hx.2.1
    · exact hx.2.2
  simp [cutoff, bump1D_eq_one (hdiv 0), bump1D_eq_one (hdiv 1), bump1D_eq_one (hdiv 2)]

private lemma cutoff_eq_zero_of_abs_ge {R : ℝ} (hR : 0 < R) {x : ℝ³} {i : Fin 3}
    (hi : 2 * R ≤ |x i|) : cutoff R x = 0 := by
  have hdiv : 2 ≤ |x i / R| := by
    rw [abs_div, abs_of_pos hR, le_div_iff₀ hR]; exact hi
  match i with
  | 0 => simp [cutoff, bump1D_eq_zero hdiv]
  | 1 => simp [cutoff, bump1D_eq_zero hdiv]
  | 2 => simp [cutoff, bump1D_eq_zero hdiv]

private lemma hasDerivAt_bump1D_div (R t : ℝ) :
    HasDerivAt (fun s : ℝ => bump1D (s / R)) (deriv bump1D (t / R) / R) t := by
  have hb : HasDerivAt (bump1D : ℝ → ℝ) (deriv bump1D (t / R)) (t / R) :=
    (bump1D_contDiff.differentiable (by simp) (t / R)).hasDerivAt
  have hd : HasDerivAt (fun s : ℝ => s / R) (1 / R) t :=
    (hasDerivAt_id t).div_const R
  have hc := HasDerivAt.comp (h₂ := (bump1D : ℝ → ℝ)) (h := fun s : ℝ => s / R) t hb hd
  simpa [Function.comp_def, div_eq_mul_inv] using hc

private lemma partialDeriv_cutoff_0 (R : ℝ) (x : ℝ³) :
    partialDeriv 0 (cutoff R) x =
      (deriv bump1D (x 0 / R) / R) * bump1D (x 1 / R) * bump1D (x 2 / R) := by
  have hdiff : Differentiable ℝ (cutoff R) := (contDiff_cutoff R).differentiable (by simp)
  have h1 := hasDerivAt_toR3_0 hdiff (x 0) (x 1) (x 2)
  have hx : toR3 (x 0) (x 1) (x 2) = x := toR3Prod_fromR3Prod x
  rw [hx] at h1
  have h2 : HasDerivAt (fun t => cutoff R (toR3 t (x 1) (x 2)))
      ((deriv bump1D (x 0 / R) / R) * bump1D (x 1 / R) * bump1D (x 2 / R)) (x 0) := by
    have hfun : (fun t => cutoff R (toR3 t (x 1) (x 2))) =
        fun t => bump1D (t / R) * bump1D (x 1 / R) * bump1D (x 2 / R) := by
      funext t; simp [cutoff, toR3_apply_0, toR3_apply_1, toR3_apply_2]
    rw [hfun]
    exact ((hasDerivAt_bump1D_div R (x 0)).mul_const (bump1D (x 1 / R))).mul_const (bump1D (x 2 / R))
  exact h1.unique h2

private lemma partialDeriv_cutoff_1 (R : ℝ) (x : ℝ³) :
    partialDeriv 1 (cutoff R) x =
      bump1D (x 0 / R) * (deriv bump1D (x 1 / R) / R) * bump1D (x 2 / R) := by
  have hdiff : Differentiable ℝ (cutoff R) := (contDiff_cutoff R).differentiable (by simp)
  have h1 := hasDerivAt_toR3_1 hdiff (x 0) (x 1) (x 2)
  have hx : toR3 (x 0) (x 1) (x 2) = x := toR3Prod_fromR3Prod x
  rw [hx] at h1
  have h2 : HasDerivAt (fun t => cutoff R (toR3 (x 0) t (x 2)))
      (bump1D (x 0 / R) * (deriv bump1D (x 1 / R) / R) * bump1D (x 2 / R)) (x 1) := by
    have hfun : (fun t => cutoff R (toR3 (x 0) t (x 2))) =
        fun t => bump1D (x 0 / R) * bump1D (t / R) * bump1D (x 2 / R) := by
      funext t; simp [cutoff, toR3_apply_0, toR3_apply_1, toR3_apply_2]
    rw [hfun]
    exact ((hasDerivAt_bump1D_div R (x 1)).const_mul (bump1D (x 0 / R))).mul_const (bump1D (x 2 / R))
  exact h1.unique h2

private lemma partialDeriv_cutoff_2 (R : ℝ) (x : ℝ³) :
    partialDeriv 2 (cutoff R) x =
      bump1D (x 0 / R) * bump1D (x 1 / R) * (deriv bump1D (x 2 / R) / R) := by
  have hdiff : Differentiable ℝ (cutoff R) := (contDiff_cutoff R).differentiable (by simp)
  have h1 := hasDerivAt_toR3_2 hdiff (x 0) (x 1) (x 2)
  have hx : toR3 (x 0) (x 1) (x 2) = x := toR3Prod_fromR3Prod x
  rw [hx] at h1
  have h2 : HasDerivAt (fun t => cutoff R (toR3 (x 0) (x 1) t))
      (bump1D (x 0 / R) * bump1D (x 1 / R) * (deriv bump1D (x 2 / R) / R)) (x 2) := by
    have hfun : (fun t => cutoff R (toR3 (x 0) (x 1) t)) =
        fun t => bump1D (x 0 / R) * bump1D (x 1 / R) * bump1D (t / R) := by
      funext t; simp [cutoff, toR3_apply_0, toR3_apply_1, toR3_apply_2]
    rw [hfun]
    exact (hasDerivAt_bump1D_div R (x 2)).const_mul (bump1D (x 0 / R) * bump1D (x 1 / R))
  exact h1.unique h2

private lemma abs_partialDeriv_cutoff_le {R : ℝ} (hR : 0 < R) {B : ℝ}
    (hB : ∀ t, |deriv bump1D t| ≤ B) (i : Fin 3) (x : ℝ³) :
    |partialDeriv i (cutoff R) x| ≤ B / R := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hb_abs : ∀ t : ℝ, |bump1D t| ≤ 1 := fun t => by
    rw [abs_of_nonneg bump1D.nonneg]; exact bump1D.le_one
  match i with
  | 0 =>
    rw [partialDeriv_cutoff_0, abs_mul, abs_mul, abs_div, abs_of_pos hR]
    calc |deriv bump1D (x 0 / R)| / R * |bump1D (x 1 / R)| * |bump1D (x 2 / R)|
        ≤ (B / R) * 1 * 1 := by
          apply mul_le_mul _ (hb_abs _) (abs_nonneg _) (mul_nonneg (div_nonneg hB0 (le_of_lt hR)) zero_le_one)
          exact mul_le_mul (div_le_div_of_nonneg_right (hB _) (le_of_lt hR)) (hb_abs _) (abs_nonneg _) (div_nonneg hB0 (le_of_lt hR))
      _ = B / R := by ring
  | 1 =>
    rw [partialDeriv_cutoff_1, abs_mul, abs_mul, abs_div, abs_of_pos hR]
    calc |bump1D (x 0 / R)| * (|deriv bump1D (x 1 / R)| / R) * |bump1D (x 2 / R)|
        ≤ 1 * (B / R) * 1 := by
          apply mul_le_mul _ (hb_abs _) (abs_nonneg _) (mul_nonneg zero_le_one (div_nonneg hB0 (le_of_lt hR)))
          exact mul_le_mul (hb_abs _) (div_le_div_of_nonneg_right (hB _) (le_of_lt hR)) (div_nonneg (abs_nonneg _) (le_of_lt hR)) zero_le_one
      _ = B / R := by ring
  | 2 =>
    rw [partialDeriv_cutoff_2, abs_mul, abs_mul, abs_div, abs_of_pos hR]
    calc |bump1D (x 0 / R)| * |bump1D (x 1 / R)| * (|deriv bump1D (x 2 / R)| / R)
        ≤ 1 * 1 * (B / R) := by
          apply mul_le_mul _ (div_le_div_of_nonneg_right (hB _) (le_of_lt hR)) (div_nonneg (abs_nonneg _) (le_of_lt hR)) (mul_nonneg zero_le_one zero_le_one)
          exact mul_le_mul (hb_abs _) (hb_abs _) (abs_nonneg _) zero_le_one
      _ = B / R := by ring

private lemma partialDeriv_cutoff_eq_zero_of_mem_cube {R : ℝ} (hR : 0 < R) (i : Fin 3) {x : ℝ³}
    (hx : x ∈ cube3 (-R) R (-R) R (-R) R) : partialDeriv i (cutoff R) x = 0 := by
  have hdiv : ∀ j : Fin 3, |x j / R| ≤ 1 := by
    intro j
    rw [abs_div, abs_of_pos hR, div_le_one hR, abs_le]
    fin_cases j
    · exact hx.1
    · exact hx.2.1
    · exact hx.2.2
  match i with
  | 0 => rw [partialDeriv_cutoff_0, deriv_bump1D_eq_zero_of_abs_le_one (hdiv 0)]; simp
  | 1 => rw [partialDeriv_cutoff_1, deriv_bump1D_eq_zero_of_abs_le_one (hdiv 1)]; simp
  | 2 => rw [partialDeriv_cutoff_2, deriv_bump1D_eq_zero_of_abs_le_one (hdiv 2)]; simp

private lemma integral_cutoff_mul_eq_setIntegral {R : ℝ} (hR : 0 < R) (g : ℝ³ → ℝ) :
    (∫ x in cube3 (-(2 * R)) (2 * R) (-(2 * R)) (2 * R) (-(2 * R)) (2 * R), cutoff R x * g x) =
      ∫ x : ℝ³, cutoff R x * g x := by
  let Q := cube3 (-(2 * R)) (2 * R) (-(2 * R)) (2 * R) (-(2 * R)) (2 * R)
  rw [← integral_indicator (measurableSet_cube3 _ _ _ _ _ _)]
  congr 1; funext x
  by_cases hx : x ∈ Q
  · exact Set.indicator_of_mem hx _
  · rw [Set.indicator_of_notMem hx]
    have hex : ∃ i : Fin 3, 2 * R ≤ |x i| := by
      by_contra hall; push Not at hall
      apply hx
      refine ⟨abs_le.mp (le_of_lt (hall 0)), abs_le.mp (le_of_lt (hall 1)), abs_le.mp (le_of_lt (hall 2))⟩
    obtain ⟨i, hi⟩ := hex
    rw [cutoff_eq_zero_of_abs_ge hR hi, zero_mul]

private lemma tendsto_integral_cutoff_mul {f : ℝ³ → ℝ} (hf : Integrable f volume) :
    Tendsto (fun n : ℕ =>
      ∫ x in cube3 (-(2 * ((n : ℝ) + 1))) (2 * ((n : ℝ) + 1)) (-(2 * ((n : ℝ) + 1)))
        (2 * ((n : ℝ) + 1)) (-(2 * ((n : ℝ) + 1))) (2 * ((n : ℝ) + 1)),
        cutoff ((n : ℝ) + 1) x * f x)
      atTop (𝓝 (∫ x : ℝ³, f x)) := by
  have heq : (fun n : ℕ =>
      ∫ x in cube3 (-(2 * ((n : ℝ) + 1))) (2 * ((n : ℝ) + 1)) (-(2 * ((n : ℝ) + 1)))
        (2 * ((n : ℝ) + 1)) (-(2 * ((n : ℝ) + 1))) (2 * ((n : ℝ) + 1)),
        cutoff ((n : ℝ) + 1) x * f x) =
      fun n : ℕ => ∫ x : ℝ³, cutoff ((n : ℝ) + 1) x * f x :=
    funext fun n => integral_cutoff_mul_eq_setIntegral (by positivity) f
  rw [heq]
  apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
  · intro n
    exact ((contDiff_cutoff ((n : ℝ) + 1)).continuous.aestronglyMeasurable).mul hf.aestronglyMeasurable
  · exact hf.norm
  · intro n
    refine Filter.Eventually.of_forall fun x => ?_
    rw [norm_mul, Real.norm_of_nonneg (cutoff_nonneg _ _)]
    calc cutoff ((n : ℝ) + 1) x * ‖f x‖ ≤ 1 * ‖f x‖ :=
          mul_le_mul_of_nonneg_right (cutoff_le_one _ _) (norm_nonneg _)
      _ = ‖f x‖ := one_mul _
  · refine Filter.Eventually.of_forall fun x => ?_
    apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_ge_atTop (⌈max (|x 0|) (max (|x 1|) (|x 2|))⌉₊)] with n hn
    have hR : 0 < (n : ℝ) + 1 := by positivity
    have hle : max (|x 0|) (max (|x 1|) (|x 2|)) ≤ (n : ℝ) + 1 := by
      have h1 := Nat.le_ceil (max (|x 0|) (max (|x 1|) (|x 2|)))
      have h2 : (⌈max (|x 0|) (max (|x 1|) (|x 2|))⌉₊ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    have hx : x ∈ cube3 (-((n : ℝ) + 1)) ((n : ℝ) + 1) (-((n : ℝ) + 1)) ((n : ℝ) + 1)
        (-((n : ℝ) + 1)) ((n : ℝ) + 1) :=
      ⟨abs_le.mp (le_trans (le_max_left _ _) hle),
       abs_le.mp (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hle),
       abs_le.mp (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hle)⟩
    rw [cutoff_eq_one_of_mem_cube hR hx, one_mul]

private lemma tendsto_tail_integral_zero {f : ℝ³ → ℝ} (hf : Integrable f volume)
    (hf0 : ∀ x, 0 ≤ f x) :
    Tendsto (fun n : ℕ =>
      ∫ x in (cube3 (-((n : ℝ) + 1)) ((n : ℝ) + 1) (-((n : ℝ) + 1)) ((n : ℝ) + 1)
        (-((n : ℝ) + 1)) ((n : ℝ) + 1))ᶜ, f x)
      atTop (𝓝 0) := by
  have heq : (fun n : ℕ =>
      ∫ x in (cube3 (-((n : ℝ) + 1)) ((n : ℝ) + 1) (-((n : ℝ) + 1)) ((n : ℝ) + 1)
        (-((n : ℝ) + 1)) ((n : ℝ) + 1))ᶜ, f x) =
      fun n : ℕ => ∫ x : ℝ³,
        (cube3 (-((n : ℝ) + 1)) ((n : ℝ) + 1) (-((n : ℝ) + 1)) ((n : ℝ) + 1)
          (-((n : ℝ) + 1)) ((n : ℝ) + 1))ᶜ.indicator f x :=
    funext fun n => (integral_indicator (measurableSet_cube3 _ _ _ _ _ _).compl).symm
  rw [heq, show (0 : ℝ) = ∫ _ : ℝ³, (0 : ℝ) by simp]
  apply tendsto_integral_of_dominated_convergence f
  · intro n
    exact hf.aestronglyMeasurable.indicator (measurableSet_cube3 _ _ _ _ _ _).compl
  · exact hf
  · intro n
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ (cube3 (-((n : ℝ) + 1)) ((n : ℝ) + 1) (-((n : ℝ) + 1)) ((n : ℝ) + 1)
        (-((n : ℝ) + 1)) ((n : ℝ) + 1))ᶜ
    · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (hf0 x)]
    · rw [Set.indicator_of_notMem hx, norm_zero]; exact hf0 x
  · refine Filter.Eventually.of_forall fun x => ?_
    apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_ge_atTop (⌈max (|x 0|) (max (|x 1|) (|x 2|))⌉₊)] with n hn
    have hle : max (|x 0|) (max (|x 1|) (|x 2|)) ≤ (n : ℝ) + 1 := by
      have h1 := Nat.le_ceil (max (|x 0|) (max (|x 1|) (|x 2|)))
      have h2 : (⌈max (|x 0|) (max (|x 1|) (|x 2|))⌉₊ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    have hx : x ∈ cube3 (-((n : ℝ) + 1)) ((n : ℝ) + 1) (-((n : ℝ) + 1)) ((n : ℝ) + 1)
        (-((n : ℝ) + 1)) ((n : ℝ) + 1) :=
      ⟨abs_le.mp (le_trans (le_max_left _ _) hle),
       abs_le.mp (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hle),
       abs_le.mp (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hle)⟩
    exact (Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx) f).symm

private lemma partialDeriv_mul {f g : ℝ³ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin 3) (x : ℝ³) :
    partialDeriv i (fun y => f y * g y) x =
      partialDeriv i f x * g x + f x * partialDeriv i g x := by
  unfold partialDeriv
  rw [fderiv_fun_mul (hf x) (hg x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma partialDeriv_inner {u v : ℝ³ → ℝ³} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (i : Fin 3) (x : ℝ³) :
    partialDeriv i (fun y => ⟪u y, v y⟫_ℝ) x =
      ⟪partialDeriv i u x, v x⟫_ℝ + ⟪u x, partialDeriv i v x⟫_ℝ := by
  unfold partialDeriv
  have h := (HasFDerivAt.inner ℝ (hu x).hasFDerivAt (hv x).hasFDerivAt).fderiv
  rw [h]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply]
  rw [real_inner_comm (v x) _]
  ring

private lemma partialDeriv_coord {u : ℝ³ → ℝ³} (hu : Differentiable ℝ u) (i j : Fin 3) (x : ℝ³) :
    partialDeriv i (fun y => u y j) x = partialDeriv i u x j := by
  unfold partialDeriv
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x (hu x).hasFDerivAt).fderiv
  have hfun : ((EuclideanSpace.proj (𝕜 := ℝ) j : ℝ³ →L[ℝ] ℝ) ∘ u) = fun y => u y j := rfl
  rw [hfun] at h
  rw [h]; rfl

private lemma partialDeriv_sub_const (f : ℝ³ → ℝ) (c : ℝ) (i : Fin 3) (x : ℝ³) :
    partialDeriv i (fun y => f y - c) x = partialDeriv i f x := by
  unfold partialDeriv
  rw [fderiv_sub_const]

private lemma abs_coord_le_norm (v : ℝ³) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i

private lemma continuous_gradient_of_contDiff {P : ℝ³ → ℝ} (hP : ContDiff ℝ ∞ P) :
    Continuous (gradient P) :=
  (InnerProductSpace.toDual ℝ ℝ³).symm.continuous.comp (contDiff_fderiv_infty hP).continuous

private lemma helmholtz_orthogonality {w : ℝ³ → ℝ³} {P : ℝ³ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hP : ContDiff ℝ ∞ P)
    (hdiv : ∀ x, ∇⬝ w x = 0)
    (hwL2 : Integrable (fun x => ‖w x‖ ^ 2) volume)
    (hPL2 : Integrable (fun x => ‖gradient P x‖ ^ 2) volume) :
    (∫ x : ℝ³, ⟪w x, gradient P x⟫_ℝ) = 0 := by
  obtain ⟨B, hBpos, hB⟩ := exists_deriv_bump1D_bound
  have hw_diff : Differentiable ℝ w := hw.differentiable (by simp)
  have hP_diff : Differentiable ℝ P := hP.differentiable (by simp)
  have hgrad_cont : Continuous (gradient P) := continuous_gradient_of_contDiff hP
  have hint_inner : Integrable (fun x => ⟪w x, gradient P x⟫_ℝ) volume :=
    integrable_inner_of_sq hw.continuous hgrad_cont hwL2 hPL2
  have hstep : ∀ n : ℕ,
      let R : ℝ := (n : ℝ) + 1
      let L : ℝ := 2 * R
      let Q := cube3 (-L) L (-L) L (-L) L
      let Q1 := cube3 (-R) R (-R) R (-R) R
      |∫ x in Q, cutoff R x * ⟪w x, gradient P x⟫_ℝ| ≤
        (3 * B * Real.sqrt 48 * Real.sqrt (∫ x : ℝ³, ‖gradient P x‖ ^ 2)) *
          Real.sqrt (∫ x in Q1ᶜ, ‖w x‖ ^ 2) := by
    intro n R L Q Q1
    have hR : 0 < R := by positivity
    have hL : 0 < L := by positivity
    let c : ℝ := (∫ y in Q, P y) / (2 * L) ^ 3
    let PR : ℝ³ → ℝ := fun y => P y - c
    have hPR_cd : ContDiff ℝ ∞ PR := hP.sub contDiff_const
    have hPR_diff : Differentiable ℝ PR := hPR_cd.differentiable (by simp)
    have hcut_cd : ContDiff ℝ ∞ (cutoff R) := contDiff_cutoff R
    have hcut_diff : Differentiable ℝ (cutoff R) := hcut_cd.differentiable (by simp)
    have hQ_cp : IsCompact Q := isCompact_cube3 (-L) L (-L) L (-L) L
    have hQ_meas : MeasurableSet Q := measurableSet_cube3 (-L) L (-L) L (-L) L
    have hQ1_meas : MeasurableSet Q1 := measurableSet_cube3 (-R) R (-R) R (-R) R
    have hzero_i : ∀ i : Fin 3,
        (∫ x in Q, partialDeriv i (fun y => cutoff R y * PR y * w y i) x) = 0 := by
      intro i
      have hhi : ContDiff ℝ ∞ (fun y => cutoff R y * PR y * w y i) :=
        (hcut_cd.mul hPR_cd).mul ((contDiff_proj_R3 i).comp hw)
      apply integral_partialDeriv_cube_eq_zero hL hhi
      intro x hx
      rcases hx with h0 | h1 | h2
      · rw [cutoff_eq_zero_of_abs_ge hR (i := 0) (by linarith), zero_mul, zero_mul]
      · rw [cutoff_eq_zero_of_abs_ge hR (i := 1) (by linarith), zero_mul, zero_mul]
      · rw [cutoff_eq_zero_of_abs_ge hR (i := 2) (by linarith), zero_mul, zero_mul]
    have hpt_expand : ∀ x : ℝ³,
        (∑ i : Fin 3, partialDeriv i (fun y => cutoff R y * PR y * w y i) x) =
          cutoff R x * ⟪w x, gradient P x⟫_ℝ +
            PR x * ∑ i : Fin 3, partialDeriv i (cutoff R) x * w x i := by
      intro x
      have hterm : ∀ i : Fin 3,
          partialDeriv i (fun y => cutoff R y * PR y * w y i) x =
            PR x * (partialDeriv i (cutoff R) x * w x i) +
              cutoff R x * (w x i * partialDeriv i P x) +
              cutoff R x * PR x * partialDeriv i w x i := by
        intro i
        have hwi_diff : Differentiable ℝ (fun y => w y i) :=
          ((contDiff_proj_R3 i).comp hw).differentiable (by simp)
        have hcp_diff : Differentiable ℝ (fun y => cutoff R y * PR y) :=
          (hcut_cd.mul hPR_cd).differentiable (by simp)
        rw [partialDeriv_mul hcp_diff hwi_diff i x,
          partialDeriv_mul hcut_diff hPR_diff i x, partialDeriv_sub_const P c i x,
          partialDeriv_coord hw_diff i i x]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hdiv0 : (∑ i : Fin 3, partialDeriv i w x i) = 0 := by
        rw [← divergence_eq_sum_partialDeriv w x]; exact hdiv x
      rw [hdiv0, mul_zero, add_zero, inner_gradient_eq_sum_partialDeriv, add_comm]
    have hcont_i : ∀ i : Fin 3, Continuous (partialDeriv i (fun y => cutoff R y * PR y * w y i)) :=
      fun i => ((contDiff_fderiv_infty ((hcut_cd.mul hPR_cd).mul ((contDiff_proj_R3 i).comp hw))).clm_apply contDiff_const).continuous
    have hsum_zero : (∫ x in Q, ∑ i : Fin 3, partialDeriv i (fun y => cutoff R y * PR y * w y i) x) = 0 := by
      rw [integral_finsetSum _ (fun i _ => (hcont_i i).continuousOn.integrableOn_compact hQ_cp)]
      simp [hzero_i]
    have hcont_A : Continuous (fun x => cutoff R x * ⟪w x, gradient P x⟫_ℝ) :=
      hcut_cd.continuous.mul (hw.continuous.inner hgrad_cont)
    have hcont_B : Continuous (fun x => PR x * ∑ i : Fin 3, partialDeriv i (cutoff R) x * w x i) := by
      refine hPR_cd.continuous.mul (continuous_finsetSum _ fun i _ => ?_)
      exact (((contDiff_fderiv_infty hcut_cd).clm_apply contDiff_const).continuous).mul
        ((contDiff_proj_R3 i).continuous.comp hw.continuous)
    have hIBP : (∫ x in Q, cutoff R x * ⟪w x, gradient P x⟫_ℝ) =
        - (∫ x in Q, PR x * ∑ i : Fin 3, partialDeriv i (cutoff R) x * w x i) := by
      have hadd := integral_fun_add
        (hcont_A.continuousOn.integrableOn_compact (μ := volume) hQ_cp)
        (hcont_B.continuousOn.integrableOn_compact (μ := volume) hQ_cp)
      have heq0 : (∫ x in Q, cutoff R x * ⟪w x, gradient P x⟫_ℝ +
          PR x * ∑ i : Fin 3, partialDeriv i (cutoff R) x * w x i) = 0 := by
        simpa [hpt_expand] using hsum_zero
      linarith
    rw [hIBP, abs_neg]
    let g_tail : ℝ³ → ℝ := Q1ᶜ.indicator (fun y => ‖w y‖)
    have hpt_bd : ∀ x ∈ Q,
        |PR x * ∑ i : Fin 3, partialDeriv i (cutoff R) x * w x i| ≤
          (3 * B / R) * (|PR x| * g_tail x) := by
      intro x _
      rw [abs_mul]
      by_cases hx1 : x ∈ Q1
      · have hs0 : (∑ i : Fin 3, partialDeriv i (cutoff R) x * w x i) = 0 := by
          apply Finset.sum_eq_zero; intro i _
          rw [partialDeriv_cutoff_eq_zero_of_mem_cube hR i hx1, zero_mul]
        rw [hs0, abs_zero, mul_zero]
        have hg0 : g_tail x = 0 := Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx1) _
        rw [hg0, mul_zero, mul_zero]
      · have hg : g_tail x = ‖w x‖ := Set.indicator_of_mem hx1 _
        rw [hg]
        have hsum_le : |∑ i : Fin 3, partialDeriv i (cutoff R) x * w x i| ≤ (3 * B / R) * ‖w x‖ := by
          calc |∑ i : Fin 3, partialDeriv i (cutoff R) x * w x i|
              ≤ ∑ i : Fin 3, |partialDeriv i (cutoff R) x * w x i| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i : Fin 3, (B / R) * ‖w x‖ := by
                apply Finset.sum_le_sum; intro i _
                rw [abs_mul]
                exact mul_le_mul (abs_partialDeriv_cutoff_le hR hB i x)
                  (abs_coord_le_norm (w x) i) (abs_nonneg _) (div_nonneg (le_of_lt hBpos) (le_of_lt hR))
            _ = (3 * B / R) * ‖w x‖ := by simp; ring
        have h1 := mul_le_mul_of_nonneg_left hsum_le (abs_nonneg (PR x))
        linarith
    have hPR_sq_int : IntegrableOn (fun x => (PR x) ^ 2) Q volume :=
      (hPR_cd.continuous.pow 2).continuousOn.integrableOn_compact hQ_cp
    have hg_sq_int : IntegrableOn (fun x => (g_tail x) ^ 2) Q volume := by
      have heq_sq : (fun x => (g_tail x) ^ 2) = Q1ᶜ.indicator (fun x => ‖w x‖ ^ 2) := by
        funext x; by_cases hx : x ∈ Q1ᶜ <;> simp [g_tail, hx]
      rw [heq_sq]
      exact (hwL2.indicator hQ1_meas.compl).integrableOn
    have hprod_int : IntegrableOn (fun x => |PR x| * g_tail x) Q volume := by
      apply Integrable.mono' ((hPR_sq_int.add hg_sq_int).const_mul (1 / 2))
      · exact (hPR_cd.continuous.abs.aestronglyMeasurable.restrict).mul
          ((hw.continuous.norm.aestronglyMeasurable.indicator hQ1_meas.compl).restrict)
      · refine Filter.Eventually.of_forall fun x => ?_
        have hg0 : 0 ≤ g_tail x := Set.indicator_nonneg (fun _ _ => norm_nonneg _) x
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hg0)]
        have hsq : 0 ≤ (|PR x| - g_tail x) ^ 2 := sq_nonneg _
        have habs2 : |PR x| ^ 2 = (PR x) ^ 2 := sq_abs _
        simp only [Pi.add_apply]; nlinarith
    have hcs_Q : (∫ x in Q, |PR x| * g_tail x) ≤
        Real.sqrt (∫ x in Q, (PR x) ^ 2) * Real.sqrt (∫ x in Q, (g_tail x) ^ 2) := by
      let f1 : ℝ³ → ℝ := Q.indicator (fun x => |PR x|)
      let g1 : ℝ³ → ℝ := Q.indicator g_tail
      have hf1_sq : (fun x => (f1 x) ^ 2) = Q.indicator (fun x => (PR x) ^ 2) := by
        funext x; by_cases hx : x ∈ Q <;> simp [f1, hx, sq_abs]
      have hg1_sq : (fun x => (g1 x) ^ 2) = Q.indicator (fun x => (g_tail x) ^ 2) := by
        funext x; by_cases hx : x ∈ Q <;> simp [g1, hx]
      have hfg1 : (fun x => f1 x * g1 x) = Q.indicator (fun x => |PR x| * g_tail x) := by
        funext x; by_cases hx : x ∈ Q <;> simp [f1, g1, hx]
      have hcs := cauchy_schwarz_R3
        (by rw [hf1_sq]; exact (integrable_indicator_iff hQ_meas).mpr hPR_sq_int)
        (by rw [hg1_sq]; exact (integrable_indicator_iff hQ_meas).mpr hg_sq_int)
        (by rw [hfg1]; exact (integrable_indicator_iff hQ_meas).mpr hprod_int)
      rw [hf1_sq, hg1_sq, hfg1, integral_indicator hQ_meas, integral_indicator hQ_meas,
        integral_indicator hQ_meas] at hcs
      rw [← Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
      exact Real.le_sqrt_of_sq_le hcs
    have hpoin : (∫ x in Q, (PR x) ^ 2) ≤ 48 * R ^ 2 * ∫ x : ℝ³, ‖gradient P x‖ ^ 2 := by
      have hp := cube_poincare hL hP
      have hset : (∫ x in Q, ‖gradient P x‖ ^ 2) ≤ ∫ x : ℝ³, ‖gradient P x‖ ^ 2 :=
        setIntegral_le_integral hPL2 (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      have hL2 : 12 * L ^ 2 = 48 * R ^ 2 := by simp only [L]; ring
      rw [hL2] at hp
      exact hp.trans (mul_le_mul_of_nonneg_left hset (by positivity))
    have htail_le : (∫ x in Q, (g_tail x) ^ 2) ≤ ∫ x in Q1ᶜ, ‖w x‖ ^ 2 := by
      have heq_sq : (fun x => (g_tail x) ^ 2) = Q1ᶜ.indicator (fun x => ‖w x‖ ^ 2) := by
        funext x; by_cases hx : x ∈ Q1ᶜ <;> simp [g_tail, hx]
      rw [heq_sq, ← integral_indicator hQ1_meas.compl]
      exact setIntegral_le_integral (hwL2.indicator hQ1_meas.compl)
        (Filter.Eventually.of_forall fun x => Set.indicator_nonneg (fun _ _ => sq_nonneg _) x)
    have hsqrt_poin : Real.sqrt (∫ x in Q, (PR x) ^ 2) ≤
        Real.sqrt 48 * R * Real.sqrt (∫ x : ℝ³, ‖gradient P x‖ ^ 2) := by
      calc Real.sqrt (∫ x in Q, (PR x) ^ 2)
          ≤ Real.sqrt (48 * R ^ 2 * ∫ x : ℝ³, ‖gradient P x‖ ^ 2) := Real.sqrt_le_sqrt hpoin
        _ = Real.sqrt (48 * R ^ 2) * Real.sqrt (∫ x : ℝ³, ‖gradient P x‖ ^ 2) :=
            Real.sqrt_mul (by positivity) _
        _ = Real.sqrt 48 * Real.sqrt (R ^ 2) * Real.sqrt (∫ x : ℝ³, ‖gradient P x‖ ^ 2) := by
            rw [Real.sqrt_mul (by norm_num)]
        _ = Real.sqrt 48 * R * Real.sqrt (∫ x : ℝ³, ‖gradient P x‖ ^ 2) := by
            rw [Real.sqrt_sq (le_of_lt hR)]
    calc |∫ x in Q, PR x * ∑ i : Fin 3, partialDeriv i (cutoff R) x * w x i|
        ≤ ∫ x in Q, |PR x * ∑ i : Fin 3, partialDeriv i (cutoff R) x * w x i| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x in Q, (3 * B / R) * (|PR x| * g_tail x) :=
          setIntegral_mono_on (hcont_B.abs.continuousOn.integrableOn_compact hQ_cp)
            (hprod_int.const_mul _) hQ_meas hpt_bd
      _ = (3 * B / R) * ∫ x in Q, |PR x| * g_tail x := integral_const_mul _ _
      _ ≤ (3 * B / R) * (Real.sqrt (∫ x in Q, (PR x) ^ 2) * Real.sqrt (∫ x in Q, (g_tail x) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs_Q (by positivity)
      _ ≤ (3 * B / R) * ((Real.sqrt 48 * R * Real.sqrt (∫ x : ℝ³, ‖gradient P x‖ ^ 2)) *
            Real.sqrt (∫ x in Q1ᶜ, ‖w x‖ ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul hsqrt_poin (Real.sqrt_le_sqrt htail_le) (Real.sqrt_nonneg _) (by positivity)
      _ = (3 * B * Real.sqrt 48 * Real.sqrt (∫ x : ℝ³, ‖gradient P x‖ ^ 2)) *
            Real.sqrt (∫ x in Q1ᶜ, ‖w x‖ ^ 2) := by
          field_simp [ne_of_gt hR]
  have hlhs : Tendsto (fun n : ℕ =>
      |∫ x in cube3 (-(2 * ((n : ℝ) + 1))) (2 * ((n : ℝ) + 1)) (-(2 * ((n : ℝ) + 1)))
        (2 * ((n : ℝ) + 1)) (-(2 * ((n : ℝ) + 1))) (2 * ((n : ℝ) + 1)),
        cutoff ((n : ℝ) + 1) x * ⟪w x, gradient P x⟫_ℝ|)
      atTop (𝓝 |∫ x : ℝ³, ⟪w x, gradient P x⟫_ℝ|) :=
    (tendsto_integral_cutoff_mul hint_inner).abs
  have hrhs : Tendsto (fun n : ℕ =>
      (3 * B * Real.sqrt 48 * Real.sqrt (∫ x : ℝ³, ‖gradient P x‖ ^ 2)) *
        Real.sqrt (∫ x in (cube3 (-((n : ℝ) + 1)) ((n : ℝ) + 1) (-((n : ℝ) + 1)) ((n : ℝ) + 1)
          (-((n : ℝ) + 1)) ((n : ℝ) + 1))ᶜ, ‖w x‖ ^ 2))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ =>
        Real.sqrt (∫ x in (cube3 (-((n : ℝ) + 1)) ((n : ℝ) + 1) (-((n : ℝ) + 1)) ((n : ℝ) + 1)
          (-((n : ℝ) + 1)) ((n : ℝ) + 1))ᶜ, ‖w x‖ ^ 2))
        atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp
        (tendsto_tail_integral_zero hwL2 (fun _ => sq_nonneg _))
    simpa [Real.sqrt_zero] using h0.const_mul (3 * B * Real.sqrt 48 * Real.sqrt (∫ x : ℝ³, ‖gradient P x‖ ^ 2))
  have hle0 : |∫ x : ℝ³, ⟪w x, gradient P x⟫_ℝ| ≤ 0 :=
    le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall hstep)
  exact abs_nonpos_iff.mp hle0

private lemma laplacian_dissipative {v : ℝ³ → ℝ³} (hv : ContDiff ℝ ∞ v)
    (hv0 : Integrable (fun x => ‖v x‖ ^ 2) volume)
    (hv1 : Integrable (fun x => ‖iteratedFDeriv ℝ 1 v x‖ ^ 2) volume)
    (hv2 : Integrable (fun x => ‖iteratedFDeriv ℝ 2 v x‖ ^ 2) volume) :
    (∫ x : ℝ³, ⟪v x, Δ v x⟫_ℝ) ≤ 0 := by
  obtain ⟨B, hBpos, hB⟩ := exists_deriv_bump1D_bound
  have hv_diff : Differentiable ℝ v := hv.differentiable (by simp)
  have hp_cd : ∀ i : Fin 3, ContDiff ℝ ∞ (partialDeriv i v) :=
    fun i => (contDiff_fderiv_infty hv).clm_apply contDiff_const
  have hp_diff : ∀ i : Fin 3, Differentiable ℝ (partialDeriv i v) :=
    fun i => (hp_cd i).differentiable (by simp)
  have hlap_cont : Continuous (Δ v) := by
    have heq : Δ v = fun x => ∑ i : Fin 3, partialDeriv i (partialDeriv i v) x :=
      funext fun x => laplacian_eq_sum_partialDeriv2 hv x
    rw [heq]
    exact continuous_finsetSum _ fun i _ => ((contDiff_fderiv_infty (hp_cd i)).clm_apply contDiff_const).continuous
  have hlap_L2 : Integrable (fun x => ‖Δ v x‖ ^ 2) volume := by
    apply Integrable.mono' (hv2.const_mul 9) (hlap_cont.norm.pow 2).aestronglyMeasurable
    refine Filter.Eventually.of_forall fun x => ?_
    change ‖‖Δ v x‖ ^ 2‖ ≤ 9 * ‖iteratedFDeriv ℝ 2 v x‖ ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hbd : ‖Δ v x‖ ≤ 3 * ‖iteratedFDeriv ℝ 2 v x‖ := by
      rw [laplacian_eq_sum_partialDeriv2 hv x]
      calc ‖∑ i : Fin 3, partialDeriv i (partialDeriv i v) x‖
          ≤ ∑ i : Fin 3, ‖partialDeriv i (partialDeriv i v) x‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin 3, ‖iteratedFDeriv ℝ 2 v x‖ :=
            Finset.sum_le_sum fun i _ => norm_partialDeriv2_le i i hv x
        _ = 3 * ‖iteratedFDeriv ℝ 2 v x‖ := by simp
    nlinarith [norm_nonneg (Δ v x), norm_nonneg (iteratedFDeriv ℝ 2 v x)]
  have hint_vΔ : Integrable (fun x => ⟪v x, Δ v x⟫_ℝ) volume :=
    integrable_inner_of_sq hv.continuous hlap_cont hv0 hlap_L2
  have hstep : ∀ n : ℕ,
      let R : ℝ := (n : ℝ) + 1
      let L : ℝ := 2 * R
      let Q := cube3 (-L) L (-L) L (-L) L
      (∫ x in Q, cutoff R x * ⟪v x, Δ v x⟫_ℝ) ≤
        (3 * B / R) * (Real.sqrt (∫ x : ℝ³, ‖v x‖ ^ 2) *
          Real.sqrt (∫ x : ℝ³, ‖iteratedFDeriv ℝ 1 v x‖ ^ 2)) := by
    intro n R L Q
    have hR : 0 < R := by positivity
    have hL : 0 < L := by positivity
    have hcut_cd : ContDiff ℝ ∞ (cutoff R) := contDiff_cutoff R
    have hcut_diff : Differentiable ℝ (cutoff R) := hcut_cd.differentiable (by simp)
    have hQ_cp : IsCompact Q := isCompact_cube3 (-L) L (-L) L (-L) L
    have hQ_meas : MeasurableSet Q := measurableSet_cube3 (-L) L (-L) L (-L) L
    have hzero_i : ∀ i : Fin 3,
        (∫ x in Q, partialDeriv i (fun y => cutoff R y * ⟪v y, partialDeriv i v y⟫_ℝ) x) = 0 := by
      intro i
      have hhi : ContDiff ℝ ∞ (fun y => cutoff R y * ⟪v y, partialDeriv i v y⟫_ℝ) :=
        hcut_cd.mul (hv.inner ℝ (hp_cd i))
      apply integral_partialDeriv_cube_eq_zero hL hhi
      intro x hx
      rcases hx with h0 | h1 | h2
      · rw [cutoff_eq_zero_of_abs_ge hR (i := 0) (by linarith), zero_mul]
      · rw [cutoff_eq_zero_of_abs_ge hR (i := 1) (by linarith), zero_mul]
      · rw [cutoff_eq_zero_of_abs_ge hR (i := 2) (by linarith), zero_mul]
    have hpt_expand : ∀ x : ℝ³,
        (∑ i : Fin 3, partialDeriv i (fun y => cutoff R y * ⟪v y, partialDeriv i v y⟫_ℝ) x) =
          (cutoff R x * ⟪v x, Δ v x⟫_ℝ + cutoff R x * ∑ i : Fin 3, ‖partialDeriv i v x‖ ^ 2) +
            ∑ i : Fin 3, partialDeriv i (cutoff R) x * ⟪v x, partialDeriv i v x⟫_ℝ := by
      intro x
      have hterm : ∀ i : Fin 3,
          partialDeriv i (fun y => cutoff R y * ⟪v y, partialDeriv i v y⟫_ℝ) x =
            cutoff R x * ⟪v x, partialDeriv i (partialDeriv i v) x⟫_ℝ +
              cutoff R x * ‖partialDeriv i v x‖ ^ 2 +
              partialDeriv i (cutoff R) x * ⟪v x, partialDeriv i v x⟫_ℝ := by
        intro i
        rw [partialDeriv_mul hcut_diff (hv_diff.inner ℝ (hp_diff i)) i x,
          partialDeriv_inner hv_diff (hp_diff i) i x, real_inner_self_eq_norm_sq]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← inner_sum]
      rw [← laplacian_eq_sum_partialDeriv2 hv x]
    have hcont_i : ∀ i : Fin 3, Continuous (partialDeriv i (fun y => cutoff R y * ⟪v y, partialDeriv i v y⟫_ℝ)) :=
      fun i => ((contDiff_fderiv_infty (hcut_cd.mul (hv.inner ℝ (hp_cd i)))).clm_apply contDiff_const).continuous
    have hsum_zero : (∫ x in Q, ∑ i : Fin 3, partialDeriv i (fun y => cutoff R y * ⟪v y, partialDeriv i v y⟫_ℝ) x) = 0 := by
      rw [integral_finsetSum _ (fun i _ => (hcont_i i).continuousOn.integrableOn_compact hQ_cp)]
      simp [hzero_i]
    have hA : IntegrableOn (fun x => cutoff R x * ⟪v x, Δ v x⟫_ℝ) Q volume :=
      (hcut_cd.continuous.mul (hv.continuous.inner hlap_cont)).continuousOn.integrableOn_compact hQ_cp
    have hB_int : IntegrableOn (fun x => cutoff R x * ∑ i : Fin 3, ‖partialDeriv i v x‖ ^ 2) Q volume :=
      (hcut_cd.continuous.mul (continuous_finsetSum _ fun i _ => (hp_cd i).continuous.norm.pow 2)).continuousOn.integrableOn_compact hQ_cp
    have hC_int : IntegrableOn (fun x => ∑ i : Fin 3, partialDeriv i (cutoff R) x * ⟪v x, partialDeriv i v x⟫_ℝ) Q volume :=
      (continuous_finsetSum _ fun i _ =>
        (((contDiff_fderiv_infty hcut_cd).clm_apply contDiff_const).continuous).mul
          (hv.continuous.inner (hp_cd i).continuous)).continuousOn.integrableOn_compact hQ_cp
    have hAB_int : IntegrableOn (fun x => cutoff R x * ⟪v x, Δ v x⟫_ℝ +
        cutoff R x * ∑ i : Fin 3, ‖partialDeriv i v x‖ ^ 2) Q volume := hA.add hB_int
    have hIBP : (∫ x in Q, cutoff R x * ⟪v x, Δ v x⟫_ℝ) +
        (∫ x in Q, cutoff R x * ∑ i : Fin 3, ‖partialDeriv i v x‖ ^ 2) +
        (∫ x in Q, ∑ i : Fin 3, partialDeriv i (cutoff R) x * ⟪v x, partialDeriv i v x⟫_ℝ) = 0 := by
      rw [← integral_fun_add hA hB_int, ← integral_fun_add hAB_int hC_int]
      simpa [hpt_expand] using hsum_zero
    have hB_nn : 0 ≤ ∫ x in Q, cutoff R x * ∑ i : Fin 3, ‖partialDeriv i v x‖ ^ 2 :=
      integral_nonneg fun x => mul_nonneg (cutoff_nonneg R x)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hC_bd : |∫ x in Q, ∑ i : Fin 3, partialDeriv i (cutoff R) x * ⟪v x, partialDeriv i v x⟫_ℝ| ≤
        (3 * B / R) * (Real.sqrt (∫ x : ℝ³, ‖v x‖ ^ 2) *
          Real.sqrt (∫ x : ℝ³, ‖iteratedFDeriv ℝ 1 v x‖ ^ 2)) := by
      have hprod_int : Integrable (fun x => ‖v x‖ * ‖iteratedFDeriv ℝ 1 v x‖) volume :=
        integrable_mul_of_sq hv.continuous.norm.aestronglyMeasurable
          (contDiff_iteratedFDeriv_infty hv 1).continuous.norm.aestronglyMeasurable hv0 hv1
      have hcs : (∫ x : ℝ³, ‖v x‖ * ‖iteratedFDeriv ℝ 1 v x‖) ≤
          Real.sqrt (∫ x : ℝ³, ‖v x‖ ^ 2) * Real.sqrt (∫ x : ℝ³, ‖iteratedFDeriv ℝ 1 v x‖ ^ 2) := by
        have h := cauchy_schwarz_R3 hv0 hv1 hprod_int
        rw [← Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
        exact Real.le_sqrt_of_sq_le h
      have hpt : ∀ x ∈ Q,
          |∑ i : Fin 3, partialDeriv i (cutoff R) x * ⟪v x, partialDeriv i v x⟫_ℝ| ≤
            (3 * B / R) * (‖v x‖ * ‖iteratedFDeriv ℝ 1 v x‖) := by
        intro x _
        calc |∑ i : Fin 3, partialDeriv i (cutoff R) x * ⟪v x, partialDeriv i v x⟫_ℝ|
            ≤ ∑ i : Fin 3, |partialDeriv i (cutoff R) x * ⟪v x, partialDeriv i v x⟫_ℝ| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin 3, (B / R) * (‖v x‖ * ‖iteratedFDeriv ℝ 1 v x‖) := by
              apply Finset.sum_le_sum; intro i _
              rw [abs_mul]
              have hinn : |⟪v x, partialDeriv i v x⟫_ℝ| ≤ ‖v x‖ * ‖iteratedFDeriv ℝ 1 v x‖ := by
                calc |⟪v x, partialDeriv i v x⟫_ℝ|
                    ≤ ‖v x‖ * ‖partialDeriv i v x‖ := abs_real_inner_le_norm _ _
                  _ ≤ ‖v x‖ * ‖fderiv ℝ v x‖ :=
                      mul_le_mul_of_nonneg_left (norm_partialDeriv_le i v x) (norm_nonneg _)
                  _ = ‖v x‖ * ‖iteratedFDeriv ℝ 1 v x‖ := by rw [norm_fderiv_eq_iteratedFDeriv_one]
              exact mul_le_mul (abs_partialDeriv_cutoff_le hR hB i x) hinn (abs_nonneg _) (by positivity)
          _ = (3 * B / R) * (‖v x‖ * ‖iteratedFDeriv ℝ 1 v x‖) := by simp; ring
      calc |∫ x in Q, ∑ i : Fin 3, partialDeriv i (cutoff R) x * ⟪v x, partialDeriv i v x⟫_ℝ|
          ≤ ∫ x in Q, |∑ i : Fin 3, partialDeriv i (cutoff R) x * ⟪v x, partialDeriv i v x⟫_ℝ| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x in Q, (3 * B / R) * (‖v x‖ * ‖iteratedFDeriv ℝ 1 v x‖) :=
            setIntegral_mono_on hC_int.abs (hprod_int.const_mul _).integrableOn hQ_meas hpt
        _ = (3 * B / R) * ∫ x in Q, ‖v x‖ * ‖iteratedFDeriv ℝ 1 v x‖ := integral_const_mul _ _
        _ ≤ (3 * B / R) * ∫ x : ℝ³, ‖v x‖ * ‖iteratedFDeriv ℝ 1 v x‖ :=
            mul_le_mul_of_nonneg_left
              (setIntegral_le_integral hprod_int (Filter.Eventually.of_forall fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
              (by positivity)
        _ ≤ (3 * B / R) * (Real.sqrt (∫ x : ℝ³, ‖v x‖ ^ 2) *
              Real.sqrt (∫ x : ℝ³, ‖iteratedFDeriv ℝ 1 v x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
    linarith [neg_abs_le (∫ x in Q, ∑ i : Fin 3, partialDeriv i (cutoff R) x * ⟪v x, partialDeriv i v x⟫_ℝ)]
  have hlhs := tendsto_integral_cutoff_mul hint_vΔ
  have hrhs : Tendsto (fun n : ℕ =>
      (3 * B / ((n : ℝ) + 1)) * (Real.sqrt (∫ x : ℝ³, ‖v x‖ ^ 2) *
        Real.sqrt (∫ x : ℝ³, ‖iteratedFDeriv ℝ 1 v x‖ ^ 2))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have heq : (fun n : ℕ =>
        (3 * B / ((n : ℝ) + 1)) * (Real.sqrt (∫ x : ℝ³, ‖v x‖ ^ 2) *
          Real.sqrt (∫ x : ℝ³, ‖iteratedFDeriv ℝ 1 v x‖ ^ 2))) =
        fun n : ℕ => (3 * B * (Real.sqrt (∫ x : ℝ³, ‖v x‖ ^ 2) *
          Real.sqrt (∫ x : ℝ³, ‖iteratedFDeriv ℝ 1 v x‖ ^ 2))) * ((1 : ℝ) / ((n : ℝ) + 1)) := by
      funext n; ring
    rw [heq]
    simpa using hinv.const_mul _
  exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall hstep)

private lemma convection_orthogonal {v : ℝ³ → ℝ³} (hv : ContDiff ℝ ∞ v)
    (hdiv : ∀ x, ∇⬝ v x = 0)
    (hv0 : Integrable (fun x => ‖v x‖ ^ 2) volume)
    (hv1 : Integrable (fun x => ‖iteratedFDeriv ℝ 1 v x‖ ^ 2) volume)
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ x, ‖v x‖ ≤ M) :
    (∫ x : ℝ³, ⟪v x, fderiv ℝ v x (v x)⟫_ℝ) = 0 := by
  obtain ⟨B, hBpos, hB⟩ := exists_deriv_bump1D_bound
  have hv_diff : Differentiable ℝ v := hv.differentiable (by simp)
  have hconv_cont : Continuous (fun x => fderiv ℝ v x (v x)) :=
    ((contDiff_fderiv_infty hv).clm_apply hv).continuous
  have hconv_L2 : Integrable (fun x => ‖fderiv ℝ v x (v x)‖ ^ 2) volume := by
    apply Integrable.mono' (hv1.const_mul (M ^ 2)) (hconv_cont.norm.pow 2).aestronglyMeasurable
    refine Filter.Eventually.of_forall fun x => ?_
    change ‖‖fderiv ℝ v x (v x)‖ ^ 2‖ ≤ M ^ 2 * ‖iteratedFDeriv ℝ 1 v x‖ ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : ‖fderiv ℝ v x (v x)‖ ≤ ‖iteratedFDeriv ℝ 1 v x‖ * M := by
      calc ‖fderiv ℝ v x (v x)‖ ≤ ‖fderiv ℝ v x‖ * ‖v x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖fderiv ℝ v x‖ * M := mul_le_mul_of_nonneg_left (hbd x) (norm_nonneg _)
        _ = ‖iteratedFDeriv ℝ 1 v x‖ * M := by rw [norm_fderiv_eq_iteratedFDeriv_one]
    have h2 : ‖fderiv ℝ v x (v x)‖ ^ 2 ≤ (‖iteratedFDeriv ℝ 1 v x‖ * M) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith [show (‖iteratedFDeriv ℝ 1 v x‖ * M) ^ 2 = M ^ 2 * ‖iteratedFDeriv ℝ 1 v x‖ ^ 2 by ring]
  have hint_conv : Integrable (fun x => ⟪v x, fderiv ℝ v x (v x)⟫_ℝ) volume :=
    integrable_inner_of_sq hv.continuous hconv_cont hv0 hconv_L2
  have hstep : ∀ n : ℕ,
      let R : ℝ := (n : ℝ) + 1
      let L : ℝ := 2 * R
      let Q := cube3 (-L) L (-L) L (-L) L
      |2 * ∫ x in Q, cutoff R x * ⟪v x, fderiv ℝ v x (v x)⟫_ℝ| ≤
        (3 * B * M / R) * ∫ x : ℝ³, ‖v x‖ ^ 2 := by
    intro n R L Q
    have hR : 0 < R := by positivity
    have hL : 0 < L := by positivity
    have hcut_cd : ContDiff ℝ ∞ (cutoff R) := contDiff_cutoff R
    have hcut_diff : Differentiable ℝ (cutoff R) := hcut_cd.differentiable (by simp)
    have hQ_cp : IsCompact Q := isCompact_cube3 (-L) L (-L) L (-L) L
    have hQ_meas : MeasurableSet Q := measurableSet_cube3 (-L) L (-L) L (-L) L
    have hnormsq_cd : ContDiff ℝ ∞ (fun y => ⟪v y, v y⟫_ℝ) := hv.inner ℝ hv
    have hnormsq_diff : Differentiable ℝ (fun y => ⟪v y, v y⟫_ℝ) := hnormsq_cd.differentiable (by simp)
    have hzero_i : ∀ i : Fin 3,
        (∫ x in Q, partialDeriv i (fun y => cutoff R y * v y i * ⟪v y, v y⟫_ℝ) x) = 0 := by
      intro i
      have hhi : ContDiff ℝ ∞ (fun y => cutoff R y * v y i * ⟪v y, v y⟫_ℝ) :=
        (hcut_cd.mul ((contDiff_proj_R3 i).comp hv)).mul hnormsq_cd
      apply integral_partialDeriv_cube_eq_zero hL hhi
      intro x hx
      rcases hx with h0 | h1 | h2
      · rw [cutoff_eq_zero_of_abs_ge hR (i := 0) (by linarith), zero_mul, zero_mul]
      · rw [cutoff_eq_zero_of_abs_ge hR (i := 1) (by linarith), zero_mul, zero_mul]
      · rw [cutoff_eq_zero_of_abs_ge hR (i := 2) (by linarith), zero_mul, zero_mul]
    have hpt_expand : ∀ x : ℝ³,
        (∑ i : Fin 3, partialDeriv i (fun y => cutoff R y * v y i * ⟪v y, v y⟫_ℝ) x) =
          2 * (cutoff R x * ⟪v x, fderiv ℝ v x (v x)⟫_ℝ) +
            (∑ i : Fin 3, partialDeriv i (cutoff R) x * v x i) * ‖v x‖ ^ 2 := by
      intro x
      have hterm : ∀ i : Fin 3,
          partialDeriv i (fun y => cutoff R y * v y i * ⟪v y, v y⟫_ℝ) x =
            (partialDeriv i (cutoff R) x * v x i) * ‖v x‖ ^ 2 +
              cutoff R x * ‖v x‖ ^ 2 * partialDeriv i v x i +
              2 * cutoff R x * ⟪v x, v x i • partialDeriv i v x⟫_ℝ := by
        intro i
        have hvi_diff : Differentiable ℝ (fun y => v y i) :=
          ((contDiff_proj_R3 i).comp hv).differentiable (by simp)
        have hcv_diff : Differentiable ℝ (fun y => cutoff R y * v y i) :=
          (hcut_cd.mul ((contDiff_proj_R3 i).comp hv)).differentiable (by simp)
        rw [partialDeriv_mul hcv_diff hnormsq_diff i x,
          partialDeriv_mul hcut_diff hvi_diff i x, partialDeriv_inner hv_diff hv_diff i x,
          partialDeriv_coord hv_diff i i x,
          real_inner_self_eq_norm_sq, inner_smul_right, real_inner_comm (v x) (partialDeriv i v x)]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← inner_sum]
      have hdiv0 : (∑ i : Fin 3, partialDeriv i v x i) = 0 := by
        rw [← divergence_eq_sum_partialDeriv v x]; exact hdiv x
      rw [hdiv0, mul_zero, add_zero, ← fderiv_apply_eq_sum_partialDeriv v (v x) x]
      ring
    have hcont_i : ∀ i : Fin 3, Continuous (partialDeriv i (fun y => cutoff R y * v y i * ⟪v y, v y⟫_ℝ)) :=
      fun i => ((contDiff_fderiv_infty ((hcut_cd.mul ((contDiff_proj_R3 i).comp hv)).mul hnormsq_cd)).clm_apply contDiff_const).continuous
    have hsum_zero : (∫ x in Q, ∑ i : Fin 3, partialDeriv i (fun y => cutoff R y * v y i * ⟪v y, v y⟫_ℝ) x) = 0 := by
      rw [integral_finsetSum _ (fun i _ => (hcont_i i).continuousOn.integrableOn_compact hQ_cp)]
      exact Finset.sum_eq_zero fun i _ => hzero_i i
    have hA : IntegrableOn (fun x => 2 * (cutoff R x * ⟪v x, fderiv ℝ v x (v x)⟫_ℝ)) Q volume :=
      (continuous_const.mul (hcut_cd.continuous.mul (hv.continuous.inner hconv_cont))).continuousOn.integrableOn_compact hQ_cp
    have hB_cont : Continuous (fun x => (∑ i : Fin 3, partialDeriv i (cutoff R) x * v x i) * ‖v x‖ ^ 2) :=
      (continuous_finsetSum _ fun i _ =>
        (((contDiff_fderiv_infty hcut_cd).clm_apply contDiff_const).continuous).mul
          ((contDiff_proj_R3 i).continuous.comp hv.continuous)).mul (hv.continuous.norm.pow 2)
    have hB_int : IntegrableOn (fun x => (∑ i : Fin 3, partialDeriv i (cutoff R) x * v x i) * ‖v x‖ ^ 2) Q volume :=
      hB_cont.continuousOn.integrableOn_compact hQ_cp
    have hIBP : 2 * (∫ x in Q, cutoff R x * ⟪v x, fderiv ℝ v x (v x)⟫_ℝ) =
        - (∫ x in Q, (∑ i : Fin 3, partialDeriv i (cutoff R) x * v x i) * ‖v x‖ ^ 2) := by
      have hadd := integral_fun_add hA hB_int
      have heq0 : (∫ x in Q, 2 * (cutoff R x * ⟪v x, fderiv ℝ v x (v x)⟫_ℝ) +
          (∑ i : Fin 3, partialDeriv i (cutoff R) x * v x i) * ‖v x‖ ^ 2) = 0 := by
        have hfun : (fun x => 2 * (cutoff R x * ⟪v x, fderiv ℝ v x (v x)⟫_ℝ) +
            (∑ i : Fin 3, partialDeriv i (cutoff R) x * v x i) * ‖v x‖ ^ 2) =
            fun x => ∑ i : Fin 3, partialDeriv i (fun y => cutoff R y * v y i * ⟪v y, v y⟫_ℝ) x :=
          funext fun x => (hpt_expand x).symm
        rw [hfun]; exact hsum_zero
      rw [integral_const_mul] at hadd
      linarith
    rw [hIBP, abs_neg]
    have hpt : ∀ x ∈ Q,
        |(∑ i : Fin 3, partialDeriv i (cutoff R) x * v x i) * ‖v x‖ ^ 2| ≤
          (3 * B * M / R) * ‖v x‖ ^ 2 := by
      intro x _
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v x‖)]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      calc |∑ i : Fin 3, partialDeriv i (cutoff R) x * v x i|
          ≤ ∑ i : Fin 3, |partialDeriv i (cutoff R) x * v x i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin 3, (B / R) * M := by
            apply Finset.sum_le_sum; intro i _
            rw [abs_mul]
            have hvi : |v x i| ≤ M := (abs_coord_le_norm (v x) i).trans (hbd x)
            exact mul_le_mul (abs_partialDeriv_cutoff_le hR hB i x) hvi (abs_nonneg _) (by positivity)
        _ = 3 * B * M / R := by simp; ring
    calc |∫ x in Q, (∑ i : Fin 3, partialDeriv i (cutoff R) x * v x i) * ‖v x‖ ^ 2|
        ≤ ∫ x in Q, |(∑ i : Fin 3, partialDeriv i (cutoff R) x * v x i) * ‖v x‖ ^ 2| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x in Q, (3 * B * M / R) * ‖v x‖ ^ 2 :=
          setIntegral_mono_on hB_int.abs (hv0.const_mul _).integrableOn hQ_meas hpt
      _ = (3 * B * M / R) * ∫ x in Q, ‖v x‖ ^ 2 := integral_const_mul _ _
      _ ≤ (3 * B * M / R) * ∫ x : ℝ³, ‖v x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hv0 (Filter.Eventually.of_forall fun _ => sq_nonneg _))
            (by positivity)
  have hlhs : Tendsto (fun n : ℕ =>
      |2 * ∫ x in cube3 (-(2 * ((n : ℝ) + 1))) (2 * ((n : ℝ) + 1)) (-(2 * ((n : ℝ) + 1)))
        (2 * ((n : ℝ) + 1)) (-(2 * ((n : ℝ) + 1))) (2 * ((n : ℝ) + 1)),
        cutoff ((n : ℝ) + 1) x * ⟪v x, fderiv ℝ v x (v x)⟫_ℝ|)
      atTop (𝓝 |2 * ∫ x : ℝ³, ⟪v x, fderiv ℝ v x (v x)⟫_ℝ|) :=
    ((tendsto_integral_cutoff_mul hint_conv).const_mul 2).abs
  have hrhs : Tendsto (fun n : ℕ => (3 * B * M / ((n : ℝ) + 1)) * ∫ x : ℝ³, ‖v x‖ ^ 2)
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have heq : (fun n : ℕ => (3 * B * M / ((n : ℝ) + 1)) * ∫ x : ℝ³, ‖v x‖ ^ 2) =
        fun n : ℕ => (3 * B * M * ∫ x : ℝ³, ‖v x‖ ^ 2) * ((1 : ℝ) / ((n : ℝ) + 1)) := by
      funext n; ring
    rw [heq]
    simpa using hinv.const_mul _
  have hle0 : |2 * ∫ x : ℝ³, ⟪v x, fderiv ℝ v x (v x)⟫_ℝ| ≤ 0 :=
    le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall hstep)
  have h20 : 2 * ∫ x : ℝ³, ⟪v x, fderiv ℝ v x (v x)⟫_ℝ = 0 := abs_nonpos_iff.mp hle0
  linarith

end CutoffHelmholtzDissipativity

section TimeIntegratedEnergyCascade

private lemma uniqueDiffOn_R3_Ico (T : ℝ) : UniqueDiffOn ℝ ((univ : Set ℝ³) ×ˢ Ico (0 : ℝ) T) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Ico 0 T)

private lemma contDiff_slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {f : ℝ³ → ℝ → E} (hf : ContDiffOn ℝ ∞ (↿f) (univ ×ˢ Ico 0 T))
    {t : ℝ} (ht : t ∈ Ico 0 T) : ContDiff ℝ ∞ (fun x => f x t) :=
  hf.comp_contDiff (contDiff_id.prodMk contDiff_const) (fun _ => ⟨trivial, ht⟩)

private lemma fderiv_slice_eq_fderivWithin_comp_inl {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {f : ℝ³ → ℝ → E} (hf : ContDiffOn ℝ ∞ (↿f) (univ ×ˢ Ico 0 T))
    {t : ℝ} (ht : t ∈ Ico 0 T) (x : ℝ³) :
    fderiv ℝ (fun y => f y t) x =
      (fderivWithin ℝ (↿f) (univ ×ˢ Ico 0 T) (x, t)).comp (ContinuousLinearMap.inl ℝ ℝ³ ℝ) := by
  have h1 : HasFDerivWithinAt (↿f) (fderivWithin ℝ (↿f) (univ ×ˢ Ico 0 T) (x, t))
      (univ ×ˢ Ico 0 T) (x, t) :=
    (hf.differentiableOn (by simp) (x, t) ⟨trivial, ht⟩).hasFDerivWithinAt
  have h2 : HasFDerivAt (fun y : ℝ³ => (y, t)) (ContinuousLinearMap.inl ℝ ℝ³ ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have h3 : HasFDerivAt ((↿f) ∘ fun y : ℝ³ => (y, t))
      ((fderivWithin ℝ (↿f) (univ ×ˢ Ico 0 T) (x, t)).comp (ContinuousLinearMap.inl ℝ ℝ³ ℝ)) x :=
    h1.comp_hasFDerivAt x h2 (Filter.Eventually.of_forall fun _ => Set.mk_mem_prod trivial ht)
  exact h3.fderiv

private lemma contDiffOn_spatial_fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {f : ℝ³ → ℝ → E} (hf : ContDiffOn ℝ ∞ (↿f) (univ ×ˢ Ico 0 T)) :
    ContDiffOn ℝ ∞ (fun q : ℝ³ × ℝ => fderiv ℝ (fun y => f y q.2) q.1) (univ ×ˢ Ico 0 T) := by
  have hfw : ContDiffOn ℝ ∞ (fderivWithin ℝ (↿f) (univ ×ˢ Ico 0 T)) (univ ×ˢ Ico 0 T) :=
    hf.fderivWithin (uniqueDiffOn_R3_Ico T) (by simp)
  let L : ((ℝ³ × ℝ) →L[ℝ] E) →L[ℝ] (ℝ³ →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ ℝ³ (ℝ³ × ℝ) E).flip (ContinuousLinearMap.inl ℝ ℝ³ ℝ)
  have hL : ContDiffOn ℝ ∞ (fun q : ℝ³ × ℝ => L (fderivWithin ℝ (↿f) (univ ×ˢ Ico 0 T) q))
      (univ ×ˢ Ico 0 T) := L.contDiff.comp_contDiffOn hfw
  refine hL.congr fun q hq => ?_
  exact fderiv_slice_eq_fderivWithin_comp_inl hf hq.2 q.1

private lemma hasFDerivAt_intervalIntegral_smooth {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    {T a b : ℝ} {f : ℝ³ → ℝ → E} (hf : ContDiffOn ℝ ∞ (↿f) (univ ×ˢ Ico 0 T))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) (x₀ : ℝ³) :
    HasFDerivAt (fun x : ℝ³ => ∫ τ in a..b, f x τ)
      (∫ τ in a..b, fderiv ℝ (fun y => f y τ) x₀) x₀ := by
  let s : Set ℝ³ := Metric.closedBall x₀ 1
  have hs : s ∈ 𝓝 x₀ := Metric.closedBall_mem_nhds x₀ zero_lt_one
  have hIcc_sub : Icc a b ⊆ Ico 0 T := fun τ hτ => ⟨le_trans ha hτ.1, lt_of_le_of_lt hτ.2 hb⟩
  have hK_sub : s ×ˢ Icc a b ⊆ univ ×ˢ Ico 0 T :=
    Set.prod_mono (Set.subset_univ _) hIcc_sub
  have hK_cp : IsCompact (s ×ˢ Icc a b) := (isCompact_closedBall x₀ 1).prod isCompact_Icc
  have hf'_cont : ContinuousOn (fun q : ℝ³ × ℝ => fderiv ℝ (fun y => f y q.2) q.1) (s ×ˢ Icc a b) :=
    (contDiffOn_spatial_fderiv hf).continuousOn.mono hK_sub
  obtain ⟨M, hM⟩ := hK_cp.exists_bound_of_continuousOn hf'_cont
  have huIcc : Set.uIcc a b = Icc a b := Set.uIcc_of_le hab
  have huIoc : Set.uIoc a b = Ioc a b := Set.uIoc_of_le hab
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le''
      (μ := volume) (F := f) (F' := fun x τ => fderiv ℝ (fun y => f y τ) x)
      (s := s) (bound := fun _ => M) hs ?_ ?_ ?_ ?_ ?_ ?_
  · refine Filter.Eventually.of_forall fun x => ?_
    have hcx : ContinuousOn (fun τ => f x τ) (Icc a b) :=
      hf.continuousOn.comp (f := fun τ : ℝ => (x, τ))
        (continuous_const.prodMk continuous_id).continuousOn
        (fun τ hτ => ⟨trivial, hIcc_sub hτ⟩)
    rw [huIoc]
    exact (hcx.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · have hcx0 : ContinuousOn (fun τ => f x₀ τ) (Set.uIcc a b) := by
      rw [huIcc]
      exact hf.continuousOn.comp (f := fun τ : ℝ => (x₀, τ))
        (continuous_const.prodMk continuous_id).continuousOn
        (fun τ hτ => ⟨trivial, hIcc_sub hτ⟩)
    exact hcx0.intervalIntegrable
  · have hcx0' : ContinuousOn (fun τ => fderiv ℝ (fun y => f y τ) x₀) (Icc a b) :=
      hf'_cont.comp (f := fun τ : ℝ => (x₀, τ))
        (continuous_const.prodMk continuous_id).continuousOn
        (fun τ hτ => ⟨Metric.mem_closedBall_self zero_le_one, hτ⟩)
    rw [huIoc]
    exact (hcx0'.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · rw [ae_restrict_iff' (by rw [huIoc]; exact measurableSet_Ioc)]
    refine Filter.Eventually.of_forall fun τ hτ x hx => ?_
    rw [huIoc] at hτ
    exact hM (x, τ) ⟨hx, Ioc_subset_Icc_self hτ⟩
  · exact intervalIntegrable_const
  · rw [ae_restrict_iff' (by rw [huIoc]; exact measurableSet_Ioc)]
    refine Filter.Eventually.of_forall fun τ hτ x _ => ?_
    rw [huIoc] at hτ
    have hτ' : τ ∈ Ico 0 T := hIcc_sub (Ioc_subset_Icc_self hτ)
    exact ((contDiff_slice hf hτ').differentiable (by simp) x).hasFDerivAt

private lemma contDiff_intervalIntegral_smooth {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    {T a b : ℝ} {f : ℝ³ → ℝ → E} (hf : ContDiffOn ℝ ∞ (↿f) (univ ×ˢ Ico 0 T))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) :
    ContDiff ℝ ∞ (fun x : ℝ³ => ∫ τ in a..b, f x τ) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x =>
      (hasFDerivAt_intervalIntegral_smooth hf ha hab hb x).continuousAt
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hasFDerivAt_intervalIntegral_smooth hf ha hab hb x).differentiableAt,
      by simp, ?_⟩
    have hfd : fderiv ℝ (fun x : ℝ³ => ∫ τ in a..b, f x τ) =
        fun x => ∫ τ in a..b, fderiv ℝ (fun y => f y τ) x :=
      funext fun x => (hasFDerivAt_intervalIntegral_smooth hf ha hab hb x).fderiv
    rw [hfd]
    exact ih (contDiffOn_spatial_fderiv hf)

private lemma gradient_intervalIntegral_smooth {T a b : ℝ} {p : ℝ³ → ℝ → ℝ}
    (hp : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) (x : ℝ³) :
    gradient (fun y : ℝ³ => ∫ τ in a..b, p y τ) x = ∫ τ in a..b, gradient (p · τ) x := by
  unfold gradient
  rw [(hasFDerivAt_intervalIntegral_smooth hp ha hab hb x).fderiv]
  exact ((InnerProductSpace.toDual ℝ ℝ³).symm.toLinearIsometry.intervalIntegral_comp_comm
    (fun τ => fderiv ℝ (fun y => p y τ) x)).symm

private noncomputable def nsForce (v : ℝ³ → ℝ → ℝ³) (x : ℝ³) (τ : ℝ) : ℝ³ :=
  Δ (v · τ) x - fderiv ℝ (v · τ) x (v x τ)

private lemma contDiffOn_spatial_partialDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {f : ℝ³ → ℝ → E} (hf : ContDiffOn ℝ ∞ (↿f) (univ ×ˢ Ico 0 T)) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun q : ℝ³ × ℝ => partialDeriv i (fun y => f y q.2) q.1) (univ ×ˢ Ico 0 T) :=
  (contDiffOn_spatial_fderiv hf).clm_apply contDiffOn_const

private lemma contDiffOn_nsForce {T : ℝ} {v : ℝ³ → ℝ → ℝ³}
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T)) :
    ContDiffOn ℝ ∞ (↿(nsForce v)) (univ ×ˢ Ico 0 T) := by
  have hconv : ContDiffOn ℝ ∞ (fun q : ℝ³ × ℝ => fderiv ℝ (fun y => v y q.2) q.1 (v q.1 q.2))
      (univ ×ˢ Ico 0 T) := (contDiffOn_spatial_fderiv hv).clm_apply hv
  have hlap : ContDiffOn ℝ ∞ (fun q : ℝ³ × ℝ => Δ (v · q.2) q.1) (univ ×ˢ Ico 0 T) := by
    have hsum : ContDiffOn ℝ ∞
        (fun q : ℝ³ × ℝ => ∑ i : Fin 3, partialDeriv i (partialDeriv i (fun y => v y q.2)) q.1)
        (univ ×ˢ Ico 0 T) := by
      refine ContDiffOn.sum fun i _ => ?_
      have h1 : ContDiffOn ℝ ∞ (↿(fun x t => partialDeriv i (fun y => v y t) x)) (univ ×ˢ Ico 0 T) :=
        contDiffOn_spatial_partialDeriv hv i
      exact contDiffOn_spatial_partialDeriv h1 i
    refine hsum.congr fun q hq => ?_
    exact laplacian_eq_sum_partialDeriv2 (contDiff_slice hv hq.2) q.1
  exact hlap.sub hconv

private lemma hasDerivAt_time_of_pde {T a b : ℝ} {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
    (hpde : ∀ x, ∀ t ∈ Ico 0 T,
      derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
        Δ (v · t) x - gradient (p · t) x)
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (ha : 0 ≤ a) (hb : b < T) (x : ℝ³) {τ : ℝ} (hτ : τ ∈ Ioo a b) :
    HasDerivAt (fun s => v x s) (nsForce v x τ - gradient (p · τ) x) τ := by
  have hτ_Ico : τ ∈ Ico 0 T := ⟨le_trans ha (le_of_lt hτ.1), lt_trans hτ.2 hb⟩
  have hmap : ContDiffOn ℝ ∞ (fun s : ℝ => (x, s)) (Ico 0 T) :=
    contDiffOn_const.prodMk contDiffOn_id
  have hvx_cd : ContDiffOn ℝ ∞ (fun s => v x s) (Ico 0 T) :=
    hv.comp hmap (fun s hs => ⟨trivial, hs⟩)
  have hmem_nhds : Ico 0 T ∈ 𝓝 τ :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hτ)
      (fun s hs => ⟨le_trans ha (le_of_lt hs.1), lt_trans hs.2 hb⟩)
  have hdiff_at : DifferentiableAt ℝ (fun s => v x s) τ :=
    (hvx_cd.differentiableOn (by simp) τ hτ_Ico).differentiableAt hmem_nhds
  have hIci_nhds : Ici (0 : ℝ) ∈ 𝓝 τ :=
    Filter.mem_of_superset hmem_nhds (fun s hs => hs.1)
  have hdw : derivWithin (fun s => v x s) (Ici 0) τ = deriv (fun s => v x s) τ :=
    derivWithin_of_mem_nhds hIci_nhds
  have hpde_eq : deriv (fun s => v x s) τ = nsForce v x τ - gradient (p · τ) x := by
    have h0 := hpde x τ hτ_Ico
    rw [hdw] at h0
    have h1 := eq_sub_of_add_eq h0
    unfold nsForce
    rw [h1, sub_right_comm]
  rw [← hpde_eq]
  exact hdiff_at.hasDerivAt

private lemma continuousOn_time_slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T a b : ℝ} {f : ℝ³ → ℝ → E} (hf : ContinuousOn (↿f) (univ ×ˢ Ico 0 T))
    (ha : 0 ≤ a) (hb : b < T) (x : ℝ³) :
    ContinuousOn (fun τ => f x τ) (Icc a b) :=
  hf.comp (f := fun τ : ℝ => (x, τ)) (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hτ => ⟨trivial, ⟨le_trans ha hτ.1, lt_of_le_of_lt hτ.2 hb⟩⟩)

private lemma time_integrated_pde {T a b : ℝ} {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
    (hpde : ∀ x, ∀ t ∈ Ico 0 T,
      derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
        Δ (v · t) x - gradient (p · t) x)
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hp : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) (x : ℝ³) :
    v x b - v x a =
      (∫ τ in a..b, nsForce v x τ) - gradient (fun y => ∫ τ in a..b, p y τ) x := by
  have hvx_cont : ContinuousOn (fun τ => v x τ) (Icc a b) :=
    continuousOn_time_slice hv.continuousOn ha hb x
  have hF_cont : ContinuousOn (fun τ => nsForce v x τ) (Icc a b) :=
    continuousOn_time_slice (contDiffOn_nsForce hv).continuousOn ha hb x
  have hgrad_cont : ContinuousOn (fun τ => gradient (p · τ) x) (Icc a b) := by
    have h1 : ContinuousOn (↿(fun y τ => gradient (p · τ) y)) (univ ×ˢ Ico 0 T) :=
      (InnerProductSpace.toDual ℝ ℝ³).symm.continuous.comp_continuousOn
        (contDiffOn_spatial_fderiv hp).continuousOn
    exact continuousOn_time_slice h1 ha hb x
  have hF_int : IntervalIntegrable (fun τ => nsForce v x τ) volume a b := by
    have hc : ContinuousOn (fun τ => nsForce v x τ) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]; exact hF_cont
    exact hc.intervalIntegrable
  have hgrad_int : IntervalIntegrable (fun τ => gradient (p · τ) x) volume a b := by
    have hc : ContinuousOn (fun τ => gradient (p · τ) x) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]; exact hgrad_cont
    exact hc.intervalIntegrable
  have hsub_int : IntervalIntegrable (fun τ => nsForce v x τ - gradient (p · τ) x) volume a b :=
    hF_int.sub hgrad_int
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hvx_cont
    (fun τ hτ => hasDerivAt_time_of_pde hpde hv ha hb x hτ) hsub_int
  calc v x b - v x a
      = ∫ τ in a..b, (nsForce v x τ - gradient (p · τ) x) := hftc.symm
    _ = (∫ τ in a..b, nsForce v x τ) - ∫ τ in a..b, gradient (p · τ) x :=
        intervalIntegral.integral_sub hF_int hgrad_int
    _ = (∫ τ in a..b, nsForce v x τ) - gradient (fun y => ∫ τ in a..b, p y τ) x := by
        rw [gradient_intervalIntegral_smooth hp ha hab hb x]

private lemma intervalIntegral_sq_le {a b : ℝ} (hab : a ≤ b) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc a b)) :
    (∫ τ in a..b, h τ) ^ 2 ≤ (b - a) * ∫ τ in a..b, (h τ) ^ 2 := by
  have hi : IntervalIntegrable h volume a b := by
    have hc : ContinuousOn h (Set.uIcc a b) := by rw [Set.uIcc_of_le hab]; exact hh
    exact hc.intervalIntegrable
  have hi2 : IntervalIntegrable (fun τ => (h τ) ^ 2) volume a b := by
    have hc : ContinuousOn (fun τ => (h τ) ^ 2) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]; exact hh.pow 2
    exact hc.intervalIntegrable
  let A : ℝ := b - a
  let B : ℝ := ∫ τ in a..b, h τ
  let C : ℝ := ∫ τ in a..b, (h τ) ^ 2
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C := by
    intro t
    have hnn : 0 ≤ ∫ τ in a..b, (t + h τ) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
    have hexp : (fun τ => (t + h τ) ^ 2) = fun τ => (t ^ 2 + 2 * t * h τ) + (h τ) ^ 2 := by
      funext τ; ring
    have h12 : IntervalIntegrable (fun τ => t ^ 2 + 2 * t * h τ) volume a b :=
      intervalIntegrable_const.add (hi.const_mul (2 * t))
    rw [hexp, intervalIntegral.integral_add h12 hi2,
      intervalIntegral.integral_add intervalIntegrable_const (hi.const_mul (2 * t)),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hnn
    dsimp only [A, B, C]
    linarith
  rcases eq_or_lt_of_le (sub_nonneg.mpr hab) with hA0 | hApos
  · have hab_eq : a = b := by linarith
    subst hab_eq; simp
  · have hq := hquad (-B / A)
    have hcalc : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = C - B ^ 2 / A := by
      field_simp [ne_of_gt hApos]; ring
    rw [hcalc, sub_nonneg, div_le_iff₀ hApos] at hq
    change B ^ 2 ≤ A * C
    linarith

private lemma intervalIntegral_norm_sq_le {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ³}
    (hg : ContinuousOn g (Icc a b)) :
    ‖∫ τ in a..b, g τ‖ ^ 2 ≤ (b - a) * ∫ τ in a..b, ‖g τ‖ ^ 2 := by
  have h1 : ‖∫ τ in a..b, g τ‖ ≤ ∫ τ in a..b, ‖g τ‖ :=
    intervalIntegral.norm_integral_le_integral_norm hab
  have h2 : ‖∫ τ in a..b, g τ‖ ^ 2 ≤ (∫ τ in a..b, ‖g τ‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  exact h2.trans (intervalIntegral_sq_le hab hg.norm)

private lemma prod_restrict_Ioc (a b : ℝ) :
    (volume : Measure ℝ³).prod ((volume : Measure ℝ).restrict (Ioc a b)) =
      ((volume : Measure ℝ³).prod (volume : Measure ℝ)).restrict ((univ : Set ℝ³) ×ˢ Ioc a b) := by
  calc (volume : Measure ℝ³).prod ((volume : Measure ℝ).restrict (Ioc a b))
      = ((volume : Measure ℝ³).restrict univ).prod ((volume : Measure ℝ).restrict (Ioc a b)) := by
        rw [Measure.restrict_univ]
    _ = ((volume : Measure ℝ³).prod (volume : Measure ℝ)).restrict ((univ : Set ℝ³) ×ˢ Ioc a b) :=
        Measure.prod_restrict univ (Ioc a b)

private lemma aemeasurable_nsForce_norm_sq {T a b : ℝ} {v : ℝ³ → ℝ → ℝ³}
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T)) (ha : 0 ≤ a) (hb : b < T) :
    AEMeasurable (fun q : ℝ³ × ℝ => ENNReal.ofReal (‖nsForce v q.1 q.2‖ ^ 2))
      ((volume : Measure ℝ³).prod ((volume : Measure ℝ).restrict (Ioc a b))) := by
  have hIcc_sub : Icc a b ⊆ Ico 0 T := fun τ hτ => ⟨le_trans ha hτ.1, lt_of_le_of_lt hτ.2 hb⟩
  have hcont : ContinuousOn (fun q : ℝ³ × ℝ => ENNReal.ofReal (‖nsForce v q.1 q.2‖ ^ 2))
      (univ ×ˢ Icc a b) :=
    (ENNReal.continuous_ofReal.comp_continuousOn ((contDiffOn_nsForce hv).continuousOn.norm.pow 2)).mono
      (Set.prod_mono (Set.subset_univ _) hIcc_sub)
  rw [prod_restrict_Ioc]
  exact (hcont.mono (Set.prod_mono (Set.subset_univ _) Ioc_subset_Icc_self)).aemeasurable
    (MeasurableSet.univ.prod measurableSet_Ioc)

private lemma G_L2_bound {T a b CF : ℝ} {v : ℝ³ → ℝ → ℝ³}
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T)
    (hF_L2 : ∀ τ ∈ Icc a b,
      Integrable (fun x => ‖nsForce v x τ‖ ^ 2) volume ∧
        (∫ x : ℝ³, ‖nsForce v x τ‖ ^ 2) ≤ CF ^ 2) :
    let G : ℝ³ → ℝ³ := fun x => ∫ τ in a..b, nsForce v x τ
    Integrable (fun x => ‖G x‖ ^ 2) volume ∧ (∫ x : ℝ³, ‖G x‖ ^ 2) ≤ (CF * (b - a)) ^ 2 := by
  intro G
  have hF_cd : ContDiffOn ℝ ∞ (↿(nsForce v)) (univ ×ˢ Ico 0 T) := contDiffOn_nsForce hv
  have hG_cd : ContDiff ℝ ∞ G := contDiff_intervalIntegral_smooth hF_cd ha hab hb
  have hmeas_F := aemeasurable_nsForce_norm_sq hv ha hb
  have hpt : ∀ x : ℝ³, ENNReal.ofReal (‖G x‖ ^ 2) ≤
      ENNReal.ofReal (b - a) * ∫⁻ τ in Ioc a b, ENNReal.ofReal (‖nsForce v x τ‖ ^ 2) := by
    intro x
    have hcx : ContinuousOn (fun τ => nsForce v x τ) (Icc a b) :=
      continuousOn_time_slice hF_cd.continuousOn ha hb x
    have h1 : ENNReal.ofReal (‖G x‖ ^ 2) ≤
        ENNReal.ofReal ((b - a) * ∫ τ in a..b, ‖nsForce v x τ‖ ^ 2) :=
      ENNReal.ofReal_le_ofReal (intervalIntegral_norm_sq_le hab hcx)
    have hint_x : IntegrableOn (fun τ => ‖nsForce v x τ‖ ^ 2) (Ioc a b) volume :=
      ((hcx.norm.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    rw [ENNReal.ofReal_mul (sub_nonneg.mpr hab), intervalIntegral.integral_of_le hab,
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_x
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)] at h1
    exact h1
  have hlin_swap : (∫⁻ x : ℝ³, ∫⁻ τ in Ioc a b, ENNReal.ofReal (‖nsForce v x τ‖ ^ 2)) ≤
      ENNReal.ofReal (CF ^ 2) * ENNReal.ofReal (b - a) := by
    rw [lintegral_lintegral_swap hmeas_F]
    calc (∫⁻ τ in Ioc a b, ∫⁻ x : ℝ³, ENNReal.ofReal (‖nsForce v x τ‖ ^ 2))
        ≤ ∫⁻ _τ in Ioc a b, ENNReal.ofReal (CF ^ 2) := by
          refine setLIntegral_mono' measurableSet_Ioc fun τ hτ => ?_
          obtain ⟨hint_τ, hbd_τ⟩ := hF_L2 τ (Ioc_subset_Icc_self hτ)
          rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_τ
            (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal hbd_τ
      _ = ENNReal.ofReal (CF ^ 2) * ENNReal.ofReal (b - a) := by
          rw [setLIntegral_const, Real.volume_Ioc]
  have hlin_bd : (∫⁻ x : ℝ³, ENNReal.ofReal (‖G x‖ ^ 2)) ≤
      ENNReal.ofReal ((CF * (b - a)) ^ 2) := by
    calc (∫⁻ x : ℝ³, ENNReal.ofReal (‖G x‖ ^ 2))
        ≤ ∫⁻ x : ℝ³, ENNReal.ofReal (b - a) * ∫⁻ τ in Ioc a b, ENNReal.ofReal (‖nsForce v x τ‖ ^ 2) :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (b - a) *
            ∫⁻ x : ℝ³, ∫⁻ τ in Ioc a b, ENNReal.ofReal (‖nsForce v x τ‖ ^ 2) :=
          lintegral_const_mul' _ _ (by simp)
      _ ≤ ENNReal.ofReal (b - a) * (ENNReal.ofReal (CF ^ 2) * ENNReal.ofReal (b - a)) :=
          mul_le_mul_of_nonneg_left hlin_swap (by simp)
      _ = ENNReal.ofReal ((CF * (b - a)) ^ 2) := by
          rw [← ENNReal.ofReal_mul (sq_nonneg CF), ← ENNReal.ofReal_mul (sub_nonneg.mpr hab)]
          congr 1; ring
  have hG_int : Integrable (fun x => ‖G x‖ ^ 2) volume := by
    refine ⟨(hG_cd.continuous.norm.pow 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ x : ℝ³, ‖‖G x‖ ^ 2‖ₑ) = ∫⁻ x : ℝ³, ENNReal.ofReal (‖G x‖ ^ 2) := by
      congr 1; funext x
      rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
    rw [heq]
    exact lt_of_le_of_lt hlin_bd ENNReal.ofReal_lt_top
  refine ⟨hG_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg _),
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hG_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  exact hlin_bd

private lemma integrable_inner_nsForce_prod {T a b CF : ℝ} {v : ℝ³ → ℝ → ℝ³} {w : ℝ³ → ℝ³}
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hw : Continuous w) (hwL2 : Integrable (fun x => ‖w x‖ ^ 2) volume)
    (ha : 0 ≤ a) (hb : b < T)
    (hF_L2 : ∀ τ ∈ Icc a b,
      Integrable (fun x => ‖nsForce v x τ‖ ^ 2) volume ∧
        (∫ x : ℝ³, ‖nsForce v x τ‖ ^ 2) ≤ CF ^ 2) :
    Integrable (fun q : ℝ³ × ℝ => ⟪w q.1, nsForce v q.1 q.2⟫_ℝ)
      ((volume : Measure ℝ³).prod ((volume : Measure ℝ).restrict (Ioc a b))) := by
  have hF_cd : ContDiffOn ℝ ∞ (↿(nsForce v)) (univ ×ˢ Ico 0 T) := contDiffOn_nsForce hv
  have hIcc_sub : Icc a b ⊆ Ico 0 T := fun τ hτ => ⟨le_trans ha hτ.1, lt_of_le_of_lt hτ.2 hb⟩
  have hmeas_q : AEStronglyMeasurable (fun q : ℝ³ × ℝ => ⟪w q.1, nsForce v q.1 q.2⟫_ℝ)
      ((volume : Measure ℝ³).prod ((volume : Measure ℝ).restrict (Ioc a b))) := by
    have hcont : ContinuousOn (fun q : ℝ³ × ℝ => ⟪w q.1, nsForce v q.1 q.2⟫_ℝ) (univ ×ˢ Icc a b) :=
      ((hw.comp continuous_fst).continuousOn.inner hF_cd.continuousOn).mono
        (Set.prod_mono (Set.subset_univ _) hIcc_sub)
    rw [prod_restrict_Ioc]
    exact (hcont.mono (Set.prod_mono (Set.subset_univ _) Ioc_subset_Icc_self)).aestronglyMeasurable
      (MeasurableSet.univ.prod measurableSet_Ioc)
  refine ⟨hmeas_q, ?_⟩
  rw [HasFiniteIntegral]
  have hpt : ∀ q : ℝ³ × ℝ, ‖⟪w q.1, nsForce v q.1 q.2⟫_ℝ‖ₑ ≤
      ENNReal.ofReal (‖w q.1‖ ^ 2) + ENNReal.ofReal (‖nsForce v q.1 q.2‖ ^ 2) := by
    intro q
    rw [← ofReal_norm, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.norm_eq_abs]
    have h1 := abs_real_inner_le_norm (w q.1) (nsForce v q.1 q.2)
    nlinarith [sq_nonneg (‖w q.1‖ - ‖nsForce v q.1 q.2‖)]
  have hmeas_w : AEMeasurable (fun q : ℝ³ × ℝ => ENNReal.ofReal (‖w q.1‖ ^ 2))
      ((volume : Measure ℝ³).prod ((volume : Measure ℝ).restrict (Ioc a b))) :=
    (ENNReal.continuous_ofReal.comp ((hw.norm.pow 2).comp continuous_fst)).aemeasurable
  have hmeas_F := aemeasurable_nsForce_norm_sq hv ha hb
  have hlin_w : (∫⁻ q : ℝ³ × ℝ, ENNReal.ofReal (‖w q.1‖ ^ 2)
      ∂((volume : Measure ℝ³).prod ((volume : Measure ℝ).restrict (Ioc a b)))) < ⊤ := by
    rw [lintegral_prod _ hmeas_w]
    simp_rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
    rw [lintegral_mul_const' _ _ (by simp)]
    have hw_fin : (∫⁻ x : ℝ³, ENNReal.ofReal (‖w x‖ ^ 2)) < ⊤ := by
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hwL2 (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_lt_top
    exact ENNReal.mul_lt_top hw_fin ENNReal.ofReal_lt_top
  have hlin_F : (∫⁻ q : ℝ³ × ℝ, ENNReal.ofReal (‖nsForce v q.1 q.2‖ ^ 2)
      ∂((volume : Measure ℝ³).prod ((volume : Measure ℝ).restrict (Ioc a b)))) < ⊤ := by
    rw [lintegral_prod_symm _ hmeas_F]
    have hle : (∫⁻ τ in Ioc a b, ∫⁻ x : ℝ³, ENNReal.ofReal (‖nsForce v x τ‖ ^ 2)) ≤
        ENNReal.ofReal (CF ^ 2) * ENNReal.ofReal (b - a) := by
      calc (∫⁻ τ in Ioc a b, ∫⁻ x : ℝ³, ENNReal.ofReal (‖nsForce v x τ‖ ^ 2))
          ≤ ∫⁻ _τ in Ioc a b, ENNReal.ofReal (CF ^ 2) := by
            refine setLIntegral_mono' measurableSet_Ioc fun τ hτ => ?_
            obtain ⟨hint_τ, hbd_τ⟩ := hF_L2 τ (Ioc_subset_Icc_self hτ)
            rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_τ
              (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
            exact ENNReal.ofReal_le_ofReal hbd_τ
        _ = ENNReal.ofReal (CF ^ 2) * ENNReal.ofReal (b - a) := by
            rw [setLIntegral_const, Real.volume_Ioc]
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  calc (∫⁻ q : ℝ³ × ℝ, ‖⟪w q.1, nsForce v q.1 q.2⟫_ℝ‖ₑ
        ∂((volume : Measure ℝ³).prod ((volume : Measure ℝ).restrict (Ioc a b))))
      ≤ ∫⁻ q : ℝ³ × ℝ, (ENNReal.ofReal (‖w q.1‖ ^ 2) + ENNReal.ofReal (‖nsForce v q.1 q.2‖ ^ 2))
          ∂((volume : Measure ℝ³).prod ((volume : Measure ℝ).restrict (Ioc a b))) := lintegral_mono hpt
    _ = (∫⁻ q : ℝ³ × ℝ, ENNReal.ofReal (‖w q.1‖ ^ 2)
          ∂((volume : Measure ℝ³).prod ((volume : Measure ℝ).restrict (Ioc a b)))) +
          (∫⁻ q : ℝ³ × ℝ, ENNReal.ofReal (‖nsForce v q.1 q.2‖ ^ 2)
            ∂((volume : Measure ℝ³).prod ((volume : Measure ℝ).restrict (Ioc a b)))) :=
        lintegral_add_left' hmeas_w _
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hlin_w, hlin_F⟩

private lemma inner_G_eq_intervalIntegral {T a b CF : ℝ} {v : ℝ³ → ℝ → ℝ³} {w : ℝ³ → ℝ³}
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hw : Continuous w) (hwL2 : Integrable (fun x => ‖w x‖ ^ 2) volume)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T)
    (hF_L2 : ∀ τ ∈ Icc a b,
      Integrable (fun x => ‖nsForce v x τ‖ ^ 2) volume ∧
        (∫ x : ℝ³, ‖nsForce v x τ‖ ^ 2) ≤ CF ^ 2) :
    (∫ x : ℝ³, ⟪w x, ∫ τ in a..b, nsForce v x τ⟫_ℝ) =
      ∫ τ in a..b, ∫ x : ℝ³, ⟪w x, nsForce v x τ⟫_ℝ := by
  have hF_cd : ContDiffOn ℝ ∞ (↿(nsForce v)) (univ ×ˢ Ico 0 T) := contDiffOn_nsForce hv
  have hinner_comm : (fun x : ℝ³ => ⟪w x, ∫ τ in a..b, nsForce v x τ⟫_ℝ) =
      fun x : ℝ³ => ∫ τ in Ioc a b, ⟪w x, nsForce v x τ⟫_ℝ := by
    funext x
    have hcx : ContinuousOn (fun τ => nsForce v x τ) (Icc a b) :=
      continuousOn_time_slice hF_cd.continuousOn ha hb x
    have hintx : IntervalIntegrable (fun τ => nsForce v x τ) volume a b := by
      have hc : ContinuousOn (fun τ => nsForce v x τ) (Set.uIcc a b) := by
        rw [Set.uIcc_of_le hab]; exact hcx
      exact hc.intervalIntegrable
    have hcomm := (innerSL ℝ (w x)).intervalIntegral_comp_comm hintx
    change (innerSL ℝ (w x)) (∫ τ in a..b, nsForce v x τ) = _
    rw [← hcomm, intervalIntegral.integral_of_le hab]
    rfl
  rw [hinner_comm, intervalIntegral.integral_of_le hab]
  exact MeasureTheory.integral_integral_swap (integrable_inner_nsForce_prod hv hw hwL2 ha hb hF_L2)

private lemma integrable_sq_sub_R3 {f g : ℝ³ → ℝ³}
    (hf_c : Continuous f) (hg_c : Continuous g)
    (hf : Integrable (fun x => ‖f x‖ ^ 2) volume)
    (hg : Integrable (fun x => ‖g x‖ ^ 2) volume) :
    Integrable (fun x => ‖f x - g x‖ ^ 2) volume := by
  refine Integrable.mono' ((hf.add hg).const_mul 2) ((hf_c.sub hg_c).norm.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  change ‖‖f x - g x‖ ^ 2‖ ≤ 2 * (‖f x‖ ^ 2 + ‖g x‖ ^ 2)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : ‖f x - g x‖ ≤ ‖f x‖ + ‖g x‖ := norm_sub_le _ _
  have h2 : ‖f x - g x‖ ^ 2 ≤ (‖f x‖ + ‖g x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]

private lemma integrable_sq_add_R3 {f g : ℝ³ → ℝ³}
    (hf_c : Continuous f) (hg_c : Continuous g)
    (hf : Integrable (fun x => ‖f x‖ ^ 2) volume)
    (hg : Integrable (fun x => ‖g x‖ ^ 2) volume) :
    Integrable (fun x => ‖f x + g x‖ ^ 2) volume := by
  refine Integrable.mono' ((hf.add hg).const_mul 2) ((hf_c.add hg_c).norm.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  change ‖‖f x + g x‖ ^ 2‖ ≤ 2 * (‖f x‖ ^ 2 + ‖g x‖ ^ 2)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : ‖f x + g x‖ ≤ ‖f x‖ + ‖g x‖ := norm_add_le _ _
  have h2 : ‖f x + g x‖ ^ 2 ≤ (‖f x‖ + ‖g x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]

private lemma nsForce_L2_and_dissipative {v : ℝ³ → ℝ³} (hv : ContDiff ℝ ∞ v)
    (hdiv : ∀ x, ∇⬝ v x = 0)
    {C0 C1 C2 C3 : ℝ} (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3)
    (h0 : eLpNorm (iteratedFDeriv ℝ 0 v) 2 volume ≤ ENNReal.ofReal C0)
    (h1 : eLpNorm (iteratedFDeriv ℝ 1 v) 2 volume ≤ ENNReal.ofReal C1)
    (h2 : eLpNorm (iteratedFDeriv ℝ 2 v) 2 volume ≤ ENNReal.ofReal C2)
    (h3 : eLpNorm (iteratedFDeriv ℝ 3 v) 2 volume ≤ ENNReal.ofReal C3) :
    let Mv : ℝ := C0 + 3 * C1 + 3 * C2 + C3
    let CF : ℝ := 3 * C2 + Mv * C1
    Integrable (fun x => ‖v x‖ ^ 2) volume ∧
      Integrable (fun x => ‖Δ v x - fderiv ℝ v x (v x)‖ ^ 2) volume ∧
      (∫ x : ℝ³, ‖Δ v x - fderiv ℝ v x (v x)‖ ^ 2) ≤ CF ^ 2 ∧
      (∫ x : ℝ³, ⟪v x, Δ v x - fderiv ℝ v x (v x)⟫_ℝ) ≤ 0 := by
  intro Mv CF
  have hMv : 0 ≤ Mv := by dsimp only [Mv]; linarith
  have hL2_0 := integral_sq_eq_eLpNorm_sq (contDiff_iteratedFDeriv_infty hv 0).continuous hC0 h0
  have hL2_1 := integral_sq_eq_eLpNorm_sq (contDiff_iteratedFDeriv_infty hv 1).continuous hC1 h1
  have hL2_2 := integral_sq_eq_eLpNorm_sq (contDiff_iteratedFDeriv_infty hv 2).continuous hC2 h2
  have hv0_eq : (fun x => ‖iteratedFDeriv ℝ 0 v x‖ ^ 2) = fun x => ‖v x‖ ^ 2 := by
    funext x; rw [norm_iteratedFDeriv_zero]
  have hv0 : Integrable (fun x => ‖v x‖ ^ 2) volume := by
    rw [← hv0_eq]; exact hL2_0.1
  have hv_linf : ∀ x : ℝ³, ‖v x‖ ≤ Mv := fun x => norm_le_sobolev_H3 hv hC0 hC1 hC2 hC3 h0 h1 h2 h3 x
  have hlap_cont : Continuous (Δ v) := by
    have heq : Δ v = fun x => ∑ i : Fin 3, partialDeriv i (partialDeriv i v) x :=
      funext fun x => laplacian_eq_sum_partialDeriv2 hv x
    rw [heq]
    exact continuous_finsetSum _ fun i _ =>
      ((contDiff_fderiv_infty ((contDiff_fderiv_infty hv).clm_apply contDiff_const)).clm_apply contDiff_const).continuous
  have hconv_cont : Continuous (fun x => fderiv ℝ v x (v x)) :=
    ((contDiff_fderiv_infty hv).clm_apply hv).continuous
  have hlap_pt : ∀ x : ℝ³, ‖Δ v x‖ ≤ 3 * ‖iteratedFDeriv ℝ 2 v x‖ := by
    intro x
    rw [laplacian_eq_sum_partialDeriv2 hv x]
    calc ‖∑ i : Fin 3, partialDeriv i (partialDeriv i v) x‖
        ≤ ∑ i : Fin 3, ‖partialDeriv i (partialDeriv i v) x‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin 3, ‖iteratedFDeriv ℝ 2 v x‖ :=
          Finset.sum_le_sum fun i _ => norm_partialDeriv2_le i i hv x
      _ = 3 * ‖iteratedFDeriv ℝ 2 v x‖ := by simp
  have hconv_pt : ∀ x : ℝ³, ‖fderiv ℝ v x (v x)‖ ≤ Mv * ‖iteratedFDeriv ℝ 1 v x‖ := by
    intro x
    calc ‖fderiv ℝ v x (v x)‖ ≤ ‖fderiv ℝ v x‖ * ‖v x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖fderiv ℝ v x‖ * Mv := mul_le_mul_of_nonneg_left (hv_linf x) (norm_nonneg _)
      _ = Mv * ‖iteratedFDeriv ℝ 1 v x‖ := by rw [norm_fderiv_eq_iteratedFDeriv_one, mul_comm]
  have hlap_L2 : Integrable (fun x => ‖Δ v x‖ ^ 2) volume := by
    refine Integrable.mono' (hL2_2.1.const_mul 9) (hlap_cont.norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    change ‖‖Δ v x‖ ^ 2‖ ≤ 9 * ‖iteratedFDeriv ℝ 2 v x‖ ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h := hlap_pt x
    nlinarith [norm_nonneg (Δ v x), norm_nonneg (iteratedFDeriv ℝ 2 v x)]
  have hconv_L2 : Integrable (fun x => ‖fderiv ℝ v x (v x)‖ ^ 2) volume := by
    refine Integrable.mono' (hL2_1.1.const_mul (Mv ^ 2)) (hconv_cont.norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    change ‖‖fderiv ℝ v x (v x)‖ ^ 2‖ ≤ Mv ^ 2 * ‖iteratedFDeriv ℝ 1 v x‖ ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h := hconv_pt x
    have hp := pow_le_pow_left₀ (norm_nonneg _) h 2
    linarith [show (Mv * ‖iteratedFDeriv ℝ 1 v x‖) ^ 2 = Mv ^ 2 * ‖iteratedFDeriv ℝ 1 v x‖ ^ 2 by ring]
  have hF_L2 : Integrable (fun x => ‖Δ v x - fderiv ℝ v x (v x)‖ ^ 2) volume :=
    integrable_sq_sub_R3 hlap_cont hconv_cont hlap_L2 hconv_L2
  have hF_bd : (∫ x : ℝ³, ‖Δ v x - fderiv ℝ v x (v x)‖ ^ 2) ≤ CF ^ 2 := by
    have hlap_int_le : (∫ x : ℝ³, ‖Δ v x‖ ^ 2) ≤ (3 * C2) ^ 2 := by
      calc (∫ x : ℝ³, ‖Δ v x‖ ^ 2)
          ≤ ∫ x : ℝ³, 9 * ‖iteratedFDeriv ℝ 2 v x‖ ^ 2 :=
            integral_mono hlap_L2 (hL2_2.1.const_mul 9) fun x => by
              have h := hlap_pt x; nlinarith [norm_nonneg (Δ v x), norm_nonneg (iteratedFDeriv ℝ 2 v x)]
        _ = 9 * ∫ x : ℝ³, ‖iteratedFDeriv ℝ 2 v x‖ ^ 2 := integral_const_mul _ _
        _ ≤ 9 * C2 ^ 2 := mul_le_mul_of_nonneg_left hL2_2.2 (by norm_num)
        _ = (3 * C2) ^ 2 := by ring
    have hconv_int_le : (∫ x : ℝ³, ‖fderiv ℝ v x (v x)‖ ^ 2) ≤ (Mv * C1) ^ 2 := by
      calc (∫ x : ℝ³, ‖fderiv ℝ v x (v x)‖ ^ 2)
          ≤ ∫ x : ℝ³, Mv ^ 2 * ‖iteratedFDeriv ℝ 1 v x‖ ^ 2 :=
            integral_mono hconv_L2 (hL2_1.1.const_mul (Mv ^ 2)) fun x => by
              have h := hconv_pt x
              have hp := pow_le_pow_left₀ (norm_nonneg _) h 2
              linarith [show (Mv * ‖iteratedFDeriv ℝ 1 v x‖) ^ 2 = Mv ^ 2 * ‖iteratedFDeriv ℝ 1 v x‖ ^ 2 by ring]
        _ = Mv ^ 2 * ∫ x : ℝ³, ‖iteratedFDeriv ℝ 1 v x‖ ^ 2 := integral_const_mul _ _
        _ ≤ Mv ^ 2 * C1 ^ 2 := mul_le_mul_of_nonneg_left hL2_1.2 (sq_nonneg _)
        _ = (Mv * C1) ^ 2 := by ring
    have hprod_int : Integrable (fun x => ‖Δ v x‖ * ‖fderiv ℝ v x (v x)‖) volume :=
      integrable_mul_of_sq hlap_cont.norm.aestronglyMeasurable hconv_cont.norm.aestronglyMeasurable hlap_L2 hconv_L2
    have hcs : (∫ x : ℝ³, ‖Δ v x‖ * ‖fderiv ℝ v x (v x)‖) ≤ (3 * C2) * (Mv * C1) := by
      have h := cauchy_schwarz_R3 hlap_L2 hconv_L2 hprod_int
      have hsqrt : (∫ x : ℝ³, ‖Δ v x‖ * ‖fderiv ℝ v x (v x)‖) ≤
          Real.sqrt (∫ x : ℝ³, ‖Δ v x‖ ^ 2) * Real.sqrt (∫ x : ℝ³, ‖fderiv ℝ v x (v x)‖ ^ 2) := by
        rw [← Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
        exact Real.le_sqrt_of_sq_le h
      calc (∫ x : ℝ³, ‖Δ v x‖ * ‖fderiv ℝ v x (v x)‖)
          ≤ Real.sqrt ((3 * C2) ^ 2) * Real.sqrt ((Mv * C1) ^ 2) :=
            hsqrt.trans (mul_le_mul (Real.sqrt_le_sqrt hlap_int_le) (Real.sqrt_le_sqrt hconv_int_le)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        _ = (3 * C2) * (Mv * C1) := by
            rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
    have hpt_sq : ∀ x : ℝ³, ‖Δ v x - fderiv ℝ v x (v x)‖ ^ 2 ≤
        (‖Δ v x‖ ^ 2 + 2 * (‖Δ v x‖ * ‖fderiv ℝ v x (v x)‖)) + ‖fderiv ℝ v x (v x)‖ ^ 2 := by
      intro x
      have h1 : ‖Δ v x - fderiv ℝ v x (v x)‖ ≤ ‖Δ v x‖ + ‖fderiv ℝ v x (v x)‖ := norm_sub_le _ _
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      linarith [show (‖Δ v x‖ + ‖fderiv ℝ v x (v x)‖) ^ 2 =
        (‖Δ v x‖ ^ 2 + 2 * (‖Δ v x‖ * ‖fderiv ℝ v x (v x)‖)) + ‖fderiv ℝ v x (v x)‖ ^ 2 by ring]
    have hdom1 : Integrable (fun x => ‖Δ v x‖ ^ 2 + 2 * (‖Δ v x‖ * ‖fderiv ℝ v x (v x)‖)) volume :=
      hlap_L2.add (hprod_int.const_mul 2)
    have hdom : Integrable (fun x => (‖Δ v x‖ ^ 2 + 2 * (‖Δ v x‖ * ‖fderiv ℝ v x (v x)‖)) +
        ‖fderiv ℝ v x (v x)‖ ^ 2) volume := hdom1.add hconv_L2
    have hle := integral_mono hF_L2 hdom hpt_sq
    rw [integral_fun_add hdom1 hconv_L2,
      integral_fun_add hlap_L2 (hprod_int.const_mul 2), integral_const_mul] at hle
    dsimp only [CF]
    nlinarith
  have hdiss : (∫ x : ℝ³, ⟪v x, Δ v x - fderiv ℝ v x (v x)⟫_ℝ) ≤ 0 := by
    have h1 := integrable_inner_of_sq hv.continuous hlap_cont hv0 hlap_L2
    have h2 := integrable_inner_of_sq hv.continuous hconv_cont hv0 hconv_L2
    have hsub : (fun x : ℝ³ => ⟪v x, Δ v x - fderiv ℝ v x (v x)⟫_ℝ) =
        fun x => ⟪v x, Δ v x⟫_ℝ - ⟪v x, fderiv ℝ v x (v x)⟫_ℝ := by
      funext x; exact inner_sub_right _ _ _
    rw [hsub, integral_fun_sub h1 h2,
      convection_orthogonal hv hdiv hv0 hL2_1.1 hMv hv_linf, sub_zero]
    exact laplacian_dissipative hv hv0 hL2_1.1 hL2_2.1
  exact ⟨hv0, hF_L2, hF_bd, hdiss⟩

private lemma v_L2_lipschitz {T a b CF : ℝ} {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
    (hpde : ∀ x, ∀ t ∈ Ico 0 T,
      derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
        Δ (v · t) x - gradient (p · t) x)
    (hdiv : ∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0)
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hp : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) (hCF : 0 ≤ CF)
    (hvL2 : ∀ τ ∈ Icc a b, Integrable (fun x => ‖v x τ‖ ^ 2) volume)
    (hF_L2 : ∀ τ ∈ Icc a b,
      Integrable (fun x => ‖nsForce v x τ‖ ^ 2) volume ∧
        (∫ x : ℝ³, ‖nsForce v x τ‖ ^ 2) ≤ CF ^ 2) :
    (∫ x : ℝ³, ‖v x b - v x a‖ ^ 2) ≤ (CF * (b - a)) ^ 2 := by
  have ha_Ico : a ∈ Ico 0 T := ⟨ha, lt_of_le_of_lt hab hb⟩
  have hb_Ico : b ∈ Ico 0 T := ⟨le_trans ha hab, hb⟩
  have hva_cd : ContDiff ℝ ∞ (fun x => v x a) := contDiff_slice hv ha_Ico
  have hvb_cd : ContDiff ℝ ∞ (fun x => v x b) := contDiff_slice hv hb_Ico
  let w : ℝ³ → ℝ³ := fun x => v x b - v x a
  let P : ℝ³ → ℝ := fun x => ∫ τ in a..b, p x τ
  let G : ℝ³ → ℝ³ := fun x => ∫ τ in a..b, nsForce v x τ
  have hw_cd : ContDiff ℝ ∞ w := hvb_cd.sub hva_cd
  have hP_cd : ContDiff ℝ ∞ P := contDiff_intervalIntegral_smooth hp ha hab hb
  have hG_cd : ContDiff ℝ ∞ G := contDiff_intervalIntegral_smooth (contDiffOn_nsForce hv) ha hab hb
  have hw_L2 : Integrable (fun x => ‖w x‖ ^ 2) volume :=
    integrable_sq_sub_R3 hvb_cd.continuous hva_cd.continuous (hvL2 b ⟨hab, le_refl _⟩) (hvL2 a ⟨le_refl _, hab⟩)
  obtain ⟨hG_L2, hG_bd⟩ := G_L2_bound hv ha hab hb hF_L2
  have hpde_eq : ∀ x : ℝ³, w x = G x - gradient P x :=
    fun x => time_integrated_pde hpde hv hp ha hab hb x
  have hgradP_eq : gradient P = fun x => G x - w x := by
    funext x; have h := hpde_eq x; exact eq_sub_of_add_eq (by rw [h]; abel)
  have hgradP_L2 : Integrable (fun x => ‖gradient P x‖ ^ 2) volume := by
    rw [hgradP_eq]
    exact integrable_sq_sub_R3 hG_cd.continuous hw_cd.continuous hG_L2 hw_L2
  have hw_div : ∀ x : ℝ³, ∇⬝ w x = 0 := by
    intro x
    rw [divergence_eq_sum_partialDeriv]
    have hpt : ∀ i : Fin 3, partialDeriv i w x i = partialDeriv i (v · b) x i - partialDeriv i (v · a) x i := by
      intro i
      unfold partialDeriv w
      rw [fderiv_fun_sub (hvb_cd.differentiable (by simp) x) (hva_cd.differentiable (by simp) x)]
      rfl
    simp_rw [hpt, Finset.sum_sub_distrib, ← divergence_eq_sum_partialDeriv]
    rw [hdiv x b hb_Ico, hdiv x a ha_Ico, sub_zero]
  have hhelm := helmholtz_orthogonality hw_cd hP_cd hw_div hw_L2 hgradP_L2
  have hnorm_eq : (∫ x : ℝ³, ‖w x‖ ^ 2) = ∫ x : ℝ³, ⟪w x, G x⟫_ℝ := by
    have h1 : (fun x => ‖w x‖ ^ 2) = fun x => ⟪w x, G x⟫_ℝ - ⟪w x, gradient P x⟫_ℝ := by
      funext x
      rw [← real_inner_self_eq_norm_sq, hpde_eq x, inner_sub_right]
    rw [h1, integral_fun_sub
      (integrable_inner_of_sq hw_cd.continuous hG_cd.continuous hw_L2 hG_L2)
      (integrable_inner_of_sq hw_cd.continuous (continuous_gradient_of_contDiff hP_cd) hw_L2 hgradP_L2),
      hhelm, sub_zero]
  have hcs := abs_integral_inner_le_sqrt hw_cd.continuous hG_cd.continuous hw_L2 hG_L2
  rw [← hnorm_eq, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hcs
  have hsqrtG : Real.sqrt (∫ x : ℝ³, ‖G x‖ ^ 2) ≤ CF * (b - a) := by
    calc Real.sqrt (∫ x : ℝ³, ‖G x‖ ^ 2)
        ≤ Real.sqrt ((CF * (b - a)) ^ 2) := Real.sqrt_le_sqrt hG_bd
      _ = CF * (b - a) := Real.sqrt_sq (mul_nonneg hCF (sub_nonneg.mpr hab))
  have hle : (∫ x : ℝ³, ‖w x‖ ^ 2) ≤ Real.sqrt (∫ x : ℝ³, ‖w x‖ ^ 2) * (CF * (b - a)) :=
    hcs.trans (mul_le_mul_of_nonneg_left hsqrtG (Real.sqrt_nonneg _))
  have hnn : 0 ≤ ∫ x : ℝ³, ‖w x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hsq : (Real.sqrt (∫ x : ℝ³, ‖w x‖ ^ 2)) ^ 2 = ∫ x : ℝ³, ‖w x‖ ^ 2 := Real.sq_sqrt hnn
  have hsqrt_le : Real.sqrt (∫ x : ℝ³, ‖w x‖ ^ 2) ≤ CF * (b - a) := by
    by_cases h0 : Real.sqrt (∫ x : ℝ³, ‖w x‖ ^ 2) = 0
    · rw [h0]; exact mul_nonneg hCF (sub_nonneg.mpr hab)
    · have hpos : 0 < Real.sqrt (∫ x : ℝ³, ‖w x‖ ^ 2) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      nlinarith
  calc (∫ x : ℝ³, ‖w x‖ ^ 2) = (Real.sqrt (∫ x : ℝ³, ‖w x‖ ^ 2)) ^ 2 := hsq.symm
    _ ≤ (CF * (b - a)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2

private lemma energy_increment_bound {T a b CF : ℝ} {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
    (hpde : ∀ x, ∀ t ∈ Ico 0 T,
      derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
        Δ (v · t) x - gradient (p · t) x)
    (hdiv : ∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0)
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hp : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) (hCF : 0 ≤ CF)
    (hvL2 : ∀ τ ∈ Icc a b, Integrable (fun x => ‖v x τ‖ ^ 2) volume)
    (hF_L2 : ∀ τ ∈ Icc a b,
      Integrable (fun x => ‖nsForce v x τ‖ ^ 2) volume ∧
        (∫ x : ℝ³, ‖nsForce v x τ‖ ^ 2) ≤ CF ^ 2)
    (hdiss : ∀ τ ∈ Icc a b, (∫ x : ℝ³, ⟪v x τ, nsForce v x τ⟫_ℝ) ≤ 0) :
    (∫ x : ℝ³, ‖v x b‖ ^ 2) - (∫ x : ℝ³, ‖v x a‖ ^ 2) ≤ 2 * CF ^ 2 * (b - a) ^ 2 := by
  have ha_Ico : a ∈ Ico 0 T := ⟨ha, lt_of_le_of_lt hab hb⟩
  have hb_Ico : b ∈ Ico 0 T := ⟨le_trans ha hab, hb⟩
  have hva_cd : ContDiff ℝ ∞ (fun x => v x a) := contDiff_slice hv ha_Ico
  have hvb_cd : ContDiff ℝ ∞ (fun x => v x b) := contDiff_slice hv hb_Ico
  let wp : ℝ³ → ℝ³ := fun x => v x b + v x a
  let wm : ℝ³ → ℝ³ := fun x => v x b - v x a
  let P : ℝ³ → ℝ := fun x => ∫ τ in a..b, p x τ
  let G : ℝ³ → ℝ³ := fun x => ∫ τ in a..b, nsForce v x τ
  have hwp_cd : ContDiff ℝ ∞ wp := hvb_cd.add hva_cd
  have hwm_cd : ContDiff ℝ ∞ wm := hvb_cd.sub hva_cd
  have hP_cd : ContDiff ℝ ∞ P := contDiff_intervalIntegral_smooth hp ha hab hb
  have hG_cd : ContDiff ℝ ∞ G := contDiff_intervalIntegral_smooth (contDiffOn_nsForce hv) ha hab hb
  have hwp_L2 : Integrable (fun x => ‖wp x‖ ^ 2) volume :=
    integrable_sq_add_R3 hvb_cd.continuous hva_cd.continuous (hvL2 b ⟨hab, le_refl _⟩) (hvL2 a ⟨le_refl _, hab⟩)
  have hwm_L2 : Integrable (fun x => ‖wm x‖ ^ 2) volume :=
    integrable_sq_sub_R3 hvb_cd.continuous hva_cd.continuous (hvL2 b ⟨hab, le_refl _⟩) (hvL2 a ⟨le_refl _, hab⟩)
  obtain ⟨hG_L2, _⟩ := G_L2_bound hv ha hab hb hF_L2
  have hpde_eq : ∀ x : ℝ³, wm x = G x - gradient P x :=
    fun x => time_integrated_pde hpde hv hp ha hab hb x
  have hgradP_eq : gradient P = fun x => G x - wm x := by
    funext x; have h := hpde_eq x; exact eq_sub_of_add_eq (by rw [h]; abel)
  have hgradP_L2 : Integrable (fun x => ‖gradient P x‖ ^ 2) volume := by
    rw [hgradP_eq]
    exact integrable_sq_sub_R3 hG_cd.continuous hwm_cd.continuous hG_L2 hwm_L2
  have hwp_div : ∀ x : ℝ³, ∇⬝ wp x = 0 := by
    intro x
    rw [divergence_eq_sum_partialDeriv]
    have hpt : ∀ i : Fin 3, partialDeriv i wp x i = partialDeriv i (v · b) x i + partialDeriv i (v · a) x i := by
      intro i
      unfold partialDeriv wp
      rw [fderiv_fun_add (hvb_cd.differentiable (by simp) x) (hva_cd.differentiable (by simp) x)]
      rfl
    simp_rw [hpt, Finset.sum_add_distrib, ← divergence_eq_sum_partialDeriv]
    rw [hdiv x b hb_Ico, hdiv x a ha_Ico, add_zero]
  have hhelm := helmholtz_orthogonality hwp_cd hP_cd hwp_div hwp_L2 hgradP_L2
  have hdiff_eq : (∫ x : ℝ³, ‖v x b‖ ^ 2) - (∫ x : ℝ³, ‖v x a‖ ^ 2) =
      ∫ τ in a..b, ∫ x : ℝ³, ⟪wp x, nsForce v x τ⟫_ℝ := by
    have hpt : (fun x : ℝ³ => ‖v x b‖ ^ 2 - ‖v x a‖ ^ 2) =
        fun x => ⟪wp x, G x⟫_ℝ - ⟪wp x, gradient P x⟫_ℝ := by
      funext x
      have h1 : ‖v x b‖ ^ 2 - ‖v x a‖ ^ 2 = ⟪wp x, wm x⟫_ℝ := by
        simp only [wp, wm, inner_add_left, inner_sub_right, real_inner_self_eq_norm_sq,
          real_inner_comm (v x a) (v x b)]
        ring
      rw [h1, hpde_eq x, inner_sub_right]
    rw [← integral_fun_sub (hvL2 b ⟨hab, le_refl _⟩) (hvL2 a ⟨le_refl _, hab⟩), hpt,
      integral_fun_sub
        (integrable_inner_of_sq hwp_cd.continuous hG_cd.continuous hwp_L2 hG_L2)
        (integrable_inner_of_sq hwp_cd.continuous (continuous_gradient_of_contDiff hP_cd) hwp_L2 hgradP_L2),
      hhelm, sub_zero]
    exact inner_G_eq_intervalIntegral hv hwp_cd.continuous hwp_L2 ha hab hb hF_L2
  rw [hdiff_eq]
  have hF_cd : ContDiffOn ℝ ∞ (↿(nsForce v)) (univ ×ˢ Ico 0 T) := contDiffOn_nsForce hv
  have hpt_τ : ∀ τ ∈ Icc a b, (∫ x : ℝ³, ⟪wp x, nsForce v x τ⟫_ℝ) ≤ 2 * CF ^ 2 * (b - a) := by
    intro τ hτ
    have hτ_Ico : τ ∈ Ico 0 T := ⟨le_trans ha hτ.1, lt_of_le_of_lt hτ.2 hb⟩
    have hvτ_cd : ContDiff ℝ ∞ (fun x => v x τ) := contDiff_slice hv hτ_Ico
    have hFτ_cont : Continuous (fun x => nsForce v x τ) := (contDiff_slice hF_cd hτ_Ico).continuous
    obtain ⟨hFτ_L2, hFτ_bd⟩ := hF_L2 τ hτ
    have hvτ_L2 : Integrable (fun x => ‖v x τ‖ ^ 2) volume := hvL2 τ hτ
    have hsplit : (fun x : ℝ³ => ⟪wp x, nsForce v x τ⟫_ℝ) =
        fun x => (2 * ⟪v x τ, nsForce v x τ⟫_ℝ + ⟪v x b - v x τ, nsForce v x τ⟫_ℝ) +
          ⟪v x a - v x τ, nsForce v x τ⟫_ℝ := by
      funext x
      have hvec : wp x = (2 : ℝ) • v x τ + (v x b - v x τ) + (v x a - v x τ) := by
        dsimp only [wp]; rw [two_smul]; abel
      rw [hvec, inner_add_left, inner_add_left, inner_smul_left]
      simp
    have hI0 : Integrable (fun x => 2 * ⟪v x τ, nsForce v x τ⟫_ℝ) volume :=
      (integrable_inner_of_sq hvτ_cd.continuous hFτ_cont hvτ_L2 hFτ_L2).const_mul 2
    have hdb_L2 : Integrable (fun x => ‖v x b - v x τ‖ ^ 2) volume :=
      integrable_sq_sub_R3 hvb_cd.continuous hvτ_cd.continuous (hvL2 b ⟨hab, le_refl _⟩) hvτ_L2
    have hda_L2 : Integrable (fun x => ‖v x a - v x τ‖ ^ 2) volume :=
      integrable_sq_sub_R3 hva_cd.continuous hvτ_cd.continuous (hvL2 a ⟨le_refl _, hab⟩) hvτ_L2
    have hI1 : Integrable (fun x => ⟪v x b - v x τ, nsForce v x τ⟫_ℝ) volume :=
      integrable_inner_of_sq (hvb_cd.continuous.sub hvτ_cd.continuous) hFτ_cont hdb_L2 hFτ_L2
    have hI2 : Integrable (fun x => ⟪v x a - v x τ, nsForce v x τ⟫_ℝ) volume :=
      integrable_inner_of_sq (hva_cd.continuous.sub hvτ_cd.continuous) hFτ_cont hda_L2 hFτ_L2
    have hI01 : Integrable (fun x => 2 * ⟪v x τ, nsForce v x τ⟫_ℝ + ⟪v x b - v x τ, nsForce v x τ⟫_ℝ) volume :=
      hI0.add hI1
    rw [hsplit, integral_fun_add hI01 hI2, integral_fun_add hI0 hI1, integral_const_mul]
    have hterm0 : 2 * ∫ x : ℝ³, ⟪v x τ, nsForce v x τ⟫_ℝ ≤ 0 := by
      linarith [hdiss τ hτ]
    have hlip_b : (∫ x : ℝ³, ‖v x b - v x τ‖ ^ 2) ≤ (CF * (b - τ)) ^ 2 :=
      v_L2_lipschitz hpde hdiv hv hp (le_trans ha hτ.1) hτ.2 hb hCF
        (fun s hs => hvL2 s ⟨le_trans hτ.1 hs.1, hs.2⟩)
        (fun s hs => hF_L2 s ⟨le_trans hτ.1 hs.1, hs.2⟩)
    have hlip_a : (∫ x : ℝ³, ‖v x a - v x τ‖ ^ 2) ≤ (CF * (τ - a)) ^ 2 := by
      have heq : (fun x : ℝ³ => ‖v x a - v x τ‖ ^ 2) = fun x => ‖v x τ - v x a‖ ^ 2 := by
        funext x; rw [norm_sub_rev]
      rw [heq]
      exact v_L2_lipschitz hpde hdiv hv hp ha hτ.1 (lt_of_le_of_lt hτ.2 hb) hCF
        (fun s hs => hvL2 s ⟨hs.1, le_trans hs.2 hτ.2⟩)
        (fun s hs => hF_L2 s ⟨hs.1, le_trans hs.2 hτ.2⟩)
    have hterm1 : (∫ x : ℝ³, ⟪v x b - v x τ, nsForce v x τ⟫_ℝ) ≤ CF ^ 2 * (b - a) := by
      have hcs := abs_integral_inner_le_sqrt (hvb_cd.continuous.sub hvτ_cd.continuous) hFτ_cont hdb_L2 hFτ_L2
      simp only [Pi.sub_apply] at hcs
      have h1 : Real.sqrt (∫ x : ℝ³, ‖v x b - v x τ‖ ^ 2) ≤ CF * (b - τ) := by
        calc Real.sqrt (∫ x : ℝ³, ‖v x b - v x τ‖ ^ 2)
            ≤ Real.sqrt ((CF * (b - τ)) ^ 2) := Real.sqrt_le_sqrt hlip_b
          _ = CF * (b - τ) := Real.sqrt_sq (mul_nonneg hCF (sub_nonneg.mpr hτ.2))
      have h2 : Real.sqrt (∫ x : ℝ³, ‖nsForce v x τ‖ ^ 2) ≤ CF := by
        calc Real.sqrt (∫ x : ℝ³, ‖nsForce v x τ‖ ^ 2)
            ≤ Real.sqrt (CF ^ 2) := Real.sqrt_le_sqrt hFτ_bd
          _ = CF := Real.sqrt_sq hCF
      have h3 := (le_abs_self _).trans (hcs.trans (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (mul_nonneg hCF (sub_nonneg.mpr hτ.2))))
      have hba : b - τ ≤ b - a := by linarith [hτ.1]
      nlinarith [sq_nonneg CF]
    have hterm2 : (∫ x : ℝ³, ⟪v x a - v x τ, nsForce v x τ⟫_ℝ) ≤ CF ^ 2 * (b - a) := by
      have hcs := abs_integral_inner_le_sqrt (hva_cd.continuous.sub hvτ_cd.continuous) hFτ_cont hda_L2 hFτ_L2
      simp only [Pi.sub_apply] at hcs
      have h1 : Real.sqrt (∫ x : ℝ³, ‖v x a - v x τ‖ ^ 2) ≤ CF * (τ - a) := by
        calc Real.sqrt (∫ x : ℝ³, ‖v x a - v x τ‖ ^ 2)
            ≤ Real.sqrt ((CF * (τ - a)) ^ 2) := Real.sqrt_le_sqrt hlip_a
          _ = CF * (τ - a) := Real.sqrt_sq (mul_nonneg hCF (sub_nonneg.mpr hτ.1))
      have h2 : Real.sqrt (∫ x : ℝ³, ‖nsForce v x τ‖ ^ 2) ≤ CF := by
        calc Real.sqrt (∫ x : ℝ³, ‖nsForce v x τ‖ ^ 2)
            ≤ Real.sqrt (CF ^ 2) := Real.sqrt_le_sqrt hFτ_bd
          _ = CF := Real.sqrt_sq hCF
      have h3 := (le_abs_self _).trans (hcs.trans (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (mul_nonneg hCF (sub_nonneg.mpr hτ.1))))
      have hba : τ - a ≤ b - a := by linarith [hτ.2]
      nlinarith [sq_nonneg CF]
    linarith
  have hint_τ : IntervalIntegrable (fun τ => ∫ x : ℝ³, ⟪wp x, nsForce v x τ⟫_ℝ) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact (integrable_inner_nsForce_prod hv hwp_cd.continuous hwp_L2 ha hb hF_L2).integral_prod_right
  calc (∫ τ in a..b, ∫ x : ℝ³, ⟪wp x, nsForce v x τ⟫_ℝ)
      ≤ ∫ _τ in a..b, 2 * CF ^ 2 * (b - a) :=
        intervalIntegral.integral_mono_on hab hint_τ intervalIntegrable_const hpt_τ
    _ = 2 * CF ^ 2 * (b - a) ^ 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma eq_zero_of_integral_norm_sq_eq_zero {u : ℝ³ → ℝ³} (hu : Continuous u)
    (hint : Integrable (fun x => ‖u x‖ ^ 2) volume)
    (h0 : (∫ x : ℝ³, ‖u x‖ ^ 2) = 0) (x : ℝ³) : u x = 0 := by
  by_contra hne
  have hpos : 0 < ‖u x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  let U : Set ℝ³ := {y : ℝ³ | 0 < ‖u y‖ ^ 2}
  have hU_open : IsOpen U := isOpen_lt continuous_const (hu.norm.pow 2)
  have hU_pos : (0 : ℝ≥0∞) < volume U := hU_open.measure_pos volume ⟨x, hpos⟩
  have hae : (fun y : ℝ³ => ‖u y‖ ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint).mp h0
  have hU_sub : U ⊆ {y : ℝ³ | (‖u y‖ ^ 2) ≠ (0 : ℝ)} := fun y hy => ne_of_gt hy
  have hU_zero : volume U = 0 := measure_mono_null hU_sub (ae_iff.mp hae)
  exact (ne_of_gt hU_pos) hU_zero

private lemma zero_data_vanishes {T : ℝ} {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
    (hpde : ∀ x, ∀ t ∈ Ico 0 T,
      derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
        Δ (v · t) x - gradient (p · t) x)
    (hdiv : ∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0)
    (hzero : ∀ x, v x 0 = 0)
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hp : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T))
    (hHm : ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',
      eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C)
    (x : ℝ³) {t₀ : ℝ} (ht₀ : t₀ ∈ Ico 0 T) : v x t₀ = 0 := by
  rcases eq_or_lt_of_le ht₀.1 with h0 | ht₀_pos
  · rw [← h0]; exact hzero x
  · obtain ⟨C0', hC0'⟩ := hHm 0 t₀ ht₀.2
    obtain ⟨C1', hC1'⟩ := hHm 1 t₀ ht₀.2
    obtain ⟨C2', hC2'⟩ := hHm 2 t₀ ht₀.2
    obtain ⟨C3', hC3'⟩ := hHm 3 t₀ ht₀.2
    let C0 : ℝ := max C0' 0
    let C1 : ℝ := max C1' 0
    let C2 : ℝ := max C2' 0
    let C3 : ℝ := max C3' 0
    have hC0 : 0 ≤ C0 := le_max_right _ _
    have hC1 : 0 ≤ C1 := le_max_right _ _
    have hC2 : 0 ≤ C2 := le_max_right _ _
    have hC3 : 0 ≤ C3 := le_max_right _ _
    let Mv : ℝ := C0 + 3 * C1 + 3 * C2 + C3
    let CF : ℝ := 3 * C2 + Mv * C1
    have hCF : 0 ≤ CF := by dsimp only [CF, Mv]; positivity
    have hslice : ∀ τ ∈ Icc 0 t₀,
        Integrable (fun y => ‖v y τ‖ ^ 2) volume ∧
          Integrable (fun y => ‖nsForce v y τ‖ ^ 2) volume ∧
          (∫ y : ℝ³, ‖nsForce v y τ‖ ^ 2) ≤ CF ^ 2 ∧
          (∫ y : ℝ³, ⟪v y τ, nsForce v y τ⟫_ℝ) ≤ 0 := by
      intro τ hτ
      have hτ_Ico : τ ∈ Ico 0 T := ⟨hτ.1, lt_of_le_of_lt hτ.2 ht₀.2⟩
      exact nsForce_L2_and_dissipative (contDiff_slice hv hτ_Ico) (fun y => hdiv y τ hτ_Ico)
        hC0 hC1 hC2 hC3
        ((hC0' τ hτ).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
        ((hC1' τ hτ).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
        ((hC2' τ hτ).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
        ((hC3' τ hτ).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    let E : ℝ → ℝ := fun s => ∫ y : ℝ³, ‖v y s‖ ^ 2
    have hE0 : E 0 = 0 := by simp [E, hzero]
    have hE_le : ∀ N : ℕ, E t₀ ≤ 2 * CF ^ 2 * t₀ ^ 2 / ((N : ℝ) + 1) := by
      intro N
      let n : ℝ := (N : ℝ) + 1
      have hn : 0 < n := by positivity
      let tgrid : ℕ → ℝ := fun j => (j : ℝ) * t₀ / n
      have hstep : ∀ j ∈ Finset.range (N + 1),
          E (tgrid (j + 1)) - E (tgrid j) ≤ 2 * CF ^ 2 * (t₀ / n) ^ 2 := by
        intro j hj
        have hj_lt : j < N + 1 := Finset.mem_range.mp hj
        have ha : 0 ≤ tgrid j := by dsimp only [tgrid]; positivity
        have hab : tgrid j ≤ tgrid (j + 1) := by
          dsimp only [tgrid]
          apply div_le_div_of_nonneg_right _ (le_of_lt hn)
          have h1 : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
          exact mul_le_mul_of_nonneg_right h1 (le_of_lt ht₀_pos)
        have hbt0 : tgrid (j + 1) ≤ t₀ := by
          dsimp only [tgrid]
          rw [div_le_iff₀ hn]
          have h1 : ((j + 1 : ℕ) : ℝ) ≤ n := by
            dsimp only [n]; exact_mod_cast Nat.succ_le_of_lt hj_lt
          nlinarith
        have hinc := energy_increment_bound hpde hdiv hv hp ha hab (lt_of_le_of_lt hbt0 ht₀.2) hCF
          (fun τ hτ => (hslice τ ⟨le_trans ha hτ.1, le_trans hτ.2 hbt0⟩).1)
          (fun τ hτ => ⟨(hslice τ ⟨le_trans ha hτ.1, le_trans hτ.2 hbt0⟩).2.1,
            (hslice τ ⟨le_trans ha hτ.1, le_trans hτ.2 hbt0⟩).2.2.1⟩)
          (fun τ hτ => (hslice τ ⟨le_trans ha hτ.1, le_trans hτ.2 hbt0⟩).2.2.2)
        have hdiff : tgrid (j + 1) - tgrid j = t₀ / n := by
          dsimp only [tgrid]; push_cast; field_simp [ne_of_gt hn]; ring
        rw [hdiff] at hinc
        exact hinc
      have htel : ∑ j ∈ Finset.range (N + 1), (E (tgrid (j + 1)) - E (tgrid j)) =
          E (tgrid (N + 1)) - E (tgrid 0) :=
        Finset.sum_range_sub (fun j => E (tgrid j)) (N + 1)
      have htn : tgrid (N + 1) = t₀ := by
        dsimp only [tgrid, n]; push_cast; field_simp [ne_of_gt hn]
      have ht0_eq : tgrid 0 = 0 := by simp [tgrid]
      have hsum_le := Finset.sum_le_sum hstep
      rw [htel, htn, ht0_eq, hE0, sub_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
      have halg : ((N + 1 : ℕ) : ℝ) * (2 * CF ^ 2 * (t₀ / n) ^ 2) = 2 * CF ^ 2 * t₀ ^ 2 / n := by
        dsimp only [n]; push_cast; field_simp [ne_of_gt hn]
      linarith
    have hlim : Tendsto (fun N : ℕ => 2 * CF ^ 2 * t₀ ^ 2 / ((N : ℝ) + 1)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have heq : (fun N : ℕ => 2 * CF ^ 2 * t₀ ^ 2 / ((N : ℝ) + 1)) =
          fun N : ℕ => (2 * CF ^ 2 * t₀ ^ 2) * ((1 : ℝ) / ((N : ℝ) + 1)) := by
        funext N; ring
      rw [heq]; simpa using hinv.const_mul _
    have hE_le0 : E t₀ ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Filter.Eventually.of_forall hE_le)
    have hE_nn : 0 ≤ E t₀ := integral_nonneg fun _ => sq_nonneg _
    have hE_zero : E t₀ = 0 := le_antisymm hE_le0 hE_nn
    exact eq_zero_of_integral_norm_sq_eq_zero (contDiff_slice hv ht₀).continuous
      (hslice t₀ ⟨le_of_lt ht₀_pos, le_refl _⟩).1 hE_zero x

end TimeIntegratedEnergyCascade

section HouseholderSymmetry

private noncomputable def e0 : ℝ³ := EuclideanSpace.single 0 1

private lemma norm_e0 : ‖e0‖ = 1 := by
  simp [e0]

private noncomputable def householderMap (z : ℝ³) : ℝ³ →ₗ[ℝ] ℝ³ where
  toFun x := x - (2 * ⟪x, z⟫_ℝ / ‖z‖ ^ 2) • z
  map_add' x y := by
    rw [inner_add_left]
    have h : 2 * (⟪x, z⟫_ℝ + ⟪y, z⟫_ℝ) / ‖z‖ ^ 2 =
        2 * ⟪x, z⟫_ℝ / ‖z‖ ^ 2 + 2 * ⟪y, z⟫_ℝ / ‖z‖ ^ 2 := by ring
    rw [h, add_smul]
    abel
  map_smul' c x := by
    rw [inner_smul_left]
    simp only [conj_trivial, RingHom.id_apply, smul_sub, smul_smul]
    congr 2; ring

private lemma householderMap_involutive {z : ℝ³} (hz : z ≠ 0) :
    Function.Involutive (householderMap z) := by
  intro x
  have hz2 : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  simp only [householderMap, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left, inner_smul_left,
    conj_trivial, real_inner_self_eq_norm_sq]
  have hcoef : 2 * (⟪x, z⟫_ℝ - 2 * ⟪x, z⟫_ℝ / ‖z‖ ^ 2 * ‖z‖ ^ 2) / ‖z‖ ^ 2 =
      -(2 * ⟪x, z⟫_ℝ / ‖z‖ ^ 2) := by
    field_simp [hz2]; ring
  rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]

private lemma householderMap_norm {z : ℝ³} (hz : z ≠ 0) (x : ℝ³) :
    ‖householderMap z x‖ = ‖x‖ := by
  have hz2 : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hsq : ‖householderMap z x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [householderMap, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq,
      real_inner_comm z x]
    field_simp [hz2]; ring
  nlinarith [norm_nonneg (householderMap z x), norm_nonneg x]

private lemma exists_involutive_iso_align (w : ℝ³) :
    ∃ Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³, (∀ x, Q (Q x) = x) ∧
      Q w = ‖w‖ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
  by_cases hwe : w = ‖w‖ • e0
  · exact ⟨LinearIsometryEquiv.refl ℝ ℝ³, fun _ => rfl, hwe⟩
  · let z : ℝ³ := w - ‖w‖ • e0
    have hz : z ≠ 0 := sub_ne_zero.mpr hwe
    have hz2 : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
    let Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
      { toLinearEquiv := LinearEquiv.ofInvolutive (householderMap z) (householderMap_involutive hz)
        norm_map' := householderMap_norm hz }
    refine ⟨Q, fun x => householderMap_involutive hz x, ?_⟩
    change w - (2 * ⟪w, z⟫_ℝ / ‖z‖ ^ 2) • z = ‖w‖ • e0
    have hnorm_z : ‖z‖ ^ 2 = 2 * ⟪w, z⟫_ℝ := by
      have h1 : ‖z‖ ^ 2 = ‖w‖ ^ 2 - 2 * ‖w‖ * ⟪w, e0⟫_ℝ + ‖w‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [z, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          conj_trivial, real_inner_self_eq_norm_sq, norm_e0, real_inner_comm e0 w]
        ring
      have h2 : 2 * ⟪w, z⟫_ℝ = 2 * ‖w‖ ^ 2 - 2 * ‖w‖ * ⟪w, e0⟫_ℝ := by
        simp only [z, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
        ring
      linarith
    rw [hnorm_z, div_self (by rwa [← hnorm_z]), one_smul]
    dsimp only [z]; abel

private lemma Q_clm_apply (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (x : ℝ³) : Q.toContinuousLinearMap x = Q x := rfl

private lemma fderiv_conj_iso (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) {u : ℝ³ → ℝ³} (hu : Differentiable ℝ u)
    (x : ℝ³) :
    fderiv ℝ (fun y => Q (u (Q y))) x =
      Q.toContinuousLinearMap.comp ((fderiv ℝ u (Q x)).comp Q.toContinuousLinearMap) := by
  have h1 : HasFDerivAt (fun y => Q y) Q.toContinuousLinearMap x := Q.toContinuousLinearMap.hasFDerivAt
  have h2 : HasFDerivAt u (fderiv ℝ u (Q x)) (Q x) := (hu (Q x)).hasFDerivAt
  have h3 : HasFDerivAt (fun y => Q y) Q.toContinuousLinearMap (u (Q x)) := Q.toContinuousLinearMap.hasFDerivAt
  exact (h3.comp x (h2.comp x h1)).fderiv

private lemma divergence_conj_iso (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (hQ : ∀ x, Q (Q x) = x)
    {u : ℝ³ → ℝ³} (hu : Differentiable ℝ u) (x : ℝ³) :
    ∇⬝ (fun y => Q (u (Q y))) x = ∇⬝ u (Q x) := by
  unfold divergence
  rw [fderiv_conj_iso Q hu x]
  have hsymm : Q.symm = Q := by
    apply LinearIsometryEquiv.ext; intro y
    exact Q.symm_apply_eq.mpr (hQ y).symm
  have heq : (Q.toContinuousLinearMap.comp ((fderiv ℝ u (Q x)).comp Q.toContinuousLinearMap)).toLinearMap =
      Q.toLinearEquiv.conj (fderiv ℝ u (Q x)).toLinearMap := by
    apply LinearMap.ext; intro y
    change Q ((fderiv ℝ u (Q x)) (Q y)) = Q ((fderiv ℝ u (Q x)) (Q.symm y))
    rw [hsymm]
  rw [heq]
  exact LinearMap.trace_conj' (fderiv ℝ u (Q x)).toLinearMap Q.toLinearEquiv

private lemma gradient_comp_iso (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (hQ : ∀ x, Q (Q x) = x)
    {p : ℝ³ → ℝ} (hp : Differentiable ℝ p) (x : ℝ³) :
    gradient (fun y => p (Q y)) x = Q (gradient p (Q x)) := by
  apply ext_inner_right ℝ
  intro y
  have hfd : fderiv ℝ (fun z => p (Q z)) x = (fderiv ℝ p (Q x)).comp Q.toContinuousLinearMap :=
    ((hp (Q x)).hasFDerivAt.comp x Q.toContinuousLinearMap.hasFDerivAt).fderiv
  have h1 : ⟪gradient (fun z => p (Q z)) x, y⟫_ℝ = (fderiv ℝ (fun z => p (Q z)) x) y := by
    simp [gradient, InnerProductSpace.toDual_symm_apply]
  have h2 : ⟪gradient p (Q x), Q y⟫_ℝ = (fderiv ℝ p (Q x)) (Q y) := by
    simp [gradient, InnerProductSpace.toDual_symm_apply]
  have h3 : ⟪Q (gradient p (Q x)), y⟫_ℝ = ⟪gradient p (Q x), Q y⟫_ℝ := by
    calc ⟪Q (gradient p (Q x)), y⟫_ℝ
        = ⟪Q (Q (gradient p (Q x))), Q y⟫_ℝ := (Q.inner_map_map _ _).symm
      _ = ⟪gradient p (Q x), Q y⟫_ℝ := by rw [hQ]
  rw [h1, hfd, ContinuousLinearMap.comp_apply, Q_clm_apply, ← h2, h3]

private lemma gradient_rescale {f : ℝ³ → ℝ} (hf : ContDiff ℝ ∞ f) (α c : ℝ) (x : ℝ³) :
    gradient (fun y : ℝ³ => c * f (α • y)) x = (c * α) • gradient f (α • x) := by
  have hcd_comp : ContDiff ℝ ∞ (fun y : ℝ³ => f (α • y)) :=
    hf.comp (contDiff_id.const_smul α)
  have hd_comp : DifferentiableAt ℝ (fun y : ℝ³ => f (α • y)) x :=
    hcd_comp.differentiable (by simp) x
  simp only [gradient, ← smul_eq_mul]
  rw [fderiv_fun_const_smul hd_comp c, fderiv_comp_smul α, smul_smul, map_smul]
  simp only [smul_eq_mul]

private lemma laplacian_conj_iso (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    {u : ℝ³ → ℝ³} (hu : ContDiff ℝ ∞ u) (x : ℝ³) :
    Δ (fun y => Q (u (Q y))) x = Q (Δ u (Q x)) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let bQ := b.map Q
  have h1 := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    (fun y => Q (u (Q y))) b) x
  have h2 := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u bQ) (Q x)
  rw [h1, h2, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have huQ : ContDiff ℝ ∞ (fun y => u (Q y)) := hu.comp Q.toContinuousLinearMap.contDiff
  have h2le : ((2 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hleft := Q.toContinuousLinearMap.iteratedFDeriv_comp_left (f := fun y => u (Q y))
    (huQ.contDiffAt.of_le h2le) (x := x) (i := 2) (by rfl)
  have hright := Q.toContinuousLinearMap.iteratedFDeriv_comp_right (f := u)
    (hu.of_le h2le) x (i := 2) (by rfl)
  have hcomp : (fun y => Q (u (Q y))) = Q.toContinuousLinearMap ∘ (fun y => u (Q y)) := rfl
  rw [hcomp, hleft]
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, Q_clm_apply]
  have hcomp2 : (fun y => u (Q y)) = u ∘ Q.toContinuousLinearMap := rfl
  rw [hcomp2, hright]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  congr 1
  ext j
  fin_cases j <;> rfl

private lemma laplacian_rescale {f : ℝ³ → ℝ³} (hf : ContDiff ℝ ∞ f) (α γ : ℝ) (x : ℝ³) :
    Δ (fun y : ℝ³ => γ • f (α • y)) x = (γ * α ^ 2) • Δ f (α • x) := by
  have h1 := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis
    (fun y : ℝ³ => γ • f (α • y))) x
  have h2 := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis f) (α • x)
  rw [h1, h2, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hcd_comp : ContDiff ℝ ∞ (fun y : ℝ³ => f (α • y)) :=
    hf.comp (contDiff_id.const_smul α)
  rw [iteratedFDeriv_const_smul_apply' (hcd_comp.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
  have hcomp := congrFun (iteratedFDeriv_comp_const_smul (i := 2) (f := f) α
    (hf.of_le (WithTop.coe_le_coe.mpr le_top))) x
  rw [hcomp]
  simp only [smul_apply, smul_smul]

private lemma norm_iteratedFDeriv_conj_iso (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    {u : ℝ³ → ℝ³} (hu : ContDiff ℝ ∞ u) (m : ℕ) (x : ℝ³) :
    ‖iteratedFDeriv ℝ m (fun y => Q (u (Q y))) x‖ = ‖iteratedFDeriv ℝ m u (Q x)‖ := by
  have _ := hu
  have hcomp1 : (fun y => Q (u (Q y))) = Q ∘ (fun y => u (Q y)) := rfl
  have hcomp2 : (fun y => u (Q y)) = u ∘ Q := rfl
  rw [hcomp1, Q.norm_iteratedFDeriv_comp_left (f := fun y => u (Q y)) x (i := m),
    hcomp2, Q.norm_iteratedFDeriv_comp_right (f := u) x (i := m)]


private lemma norm_iteratedFDeriv_symm0 (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    {lam : ℝ} (hlam : 0 < lam) {u : ℝ³ → ℝ³} (hu : ContDiff ℝ ∞ u) (m : ℕ) (x : ℝ³) :
    ‖iteratedFDeriv ℝ m (fun z => lam • Q (u (lam • Q z))) x‖ =
      lam ^ (m + 1) * ‖iteratedFDeriv ℝ m u (lam • Q x)‖ := by
  let h : ℝ³ → ℝ³ := fun w => u (lam • w)
  have hh : ContDiff ℝ ∞ h := hu.comp (contDiff_id.const_smul lam)
  let g : ℝ³ → ℝ³ := fun w => lam • h w
  have hg : ContDiff ℝ ∞ g := hh.const_smul lam
  have hfun : (fun z => lam • Q (u (lam • Q z))) = fun z => Q (g (Q z)) := by
    funext z; simp only [g, h, map_smul]
  rw [hfun, norm_iteratedFDeriv_conj_iso Q hg m x]
  change ‖iteratedFDeriv ℝ m (fun w => lam • h w) (Q x)‖ = _
  rw [iteratedFDeriv_const_smul_apply' (hh.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
  have hcomp := congrFun (iteratedFDeriv_comp_const_smul (i := m) (f := u) lam
    (hu.of_le (WithTop.coe_le_coe.mpr le_top))) (Q x)
  change ‖lam • iteratedFDeriv ℝ m (fun w => u (lam • w)) (Q x)‖ = _
  rw [hcomp, norm_smul, norm_smul, Real.norm_of_nonneg (le_of_lt hlam),
    Real.norm_of_nonneg (pow_nonneg (le_of_lt hlam) m), pow_succ]
  ring

private lemma fderiv_symm0 (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (hQ : ∀ x, Q (Q x) = x) (lam : ℝ)
    {u : ℝ³ → ℝ³} (hu : ContDiff ℝ ∞ u) (x w : ℝ³) :
    fderiv ℝ (fun z => lam • Q (u (lam • Q z))) x (lam • Q w) =
      lam ^ 3 • Q (fderiv ℝ u (lam • Q x) w) := by
  let g : ℝ³ → ℝ³ := fun y => lam • u (lam • y)
  have hg : ContDiff ℝ ∞ g := (hu.comp (contDiff_id.const_smul lam)).const_smul lam
  have hfun : (fun z => lam • Q (u (lam • Q z))) = fun z => Q (g (Q z)) := by
    funext z; simp only [g, map_smul]
  rw [hfun, fderiv_conj_iso Q (hg.differentiable (by simp)) x]
  simp only [ContinuousLinearMap.comp_apply, Q_clm_apply, map_smul, hQ]
  have hfd_g : fderiv ℝ g (Q x) = (lam ^ 2) • fderiv ℝ u (lam • Q x) := by
    have hcomp_diff : DifferentiableAt ℝ (fun y => u (lam • y)) (Q x) :=
      (hu.comp (contDiff_id.const_smul lam)).differentiable (by simp) _
    change fderiv ℝ (fun y => lam • u (lam • y)) (Q x) = _
    rw [fderiv_fun_const_smul hcomp_diff lam, fderiv_comp_smul lam, smul_smul, sq]
  rw [hfd_g, smul_apply, map_smul, smul_smul]
  congr 1
  ring

private lemma laplacian_symm0 (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (lam : ℝ)
    {u : ℝ³ → ℝ³} (hu : ContDiff ℝ ∞ u) (x : ℝ³) :
    Δ (fun z => lam • Q (u (lam • Q z))) x = lam ^ 3 • Q (Δ u (lam • Q x)) := by
  let g : ℝ³ → ℝ³ := fun y => lam • u (lam • y)
  have hg : ContDiff ℝ ∞ g := (hu.comp (contDiff_id.const_smul lam)).const_smul lam
  have hfun : (fun z => lam • Q (u (lam • Q z))) = fun z => Q (g (Q z)) := by
    funext z; simp only [g, map_smul]
  rw [hfun, laplacian_conj_iso Q hg x, laplacian_rescale hu lam lam (Q x), map_smul]
  simp only [show lam * lam ^ 2 = lam ^ 3 by ring]

private lemma gradient_symm0 (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (hQ : ∀ x, Q (Q x) = x) (lam : ℝ)
    {p : ℝ³ → ℝ} (hp : ContDiff ℝ ∞ p) (x : ℝ³) :
    gradient (fun z => lam ^ 2 * p (lam • Q z)) x = lam ^ 3 • Q (gradient p (lam • Q x)) := by
  let g : ℝ³ → ℝ := fun y => lam ^ 2 * p (lam • y)
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul (hp.comp (contDiff_id.const_smul lam))
  have hfun : (fun z => lam ^ 2 * p (lam • Q z)) = fun z => g (Q z) := rfl
  rw [hfun, gradient_comp_iso Q hQ (hg.differentiable (by simp)) x,
    gradient_rescale hp lam (lam ^ 2) (Q x), map_smul]
  simp only [show lam ^ 2 * lam = lam ^ 3 by ring]

private lemma divergence_symm0 (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (hQ : ∀ x, Q (Q x) = x) (lam : ℝ)
    {u : ℝ³ → ℝ³} (hu : ContDiff ℝ ∞ u) (x : ℝ³) :
    ∇⬝ (fun z => lam • Q (u (lam • Q z))) x = lam ^ 2 * ∇⬝ u (lam • Q x) := by
  let g : ℝ³ → ℝ³ := fun y => lam • u (lam • y)
  have hg : ContDiff ℝ ∞ g := (hu.comp (contDiff_id.const_smul lam)).const_smul lam
  have hfun : (fun z => lam • Q (u (lam • Q z))) = fun z => Q (g (Q z)) := by
    funext z; simp only [g, map_smul]
  rw [hfun, divergence_conj_iso Q hQ (hg.differentiable (by simp)) x]
  have hcomp_diff : DifferentiableAt ℝ (fun y => u (lam • y)) (Q x) :=
    (hu.comp (contDiff_id.const_smul lam)).differentiable (by simp) _
  change ∇⬝ (fun y => lam • u (lam • y)) (Q x) = _
  rw [divergence_smul lam hcomp_diff, divergence, fderiv_comp_smul lam]
  have htr : ((lam • fderiv ℝ u (lam • Q x)).trace ℝ ℝ³) =
      lam * (fderiv ℝ u (lam • Q x)).trace ℝ ℝ³ := by
    change (LinearMap.trace ℝ ℝ³) (lam • (fderiv ℝ u (lam • Q x)).toLinearMap) = _
    rw [map_smul, smul_eq_mul]
  rw [htr]
  unfold divergence
  ring

private lemma initialVelocityConditionDecay_conj_iso (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (hQ : ∀ x, Q (Q x) = x)
    {u₀ : ℝ³ → ℝ³} (hu₀ : InitialVelocityConditionDecay u₀) :
    InitialVelocityConditionDecay (fun x => Q (u₀ (Q x))) where
  div_free := fun x => by
    rw [divergence_conj_iso Q hQ (hu₀.smooth.differentiable (by simp)) x]
    exact hu₀.div_free (Q x)
  smooth := Q.toContinuousLinearMap.contDiff.comp (hu₀.smooth.comp Q.toContinuousLinearMap.contDiff)
  decay := fun m K => by
    obtain ⟨C, hC⟩ := hu₀.decay m K
    refine ⟨C, fun x => ?_⟩
    rw [norm_iteratedFDeriv_conj_iso Q hu₀.smooth m x, ← Q.norm_map x]
    exact hC (Q x)

private lemma initialVelocityConditionDecay_rescale_pos {u₀ : ℝ³ → ℝ³}
    (hu₀ : InitialVelocityConditionDecay u₀) {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    InitialVelocityConditionDecay (fun x : ℝ³ => γ • u₀ (α • x)) := by
  have hsm_mul : ContDiff ℝ ∞ (fun x : ℝ³ => α • x) := contDiff_id.const_smul α
  have hcd_comp : ContDiff ℝ ∞ (fun x : ℝ³ => u₀ (α • x)) := hu₀.smooth.comp hsm_mul
  have hsm : ContDiff ℝ ∞ (fun x : ℝ³ => γ • u₀ (α • x)) := hcd_comp.const_smul γ
  refine ⟨⟨?_, hsm⟩, ?_⟩
  · intro x
    have hd : DifferentiableAt ℝ (fun y : ℝ³ => u₀ (α • y)) x :=
      hcd_comp.differentiable (by simp) x
    rw [divergence_smul γ hd, divergence, fderiv_comp_smul α]
    have htr : ((α • fderiv ℝ u₀ (α • x)).trace ℝ ℝ³) =
        α * (fderiv ℝ u₀ (α • x)).trace ℝ ℝ³ := by
      change (LinearMap.trace ℝ ℝ³) (α • (fderiv ℝ u₀ (α • x)).toLinearMap) = _
      rw [map_smul, smul_eq_mul]
    rw [htr, show (fderiv ℝ u₀ (α • x)).trace ℝ ℝ³ = 0 from hu₀.div_free (α • x), mul_zero, mul_zero]
  · intro m K
    let K' : ℝ := max K 0
    have hK'0 : 0 ≤ K' := le_max_right K 0
    have hKK' : K ≤ K' := le_max_left K 0
    let c : ℝ := min α 1
    have hc : 0 < c := lt_min hα zero_lt_one
    obtain ⟨C₀, hC₀⟩ := hu₀.decay m K'
    refine ⟨max C₀ 0 * γ * α ^ m * c ^ (-K'), fun x => ?_⟩
    have h1 : iteratedFDeriv ℝ m (fun y : ℝ³ => γ • u₀ (α • y)) x =
        γ • (α ^ m • iteratedFDeriv ℝ m u₀ (α • x)) := by
      rw [iteratedFDeriv_const_smul_apply' (hcd_comp.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
      exact congrArg (γ • ·) (congrFun (iteratedFDeriv_comp_const_smul (i := m) (f := u₀) α
        (hu₀.smooth.of_le (WithTop.coe_le_coe.mpr le_top))) x)
    rw [h1, norm_smul, norm_smul, Real.norm_of_nonneg (le_of_lt hγ),
      Real.norm_of_nonneg (pow_nonneg (le_of_lt hα) m)]
    have h1x_pos : 0 < 1 + ‖x‖ := by positivity
    have h1x_ge1 : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
    have h1ax_pos : 0 < 1 + ‖α • x‖ := by positivity
    have hax_ge : c * (1 + ‖x‖) ≤ 1 + ‖α • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt hα)]
      have hc1 : c ≤ 1 := min_le_right α 1
      have hca : c ≤ α := min_le_left α 1
      nlinarith [norm_nonneg x]
    have hpow_le : c ^ K' * (1 + ‖x‖) ^ K' ≤ (1 + ‖α • x‖) ^ K' := by
      rw [← Real.mul_rpow (le_of_lt hc) (le_of_lt h1x_pos)]
      exact Real.rpow_le_rpow (by positivity) hax_ge hK'0
    have hpow_K : (1 + ‖x‖) ^ K ≤ (1 + ‖x‖) ^ K' :=
      Real.rpow_le_rpow_of_exponent_le h1x_ge1 hKK'
    have hpow_comb : c ^ K' * (1 + ‖x‖) ^ K ≤ (1 + ‖α • x‖) ^ K' :=
      (mul_le_mul_of_nonneg_left hpow_K (Real.rpow_nonneg (le_of_lt hc) K')).trans hpow_le
    have hinv_le : 1 / (1 + ‖α • x‖) ^ K' ≤ c ^ (-K') / (1 + ‖x‖) ^ K := by
      have heq : c ^ (-K') / (1 + ‖x‖) ^ K = 1 / (c ^ K' * (1 + ‖x‖) ^ K) := by
        rw [Real.rpow_neg (le_of_lt hc)]; ring
      rw [heq]
      exact one_div_le_one_div_of_le (by positivity) hpow_comb
    have hdec' : ‖iteratedFDeriv ℝ m u₀ (α • x)‖ ≤ max C₀ 0 * (c ^ (-K') / (1 + ‖x‖) ^ K) := by
      calc ‖iteratedFDeriv ℝ m u₀ (α • x)‖
          ≤ C₀ / (1 + ‖α • x‖) ^ K' := hC₀ (α • x)
        _ ≤ max C₀ 0 / (1 + ‖α • x‖) ^ K' :=
            div_le_div_of_nonneg_right (le_max_left C₀ 0) (Real.rpow_nonneg (le_of_lt h1ax_pos) K')
        _ = max C₀ 0 * (1 / (1 + ‖α • x‖) ^ K') := by ring
        _ ≤ max C₀ 0 * (c ^ (-K') / (1 + ‖x‖) ^ K) :=
            mul_le_mul_of_nonneg_left hinv_le (le_max_right C₀ 0)
    calc γ * (α ^ m * ‖iteratedFDeriv ℝ m u₀ (α • x)‖)
        = (γ * α ^ m) * ‖iteratedFDeriv ℝ m u₀ (α • x)‖ := by ring
      _ ≤ (γ * α ^ m) * (max C₀ 0 * (c ^ (-K') / (1 + ‖x‖) ^ K)) :=
          mul_le_mul_of_nonneg_left hdec' (by positivity)
      _ = max C₀ 0 * γ * α ^ m * c ^ (-K') / (1 + ‖x‖) ^ K := by ring

private lemma initialVelocityConditionDecay_symm0 (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (hQ : ∀ x, Q (Q x) = x)
    {lam : ℝ} (hlam : 0 < lam) {u₀ : ℝ³ → ℝ³} (hu₀ : InitialVelocityConditionDecay u₀) :
    InitialVelocityConditionDecay (fun x => lam • Q (u₀ (lam • Q x))) := by
  have h1 := initialVelocityConditionDecay_rescale_pos hu₀ hlam hlam
  have h2 := initialVelocityConditionDecay_conj_iso Q hQ h1
  have hfun : (fun x => lam • Q (u₀ (lam • Q x))) = fun x => Q (lam • u₀ (lam • Q x)) := by
    funext x; rw [map_smul]
  rwa [hfun]

private lemma lintegral_comp_smul_R3 {α : ℝ} (hα : 0 < α) (g : ℝ³ → ℝ≥0∞) :
    (∫⁻ x : ℝ³, g (α • x)) = ENNReal.ofReal (α⁻¹ ^ 3) * ∫⁻ y : ℝ³, g y := by
  let e : ℝ³ ≃ᵐ ℝ³ := (Homeomorph.smul (isUnit_iff_ne_zero.mpr (ne_of_gt hα)).unit).toMeasurableEquiv
  have he_fn : (e : ℝ³ → ℝ³) = fun x => α • x := rfl
  have hfin : Module.finrank ℝ ℝ³ = 3 := finrank_euclideanSpace_fin
  have hmap : Measure.map e volume = ENNReal.ofReal (α⁻¹ ^ 3) • volume := by
    rw [he_fn, Measure.map_addHaar_smul (volume : Measure ℝ³) (ne_of_gt hα), hfin,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hα) 3)), inv_pow]
  have h1 : (∫⁻ x : ℝ³, g (e x)) = ∫⁻ y : ℝ³, g y ∂Measure.map e volume :=
    (lintegral_map_equiv g e).symm
  change (∫⁻ x : ℝ³, g (e x)) = _
  rw [h1, hmap, lintegral_smul_measure, smul_eq_mul]

private lemma eLpNorm_comp_smul_R3 {E : Type*} [NormedAddCommGroup E]
    {α : ℝ} (hα : 0 < α) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤) (f : ℝ³ → E) :
    eLpNorm (fun x : ℝ³ => f (α • x)) p volume =
      ENNReal.ofReal ((α⁻¹ ^ 3) ^ (1 / p.toReal)) * eLpNorm f p volume := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt]
  rw [lintegral_comp_smul_R3 hα (fun x => ‖f x‖ₑ ^ p.toReal),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  rw [← ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (inv_nonneg.mpr (le_of_lt hα)) 3) (by positivity)]

private lemma eLpNorm_comp_iso {E : Type*} [NormedAddCommGroup E]
    (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (f : ℝ³ → E) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤) :
    eLpNorm (fun x : ℝ³ => f (Q x)) p volume = eLpNorm f p volume := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt]
  congr 1
  exact Q.measurePreserving.lintegral_comp_emb
    Q.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun x : ℝ³ => ‖f x‖ₑ ^ p.toReal)

private lemma eLpNorm_fun_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (f : ℝ³ → E) (p : ℝ≥0∞) :
    eLpNorm (fun x : ℝ³ => c • f x) p volume = ‖c‖ₑ * eLpNorm f p volume :=
  eLpNorm_const_smul c f p volume

private lemma eLpNorm_iteratedFDeriv_symm0 (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    {lam : ℝ} (hlam : 0 < lam) {u : ℝ³ → ℝ³} (hu : ContDiff ℝ ∞ u) (m : ℕ) :
    eLpNorm (iteratedFDeriv ℝ m (fun z => lam • Q (u (lam • Q z)))) 2 volume =
      ENNReal.ofReal (lam ^ (m + 1) * (lam⁻¹ ^ 3) ^ ((1 : ℝ) / 2)) *
        eLpNorm (iteratedFDeriv ℝ m u) 2 volume := by
  have hp0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hpt : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h1 : eLpNorm (iteratedFDeriv ℝ m (fun z => lam • Q (u (lam • Q z)))) 2 volume =
      eLpNorm (fun x => lam ^ (m + 1) • ‖iteratedFDeriv ℝ m u (lam • Q x)‖) 2 volume := by
    rw [← eLpNorm_norm (f := iteratedFDeriv ℝ m (fun z => lam • Q (u (lam • Q z))))]
    congr 1; funext x
    simpa [smul_eq_mul] using norm_iteratedFDeriv_symm0 Q hlam hu m x
  have h2 : eLpNorm (fun x => lam ^ (m + 1) • ‖iteratedFDeriv ℝ m u (lam • Q x)‖) 2 volume =
      ENNReal.ofReal (lam ^ (m + 1)) * eLpNorm (fun x => ‖iteratedFDeriv ℝ m u (lam • Q x)‖) 2 volume := by
    rw [eLpNorm_fun_const_smul, ← ofReal_norm, Real.norm_of_nonneg (pow_nonneg (le_of_lt hlam) _)]
  have h3 : eLpNorm (fun x => ‖iteratedFDeriv ℝ m u (lam • Q x)‖) 2 volume =
      eLpNorm (fun w => ‖iteratedFDeriv ℝ m u (lam • w)‖) 2 volume :=
    eLpNorm_comp_iso Q (fun w => ‖iteratedFDeriv ℝ m u (lam • w)‖) hp0 hpt
  have h4 : eLpNorm (fun w => ‖iteratedFDeriv ℝ m u (lam • w)‖) 2 volume =
      ENNReal.ofReal ((lam⁻¹ ^ 3) ^ ((1 : ℝ) / 2)) * eLpNorm (iteratedFDeriv ℝ m u) 2 volume := by
    have hs := eLpNorm_comp_smul_R3 hlam (p := 2) hp0 hpt (fun w => ‖iteratedFDeriv ℝ m u w‖)
    have h2r : ((2 : ℝ≥0∞).toReal) = (2 : ℝ) := by norm_num
    rw [h2r] at hs
    rw [hs, eLpNorm_norm]
  rw [h1, h2, h3, h4, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hlam) _)]

private lemma eLpNorm_three_symm0 (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    {lam : ℝ} (hlam : 0 < lam) (u : ℝ³ → ℝ³) :
    eLpNorm (fun z => lam • Q (u (lam • Q z))) 3 volume = eLpNorm u 3 volume := by
  have hp0 : (3 : ℝ≥0∞) ≠ 0 := by norm_num
  have hpt : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h1 : eLpNorm (fun z => lam • Q (u (lam • Q z))) 3 volume =
      eLpNorm (fun w => lam • Q (u (lam • w))) 3 volume :=
    eLpNorm_comp_iso Q (fun w => lam • Q (u (lam • w))) hp0 hpt
  have h2 : eLpNorm (fun w => lam • Q (u (lam • w))) 3 volume =
      ENNReal.ofReal lam * eLpNorm (fun w => u (lam • w)) 3 volume := by
    rw [eLpNorm_fun_const_smul, ← ofReal_norm, Real.norm_of_nonneg (le_of_lt hlam)]
    congr 1
    rw [← eLpNorm_norm (f := fun w => Q (u (lam • w))), ← eLpNorm_norm (f := fun w => u (lam • w))]
    congr 1; funext w; exact Q.norm_map _
  have h3 : eLpNorm (fun w => u (lam • w)) 3 volume =
      ENNReal.ofReal ((lam⁻¹ ^ 3) ^ ((1 : ℝ) / 3)) * eLpNorm u 3 volume := by
    have hs := eLpNorm_comp_smul_R3 hlam (p := 3) hp0 hpt u
    have h3r : ((3 : ℝ≥0∞).toReal) = (3 : ℝ) := by norm_num
    rwa [h3r] at hs
  have hinv_pos : 0 ≤ lam⁻¹ := inv_nonneg.mpr (le_of_lt hlam)
  have hcancel : lam * (lam⁻¹ ^ 3) ^ ((1 : ℝ) / 3) = 1 := by
    rw [← Real.rpow_natCast lam⁻¹ 3, ← Real.rpow_mul hinv_pos]
    norm_num
    exact mul_inv_cancel₀ (ne_of_gt hlam)
  rw [h1, h2, h3, ← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt hlam), hcancel, ENNReal.ofReal_one,
    one_mul]

private lemma hasDerivWithinAt_const_mul_id (β : ℝ) (s : Set ℝ) (t : ℝ) :
    HasDerivWithinAt (fun τ : ℝ => β * τ) β s t := by
  have h := ((ContinuousLinearMap.toSpanSingleton ℝ β).hasFDerivAt (x := t)).hasFDerivWithinAt (s := s)
  have hfun : (⇑(ContinuousLinearMap.toSpanSingleton ℝ β)) = fun τ : ℝ => β * τ :=
    funext fun τ => by simp [smul_eq_mul, mul_comm]
  rw [hfun] at h
  exact h

private lemma derivWithin_time_rescale_Ico (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    {lam T : ℝ} (hlam : 0 < lam) (hT : lam ^ 2 = T)
    {f : ℝ → ℝ³} (hf : ContDiffOn ℝ ∞ f (Ico 0 T)) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    derivWithin (fun τ : ℝ => lam • Q (f (lam ^ 2 * τ))) (Ici 0) t =
      lam ^ 3 • Q (derivWithin f (Ici 0) (lam ^ 2 * t)) := by
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
  have ht_ge : 0 ≤ t := ht.1
  have ht' : lam ^ 2 * t ∈ Ico 0 T := by
    refine ⟨mul_nonneg (le_of_lt hlam2) ht.1, ?_⟩
    rw [← hT]
    exact (mul_lt_mul_iff_right₀ hlam2).mpr ht.2 |>.trans_eq (mul_one _)
  have hmem_nhds : Ico 0 T ∈ 𝓝[Ici (0 : ℝ)] (lam ^ 2 * t) := by
    have hIio : Iio T ∈ 𝓝 (lam ^ 2 * t) := isOpen_Iio.mem_nhds ht'.2
    have h1 : Iio T ∈ 𝓝[Ici (0 : ℝ)] (lam ^ 2 * t) := nhdsWithin_le_nhds hIio
    have h2 : Ici (0 : ℝ) ∈ 𝓝[Ici (0 : ℝ)] (lam ^ 2 * t) := self_mem_nhdsWithin
    have heq : Ici (0 : ℝ) ∩ Iio T = Ico 0 T := rfl
    rw [← heq]
    exact inter_mem h2 h1
  have hf_diff_Ico : DifferentiableWithinAt ℝ f (Ico 0 T) (lam ^ 2 * t) :=
    (hf (lam ^ 2 * t) ht').differentiableWithinAt (by simp)
  have hf_diff : DifferentiableWithinAt ℝ f (Ici 0) (lam ^ 2 * t) :=
    hf_diff_Ico.mono_of_mem_nhdsWithin hmem_nhds
  have hd_f : HasDerivWithinAt f (derivWithin f (Ici 0) (lam ^ 2 * t)) (Ici 0) (lam ^ 2 * t) :=
    hf_diff.hasDerivWithinAt
  have hd_mul : HasDerivWithinAt (fun τ : ℝ => lam ^ 2 * τ) (lam ^ 2) (Ici 0) t :=
    hasDerivWithinAt_const_mul_id (lam ^ 2) (Ici 0) t
  have hmaps : MapsTo (fun τ : ℝ => lam ^ 2 * τ) (Ici 0) (Ici 0) :=
    fun τ hτ => mul_nonneg (le_of_lt hlam2) hτ
  let L : ℝ³ →L[ℝ] ℝ³ := lam • Q.toContinuousLinearMap
  have hcomp : HasDerivWithinAt (fun τ : ℝ => L (f (lam ^ 2 * τ)))
      (L (lam ^ 2 • derivWithin f (Ici 0) (lam ^ 2 * t))) (Ici 0) t :=
    L.hasFDerivAt.comp_hasDerivWithinAt t (hd_f.scomp t hd_mul hmaps)
  have huniq : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) t := uniqueDiffOn_Ici 0 t ht_ge
  have hres := hcomp.derivWithin huniq
  simpa only [L, smul_apply, Q_clm_apply, map_smul, smul_smul,
    show lam ^ 2 * lam = lam ^ 3 by ring] using hres

end HouseholderSymmetry

section TranslationHelpers

private lemma fderiv_comp_add_r3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℝ³ → E) (a x : ℝ³) :
    fderiv ℝ (fun y => u (y + a)) x = fderiv ℝ u (x + a) :=
  fderiv_comp_add_right a

private lemma iteratedFDeriv_comp_add_r3 (m : ℕ) (u : ℝ³ → ℝ³) (a x : ℝ³) :
    iteratedFDeriv ℝ m (fun y => u (y + a)) x = iteratedFDeriv ℝ m u (x + a) :=
  iteratedFDeriv_comp_add_right m a x

private lemma eLpNorm_comp_add_right {E : Type*} [NormedAddCommGroup E]
    (f : ℝ³ → E) (a : ℝ³) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤) :
    eLpNorm (fun x : ℝ³ => f (x + a)) p volume = eLpNorm f p volume := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt]
  congr 1
  exact (measurePreserving_add_right volume a).lintegral_comp_emb
    (MeasurableEquiv.addRight a).measurableEmbedding (fun x : ℝ³ => ‖f x‖ₑ ^ p.toReal)

private lemma laplacian_comp_add (u : ℝ³ → ℝ³) (a x : ℝ³) :
    Δ (fun y => u (y + a)) x = Δ u (x + a) := by
  simp only [Laplacian.laplacian, tensorIteratedFDerivTwo, bilinearIteratedFDerivTwo]
  have h1 : fderiv ℝ (fun y => u (y + a)) = fun y => fderiv ℝ u (y + a) :=
    funext fun y => fderiv_comp_add_r3 u a y
  rw [h1, fderiv_comp_add_r3 (fun y => fderiv ℝ u y) a x]

private lemma initialVelocityConditionDecay_comp_add {u₀ : ℝ³ → ℝ³}
    (hu₀ : InitialVelocityConditionDecay u₀) (a : ℝ³) :
    InitialVelocityConditionDecay (fun x => u₀ (x + a)) where
  div_free := fun x => by
    unfold divergence; rw [fderiv_comp_add_right]; exact hu₀.div_free (x + a)
  smooth := hu₀.smooth.comp (contDiff_id.add contDiff_const)
  decay := fun m K => by
    obtain ⟨C, hC⟩ := hu₀.decay m K
    let C' : ℝ := max C 0 * (1 + ‖a‖) ^ |K|
    refine ⟨C', fun x => ?_⟩
    rw [iteratedFDeriv_comp_add_right]
    have h1 : ‖iteratedFDeriv ℝ m u₀ (x + a)‖ ≤ max C 0 / (1 + ‖x + a‖) ^ K := by
      have hpos : (0 : ℝ) < (1 + ‖x + a‖) ^ K := Real.rpow_pos_of_pos (by positivity) K
      exact le_trans (hC (x + a)) (div_le_div_of_nonneg_right (le_max_left C 0) hpos.le)
    have htri1 : 1 + ‖x‖ ≤ (1 + ‖a‖) * (1 + ‖x + a‖) := by
      have hnorm : ‖x‖ ≤ ‖x + a‖ + ‖a‖ := by
        simpa [add_sub_cancel_right] using norm_sub_le (x + a) a
      nlinarith [norm_nonneg a, norm_nonneg (x + a)]
    have htri2 : 1 + ‖x + a‖ ≤ (1 + ‖a‖) * (1 + ‖x‖) := by
      have hnorm : ‖x + a‖ ≤ ‖x‖ + ‖a‖ := norm_add_le x a
      nlinarith [norm_nonneg a, norm_nonneg x]
    have hratio : 1 / (1 + ‖x + a‖) ^ K ≤ (1 + ‖a‖) ^ |K| / (1 + ‖x‖) ^ K := by
      have hp1 : (0 : ℝ) < 1 + ‖x‖ := by positivity
      have hp2 : (0 : ℝ) < 1 + ‖x + a‖ := by positivity
      have hpa : (0 : ℝ) < 1 + ‖a‖ := by positivity
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hp2 K) (Real.rpow_pos_of_pos hp1 K), one_mul]
      by_cases hK : 0 ≤ K
      · rw [abs_of_nonneg hK]
        calc (1 + ‖x‖) ^ K ≤ ((1 + ‖a‖) * (1 + ‖x + a‖)) ^ K :=
              Real.rpow_le_rpow hp1.le htri1 hK
          _ = (1 + ‖a‖) ^ K * (1 + ‖x + a‖) ^ K := Real.mul_rpow hpa.le hp2.le
      · push Not at hK
        rw [abs_of_neg hK]
        have h1' : (1 + ‖x + a‖) ^ (-K) ≤ ((1 + ‖a‖) * (1 + ‖x‖)) ^ (-K) :=
          Real.rpow_le_rpow hp2.le htri2 (by linarith)
        rw [Real.mul_rpow hpa.le hp1.le] at h1'
        have hmul := mul_le_mul_of_nonneg_left h1'
          (mul_pos (Real.rpow_pos_of_pos hp1 K) (Real.rpow_pos_of_pos hp2 K)).le
        have hid1 : (1 + ‖x + a‖) ^ K * (1 + ‖x + a‖) ^ (-K) = 1 := by
          rw [← Real.rpow_add hp2, add_neg_cancel, Real.rpow_zero]
        have hid2 : (1 + ‖x‖) ^ K * (1 + ‖x‖) ^ (-K) = 1 := by
          rw [← Real.rpow_add hp1, add_neg_cancel, Real.rpow_zero]
        calc (1 + ‖x‖) ^ K
            = ((1 + ‖x‖) ^ K * (1 + ‖x + a‖) ^ K) * (1 + ‖x + a‖) ^ (-K) := by
              rw [mul_assoc, hid1, mul_one]
          _ ≤ ((1 + ‖x‖) ^ K * (1 + ‖x + a‖) ^ K) * ((1 + ‖a‖) ^ (-K) * (1 + ‖x‖) ^ (-K)) := hmul
          _ = (1 + ‖a‖) ^ (-K) * (1 + ‖x + a‖) ^ K * ((1 + ‖x‖) ^ K * (1 + ‖x‖) ^ (-K)) := by ring
          _ = (1 + ‖a‖) ^ (-K) * (1 + ‖x + a‖) ^ K := by rw [hid2, mul_one]
    calc ‖iteratedFDeriv ℝ m u₀ (x + a)‖
        ≤ max C 0 / (1 + ‖x + a‖) ^ K := h1
      _ = max C 0 * (1 / (1 + ‖x + a‖) ^ K) := by ring
      _ ≤ max C 0 * ((1 + ‖a‖) ^ |K| / (1 + ‖x‖) ^ K) :=
          mul_le_mul_of_nonneg_left hratio (le_max_right C 0)
      _ = C' / (1 + ‖x‖) ^ K := by dsimp only [C']; ring


private lemma translated_solution_props (a : ℝ³) {T : ℝ} {u₀ : ℝ³ → ℝ³}
    {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
    (hpde : ∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      Δ (v · t) x - gradient (p · t) x)
    (hdiv : ∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0)
    (hinit : ∀ x, v x 0 = u₀ x)
    (hv_sm : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hp_sm : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T))
    (hv_Hm : ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',
      eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) :
    let u_a : ℝ³ → ℝ³ := fun x => u₀ (x + a)
    let v_a : ℝ³ → ℝ → ℝ³ := fun x t => v (x + a) t
    let p_a : ℝ³ → ℝ → ℝ := fun x t => p (x + a) t
    (∀ x, ∀ t ∈ Ico 0 T, derivWithin (v_a x ·) (Ici 0) t + fderiv ℝ (v_a · t) x (v_a x t) =
        Δ (v_a · t) x - gradient (p_a · t) x) ∧
      (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v_a · t) x = 0) ∧
      (∀ x, v_a x 0 = u_a x) ∧
      ContDiffOn ℝ ∞ (↿v_a) (univ ×ˢ Ico 0 T) ∧
      ContDiffOn ℝ ∞ (↿p_a) (univ ×ˢ Ico 0 T) ∧
      ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',
        eLpNorm (iteratedFDeriv ℝ m (v_a · t)) 2 volume ≤ ENNReal.ofReal C := by
  intro u_a v_a p_a
  have hmap : ContDiff ℝ ∞ (fun q : ℝ³ × ℝ => (q.1 + a, q.2)) :=
    (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  have hmaps : MapsTo (fun q : ℝ³ × ℝ => (q.1 + a, q.2)) (univ ×ˢ Ico 0 T) (univ ×ˢ Ico 0 T) :=
    fun q hq => ⟨trivial, hq.2⟩
  refine ⟨?_, ?_, ?_, hv_sm.comp hmap.contDiffOn hmaps, hp_sm.comp hmap.contDiffOn hmaps, ?_⟩
  · intro x t ht
    change derivWithin (v (x + a) ·) (Ici 0) t +
        fderiv ℝ (fun y => v (y + a) t) x (v (x + a) t) =
        Δ (fun y => v (y + a) t) x - gradient (fun y => p (y + a) t) x
    rw [fderiv_comp_add_r3 (v · t) a x, laplacian_comp_add (v · t) a x]
    have hg : gradient (fun y => p (y + a) t) x = gradient (p · t) (x + a) := by
      unfold gradient; rw [fderiv_comp_add_r3 (p · t) a x]
    rw [hg]
    exact hpde (x + a) t ht
  · intro x t ht
    unfold divergence
    change (fderiv ℝ (fun y => v (y + a) t) x).trace ℝ ℝ³ = 0
    rw [fderiv_comp_add_r3 (v · t) a x]
    exact hdiv (x + a) t ht
  · intro x
    exact hinit (x + a)
  · intro m T' hT'
    obtain ⟨C, hC⟩ := hv_Hm m T' hT'
    refine ⟨C, fun t ht => ?_⟩
    have hfun : iteratedFDeriv ℝ m (v_a · t) = fun x => iteratedFDeriv ℝ m (v · t) (x + a) :=
      funext fun x => iteratedFDeriv_comp_add_r3 m (v · t) a x
    rw [hfun, eLpNorm_comp_add_right (iteratedFDeriv ℝ m (v · t)) a (by norm_num) (by norm_num)]
    exact hC t ht

end TranslationHelpers

section ReductionCore

private lemma early_half_bounded {v : ℝ³ → ℝ → ℝ³}
    (hv_sm : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico (0 : ℝ) 1))
    (hv_Hm : ∀ m : ℕ, ∀ T' < (1 : ℝ), ∃ C : ℝ, ∀ t ∈ Icc 0 T',
      eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) :
    ∃ M : ℝ, ∀ x : ℝ³, ∀ t ∈ Icc (0 : ℝ) ((1 : ℝ) / 2), ‖v x t‖ ≤ M := by
  have hhalf : ((1 : ℝ) / 2) < 1 := by norm_num
  obtain ⟨C0, hC0⟩ := hv_Hm 0 ((1 : ℝ) / 2) hhalf
  obtain ⟨C1, hC1⟩ := hv_Hm 1 ((1 : ℝ) / 2) hhalf
  obtain ⟨C2, hC2⟩ := hv_Hm 2 ((1 : ℝ) / 2) hhalf
  obtain ⟨C3, hC3⟩ := hv_Hm 3 ((1 : ℝ) / 2) hhalf
  let K0 := max C0 0
  let K1 := max C1 0
  let K2 := max C2 0
  let K3 := max C3 0
  refine ⟨K0 + 3 * K1 + 3 * K2 + K3, fun x t ht => ?_⟩
  have ht1 : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_lt ht.2 hhalf⟩
  have hv_t : ContDiff ℝ ∞ (fun y : ℝ³ => v y t) := by
    have hcomp : ContDiffOn ℝ ∞ ((↿v) ∘ fun y : ℝ³ => (y, t)) univ :=
      hv_sm.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun y _ => ⟨trivial, ht1⟩)
    exact contDiffOn_univ.mp hcomp
  have hb0 : eLpNorm (iteratedFDeriv ℝ 0 (v · t)) 2 volume ≤ ENNReal.ofReal K0 :=
    (hC0 t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hb1 : eLpNorm (iteratedFDeriv ℝ 1 (v · t)) 2 volume ≤ ENNReal.ofReal K1 :=
    (hC1 t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hb2 : eLpNorm (iteratedFDeriv ℝ 2 (v · t)) 2 volume ≤ ENNReal.ofReal K2 :=
    (hC2 t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hb3 : eLpNorm (iteratedFDeriv ℝ 3 (v · t)) 2 volume ≤ ENNReal.ofReal K3 :=
    (hC3 t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  exact norm_le_sobolev_H3 hv_t (le_max_right _ _) (le_max_right _ _)
    (le_max_right _ _) (le_max_right _ _) hb0 hb1 hb2 hb3 x

private lemma rescaled_solution_props (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (hQ : ∀ x, Q (Q x) = x)
    {T : ℝ} (hT : 0 < T) {u₀ : ℝ³ → ℝ³} {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
    (hpde : ∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      Δ (v · t) x - gradient (p · t) x)
    (hdiv : ∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0)
    (hinit : ∀ x, v x 0 = u₀ x)
    (hv_sm : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hp_sm : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T))
    (hv_Hm : ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',
      eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) :
    let lam := Real.sqrt T
    let u₁ : ℝ³ → ℝ³ := fun x => lam • Q (u₀ (lam • Q x))
    let v₁ : ℝ³ → ℝ → ℝ³ := fun x s => lam • Q (v (lam • Q x) (lam ^ 2 * s))
    let p₁ : ℝ³ → ℝ → ℝ := fun x s => lam ^ 2 * p (lam • Q x) (lam ^ 2 * s)
    (∀ x, ∀ s ∈ Ico (0 : ℝ) 1, derivWithin (v₁ x ·) (Ici 0) s + fderiv ℝ (v₁ · s) x (v₁ x s) =
        Δ (v₁ · s) x - gradient (p₁ · s) x) ∧
      (∀ x, ∀ s ∈ Ico (0 : ℝ) 1, ∇⬝ (v₁ · s) x = 0) ∧
      (∀ x, v₁ x 0 = u₁ x) ∧
      ContDiffOn ℝ ∞ (↿v₁) (univ ×ˢ Ico (0 : ℝ) 1) ∧
      ContDiffOn ℝ ∞ (↿p₁) (univ ×ˢ Ico (0 : ℝ) 1) ∧
      ∀ m : ℕ, ∀ T' < (1 : ℝ), ∃ C : ℝ, ∀ s ∈ Icc 0 T',
        eLpNorm (iteratedFDeriv ℝ m (v₁ · s)) 2 volume ≤ ENNReal.ofReal C := by
  intro lam u₁ v₁ p₁
  have hlam : 0 < lam := Real.sqrt_pos.mpr hT
  have hlam2 : lam ^ 2 = T := Real.sq_sqrt (le_of_lt hT)
  have hmap_xs : ContDiff ℝ ∞ (fun q : ℝ³ × ℝ => (lam • Q q.1, lam ^ 2 * q.2)) :=
    ((Q.toContinuousLinearMap.contDiff.comp contDiff_fst).const_smul lam).prodMk
      (contDiff_const.mul contDiff_snd)
  have hmaps : MapsTo (fun q : ℝ³ × ℝ => (lam • Q q.1, lam ^ 2 * q.2))
      (univ ×ˢ Ico (0 : ℝ) 1) (univ ×ˢ Ico 0 T) := by
    rintro ⟨x, s⟩ ⟨_, hs0, hs1⟩
    refine ⟨trivial, mul_nonneg (sq_nonneg lam) hs0, ?_⟩
    rw [hlam2]
    exact (mul_lt_mul_iff_right₀ hT).mpr hs1 |>.trans_eq (mul_one T)
  have hv₁_sm : ContDiffOn ℝ ∞ (↿v₁) (univ ×ˢ Ico (0 : ℝ) 1) :=
    ((Q.toContinuousLinearMap.contDiff.comp_contDiffOn
      (hv_sm.comp hmap_xs.contDiffOn hmaps)).const_smul lam)
  have hp₁_sm : ContDiffOn ℝ ∞ (↿p₁) (univ ×ˢ Ico (0 : ℝ) 1) :=
    contDiffOn_const.mul (hp_sm.comp hmap_xs.contDiffOn hmaps)
  have hv_slice : ∀ t ∈ Ico 0 T, ContDiff ℝ ∞ (fun x : ℝ³ => v x t) := by
    intro t ht
    exact contDiffOn_univ.mp
      (hv_sm.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun x _ => ⟨trivial, ht⟩))
  have hp_slice : ∀ t ∈ Ico 0 T, ContDiff ℝ ∞ (fun x : ℝ³ => p x t) := by
    intro t ht
    exact contDiffOn_univ.mp
      (hp_sm.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun x _ => ⟨trivial, ht⟩))
  refine ⟨?_, ?_, ?_, hv₁_sm, hp₁_sm, ?_⟩
  · intro x s hs
    have hsT : lam ^ 2 * s ∈ Ico 0 T := by
      refine ⟨mul_nonneg (sq_nonneg lam) hs.1, ?_⟩
      rw [hlam2]
      exact (mul_lt_mul_iff_right₀ hT).mpr hs.2 |>.trans_eq (mul_one T)
    have hft_sm : ContDiffOn ℝ ∞ (fun τ : ℝ => v (lam • Q x) τ) (Ico 0 T) :=
      hv_sm.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun τ hτ => ⟨trivial, hτ⟩)
    have hdt : derivWithin (v₁ x ·) (Ici 0) s =
        lam ^ 3 • Q (derivWithin (v (lam • Q x) ·) (Ici 0) (lam ^ 2 * s)) :=
      derivWithin_time_rescale_Ico Q hlam hlam2 hft_sm hs
    have hfd : fderiv ℝ (v₁ · s) x (v₁ x s) =
        lam ^ 3 • Q (fderiv ℝ (v · (lam ^ 2 * s)) (lam • Q x) (v (lam • Q x) (lam ^ 2 * s))) :=
      fderiv_symm0 Q hQ lam (hv_slice _ hsT) x (v (lam • Q x) (lam ^ 2 * s))
    have hlap : Δ (v₁ · s) x = lam ^ 3 • Q (Δ (v · (lam ^ 2 * s)) (lam • Q x)) :=
      laplacian_symm0 Q lam (hv_slice _ hsT) x
    have hgrad : gradient (p₁ · s) x = lam ^ 3 • Q (gradient (p · (lam ^ 2 * s)) (lam • Q x)) :=
      gradient_symm0 Q hQ lam (hp_slice _ hsT) x
    rw [hdt, hfd, hlap, hgrad, ← smul_add, ← smul_sub, ← map_add, ← map_sub]
    congr 2
    exact hpde (lam • Q x) (lam ^ 2 * s) hsT
  · intro x s hs
    have hsT : lam ^ 2 * s ∈ Ico 0 T := by
      refine ⟨mul_nonneg (sq_nonneg lam) hs.1, ?_⟩
      rw [hlam2]
      exact (mul_lt_mul_iff_right₀ hT).mpr hs.2 |>.trans_eq (mul_one T)
    change ∇⬝ (fun z => lam • Q (v (lam • Q z) (lam ^ 2 * s))) x = 0
    rw [divergence_symm0 Q hQ lam (hv_slice _ hsT) x, hdiv _ _ hsT, mul_zero]
  · intro x
    simp only [v₁, u₁, mul_zero, hinit]
  · intro m T' hT'
    have hT'' : T * T' < T := by
      nlinarith
    obtain ⟨C, hC⟩ := hv_Hm m (T * T') hT''
    let K : ℝ := lam ^ (m + 1) * (lam⁻¹ ^ 3) ^ ((1 : ℝ) / 2)
    have hK_nonneg : 0 ≤ K := by positivity
    refine ⟨K * max C 0, fun s hs => ?_⟩
    have hsT' : lam ^ 2 * s ∈ Icc 0 (T * T') := by
      rw [hlam2]
      exact ⟨mul_nonneg (le_of_lt hT) hs.1, mul_le_mul_of_nonneg_left hs.2 (le_of_lt hT)⟩
    have hsT : lam ^ 2 * s ∈ Ico 0 T := ⟨hsT'.1, lt_of_le_of_lt hsT'.2 hT''⟩
    change eLpNorm (iteratedFDeriv ℝ m (fun z => lam • Q (v (lam • Q z) (lam ^ 2 * s)))) 2 volume ≤ _
    rw [eLpNorm_iteratedFDeriv_symm0 Q hlam (hv_slice _ hsT) m,
      ENNReal.ofReal_mul hK_nonneg]
    exact mul_le_mul_right ((hC _ hsT').trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) _

private lemma eLpNorm_two_symm0 (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    {lam : ℝ} (hlam : 0 < lam) (u : ℝ³ → ℝ³) :
    eLpNorm (fun z => lam • Q (u (lam • Q z))) 2 volume =
      ENNReal.ofReal (lam * (lam⁻¹ ^ 3) ^ ((1 : ℝ) / 2)) * eLpNorm u 2 volume := by
  have hp0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hpt : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h1 : eLpNorm (fun z => lam • Q (u (lam • Q z))) 2 volume =
      eLpNorm (fun w => lam • Q (u (lam • w))) 2 volume :=
    eLpNorm_comp_iso Q (fun w => lam • Q (u (lam • w))) hp0 hpt
  have h2 : eLpNorm (fun w => lam • Q (u (lam • w))) 2 volume =
      ENNReal.ofReal lam * eLpNorm (fun w => u (lam • w)) 2 volume := by
    rw [eLpNorm_fun_const_smul, ← ofReal_norm, Real.norm_of_nonneg (le_of_lt hlam)]
    congr 1
    rw [← eLpNorm_norm (f := fun w => Q (u (lam • w))), ← eLpNorm_norm (f := fun w => u (lam • w))]
    congr 1; funext w; exact Q.norm_map _
  have h3 : eLpNorm (fun w => u (lam • w)) 2 volume =
      ENNReal.ofReal ((lam⁻¹ ^ 3) ^ ((1 : ℝ) / 2)) * eLpNorm u 2 volume := by
    have hs := eLpNorm_comp_smul_R3 hlam (p := 2) hp0 hpt u
    have h2r : ((2 : ℝ≥0∞).toReal) = (2 : ℝ) := by norm_num
    rwa [h2r] at hs
  rw [h1, h2, h3, ← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt hlam)]

private lemma eLpNorm_three_le_of_L2_Linfty {u : ℝ³ → ℝ³} {K M : ℝ}
    (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hL2 : eLpNorm u 2 volume ≤ ENNReal.ofReal K)
    (hLinf : ∀ x : ℝ³, ‖u x‖ ≤ M) :
    eLpNorm u 3 volume ≤ ENNReal.ofReal ((M * K ^ 2) ^ ((1 : ℝ) / 3)) := by
  have hp2_0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hp2_t : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hp3_0 : (3 : ℝ≥0∞) ≠ 0 := by norm_num
  have hp3_t : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h2_int : (∫⁻ x : ℝ³, ‖u x‖ₑ ^ (2 : ℝ)) ≤ ENNReal.ofReal (K ^ 2) := by
    have h2_eq : eLpNorm u 2 volume = (∫⁻ x : ℝ³, ‖u x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp2_0 hp2_t]
      have h2r : ((2 : ℝ≥0∞).toReal) = (2 : ℝ) := by norm_num
      rw [h2r]
    have hpow := ENNReal.rpow_le_rpow hL2 (by norm_num : (0 : ℝ) ≤ 2)
    rw [h2_eq, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),
      ENNReal.rpow_one, ENNReal.rpow_two, ← ENNReal.ofReal_pow hK 2] at hpow
    exact hpow
  have h3_int : (∫⁻ x : ℝ³, ‖u x‖ₑ ^ (3 : ℝ)) ≤ ENNReal.ofReal (M * K ^ 2) := by
    have hpt : ∀ x : ℝ³, ‖u x‖ₑ ^ (3 : ℝ) ≤ ENNReal.ofReal M * ‖u x‖ₑ ^ (2 : ℝ) := by
      intro x
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, pow_succ']
      have hle : ‖u x‖ₑ ≤ ENNReal.ofReal M := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hLinf x)
      exact mul_le_mul_left hle _
    calc (∫⁻ x : ℝ³, ‖u x‖ₑ ^ (3 : ℝ))
        ≤ ∫⁻ x : ℝ³, ENNReal.ofReal M * ‖u x‖ₑ ^ (2 : ℝ) := lintegral_mono hpt
      _ = ENNReal.ofReal M * ∫⁻ x : ℝ³, ‖u x‖ₑ ^ (2 : ℝ) := lintegral_const_mul' _ _ (by simp)
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (K ^ 2) := mul_le_mul_right h2_int _
      _ = ENNReal.ofReal (M * K ^ 2) := (ENNReal.ofReal_mul hM).symm
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp3_0 hp3_t]
  have h3r : ((3 : ℝ≥0∞).toReal) = (3 : ℝ) := by norm_num
  rw [h3r]
  have hrpow := ENNReal.rpow_le_rpow h3_int (by positivity : (0 : ℝ) ≤ 1 / 3)
  exact hrpow.trans_eq (ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hM (sq_nonneg K)) (by positivity))

private lemma early_half_L3_bounded {v : ℝ³ → ℝ → ℝ³}
    (hv_sm : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico (0 : ℝ) 1))
    (hv_Hm : ∀ m : ℕ, ∀ T' < (1 : ℝ), ∃ C : ℝ, ∀ t ∈ Icc 0 T',
      eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) :
    ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) ((1 : ℝ) / 2), eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal C := by
  obtain ⟨M, hM⟩ := early_half_bounded hv_sm hv_Hm
  obtain ⟨C0, hC0⟩ := hv_Hm 0 ((1 : ℝ) / 2) (by norm_num)
  let M' := max M 0
  let K0 := max C0 0
  refine ⟨(M' * K0 ^ 2) ^ ((1 : ℝ) / 3), fun t ht => ?_⟩
  have hL2 : eLpNorm (v · t) 2 volume ≤ ENNReal.ofReal K0 := by
    have heq : eLpNorm (v · t) 2 volume = eLpNorm (iteratedFDeriv ℝ 0 (v · t)) 2 volume := by
      rw [← eLpNorm_norm (f := fun x => v x t), ← eLpNorm_norm (f := iteratedFDeriv ℝ 0 (fun x => v x t))]
      have hfun : (fun x : ℝ³ => ‖v x t‖) = fun x : ℝ³ => ‖iteratedFDeriv ℝ 0 (fun y => v y t) x‖ :=
        funext fun x => (norm_iteratedFDeriv_zero (f := fun y => v y t) (x := x)).symm
      rw [hfun]
    rw [heq]
    exact (hC0 t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  exact eLpNorm_three_le_of_L2_Linfty (le_max_right _ _) (le_max_right _ _) hL2
    (fun x => (hM x t ht).trans (le_max_left _ _))

end ReductionCore

def H1 : Prop :=
  ∀ (u₀ : ℝ³ → ℝ³), InitialVelocityConditionDecay u₀ → u₀ 0 ≠ 0 →
    u₀ 0 = ‖u₀ 0‖ • EuclideanSpace.single 0 1 → eLpNorm u₀ 2 volume ≤ 1 →
    ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico (0 : ℝ) 1, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico (0 : ℝ) 1, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico (0 : ℝ) 1) ∧
        ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico (0 : ℝ) 1) ∧
        ∀ m : ℕ, ∀ T' < (1 : ℝ), ∃ C : ℝ, ∀ t ∈ Icc 0 T',
          eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) →
      ∃ C : ℝ, ∀ t ∈ Ico ((1 : ℝ) / 2) 1, eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal C

def H2 : Prop :=
  ∀ (u₀ : ℝ³ → ℝ³), InitialVelocityConditionDecay u₀ → u₀ 0 ≠ 0 →
    u₀ 0 = ‖u₀ 0‖ • EuclideanSpace.single 0 1 → 1 < eLpNorm u₀ 2 volume →
    ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico (0 : ℝ) 1, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico (0 : ℝ) 1, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico (0 : ℝ) 1) ∧
        ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico (0 : ℝ) 1) ∧
        ∀ m : ℕ, ∀ T' < (1 : ℝ), ∃ C : ℝ, ∀ t ∈ Icc 0 T',
          eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) →
      ∃ C : ℝ, ∀ t ∈ Ico ((1 : ℝ) / 2) 1, eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal C

theorem main : H1 → H2 →
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 u₀ hu₀_dec T hT _ v p hsol
  rcases hsol with ⟨hpde, hdiv, hinit, hv_sm, hp_sm, hv_Hm⟩
  by_cases hzero_u : ∀ x : ℝ³, u₀ x = 0
  · refine ⟨0, fun t ht => ?_⟩
    have hinit0 : ∀ x : ℝ³, v x 0 = 0 := fun x => (hinit x).trans (hzero_u x)
    have hvt0 : (fun x : ℝ³ => v x t) = 0 :=
      funext fun x => zero_data_vanishes hpde hdiv hinit0 hv_sm hp_sm hv_Hm x ht
    change eLpNorm (fun x : ℝ³ => v x t) 3 volume ≤ ENNReal.ofReal 0
    rw [hvt0, eLpNorm_zero]
    exact zero_le
  · push Not at hzero_u
    obtain ⟨a, ha⟩ := hzero_u
    let u_a : ℝ³ → ℝ³ := fun x => u₀ (x + a)
    let v_a : ℝ³ → ℝ → ℝ³ := fun x t => v (x + a) t
    let p_a : ℝ³ → ℝ → ℝ := fun x t => p (x + a) t
    have hua_dec : InitialVelocityConditionDecay u_a := initialVelocityConditionDecay_comp_add hu₀_dec a
    have hua_ne : u_a 0 ≠ 0 := by simpa [u_a] using ha
    have hsol_a := translated_solution_props a hpde hdiv hinit hv_sm hp_sm hv_Hm
    obtain ⟨Q, hQ, hQv⟩ := exists_involutive_iso_align (u_a 0)
    let lam : ℝ := Real.sqrt T
    have hlam : 0 < lam := Real.sqrt_pos.mpr hT
    have hlam2 : lam ^ 2 = T := Real.sq_sqrt (le_of_lt hT)
    let u₁ : ℝ³ → ℝ³ := fun x => lam • Q (u_a (lam • Q x))
    let v₁ : ℝ³ → ℝ → ℝ³ := fun x s => lam • Q (v_a (lam • Q x) (lam ^ 2 * s))
    let p₁ : ℝ³ → ℝ → ℝ := fun x s => lam ^ 2 * p_a (lam • Q x) (lam ^ 2 * s)
    have hu₁_zero : u₁ 0 = lam • (‖u_a 0‖ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
      simp only [u₁, map_zero, smul_zero, hQv]
    have hu₁_norm : ‖u₁ 0‖ = lam * ‖u_a 0‖ := by
      rw [hu₁_zero, norm_smul, norm_smul, Real.norm_of_nonneg (le_of_lt hlam),
        Real.norm_of_nonneg (norm_nonneg _)]
      simp
    have hu₁_ne : u₁ 0 ≠ 0 := by
      intro h0
      have hnorm0 : ‖u₁ 0‖ = 0 := by rw [h0, norm_zero]
      rw [hu₁_norm] at hnorm0
      rcases mul_eq_zero.mp hnorm0 with hlam0 | hu0
      · linarith
      · exact hua_ne (norm_eq_zero.mp hu0)
    have hu₁_align : u₁ 0 = ‖u₁ 0‖ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
      rw [hu₁_norm, hu₁_zero, smul_smul]
    have hu₁_dec : InitialVelocityConditionDecay u₁ :=
      initialVelocityConditionDecay_symm0 Q hQ hlam hua_dec
    have hsol₁ := rescaled_solution_props Q hQ hT hsol_a.1 hsol_a.2.1 hsol_a.2.2.1
      hsol_a.2.2.2.1 hsol_a.2.2.2.2.1 hsol_a.2.2.2.2.2
    obtain ⟨C_early, hC_early⟩ := early_half_L3_bounded hsol₁.2.2.2.1 hsol₁.2.2.2.2.2
    have hC_late_ex : ∃ C : ℝ, ∀ s ∈ Ico ((1 : ℝ) / 2) 1,
        eLpNorm (v₁ · s) 3 volume ≤ ENNReal.ofReal C := by
      by_cases hL2 : eLpNorm u₁ 2 volume ≤ 1
      · exact h1 u₁ hu₁_dec hu₁_ne hu₁_align hL2 v₁ p₁ hsol₁
      · exact h2 u₁ hu₁_dec hu₁_ne hu₁_align (lt_of_not_ge hL2) v₁ p₁ hsol₁
    obtain ⟨C_late, hC_late⟩ := hC_late_ex
    refine ⟨max C_early C_late, fun t ht => ?_⟩
    let s : ℝ := t / T
    have hs0 : 0 ≤ s := div_nonneg ht.1 (le_of_lt hT)
    have hs1 : s < 1 := (div_lt_one hT).mpr ht.2
    have hts : lam ^ 2 * s = t := by
      rw [hlam2]
      exact mul_div_cancel₀ t (ne_of_gt hT)
    have hL3_a : eLpNorm (v · t) 3 volume = eLpNorm (v_a · t) 3 volume :=
      (eLpNorm_comp_add_right (v · t) a (by norm_num) (by norm_num)).symm
    have hL3_1 : eLpNorm (v_a · t) 3 volume = eLpNorm (v₁ · s) 3 volume := by
      change eLpNorm (v_a · t) 3 volume =
        eLpNorm (fun z => lam • Q (v_a (lam • Q z) (lam ^ 2 * s))) 3 volume
      rw [eLpNorm_three_symm0 Q hlam (v_a · (lam ^ 2 * s)), hts]
    rw [hL3_a, hL3_1]
    by_cases hsh : s ≤ (1 : ℝ) / 2
    · exact (hC_early s ⟨hs0, hsh⟩).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    · exact (hC_late s ⟨le_of_lt (lt_of_not_ge hsh), hs1⟩).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H2_R1_H1_R1
