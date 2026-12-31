import OMAReductions.R_arxiv_1912_03534_R2
import Mathlib

/-
Proof of `arxiv-1912.03534.R2.H1` (a.e. convergence of lacunary spherical partial sums
`S_{2^j} f(x) → f(x)` for every `f ∈ L²(𝕋^N)`, Kojima 1979 / Kolmogorov–Zygmund method).

Architecture:
1. Define the `N`-dimensional Euclidean Gaussian kernel `gaussND N t y = ∏ i, √(π/t) exp(-π² y_i² / t)`
   and the torus heat smoothing `heatTorus N f t z = ∫ y, gaussND N t y * f (z - y)`.
2. Using Fubini, Haar translation invariance on `UnitAddTorus (Fin N)`, and `fourierIntegral_gaussian`,
   prove `heatTorus N f t ∈ L²(𝕋^N)` with exact Fourier coefficients
   `mFourierCoeff (heatTorus N f t) k = exp(-t * ∑ i, k_i²) * mFourierCoeff f k`.
3. **Step A (Parseval + Tonelli comparison at `t_j = 4^{-j}`)**:
   For every `k ∈ ℤ^N`, the multiplier difference `m_j(k) = 1_{‖k‖ ≤ 2^j} - exp(-‖k‖² / 4^j)` satisfies
   `∑'_j |m_j(k)|² ≤ 3` (using `1 - e^{-u} ≤ u` for `‖k‖ ≤ 2^j` and `e^{-u} ≤ 1/u` for `‖k‖ > 2^j`).
   By Parseval (`mFourierBasis`) and `lintegral_tsum`,
   `∫⁻ z, ∑'_j ‖S_{2^j} f z - heatTorus N f (4^{-j}) z‖ₑ² ≤ 3 ‖f‖_{L²}² < ⊤`,
   hence `S_{2^j} f z - heatTorus N f (4^{-j}) z → 0` for a.e. `z`.
4. **Step B (Lebesgue differentiation on `Fin N → ℝ` + dyadic-annuli Gaussian bound)**:
   Lift `f` to a `ℤ^N`-periodic locally integrable function `F` on `Fin N → ℝ`. By
   `IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub`, a.e. `x` is a Lebesgue point of `F`, with
   `A(r) = ⨍_{closedBall 0 r} ‖F (x - y) - F x‖ → 0` as `r → 0⁺` and `A(r)` uniformly bounded for `r > 0`.
   Splitting `ℝ^N` into `closedBall 0 σ` and dyadic annuli `closedBall 0 (2^{k+1} σ) \ closedBall 0 (2^k σ)`
   (`σ = 2^{-j}`) yields
   `‖heatTorus N f (4^{-j}) z - f z‖ ≤ (2√π)^N * (A(2^{-j}) + ∑'_k 2^{(k+1)N} exp(-π² 4^k) A(2^{k+1} 2^{-j}))`,
   which tends to `0` by dominated convergence on `ℕ`.
-/

namespace OMA.Proof_arxiv_1912_03534_R2_H1

open MeasureTheory Filter Topology UnitAddTorus Finset
open scoped BigOperators ENNReal NNReal Real

-- Match the normalized Haar measure instance used in `Mathlib.Analysis.Fourier.AddCircleMulti`.
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

section Helpers

private lemma lintegral_biUnion_finset_le' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (t : ι → Set α) (f : α → ℝ≥0∞) :
    ∫⁻ x in ⋃ i ∈ s, t i, f x ∂μ ≤ ∑ i ∈ s, ∫⁻ x in t i, f x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (lintegral_union_le _ _ _).trans (add_le_add (le_refl _) ih)

private lemma lp_coeFn_finset_sum {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} {ι : Type*} (s : Finset ι) (g : ι → Lp E p μ) :
    ((∑ i ∈ s, g i : Lp E p μ) : α → E) =ᵐ[μ] fun x => ∑ i ∈ s, (g i : α → E) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero E p μ] with x hx
    rw [Finset.sum_empty]
    exact hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ s, g i), ih] with x hadd hih
    rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]

end Helpers

section GaussianKernel

private noncomputable def gauss1D (t u : ℝ) : ℝ :=
  Real.sqrt (Real.pi / t) * Real.exp (-(Real.pi ^ 2 / t) * u ^ 2)

private noncomputable def gaussND (N : ℕ) (t : ℝ) (y : Fin N → ℝ) : ℝ :=
  ∏ i : Fin N, gauss1D t (y i)

private lemma gauss1D_nonneg (t u : ℝ) : 0 ≤ gauss1D t u :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)

private lemma gaussND_nonneg (N : ℕ) (t : ℝ) (y : Fin N → ℝ) : 0 ≤ gaussND N t y :=
  Finset.prod_nonneg (fun _ _ => gauss1D_nonneg t _)

private lemma continuous_gauss1D (t : ℝ) : Continuous (gauss1D t) := by
  unfold gauss1D
  fun_prop

private lemma continuous_gaussND (N : ℕ) (t : ℝ) : Continuous (gaussND N t) := by
  unfold gaussND
  exact continuous_finsetProd Finset.univ (fun i _ => (continuous_gauss1D t).comp (continuous_apply i))

private lemma integrable_gauss1D {t : ℝ} (ht : 0 < t) : Integrable (gauss1D t) volume := by
  have hb : 0 < Real.pi ^ 2 / t := by positivity
  exact (integrable_exp_neg_mul_sq hb).const_mul _

private lemma integral_gauss1D {t : ℝ} (ht : 0 < t) : ∫ u : ℝ, gauss1D t u = 1 := by
  unfold gauss1D
  rw [integral_const_mul, integral_gaussian (Real.pi ^ 2 / t)]
  have harg : Real.pi / (Real.pi ^ 2 / t) = t / Real.pi := by field_simp
  rw [harg, ← Real.sqrt_mul (by positivity : 0 ≤ Real.pi / t)]
  have hprod : Real.pi / t * (t / Real.pi) = 1 := by field_simp
  rw [hprod, Real.sqrt_one]

private lemma integrable_gaussND (N : ℕ) {t : ℝ} (ht : 0 < t) :
    Integrable (gaussND N t) volume := by
  unfold gaussND
  exact Integrable.fintype_prod (fun _ : Fin N => integrable_gauss1D ht)

private lemma integral_gaussND (N : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫ y : Fin N → ℝ, gaussND N t y = 1 := by
  change ∫ y : Fin N → ℝ, (∏ i : Fin N, gauss1D t (y i)) ∂(Measure.pi fun _ : Fin N => volume) = 1
  rw [MeasureTheory.integral_fintype_prod_eq_prod]
  simp [integral_gauss1D ht]

private lemma lintegral_gaussND (N : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫⁻ y : Fin N → ℝ, ENNReal.ofReal (gaussND N t y) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussND N ht)
    (ae_of_all _ (gaussND_nonneg N t)), integral_gaussND N ht, ENNReal.ofReal_one]

private lemma integral_gauss1D_fourier {t : ℝ} (ht : 0 < t) (k : ℤ) :
    ∫ u : ℝ, (gauss1D t u : ℂ) * fourier (-k) (u : UnitAddCircle) =
      (Real.exp (-t * (k : ℝ) ^ 2) : ℂ) := by
  have hb_pos : 0 < Real.pi ^ 2 / t := by positivity
  have hb_re : 0 < ((Real.pi ^ 2 / t : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]; exact hb_pos
  have hrew : ∀ u : ℝ,
      (gauss1D t u : ℂ) * fourier (-k) (u : UnitAddCircle) =
      (Real.sqrt (Real.pi / t) : ℂ) *
        (Complex.exp (Complex.I * ((-2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * (u : ℂ)) *
          Complex.exp (-((Real.pi ^ 2 / t : ℝ) : ℂ) * (u : ℂ) ^ 2)) := by
    intro u
    unfold gauss1D
    rw [fourier_coe_apply]
    simp only [Int.cast_neg, Complex.ofReal_mul, Complex.ofReal_exp,
      Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_pow]
    rw [mul_assoc]
    congr 1
    rw [mul_comm]
    congr 1
    congr 1; push_cast; ring
  simp_rw [hrew]
  rw [integral_const_mul, fourierIntegral_gaussian hb_re ((-2 * Real.pi * (k : ℝ) : ℝ) : ℂ)]
  have hcpow :
      ((Real.pi : ℂ) / ((Real.pi ^ 2 / t : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      (Real.sqrt (t / Real.pi) : ℂ) := by
    have hdiv : (Real.pi : ℂ) / ((Real.pi ^ 2 / t : ℝ) : ℂ) = ((t / Real.pi : ℝ) : ℂ) := by
      push_cast; field_simp
    rw [hdiv, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity : 0 ≤ t / Real.pi)]
    norm_num
  have hexp_eq :
      Complex.exp (-((-2 * Real.pi * (k : ℝ) : ℝ) : ℂ) ^ 2 / (4 * ((Real.pi ^ 2 / t : ℝ) : ℂ))) =
      (Real.exp (-t * (k : ℝ) ^ 2) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    field_simp
    ring
  rw [hcpow, hexp_eq, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.sqrt_mul (by positivity : 0 ≤ Real.pi / t)]
  have hprod : Real.pi / t * (t / Real.pi) = 1 := by field_simp
  rw [hprod, Real.sqrt_one, Complex.ofReal_one, one_mul]

private lemma integral_gaussND_mFourier (N : ℕ) {t : ℝ} (ht : 0 < t) (k : Fin N → ℤ) :
    ∫ y : Fin N → ℝ, (gaussND N t y : ℂ) * mFourier (-k) (fun i => (y i : UnitAddCircle)) =
      (Real.exp (-t * ∑ i : Fin N, (k i : ℝ) ^ 2) : ℂ) := by
  have hprod : ∀ y : Fin N → ℝ,
      (gaussND N t y : ℂ) * mFourier (-k) (fun i => (y i : UnitAddCircle)) =
      ∏ i : Fin N, ((gauss1D t (y i) : ℂ) * fourier (-(k i)) (y i : UnitAddCircle)) := by
    intro y
    simp only [gaussND, mFourier, ContinuousMap.coe_mk, Pi.neg_apply, Complex.ofReal_prod,
      Finset.prod_mul_distrib]
  simp_rw [hprod]
  change ∫ y : Fin N → ℝ, (∏ i : Fin N, ((gauss1D t (y i) : ℂ) * fourier (-(k i)) (y i : UnitAddCircle)))
      ∂(Measure.pi fun _ : Fin N => volume) = _
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun i (u : ℝ) => (gauss1D t u : ℂ) * fourier (-(k i)) (u : UnitAddCircle))]
  simp_rw [integral_gauss1D_fourier ht]
  rw [← Complex.ofReal_prod, ← Real.exp_sum, Finset.mul_sum]

private lemma gaussND_eq_pow_exp (N : ℕ) (t : ℝ) (y : Fin N → ℝ) :
    gaussND N t y = (Real.sqrt (Real.pi / t)) ^ N * Real.exp (-(Real.pi ^ 2 / t) * ∑ i : Fin N, (y i) ^ 2) := by
  unfold gaussND gauss1D
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, Finset.mul_sum]

end GaussianKernel

section HeatTorus

private noncomputable def toTorus (N : ℕ) (y : Fin N → ℝ) : UnitAddTorus (Fin N) :=
  fun i => (y i : UnitAddCircle)

private lemma continuous_toTorus (N : ℕ) : Continuous (toTorus N) := by
  unfold toTorus
  exact continuous_pi (fun i => (AddCircle.continuous_mk' 1).comp (continuous_apply i))

private noncomputable def heatTorus (N : ℕ) (f : UnitAddTorus (Fin N) → ℂ) (t : ℝ)
    (z : UnitAddTorus (Fin N)) : ℂ :=
  ∫ y : Fin N → ℝ, (gaussND N t y : ℂ) * f (z - toTorus N y)

private lemma measurePreserving_shear (N : ℕ) :
    MeasurePreserving
      (fun p : UnitAddTorus (Fin N) × (Fin N → ℝ) => (p.1 - toTorus N p.2, p.2))
      (volume.prod volume) (volume.prod volume) := by
  have hmeas : Measurable (fun p : UnitAddTorus (Fin N) × (Fin N → ℝ) => (p.1 - toTorus N p.2, p.2)) :=
    ((continuous_fst.sub ((continuous_toTorus N).comp continuous_snd)).prodMk continuous_snd).measurable
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.prod_apply_symm (hmeas hs), Measure.prod_apply_symm hs]
  refine lintegral_congr (fun y => ?_)
  have hmp : MeasurePreserving (fun z : UnitAddTorus (Fin N) => z - toTorus N y) volume volume :=
    measurePreserving_sub_right volume (toTorus N y)
  have hs_y : MeasurableSet ((fun z : UnitAddTorus (Fin N) => (z, y)) ⁻¹' s) :=
    hs.preimage (measurable_id.prodMk measurable_const)
  simpa [Set.preimage] using hmp.measure_preimage hs_y.nullMeasurableSet

private lemma aestronglyMeasurable_shift_mul (N : ℕ) {f : UnitAddTorus (Fin N) → ℂ}
    (hf : AEStronglyMeasurable f volume) (t : ℝ) :
    AEStronglyMeasurable
      (fun p : UnitAddTorus (Fin N) × (Fin N → ℝ) => (gaussND N t p.2 : ℂ) * f (p.1 - toTorus N p.2))
      (volume.prod volume) := by
  have h1 : AEStronglyMeasurable (fun p : UnitAddTorus (Fin N) × (Fin N → ℝ) => (gaussND N t p.2 : ℂ))
      (volume.prod volume) :=
    (Complex.continuous_ofReal.comp ((continuous_gaussND N t).comp continuous_snd)).aestronglyMeasurable
  have h2 : AEStronglyMeasurable (fun p : UnitAddTorus (Fin N) × (Fin N → ℝ) => f (p.1 - toTorus N p.2))
      (volume.prod volume) := by
    have hcomp : AEStronglyMeasurable (fun p : UnitAddTorus (Fin N) × (Fin N → ℝ) => f p.1)
        (volume.prod volume) := hf.comp_fst
    exact hcomp.comp_measurePreserving (measurePreserving_shear N)
  exact h1.mul h2

private lemma integrable_shift_mul (N : ℕ) {f : UnitAddTorus (Fin N) → ℂ}
    (hf : Integrable f volume) {t : ℝ} (ht : 0 < t) :
    Integrable
      (fun p : UnitAddTorus (Fin N) × (Fin N → ℝ) => (gaussND N t p.2 : ℂ) * f (p.1 - toTorus N p.2))
      (volume.prod volume) := by
  refine ⟨aestronglyMeasurable_shift_mul N hf.aestronglyMeasurable t, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod_symm]
  · have hnorm : ∀ y : Fin N → ℝ,
        (∫⁻ z : UnitAddTorus (Fin N), ‖(gaussND N t y : ℂ) * f (z - toTorus N y)‖ₑ) =
        ENNReal.ofReal (gaussND N t y) * ∫⁻ z : UnitAddTorus (Fin N), ‖f z‖ₑ := by
      intro y
      have hg : 0 ≤ gaussND N t y := gaussND_nonneg N t y
      have hrew : ∀ z : UnitAddTorus (Fin N),
          ‖(gaussND N t y : ℂ) * f (z - toTorus N y)‖ₑ =
          ENNReal.ofReal (gaussND N t y) * ‖f (z - toTorus N y)‖ₑ := by
        intro z
        rw [enorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hg]
      simp_rw [hrew]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      have hmp := measurePreserving_sub_right (volume : Measure (UnitAddTorus (Fin N))) (toTorus N y)
      exact hmp.lintegral_comp_emb (MeasurableEquiv.subRight (toTorus N y)).measurableEmbedding
        (fun z => ‖f z‖ₑ)
    simp_rw [hnorm]
    rw [lintegral_mul_const _ ((continuous_gaussND N t).measurable.ennreal_ofReal),
      lintegral_gaussND N ht, one_mul]
    exact hf.hasFiniteIntegral
  · exact (aestronglyMeasurable_shift_mul N hf.aestronglyMeasurable t).enorm

private lemma sq_integral_weighted_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w g : α → ℝ} (hw : ∀ y, 0 ≤ w y) (hw_int : Integrable w μ) (hw_one : ∫ y, w y ∂μ = 1)
    (hwg : Integrable (fun y => w y * g y) μ)
    (hwg2 : Integrable (fun y => w y * g y ^ 2) μ) :
    (∫ y, w y * g y ∂μ) ^ 2 ≤ ∫ y, w y * g y ^ 2 ∂μ := by
  set c := ∫ y, w y * g y ∂μ
  have hnonneg : 0 ≤ ∫ y, w y * (g y - c) ^ 2 ∂μ :=
    integral_nonneg (fun y => mul_nonneg (hw y) (sq_nonneg _))
  have h2 : Integrable (fun y => (2 * c) * (w y * g y)) μ := hwg.const_mul (2 * c)
  have h3 : Integrable (fun y => (c ^ 2) * w y) μ := hw_int.const_mul (c ^ 2)
  have h1 : Integrable (fun y => w y * g y ^ 2 - (2 * c) * (w y * g y)) μ := hwg2.sub h2
  have hexp : (fun y => w y * (g y - c) ^ 2) =
      fun y => (w y * g y ^ 2 - (2 * c) * (w y * g y)) + (c ^ 2) * w y := by
    ext y; ring
  rw [hexp, integral_add h1 h3, integral_sub hwg2 h2, integral_const_mul, integral_const_mul,
    hw_one] at hnonneg
  linarith

private lemma memLp_heatTorus (N : ℕ) {f : UnitAddTorus (Fin N) → ℂ}
    (hf : MemLp f 2 volume) {t : ℝ} (ht : 0 < t) :
    MemLp (heatTorus N f t) 2 volume := by
  have hf_int : Integrable f volume := hf.integrable one_le_two
  have hmeas : AEStronglyMeasurable (heatTorus N f t) volume :=
    (aestronglyMeasurable_shift_mul N hf.aestronglyMeasurable t).integral_prod_right'
  refine ⟨hmeas, ?_⟩
  have hsq_meas : AEStronglyMeasurable
      (fun p : UnitAddTorus (Fin N) × (Fin N → ℝ) => gaussND N t p.2 * ‖f (p.1 - toTorus N p.2)‖ ^ 2)
      (volume.prod volume) := by
    have h1 : AEStronglyMeasurable (fun p : UnitAddTorus (Fin N) × (Fin N → ℝ) => gaussND N t p.2)
        (volume.prod volume) :=
      ((continuous_gaussND N t).comp continuous_snd).aestronglyMeasurable
    have h2 : AEStronglyMeasurable
        (fun p : UnitAddTorus (Fin N) × (Fin N → ℝ) => ‖f (p.1 - toTorus N p.2)‖ ^ 2)
        (volume.prod volume) := by
      have hfst : AEStronglyMeasurable (fun p : UnitAddTorus (Fin N) × (Fin N → ℝ) => ‖f p.1‖ ^ 2)
          (volume.prod volume) := (hf.aestronglyMeasurable.norm.pow 2).comp_fst
      exact hfst.comp_measurePreserving (measurePreserving_shear N)
    exact h1.mul h2
  have hsq_fin : ∫⁻ p : UnitAddTorus (Fin N) × (Fin N → ℝ),
      ENNReal.ofReal (gaussND N t p.2 * ‖f (p.1 - toTorus N p.2)‖ ^ 2) ∂(volume.prod volume) < ⊤ := by
    rw [lintegral_prod_symm]
    · have hinner : ∀ y : Fin N → ℝ,
          (∫⁻ z : UnitAddTorus (Fin N), ENNReal.ofReal (gaussND N t y * ‖f (z - toTorus N y)‖ ^ 2)) =
          ENNReal.ofReal (gaussND N t y) * ∫⁻ z : UnitAddTorus (Fin N), ‖f z‖ₑ ^ 2 := by
        intro y
        have hrew : ∀ z : UnitAddTorus (Fin N),
            ENNReal.ofReal (gaussND N t y * ‖f (z - toTorus N y)‖ ^ 2) =
            ENNReal.ofReal (gaussND N t y) * ‖f (z - toTorus N y)‖ₑ ^ 2 := by
          intro z
          rw [ENNReal.ofReal_mul (gaussND_nonneg N t y), ENNReal.ofReal_pow (norm_nonneg _),
            ofReal_norm]
        simp_rw [hrew]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        have hmp := measurePreserving_sub_right (volume : Measure (UnitAddTorus (Fin N))) (toTorus N y)
        exact hmp.lintegral_comp_emb (MeasurableEquiv.subRight (toTorus N y)).measurableEmbedding
          (fun z => ‖f z‖ₑ ^ 2)
      simp_rw [hinner]
      rw [lintegral_mul_const _ ((continuous_gaussND N t).measurable.ennreal_ofReal),
        lintegral_gaussND N ht, one_mul]
      have hf2 := hf.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at hf2
      simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, one_div] at hf2
      have hpow : (∫⁻ z : UnitAddTorus (Fin N), ‖f z‖ₑ ^ 2) =
          ((∫⁻ z : UnitAddTorus (Fin N), ‖f z‖ₑ ^ 2) ^ (2 : ℝ)⁻¹) ^ (2 : ℝ) := by
        rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
      rw [hpow]
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf2.ne
    · exact hsq_meas.aemeasurable.ennreal_ofReal
  have hsq_int : Integrable
      (fun p : UnitAddTorus (Fin N) × (Fin N → ℝ) => gaussND N t p.2 * ‖f (p.1 - toTorus N p.2)‖ ^ 2)
      (volume.prod volume) := by
    refine ⟨hsq_meas, ?_⟩
    rw [HasFiniteIntegral]
    have hrew : ∀ p : UnitAddTorus (Fin N) × (Fin N → ℝ),
        ‖gaussND N t p.2 * ‖f (p.1 - toTorus N p.2)‖ ^ 2‖ₑ =
        ENNReal.ofReal (gaussND N t p.2 * ‖f (p.1 - toTorus N p.2)‖ ^ 2) := by
      intro p
      exact Real.enorm_eq_ofReal (mul_nonneg (gaussND_nonneg N t p.2) (sq_nonneg _))
    simp_rw [hrew]
    exact hsq_fin
  have hae_int1 : ∀ᵐ z ∂(volume : Measure (UnitAddTorus (Fin N))),
      Integrable (fun y => (gaussND N t y : ℂ) * f (z - toTorus N y)) volume :=
    (integrable_shift_mul N hf_int ht).prod_right_ae
  have hae_int2 : ∀ᵐ z ∂(volume : Measure (UnitAddTorus (Fin N))),
      Integrable (fun y => gaussND N t y * ‖f (z - toTorus N y)‖ ^ 2) volume :=
    hsq_int.prod_right_ae
  have hae_bound : ∀ᵐ z ∂(volume : Measure (UnitAddTorus (Fin N))),
      ‖heatTorus N f t z‖ₑ ^ 2 ≤
        ∫⁻ y : Fin N → ℝ, ENNReal.ofReal (gaussND N t y * ‖f (z - toTorus N y)‖ ^ 2) := by
    filter_upwards [hae_int1, hae_int2] with z hz1 hz2
    have hwg : Integrable (fun y => gaussND N t y * ‖f (z - toTorus N y)‖) volume := by
      convert hz1.norm using 1
      ext y
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussND_nonneg N t y)]
    have hnorm_le : ‖heatTorus N f t z‖ ≤ ∫ y : Fin N → ℝ, gaussND N t y * ‖f (z - toTorus N y)‖ := by
      calc
        ‖heatTorus N f t z‖ ≤ ∫ y : Fin N → ℝ, ‖(gaussND N t y : ℂ) * f (z - toTorus N y)‖ :=
          norm_integral_le_integral_norm _
        _ = ∫ y : Fin N → ℝ, gaussND N t y * ‖f (z - toTorus N y)‖ := by
          refine integral_congr_ae (ae_of_all _ (fun y => ?_))
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussND_nonneg N t y)]
    have hsq_le : ‖heatTorus N f t z‖ ^ 2 ≤ ∫ y : Fin N → ℝ, gaussND N t y * ‖f (z - toTorus N y)‖ ^ 2 := by
      calc
        ‖heatTorus N f t z‖ ^ 2 ≤ (∫ y : Fin N → ℝ, gaussND N t y * ‖f (z - toTorus N y)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
        _ ≤ ∫ y : Fin N → ℝ, gaussND N t y * ‖f (z - toTorus N y)‖ ^ 2 :=
          sq_integral_weighted_le (gaussND_nonneg N t) (integrable_gaussND N ht)
            (integral_gaussND N ht) hwg hz2
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hz2
        (ae_of_all _ (fun y => mul_nonneg (gaussND_nonneg N t y) (sq_nonneg _)))]
    exact ENNReal.ofReal_le_ofReal hsq_le
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, one_div]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
  calc
    ∫⁻ z : UnitAddTorus (Fin N), ‖heatTorus N f t z‖ₑ ^ 2
        ≤ ∫⁻ z : UnitAddTorus (Fin N), ∫⁻ y : Fin N → ℝ,
            ENNReal.ofReal (gaussND N t y * ‖f (z - toTorus N y)‖ ^ 2) :=
          lintegral_mono_ae hae_bound
    _ = ∫⁻ p : UnitAddTorus (Fin N) × (Fin N → ℝ),
            ENNReal.ofReal (gaussND N t p.2 * ‖f (p.1 - toTorus N p.2)‖ ^ 2) ∂(volume.prod volume) :=
          (lintegral_prod _ hsq_meas.aemeasurable.ennreal_ofReal).symm
    _ < ⊤ := hsq_fin

private lemma mFourierCoeff_heatTorus (N : ℕ) {f : UnitAddTorus (Fin N) → ℂ}
    (hf : Integrable f volume) {t : ℝ} (ht : 0 < t) (k : Fin N → ℤ) :
    mFourierCoeff (heatTorus N f t) k =
      (Real.exp (-t * ∑ i : Fin N, (k i : ℝ) ^ 2) : ℂ) * mFourierCoeff f k := by
  unfold mFourierCoeff heatTorus
  simp_rw [smul_eq_mul, ← integral_const_mul]
  have hint : Integrable
      (fun p : UnitAddTorus (Fin N) × (Fin N → ℝ) =>
        mFourier (-k) p.1 * ((gaussND N t p.2 : ℂ) * f (p.1 - toTorus N p.2)))
      (volume.prod volume) := by
    have hbase := integrable_shift_mul N hf ht
    have hgm : AEStronglyMeasurable
        (fun p : UnitAddTorus (Fin N) × (Fin N → ℝ) => mFourier (-k) p.1)
        (volume.prod volume) :=
      ((mFourier (-k)).continuous.comp continuous_fst).aestronglyMeasurable
    refine hbase.norm.mono' (hgm.mul hbase.aestronglyMeasurable) (ae_of_all _ (fun p => ?_))
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (((mFourier (-k)).norm_coe_le_norm p.1).trans_eq mFourier_norm)
  rw [integral_integral_swap hint]
  have hinner : ∀ y : Fin N → ℝ,
      ∫ z : UnitAddTorus (Fin N), mFourier (-k) z * ((gaussND N t y : ℂ) * f (z - toTorus N y)) =
      ((gaussND N t y : ℂ) * mFourier (-k) (toTorus N y)) *
        ∫ u : UnitAddTorus (Fin N), mFourier (-k) u * f u := by
    intro y
    have hshift :
        ∫ z : UnitAddTorus (Fin N), mFourier (-k) z * ((gaussND N t y : ℂ) * f (z - toTorus N y)) =
        ∫ u : UnitAddTorus (Fin N), mFourier (-k) (u + toTorus N y) * ((gaussND N t y : ℂ) * f u) := by
      have hmp := measurePreserving_add_right (volume : Measure (UnitAddTorus (Fin N))) (toTorus N y)
      rw [← hmp.integral_comp (MeasurableEquiv.addRight (toTorus N y)).measurableEmbedding
        (fun z => mFourier (-k) z * ((gaussND N t y : ℂ) * f (z - toTorus N y)))]
      simp only [add_sub_cancel_right]
    rw [hshift]
    have hfactor : ∀ u : UnitAddTorus (Fin N),
        mFourier (-k) (u + toTorus N y) * ((gaussND N t y : ℂ) * f u) =
        ((gaussND N t y : ℂ) * mFourier (-k) (toTorus N y)) * (mFourier (-k) u * f u) := by
      intro u
      have hm_add : mFourier (-k) (u + toTorus N y) = mFourier (-k) u * mFourier (-k) (toTorus N y) := by
        simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, Pi.neg_apply,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        rw [fourier_apply, fourier_apply, fourier_apply, smul_add, AddCircle.toCircle_add,
          Circle.coe_mul]
      rw [hm_add]; ring
    simp_rw [hfactor]
    rw [integral_const_mul]
  simp_rw [hinner]
  rw [integral_mul_const]
  unfold toTorus
  rw [integral_gaussND_mFourier N ht k, ← integral_const_mul]

end HeatTorus

section MultiplierBound

private lemma sum_multiplier_sq_le (N : ℕ) (k : Fin N → ℤ) :
    (∑' j : ℕ, ENNReal.ofReal
      (((if k ∈ OMA.S_arxiv_1912_03534.sphericalFrequencies N ((2 : ℝ) ^ j) then (1 : ℝ) else 0) -
        Real.exp (-(((4 : ℝ) ^ j)⁻¹) * ∑ i : Fin N, (k i : ℝ) ^ 2)) ^ 2)) ≤ 3 := by
  let S : ℝ := ∑ i : Fin N, (k i : ℝ) ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hmem_iff : ∀ j : ℕ,
      k ∈ OMA.S_arxiv_1912_03534.sphericalFrequencies N ((2 : ℝ) ^ j) ↔ S ≤ (4 : ℝ) ^ j := by
    intro j
    unfold OMA.S_arxiv_1912_03534.sphericalFrequencies
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    have h4 : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4]
    constructor
    · exact fun h => h.2
    · intro hS
      refine ⟨fun i => ?_, hS⟩
      have hi_sq : ((k i : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ j) ^ 2 := by
        calc
          ((k i : ℝ)) ^ 2 ≤ S :=
            Finset.single_le_sum (fun m _ => sq_nonneg (k m : ℝ)) (Finset.mem_univ i)
          _ ≤ (4 : ℝ) ^ j := hS
          _ = ((2 : ℝ) ^ j) ^ 2 := h4.symm
      have habs : |(k i : ℝ)| ≤ (2 : ℝ) ^ j := by
        nlinarith [sq_abs (k i : ℝ), abs_nonneg (k i : ℝ), show (0 : ℝ) ≤ (2 : ℝ) ^ j by positivity]
      have hceil : (2 : ℝ) ^ j ≤ (⌈(2 : ℝ) ^ j⌉ : ℝ) := Int.le_ceil _
      have hle : (k i : ℝ) ≤ (⌈(2 : ℝ) ^ j⌉ : ℝ) := (le_abs_self _).trans (habs.trans hceil)
      have hge : -(⌈(2 : ℝ) ^ j⌉ : ℝ) ≤ (k i : ℝ) := by
        have := (abs_le.mp habs).1; linarith
      exact ⟨by exact_mod_cast hge, by exact_mod_cast hle⟩
  by_cases hk0 : k = 0
  · subst hk0
    have hS0 : S = 0 := by
      simp only [S, Pi.zero_apply, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, Finset.sum_const_zero]
    have hterm : ∀ j : ℕ,
        ((if (0 : Fin N → ℤ) ∈ OMA.S_arxiv_1912_03534.sphericalFrequencies N ((2 : ℝ) ^ j)
          then (1 : ℝ) else 0) - Real.exp (-(((4 : ℝ) ^ j)⁻¹) * S)) ^ 2 = 0 := by
      intro j
      rw [if_pos ((hmem_iff j).mpr (by rw [hS0]; positivity)), hS0, mul_zero, Real.exp_zero, sub_self,
        zero_pow (by norm_num)]
    change (∑' j : ℕ, ENNReal.ofReal
      (((if (0 : Fin N → ℤ) ∈ OMA.S_arxiv_1912_03534.sphericalFrequencies N ((2 : ℝ) ^ j)
        then (1 : ℝ) else 0) - Real.exp (-(((4 : ℝ) ^ j)⁻¹) * S)) ^ 2)) ≤ 3
    simp_rw [hterm, ENNReal.ofReal_zero, tsum_zero]
    exact bot_le
  · let Snat : ℕ := ∑ i : Fin N, (k i).natAbs ^ 2
    have hS_eq : S = (Snat : ℝ) := by
      simp only [S, Snat, Nat.cast_sum, Nat.cast_pow]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hcast : ((k i).natAbs : ℝ) = |(k i : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [hcast, sq_abs]
    have hSnat_pos : 1 ≤ Snat := by
      have hex : ∃ i : Fin N, k i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hk0 (funext hall)
      obtain ⟨i, hi⟩ := hex
      have hi1 : 1 ≤ (k i).natAbs ^ 2 := by
        have : 1 ≤ (k i).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hi)
        nlinarith
      exact hi1.trans (Finset.single_le_sum (f := fun m : Fin N => (k m).natAbs ^ 2)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    let j0 : ℕ := Nat.clog 4 Snat
    have hS_le_j0 : S ≤ (4 : ℝ) ^ j0 := by
      rw [hS_eq]
      exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 4) Snat
    have hterm_le : ∀ j : ℕ,
        ((if k ∈ OMA.S_arxiv_1912_03534.sphericalFrequencies N ((2 : ℝ) ^ j) then (1 : ℝ) else 0) -
          Real.exp (-(((4 : ℝ) ^ j)⁻¹) * S)) ^ 2 ≤
        if j0 ≤ j then ((1 : ℝ) / 16) ^ (j - j0) else ((1 : ℝ) / 16) ^ (j0 - 1 - j) := by
      intro j
      by_cases hj : j0 ≤ j
      · rw [if_pos hj]
        have hS_le : S ≤ (4 : ℝ) ^ j :=
          hS_le_j0.trans (pow_le_pow_right₀ (by norm_num) hj)
        rw [if_pos ((hmem_iff j).mpr hS_le)]
        set u : ℝ := ((4 : ℝ) ^ j)⁻¹ * S
        have hexp_ge : 1 - u ≤ Real.exp (-u) := by
          have := Real.add_one_le_exp (-u); linarith
        have hdiff_nonneg : 0 ≤ 1 - Real.exp (-u) := by
          have hu0 : 0 ≤ u := by positivity
          have : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          linarith
        have hdiff_le : 1 - Real.exp (-u) ≤ u := by linarith
        have hsq1 : (1 - Real.exp (-u)) ^ 2 ≤ u ^ 2 :=
          pow_le_pow_left₀ hdiff_nonneg hdiff_le 2
        have hneg_u : -(((4 : ℝ) ^ j)⁻¹) * S = -u := by simp only [u]; ring
        rw [hneg_u]
        calc
          (1 - Real.exp (-u)) ^ 2 ≤ u ^ 2 := hsq1
          _ = S ^ 2 / (16 : ℝ) ^ j := by
            simp only [u]
            have h16 : ((4 : ℝ) ^ j) ^ 2 = (16 : ℝ) ^ j := by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
            rw [mul_pow, inv_pow, h16, inv_mul_eq_div]
          _ ≤ ((4 : ℝ) ^ j0) ^ 2 / (16 : ℝ) ^ j := by gcongr
          _ = ((1 : ℝ) / 16) ^ (j - j0) := by
            have h16_j0 : ((4 : ℝ) ^ j0) ^ 2 = (16 : ℝ) ^ j0 := by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
            rw [h16_j0, one_div, inv_pow]
            have hj_eq : j = j0 + (j - j0) := (Nat.add_sub_of_le hj).symm
            conv_lhs => rw [hj_eq, pow_add]
            have hpos : (16 : ℝ) ^ j0 ≠ 0 := by positivity
            field_simp
      · rw [if_neg hj]
        have hj_lt : j < j0 := Nat.lt_of_not_ge hj
        have hSnat_gt1 : 1 < Snat := by
          by_contra hle
          have h1 : Snat = 1 := by omega
          have hj0_zero : j0 = 0 := by simp [j0, h1]
          omega
        have hgt_j0 : (4 : ℝ) ^ (j0 - 1) < S := by
          rw [hS_eq]
          have h1 : 4 ^ (j0 - 1) < Snat := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 4) hSnat_gt1
          exact_mod_cast h1
        have hS_gt : (4 : ℝ) ^ j < S := by
          have : (4 : ℝ) ^ j ≤ (4 : ℝ) ^ (j0 - 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        rw [if_neg (by rw [hmem_iff j]; linarith)]
        set u : ℝ := ((4 : ℝ) ^ j)⁻¹ * S
        have hu_pos : 0 < u := by
          have hS_pos : 0 < S := lt_trans (by positivity) hS_gt
          positivity
        have hexp_le : Real.exp (-u) ≤ u⁻¹ := by
          rw [Real.exp_neg]
          exact inv_anti₀ hu_pos (by linarith [Real.add_one_le_exp u])
        have hneg_u : -(((4 : ℝ) ^ j)⁻¹) * S = -u := by simp only [u]; ring
        rw [hneg_u, zero_sub, neg_sq]
        calc
          (Real.exp (-u)) ^ 2 ≤ (u⁻¹) ^ 2 :=
            pow_le_pow_left₀ (Real.exp_nonneg _) hexp_le 2
          _ = (16 : ℝ) ^ j / S ^ 2 := by
            simp only [u]
            have h16 : ((4 : ℝ) ^ j) ^ 2 = (16 : ℝ) ^ j := by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
            rw [mul_inv, inv_inv, mul_pow, h16, inv_pow, ← div_eq_mul_inv]
          _ ≤ (16 : ℝ) ^ j / ((4 : ℝ) ^ (j0 - 1)) ^ 2 := by
            have hpos : (0 : ℝ) < (4 : ℝ) ^ (j0 - 1) := by positivity
            gcongr
          _ = ((1 : ℝ) / 16) ^ (j0 - 1 - j) := by
            have h16_j0 : ((4 : ℝ) ^ (j0 - 1)) ^ 2 = (16 : ℝ) ^ (j0 - 1) := by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
            rw [h16_j0, one_div, inv_pow]
            have hj_eq : j0 - 1 = j + (j0 - 1 - j) := (Nat.add_sub_of_le (by omega)).symm
            conv_lhs => rw [hj_eq, pow_add]
            have hpos : (16 : ℝ) ^ j ≠ 0 := by positivity
            field_simp
    let g : ℕ → ℝ := fun j => if j0 ≤ j then ((1 : ℝ) / 16) ^ (j - j0) else ((1 : ℝ) / 16) ^ (j0 - 1 - j)
    have hg_nonneg : ∀ j, 0 ≤ g j := by
      intro j; dsimp only [g]; split_ifs <;> positivity
    have hgeom : HasSum (fun m : ℕ => ((1 : ℝ) / 16) ^ m) (16 / 15) := by
      have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num : (1 : ℝ) / 16 < 1)
      convert h using 1; norm_num
    have hg_sum_le : Summable g ∧ ∑' j, g j ≤ 3 := by
      let g1 : ℕ → ℝ := fun j => if j0 ≤ j then ((1 : ℝ) / 16) ^ (j - j0) else 0
      let g2 : ℕ → ℝ := fun j => if j < j0 then ((1 : ℝ) / 16) ^ (j0 - 1 - j) else 0
      have hg_eq : g = fun j => g1 j + g2 j := by
        ext j; dsimp only [g, g1, g2]
        by_cases hj : j0 ≤ j
        · rw [if_pos hj, if_pos hj, if_neg (by omega), add_zero]
        · rw [if_neg hj, if_neg hj, if_pos (by omega), zero_add]
      have hzero : ∑ i ∈ Finset.range j0, g1 i = 0 :=
        Finset.sum_eq_zero (fun i hi => if_neg (Nat.not_le_of_lt (Finset.mem_range.mp hi)))
      have hg1_has : HasSum g1 (16 / 15) := by
        rw [← hasSum_nat_add_iff' j0, hzero, sub_zero]
        exact hgeom.congr_fun (fun m => by simp [g1])
      have hg2_has : HasSum g2 (∑ i ∈ Finset.range j0, g2 i) :=
        hasSum_sum_of_ne_finset_zero (fun i hi => by
          have : ¬ i < j0 := by simpa [Finset.mem_range] using hi
          simp [g2, this])
      have hg2_le : ∑ i ∈ Finset.range j0, g2 i ≤ 16 / 15 := by
        have hsum_le : ∑ i ∈ Finset.range j0, g2 i ≤ ∑ m ∈ Finset.range j0, ((1 : ℝ) / 16) ^ m := by
          by_cases hj0 : j0 = 0
          · simp [hj0]
          · refine le_of_eq ?_
            refine Finset.sum_bij (fun i _ => j0 - 1 - i) ?_ ?_ ?_ ?_
            · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
            · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_range] at hi₁ hi₂; omega
            · intro m hm; rw [Finset.mem_range] at hm
              exact ⟨j0 - 1 - m, Finset.mem_range.mpr (by omega), by omega⟩
            · intro i hi; simp [g2, Finset.mem_range.mp hi]
        exact hsum_le.trans ((hgeom.summable.sum_le_tsum (Finset.range j0)
          (fun _ _ => by positivity)).trans_eq hgeom.tsum_eq)
      rw [hg_eq]
      refine ⟨hg1_has.summable.add hg2_has.summable, ?_⟩
      rw [(hg1_has.add hg2_has).tsum_eq]
      linarith
    calc
      ∑' j : ℕ, ENNReal.ofReal
          (((if k ∈ OMA.S_arxiv_1912_03534.sphericalFrequencies N ((2 : ℝ) ^ j) then (1 : ℝ) else 0) -
            Real.exp (-(((4 : ℝ) ^ j)⁻¹) * S)) ^ 2)
          ≤ ∑' j : ℕ, ENNReal.ofReal (g j) :=
            ENNReal.tsum_le_tsum (fun j => ENNReal.ofReal_le_ofReal (hterm_le j))
      _ = ENNReal.ofReal (∑' j : ℕ, g j) := (ENNReal.ofReal_tsum_of_nonneg hg_nonneg hg_sum_le.1).symm
      _ ≤ ENNReal.ofReal 3 := ENNReal.ofReal_le_ofReal hg_sum_le.2
      _ = 3 := by norm_num

/-- Step A: `S_{2^j} f(z) - heatTorus N f (4^{-j}) z → 0` for a.e. `z ∈ UnitAddTorus (Fin N)`. -/
private lemma ae_tendsto_spherical_sub_heat (N : ℕ)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin N)))) :
    ∀ᵐ z ∂(volume : Measure (UnitAddTorus (Fin N))),
      Tendsto (fun j : ℕ =>
        OMA.S_arxiv_1912_03534.sphericalPartialSum N f ((2 : ℝ) ^ j) z -
          heatTorus N f (((4 : ℝ) ^ j)⁻¹) z) atTop (𝓝 0) := by
  have hf_int : Integrable (f : UnitAddTorus (Fin N) → ℂ) volume :=
    (Lp.memLp f).integrable one_le_two
  let t : ℕ → ℝ := fun j => ((4 : ℝ) ^ j)⁻¹
  have ht_pos : ∀ j, 0 < t j := fun j => by dsimp only [t]; positivity
  let S_Lp : ℕ → Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin N))) := fun j =>
    ∑ k ∈ OMA.S_arxiv_1912_03534.sphericalFrequencies N ((2 : ℝ) ^ j),
      mFourierCoeff (f : UnitAddTorus (Fin N) → ℂ) k • mFourierLp 2 k
  let H_Lp : ℕ → Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin N))) := fun j =>
    (memLp_heatTorus N (Lp.memLp f) (ht_pos j)).toLp (heatTorus N f (t j))
  let D : ℕ → Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin N))) := fun j => S_Lp j - H_Lp j
  have hD_ae : ∀ j : ℕ,
      (D j : UnitAddTorus (Fin N) → ℂ) =ᵐ[volume]
      fun z => OMA.S_arxiv_1912_03534.sphericalPartialSum N f ((2 : ℝ) ^ j) z -
        heatTorus N f (t j) z := by
    intro j
    have hS_ae : (S_Lp j : UnitAddTorus (Fin N) → ℂ) =ᵐ[volume]
        fun z => OMA.S_arxiv_1912_03534.sphericalPartialSum N f ((2 : ℝ) ^ j) z := by
      have h1 := lp_coeFn_finset_sum (OMA.S_arxiv_1912_03534.sphericalFrequencies N ((2 : ℝ) ^ j))
        (fun k => mFourierCoeff (f : UnitAddTorus (Fin N) → ℂ) k • mFourierLp 2 k)
      have h2 : ∀ k ∈ OMA.S_arxiv_1912_03534.sphericalFrequencies N ((2 : ℝ) ^ j),
          ((mFourierCoeff (f : UnitAddTorus (Fin N) → ℂ) k • mFourierLp 2 k :
            Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin N)))) : UnitAddTorus (Fin N) → ℂ) =ᵐ[volume]
          fun z => mFourierCoeff (f : UnitAddTorus (Fin N) → ℂ) k * mFourier k z := by
        intro k _
        filter_upwards [Lp.coeFn_smul (mFourierCoeff (f : UnitAddTorus (Fin N) → ℂ) k) (mFourierLp 2 k),
          coeFn_mFourierLp 2 k] with z hz1 hz2
        rw [hz1, Pi.smul_apply, hz2, smul_eq_mul]
      have h2all : ∀ᵐ z ∂(volume : Measure (UnitAddTorus (Fin N))),
          ∀ k ∈ OMA.S_arxiv_1912_03534.sphericalFrequencies N ((2 : ℝ) ^ j),
            ((mFourierCoeff (f : UnitAddTorus (Fin N) → ℂ) k • mFourierLp 2 k :
              Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin N)))) : UnitAddTorus (Fin N) → ℂ) z =
            mFourierCoeff (f : UnitAddTorus (Fin N) → ℂ) k * mFourier k z :=
        (ae_ball_iff (Finset.countable_toSet _)).mpr h2
      filter_upwards [h1, h2all] with z hz1 hz2
      rw [hz1]
      unfold OMA.S_arxiv_1912_03534.sphericalPartialSum
      exact Finset.sum_congr rfl (fun k hk => hz2 k hk)
    have hH_ae : (H_Lp j : UnitAddTorus (Fin N) → ℂ) =ᵐ[volume] heatTorus N f (t j) :=
      MemLp.coeFn_toLp _
    filter_upwards [Lp.coeFn_sub (S_Lp j) (H_Lp j), hS_ae, hH_ae] with z hz1 hz2 hz3
    dsimp only [D]
    rw [hz1, Pi.sub_apply, hz2, hz3]
  have hrepr : ∀ j (k : Fin N → ℤ),
      mFourierBasis.repr (D j) k =
      (((if k ∈ OMA.S_arxiv_1912_03534.sphericalFrequencies N ((2 : ℝ) ^ j) then (1 : ℝ) else 0) -
        Real.exp (-(t j) * ∑ i : Fin N, (k i : ℝ) ^ 2)) : ℝ) •
        mFourierCoeff (f : UnitAddTorus (Fin N) → ℂ) k := by
    intro j k
    have hS_repr : mFourierBasis.repr (S_Lp j) k =
        if k ∈ OMA.S_arxiv_1912_03534.sphericalFrequencies N ((2 : ℝ) ^ j)
        then mFourierCoeff (f : UnitAddTorus (Fin N) → ℂ) k else 0 := by
      simp only [S_Lp, map_sum, map_smul, lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply,
        Pi.smul_apply]
      have hdelta : ∀ m : Fin N → ℤ,
          mFourierBasis.repr (mFourierLp 2 m) k = if m = k then 1 else 0 := by
        intro m
        rw [← coe_mFourierBasis, HilbertBasis.repr_self]
        by_cases hmk : m = k
        · subst hmk; simp [lp.single_apply]
        · simp [lp.single_apply, hmk]
      simp_rw [hdelta, smul_eq_mul]
      have hsum_eq :
          ∑ m ∈ OMA.S_arxiv_1912_03534.sphericalFrequencies N ((2 : ℝ) ^ j),
            mFourierCoeff (f : UnitAddTorus (Fin N) → ℂ) m * (if m = k then (1 : ℂ) else 0) =
          ∑ m ∈ OMA.S_arxiv_1912_03534.sphericalFrequencies N ((2 : ℝ) ^ j),
            (if m = k then mFourierCoeff (f : UnitAddTorus (Fin N) → ℂ) m else 0) :=
        Finset.sum_congr rfl (fun m _ => by split_ifs <;> ring)
      rw [hsum_eq, Finset.sum_ite_eq']
    have hH_repr : mFourierBasis.repr (H_Lp j) k =
        (Real.exp (-(t j) * ∑ i : Fin N, (k i : ℝ) ^ 2) : ℂ) *
          mFourierCoeff (f : UnitAddTorus (Fin N) → ℂ) k := by
      rw [mFourierBasis_repr]
      have hae : (H_Lp j : UnitAddTorus (Fin N) → ℂ) =ᵐ[volume] heatTorus N f (t j) :=
        MemLp.coeFn_toLp _
      have hceq : mFourierCoeff (H_Lp j : UnitAddTorus (Fin N) → ℂ) k =
          mFourierCoeff (heatTorus N f (t j)) k := by
        unfold mFourierCoeff
        refine integral_congr_ae ?_
        filter_upwards [hae] with z hz
        rw [hz]
      rw [hceq, mFourierCoeff_heatTorus N hf_int (ht_pos j) k]
    simp only [D, map_sub, lp.coeFn_sub, Pi.sub_apply, hS_repr, hH_repr, Complex.real_smul]
    split_ifs <;> push_cast <;> ring
  have hL2_eq : ∀ j : ℕ,
      (∫⁻ z : UnitAddTorus (Fin N), ‖(D j : UnitAddTorus (Fin N) → ℂ) z‖ₑ ^ 2) =
      ∑' k : Fin N → ℤ, ENNReal.ofReal (‖mFourierBasis.repr (D j) k‖ ^ 2) := by
    intro j
    have hnorm_sq : ‖D j‖ ^ 2 = ∑' k : Fin N → ℤ, ‖mFourierBasis.repr (D j) k‖ ^ 2 := by
      have h1 : ‖D j‖ = ‖mFourierBasis.repr (D j)‖ := (mFourierBasis.repr.norm_map (D j)).symm
      rw [h1, lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (tsum_nonneg (fun _ => sq_nonneg _))]
      norm_num
    have hLp_lintegral :
        ENNReal.ofReal (‖D j‖ ^ 2) = ∫⁻ z : UnitAddTorus (Fin N), ‖(D j : UnitAddTorus (Fin N) → ℂ) z‖ₑ ^ 2 := by
      rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, one_div]
      have hlt : (∫⁻ z : UnitAddTorus (Fin N), ‖(D j : UnitAddTorus (Fin N) → ℂ) z‖ₑ ^ 2) ^ (2 : ℝ)⁻¹ ≠ ⊤ := by
        have hmem := (Lp.memLp (D j)).eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at hmem
        simpa [ENNReal.rpow_two] using hmem.ne
      rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hlt,
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [← hLp_lintegral, hnorm_sq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _)]
    have hmem2 := lp.memℓp (mFourierBasis.repr (D j))
    rw [_root_.memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)] at hmem2
    simpa using hmem2
  have htsum_fin :
      (∫⁻ z : UnitAddTorus (Fin N), ∑' j : ℕ, ‖(D j : UnitAddTorus (Fin N) → ℂ) z‖ₑ ^ 2) < ⊤ := by
    rw [lintegral_tsum (fun j => ((Lp.aestronglyMeasurable (D j)).enorm.pow_const 2))]
    simp_rw [hL2_eq]
    rw [ENNReal.tsum_comm]
    have hfactor : ∀ k : Fin N → ℤ,
        (∑' j : ℕ, ENNReal.ofReal (‖mFourierBasis.repr (D j) k‖ ^ 2)) ≤
        3 * ENNReal.ofReal (‖mFourierCoeff (f : UnitAddTorus (Fin N) → ℂ) k‖ ^ 2) := by
      intro k
      have hstep : ∀ j : ℕ,
          ENNReal.ofReal (‖mFourierBasis.repr (D j) k‖ ^ 2) =
          ENNReal.ofReal (((if k ∈ OMA.S_arxiv_1912_03534.sphericalFrequencies N ((2 : ℝ) ^ j)
            then (1 : ℝ) else 0) - Real.exp (-(t j) * ∑ i : Fin N, (k i : ℝ) ^ 2)) ^ 2) *
          ENNReal.ofReal (‖mFourierCoeff (f : UnitAddTorus (Fin N) → ℂ) k‖ ^ 2) := by
        intro j
        rw [hrepr j k, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          ENNReal.ofReal_mul (sq_nonneg _)]
      simp_rw [hstep, ENNReal.tsum_mul_right]
      exact mul_le_mul_of_nonneg_right (sum_multiplier_sq_le N k) bot_le
    have hsum_f : (∑' k : Fin N → ℤ, ENNReal.ofReal (‖mFourierCoeff (f : UnitAddTorus (Fin N) → ℂ) k‖ ^ 2)) < ⊤ := by
      have hmem2 := lp.memℓp (mFourierBasis.repr f)
      rw [_root_.memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)] at hmem2
      have hsumm : Summable (fun k : Fin N → ℤ => ‖mFourierCoeff (f : UnitAddTorus (Fin N) → ℂ) k‖ ^ 2) := by
        simpa [mFourierBasis_repr] using hmem2
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsumm]
      exact ENNReal.ofReal_lt_top
    calc
      ∑' k : Fin N → ℤ, ∑' j : ℕ, ENNReal.ofReal (‖mFourierBasis.repr (D j) k‖ ^ 2)
          ≤ ∑' k : Fin N → ℤ, 3 * ENNReal.ofReal (‖mFourierCoeff (f : UnitAddTorus (Fin N) → ℂ) k‖ ^ 2) :=
            ENNReal.tsum_le_tsum hfactor
      _ = 3 * ∑' k : Fin N → ℤ, ENNReal.ofReal (‖mFourierCoeff (f : UnitAddTorus (Fin N) → ℂ) k‖ ^ 2) :=
            ENNReal.tsum_mul_left
      _ < ⊤ := ENNReal.mul_lt_top (by norm_num) hsum_f
  have hae_fin : ∀ᵐ z ∂(volume : Measure (UnitAddTorus (Fin N))),
      (∑' j : ℕ, ‖(D j : UnitAddTorus (Fin N) → ℂ) z‖ₑ ^ 2) < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum (fun j => (Lp.aestronglyMeasurable (D j)).enorm.pow_const 2))
      htsum_fin.ne
  have hae_all : ∀ᵐ z ∂(volume : Measure (UnitAddTorus (Fin N))),
      ∀ j : ℕ, (D j : UnitAddTorus (Fin N) → ℂ) z =
        OMA.S_arxiv_1912_03534.sphericalPartialSum N f ((2 : ℝ) ^ j) z - heatTorus N f (t j) z :=
    ae_all_iff.mpr hD_ae
  filter_upwards [hae_fin, hae_all] with z hz_fin hz_eq
  have hsumm : Summable (fun j : ℕ => ‖(D j : UnitAddTorus (Fin N) → ℂ) z‖ ^ 2) := by
    have h1 : Summable (fun j : ℕ => ‖(D j : UnitAddTorus (Fin N) → ℂ) z‖₊ ^ 2) := by
      rw [← ENNReal.tsum_coe_ne_top_iff_summable]
      have hrew : ∀ j : ℕ, ((‖(D j : UnitAddTorus (Fin N) → ℂ) z‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) =
          ‖(D j : UnitAddTorus (Fin N) → ℂ) z‖ₑ ^ 2 := by
        intro j
        rw [ENNReal.coe_pow, enorm_eq_nnnorm]
      simp_rw [hrew]
      exact hz_fin.ne
    simpa [NNReal.coe_pow, coe_nnnorm] using NNReal.summable_coe.mpr h1
  have hsq_tend : Tendsto (fun j : ℕ => ‖(D j : UnitAddTorus (Fin N) → ℂ) z‖ ^ 2) atTop (𝓝 0) :=
    hsumm.tendsto_atTop_zero
  have hnorm_tend : Tendsto (fun j : ℕ => ‖(D j : UnitAddTorus (Fin N) → ℂ) z‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    simp only [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr (fun j => ?_)
    exact Real.sqrt_sq (norm_nonneg _)
  have hD_tend : Tendsto (fun j : ℕ => (D j : UnitAddTorus (Fin N) → ℂ) z) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tend
  exact hD_tend.congr hz_eq

end MultiplierBound

section LebesgueDiff

private lemma volume_closedBall_pi (N : ℕ) (x : Fin N → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (Fin N → ℝ)) (Metric.closedBall x r) = ENNReal.ofReal ((2 * r) ^ N) := by
  have hcb : Metric.closedBall x r = Set.univ.pi (fun i => Set.Icc (x i - r) (x i + r)) := by
    ext y
    simp only [Metric.mem_closedBall, dist_pi_le_iff hr, Set.mem_univ_pi, Set.mem_Icc,
      Real.dist_eq, abs_le]
    refine forall_congr' (fun i => ?_)
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hcb]
  change (Measure.pi (fun _ : Fin N => (volume : Measure ℝ)))
    (Set.univ.pi (fun i => Set.Icc (x i - r) (x i + r))) = _
  rw [Measure.pi_pi]
  simp only [Real.volume_Icc]
  have hsub : ∀ i : Fin N, x i + r - (x i - r) = 2 * r := fun _ => by ring
  simp_rw [hsub]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow (by linarith)]

private lemma locallyIntegrable_lift (N : ℕ) {f : UnitAddTorus (Fin N) → ℂ}
    (hf : Integrable f volume) :
    LocallyIntegrable (fun x : Fin N → ℝ => f (toTorus N x)) volume := by
  have hmeas : AEStronglyMeasurable (fun x : Fin N → ℝ => f (toTorus N x)) volume := by
    have hcube : ∀ m : Fin N → ℤ,
        AEStronglyMeasurable (fun x : Fin N → ℝ => f (toTorus N x))
          (volume.restrict {x : Fin N → ℝ | ∀ i, x i ∈ Set.Ioc (m i : ℝ) ((m i : ℝ) + 1)}) := by
      intro m
      let a : Fin N → ℝ := fun i => (m i : ℝ)
      have hmp := (UnitAddTorus.measurePreserving_equivPiIoc a).symm
      have h1 : AEStronglyMeasurable
          (fun y : {x : Fin N → ℝ // ∀ i, x i ∈ Set.Ioc (a i) (a i + 1)} => f (toTorus N y.1))
          (volume.comap Subtype.val) := by
        change AEStronglyMeasurable (f ∘ (UnitAddTorus.measurableEquivPiIoc a).symm) _
        exact hf.aestronglyMeasurable.comp_measurePreserving hmp
      have hset : MeasurableSet {x : Fin N → ℝ | ∀ i, x i ∈ Set.Ioc (a i) (a i + 1)} :=
        MeasurableSet.univ_pi' (fun i => measurableSet_Ioc)
      have hmap : Measure.map Subtype.val (volume.comap Subtype.val) =
          volume.restrict {x : Fin N → ℝ | ∀ i, x i ∈ Set.Ioc (a i) (a i + 1)} :=
        map_comap_subtype_coe hset volume
      rw [← hmap]
      exact (MeasurableEmbedding.subtype_coe hset).aestronglyMeasurable_map_iff.mpr h1
    have huniv : (Set.univ : Set (Fin N → ℝ)) =
        ⋃ m : Fin N → ℤ, {x : Fin N → ℝ | ∀ i, x i ∈ Set.Ioc (m i : ℝ) ((m i : ℝ) + 1)} := by
      ext x
      simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_Ioc, true_iff]
      refine ⟨fun i => ⌈x i⌉ - 1, fun i => ?_⟩
      have h1 : x i ≤ (⌈x i⌉ : ℝ) := Int.le_ceil (x i)
      have h2 : (⌈x i⌉ : ℝ) - 1 < x i := by linarith [Int.ceil_lt_add_one (x i)]
      push_cast
      exact ⟨h2, by linarith⟩
    rw [← Measure.restrict_univ (μ := (volume : Measure (Fin N → ℝ))), huniv]
    exact aestronglyMeasurable_iUnion_iff.mpr hcube
  have hball_int : ∀ R : ℝ,
      IntegrableOn (fun x : Fin N → ℝ => f (toTorus N x)) (Metric.closedBall 0 R) volume := by
    intro R
    refine ⟨hmeas.restrict, ?_⟩
    let M : ℤ := ⌈max R 0⌉ + 1
    let box : Finset (Fin N → ℤ) := Fintype.piFinset (fun _ : Fin N => Finset.Icc (-M) M)
    have hcov : Metric.closedBall (0 : Fin N → ℝ) R ⊆
        ⋃ m ∈ box, {x : Fin N → ℝ | ∀ i, x i ∈ Set.Ioc (m i : ℝ) ((m i : ℝ) + 1)} := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      refine Set.mem_iUnion₂.mpr ⟨fun i => ⌈x i⌉ - 1, ?_, fun i => ?_⟩
      · rw [Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_Icc]
        have hi_le : |x i| ≤ R := (norm_le_pi_norm x i).trans hx
        have h1 : x i ≤ R := (le_abs_self _).trans hi_le
        have h2 : -R ≤ x i := (abs_le.mp hi_le).1
        have hM : R ≤ (⌈max R 0⌉ : ℝ) := (le_max_left R 0).trans (Int.le_ceil _)
        have hceil_le : ⌈x i⌉ ≤ ⌈max R 0⌉ := Int.ceil_mono (h1.trans (le_max_left R 0))
        have hceil_ge : -⌈max R 0⌉ ≤ ⌈x i⌉ := by
          have : -(⌈max R 0⌉ : ℝ) ≤ (⌈x i⌉ : ℝ) := by linarith [Int.le_ceil (x i)]
          exact_mod_cast this
        omega
      · have h1 : x i ≤ (⌈x i⌉ : ℝ) := Int.le_ceil (x i)
        have h2 : (⌈x i⌉ : ℝ) - 1 < x i := by linarith [Int.ceil_lt_add_one (x i)]
        push_cast
        exact ⟨h2, by linarith⟩
    have hcube_lint : ∀ m : Fin N → ℤ,
        ∫⁻ x in {x : Fin N → ℝ | ∀ i, x i ∈ Set.Ioc (m i : ℝ) ((m i : ℝ) + 1)},
          ‖f (toTorus N x)‖ₑ = ∫⁻ z : UnitAddTorus (Fin N), ‖f z‖ₑ := by
      intro m
      exact (UnitAddTorus.lintegral_preimage (fun z => ‖f z‖ₑ) (fun i => (m i : ℝ))).symm
    rw [HasFiniteIntegral]
    calc
      ∫⁻ x in Metric.closedBall 0 R, ‖f (toTorus N x)‖ₑ
          ≤ ∫⁻ x in ⋃ m ∈ box, {x : Fin N → ℝ | ∀ i, x i ∈ Set.Ioc (m i : ℝ) ((m i : ℝ) + 1)},
              ‖f (toTorus N x)‖ₑ := lintegral_mono_set hcov
      _ ≤ ∑ m ∈ box, ∫⁻ x in {x : Fin N → ℝ | ∀ i, x i ∈ Set.Ioc (m i : ℝ) ((m i : ℝ) + 1)},
              ‖f (toTorus N x)‖ₑ := lintegral_biUnion_finset_le' _ _ _
      _ = ∑ _m ∈ box, ∫⁻ z : UnitAddTorus (Fin N), ‖f z‖ₑ :=
            Finset.sum_congr rfl (fun m _ => hcube_lint m)
      _ = (box.card : ℝ≥0∞) * ∫⁻ z : UnitAddTorus (Fin N), ‖f z‖ₑ := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.natCast_ne_top _).lt_top hf.hasFiniteIntegral
  refine locallyIntegrable_iff.mpr (fun K hK => ?_)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Fin N → ℝ)
  exact (hball_int R).mono_set hR

/-- Step B: `heatTorus N f (4^{-j}) z → f z` for a.e. `z ∈ UnitAddTorus (Fin N)`. -/
private lemma ae_tendsto_heatTorus (N : ℕ)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin N)))) :
    ∀ᵐ z ∂(volume : Measure (UnitAddTorus (Fin N))),
      Tendsto (fun j : ℕ => heatTorus N f (((4 : ℝ) ^ j)⁻¹) z) atTop (𝓝 (f z)) := by
  have hf_int : Integrable (f : UnitAddTorus (Fin N) → ℂ) volume :=
    (Lp.memLp f).integrable one_le_two
  let F : (Fin N → ℝ) → ℂ := fun x => f (toTorus N x)
  have hF_loc : LocallyIntegrable F volume := locallyIntegrable_lift N hf_int
  have hae_leb' : ∀ᵐ x ∂(volume : Measure (Fin N → ℝ)),
      Tendsto (fun r : ℝ => ⨍ u in Metric.closedBall x r, ‖F u - F x‖) (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hF_loc 1] with x hx
    exact hx (fun _ => x) id tendsto_id (eventually_nhdsWithin_of_forall (fun r hr => by
      simp only [Metric.mem_closedBall, dist_self, one_mul]
      exact le_of_lt hr))
  have hae_int_all : ∀ᵐ z ∂(volume : Measure (UnitAddTorus (Fin N))),
      ∀ j : ℕ, Integrable (fun y => (gaussND N (((4 : ℝ) ^ j)⁻¹) y : ℂ) * f (z - toTorus N y)) volume :=
    ae_all_iff.mpr (fun j => (integrable_shift_mul N hf_int (by positivity)).prod_right_ae)
  have hae_leb_torus : ∀ᵐ z ∂(volume : Measure (UnitAddTorus (Fin N))),
      let x := (UnitAddTorus.measurableEquivPiIoc (0 : Fin N → ℝ) z).1
      Tendsto (fun r : ℝ => ⨍ u in Metric.closedBall x r, ‖F u - F x‖) (𝓝[>] 0) (𝓝 0) := by
    let a : Fin N → ℝ := 0
    have hmp := UnitAddTorus.measurePreserving_equivPiIoc a
    have hset : MeasurableSet {x : Fin N → ℝ | ∀ i, x i ∈ Set.Ioc (a i) (a i + 1)} :=
      MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc)
    have hrest : ∀ᵐ x ∂(volume.restrict {x : Fin N → ℝ | ∀ i, x i ∈ Set.Ioc (a i) (a i + 1)}),
        Tendsto (fun r : ℝ => ⨍ u in Metric.closedBall x r, ‖F u - F x‖) (𝓝[>] 0) (𝓝 0) :=
      ae_restrict_of_ae hae_leb'
    have hcomap : ∀ᵐ y : {x : Fin N → ℝ // ∀ i, x i ∈ Set.Ioc (a i) (a i + 1)} ∂(volume.comap Subtype.val),
        Tendsto (fun r : ℝ => ⨍ u in Metric.closedBall y.1 r, ‖F u - F y.1‖) (𝓝[>] 0) (𝓝 0) := by
      have hmap : Measure.map Subtype.val (volume.comap Subtype.val) =
          volume.restrict {x : Fin N → ℝ | ∀ i, x i ∈ Set.Ioc (a i) (a i + 1)} :=
        map_comap_subtype_coe hset volume
      rw [← hmap] at hrest
      exact ae_of_ae_map measurable_subtype_coe.aemeasurable hrest
    exact hmp.quasiMeasurePreserving.ae hcomap
  filter_upwards [hae_leb_torus, hae_int_all] with z hz_leb hz_int
  let x : Fin N → ℝ := (UnitAddTorus.measurableEquivPiIoc (0 : Fin N → ℝ) z).1
  have hxz : toTorus N x = z :=
    (UnitAddTorus.measurableEquivPiIoc (0 : Fin N → ℝ)).symm_apply_apply z
  have hF_sub : ∀ y : Fin N → ℝ, f (z - toTorus N y) = F (x - y) := by
    intro y
    rw [← hxz]
    simp only [F]
    congr 1
  have hFx : F x = f z := by simp only [F, hxz]
  -- Helper: `y ↦ ‖F (x - y) - F x‖` is integrable on every closed ball `closedBall 0 r`.
  have hint_sub_ball : ∀ r : ℝ,
      IntegrableOn (fun y : Fin N → ℝ => ‖F (x - y) - F x‖) (Metric.closedBall 0 r) volume := by
    intro r
    have hcomp_on : IntegrableOn (fun y : Fin N → ℝ => F (x - y)) (Metric.closedBall 0 r) volume := by
      have hmp : MeasurePreserving (fun y : Fin N → ℝ => x - y) volume volume :=
        Measure.measurePreserving_sub_left volume x
      have himg : (fun y : Fin N → ℝ => x - y) ⁻¹' Metric.closedBall x r = Metric.closedBall 0 r := by
        ext y
        simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left,
          norm_neg, sub_zero]
      rw [← himg]
      exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.subLeft x).measurableEmbedding).mpr
        (hF_loc.integrableOn_isCompact (isCompact_closedBall x r))
    have hconst_on : IntegrableOn (fun _ : Fin N → ℝ => F x) (Metric.closedBall 0 r) volume :=
      integrableOn_const (hs := (isCompact_closedBall (0 : Fin N → ℝ) r).measure_lt_top.ne)
    exact (hcomp_on.sub hconst_on).norm
  let A : ℝ → ℝ := fun r => ⨍ u in Metric.closedBall x r, ‖F u - F x‖
  have hA_nonneg : ∀ r, 0 ≤ A r := fun r => by
    simp only [A, setAverage_eq]
    exact smul_nonneg (by positivity) (integral_nonneg (fun _ => norm_nonneg _))
  have hA_tend : Tendsto A (𝓝[>] 0) (𝓝 0) := hz_leb
  have hball_eq : ∀ r : ℝ, 0 < r →
      ∫ y in Metric.closedBall (0 : Fin N → ℝ) r, ‖F (x - y) - F x‖ = (2 * r) ^ N * A r := by
    intro r hr
    have hvol : (volume : Measure (Fin N → ℝ)).real (Metric.closedBall x r) = (2 * r) ^ N := by
      rw [Measure.real, volume_closedBall_pi N x hr.le, ENNReal.toReal_ofReal (by positivity)]
    have hmap : ∫ y in Metric.closedBall (0 : Fin N → ℝ) r, ‖F (x - y) - F x‖ =
        ∫ u in Metric.closedBall x r, ‖F u - F x‖ := by
      have hmp : MeasurePreserving (fun y : Fin N → ℝ => x - y) volume volume :=
        Measure.measurePreserving_sub_left volume x
      have himg : (fun y : Fin N → ℝ => x - y) ⁻¹' Metric.closedBall x r = Metric.closedBall 0 r := by
        ext y
        simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left,
          norm_neg, sub_zero]
      rw [← himg]
      exact hmp.setIntegral_preimage_emb (MeasurableEquiv.subLeft x).measurableEmbedding
        (fun u => ‖F u - F x‖) (Metric.closedBall x r)
    rw [hmap]
    simp only [A, setAverage_eq, smul_eq_mul, hvol]
    have hpos : (2 * r) ^ N ≠ 0 := by positivity
    field_simp
  -- Uniform bound `∃ M ≥ 0, ∀ r > 0, A r ≤ M`.
  have hA_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 < r → A r ≤ M := by
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hA_tend 1 zero_lt_one
    let δ₀ : ℝ := min δ 1
    have hδ₀_pos : 0 < δ₀ := lt_min hδ_pos zero_lt_one
    let I1 : ℝ := (∫ z' : UnitAddTorus (Fin N), ‖(f : UnitAddTorus (Fin N) → ℂ) z'‖) + ‖F x‖
    have hI1_nonneg : 0 ≤ I1 := add_nonneg (integral_nonneg (fun _ => norm_nonneg _)) (norm_nonneg _)
    let C : ℝ := ((1 + 3 / δ₀) ^ N) * I1
    refine ⟨max 1 C, le_trans zero_le_one (le_max_left _ _), fun r hr => ?_⟩
    by_cases hr_lt : r < δ₀
    · refine le_trans ?_ (le_max_left 1 C)
      have h1 : dist r 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hr]
        exact hr_lt.trans_le (min_le_left _ _)
      have h2 := hδ hr h1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hA_nonneg r)] at h2
      exact h2.le
    · refine le_trans ?_ (le_max_right 1 C)
      have hr_ge : δ₀ ≤ r := not_lt.mp hr_lt
      let K : ℤ := (⌈r⌉₊ : ℤ) + 1
      let box : Finset (Fin N → ℤ) := Fintype.piFinset (fun _ : Fin N => Finset.Icc (-K) K)
      have hcov : Metric.closedBall (0 : Fin N → ℝ) r ⊆
          ⋃ m ∈ box, {y : Fin N → ℝ | ∀ i, y i ∈ Set.Ioc (m i : ℝ) ((m i : ℝ) + 1)} := by
        intro y hy
        rw [Metric.mem_closedBall, dist_zero_right] at hy
        refine Set.mem_iUnion₂.mpr ⟨fun i => ⌈y i⌉ - 1, ?_, fun i => ?_⟩
        · rw [Fintype.mem_piFinset]
          intro i
          rw [Finset.mem_Icc]
          have hi : |y i| ≤ r := (norm_le_pi_norm y i).trans hy
          have h1 : y i ≤ (⌈r⌉₊ : ℝ) := ((le_abs_self _).trans hi).trans (Nat.le_ceil r)
          have h2 : -(⌈r⌉₊ : ℝ) ≤ y i := by linarith [(abs_le.mp hi).1, Nat.le_ceil r]
          have hc1 : ⌈y i⌉ ≤ (⌈r⌉₊ : ℤ) := Int.ceil_le.mpr (by exact_mod_cast h1)
          have hc2 : -(⌈r⌉₊ : ℤ) ≤ ⌈y i⌉ := by
            have : -((⌈r⌉₊ : ℤ) : ℝ) ≤ (⌈y i⌉ : ℝ) := by exact_mod_cast h2.trans (Int.le_ceil (y i))
            exact_mod_cast this
          omega
        · have h1 : y i ≤ (⌈y i⌉ : ℝ) := Int.le_ceil (y i)
          have h2 : (⌈y i⌉ : ℝ) - 1 < y i := by linarith [Int.ceil_lt_add_one (y i)]
          push_cast
          exact ⟨h2, by linarith⟩
      have hcube_bound : ∀ m : Fin N → ℤ,
          ∫⁻ y in {y : Fin N → ℝ | ∀ i, y i ∈ Set.Ioc (m i : ℝ) ((m i : ℝ) + 1)},
            ‖F (x - y) - F x‖ₑ ≤ ENNReal.ofReal I1 := by
        intro m
        have htri : ∀ y : Fin N → ℝ, ‖F (x - y) - F x‖ₑ ≤ ‖F (x - y)‖ₑ + ‖F x‖ₑ :=
          fun y => enorm_sub_le
        calc
          ∫⁻ y in {y : Fin N → ℝ | ∀ i, y i ∈ Set.Ioc (m i : ℝ) ((m i : ℝ) + 1)}, ‖F (x - y) - F x‖ₑ
              ≤ ∫⁻ y in {y : Fin N → ℝ | ∀ i, y i ∈ Set.Ioc (m i : ℝ) ((m i : ℝ) + 1)},
                  (‖F (x - y)‖ₑ + ‖F x‖ₑ) := lintegral_mono htri
          _ = (∫⁻ y in {y : Fin N → ℝ | ∀ i, y i ∈ Set.Ioc (m i : ℝ) ((m i : ℝ) + 1)}, ‖F (x - y)‖ₑ) +
              (∫⁻ y in {y : Fin N → ℝ | ∀ i, y i ∈ Set.Ioc (m i : ℝ) ((m i : ℝ) + 1)}, ‖F x‖ₑ) := by
                rw [lintegral_add_right _ measurable_const]
          _ ≤ (∫⁻ z' : UnitAddTorus (Fin N), ‖(f : UnitAddTorus (Fin N) → ℂ) z'‖ₑ) + ‖F x‖ₑ := by
                refine add_le_add ?_ (le_of_eq ?_)
                · let a : Fin N → ℝ := fun i => x i - (m i : ℝ) - 1
                  have hmp2 : MeasurePreserving (fun y : Fin N → ℝ => x - y) volume volume :=
                    Measure.measurePreserving_sub_left volume x
                  have himg2 : (fun y : Fin N → ℝ => x - y) ⁻¹'
                      {u : Fin N → ℝ | ∀ i, u i ∈ Set.Ico (a i) (a i + 1)} =
                      {y : Fin N → ℝ | ∀ i, y i ∈ Set.Ioc (m i : ℝ) ((m i : ℝ) + 1)} := by
                    ext y
                    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_Ioc,
                      Pi.sub_apply, a]
                    refine forall_congr' (fun i => ?_)
                    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
                  rw [← himg2, hmp2.setLIntegral_comp_preimage_emb
                    (MeasurableEquiv.subLeft x).measurableEmbedding (fun u => ‖F u‖ₑ)
                    {u : Fin N → ℝ | ∀ i, u i ∈ Set.Ico (a i) (a i + 1)}]
                  have hsub_cov : {u : Fin N → ℝ | ∀ i, u i ∈ Set.Ico (a i) (a i + 1)} ⊆
                      {u : Fin N → ℝ | ∀ i, u i ∈ Set.Ioc (a i) (a i + 1)} ∪
                        ⋃ i ∈ (Finset.univ : Finset (Fin N)),
                          Set.univ.pi (fun j => if j = i then {a i} else Set.Icc (a j) (a j + 1)) := by
                    intro u hu
                    by_cases hgt : ∀ i, a i < u i
                    · exact Or.inl (fun i => ⟨hgt i, (hu i).2.le⟩)
                    · push Not at hgt
                      obtain ⟨i, hi⟩ := hgt
                      refine Or.inr (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, fun j _ => ?_⟩)
                      by_cases hji : j = i
                      · subst hji; simp only [ite_true, Set.mem_singleton_iff]
                        exact le_antisymm hi (hu j).1
                      · simp only [if_neg hji, Set.mem_Icc]
                        exact ⟨(hu j).1, (hu j).2.le⟩
                  have hface_zero : ∀ i : Fin N,
                      ∫⁻ u in Set.univ.pi (fun j => if j = i then {a i} else Set.Icc (a j) (a j + 1)),
                        ‖F u‖ₑ = 0 := by
                    intro i
                    refine setLIntegral_measure_zero _ _ ?_
                    change (Measure.pi fun _ : Fin N => (volume : Measure ℝ)) _ = 0
                    rw [Measure.pi_pi]
                    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
                  calc
                    ∫⁻ u in {u : Fin N → ℝ | ∀ i, u i ∈ Set.Ico (a i) (a i + 1)}, ‖F u‖ₑ
                        ≤ ∫⁻ u in {u : Fin N → ℝ | ∀ i, u i ∈ Set.Ioc (a i) (a i + 1)} ∪
                            ⋃ i ∈ (Finset.univ : Finset (Fin N)),
                              Set.univ.pi (fun j => if j = i then {a i} else Set.Icc (a j) (a j + 1)),
                            ‖F u‖ₑ := lintegral_mono_set hsub_cov
                    _ ≤ (∫⁻ u in {u : Fin N → ℝ | ∀ i, u i ∈ Set.Ioc (a i) (a i + 1)}, ‖F u‖ₑ) +
                          ∫⁻ u in ⋃ i ∈ (Finset.univ : Finset (Fin N)),
                              Set.univ.pi (fun j => if j = i then {a i} else Set.Icc (a j) (a j + 1)),
                            ‖F u‖ₑ := lintegral_union_le _ _ _
                    _ ≤ (∫⁻ u in {u : Fin N → ℝ | ∀ i, u i ∈ Set.Ioc (a i) (a i + 1)}, ‖F u‖ₑ) +
                          ∑ i ∈ (Finset.univ : Finset (Fin N)),
                            ∫⁻ u in Set.univ.pi (fun j => if j = i then {a i} else Set.Icc (a j) (a j + 1)),
                              ‖F u‖ₑ := add_le_add (le_refl _) (lintegral_biUnion_finset_le' _ _ _)
                    _ = ∫⁻ z' : UnitAddTorus (Fin N), ‖(f : UnitAddTorus (Fin N) → ℂ) z'‖ₑ := by
                          simp_rw [hface_zero, Finset.sum_const_zero, add_zero]
                          exact (UnitAddTorus.lintegral_preimage (fun z' => ‖(f : UnitAddTorus (Fin N) → ℂ) z'‖ₑ) a).symm
                · rw [setLIntegral_const]
                  have hvol1 : (volume : Measure (Fin N → ℝ))
                      {y : Fin N → ℝ | ∀ i, y i ∈ Set.Ioc (m i : ℝ) ((m i : ℝ) + 1)} = 1 := by
                    have hpi : {y : Fin N → ℝ | ∀ i, y i ∈ Set.Ioc (m i : ℝ) ((m i : ℝ) + 1)} =
                        Set.univ.pi (fun i => Set.Ioc (m i : ℝ) ((m i : ℝ) + 1)) := by
                      ext y; simp
                    rw [hpi]
                    change (Measure.pi fun _ : Fin N => (volume : Measure ℝ)) _ = 1
                    rw [Measure.pi_pi]
                    simp [Real.volume_Ioc]
                  rw [hvol1, mul_one]
          _ = ENNReal.ofReal I1 := by
                rw [ENNReal.ofReal_add (integral_nonneg (fun _ => norm_nonneg _)) (norm_nonneg _),
                  ofReal_integral_eq_lintegral_ofReal hf_int.norm (ae_of_all _ (fun _ => norm_nonneg _))]
                simp
      have hbox_card : (box.card : ℝ) ≤ (2 * r * (1 + 3 / δ₀)) ^ N := by
        have hcard : box.card = (2 * ⌈r⌉₊ + 3) ^ N := by
          simp only [box, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
          congr 1
          have : K + 1 - -K = (2 * ⌈r⌉₊ + 3 : ℕ) := by simp only [K]; omega
          rw [this, Int.toNat_natCast]
        rw [hcard, Nat.cast_pow]
        refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ N
        have hceil : (⌈r⌉₊ : ℝ) < r + 1 := Nat.ceil_lt_add_one hr.le
        have hdiv : 6 ≤ 6 / δ₀ * r := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hδ₀_pos]
          linarith
        have hcast : ((2 * ⌈r⌉₊ + 3 : ℕ) : ℝ) = 2 * (⌈r⌉₊ : ℝ) + 3 := by push_cast; ring
        have hrhs : 2 * r * (1 + 3 / δ₀) = 2 * r + 6 / δ₀ * r := by ring
        rw [hcast, hrhs]
        linarith
      have hint_ball_le : ∫⁻ y in Metric.closedBall (0 : Fin N → ℝ) r, ‖F (x - y) - F x‖ₑ ≤
          ENNReal.ofReal ((2 * r) ^ N * C) := by
        calc
          ∫⁻ y in Metric.closedBall (0 : Fin N → ℝ) r, ‖F (x - y) - F x‖ₑ
              ≤ ∫⁻ y in ⋃ m ∈ box, {y : Fin N → ℝ | ∀ i, y i ∈ Set.Ioc (m i : ℝ) ((m i : ℝ) + 1)},
                  ‖F (x - y) - F x‖ₑ := lintegral_mono_set hcov
          _ ≤ ∑ m ∈ box, ∫⁻ y in {y : Fin N → ℝ | ∀ i, y i ∈ Set.Ioc (m i : ℝ) ((m i : ℝ) + 1)},
                  ‖F (x - y) - F x‖ₑ := lintegral_biUnion_finset_le' _ _ _
          _ ≤ ∑ _m ∈ box, ENNReal.ofReal I1 := Finset.sum_le_sum (fun m _ => hcube_bound m)
          _ = ENNReal.ofReal ((box.card : ℝ) * I1) := by
                rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
                  ENNReal.ofReal_natCast]
          _ ≤ ENNReal.ofReal ((2 * r) ^ N * C) := by
                apply ENNReal.ofReal_le_ofReal
                have hmul_eq : (2 * r) ^ N * C = (2 * r * (1 + 3 / δ₀)) ^ N * I1 := by
                  simp only [C]; rw [← mul_assoc, ← mul_pow]
                rw [hmul_eq]
                exact mul_le_mul_of_nonneg_right hbox_card hI1_nonneg
      have hreal_le : (2 * r) ^ N * A r ≤ (2 * r) ^ N * C := by
        rw [← hball_eq r hr]
        have h1 : ENNReal.ofReal (∫ y in Metric.closedBall (0 : Fin N → ℝ) r, ‖F (x - y) - F x‖) ≤
            ENNReal.ofReal ((2 * r) ^ N * C) := by
          rw [ofReal_integral_eq_lintegral_ofReal (hint_sub_ball r) (ae_of_all _ (fun _ => norm_nonneg _))]
          simpa only [ofReal_norm] using hint_ball_le
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
      exact le_of_mul_le_mul_left hreal_le (by positivity : (0 : ℝ) < (2 * r) ^ N)
  -- Dyadic-annuli Gaussian bound at `σ j = (2 ^ j)⁻¹`, `t j = (4 ^ j)⁻¹ = (σ j) ^ 2`.
  obtain ⟨M, hM_nonneg, hM_bound⟩ := hA_bdd
  -- Helper: summability of the dominating tail `k ↦ (2^{k+1})^N * exp(-π^2 * 4^k) * M`.
  have hdom_summ : Summable (fun k : ℕ =>
      (2 ^ (k + 1) : ℝ) ^ N * Real.exp (-Real.pi ^ 2 * (4 : ℝ) ^ k) * M) := by
    have hdom_le : ∀ k : ℕ,
        (2 ^ (k + 1) : ℝ) ^ N * Real.exp (-Real.pi ^ 2 * (4 : ℝ) ^ k) * M ≤
        ((2 : ℝ) ^ N * M * (Nat.factorial (N + 1) : ℝ)) * ((1 : ℝ) / 2) ^ k := by
      intro k
      have hfact : ((Real.pi ^ 2 * (4 : ℝ) ^ k) ^ (N + 1) / (Nat.factorial (N + 1) : ℝ)) ≤
          Real.exp (Real.pi ^ 2 * (4 : ℝ) ^ k) :=
        Real.pow_div_factorial_le_exp (Real.pi ^ 2 * (4 : ℝ) ^ k) (by positivity) (N + 1)
      have hexp_le : Real.exp (-Real.pi ^ 2 * (4 : ℝ) ^ k) ≤
          (Nat.factorial (N + 1) : ℝ) / (Real.pi ^ 2 * (4 : ℝ) ^ k) ^ (N + 1) := by
        have hneg : -Real.pi ^ 2 * (4 : ℝ) ^ k = -(Real.pi ^ 2 * (4 : ℝ) ^ k) := by ring
        rw [hneg, Real.exp_neg]
        have hinv := inv_anti₀ (by positivity : 0 < (Real.pi ^ 2 * (4 : ℝ) ^ k) ^ (N + 1) /
          (Nat.factorial (N + 1) : ℝ)) hfact
        simpa [inv_div] using hinv
      have hpi2 : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      have hden : (4 : ℝ) ^ (k * (N + 1)) ≤ (Real.pi ^ 2 * (4 : ℝ) ^ k) ^ (N + 1) := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by nlinarith [show (0 : ℝ) ≤ (4 : ℝ) ^ k by positivity]) (N + 1)
      have hexp_le2 : Real.exp (-Real.pi ^ 2 * (4 : ℝ) ^ k) ≤
          (Nat.factorial (N + 1) : ℝ) / (4 : ℝ) ^ (k * (N + 1)) :=
        hexp_le.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden)
      have hpow_rat : (2 ^ (k + 1) : ℝ) ^ N / (4 : ℝ) ^ (k * (N + 1)) ≤
          (2 : ℝ) ^ N * ((1 : ℝ) / 2) ^ k := by
        have h4 : (4 : ℝ) ^ (k * (N + 1)) = (2 : ℝ) ^ (k * N) * (2 : ℝ) ^ (k * N) * (4 : ℝ) ^ k := by
          have h1 : (4 : ℝ) ^ (k * (N + 1)) = (4 : ℝ) ^ (k * N) * (4 : ℝ) ^ k := by
            rw [mul_add, mul_one, pow_add]
          have h2 : (4 : ℝ) ^ (k * N) = (2 : ℝ) ^ (k * N) * (2 : ℝ) ^ (k * N) := by
            rw [← mul_pow]; norm_num
          rw [h1, h2]
        have h2k1 : (2 ^ (k + 1) : ℝ) ^ N = (2 : ℝ) ^ N * (2 : ℝ) ^ (k * N) := by
          rw [pow_succ, mul_pow, ← pow_mul]; ring
        rw [h2k1, h4, one_div, inv_pow, div_le_iff₀ (by positivity)]
        have h2k_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (k * N) := one_le_pow₀ (by norm_num)
        have h4k_ge : (2 : ℝ) ^ k ≤ (4 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
        have hcancel : ((2 : ℝ) ^ k)⁻¹ * (4 : ℝ) ^ k ≥ 1 := by
          rw [ge_iff_le, inv_mul_eq_div, one_le_div (by positivity)]; exact h4k_ge
        have hpos1 : (0 : ℝ) ≤ (2 : ℝ) ^ N * (2 : ℝ) ^ (k * N) := by positivity
        calc
          (2 : ℝ) ^ N * (2 : ℝ) ^ (k * N)
              ≤ ((2 : ℝ) ^ N * (2 : ℝ) ^ (k * N)) * ((2 : ℝ) ^ (k * N) * (((2 : ℝ) ^ k)⁻¹ * (4 : ℝ) ^ k)) := by
                have hge1 : 1 ≤ (2 : ℝ) ^ (k * N) * (((2 : ℝ) ^ k)⁻¹ * (4 : ℝ) ^ k) :=
                  one_le_mul_of_one_le_of_one_le h2k_ge hcancel
                nlinarith
          _ = (2 : ℝ) ^ N * ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ (k * N) * (2 : ℝ) ^ (k * N) * (4 : ℝ) ^ k) := by ring
      calc
        (2 ^ (k + 1) : ℝ) ^ N * Real.exp (-Real.pi ^ 2 * (4 : ℝ) ^ k) * M
            ≤ (2 ^ (k + 1) : ℝ) ^ N * ((Nat.factorial (N + 1) : ℝ) / (4 : ℝ) ^ (k * (N + 1))) * M := by gcongr
        _ = ((2 ^ (k + 1) : ℝ) ^ N / (4 : ℝ) ^ (k * (N + 1))) * (M * (Nat.factorial (N + 1) : ℝ)) := by ring
        _ ≤ ((2 : ℝ) ^ N * ((1 : ℝ) / 2) ^ k) * (M * (Nat.factorial (N + 1) : ℝ)) :=
              mul_le_mul_of_nonneg_right hpow_rat (by positivity)
        _ = ((2 : ℝ) ^ N * M * (Nat.factorial (N + 1) : ℝ)) * ((1 : ℝ) / 2) ^ k := by ring
    exact Summable.of_nonneg_of_le (fun k => by positivity) hdom_le
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
  have hdyadic_bound : ∀ j : ℕ,
      ‖heatTorus N f (((4 : ℝ) ^ j)⁻¹) z - f z‖ ≤
        (2 * Real.sqrt Real.pi) ^ N *
          (A (((2 : ℝ) ^ j)⁻¹) +
            ∑' k : ℕ, (2 ^ (k + 1) : ℝ) ^ N * Real.exp (-Real.pi ^ 2 * (4 : ℝ) ^ k) *
              A ((2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ j)⁻¹)) := by
    intro j
    let σ : ℝ := ((2 : ℝ) ^ j)⁻¹
    have hσ_pos : 0 < σ := by dsimp only [σ]; positivity
    let t : ℝ := ((4 : ℝ) ^ j)⁻¹
    have ht_eq : t = σ ^ 2 := by
      simp only [t, σ, inv_pow]
      congr 1
      rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
    have ht_pos : 0 < t := by rw [ht_eq]; positivity
    have hsqrt_eq : Real.sqrt (Real.pi / t) = Real.sqrt Real.pi / σ := by
      rw [ht_eq, Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq hσ_pos.le]
    have hdiff_eq : heatTorus N f t z - f z =
        ∫ y : Fin N → ℝ, (gaussND N t y : ℂ) * (F (x - y) - F x) := by
      have h1 : f z = ∫ y : Fin N → ℝ, (gaussND N t y : ℂ) * F x := by
        rw [integral_mul_const]
        have hofR : (∫ a : Fin N → ℝ, (gaussND N t a : ℂ)) = ((∫ a : Fin N → ℝ, gaussND N t a : ℝ) : ℂ) :=
          integral_ofReal
        rw [hofR, integral_gaussND N ht_pos, Complex.ofReal_one, one_mul, hFx]
      have h_int_const : Integrable (fun y : Fin N → ℝ => (gaussND N t y : ℂ) * F x) volume :=
        ((integrable_gaussND N ht_pos).ofReal).mul_const (F x)
      have h_int_shift : Integrable (fun y : Fin N → ℝ => (gaussND N t y : ℂ) * F (x - y)) volume := by
        simpa only [hF_sub] using hz_int j
      unfold heatTorus
      simp_rw [hF_sub]
      conv_lhs => rw [h1]
      rw [← integral_sub h_int_shift h_int_const]
      refine integral_congr_ae (ae_of_all _ (fun y => by dsimp only; rw [mul_sub]))
    have hnorm_le_int : ‖heatTorus N f t z - f z‖ ≤
        ∫ y : Fin N → ℝ, gaussND N t y * ‖F (x - y) - F x‖ := by
      rw [hdiff_eq]
      calc
        ‖∫ y : Fin N → ℝ, (gaussND N t y : ℂ) * (F (x - y) - F x)‖
            ≤ ∫ y : Fin N → ℝ, ‖(gaussND N t y : ℂ) * (F (x - y) - F x)‖ :=
              norm_integral_le_integral_norm _
        _ = ∫ y : Fin N → ℝ, gaussND N t y * ‖F (x - y) - F x‖ := by
              refine integral_congr_ae (ae_of_all _ (fun y => ?_))
              dsimp only
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussND_nonneg N t y)]
    let B : ℕ → Set (Fin N → ℝ) := fun k => Metric.closedBall 0 ((2 : ℝ) ^ k * σ)
    have hcover_all : (Set.univ : Set (Fin N → ℝ)) ⊆ B 0 ∪ ⋃ k : ℕ, (B (k + 1) \ B k) := by
      intro y _
      by_cases hy0 : y ∈ B 0
      · exact Or.inl hy0
      · right
        have hex : ∃ m : ℕ, y ∈ B m := by
          obtain ⟨m, hm⟩ := exists_nat_gt (‖y‖ / σ)
          refine ⟨m, ?_⟩
          rw [Metric.mem_closedBall, dist_zero_right]
          have hpow : (m : ℝ) ≤ (2 : ℝ) ^ m := by
            have : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
            exact_mod_cast this
          have h1 : ‖y‖ / σ < (2 : ℝ) ^ m := hm.trans_le hpow
          exact ((div_lt_iff₀ hσ_pos).mp h1).le
        classical
        let m := Nat.find hex
        have hm_in : y ∈ B m := Nat.find_spec hex
        have hm_ne : m ≠ 0 := fun h0 => hy0 (h0 ▸ hm_in)
        have hm_prev : y ∉ B (m - 1) := Nat.find_min hex (by omega)
        exact Set.mem_iUnion.mpr ⟨m - 1, by
          have : m - 1 + 1 = m := by omega
          rw [this]; exact ⟨hm_in, hm_prev⟩⟩
    have hB0_bound :
        ∫⁻ y in B 0, ENNReal.ofReal (gaussND N t y * ‖F (x - y) - F x‖) ≤
        ENNReal.ofReal ((2 * Real.sqrt Real.pi) ^ N * A σ) := by
      have hpt : ∀ y : Fin N → ℝ,
          ENNReal.ofReal (gaussND N t y * ‖F (x - y) - F x‖) ≤
          ENNReal.ofReal ((Real.sqrt Real.pi / σ) ^ N) * ‖F (x - y) - F x‖ₑ := by
        intro y
        rw [ENNReal.ofReal_mul (gaussND_nonneg N t y), ofReal_norm]
        refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le
        rw [gaussND_eq_pow_exp N t y, hsqrt_eq]
        have hexp : Real.exp (-(Real.pi ^ 2 / t) * ∑ i : Fin N, y i ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            have hsum : 0 ≤ ∑ i : Fin N, y i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
            have : 0 ≤ Real.pi ^ 2 / t := by positivity
            nlinarith)
        calc
          (Real.sqrt Real.pi / σ) ^ N * Real.exp (-(Real.pi ^ 2 / t) * ∑ i : Fin N, y i ^ 2)
              ≤ (Real.sqrt Real.pi / σ) ^ N * 1 :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = (Real.sqrt Real.pi / σ) ^ N := mul_one _
      calc
        ∫⁻ y in B 0, ENNReal.ofReal (gaussND N t y * ‖F (x - y) - F x‖)
            ≤ ∫⁻ y in B 0, ENNReal.ofReal ((Real.sqrt Real.pi / σ) ^ N) * ‖F (x - y) - F x‖ₑ :=
              lintegral_mono hpt
        _ = ENNReal.ofReal ((Real.sqrt Real.pi / σ) ^ N) * ∫⁻ y in B 0, ‖F (x - y) - F x‖ₑ :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal ((Real.sqrt Real.pi / σ) ^ N) *
              ENNReal.ofReal (∫ y in B 0, ‖F (x - y) - F x‖) := by
              dsimp only [B]
              rw [ofReal_integral_eq_lintegral_ofReal (hint_sub_ball _) (ae_of_all _ (fun _ => norm_nonneg _))]
              simp only [ofReal_norm]
        _ = ENNReal.ofReal ((2 * Real.sqrt Real.pi) ^ N * A σ) := by
              have hB0_eq : B 0 = Metric.closedBall 0 σ := by simp [B]
              rw [hB0_eq, hball_eq σ hσ_pos, ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              rw [← mul_assoc, ← mul_pow]
              have hcancel : Real.sqrt Real.pi / σ * (2 * σ) = 2 * Real.sqrt Real.pi := by
                field_simp
              rw [hcancel]
    have hann_bound : ∀ k : ℕ,
        ∫⁻ y in B (k + 1) \ B k, ENNReal.ofReal (gaussND N t y * ‖F (x - y) - F x‖) ≤
        ENNReal.ofReal ((2 * Real.sqrt Real.pi) ^ N *
          ((2 ^ (k + 1) : ℝ) ^ N * Real.exp (-Real.pi ^ 2 * (4 : ℝ) ^ k) *
            A ((2 : ℝ) ^ (k + 1) * σ))) := by
      intro k
      have hpt : ∀ y ∈ B (k + 1) \ B k,
          ENNReal.ofReal (gaussND N t y * ‖F (x - y) - F x‖) ≤
          ENNReal.ofReal ((Real.sqrt Real.pi / σ) ^ N * Real.exp (-Real.pi ^ 2 * (4 : ℝ) ^ k)) *
            ‖F (x - y) - F x‖ₑ := by
        intro y hy
        have hy_out : (2 : ℝ) ^ k * σ < ‖y‖ := by
          have := hy.2
          simp only [B, Metric.mem_closedBall, dist_zero_right, not_le] at this
          exact this
        have hsum_ge : ((2 : ℝ) ^ k * σ) ^ 2 ≤ ∑ i : Fin N, (y i) ^ 2 := by
          have hpos_y : 0 < ‖y‖ := lt_trans (by positivity) hy_out
          have hne_N : Nonempty (Fin N) := by
            by_contra hE
            have : IsEmpty (Fin N) := not_nonempty_iff.mp hE
            have : y = 0 := Subsingleton.elim y 0
            rw [this, norm_zero] at hpos_y
            exact lt_irrefl 0 hpos_y
          have hex_i : ∃ i : Fin N, ‖y‖ = ‖y i‖ := by
            rw [Pi.norm_def]
            obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
              (fun i : Fin N => ‖y i‖₊)
            refine ⟨i, congr_arg NNReal.toReal hi⟩
          obtain ⟨i, hi⟩ := hex_i
          have hi_ge : (2 : ℝ) ^ k * σ ≤ |y i| := by
            rw [← Real.norm_eq_abs, ← hi]; exact hy_out.le
          calc
            ((2 : ℝ) ^ k * σ) ^ 2 ≤ |y i| ^ 2 := pow_le_pow_left₀ (by positivity) hi_ge 2
            _ = (y i) ^ 2 := sq_abs (y i)
            _ ≤ ∑ m : Fin N, (y m) ^ 2 :=
              Finset.single_le_sum (fun m _ => sq_nonneg (y m)) (Finset.mem_univ i)
        have hexp_le : Real.exp (-(Real.pi ^ 2 / t) * ∑ i : Fin N, (y i) ^ 2) ≤
            Real.exp (-Real.pi ^ 2 * (4 : ℝ) ^ k) := by
          apply Real.exp_le_exp.mpr
          have h1 : -(Real.pi ^ 2 / t) * ∑ i : Fin N, (y i) ^ 2 ≤
              -(Real.pi ^ 2 / t) * ((2 : ℝ) ^ k * σ) ^ 2 := by
            have hcoef : 0 ≤ Real.pi ^ 2 / t := by positivity
            nlinarith
          have h2 : -(Real.pi ^ 2 / t) * ((2 : ℝ) ^ k * σ) ^ 2 = -Real.pi ^ 2 * (4 : ℝ) ^ k := by
            rw [ht_eq, mul_pow]
            have h4k : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
            rw [h4k]
            have hσ2 : σ ^ 2 ≠ 0 := by positivity
            field_simp
          linarith
        rw [ENNReal.ofReal_mul (gaussND_nonneg N t y), ofReal_norm]
        refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le
        rw [gaussND_eq_pow_exp N t y, hsqrt_eq]
        exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
      calc
        ∫⁻ y in B (k + 1) \ B k, ENNReal.ofReal (gaussND N t y * ‖F (x - y) - F x‖)
            ≤ ∫⁻ y in B (k + 1) \ B k,
                ENNReal.ofReal ((Real.sqrt Real.pi / σ) ^ N * Real.exp (-Real.pi ^ 2 * (4 : ℝ) ^ k)) *
                  ‖F (x - y) - F x‖ₑ :=
              setLIntegral_mono_ae' (measurableSet_closedBall.diff measurableSet_closedBall)
                (ae_of_all _ hpt)
        _ ≤ ∫⁻ y in B (k + 1),
                ENNReal.ofReal ((Real.sqrt Real.pi / σ) ^ N * Real.exp (-Real.pi ^ 2 * (4 : ℝ) ^ k)) *
                  ‖F (x - y) - F x‖ₑ :=
              lintegral_mono_set Set.sdiff_subset
        _ = ENNReal.ofReal ((Real.sqrt Real.pi / σ) ^ N * Real.exp (-Real.pi ^ 2 * (4 : ℝ) ^ k)) *
              ∫⁻ y in B (k + 1), ‖F (x - y) - F x‖ₑ :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal ((Real.sqrt Real.pi / σ) ^ N * Real.exp (-Real.pi ^ 2 * (4 : ℝ) ^ k)) *
              ENNReal.ofReal (∫ y in B (k + 1), ‖F (x - y) - F x‖) := by
              dsimp only [B]
              rw [ofReal_integral_eq_lintegral_ofReal (hint_sub_ball _) (ae_of_all _ (fun _ => norm_nonneg _))]
              simp only [ofReal_norm]
        _ = ENNReal.ofReal ((2 * Real.sqrt Real.pi) ^ N *
              ((2 ^ (k + 1) : ℝ) ^ N * Real.exp (-Real.pi ^ 2 * (4 : ℝ) ^ k) *
                A ((2 : ℝ) ^ (k + 1) * σ))) := by
              rw [hball_eq ((2 : ℝ) ^ (k + 1) * σ) (by positivity),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              have hcancel : (Real.sqrt Real.pi / σ) ^ N * (2 * ((2 : ℝ) ^ (k + 1) * σ)) ^ N =
                  (2 * Real.sqrt Real.pi) ^ N * ((2 : ℝ) ^ (k + 1)) ^ N := by
                rw [← mul_pow, ← mul_pow]
                congr 1
                field_simp
              calc
                (Real.sqrt Real.pi / σ) ^ N * Real.exp (-Real.pi ^ 2 * (4 : ℝ) ^ k) *
                    ((2 * ((2 : ℝ) ^ (k + 1) * σ)) ^ N * A ((2 : ℝ) ^ (k + 1) * σ))
                    = ((Real.sqrt Real.pi / σ) ^ N * (2 * ((2 : ℝ) ^ (k + 1) * σ)) ^ N) *
                        Real.exp (-Real.pi ^ 2 * (4 : ℝ) ^ k) * A ((2 : ℝ) ^ (k + 1) * σ) := by ring
                _ = (2 * Real.sqrt Real.pi) ^ N *
                      ((2 ^ (k + 1) : ℝ) ^ N * Real.exp (-Real.pi ^ 2 * (4 : ℝ) ^ k) *
                        A ((2 : ℝ) ^ (k + 1) * σ)) := by rw [hcancel]; ring
    have hsumm_tail : Summable (fun k : ℕ =>
        (2 ^ (k + 1) : ℝ) ^ N * Real.exp (-Real.pi ^ 2 * (4 : ℝ) ^ k) *
          A ((2 : ℝ) ^ (k + 1) * σ)) :=
      Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (hA_nonneg _))
        (fun k => mul_le_mul_of_nonneg_left (hM_bound _ (by positivity)) (by positivity)) hdom_summ
    have hint_real : Integrable (fun y : Fin N → ℝ => gaussND N t y * ‖F (x - y) - F x‖) volume := by
      have h_int_const : Integrable (fun y : Fin N → ℝ => (gaussND N t y : ℂ) * F x) volume :=
        ((integrable_gaussND N ht_pos).ofReal).mul_const (F x)
      have h_int_shift : Integrable (fun y : Fin N → ℝ => (gaussND N t y : ℂ) * F (x - y)) volume := by
        simpa only [hF_sub] using hz_int j
      have hdiff_int := (h_int_shift.sub h_int_const).norm
      convert hdiff_int using 1
      ext y
      dsimp only [Pi.sub_apply]
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussND_nonneg N t y)]
    have hlint_le :
        ∫⁻ y : Fin N → ℝ, ENNReal.ofReal (gaussND N t y * ‖F (x - y) - F x‖) ≤
        ENNReal.ofReal ((2 * Real.sqrt Real.pi) ^ N *
          (A σ + ∑' k : ℕ, (2 ^ (k + 1) : ℝ) ^ N * Real.exp (-Real.pi ^ 2 * (4 : ℝ) ^ k) *
            A ((2 : ℝ) ^ (k + 1) * σ))) := by
      calc
        ∫⁻ y : Fin N → ℝ, ENNReal.ofReal (gaussND N t y * ‖F (x - y) - F x‖)
            = ∫⁻ y in Set.univ, ENNReal.ofReal (gaussND N t y * ‖F (x - y) - F x‖) :=
              (setLIntegral_univ _).symm
        _ ≤ ∫⁻ y in B 0 ∪ ⋃ k : ℕ, (B (k + 1) \ B k),
              ENNReal.ofReal (gaussND N t y * ‖F (x - y) - F x‖) :=
              lintegral_mono_set hcover_all
        _ ≤ (∫⁻ y in B 0, ENNReal.ofReal (gaussND N t y * ‖F (x - y) - F x‖)) +
            (∫⁻ y in ⋃ k : ℕ, (B (k + 1) \ B k),
              ENNReal.ofReal (gaussND N t y * ‖F (x - y) - F x‖)) :=
              lintegral_union_le _ _ _
        _ ≤ ENNReal.ofReal ((2 * Real.sqrt Real.pi) ^ N * A σ) +
            ∑' k : ℕ, ∫⁻ y in B (k + 1) \ B k,
              ENNReal.ofReal (gaussND N t y * ‖F (x - y) - F x‖) :=
              add_le_add hB0_bound (lintegral_iUnion_le _ _)
        _ ≤ ENNReal.ofReal ((2 * Real.sqrt Real.pi) ^ N * A σ) +
            ∑' k : ℕ, ENNReal.ofReal ((2 * Real.sqrt Real.pi) ^ N *
              ((2 ^ (k + 1) : ℝ) ^ N * Real.exp (-Real.pi ^ 2 * (4 : ℝ) ^ k) *
                A ((2 : ℝ) ^ (k + 1) * σ))) :=
              add_le_add (le_refl _) (ENNReal.tsum_le_tsum hann_bound)
        _ = ENNReal.ofReal ((2 * Real.sqrt Real.pi) ^ N * A σ) +
            ENNReal.ofReal (∑' k : ℕ, (2 * Real.sqrt Real.pi) ^ N *
              ((2 ^ (k + 1) : ℝ) ^ N * Real.exp (-Real.pi ^ 2 * (4 : ℝ) ^ k) *
                A ((2 : ℝ) ^ (k + 1) * σ))) := by
              congr 1
              exact (ENNReal.ofReal_tsum_of_nonneg
                (fun k => mul_nonneg (by positivity) (mul_nonneg (by positivity) (hA_nonneg _)))
                (hsumm_tail.mul_left _)).symm
        _ = ENNReal.ofReal ((2 * Real.sqrt Real.pi) ^ N *
              (A σ + ∑' k : ℕ, (2 ^ (k + 1) : ℝ) ^ N * Real.exp (-Real.pi ^ 2 * (4 : ℝ) ^ k) *
                A ((2 : ℝ) ^ (k + 1) * σ))) := by
              rw [tsum_mul_left, ← ENNReal.ofReal_add (mul_nonneg (by positivity) (hA_nonneg _))
                (mul_nonneg (by positivity) (tsum_nonneg (fun k => mul_nonneg (by positivity) (hA_nonneg _)))),
                ← mul_add]
    have hreal_bound :
        ∫ y : Fin N → ℝ, gaussND N t y * ‖F (x - y) - F x‖ ≤
        (2 * Real.sqrt Real.pi) ^ N *
          (A σ + ∑' k : ℕ, (2 ^ (k + 1) : ℝ) ^ N * Real.exp (-Real.pi ^ 2 * (4 : ℝ) ^ k) *
            A ((2 : ℝ) ^ (k + 1) * σ)) := by
      have h1 : ENNReal.ofReal (∫ y : Fin N → ℝ, gaussND N t y * ‖F (x - y) - F x‖) ≤
          ENNReal.ofReal ((2 * Real.sqrt Real.pi) ^ N *
            (A σ + ∑' k : ℕ, (2 ^ (k + 1) : ℝ) ^ N * Real.exp (-Real.pi ^ 2 * (4 : ℝ) ^ k) *
              A ((2 : ℝ) ^ (k + 1) * σ))) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_real
          (ae_of_all _ (fun y => mul_nonneg (gaussND_nonneg N t y) (norm_nonneg _)))]
        exact hlint_le
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
        (add_nonneg (hA_nonneg _) (tsum_nonneg (fun k => mul_nonneg (by positivity) (hA_nonneg _)))))).mp h1
    exact hnorm_le_int.trans hreal_bound
  have hpow2_zero : Tendsto (fun j : ℕ => ((2 : ℝ) ^ j)⁻¹) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall (fun j => Set.mem_Ioi.mpr (by positivity))⟩
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)
    simpa [one_div, inv_pow] using h
  have hA0_tend : Tendsto (fun j : ℕ => A (((2 : ℝ) ^ j)⁻¹)) atTop (𝓝 0) :=
    hA_tend.comp hpow2_zero
  have htail_tend : Tendsto (fun j : ℕ =>
      ∑' k : ℕ, (2 ^ (k + 1) : ℝ) ^ N * Real.exp (-Real.pi ^ 2 * (4 : ℝ) ^ k) *
        A ((2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ j)⁻¹)) atTop (𝓝 0) := by
    have hpt_tend : ∀ k : ℕ,
        Tendsto (fun j : ℕ => (2 ^ (k + 1) : ℝ) ^ N * Real.exp (-Real.pi ^ 2 * (4 : ℝ) ^ k) *
          A ((2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ j)⁻¹)) atTop (𝓝 0) := by
      intro k
      have harg : Tendsto (fun j : ℕ => (2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ j)⁻¹) atTop (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall (fun j => Set.mem_Ioi.mpr (by positivity))⟩
        have h := hpow2_zero.mono_right nhdsWithin_le_nhds
        simpa using h.const_mul ((2 : ℝ) ^ (k + 1))
      have hmul := (hA_tend.comp harg).const_mul ((2 ^ (k + 1) : ℝ) ^ N * Real.exp (-Real.pi ^ 2 * (4 : ℝ) ^ k))
      simpa only [Function.comp_apply, mul_zero] using hmul
    have htsum := tendsto_tsum_of_dominated_convergence hdom_summ hpt_tend
      (Eventually.of_forall (fun j k => by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hA_nonneg _))]
        exact mul_le_mul_of_nonneg_left (hM_bound _ (by positivity)) (by positivity)))
    simpa only [tsum_zero] using htsum
  have hrhs_tend : Tendsto (fun j : ℕ =>
      (2 * Real.sqrt Real.pi) ^ N *
        (A (((2 : ℝ) ^ j)⁻¹) +
          ∑' k : ℕ, (2 ^ (k + 1) : ℝ) ^ N * Real.exp (-Real.pi ^ 2 * (4 : ℝ) ^ k) *
            A ((2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ j)⁻¹))) atTop (𝓝 0) := by
    simpa using (hA0_tend.add htail_tend).const_mul ((2 * Real.sqrt Real.pi) ^ N)
  have hnorm_zero : Tendsto (fun j : ℕ => ‖heatTorus N f (((4 : ℝ) ^ j)⁻¹) z - f z‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) hdyadic_bound hrhs_tend
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_zero

theorem lacunary_spherical_ae (N : ℕ)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin N)))) :
    ∀ᵐ z ∂(volume : Measure (UnitAddTorus (Fin N))),
      Tendsto (fun j : ℕ =>
        OMA.S_arxiv_1912_03534.sphericalPartialSum N f ((2 : ℝ) ^ j) z) atTop (𝓝 (f z)) := by
  filter_upwards [ae_tendsto_spherical_sub_heat N f, ae_tendsto_heatTorus N f] with z hdiff hheat
  have hsum := hdiff.add hheat
  simp only [zero_add, sub_add_cancel] at hsum
  exact hsum

end LebesgueDiff

end OMA.Proof_arxiv_1912_03534_R2_H1

private lemma torus_volume_eq (N : ℕ) :
    (@MeasureTheory.volume (UnitAddTorus (Fin N))
      (@MeasureTheory.MeasureSpace.pi (Fin N) _ _ (fun _ => AddCircle.measureSpace 1))) =
    (@MeasureTheory.volume (UnitAddTorus (Fin N))
      (@MeasureTheory.MeasureSpace.pi (Fin N) _ _ (fun _ => ⟨AddCircle.haarAddCircle⟩))) := by
  change MeasureTheory.Measure.pi (fun _ : Fin N => (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ)))) =
    MeasureTheory.Measure.pi (fun _ : Fin N => (AddCircle.haarAddCircle : MeasureTheory.Measure UnitAddCircle))
  congr 1
  funext _
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

theorem OMA.solution : OMA.R_arxiv_1912_03534_R2.H1 := by
  intro N
  have h := OMA.Proof_arxiv_1912_03534_R2_H1.lacunary_spherical_ae N
  rwa [← torus_volume_eq N] at h
