import OMAReductions.R_wpc_restriction_conjecture_R3

/-
部分证明改编自 OpenAI 的 Local smoothing for the Euclidean wave equation，
来源 https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI
Apache-2.0。已裁剪依赖并按本题的假设调整表述。
-/
noncomputable section

section
open _root_.MeasureTheory FourierTransform
open scoped Real
namespace OAI.Analysis.Fourier.Wave
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
end OAI.Analysis.Fourier.Wave
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace OAI.Analysis.Fourier.LocalSmoothing
def angularFourier {n : ℕ} (f : Space n → ℂ) (ξ : Space n) : ℂ :=
  ∫ x, Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * f x
def angularInverse {n : ℕ} (g : Space n → ℂ) (x : Space n) : ℂ :=
  (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
    ∫ ξ, Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * g ξ
end OAI.Analysis.Fourier.LocalSmoothing
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace OAI.Analysis.Fourier.Restriction
def sphereMeasure (n : ℕ) : Measure (Space n) :=
  (volume : Measure (Space n)).toSphere.map Subtype.val
def sphericalExtension {n : ℕ} (g : Space n → ℂ) (x : Space n) : ℂ :=
  ∫ ω, Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω ∂sphereMeasure n
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Filter
open scoped ENNReal Topology
namespace OAI.Analysis.Fourier.Restriction
instance sphereMeasure_isFinite (n : ℕ) : IsFiniteMeasure (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  unfold OAI.Analysis.Fourier.Restriction.sphereMeasure
  infer_instance
theorem norm_spherical_character {n : ℕ} (x ω : Space n) :
    ‖Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ))‖ = 1 := by
  simp [Complex.norm_exp]
theorem norm_spherical_integrand {n : ℕ} (g : Space n → ℂ) (x ω : Space n) :
    ‖Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω‖ = ‖g ω‖ := by
  rw [norm_mul, norm_spherical_character, one_mul]
theorem spherical_integrand_integrable {n : ℕ} {g : Space n → ℂ}
    (hg : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) (x : Space n) :
    Integrable (fun ω ↦ Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω)
      (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  apply hg.norm.mono'
  · have hchar : Continuous (fun ω : Space n ↦
        Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ))) := by fun_prop
    exact hchar.aestronglyMeasurable.mul hg.aestronglyMeasurable
  · exact Eventually.of_forall fun ω ↦ (norm_spherical_integrand g x ω).le
theorem norm_sphericalExtension_le {n : ℕ} (g : Space n → ℂ) (x : Space n) :
    ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖ ≤ ∫ ω, ‖g ω‖ ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
  unfold OAI.Analysis.Fourier.Restriction.sphericalExtension
  calc
    ‖∫ ω, Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n‖ ≤
      ∫ ω, ‖Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω‖ ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n :=
        norm_integral_le_integral_norm _
    _ = ∫ ω, ‖g ω‖ ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by simp only [norm_spherical_integrand]
theorem continuous_sphericalExtension {n : ℕ} {g : Space n → ℂ}
    (hg : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) : Continuous (OAI.Analysis.Fourier.Restriction.sphericalExtension g) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_integral_filter_of_dominated_convergence (fun ω ↦ ‖g ω‖)
  · exact Eventually.of_forall fun z ↦ (spherical_integrand_integrable hg z).aestronglyMeasurable
  · exact Eventually.of_forall fun z ↦
      Eventually.of_forall fun ω ↦ (norm_spherical_integrand g z ω).le
  · exact hg.norm
  · exact Eventually.of_forall fun ω ↦ Continuous.tendsto (by fun_prop) x
theorem small_phase_integral_lower_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (θ : α → ℝ) (hθ : Measurable θ)
    (hsmall : ∀ᵐ a ∂μ, |θ a| ≤ 1 / 4) :
    μ.real Set.univ / 2 ≤ ‖∫ a, Complex.exp (Complex.I * (θ a : ℂ)) ∂μ‖ := by
  have hn (a : α) : ‖Complex.exp (Complex.I * (θ a : ℂ))‖ = 1 := by
    simp [Complex.norm_exp]
  have hi : Integrable (fun a ↦ Complex.exp (Complex.I * (θ a : ℂ))) μ := by
    apply (integrable_const (1 : ℝ)).mono'
    · exact ((Complex.measurable_ofReal.comp hθ).const_mul Complex.I).cexp.aestronglyMeasurable
    · exact Eventually.of_forall fun a ↦ (hn a).le
  have hre : ∀ᵐ a ∂μ, (1 / 2 : ℝ) ≤
      (Complex.exp (Complex.I * (θ a : ℂ))).re := by
    filter_upwards [hsmall] with a ha
    have habs := abs_le.mp ha
    have hcos := Real.one_sub_sq_div_two_le_cos (x := θ a)
    have hr : (Complex.exp (Complex.I * (θ a : ℂ))).re = Real.cos (θ a) := by
      simp [Complex.exp_re]
    rw [hr]
    nlinarith
  calc
    μ.real Set.univ / 2 = ∫ _ : α, (1 / 2 : ℝ) ∂μ := by
      simp [integral_const, smul_eq_mul, div_eq_mul_inv]
    _ ≤ ∫ a, (Complex.exp (Complex.I * (θ a : ℂ))).re ∂μ :=
      integral_mono_ae (integrable_const _) hi.re hre
    _ = (∫ a, Complex.exp (Complex.I * (θ a : ℂ)) ∂μ).re := integral_re hi
    _ ≤ ‖∫ a, Complex.exp (Complex.I * (θ a : ℂ)) ∂μ‖ := Complex.re_le_norm _
end OAI.Analysis.Fourier.Restriction
end

section
open _root_.MeasureTheory FourierTransform
namespace OAI.Analysis.Fourier.Wave
theorem angularFourier_scaled {n : ℕ} (f : Space n → ℂ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ((2 * Real.pi) • ξ) = 𝓕 f ξ := by
  rw [OAI.Analysis.Fourier.LocalSmoothing.angularFourier, Real.fourier_eq']
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x ↦ by
    simp only [inner_smul_right, Complex.ofReal_mul, Complex.ofReal_neg, smul_eq_mul]
    congr 2
    push_cast
    ring
theorem angularInverse_eq_fourierInv_scaled {n : ℕ} (g : Space n → ℂ) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularInverse g x = 𝓕⁻ (fun ξ ↦ g ((2 * Real.pi) • ξ)) x := by
  have hπ : 0 ≤ 2 * Real.pi := by positivity
  have hchange := Measure.integral_comp_smul_of_nonneg (volume : Measure (Space n))
    (fun ξ ↦ Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * g ξ)
    (2 * Real.pi) (hR := hπ)
  calc
    OAI.Analysis.Fourier.LocalSmoothing.angularInverse g x =
      ∫ ξ, Complex.exp (Complex.I * ((inner ℝ x ((2 * Real.pi) • ξ) : ℝ) : ℂ)) *
        g ((2 * Real.pi) • ξ) := by
      simpa [OAI.Analysis.Fourier.LocalSmoothing.angularInverse, Space] using hchange.symm
    _ = 𝓕⁻ (fun ξ ↦ g ((2 * Real.pi) • ξ)) x := by
      rw [Real.fourierInv_eq']
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ξ ↦ by
        simp only [inner_smul_right, real_inner_comm x ξ, Complex.ofReal_mul, smul_eq_mul]
        congr 2
        push_cast
        ring
end OAI.Analysis.Fourier.Wave
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem angularFourier_dilate {n : ℕ} (f : Space n → ℂ) {r : ℝ} (hr : 0 < r)
    (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ f (r • x)) ξ = (r ^ n)⁻¹ • OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (r⁻¹ • ξ) := by
  have hchange := Measure.integral_comp_smul_of_nonneg (volume : Measure (Space n))
    (fun y ↦ Complex.exp (-Complex.I * ((inner ℝ y (r⁻¹ • ξ) : ℝ) : ℂ)) * f y)
    r (hR := hr.le)
  have hid (x : Space n) : inner ℝ (r • x) (r⁻¹ • ξ) = inner ℝ x ξ := by
    rw [real_inner_smul_left, inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  simpa only [OAI.Analysis.Fourier.LocalSmoothing.angularFourier, hid, Space, finrank_euclideanSpace_fin] using hchange
def realDilationEquiv (n : ℕ) (r : ℝ) (hr : r ≠ 0) : Space n ≃L[ℝ] Space n where
  toFun x := r • x
  invFun x := r⁻¹ • x
  left_inv x := by simp [smul_smul, hr]
  right_inv x := by simp [smul_smul, hr]
  map_add' x y := smul_add _ _ _
  map_smul' c x := smul_comm _ _ _
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
def schwartzDilate {n : ℕ} (r : ℝ) (hr : r ≠ 0) (f : SchwartzMap (Space n) ℂ) :
    SchwartzMap (Space n) ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (realDilationEquiv n r hr) f
end OAI.Analysis.Fourier.BochnerRiesz
end

section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal NNReal
theorem lintegral_rpow_le_mass_mul {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f : α → ℝ≥0∞} (hf : Measurable f)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, f x ∂ν) ^ p ≤ ν Set.univ ^ (p - 1) * ∫⁻ x, f x ^ p ∂ν := by
  have hp₀ : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hi : 0 ≤ 1 / p := by positivity
  have hi₁ : 0 ≤ 1 - 1 / p := by
    have : 1 / p ≤ 1 := (div_le_one hp₀).mpr hp
    linarith
  have hhold := ENNReal.lintegral_mul_norm_pow_le
    (μ := ν) (f := fun x => f x ^ p) (g := fun _ => 1)
    (hf.pow_const p).aemeasurable measurable_const.aemeasurable
    hi hi₁ (by ring)
  simp only [← ENNReal.rpow_mul, mul_one_div_cancel hp₀.ne', ENNReal.rpow_one,
    ENNReal.one_rpow, mul_one, lintegral_const] at hhold
  have hpow := ENNReal.rpow_le_rpow hhold hp₀.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀.le, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul] at hpow
  have hi_id : 1 / p * p = 1 := by field_simp
  have hi_id' : (1 - 1 / p) * p = p - 1 := by field_simp
  simpa only [hi_id, hi_id', ENNReal.rpow_one, one_mul, mul_comm] using hpow
section Convolution
variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]
  [MeasurableAdd₂ G] [MeasurableNeg G]
  {μ : Measure G} [SFinite μ] [μ.IsAddRightInvariant]
end Convolution
section WaveTail
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]
end WaveTail
end OAI.Analysis.Fourier.WavePackets
end

section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable def integerLattice (n : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
instance (n : ℕ) : DiscreteTopology (integerLattice n) := by
  unfold integerLattice
  infer_instance
instance (n : ℕ) : IsZLattice ℝ (integerLattice n) := by
  unfold integerLattice
  infer_instance
theorem integerLattice_coordinate {n : ℕ} (k : integerLattice n) (i : Fin n) :
    ∃ m : ℤ, (m : ℝ) = (k : EuclideanSpace ℝ (Fin n)) i := by
  have hi := ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.mem_span_iff_repr_mem ℤ
    (k : EuclideanSpace ℝ (Fin n))).mp k.property i
  simpa using hi
end OAI.Analysis.Fourier.WavePackets
end

section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
def integerVector {n : ℕ} (k : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => (k i : ℝ))
theorem integerVector_injective {n : ℕ} : Function.Injective (@integerVector n) := by
  intro k l h
  ext i
  have hi := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x i) h
  change (k i : ℝ) = (l i : ℝ) at hi
  exact_mod_cast hi
theorem integerVector_mem {n : ℕ} (k : Fin n → ℤ) : integerVector k ∈ integerLattice n := by
  apply ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.mem_span_iff_repr_mem ℤ _).mpr
  intro i
  exact ⟨k i, by simp [integerVector]⟩
noncomputable def integerLatticeEquiv (n : ℕ) : (Fin n → ℤ) ≃ integerLattice n :=
  Equiv.ofBijective (fun k => ⟨integerVector k, integerVector_mem k⟩) (by
    constructor
    · intro k l h
      exact integerVector_injective (congrArg Subtype.val h)
    · intro z
      choose k hk using integerLattice_coordinate z
      refine ⟨k, ?_⟩
      apply Subtype.ext
      ext i
      exact hk i)
end OAI.Analysis.Fourier.WavePackets
end

section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open Topology
open scoped Pointwise ENNReal RealInnerProductSpace FourierTransform
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
def unitCell (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
def torusProjection {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : UnitAddTorus (Fin n) :=
  fun i => (x i : UnitAddCircle)
theorem integral_eq_tsum_unitCell {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) :
    (∫ x, f x) = ∑' k : Fin n → ℤ, ∫ x in unitCell n, f (integerVector k + x) := by
  have : Countable (Submodule.span ℤ
      (Set.range ⇑(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)).toAddSubgroup :=
    inferInstanceAs (Countable (integerLattice n))
  rw [(ZSpan.isAddFundamentalDomain'
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis volume).integral_eq_tsum'' f hf]
  exact (integerLatticeEquiv n).tsum_eq _ |>.symm
theorem lintegral_eq_tsum_unitCell {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    (∫⁻ x, f x) = ∑' k : Fin n → ℤ, ∫⁻ x in unitCell n, f (integerVector k + x) := by
  have : Countable (Submodule.span ℤ
      (Set.range ⇑(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)).toAddSubgroup :=
    inferInstanceAs (Countable (integerLattice n))
  rw [(ZSpan.isAddFundamentalDomain'
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis volume).lintegral_eq_tsum'' f]
  exact (integerLatticeEquiv n).tsum_eq _ |>.symm
end OAI.Analysis.Fourier.WavePackets
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal ContDiff
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem lintegral_enorm_rpow_eq_eLpNorm_pow {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) = eLpNorm f (ENNReal.ofReal p) μ ^ p := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
end OAI.Analysis.Fourier.BochnerRiesz
end

section
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Set intervalIntegral
open scoped ENNReal
private theorem primitive_power {p : ℝ} (hp : 0 < p) (b : ℝ) :
    (∫ t : ℝ in (0 : ℝ)..b, p * t ^ (p - 1)) = b ^ p := by
  rw [intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : -1 < p - 1))]
  simp only [sub_add_cancel, Real.zero_rpow (ne_of_gt hp), sub_zero]
  field_simp
theorem lintegral_power_layercake {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℝ} (hf : Measurable f)
    (hfn : ∀ x, 0 ≤ f x) {p : ℝ} (hp : 0 < p) :
    (∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ) =
      ∫⁻ t in Ioi (0 : ℝ), μ {x | t < f x} *
        ENNReal.ofReal p * ENNReal.ofReal t ^ (p - 1) := by
  have h := lintegral_comp_eq_lintegral_meas_lt_mul μ
    (Filter.Eventually.of_forall hfn) hf.aemeasurable
    (g := fun t : ℝ => p * t ^ (p - 1))
    (fun t ht => (intervalIntegrable_rpow' (by linarith : -1 < p - 1)).const_mul p)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg hp.le (Real.rpow_nonneg ht.le _))
  simp_rw [primitive_power hp] at h
  calc
    _ = ∫⁻ x, ENNReal.ofReal (f x ^ p) ∂μ := by
      apply lintegral_congr; intro x
      exact ENNReal.ofReal_rpow_of_nonneg (hfn x) hp.le
    _ = _ := h.trans (lintegral_congr_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_rpow_of_pos ht]
      exact (mul_assoc _ _ _).symm))
theorem lintegral_power_Ioo {b q : ℝ} (hb : 0 ≤ b) (hq : -1 < q) :
    (∫⁻ t : ℝ in Ioo 0 b, ENNReal.ofReal t ^ q) =
      ENNReal.ofReal (b ^ (q + 1) / (q + 1)) := by
  have hi : IntegrableOn (fun t : ℝ => t ^ q) (Ioo 0 b) :=
    (intervalIntegrable_rpow' hq (a := 0) (b := b)).1.mono_set Ioo_subset_Ioc_self
  have hn : ∀ᵐ t : ℝ ∂volume.restrict (Ioo 0 b), 0 ≤ t ^ q := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact Real.rpow_nonneg ht.1.le _
  calc
    _ = ∫⁻ t : ℝ in Ioo 0 b, ENNReal.ofReal (t ^ q) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact ENNReal.ofReal_rpow_of_pos ht.1
    _ = ENNReal.ofReal (∫ t : ℝ in Ioo 0 b, t ^ q) := (ofReal_integral_eq_lintegral_ofReal hi hn).symm
    _ = _ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb,
        integral_rpow (Or.inl hq)]
      simp [Real.zero_rpow (by linarith : q + 1 ≠ 0)]
theorem lintegral_weighted_tail {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {f : X → ℝ} (hf : Measurable f)
    (hfn : ∀ x, 0 ≤ f x) {q : ℝ} (hq : -1 < q) :
    (∫⁻ t in Ioi (0 : ℝ),
      (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) * ENNReal.ofReal t ^ q) =
      ENNReal.ofReal (1 / (q + 1)) * ∫⁻ x, ENNReal.ofReal (f x) ^ (q + 2) ∂μ := by
  let F : X × ℝ → ℝ≥0∞ := {z | z.2 < f z.1}.indicator
    (fun z => ENNReal.ofReal (f z.1) * ENNReal.ofReal z.2 ^ q)
  have hF : Measurable F :=
    ((hf.comp measurable_fst).ennreal_ofReal.mul
      (measurable_snd.ennreal_ofReal.pow_const q)).indicator
      (measurableSet_lt measurable_snd (hf.comp measurable_fst))
  have hleft (t : ℝ) : (∫⁻ x, F (x, t) ∂μ) =
      (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) * ENNReal.ofReal t ^ q := by
    change (∫⁻ x, {x | t < f x}.indicator
      (fun x => ENNReal.ofReal (f x) * ENNReal.ofReal t ^ q) x ∂μ) = _
    rw [lintegral_indicator (measurableSet_lt measurable_const hf),
      lintegral_mul_const _ hf.ennreal_ofReal]
  have hright (x : X) : (∫⁻ t in Ioi (0 : ℝ), F (x, t)) =
      ENNReal.ofReal (1 / (q + 1)) * ENNReal.ofReal (f x) ^ (q + 2) := by
    change (∫⁻ t in Ioi (0 : ℝ), (Iio (f x)).indicator
      (fun t => ENNReal.ofReal (f x) * ENNReal.ofReal t ^ q) t) = _
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      inter_comm (Iio (f x)), Ioi_inter_Iio,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_power_Ioo (hfn x) hq]
    have hq1 : 0 < q + 1 := by linarith
    have hq2 : 0 ≤ q + 2 := by linarith
    rw [ENNReal.ofReal_div_of_pos hq1, ← ENNReal.ofReal_rpow_of_nonneg (hfn x) hq1.le,
      ENNReal.ofReal_div_of_pos hq1, ENNReal.ofReal_one]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have he : ENNReal.ofReal (f x) ^ (q + 2) =
        ENNReal.ofReal (f x) ^ (q + 1) * ENNReal.ofReal (f x) := by
      simpa only [show q + 1 + 1 = q + 2 by ring, ENNReal.rpow_one] using
        (ENNReal.rpow_add_of_nonneg (x := ENNReal.ofReal (f x))
          (q + 1) 1 hq1.le zero_le_one)
    rw [he, one_mul]
    ac_rfl
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, F (x, t) ∂μ := by simp_rw [hleft]
    _ = ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), F (x, t)) ∂μ :=
      (lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Ioi (0 : ℝ)))
        (f := fun x t => F (x, t)) hF.aemeasurable).symm
    _ = _ := by
      simp_rw [hright]
      exact lintegral_const_mul _ (hf.ennreal_ofReal.pow_const _)
end OAI.Analysis.Fourier.SquareFunction
end

section
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Set
open scoped ENNReal
def IsLaminar {X : Type*} (s : Finset (Set X)) : Prop :=
  ∀ A ∈ s, ∀ B ∈ s, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B
theorem IsLaminar.mono {X : Type*} {s t : Finset (Set X)}
    (hs : IsLaminar s) (ht : t ⊆ s) : IsLaminar t :=
  fun A hA B hB => hs A (ht hA) B (ht hB)
end OAI.Analysis.Fourier.SquareFunction
end

section
open _root_.MeasureTheory
open scoped ENNReal
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem eLpNorm_rpow_eq_lintegral {X E : Type*} [MeasurableSpace X]
    [TopologicalSpace E] [ContinuousENorm E] {μ : Measure X} {f : X → E}
    {p : ℝ} (hp : 0 < p) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal p) μ ^ p = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul]
  have h : (1 / p) * p = 1 := by field_simp
  rw [h, ENNReal.rpow_one]
end OAI.Analysis.Fourier.BochnerRiesz
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory FourierTransform Filter
open scoped ENNReal Topology
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem eLpNorm_le_of_tendsto_pointwise {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : ℕ → X → ℂ} {g : X → ℂ} (hf : ∀ j, AEStronglyMeasurable (f j) μ)
    (hg : AEStronglyMeasurable g μ) (hlim : ∀ x, Tendsto (fun j ↦ f j x) atTop (𝓝 (g x)))
    {p : ℝ} (hp : 0 < p) {B : ℝ≥0∞}
    (hb : ∀ j, eLpNorm (f j) (ENNReal.ofReal p) μ ≤ B) :
    eLpNorm g (ENNReal.ofReal p) μ ≤ B := by
  have he (j : ℕ) : (∫⁻ x, ‖f j x‖ₑ ^ p ∂μ) ≤ B ^ p := by
    rw [← eLpNorm_rpow_eq_lintegral hp (hf j)]
    exact ENNReal.rpow_le_rpow (hb j) hp.le
  have H : (∫⁻ x, ‖g x‖ₑ ^ p ∂μ) ≤ B ^ p := by
    calc
      _ = ∫⁻ x, liminf (fun j ↦ ‖f j x‖ₑ ^ p) atTop ∂μ := by
        apply lintegral_congr
        intro x
        have ht : Tendsto (fun j ↦ ‖f j x‖ₑ ^ p) atTop (𝓝 (‖g x‖ₑ ^ p)) :=
          ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
            (continuous_enorm.continuousAt.tendsto.comp (hlim x))
        exact ht.liminf_eq.symm
      _ ≤ liminf (fun j ↦ ∫⁻ x, ‖f j x‖ₑ ^ p ∂μ) atTop :=
        lintegral_liminf_le' (fun j ↦ (hf j).enorm.pow_const p)
      _ ≤ B ^ p := liminf_le_of_frequently_le (Frequently.of_forall he)
  rw [← eLpNorm_rpow_eq_lintegral hp hg] at H
  have H' := ENNReal.rpow_le_rpow H (le_of_lt (one_div_pos.mpr hp))
  simpa only [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] using H'
end OAI.Analysis.Fourier.BochnerRiesz
end

section
open _root_.MeasureTheory
open scoped ENNReal
namespace OAI.Analysis.Fourier.Restriction
theorem eLpNorm_le_of_enorm_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℂ} (hf : AEStronglyMeasurable f μ)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    {B : ℝ≥0∞} (hB : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ B) :
    eLpNorm f (ENNReal.ofReal q) μ ≤
      B ^ ((q - p) / q) * eLpNorm f (ENNReal.ofReal p) μ ^ (p / q) := by
  have hq : 0 < q := hp.trans_le hpq
  have hdiff : 0 ≤ q - p := sub_nonneg.mpr hpq
  have H : eLpNorm f (ENNReal.ofReal q) μ ^ q ≤
      B ^ (q - p) * eLpNorm f (ENNReal.ofReal p) μ ^ p := by
    rw [OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hq hf, OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hp hf,
      ← lintegral_const_mul'' _ (hf.enorm.pow_const p)]
    apply lintegral_mono_ae
    filter_upwards [hB] with x hx
    calc
      ‖f x‖ₑ ^ q = ‖f x‖ₑ ^ (q - p) * ‖f x‖ₑ ^ p := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ hdiff hp.le]
        congr 1
        ring
      _ ≤ B ^ (q - p) * ‖f x‖ₑ ^ p := by
        exact mul_le_mul (ENNReal.rpow_le_rpow hx hdiff) le_rfl zero_le zero_le
  have H' := ENNReal.rpow_le_rpow H (le_of_lt (one_div_pos.mpr hq))
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt (one_div_pos.mpr hq)),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at H'
  simpa only [div_eq_mul_inv, one_mul] using H'
end OAI.Analysis.Fourier.Restriction
end

section
open _root_.MeasureTheory Set
open scoped ENNReal
namespace OAI.Analysis.Fourier.Restriction
def amplitudeLow {X : Type*} (f : X → ℂ) (t : ℝ) : X → ℂ :=
  {x | ‖f x‖ ≤ t}.indicator f
def amplitudeHigh {X : Type*} (f : X → ℂ) (t : ℝ) : X → ℂ :=
  {x | t < ‖f x‖}.indicator f
theorem amplitudeHigh_add_low {X : Type*} (f : X → ℂ) (t : ℝ) :
    (fun x ↦ amplitudeHigh f t x + amplitudeLow f t x) = f := by
  funext x
  by_cases hx : ‖f x‖ ≤ t
  · simp [amplitudeHigh, amplitudeLow, hx, not_lt.mpr hx]
  · simp [amplitudeHigh, amplitudeLow, hx, lt_of_not_ge hx]
theorem integrable_amplitudeLow {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : Measurable f) (hf1 : Integrable f μ) (t : ℝ) :
    Integrable (amplitudeLow f t) μ :=
  hf1.indicator (measurableSet_le hf.norm measurable_const)
theorem integrable_amplitudeHigh {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : Measurable f) (hf1 : Integrable f μ) (t : ℝ) :
    Integrable (amplitudeHigh f t) μ :=
  hf1.indicator (measurableSet_lt measurable_const hf.norm)
theorem enorm_amplitudeLow_le {X : Type*} (f : X → ℂ) {t : ℝ} (_ : 0 ≤ t) (x : X) :
    ‖amplitudeLow f t x‖ₑ ≤ ENNReal.ofReal t := by
  by_cases hx : ‖f x‖ ≤ t
  · simpa [amplitudeLow, hx, ← ofReal_norm] using ENNReal.ofReal_le_ofReal hx
  · simp [amplitudeLow, hx]
theorem memLp_amplitudeLow_two {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : Measurable f) (hf1 : Integrable f μ)
    {t : ℝ} (ht : 0 ≤ t) : MemLp (amplitudeLow f t) 2 μ := by
  have hlow := integrable_amplitudeLow hf hf1 t
  have H := eLpNorm_le_of_enorm_bound μ hlow.aestronglyMeasurable
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 2)
    (Filter.Eventually.of_forall (enorm_amplitudeLow_le f ht))
  norm_num only [ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at H
  refine ⟨hlow.1, H.trans_lt ?_⟩
  apply ENNReal.mul_lt_top
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (memLp_one_iff_integrable.mpr hlow).eLpNorm_ne_top
theorem lintegral_amplitudeHigh {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℂ} (hf : Measurable f) (t : ℝ) :
    (∫⁻ x, ‖amplitudeHigh f t x‖ₑ ∂μ) = ∫⁻ x in {x | t < ‖f x‖}, ‖f x‖ₑ ∂μ := by
  rw [← lintegral_indicator (measurableSet_lt measurable_const hf.norm)]
  congr 1
  funext x
  by_cases hx : t < ‖f x‖ <;> simp [amplitudeHigh, hx]
theorem lintegral_amplitudeLow_sq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℂ} (hf : Measurable f) (t : ℝ) :
    (∫⁻ x, ‖amplitudeLow f t x‖ₑ ^ (2 : ℝ) ∂μ) =
      ∫⁻ x in {x | ‖f x‖ ≤ t}, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [← lintegral_indicator (measurableSet_le hf.norm measurable_const)]
  congr 1
  funext x
  by_cases hx : ‖f x‖ ≤ t <;> simp [amplitudeLow, hx]
end OAI.Analysis.Fourier.Restriction
end

section
open _root_.MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
namespace OAI.Analysis.Fourier.Restriction
def amplitudeBand {X : Type*} (f : X → ℂ) (l u : ℝ) : X → ℂ :=
  {x | l < ‖f x‖ ∧ ‖f x‖ ≤ u}.indicator f
theorem amplitudeBand_eq_high_sub_high {X : Type*} (f : X → ℂ)
    {l u : ℝ} (hlu : l ≤ u) (x : X) :
    amplitudeBand f l u x = amplitudeHigh f l x - amplitudeHigh f u x := by
  by_cases hl : l < ‖f x‖
  · by_cases hu : ‖f x‖ ≤ u
    · simp [amplitudeBand, amplitudeHigh, hl, hu, not_lt.mpr hu]
    · simp [amplitudeBand, amplitudeHigh, hl, hu, lt_of_not_ge hu]
  · have hu : ¬ u < ‖f x‖ := fun hu ↦ hl (hlu.trans_lt hu)
    simp [amplitudeBand, amplitudeHigh, hl, hu]
theorem norm_amplitudeBand_le_upper {X : Type*} (f : X → ℂ) (l : ℝ)
    {u : ℝ} (hu : 0 ≤ u) (x : X) : ‖amplitudeBand f l u x‖ ≤ u := by
  by_cases hx : l < ‖f x‖ ∧ ‖f x‖ ≤ u
  · simp [amplitudeBand, hx]
  · simp [amplitudeBand, hx, hu]
theorem amplitudeBand_eq_zero_of_le {X : Type*} (f : X → ℂ) (l u : ℝ)
    {x : X} (hx : ‖f x‖ ≤ l) : amplitudeBand f l u x = 0 := by
  simp [amplitudeBand, not_lt.mpr hx]
theorem sum_amplitudeBand_high {X : Type*} (f : X → ℂ) (a : ℕ → ℝ)
    (ha : Monotone a) (N : ℕ) (x : X) :
    (∑ k ∈ Finset.range N, amplitudeBand f (a k) (a (k + 1)) x) =
      amplitudeHigh f (a 0) x - amplitudeHigh f (a N) x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, amplitudeBand_eq_high_sub_high f (ha (Nat.le_succ N))]
    ring
theorem sum_amplitudeBand_low {X : Type*} (f : X → ℂ) (a : ℕ → ℝ)
    (ha : Antitone a) (N : ℕ) (x : X) :
    (∑ k ∈ Finset.range N, amplitudeBand f (a (k + 1)) (a k) x) =
      amplitudeHigh f (a N) x - amplitudeHigh f (a 0) x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, amplitudeBand_eq_high_sub_high f (ha (Nat.le_succ N))]
    ring
theorem tendsto_amplitudeBand {X : Type*} (f : X → ℂ) (x : X) :
    Tendsto (fun N : ℕ ↦ amplitudeBand f ((1 / 2 : ℝ) ^ N) ((2 : ℝ) ^ N) x)
      atTop (𝓝 (f x)) := by
  by_cases hz : f x = 0
  · have he : (fun N : ℕ ↦ amplitudeBand f ((1 / 2 : ℝ) ^ N) ((2 : ℝ) ^ N) x) =
        (fun _ ↦ 0) := by
      funext N
      simp [amplitudeBand, hz]
    rw [he, hz]
    exact tendsto_const_nhds
  · have hn : 0 < ‖f x‖ := norm_pos_iff.mpr hz
    have hlo : ∀ᶠ N : ℕ in atTop, (1 / 2 : ℝ) ^ N < ‖f x‖ :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).eventually (gt_mem_nhds hn)
    have hhi : ∀ᶠ N : ℕ in atTop, ‖f x‖ ≤ (2 : ℝ) ^ N :=
      (tendsto_atTop.1 (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))) ‖f x‖
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [hlo, hhi] with N hN hN'
    exact (Set.indicator_of_mem (show x ∈ {y | (1 / 2 : ℝ) ^ N < ‖f y‖ ∧
      ‖f y‖ ≤ (2 : ℝ) ^ N} from ⟨hN, hN'⟩) f).symm
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Filter FourierTransform
open scoped ENNReal BigOperators Topology RealInnerProductSpace
namespace OAI.Analysis.Fourier.Restriction
theorem angularFourier_const_mul {n : ℕ} (c : ℂ) (f : Space n → ℂ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ c * f x) ξ = c * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  ring
theorem angularFourier_congr_ae {n : ℕ} {f g : Space n → ℂ}
    (h : f =ᵐ[volume] g) (ξ : Space n) : OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ = OAI.Analysis.Fourier.LocalSmoothing.angularFourier g ξ := by
  apply integral_congr_ae
  filter_upwards [h] with x hx
  simp only [hx]
theorem angularFourier_integrand_integrable {n : ℕ} {f : Space n → ℂ}
    (hf : Integrable f) (ξ : Space n) :
    Integrable (fun x ↦ Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * f x) := by
  have hm : AEStronglyMeasurable
      (fun x : Space n ↦ Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ))) volume :=
    (show Continuous (fun x : Space n ↦
      Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ))) by fun_prop).aestronglyMeasurable
  apply hf.norm.mono' (hm.mul hf.aestronglyMeasurable)
  filter_upwards [] with x
  simp [Complex.norm_exp]
theorem angularFourier_add {n : ℕ} {f g : Space n → ℂ}
    (hf : Integrable f) (hg : Integrable g) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ f x + g x) ξ = OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ + OAI.Analysis.Fourier.LocalSmoothing.angularFourier g ξ := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
  simp_rw [mul_add]
  exact integral_add (angularFourier_integrand_integrable hf ξ)
    (angularFourier_integrand_integrable hg ξ)
theorem angularFourier_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Space n → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i)) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ ∑ i ∈ s, f i x) ξ = ∑ i ∈ s, OAI.Analysis.Fourier.LocalSmoothing.angularFourier (f i) ξ := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum s (fun i hi ↦ angularFourier_integrand_integrable (hf i hi) ξ)
theorem angularFourier_eq_scaled {n : ℕ} (f : Space n → ℂ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ = 𝓕 f ((2 * Real.pi)⁻¹ • ξ) := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  simpa only [smul_smul, mul_inv_cancel₀ hπ, one_smul] using
    OAI.Analysis.Fourier.Wave.angularFourier_scaled f ((2 * Real.pi)⁻¹ • ξ)
theorem continuous_angularFourier {n : ℕ} {f : Space n → ℂ}
    (hf : Integrable f) : Continuous (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) := by
  have hF : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  convert hF.comp (show Continuous (fun ξ : Space n ↦ (2 * Real.pi)⁻¹ • ξ) by fun_prop) using 1
  funext ξ
  exact angularFourier_eq_scaled f ξ
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped Pointwise ENNReal
namespace OAI.Analysis.Fourier.Radial
theorem sphereMeasure_apply_cone {n : ℕ} {s : Set (Space n)} (hs : MeasurableSet s) :
    OAI.Analysis.Fourier.Restriction.sphereMeasure n s = (n : ℝ≥0∞) *
      volume (Ioo (0 : ℝ) 1 • (s ∩ sphere (0 : Space n) 1)) := by
  have he : (Subtype.val : sphere (0 : Space n) 1 → Space n) ''
      ((Subtype.val : sphere (0 : Space n) 1 → Space n) ⁻¹' s) =
      s ∩ sphere (0 : Space n) 1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, y.property⟩
    · rintro ⟨hx, hxS⟩
      exact ⟨⟨x, hxS⟩, hx, rfl⟩
  rw [OAI.Analysis.Fourier.Restriction.sphereMeasure, Measure.map_apply measurable_subtype_coe hs,
    Measure.toSphere_apply' _ (hs.preimage measurable_subtype_coe), he]
  simp [Space]
theorem volume_preimage_orthogonal {n : ℕ} (e : Space n ≃ₗᵢ[ℝ] Space n)
    (s : Set (Space n)) : volume (e ⁻¹' s) = volume s := by
  calc
    _ = (Measure.map e volume) s := (e.toHomeomorph.measurableEmbedding.map_apply _ _).symm
    _ = _ := congrArg (fun μ : Measure (Space n) => μ s) e.measurePreserving.map_eq
theorem orthogonal_preimage_cone {n : ℕ} (e : Space n ≃ₗᵢ[ℝ] Space n)
    (s : Set (Space n)) :
    Ioo (0 : ℝ) 1 • ((e ⁻¹' s) ∩ sphere (0 : Space n) 1) =
      e ⁻¹' (Ioo (0 : ℝ) 1 • (s ∩ sphere (0 : Space n) 1)) := by
  ext x
  constructor
  · rintro ⟨r, hr, y, hy, rfl⟩
    refine ⟨r, hr, e y, ⟨hy.1, ?_⟩, ?_⟩
    · simpa only [mem_sphere, dist_zero_right, e.norm_map] using hy.2
    · simp only [map_smul]
  · rintro ⟨r, hr, y, hy, he⟩
    refine ⟨r, hr, e.symm y, ⟨?_, ?_⟩, ?_⟩
    · simpa only [mem_preimage, e.apply_symm_apply] using hy.1
    · simpa only [mem_sphere, dist_zero_right, e.symm.norm_map] using hy.2
    · apply e.injective
      simpa only [map_smul, e.apply_symm_apply] using he
theorem measurePreserving_sphere_orthogonal {n : ℕ}
    (e : Space n ≃ₗᵢ[ℝ] Space n) :
    MeasurePreserving e (OAI.Analysis.Fourier.Restriction.sphereMeasure n) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  refine ⟨e.continuous.measurable, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply e.continuous.measurable hs,
    sphereMeasure_apply_cone (hs.preimage e.continuous.measurable),
    orthogonal_preimage_cone, volume_preimage_orthogonal, sphereMeasure_apply_cone hs]
end OAI.Analysis.Fourier.Radial
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Filter
open scoped ENNReal
namespace OAI.MeasureTheory.Kakeya
theorem ae_sphereMeasure_norm (n : ℕ) :
    ∀ᵐ ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n, ‖ω‖ = 1 := by
  unfold OAI.Analysis.Fourier.Restriction.sphereMeasure
  apply (ae_map_iff measurable_subtype_coe.aemeasurable
    (isClosed_eq continuous_norm continuous_const).measurableSet).mpr
  exact Eventually.of_forall fun ω ↦ by
    simpa only [Metric.mem_sphere, dist_zero_right] using ω.property
end OAI.MeasureTheory.Kakeya
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Filter
open scoped Topology
namespace OAI.Analysis.Fourier.Radial
def sphereCosineKernel {n : ℕ} (x : Space n) : ℝ :=
  ∫ ω, Real.cos (inner ℝ x ω) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n
def axisSphereCosineKernel {n : ℕ} (v : Space n) (r : ℝ) : ℝ :=
  sphereCosineKernel (r • v)
theorem sphereCosineKernel_orthogonal {n : ℕ}
    (e : Space n ≃ₗᵢ[ℝ] Space n) (x : Space n) :
    sphereCosineKernel (e x) = sphereCosineKernel x := by
  have H := (measurePreserving_sphere_orthogonal e).integral_comp
    e.toHomeomorph.measurableEmbedding (fun ω => Real.cos (inner ℝ (e x) ω))
  simpa only [sphereCosineKernel, e.inner_map_map] using H.symm
theorem sphereCosineKernel_eq_of_norm_eq {n : ℕ} {x y : Space n}
    (h : ‖x‖ = ‖y‖) : sphereCosineKernel x = sphereCosineKernel y := by
  let e : Space n ≃ₗᵢ[ℝ] Space n := (ℝ ∙ (x - y))ᗮ.reflection
  have he : e x = y := Submodule.reflection_sub h
  rw [← he]
  exact (sphereCosineKernel_orthogonal e x).symm
theorem sphereCosineKernel_radial {n : ℕ} {v : Space n} (hv : ‖v‖ = 1)
    (x : Space n) : sphereCosineKernel x = axisSphereCosineKernel v ‖x‖ := by
  apply sphereCosineKernel_eq_of_norm_eq
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x), hv, mul_one]
theorem integrable_sphere_cosine {n : ℕ} (x : Space n) :
    Integrable (fun ω => Real.cos (inner ℝ x ω)) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  apply (integrable_const (μ := OAI.Analysis.Fourier.Restriction.sphereMeasure n) (1 : ℝ)).mono'
    (by fun_prop)
  filter_upwards [] with ω
  exact Real.abs_cos_le_one _
end OAI.Analysis.Fourier.Radial
end

section
open _root_.MeasureTheory Filter
open scoped Topology
namespace OAI.Analysis.Fourier.Radial
theorem hasDerivAt_trigIntegral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w a b : X → ℝ} (hw : Integrable w μ) (ha : Measurable a) (hb : Measurable b)
    {K : ℝ} (hK : ∀ᵐ y ∂μ, |b y| ≤ K)
    {φ ψ : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (ψ t) t) (hψ : Measurable ψ)
    (hφbound : ∀ t, |φ t| ≤ 1) (hψbound : ∀ t, |ψ t| ≤ 1) (x : ℝ) :
    HasDerivAt (fun t => ∫ y, w y * φ (a y + t * b y) ∂μ)
      (∫ y, w y * b y * ψ (a y + x * b y) ∂μ) x := by
  have hφm : Measurable φ := (show Continuous φ from
    (show Differentiable ℝ φ from fun t => (hφ t).differentiableAt).continuous).measurable
  have hm (t : ℝ) : Measurable (fun y => a y + t * b y) := ha.add (hb.const_mul t)
  have hi (t : ℝ) : Integrable (fun y => w y * φ (a y + t * b y)) μ := by
    apply hw.norm.mono' (hw.aestronglyMeasurable.mul ((hφm.comp (hm t)).aestronglyMeasurable))
    filter_upwards [] with y
    change |w y * φ (a y + t * b y)| ≤ |w y|
    rw [abs_mul]
    nlinarith [abs_nonneg (w y), hφbound (a y + t * b y)]
  have hd (t : ℝ) (y : X) : HasDerivAt (fun s => w y * φ (a y + s * b y))
      (w y * b y * ψ (a y + t * b y)) t := by
    have H := ((hφ (a y + t * b y)).comp t
      (((hasDerivAt_id t).mul_const (b y)).const_add (a y))).const_mul (w y)
    change HasDerivAt (fun s => w y * φ (a y + s * b y))
      (w y * (ψ (a y + t * b y) * (1 * b y))) t at H
    convert H using 1 ; ring
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun t y => w y * φ (a y + t * b y))
    (F' := fun t y => w y * b y * ψ (a y + t * b y))
    (s := Set.univ) (Filter.univ_mem : Set.univ ∈ 𝓝 x)
    (Eventually.of_forall fun t => (hi t).aestronglyMeasurable) (hi x)
    ((hw.aestronglyMeasurable.mul hb.aestronglyMeasurable).mul
      (hψ.comp (hm x)).aestronglyMeasurable)
    (bound := fun y => |w y| * K) ?_ (hw.abs.mul_const K)
    (Eventually.of_forall fun y t _ => hd t y)
  · exact H.2
  · filter_upwards [hK] with y hy
    intro t ht
    simp only [Real.norm_eq_abs, abs_mul]
    have hK0 : 0 ≤ K := (abs_nonneg _).trans hy
    calc
      |w y| * |b y| * |ψ (a y + t * b y)| ≤ |w y| * K * 1 := by
        gcongr
        exact hψbound _
      _ = _ := mul_one _
theorem hasDerivAt_cosineIntegral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w a b : X → ℝ} (hw : Integrable w μ) (ha : Measurable a) (hb : Measurable b)
    {K : ℝ} (hK : ∀ᵐ y ∂μ, |b y| ≤ K) (x : ℝ) :
    HasDerivAt (fun t => ∫ y, w y * Real.cos (a y + t * b y) ∂μ)
      (∫ y, -(w y * b y * Real.sin (a y + x * b y)) ∂μ) x := by
  convert hasDerivAt_trigIntegral hw ha hb hK Real.hasDerivAt_cos
    Real.measurable_sin.neg Real.abs_cos_le_one
    (fun t => by simpa only [abs_neg] using Real.abs_sin_le_one t) x using 1
  congr 1
  funext y
  ring
theorem hasDerivAt_sineIntegral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w a b : X → ℝ} (hw : Integrable w μ) (ha : Measurable a) (hb : Measurable b)
    {K : ℝ} (hK : ∀ᵐ y ∂μ, |b y| ≤ K) (x : ℝ) :
    HasDerivAt (fun t => ∫ y, w y * Real.sin (a y + t * b y) ∂μ)
      (∫ y, w y * b y * Real.cos (a y + x * b y) ∂μ) x :=
  hasDerivAt_trigIntegral hw ha hb hK Real.hasDerivAt_sin
    Real.measurable_cos Real.abs_sin_le_one Real.abs_cos_le_one x
end OAI.Analysis.Fourier.Radial
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Filter
open scoped Topology
namespace OAI.Analysis.Fourier.Radial
theorem ae_sphere_inner_bound {n : ℕ} (v : Space n) :
    ∀ᵐ ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n, |inner ℝ v ω| ≤ ‖v‖ := by
  filter_upwards [OAI.MeasureTheory.Kakeya.ae_sphereMeasure_norm n] with ω hω
  simpa only [hω, mul_one] using abs_real_inner_le_norm v ω
theorem integrable_sphere_inner {n : ℕ} (v : Space n) :
    Integrable (fun ω => inner ℝ v ω) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  apply (integrable_const (μ := OAI.Analysis.Fourier.Restriction.sphereMeasure n) ‖v‖).mono' (by fun_prop)
  exact ae_sphere_inner_bound v
def sphereCosineLineDeriv {n : ℕ} (x v : Space n) (t : ℝ) : ℝ :=
  ∫ ω, -(inner ℝ v ω) * Real.sin (inner ℝ (x + t • v) ω) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n
def sphereCosineLineSecond {n : ℕ} (x v : Space n) (t : ℝ) : ℝ :=
  ∫ ω, -(inner ℝ v ω) ^ 2 * Real.cos (inner ℝ (x + t • v) ω) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n
theorem hasDerivAt_sphereCosineLine {n : ℕ} (x v : Space n) (t : ℝ) :
    HasDerivAt (fun s => sphereCosineKernel (x + s • v)) (sphereCosineLineDeriv x v t) t := by
  have H := hasDerivAt_cosineIntegral
    (w := fun _ : Space n => (1 : ℝ))
    (a := fun ω => inner ℝ x ω) (b := fun ω => inner ℝ v ω)
    (integrable_const _) (by fun_prop) (by fun_prop) (ae_sphere_inner_bound v) t
  simpa only [sphereCosineKernel, sphereCosineLineDeriv, one_mul, neg_mul,
    inner_add_left, real_inner_smul_left] using H
theorem hasDerivAt_sphereCosineLineDeriv {n : ℕ} (x v : Space n) (t : ℝ) :
    HasDerivAt (sphereCosineLineDeriv x v) (sphereCosineLineSecond x v t) t := by
  have H := hasDerivAt_sineIntegral (integrable_sphere_inner v).neg
    (a := fun ω => inner ℝ x ω) (b := fun ω => inner ℝ v ω)
    (by fun_prop) (by fun_prop) (ae_sphere_inner_bound v) t
  convert H using 1
  · funext s
    simp only [sphereCosineLineDeriv, inner_add_left, real_inner_smul_left, Pi.neg_apply]
  · apply integral_congr_ae
    filter_upwards [] with ω
    simp only [inner_add_left, real_inner_smul_left, Pi.neg_apply]
    ring
theorem hasDerivAt_axisSphereCosineKernel {n : ℕ} (v : Space n) (t : ℝ) :
    HasDerivAt (axisSphereCosineKernel v) (sphereCosineLineDeriv 0 v t) t := by
  change HasDerivAt (fun s => sphereCosineKernel (s • v)) _ t
  simpa only [zero_add] using hasDerivAt_sphereCosineLine 0 v t
end OAI.Analysis.Fourier.Radial
end

section
open scoped Topology
namespace OAI.Analysis.Fourier.Radial
def radialTransverseCurve (r t : ℝ) : ℝ := Real.sqrt (r ^ 2 + t ^ 2)
theorem radialTransverseCurve_pos {r : ℝ} (hr : 0 < r) (t : ℝ) :
    0 < radialTransverseCurve r t := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg t])
theorem radialTransverseCurve_zero {r : ℝ} (hr : 0 < r) :
    radialTransverseCurve r 0 = r := by
  simp only [radialTransverseCurve, sq, zero_mul, add_zero, Real.sqrt_mul_self hr.le]
theorem hasDerivAt_radialTransverseCurve {r : ℝ} (hr : 0 < r) (t : ℝ) :
    HasDerivAt (radialTransverseCurve r) (t / radialTransverseCurve r t) t := by
  have H := (((hasDerivAt_id t).pow 2).const_add (r ^ 2)).sqrt
    (by nlinarith [sq_nonneg t] : r ^ 2 + t ^ 2 ≠ 0)
  unfold radialTransverseCurve
  convert H using 1
  · rfl
  · change t / Real.sqrt (r ^ 2 + t ^ 2) =
      (2 : ℝ) * t ^ (2 - 1 : ℕ) * 1 / (2 * Real.sqrt (r ^ 2 + t ^ 2))
    norm_num
    ring
theorem hasDerivAt_radialTransverseSlope {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => t / radialTransverseCurve r t) (1 / r) 0 := by
  have H := (hasDerivAt_id (0 : ℝ)).div (hasDerivAt_radialTransverseCurve hr 0)
    (radialTransverseCurve_pos hr 0).ne'
  change HasDerivAt (fun t => t / radialTransverseCurve r t)
    ((1 * radialTransverseCurve r 0 - 0 * (0 / radialTransverseCurve r 0)) /
      radialTransverseCurve r 0 ^ 2) 0 at H
  convert H using 1
  rw [radialTransverseCurve_zero hr]
  field_simp
  ; ring
theorem hasDerivAt_radialTransverseSecond {r h : ℝ} {g : ℝ → ℝ}
    (hr : 0 < r) (hg : HasDerivAt g h r) :
    HasDerivAt (fun t => g (radialTransverseCurve r t) * (t / radialTransverseCurve r t))
      (g r / r) 0 := by
  have hq : HasDerivAt (radialTransverseCurve r) 0 0 := by
    simpa only [zero_div] using hasDerivAt_radialTransverseCurve hr 0
  have hgq : HasDerivAt (fun t => g (radialTransverseCurve r t)) 0 0 := by
    have hg' : HasDerivAt g h (radialTransverseCurve r 0) := by
      simpa only [radialTransverseCurve_zero hr] using hg
    have H := hg'.comp 0 hq
    simpa only [radialTransverseCurve_zero hr, mul_zero, Function.comp_def] using H
  have H := hgq.mul (hasDerivAt_radialTransverseSlope hr)
  change HasDerivAt (fun t => g (radialTransverseCurve r t) * (t / radialTransverseCurve r t))
    (0 * (0 / radialTransverseCurve r 0) + g (radialTransverseCurve r 0) * (1 / r)) 0 at H
  simpa only [zero_mul, add_zero, zero_div, radialTransverseCurve_zero hr,
    zero_add, mul_one_div] using H
end OAI.Analysis.Fourier.Radial
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Filter
open scoped Topology
namespace OAI.Analysis.Fourier.Radial
theorem norm_orthogonal_line {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v w : E} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : inner ℝ v w = 0) (r t : ℝ) :
    ‖r • v + t • w‖ = radialTransverseCurve r t := by
  have H : ‖r • v + t • w‖ ^ 2 = r ^ 2 + t ^ 2 := by
    rw [norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, hv, hw, mul_one,
      real_inner_smul_left, real_inner_smul_right, hvw, mul_zero, add_zero,
      sq_abs]
  calc
    _ = Real.sqrt (‖r • v + t • w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = radialTransverseCurve r t := congrArg Real.sqrt H
theorem sphereCosine_transverse_deriv {n : ℕ} {v w : Space n}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : inner ℝ v w = 0)
    {r : ℝ} (hr : 0 < r) (t : ℝ) :
    sphereCosineLineDeriv (r • v) w t =
      sphereCosineLineDeriv 0 v (radialTransverseCurve r t) *
        (t / radialTransverseCurve r t) := by
  have H := (hasDerivAt_axisSphereCosineKernel v (radialTransverseCurve r t)).comp t
    (hasDerivAt_radialTransverseCurve hr t)
  have Heq : (fun s => sphereCosineKernel (r • v + s • w)) =
      (fun s => axisSphereCosineKernel v (radialTransverseCurve r s)) := by
    funext s
    rw [sphereCosineKernel_radial hv, norm_orthogonal_line hv hw hvw]
  apply (hasDerivAt_sphereCosineLine (r • v) w t).unique
  rw [Heq]
  exact H
theorem sphereCosine_transverse_second {n : ℕ} {v w : Space n}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : inner ℝ v w = 0)
    {r : ℝ} (hr : 0 < r) :
    sphereCosineLineSecond (r • v) w 0 = sphereCosineLineDeriv 0 v r / r := by
  have H := hasDerivAt_radialTransverseSecond hr
    (hasDerivAt_sphereCosineLineDeriv 0 v r)
  apply (hasDerivAt_sphereCosineLineDeriv (r • v) w 0).unique
  have Heq : sphereCosineLineDeriv (r • v) w =
      (fun t => sphereCosineLineDeriv 0 v (radialTransverseCurve r t) *
        (t / radialTransverseCurve r t)) := by
    funext t
    exact sphereCosine_transverse_deriv hv hw hvw hr t
  rw [Heq]
  exact H
end OAI.Analysis.Fourier.Radial
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Filter
open scoped Topology
namespace OAI.Analysis.Fourier.Radial
theorem integrable_sphereCosine_second {n : ℕ} (x v : Space n) :
    Integrable (fun ω => -(inner ℝ v ω) ^ 2 * Real.cos (inner ℝ x ω))
      (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  apply (integrable_const (μ := OAI.Analysis.Fourier.Restriction.sphereMeasure n) (‖v‖ ^ 2)).mono'
    (by fun_prop)
  filter_upwards [ae_sphere_inner_bound v] with ω hω
  simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_pow]
  calc
    _ ≤ ‖v‖ ^ 2 * 1 := mul_le_mul (by gcongr) (Real.abs_cos_le_one _)
      (abs_nonneg _) (sq_nonneg _)
    _ = _ := mul_one _
theorem sum_sphereCosineLineSecond {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (Space n)) (x : Space n) :
    ∑ j, sphereCosineLineSecond x (b j) 0 = -sphereCosineKernel x := by
  simp only [sphereCosineLineSecond, zero_smul, add_zero]
  rw [← MeasureTheory.integral_finsetSum _ (fun j _ => integrable_sphereCosine_second x (b j))]
  calc
    _ = ∫ ω, -Real.cos (inner ℝ x ω) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
      apply integral_congr_ae
      filter_upwards [OAI.MeasureTheory.Kakeya.ae_sphereMeasure_norm n] with ω hω
      rw [← Finset.sum_mul, Finset.sum_neg_distrib, b.sum_sq_inner_right, hω]
      ring
    _ = -sphereCosineKernel x := integral_neg _
theorem sphereCosineLineSecond_axis {n : ℕ} (v : Space n) (r : ℝ) :
    sphereCosineLineSecond (r • v) v 0 = sphereCosineLineSecond 0 v r := by
  simp only [sphereCosineLineSecond, zero_smul, add_zero, zero_add]
theorem sphereCosine_bessel_equation {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (Space n)) (i : Fin n)
    {r : ℝ} (hr : 0 < r) :
    sphereCosineLineSecond 0 (b i) r =
      -((n : ℝ) - 1) / r * sphereCosineLineDeriv 0 (b i) r -
        axisSphereCosineKernel (b i) r := by
  have H := sum_sphereCosineLineSecond b (r • b i)
  have heq (j : Fin n) : sphereCosineLineSecond (r • b i) (b j) 0 =
      sphereCosineLineDeriv 0 (b i) r / r +
        if j = i then sphereCosineLineSecond 0 (b i) r -
          sphereCosineLineDeriv 0 (b i) r / r else 0 := by
    by_cases hji : j = i
    · subst j
      rw [sphereCosineLineSecond_axis, if_pos rfl]
      ring
    · rw [if_neg hji, add_zero]
      exact sphereCosine_transverse_second (b.norm_eq_one i) (b.norm_eq_one j)
        (b.inner_eq_zero (Ne.symm hji)) hr
  simp_rw [heq] at H
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at H
  change _ = -axisSphereCosineKernel (b i) r at H
  linear_combination H
theorem hasDerivAt_sphereCosine_bessel {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (Space n)) (i : Fin n)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (sphereCosineLineDeriv 0 (b i))
      (-((n : ℝ) - 1) / r * sphereCosineLineDeriv 0 (b i) r -
        axisSphereCosineKernel (b i) r) r := by
  rw [← sphereCosine_bessel_equation b i hr]
  exact hasDerivAt_sphereCosineLineDeriv 0 (b i) r
end OAI.Analysis.Fourier.Radial
end

section
open Set Filter
open scoped Topology
namespace OAI.Analysis.Fourier.Radial
def oscillatorEnergy (u v : ℝ → ℝ) (t : ℝ) : ℝ := u t ^ 2 + v t ^ 2
def outgoingCosine (u v : ℝ → ℝ) (t : ℝ) : ℝ :=
  u t * Real.cos t - v t * Real.sin t
def outgoingSine (u v : ℝ → ℝ) (t : ℝ) : ℝ :=
  u t * Real.sin t + v t * Real.cos t
theorem hasDerivAt_oscillatorEnergy {u v : ℝ → ℝ} {κ t : ℝ}
    (hu : HasDerivAt u (v t) t)
    (hv : HasDerivAt v ((κ / t ^ 2 - 1) * u t) t) :
    HasDerivAt (oscillatorEnergy u v) (2 * κ / t ^ 2 * u t * v t) t := by
  unfold oscillatorEnergy
  convert! (hu.pow 2).add (hv.pow 2) using 1 ; ring
theorem oscillatorEnergy_deriv_bound (κ t U V : ℝ) :
    |2 * κ / t ^ 2 * U * V| ≤ |κ| / t ^ 2 * (U ^ 2 + V ^ 2) := by
  have h : |2 * U * V| ≤ U ^ 2 + V ^ 2 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (U - V), sq_nonneg (U + V)]
  calc
    _ = |κ| / t ^ 2 * |2 * U * V| := by
      rw [show 2 * κ / t ^ 2 * U * V = (κ / t ^ 2) * (2 * U * V) by ring,
        abs_mul, abs_div, abs_of_nonneg (sq_nonneg t)]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
theorem hasDerivAt_outgoingCosine {u v : ℝ → ℝ} {κ t : ℝ}
    (hu : HasDerivAt u (v t) t)
    (hv : HasDerivAt v ((κ / t ^ 2 - 1) * u t) t) :
    HasDerivAt (outgoingCosine u v) (-κ / t ^ 2 * u t * Real.sin t) t := by
  unfold outgoingCosine
  convert! (hu.mul (Real.hasDerivAt_cos t)).sub (hv.mul (Real.hasDerivAt_sin t)) using 1 ; ring
theorem hasDerivAt_outgoingSine {u v : ℝ → ℝ} {κ t : ℝ}
    (hu : HasDerivAt u (v t) t)
    (hv : HasDerivAt v ((κ / t ^ 2 - 1) * u t) t) :
    HasDerivAt (outgoingSine u v) (κ / t ^ 2 * u t * Real.cos t) t := by
  unfold outgoingSine
  convert! (hu.mul (Real.hasDerivAt_sin t)).add (hv.mul (Real.hasDerivAt_cos t)) using 1 ; ring
theorem outgoing_energy (u v : ℝ → ℝ) (t : ℝ) :
    outgoingCosine u v t ^ 2 + outgoingSine u v t ^ 2 = oscillatorEnergy u v t := by
  have h := Real.sin_sq_add_cos_sq t
  dsimp [outgoingCosine, outgoingSine, oscillatorEnergy]
  nlinarith [sq_nonneg (u t), sq_nonneg (v t)]
theorem outgoing_reconstruct (u v : ℝ → ℝ) (t : ℝ) :
    u t = outgoingCosine u v t * Real.cos t + outgoingSine u v t * Real.sin t ∧
    v t = -outgoingCosine u v t * Real.sin t + outgoingSine u v t * Real.cos t := by
  have h := Real.sin_sq_add_cos_sq t
  have hU := congrArg (fun z => u t * z) h
  have hV := congrArg (fun z => v t * z) h
  dsimp [outgoingCosine, outgoingSine]
  constructor <;> nlinarith [hU, hV]
theorem hasDerivAt_exp_inv_mul {F : ℝ → ℝ} {d t : ℝ}
    (hF : HasDerivAt F d t) (ht : t ≠ 0) (c : ℝ) :
    HasDerivAt (fun r => Real.exp (c / r) * F r)
      (Real.exp (c / t) * (d - c / t ^ 2 * F t)) t := by
  have hq := (hasDerivAt_const t c).div (hasDerivAt_id t) ht
  change HasDerivAt (fun r : ℝ => c / r) ((0 * t - c * 1) / t ^ 2) t at hq
  have H := hq.exp.mul hF
  change HasDerivAt (fun r => Real.exp (c / r) * F r)
    ((Real.exp (c / t) * ((0 * t - c * 1) / t ^ 2)) * F t + Real.exp (c / t) * d) t at H
  convert H using 1 ; ring
theorem inverseSquare_energy_bounds {F d : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hF : ∀ t, 1 ≤ t → HasDerivAt F (d t) t)
    (hpos : ∀ t, 1 ≤ t → 0 ≤ F t)
    (hd : ∀ t, 1 ≤ t → |d t| ≤ c / t ^ 2 * F t) :
    ∀ r, 1 ≤ r → Real.exp (-c) * F 1 ≤ F r ∧ F r ≤ Real.exp c * F 1 := by
  let P := fun r => Real.exp (c / r) * F r
  let Q := fun r => Real.exp (-c / r) * F r
  have hP (r : ℝ) (hr : 1 ≤ r) :=
    hasDerivAt_exp_inv_mul (hF r hr) (by linarith : r ≠ 0) c
  have hQ (r : ℝ) (hr : 1 ≤ r) :=
    hasDerivAt_exp_inv_mul (hF r hr) (by linarith : r ≠ 0) (-c)
  have hpm : AntitoneOn P (Ici 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun r hr => (hP r hr).continuousAt.continuousWithinAt)
    · intro r hr
      rw [interior_Ici] at hr
      exact (hP r hr.le).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      rw [(hP r hr.le).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr ((le_abs_self _).trans (hd r hr.le)))
  have hqm : MonotoneOn Q (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun r hr => (hQ r hr).continuousAt.continuousWithinAt)
    · intro r hr
      rw [interior_Ici] at hr
      exact (hQ r hr.le).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      rw [(hQ r hr.le).deriv]
      apply mul_nonneg (Real.exp_pos _).le
      have H := (neg_le_abs (d r)).trans (hd r hr.le)
      simp only [neg_div, neg_mul, sub_neg_eq_add]
      linarith
  intro r hr
  have hrp : 0 < r := by linarith
  have HP : P r ≤ Real.exp c * F 1 := by simpa [P] using hpm (by simp) hr hr
  have HQ : Real.exp (-c) * F 1 ≤ Q r := by simpa [Q] using hqm (by simp) hr hr
  constructor
  · apply HQ.trans
    have he : Real.exp (-c / r) ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hrp.le)
    dsimp [Q]
    nlinarith [hpos r hr]
  · apply le_trans _ HP
    have he : 1 ≤ Real.exp (c / r) := Real.one_le_exp_iff.mpr (div_nonneg hc hrp.le)
    dsimp [P]
    nlinarith [hpos r hr]
theorem oscillatorEnergy_bounds {u v : ℝ → ℝ} {κ : ℝ}
    (hu : ∀ t, 1 ≤ t → HasDerivAt u (v t) t)
    (hv : ∀ t, 1 ≤ t → HasDerivAt v ((κ / t ^ 2 - 1) * u t) t) :
    ∀ r, 1 ≤ r →
      Real.exp (-|κ|) * oscillatorEnergy u v 1 ≤ oscillatorEnergy u v r ∧
      oscillatorEnergy u v r ≤ Real.exp |κ| * oscillatorEnergy u v 1 := by
  apply inverseSquare_energy_bounds (abs_nonneg κ)
  · intro t ht
    exact hasDerivAt_oscillatorEnergy (hu t ht) (hv t ht)
  · intro t ht
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  · intro t ht
    exact oscillatorEnergy_deriv_bound κ t (u t) (v t)
end OAI.Analysis.Fourier.Radial
end

section
open _root_.MeasureTheory Set Filter
open scoped Topology
namespace OAI.Analysis.Fourier.Radial
theorem integrable_inverseSquare {r : ℝ} (hr : 0 < r) (C : ℝ) :
    IntegrableOn (fun t : ℝ => C / t ^ 2) (Ioi r) := by
  have hi := (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hr).const_mul C
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := hr.trans ht
  rw [Real.rpow_neg ht0.le, Real.rpow_two]
  rfl
theorem integral_inverseSquare {r : ℝ} (hr : 0 < r) (C : ℝ) :
    (∫ t in Ioi r, C / t ^ 2) = C / r := by
  have hd : ∀ t ∈ Ici r, HasDerivAt (fun s : ℝ => -C / s) (C / t ^ 2) t := by
    intro t ht
    have ht0 : t ≠ 0 := (hr.trans_le ht).ne'
    have H := (hasDerivAt_const t (-C)).div (hasDerivAt_id t) ht0
    change HasDerivAt (fun s : ℝ => -C / s) ((0 * t - -C * 1) / t ^ 2) t at H
    convert H using 1 ; ring
  have ht : Tendsto (fun t : ℝ => -C / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have H := integral_Ioi_of_hasDerivAt_of_tendsto' hd (integrable_inverseSquare hr C) ht
  simpa only [zero_sub, neg_div, neg_neg] using H
theorem inverseSquare_derivative_limit {F d : ℝ → ℝ} {C : ℝ}
    (_ : 0 ≤ C) (hdc : ContinuousOn d (Ici 1))
    (hd : ∀ t, 1 ≤ t → HasDerivAt F (d t) t)
    (hb : ∀ t, 1 ≤ t → |d t| ≤ C / t ^ 2) :
    ∃ L : ℝ, Tendsto F atTop (𝓝 L) ∧ ∀ r, 1 ≤ r → |F r - L| ≤ C / r := by
  have hi : IntegrableOn d (Ioi 1) := by
    apply (integrable_inverseSquare (by norm_num : (0 : ℝ) < 1) C).mono'
      ((hdc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hb t ht.le
  have hlim : Tendsto F atTop (𝓝 (limUnder atTop F)) :=
    tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (fun t ht => hd t ht.le) hi
  refine ⟨limUnder atTop F, hlim, ?_⟩
  intro r hr
  have hir : IntegrableOn d (Ioi r) := hi.mono_set (Ioi_subset_Ioi hr)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t (ht : t ∈ Ici r) => hd t (hr.trans ht)) hir hlim
  calc
    |F r - limUnder atTop F| = |∫ t in Ioi r, d t| := by rw [he, abs_sub_comm]
    _ ≤ ∫ t in Ioi r, |d t| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := volume.restrict (Ioi r)) d
    _ ≤ ∫ t in Ioi r, C / t ^ 2 := by
      apply integral_mono_ae hir.abs (integrable_inverseSquare (by linarith) C)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hb t (hr.trans ht.le)
    _ = C / r := integral_inverseSquare (by linarith) C
end OAI.Analysis.Fourier.Radial
end

section
open Set Filter
open scoped Topology
namespace OAI.Analysis.Fourier.Radial
theorem oscillator_uniform_bound {u v : ℝ → ℝ} {κ : ℝ}
    (hu : ∀ t, 1 ≤ t → HasDerivAt u (v t) t)
    (hv : ∀ t, 1 ≤ t → HasDerivAt v ((κ / t ^ 2 - 1) * u t) t) :
    ∃ B : ℝ, 0 < B ∧ ∀ t, 1 ≤ t → |u t| ≤ B ∧ |v t| ≤ B := by
  let M := Real.exp |κ| * oscillatorEnergy u v 1
  have hM : 0 ≤ M := mul_nonneg (Real.exp_pos _).le (by
    exact add_nonneg (sq_nonneg _) (sq_nonneg _))
  refine ⟨M + 1, by linarith, ?_⟩
  intro t ht
  have H : u t ^ 2 + v t ^ 2 ≤ M := (oscillatorEnergy_bounds hu hv t ht).2
  constructor
  · nlinarith [sq_nonneg (v t), sq_nonneg M, sq_abs (u t), abs_nonneg (u t)]
  · nlinarith [sq_nonneg (u t), sq_nonneg M, sq_abs (v t), abs_nonneg (v t)]
theorem abs_inverseSquare_trig_mul_le {κ t U B h : ℝ}
    (hU : |U| ≤ B) (hh : |h| ≤ 1) :
    |κ / t ^ 2 * U * h| ≤ |κ| * B / t ^ 2 := by
  have hB : 0 ≤ B := (abs_nonneg U).trans hU
  rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (sq_nonneg t)]
  calc
    _ ≤ (|κ| / t ^ 2) * B * 1 := by gcongr
    _ = _ := by ring
theorem two_trig_errors_le {a b c s D : ℝ} (ha : |a| ≤ D) (hb : |b| ≤ D)
    (hc : |c| ≤ 1) (hs : |s| ≤ 1) : |a * c + b * s| ≤ 2 * D := by
  have hD : 0 ≤ D := (abs_nonneg a).trans ha
  calc
    _ ≤ |a * c| + |b * s| := abs_add_le _ _
    _ = |a| * |c| + |b| * |s| := by rw [abs_mul, abs_mul]
    _ ≤ D * 1 + D * 1 := by gcongr
    _ = _ := by ring
theorem oscillator_asymptotic {u v : ℝ → ℝ} {κ : ℝ}
    (hu : ∀ t, 1 ≤ t → HasDerivAt u (v t) t)
    (hv : ∀ t, 1 ≤ t → HasDerivAt v ((κ / t ^ 2 - 1) * u t) t)
    (hne : 0 < oscillatorEnergy u v 1) :
    ∃ A B C : ℝ, 0 ≤ C ∧ 0 < A ^ 2 + B ^ 2 ∧ ∀ r, 1 ≤ r →
      |u r - (A * Real.cos r + B * Real.sin r)| ≤ C / r ∧
      |v r - (-A * Real.sin r + B * Real.cos r)| ≤ C / r := by
  obtain ⟨K, hK, hbound⟩ := oscillator_uniform_bound hu hv
  let D := |κ| * K
  have hD : 0 ≤ D := mul_nonneg (abs_nonneg _) hK.le
  have huc : ContinuousOn u (Ici 1) := fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have hdiv : ContinuousOn (fun t : ℝ => κ / t ^ 2) (Ici 1) :=
    continuousOn_const.div (continuousOn_id.pow 2) (by
      intro t ht
      exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le zero_lt_one ht)))
  have hca : ContinuousOn (fun t : ℝ => -κ / t ^ 2 * u t * Real.sin t) (Ici 1) := by
    have H := ((hdiv.neg).mul huc).mul Real.continuous_sin.continuousOn
    change ContinuousOn (fun t : ℝ => -(κ / t ^ 2) * u t * Real.sin t) (Ici 1) at H
    simpa only [neg_div] using H
  have hcb : ContinuousOn (fun t : ℝ => κ / t ^ 2 * u t * Real.cos t) (Ici 1) :=
    (hdiv.mul huc).mul Real.continuous_cos.continuousOn
  obtain ⟨A, hA, hAe⟩ := inverseSquare_derivative_limit hD hca
    (fun t ht => hasDerivAt_outgoingCosine (hu t ht) (hv t ht)) (by
      intro t ht
      simpa only [abs_neg] using abs_inverseSquare_trig_mul_le (κ := -κ)
        (hbound t ht).1 (Real.abs_sin_le_one t))
  obtain ⟨B, hB, hBe⟩ := inverseSquare_derivative_limit hD hcb
    (fun t ht => hasDerivAt_outgoingSine (hu t ht) (hv t ht)) (by
      intro t ht
      exact abs_inverseSquare_trig_mul_le (hbound t ht).1 (Real.abs_cos_le_one t))
  have hn : Real.exp (-|κ|) * oscillatorEnergy u v 1 ≤ A ^ 2 + B ^ 2 := by
    apply ge_of_tendsto ((hA.pow 2).add (hB.pow 2))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [outgoing_energy]
    exact (oscillatorEnergy_bounds hu hv t ht).1
  refine ⟨A, B, 2 * D, by positivity, (mul_pos (Real.exp_pos _) hne).trans_le hn, ?_⟩
  intro r hr
  obtain ⟨hur, hvr⟩ := outgoing_reconstruct u v r
  constructor
  · have he : u r - (A * Real.cos r + B * Real.sin r) =
        (outgoingCosine u v r - A) * Real.cos r + (outgoingSine u v r - B) * Real.sin r := by
      rw [hur]
      ring
    rw [he]
    simpa only [mul_div_assoc] using two_trig_errors_le (hAe r hr) (hBe r hr)
      (Real.abs_cos_le_one r) (Real.abs_sin_le_one r)
  · have he : v r - (-A * Real.sin r + B * Real.cos r) =
        (outgoingCosine u v r - A) * (-Real.sin r) + (outgoingSine u v r - B) * Real.cos r := by
      rw [hvr]
      ring
    rw [he]
    simpa only [mul_div_assoc] using two_trig_errors_le (hAe r hr) (hBe r hr)
      (by simpa only [abs_neg] using Real.abs_sin_le_one r) (Real.abs_cos_le_one r)
end OAI.Analysis.Fourier.Radial
end

section
open Set Filter
open scoped Topology
namespace OAI.Analysis.Fourier.Radial
def besselNormalize (m : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := t ^ m * f t
def besselNormalizeDeriv (m : ℝ) (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  t ^ m * g t + m * t ^ (m - 1) * f t
theorem hasDerivAt_besselNormalize {m t : ℝ} {f g : ℝ → ℝ}
    (ht : 0 < t) (hf : HasDerivAt f (g t) t) :
    HasDerivAt (besselNormalize m f) (besselNormalizeDeriv m f g t) t := by
  have hp : HasDerivAt (fun r : ℝ => r ^ m) (m * t ^ (m - 1)) t := by
    simpa using (hasDerivAt_id t).rpow_const (p := m) (Or.inl ht.ne')
  unfold besselNormalize besselNormalizeDeriv
  convert! hp.mul hf using 1 ; ring
theorem hasDerivAt_besselNormalizeDeriv {m t : ℝ} {f g : ℝ → ℝ}
    (ht : 0 < t) (hf : HasDerivAt f (g t) t)
    (hg : HasDerivAt g (-2 * m / t * g t - f t) t) :
    HasDerivAt (besselNormalizeDeriv m f g)
      ((m * (m - 1) / t ^ 2 - 1) * besselNormalize m f t) t := by
  have hp (a : ℝ) : HasDerivAt (fun r : ℝ => r ^ a) (a * t ^ (a - 1)) t := by
    simpa using (hasDerivAt_id t).rpow_const (p := a) (Or.inl ht.ne')
  have H := ((hp m).mul hg).add (((hp (m - 1)).mul hf).const_mul m)
  have h1 : t ^ (m - 1) = t ^ m / t := by rw [Real.rpow_sub ht, Real.rpow_one]
  have h2 : t ^ (m - 1 - 1) = t ^ m / t ^ 2 := by
    rw [show m - 1 - 1 = m - 2 by ring, Real.rpow_sub ht, Real.rpow_two]
  unfold besselNormalize besselNormalizeDeriv
  convert! H using 1
  · funext r
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  · rw [h1, h2]
    field_simp
    ; ring
theorem bessel_normalized_asymptotic {m : ℝ} {f g : ℝ → ℝ}
    (hf : ∀ t, 1 ≤ t → HasDerivAt f (g t) t)
    (hg : ∀ t, 1 ≤ t → HasDerivAt g (-2 * m / t * g t - f t) t)
    (hne : f 1 ≠ 0 ∨ g 1 ≠ 0) :
    ∃ A B C : ℝ, 0 ≤ C ∧ 0 < A ^ 2 + B ^ 2 ∧ ∀ r, 1 ≤ r →
      |r ^ m * f r - (A * Real.cos r + B * Real.sin r)| ≤ C / r ∧
      |r ^ m * g r + m * r ^ (m - 1) * f r -
        (-A * Real.sin r + B * Real.cos r)| ≤ C / r := by
  apply oscillator_asymptotic
    (fun t ht => hasDerivAt_besselNormalize (by linarith) (hf t ht))
    (fun t ht => hasDerivAt_besselNormalizeDeriv (by linarith) (hf t ht) (hg t ht))
  simp only [oscillatorEnergy, besselNormalize, besselNormalizeDeriv, Real.one_rpow, one_mul]
  rcases hne with h | h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  · by_cases h0 : f 1 = 0
    · simp only [h0, mul_zero, add_zero, zero_pow two_ne_zero, zero_add]
      exact sq_pos_of_ne_zero h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
end OAI.Analysis.Fourier.Radial
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Filter
open scoped ENNReal
namespace OAI.MeasureTheory.Kakeya
def packetCap {n : ℕ} (δ : ℝ) (v : Space n) : Set (Space n) :=
  {ω | ‖ω‖ = 1 ∧ ‖ω - v‖ ≤ δ / 32}
theorem measurableSet_packetCap {n : ℕ} (δ : ℝ) (v : Space n) :
    MeasurableSet (packetCap δ v) := by
  have hc : Continuous (fun ω : Space n ↦ ‖ω - v‖) := by fun_prop
  exact (isClosed_eq continuous_norm continuous_const).measurableSet.inter
    (isClosed_le hc continuous_const).measurableSet
end OAI.MeasureTheory.Kakeya
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal Pointwise
namespace OAI.Analysis.Fourier.Restriction
theorem sphereMeasure_packetCap {n : ℕ} (δ : ℝ) (v : Space n) :
    OAI.Analysis.Fourier.Restriction.sphereMeasure n (OAI.MeasureTheory.Kakeya.packetCap δ v) =
      (n : ℝ≥0∞) * volume (Ioo (0 : ℝ) 1 • OAI.MeasureTheory.Kakeya.packetCap δ v) := by
  have himage : (Subtype.val : sphere (0 : Space n) 1 → Space n) ''
      ((Subtype.val : sphere (0 : Space n) 1 → Space n) ⁻¹' OAI.MeasureTheory.Kakeya.packetCap δ v) =
      OAI.MeasureTheory.Kakeya.packetCap δ v := by
    apply Subset.antisymm
    · rintro x ⟨y, hy, rfl⟩
      exact hy
    · intro x hx
      refine ⟨⟨x, ?_⟩, hx, rfl⟩
      simpa only [mem_sphere, dist_zero_right] using hx.1
  rw [OAI.Analysis.Fourier.Restriction.sphereMeasure, Measure.map_apply measurable_subtype_coe (OAI.MeasureTheory.Kakeya.measurableSet_packetCap δ v),
    Measure.toSphere_apply' _ ((OAI.MeasureTheory.Kakeya.measurableSet_packetCap δ v).preimage measurable_subtype_coe),
    himage]
  simp [Space]
theorem norm_normalize_sub_unit_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x v : E} (hx : x ≠ 0) (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r) :
    r * ‖‖x‖⁻¹ • x - v‖ ≤ 2 * ‖x - r • v‖ := by
  let u : E := ‖x‖⁻¹ • x
  have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hxnorm]
  have hux : ‖x‖ • u = x := by simp [u, smul_smul, hxnorm]
  have hid : r • (u - v) = (r - ‖x‖) • u + (x - r • v) := by
    rw [sub_smul, hux, smul_sub]
    abel
  have hnormrv : ‖r • v‖ = r := by simp [norm_smul, hv, abs_of_pos hr]
  have hrev : |r - ‖x‖| ≤ ‖x - r • v‖ := by
    simpa only [hnormrv, norm_sub_rev] using abs_norm_sub_norm_le (r • v) x
  calc
    r * ‖‖x‖⁻¹ • x - v‖ = ‖r • (u - v)‖ := by simp [norm_smul, abs_of_pos hr, u]
    _ = ‖(r - ‖x‖) • u + (x - r • v)‖ := by rw [hid]
    _ ≤ ‖(r - ‖x‖) • u‖ + ‖x - r • v‖ := norm_add_le _ _
    _ = |r - ‖x‖| + ‖x - r • v‖ := by simp [norm_smul, hu]
    _ ≤ 2 * ‖x - r • v‖ := by linarith
theorem ball_subset_packetCap_cone {n : ℕ} {δ r : ℝ} {v : Space n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1)
    (hrlo : 1 / 2 ≤ r) (hrhi : r ≤ 3 / 4) :
    ball (r • v) (δ / 512) ⊆ Ioo (0 : ℝ) 1 • OAI.MeasureTheory.Kakeya.packetCap δ v := by
  intro x hx
  have hdist : ‖x - r • v‖ < δ / 512 := hx
  have hr : 0 < r := by linarith
  have hnormrv : ‖r • v‖ = r := by simp [norm_smul, hv, abs_of_pos hr]
  have hx0 : x ≠ 0 := by
    intro hx0
    simp only [hx0, zero_sub, norm_neg, hnormrv] at hdist
    linarith
  have hx1 : ‖x‖ < 1 := by
    have ht := norm_add_le (x - r • v) (r • v)
    rw [sub_add_cancel, hnormrv] at ht
    linarith
  have hunit : ‖‖x‖⁻¹ • x‖ = 1 := by simp [norm_smul, norm_ne_zero_iff.mpr hx0]
  have hcap : ‖‖x‖⁻¹ • x - v‖ ≤ δ / 32 := by
    have ht := norm_normalize_sub_unit_mul hx0 hv hr
    have hn := norm_nonneg (‖x‖⁻¹ • x - v)
    nlinarith
  refine ⟨‖x‖, ⟨norm_pos_iff.mpr hx0, hx1⟩, ‖x‖⁻¹ • x, ⟨hunit, hcap⟩, ?_⟩
  simp [smul_smul, norm_ne_zero_iff.mpr hx0]
def capPackingCenter {n : ℕ} (δ : ℝ) (v : Space n) (j : ℕ) : Space n :=
  (1 / 2 + (j : ℝ) * δ / 4) • v
theorem capPacking_count_lower {δ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) :
    1 / (2 * δ) ≤ (⌊1 / δ⌋₊ : ℝ) := by
  have hge : (1 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by simpa)
  have hfloor : 1 ≤ ⌊1 / δ⌋₊ := Nat.le_floor (by simpa using hge)
  have hfloor' : (1 : ℝ) ≤ (⌊1 / δ⌋₊ : ℝ) := by exact_mod_cast hfloor
  have hlt := Nat.lt_floor_add_one (1 / δ)
  have heq : 1 / (2 * δ) = (1 / δ) / 2 := by ring
  rw [heq]
  linarith
theorem capPacking_ball_subset {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1)
    {j : ℕ} (hj : j < ⌊1 / δ⌋₊) :
    ball (capPackingCenter δ v j) (δ / 512) ⊆ Ioo (0 : ℝ) 1 • OAI.MeasureTheory.Kakeya.packetCap δ v := by
  have hjle : (j : ℝ) ≤ 1 / δ :=
    (Nat.cast_le.mpr hj.le).trans (Nat.floor_le (by positivity))
  have hjmul : (j : ℝ) * δ ≤ 1 := (le_div_iff₀ hδ).mp hjle
  apply ball_subset_packetCap_cone hδ hδone hv
  · have hnonneg : 0 ≤ (j : ℝ) * δ / 4 := by positivity
    linarith
  · linarith
theorem capPacking_balls_disjoint {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hv : ‖v‖ = 1) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (ball (capPackingCenter δ v i) (δ / 512))
      (ball (capPackingCenter δ v j) (δ / 512)) := by
  have hdiff : 1 ≤ |(i : ℝ) - j| := by
    rcases lt_or_gt_of_ne hij with h | h
    · have hcast : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h
      have hlt : (i : ℝ) < j := by exact_mod_cast h
      rw [abs_of_neg (sub_neg.mpr hlt)]
      linarith
    · have hcast : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt h
      have hlt : (j : ℝ) < i := by exact_mod_cast h
      rw [abs_of_pos (sub_pos.mpr hlt)]
      linarith
  have hsep : δ / 4 ≤ dist (capPackingCenter δ v i) (capPackingCenter δ v j) := by
    rw [capPackingCenter, capPackingCenter, dist_eq_norm, ← sub_smul, norm_smul, hv,
      mul_one, Real.norm_eq_abs]
    have heq : (1 / 2 + (i : ℝ) * δ / 4) - (1 / 2 + (j : ℝ) * δ / 4) =
        ((i : ℝ) - j) * (δ / 4) := by ring
    rw [heq, abs_mul, abs_of_pos (by positivity : 0 < δ / 4)]
    nlinarith
  apply Metric.ball_disjoint_ball
  linarith
theorem capPacking_measure_le {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1) :
    (∑ j ∈ Finset.range ⌊1 / δ⌋₊,
      volume (ball (capPackingCenter δ v j) (δ / 512))) ≤
      volume (Ioo (0 : ℝ) 1 • OAI.MeasureTheory.Kakeya.packetCap δ v) := by
  rw [← measure_biUnion_finset (fun i _ j _ hij ↦ capPacking_balls_disjoint hδ hv hij)
    (fun _ _ ↦ measurableSet_ball)]
  apply measure_mono
  intro x hx
  obtain ⟨j, hj, hx⟩ := mem_iUnion₂.mp hx
  exact capPacking_ball_subset hδ hδone hv (Finset.mem_range.mp hj) hx
theorem packetCap_measure_lower_floor {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1) :
    (n : ℝ≥0∞) * (⌊1 / δ⌋₊ : ℝ≥0∞) * ENNReal.ofReal ((δ / 512) ^ n) *
      volume (ball (0 : Space n) 1) ≤ OAI.Analysis.Fourier.Restriction.sphereMeasure n (OAI.MeasureTheory.Kakeya.packetCap δ v) := by
  rw [sphereMeasure_packetCap]
  have h := capPacking_measure_le hδ hδone hv
  simp_rw [(volume : Measure (Space n)).addHaar_ball_of_pos _
    (show 0 < δ / 512 by positivity)] at h
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ (n : ℝ≥0∞) by positivity)
  simpa [Space, nsmul_eq_mul, mul_assoc] using hm
theorem packetCap_real_lower_floor {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1) :
    (n : ℝ) * (⌊1 / δ⌋₊ : ℝ) * ((δ / 512) ^ n) *
      volume.real (ball (0 : Space n) 1) ≤ (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (OAI.MeasureTheory.Kakeya.packetCap δ v) := by
  have h := ENNReal.toReal_mono (measure_ne_top (OAI.Analysis.Fourier.Restriction.sphereMeasure n) _)
    (packetCap_measure_lower_floor hδ hδone hv)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (show 0 ≤ (δ / 512) ^ n by positivity), Measure.real] using h
theorem packetCap_real_lower {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1) :
    ((n : ℝ) * volume.real (ball (0 : Space n) 1) / (2 * 512 ^ n)) * δ ^ (n - 1) ≤
      (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (OAI.MeasureTheory.Kakeya.packetCap δ v) := by
  have hfloor := capPacking_count_lower hδ hδone
  have hvol : 0 ≤ volume.real (ball (0 : Space n) 1) := ENNReal.toReal_nonneg
  have hmono : (n : ℝ) * (1 / (2 * δ)) * ((δ / 512) ^ n) *
      volume.real (ball (0 : Space n) 1) ≤
      (n : ℝ) * (⌊1 / δ⌋₊ : ℝ) * ((δ / 512) ^ n) * volume.real (ball (0 : Space n) 1) := by
    gcongr
  have hp : δ ^ n = δ ^ (n - 1) * δ := by
    simpa only [Nat.sub_add_cancel hn] using pow_succ δ (n - 1)
  have heq : (n : ℝ) * (1 / (2 * δ)) * ((δ / 512) ^ n) *
      volume.real (ball (0 : Space n) 1) =
      ((n : ℝ) * volume.real (ball (0 : Space n) 1) / (2 * 512 ^ n)) * δ ^ (n - 1) := by
    rw [div_pow, hp]
    field_simp
  rw [heq] at hmono
  exact hmono.trans (packetCap_real_lower_floor hδ hδone hv)
theorem packetCap_lower_coefficient_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < (n : ℝ) * volume.real (ball (0 : Space n) 1) / (2 * 512 ^ n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hv : 0 < volume.real (ball (0 : Space n) 1) :=
    ENNReal.toReal_pos (ne_of_gt (measure_ball_pos volume _ zero_lt_one))
      measure_ball_lt_top.ne
  positivity
theorem packetCap_cone_subset_cover {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hv : ‖v‖ = 1) :
    Ioo (0 : ℝ) 1 • OAI.MeasureTheory.Kakeya.packetCap δ v ⊆
      ⋃ j ∈ Finset.range (⌊1 / δ⌋₊ + 1), ball (((j : ℝ) * δ) • v) (2 * δ) := by
  rintro x ⟨r, hr, ω, hω, rfl⟩
  let j : ℕ := ⌊r / δ⌋₊
  have hj : j < ⌊1 / δ⌋₊ + 1 := by
    apply Nat.lt_succ_of_le
    exact Nat.floor_mono (div_le_div_of_nonneg_right hr.2.le hδ.le)
  have hjlo : (j : ℝ) * δ ≤ r := by
    exact (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg hr.1.le hδ.le))
  have hjhi : r < (j : ℝ) * δ + δ := by
    have ht := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (r / δ))
    dsimp [j]
    linarith
  apply mem_iUnion₂.mpr
  refine ⟨j, Finset.mem_range.mpr hj, ?_⟩
  rw [mem_ball, dist_eq_norm]
  have hid : r • ω - ((j : ℝ) * δ) • v =
      r • (ω - v) + (r - (j : ℝ) * δ) • v := by
    rw [smul_sub, sub_smul]
    abel
  rw [hid]
  have hnorm : ‖r • (ω - v)‖ ≤ δ / 32 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
    calc r * ‖ω - v‖ ≤ 1 * (δ / 32) := mul_le_mul hr.2.le hω.2 (norm_nonneg _) (by norm_num)
         _ = δ / 32 := one_mul _
  have hnorm' : ‖(r - (j : ℝ) * δ) • v‖ < δ := by
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hjlo)]
    linarith
  exact (norm_add_le _ _).trans_lt (by linarith)
theorem capCover_count_upper {δ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) :
    (⌊1 / δ⌋₊ + 1 : ℝ) ≤ 2 / δ := by
  have hfloor := Nat.floor_le (by positivity : 0 ≤ 1 / δ)
  have hge : (1 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by simpa)
  have heq : 2 / δ = 2 * (1 / δ) := by ring
  rw [heq]
  linarith
theorem packetCap_measure_upper_floor {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hv : ‖v‖ = 1) :
    OAI.Analysis.Fourier.Restriction.sphereMeasure n (OAI.MeasureTheory.Kakeya.packetCap δ v) ≤
      (n : ℝ≥0∞) * ((⌊1 / δ⌋₊ + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((2 * δ) ^ n) *
        volume (ball (0 : Space n) 1) := by
  rw [sphereMeasure_packetCap]
  have h := (measure_mono (packetCap_cone_subset_cover hδ hv)).trans
    (measure_biUnion_finset_le (μ := (volume : Measure (Space n))) _ _)
  simp_rw [(volume : Measure (Space n)).addHaar_ball_of_pos _
    (show 0 < 2 * δ by positivity)] at h
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ (n : ℝ≥0∞) by positivity)
  simpa [Space, nsmul_eq_mul, mul_assoc] using hm
theorem packetCap_real_upper_floor {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hv : ‖v‖ = 1) :
    (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (OAI.MeasureTheory.Kakeya.packetCap δ v) ≤
      (n : ℝ) * (⌊1 / δ⌋₊ + 1 : ℝ) * ((2 * δ) ^ n) *
        volume.real (ball (0 : Space n) 1) := by
  have h := packetCap_measure_upper_floor hδ hv
  have hfin : (n : ℝ≥0∞) * ((⌊1 / δ⌋₊ + 1 : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal ((2 * δ) ^ n) * volume (ball (0 : Space n) 1) ≠ ⊤ := by
    finiteness
  have ht := ENNReal.toReal_mono hfin h
  simpa [ENNReal.toReal_mul, ENNReal.toReal_add,
    ENNReal.toReal_ofReal (show 0 ≤ (2 * δ) ^ n by positivity), Measure.real] using ht
theorem packetCap_real_upper {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1) :
    (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (OAI.MeasureTheory.Kakeya.packetCap δ v) ≤
      ((n : ℝ) * 2 ^ (n + 1) * volume.real (ball (0 : Space n) 1)) * δ ^ (n - 1) := by
  have hfloor := capCover_count_upper hδ hδone
  have hvol : 0 ≤ volume.real (ball (0 : Space n) 1) := ENNReal.toReal_nonneg
  have hmono : (n : ℝ) * (⌊1 / δ⌋₊ + 1 : ℝ) * ((2 * δ) ^ n) *
      volume.real (ball (0 : Space n) 1) ≤
      (n : ℝ) * (2 / δ) * ((2 * δ) ^ n) * volume.real (ball (0 : Space n) 1) := by
    gcongr
  have hp : δ ^ n = δ ^ (n - 1) * δ := by
    simpa only [Nat.sub_add_cancel hn] using pow_succ δ (n - 1)
  have heq : (n : ℝ) * (2 / δ) * ((2 * δ) ^ n) * volume.real (ball (0 : Space n) 1) =
      ((n : ℝ) * 2 ^ (n + 1) * volume.real (ball (0 : Space n) 1)) * δ ^ (n - 1) := by
    rw [mul_pow, hp, pow_succ]
    field_simp
  exact (packetCap_real_upper_floor hδ hv).trans (hmono.trans_eq heq)
theorem packetCap_real_comparable {n : ℕ} (hn : 1 ≤ n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (δ : ℝ) (v : Space n), 0 < δ → δ ≤ 1 → ‖v‖ = 1 →
      c * δ ^ (n - 1) ≤ (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (OAI.MeasureTheory.Kakeya.packetCap δ v) ∧
      (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (OAI.MeasureTheory.Kakeya.packetCap δ v) ≤ C * δ ^ (n - 1) := by
  refine ⟨(n : ℝ) * volume.real (ball (0 : Space n) 1) / (2 * 512 ^ n),
    (n : ℝ) * 2 ^ (n + 1) * volume.real (ball (0 : Space n) 1),
    packetCap_lower_coefficient_pos hn, ?_, ?_⟩
  · have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hv : 0 < volume.real (ball (0 : Space n) 1) :=
      ENNReal.toReal_pos (ne_of_gt (measure_ball_pos volume _ zero_lt_one))
        measure_ball_lt_top.ne
    positivity
  · intro δ v hδ hδone hv
    exact ⟨packetCap_real_lower hn hδ hδone hv, packetCap_real_upper hn hδ hδone hv⟩
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Filter
open scoped ENNReal Topology
namespace OAI.MeasureTheory.Kakeya
theorem sphereMeasure_univ_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ := by
  let v : Space n := EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)
  have hv : ‖v‖ = 1 := by simp [v]
  have hcap := OAI.Analysis.Fourier.Restriction.packetCap_real_lower hn (δ := 1) zero_lt_one le_rfl hv
  simp only [one_pow, mul_one] at hcap
  have hreal : 0 < (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap 1 v) :=
    (OAI.Analysis.Fourier.Restriction.packetCap_lower_coefficient_pos hn).trans_le hcap
  have hpos : 0 < OAI.Analysis.Fourier.Restriction.sphereMeasure n (packetCap 1 v) := (ENNReal.toReal_pos_iff.mp hreal).1
  exact hpos.trans_le (measure_mono (Set.subset_univ _))
end OAI.MeasureTheory.Kakeya
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Filter Set
open scoped Topology
namespace OAI.Analysis.Fourier.Radial
theorem axisSphereCosineKernel_one_pos {n : ℕ} (hn : 1 ≤ n)
    {v : Space n} (hv : ‖v‖ = 1) : 0 < axisSphereCosineKernel v 1 := by
  have hm : 0 < (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real univ := by
    exact ENNReal.toReal_pos (OAI.MeasureTheory.Kakeya.sphereMeasure_univ_pos hn).ne'
      (measure_ne_top _ _)
  have hb : ∀ᵐ ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n,
      (1 / 2 : ℝ) ≤ Real.cos (inner ℝ v ω) := by
    filter_upwards [ae_sphere_inner_bound v] with ω hω
    rw [hv] at hω
    have hsq : (inner ℝ v ω) ^ 2 ≤ 1 := by
      have := sq_le_sq₀ (abs_nonneg (inner ℝ v ω)) zero_le_one |>.mpr hω
      simpa only [sq_abs, one_pow] using this
    linarith [Real.one_sub_sq_div_two_le_cos (x := inner ℝ v ω)]
  have H := integral_mono_ae (integrable_const (μ := OAI.Analysis.Fourier.Restriction.sphereMeasure n)
    (1 / 2 : ℝ)) (integrable_sphere_cosine v) hb
  have hl : (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real univ / 2 ≤ sphereCosineKernel v := by
    simpa only [sphereCosineKernel, integral_const, smul_eq_mul, div_eq_mul_inv, one_mul] using H
  simpa only [axisSphereCosineKernel, one_smul] using (half_pos hm).trans_le hl
theorem sphereCosine_axis_asymptotic {n : ℕ} (hn : 1 ≤ n)
    (b : OrthonormalBasis (Fin n) ℝ (Space n)) (i : Fin n) :
    ∃ A B C : ℝ, 0 ≤ C ∧ 0 < A ^ 2 + B ^ 2 ∧ ∀ r, 1 ≤ r →
      |r ^ (((n : ℝ) - 1) / 2) * axisSphereCosineKernel (b i) r -
        (A * Real.cos r + B * Real.sin r)| ≤ C / r ∧
      |r ^ (((n : ℝ) - 1) / 2) * sphereCosineLineDeriv 0 (b i) r +
        (((n : ℝ) - 1) / 2) * r ^ (((n : ℝ) - 1) / 2 - 1) *
          axisSphereCosineKernel (b i) r -
        (-A * Real.sin r + B * Real.cos r)| ≤ C / r := by
  apply bessel_normalized_asymptotic
    (fun t _ => hasDerivAt_axisSphereCosineKernel (b i) t)
  · intro t ht
    convert hasDerivAt_sphereCosine_bessel b i (by linarith : 0 < t) using 1
    ring
  · exact Or.inl (axisSphereCosineKernel_one_pos hn (b.norm_eq_one i)).ne'
theorem sphereCosine_radial_asymptotic {n : ℕ} (hn : 1 ≤ n) :
    ∃ A B C : ℝ, 0 ≤ C ∧ 0 < A ^ 2 + B ^ 2 ∧ ∀ x : Space n, 1 ≤ ‖x‖ →
      |‖x‖ ^ (((n : ℝ) - 1) / 2) * sphereCosineKernel x -
        (A * Real.cos ‖x‖ + B * Real.sin ‖x‖)| ≤ C / ‖x‖ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let i : Fin n := ⟨0, by omega⟩
  obtain ⟨A, B, C, hC, hAB, h⟩ := sphereCosine_axis_asymptotic hn b i
  refine ⟨A, B, C, hC, hAB, fun x hx => ?_⟩
  rw [sphereCosineKernel_radial (b.norm_eq_one i)]
  exact (h ‖x‖ hx).1
end OAI.Analysis.Fourier.Radial
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Filter
open scoped Topology
namespace OAI.Analysis.Fourier.Radial
theorem integral_sphere_sine_eq_zero {n : ℕ} (x : Space n) :
    (∫ ω, Real.sin (inner ℝ x ω) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) = 0 := by
  let e : Space n ≃ₗᵢ[ℝ] Space n := LinearIsometryEquiv.neg ℝ
  have H := (measurePreserving_sphere_orthogonal e).integral_comp
    e.toHomeomorph.measurableEmbedding (fun ω => Real.sin (inner ℝ x ω))
  have He (ω : Space n) : e ω = -ω := rfl
  simp only [He, inner_neg_right, Real.sin_neg, integral_neg] at H
  linarith
theorem sphericalExtension_one_eq_cosine {n : ℕ} (x : Space n) :
    OAI.Analysis.Fourier.Restriction.sphericalExtension (fun _ : Space n => (1 : ℂ)) x =
      (sphereCosineKernel x : ℂ) := by
  have hi : Integrable (fun ω : Space n => Complex.exp (Complex.I *
      (inner ℝ x ω : ℂ))) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
    apply (integrable_const (μ := OAI.Analysis.Fourier.Restriction.sphereMeasure n) (1 : ℝ)).mono'
      (by fun_prop)
    filter_upwards [] with ω
    simp [Complex.norm_exp]
  simp only [OAI.Analysis.Fourier.Restriction.sphericalExtension, mul_one]
  apply Complex.ext
  · change RCLike.re (∫ ω : Space n, Complex.exp (Complex.I *
        (inner ℝ x ω : ℂ)) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) = sphereCosineKernel x
    rw [← integral_re hi]
    change (∫ ω : Space n, (Complex.exp (Complex.I *
        (inner ℝ x ω : ℂ))).re ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) = sphereCosineKernel x
    simp only [Complex.exp_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
      Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_zero, Real.exp_zero,
      Complex.mul_im, zero_add, sphereCosineKernel]
  · change RCLike.im (∫ ω : Space n, Complex.exp (Complex.I *
        (inner ℝ x ω : ℂ)) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) = 0
    rw [← integral_im hi]
    change (∫ ω : Space n, (Complex.exp (Complex.I *
        (inner ℝ x ω : ℂ))).im ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) = 0
    simpa [Complex.exp_im] using integral_sphere_sine_eq_zero x
theorem abs_sphereCosineKernel_le_mass {n : ℕ} (x : Space n) :
    |sphereCosineKernel x| ≤ (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real Set.univ := by
  have H := OAI.Analysis.Fourier.Restriction.norm_sphericalExtension_le (fun _ : Space n => (1 : ℂ)) x
  rw [sphericalExtension_one_eq_cosine] at H
  simpa only [Complex.norm_real, Real.norm_eq_abs, norm_one, integral_const,
    smul_eq_mul, mul_one] using H
end OAI.Analysis.Fourier.Radial
end

section
namespace OAI.Analysis.Fourier.Radial
theorem abs_cos_sin_combination_le (A B r : ℝ) :
    |A * Real.cos r + B * Real.sin r| ≤ |A| + |B| := by
  calc
    _ ≤ |A * Real.cos r| + |B * Real.sin r| := abs_add_le _ _
    _ = |A| * |Real.cos r| + |B| * |Real.sin r| := by rw [abs_mul, abs_mul]
    _ ≤ |A| * 1 + |B| * 1 := by
      gcongr
      · exact Real.abs_cos_le_one r
      · exact Real.abs_sin_le_one r
    _ = _ := by ring
theorem normalized_asymptotic_bound {r m F A B C : ℝ}
    (hr : 1 ≤ r) (hC : 0 ≤ C)
    (h : |r ^ m * F - (A * Real.cos r + B * Real.sin r)| ≤ C / r) :
    |r ^ m * F| ≤ C + |A| + |B| := by
  have hCr : C / r ≤ C := (div_le_self hC hr)
  calc
    _ = |(r ^ m * F - (A * Real.cos r + B * Real.sin r)) +
        (A * Real.cos r + B * Real.sin r)| := by congr 1; ring
    _ ≤ |r ^ m * F - (A * Real.cos r + B * Real.sin r)| +
        |A * Real.cos r + B * Real.sin r| := abs_add_le _ _
    _ ≤ C + (|A| + |B|) := add_le_add (h.trans hCr) (abs_cos_sin_combination_le A B r)
    _ = _ := by ring
theorem decay_from_normalized_bound {m M D : ℝ} (hm : 0 ≤ m)
    (hM : 0 ≤ M) (hD : 0 ≤ D) {r F : ℝ} (hr : 0 ≤ r)
    (hsmall : |F| ≤ M) (hlarge : 1 ≤ r → |r ^ m * F| ≤ D) :
    |F| ≤ ((M + D + 1) * (2 : ℝ) ^ m) * (1 + r) ^ (-m) := by
  have hp : 0 < (1 + r) ^ m := Real.rpow_pos_of_pos (by linarith) _
  rw [Real.rpow_neg (by linarith : 0 ≤ 1 + r), ← div_eq_mul_inv]
  apply (le_div_iff₀ hp).mpr
  by_cases h : 1 ≤ r
  · have hrp : 0 < r := by linarith
    have hb : (1 + r) ^ m ≤ (2 : ℝ) ^ m * r ^ m := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr]
      exact Real.rpow_le_rpow (by linarith) (by linarith) hm
    have hn : |F| * r ^ m ≤ D := by
      simpa only [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hrp m), mul_comm]
        using hlarge h
    calc
      |F| * (1 + r) ^ m ≤ |F| * ((2 : ℝ) ^ m * r ^ m) := by gcongr
      _ = (|F| * r ^ m) * (2 : ℝ) ^ m := by ring
      _ ≤ D * (2 : ℝ) ^ m := by gcongr
      _ ≤ (M + D + 1) * (2 : ℝ) ^ m := by gcongr; linarith
  · have hb : (1 + r) ^ m ≤ (2 : ℝ) ^ m :=
      Real.rpow_le_rpow (by linarith) (by linarith) hm
    calc
      |F| * (1 + r) ^ m ≤ M * (2 : ℝ) ^ m := mul_le_mul hsmall hb
        (Real.rpow_nonneg (by linarith) _) hM
      _ ≤ (M + D + 1) * (2 : ℝ) ^ m := by gcongr; linarith
end OAI.Analysis.Fourier.Radial
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
namespace OAI.Analysis.Fourier.Radial
theorem sphereCosineKernel_polynomial_decay {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Space n,
      |sphereCosineKernel x| ≤ C * (1 + ‖x‖) ^ (-((n : ℝ) - 1) / 2) := by
  obtain ⟨A, B, D, hD, _, h⟩ := sphereCosine_radial_asymptotic hn
  let M := (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real Set.univ
  let K := D + |A| + |B|
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hm : 0 ≤ ((n : ℝ) - 1) / 2 := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine ⟨(M + K + 1) * (2 : ℝ) ^ (((n : ℝ) - 1) / 2), by positivity, ?_⟩
  intro x
  convert decay_from_normalized_bound hm hM hK (norm_nonneg x)
    (abs_sphereCosineKernel_le_mass x) (fun hx => normalized_asymptotic_bound hx hD (h x hx)) using 1
  ring_nf
theorem sphericalExtension_one_polynomial_decay {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Space n,
      ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (fun _ : Space n => (1 : ℂ)) x‖ ≤
        C * (1 + ‖x‖) ^ (-((n : ℝ) - 1) / 2) := by
  obtain ⟨C, hC, h⟩ := sphereCosineKernel_polynomial_decay hn
  refine ⟨C, hC, fun x => ?_⟩
  rw [sphericalExtension_one_eq_cosine, Complex.norm_real, Real.norm_eq_abs]
  exact h x
end OAI.Analysis.Fourier.Radial
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Filter
open scoped ENNReal
namespace OAI.Analysis.Fourier.Restriction
theorem norm_angularFourier_le_integral_norm {n : ℕ} (f : Space n → ℂ) (ω : Space n) :
    ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ω‖ ≤ ∫ y, ‖f y‖ := by
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [norm_mul, Complex.norm_exp]
  simp
theorem integrable_angularFourier_sphere {n : ℕ} {f : Space n → ℂ} (hf : Integrable f) :
    Integrable (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  apply (integrable_const (∫ y, ‖f y‖)).mono'
    (continuous_angularFourier hf).aestronglyMeasurable
  exact Eventually.of_forall (norm_angularFourier_le_integral_norm f)
theorem spherical_character_sub {n : ℕ} (x y ω : Space n) :
    Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((inner ℝ y ω : ℝ) : ℂ)) =
    Complex.exp (Complex.I * ((inner ℝ (x - y) ω : ℝ) : ℂ)) := by
  rw [← Complex.exp_add, inner_sub_left]
  congr 1
  push_cast
  ring
theorem sphericalExtension_fourier_mul {n : ℕ} {f g : Space n → ℂ}
    (hf : Integrable f) (hg : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) (x : Space n) :
    OAI.Analysis.Fourier.Restriction.sphericalExtension (fun ω ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ω * g ω) x =
      ∫ y, f y * OAI.Analysis.Fourier.Restriction.sphericalExtension g (x - y) := by
  let F : Space n × Space n → ℂ := fun z ↦ f z.1 *
    (Complex.exp (Complex.I * ((inner ℝ (x - z.1) z.2 : ℝ) : ℂ)) * g z.2)
  have hi : Integrable F (volume.prod (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) := by
    apply (hf.norm.mul_prod hg.norm).mono'
    · have hc : Continuous (fun z : Space n × Space n ↦
          Complex.exp (Complex.I * ((inner ℝ (x - z.1) z.2 : ℝ) : ℂ))) := by fun_prop
      exact hf.aestronglyMeasurable.comp_fst.mul
        (hc.aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_snd)
    · filter_upwards [] with z
      simp only [F, norm_mul, norm_spherical_character, one_mul, le_refl]
  calc
    _ = ∫ ω, ∫ y, F (y, ω) ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
      apply integral_congr_ae
      filter_upwards [] with ω
      unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
      rw [← integral_mul_const, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with y
      dsimp [F]
      rw [← spherical_character_sub]
      ring
    _ = ∫ y, ∫ ω, F (y, ω) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := (integral_integral_swap hi).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with y
      simp only [F, OAI.Analysis.Fourier.Restriction.sphericalExtension, integral_const_mul]
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Filter
open scoped ENNReal
namespace OAI.Analysis.Fourier.Restriction
theorem polynomial_decay_sub_le {n : ℕ} (x y : Space n) {a : ℝ} (ha : 0 ≤ a) :
    (1 + ‖x - y‖) ^ (-a) ≤ (1 + ‖x‖) ^ (-a) * (1 + ‖y‖) ^ a := by
  have hx : 0 < 1 + ‖x‖ := by positivity
  have hy : 0 < 1 + ‖y‖ := by positivity
  have hxy : 0 < 1 + ‖x - y‖ := by positivity
  have ht : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - y) y
  have hbase : 1 + ‖x‖ ≤ (1 + ‖x - y‖) * (1 + ‖y‖) := by
    nlinarith [mul_nonneg (norm_nonneg (x - y)) (norm_nonneg y)]
  have H := Real.rpow_le_rpow hx.le hbase ha
  rw [Real.mul_rpow hxy.le hy.le] at H
  rw [Real.rpow_neg hx.le, Real.rpow_neg hxy.le]
  have hxa : 0 < (1 + ‖x‖) ^ a := Real.rpow_pos_of_pos hx a
  have hxya : 0 < (1 + ‖x - y‖) ^ a := Real.rpow_pos_of_pos hxy a
  rw [inv_mul_eq_div, inv_eq_one_div, div_le_div_iff₀ hxya hxa]
  simpa only [one_mul, mul_comm] using H
theorem sphericalExtension_fourier_mul_decay {n : ℕ} {f g : Space n → ℂ} {a C : ℝ}
    (hf : Integrable f) (hg : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hfw : Integrable (fun y ↦ ‖f y‖ * (1 + ‖y‖) ^ a))
    (hdecay : ∀ x, ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖ ≤ C * (1 + ‖x‖) ^ (-a)) (x : Space n) :
    ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (fun ω ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ω * g ω) x‖ ≤
      (C * ∫ y, ‖f y‖ * (1 + ‖y‖) ^ a) * (1 + ‖x‖) ^ (-a) := by
  rw [sphericalExtension_fourier_mul hf hg]
  have hi : Integrable (fun y ↦ f y * OAI.Analysis.Fourier.Restriction.sphericalExtension g (x - y)) := by
    have H := hf.bdd_mul
      (((continuous_sphericalExtension hg).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ norm_sphericalExtension_le g (x - y))
    simpa only [Function.comp_apply, Pi.sub_apply, id_eq, mul_comm] using H
  calc
    _ ≤ ∫ y, ‖f y * OAI.Analysis.Fourier.Restriction.sphericalExtension g (x - y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, (C * (1 + ‖x‖) ^ (-a)) * (‖f y‖ * (1 + ‖y‖) ^ a) := by
      apply integral_mono hi.norm (hfw.const_mul _)
      intro y
      dsimp only
      rw [norm_mul]
      calc
        _ ≤ ‖f y‖ * (C * (1 + ‖x - y‖) ^ (-a)) :=
          mul_le_mul_of_nonneg_left (hdecay (x - y)) (norm_nonneg _)
        _ ≤ ‖f y‖ * (C * ((1 + ‖x‖) ^ (-a) * (1 + ‖y‖) ^ a)) := by
          gcongr
          exact polynomial_decay_sub_le x y ha
        _ = _ := by ring
    _ = _ := by rw [integral_const_mul]; ring
theorem sphericalExtension_fourier_decay {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Space n → ℂ, Integrable f →
      Integrable (fun y ↦ ‖f y‖ * (1 + ‖y‖) ^ (((n : ℝ) - 1) / 2)) →
      ∀ x, ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) x‖ ≤
        (C * ∫ y, ‖f y‖ * (1 + ‖y‖) ^ (((n : ℝ) - 1) / 2)) *
          (1 + ‖x‖) ^ (-((n : ℝ) - 1) / 2) := by
  obtain ⟨C, hC, hdecay⟩ := OAI.Analysis.Fourier.Radial.sphericalExtension_one_polynomial_decay hn
  refine ⟨C, hC, ?_⟩
  intro f hf hfw x
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have H := sphericalExtension_fourier_mul_decay hf (integrable_const (1 : ℂ))
    (show 0 ≤ ((n : ℝ) - 1) / 2 by linarith) hC.le hfw (by simpa only [neg_div] using hdecay) x
  simpa only [mul_one, neg_div] using H
theorem sphericalExtension_fourier_product_decay {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : Space n → ℂ, Integrable f → Integrable g →
      Integrable (fun y ↦ ‖f y‖ * (1 + ‖y‖) ^ (((n : ℝ) - 1) / 2)) →
      Integrable (fun y ↦ ‖g y‖ * (1 + ‖y‖) ^ (((n : ℝ) - 1) / 2)) →
      ∀ x, ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (fun ω ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ω * OAI.Analysis.Fourier.LocalSmoothing.angularFourier g ω) x‖ ≤
        (C * (∫ y, ‖f y‖ * (1 + ‖y‖) ^ (((n : ℝ) - 1) / 2)) *
          (∫ y, ‖g y‖ * (1 + ‖y‖) ^ (((n : ℝ) - 1) / 2))) *
            (1 + ‖x‖) ^ (-((n : ℝ) - 1) / 2) := by
  obtain ⟨C, hC, HC⟩ := sphericalExtension_fourier_decay hn
  refine ⟨C, hC, ?_⟩
  intro f g hf hg hfw hgw x
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 ≤ C * ∫ y, ‖g y‖ * (1 + ‖y‖) ^ (((n : ℝ) - 1) / 2) := by
    positivity
  have H := sphericalExtension_fourier_mul_decay hf (integrable_angularFourier_sphere hg)
    (show 0 ≤ ((n : ℝ) - 1) / 2 by linarith) hpos hfw
    (by simpa only [neg_div] using HC g hg hgw) x
  convert H using 1 ; ring_nf
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Filter
open scoped ENNReal
namespace OAI.Analysis.Fourier.Restriction
theorem integrable_schwartz_polynomial_weight {n : ℕ} (f : SchwartzMap (Space n) ℂ) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun x ↦ ‖f x‖ * (1 + ‖x‖) ^ a) := by
  obtain ⟨k, hk⟩ := exists_nat_gt a
  have H : Integrable (fun x : Space n ↦ 2 ^ k * (‖f x‖ + ‖x‖ ^ k * ‖f x‖)) :=
    (f.integrable.norm.add (f.integrable_pow_mul volume k)).const_mul _
  apply H.mono'
  · fun_prop
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hpow : (1 + ‖x‖) ^ a ≤ (1 + ‖x‖) ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) hk.le
  have hsum : (1 + ‖x‖) ^ k ≤ 2 ^ k * (1 + ‖x‖ ^ k) := by
    rcases le_total ‖x‖ 1 with hx | hx
    · have h1 : (1 + ‖x‖) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      have h2 : 0 ≤ ‖x‖ ^ k := by positivity
      nlinarith [show 0 ≤ (2 : ℝ) ^ k by positivity]
    · have h1 : (1 + ‖x‖) ^ k ≤ (2 * ‖x‖) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      rw [mul_pow] at h1
      nlinarith [show 0 ≤ (2 : ℝ) ^ k by positivity]
  calc
    _ ≤ ‖f x‖ * (2 ^ k * (1 + ‖x‖ ^ k)) := mul_le_mul_of_nonneg_left (hpow.trans hsum) (norm_nonneg _)
    _ = _ := by ring
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Filter
open scoped ENNReal
namespace OAI.Analysis.Fourier.Restriction
theorem polynomial_weight_dilate_le {n : ℕ} (x : Space n) {R a : ℝ}
    (hR : 1 ≤ R) (ha : 0 ≤ a) :
    (1 + ‖R • x‖) ^ a ≤ R ^ a * (1 + ‖x‖) ^ a := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ R)]
  have H := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + R * ‖x‖)
    (show 1 + R * ‖x‖ ≤ R * (1 + ‖x‖) by nlinarith) ha
  rwa [Real.mul_rpow (by linarith : 0 ≤ R) (by positivity)] at H
theorem integrable_polynomial_weight_dilate {n : ℕ} (f : SchwartzMap (Space n) ℂ)
    {R a : ℝ} (hR : 1 ≤ R) (ha : 0 ≤ a) :
    Integrable (fun x : Space n ↦ ‖f x‖ * (1 + ‖R • x‖) ^ a) := by
  apply ((integrable_schwartz_polynomial_weight f ha).const_mul (R ^ a)).mono'
  · fun_prop
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ ‖f x‖ * (R ^ a * (1 + ‖x‖) ^ a) :=
      mul_le_mul_of_nonneg_left (polynomial_weight_dilate_le x hR ha) (norm_nonneg _)
    _ = _ := by ring
theorem integral_polynomial_weight_dilate_le {n : ℕ} (f : SchwartzMap (Space n) ℂ)
    {R a : ℝ} (hR : 1 ≤ R) (ha : 0 ≤ a) :
    (∫ x : Space n, ‖f x‖ * (1 + ‖R • x‖) ^ a) ≤
      R ^ a * ∫ x : Space n, ‖f x‖ * (1 + ‖x‖) ^ a := by
  rw [← integral_const_mul]
  apply integral_mono (integrable_polynomial_weight_dilate f hR ha)
    ((integrable_schwartz_polynomial_weight f ha).const_mul _)
  intro x
  calc
    _ ≤ ‖f x‖ * (R ^ a * (1 + ‖x‖) ^ a) :=
      mul_le_mul_of_nonneg_left (polynomial_weight_dilate_le x hR ha) (norm_nonneg _)
    _ = _ := by ring
theorem integral_dilated_schwartz_weight {n : ℕ} (f : SchwartzMap (Space n) ℂ)
    {R : ℝ} (hR : 0 < R) (a : ℝ) :
    (∫ x : Space n, ‖f (R⁻¹ • x)‖ * (1 + ‖x‖) ^ a) =
      R ^ n * ∫ x : Space n, ‖f x‖ * (1 + ‖R • x‖) ^ a := by
  have H := Measure.integral_comp_smul_of_nonneg (volume : Measure (Space n))
    (fun x : Space n ↦ ‖f (R⁻¹ • x)‖ * (1 + ‖x‖) ^ a) R (hR := hR.le)
  simp only [smul_smul, inv_mul_cancel₀ hR.ne', one_smul, Space,
    finrank_euclideanSpace_fin, smul_eq_mul] at H
  rw [H]
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), one_mul]
theorem dilated_schwartz_weight_bound {n : ℕ} (f : SchwartzMap (Space n) ℂ)
    {R a : ℝ} (hR : 1 ≤ R) (ha : 0 ≤ a) :
    Integrable (fun x : Space n ↦ ‖f (R⁻¹ • x)‖ * (1 + ‖x‖) ^ a) ∧
    (∫ x : Space n, ‖f (R⁻¹ • x)‖ * (1 + ‖x‖) ^ a) ≤
      (R ^ n * R ^ a) * ∫ x : Space n, ‖f x‖ * (1 + ‖x‖) ^ a := by
  have hR0 : 0 < R := by linarith
  constructor
  · exact integrable_schwartz_polynomial_weight (OAI.Analysis.Fourier.BochnerRiesz.schwartzDilate R⁻¹ (inv_ne_zero hR0.ne') f) ha
  · rw [integral_dilated_schwartz_weight f hR0]
    calc
      _ ≤ R ^ n * (R ^ a * ∫ x : Space n, ‖f x‖ * (1 + ‖x‖) ^ a) :=
        mul_le_mul_of_nonneg_left (integral_polynomial_weight_dilate_le f hR ha) (by positivity)
      _ = _ := by ring
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
namespace OAI.Analysis.Fourier.Restriction
theorem angularFourier_translate {n : ℕ} (f : Space n → ℂ) (z ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ f (x - z)) ξ =
      Complex.exp (-Complex.I * ((inner ℝ z ξ : ℝ) : ℂ)) * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
  rw [← integral_add_right_eq_self (fun x : Space n ↦
    Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * f (x - z)) z]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [add_sub_cancel_right, inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring
theorem angularFourier_indicator_ball {n : ℕ} (r : ℝ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier ((ball (0 : Space n) r).indicator (fun _ ↦ (1 : ℂ))) ξ =
      ∫ x in ball (0 : Space n) r, Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
  have he : (fun x : Space n ↦ Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) *
      (ball (0 : Space n) r).indicator (fun _ ↦ (1 : ℂ)) x) =
      (ball (0 : Space n) r).indicator (fun x ↦ Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ))) := by
    funext x
    by_cases hx : x ∈ ball (0 : Space n) r <;> simp [hx]
  rw [he, integral_indicator measurableSet_ball]
theorem small_ball_fourier_lower {n : ℕ} {r : ℝ} (hr : r ≤ 1 / 4)
    {ξ : Space n} (hξ : ‖ξ‖ ≤ 1) :
    volume.real (ball (0 : Space n) r) / 2 ≤
      ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier ((ball (0 : Space n) r).indicator (fun _ ↦ (1 : ℂ))) ξ‖ := by
  let μ := (volume : Measure (Space n)).restrict (ball 0 r)
  have : IsFiniteMeasure μ := ⟨by
    simpa only [μ, Measure.restrict_apply_univ] using
      (measure_ball_lt_top : volume (ball (0 : Space n) r) < ⊤)⟩
  have hm : Measurable (fun x : Space n ↦ -(inner ℝ x ξ)) := by fun_prop
  have hs : ∀ᵐ x ∂μ, |-(inner ℝ x ξ)| ≤ 1 / 4 := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hx' : ‖x‖ < r := by simpa only [mem_ball, dist_zero_right] using hx
    rw [abs_neg]
    calc
      _ ≤ ‖x‖ * ‖ξ‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left hξ (norm_nonneg _)
      _ ≤ 1 / 4 := by linarith
  have H := small_phase_integral_lower_bound μ (fun x : Space n ↦ -(inner ℝ x ξ)) hm hs
  rw [angularFourier_indicator_ball]
  simpa only [Measure.real, μ, Measure.restrict_apply_univ, Complex.ofReal_neg, mul_neg, neg_mul] using H
end OAI.Analysis.Fourier.Restriction
end

section
open _root_.MeasureTheory
open scoped ENNReal
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem sum_geometric_shift_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (J N : ℕ) :
    ∑ j ∈ Finset.range N, q ^ (J + j) ≤ (1 - q)⁻¹ := by
  have hpow : ∀ j : ℕ, q ^ j ≤ 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      nlinarith [pow_nonneg hq0 j]
  have hgeom : ∀ k : ℕ, (1 - q) * (∑ j ∈ Finset.range k, q ^ j) = 1 - q ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith
  have hb : (∑ j ∈ Finset.range N, q ^ j) ≤ (1 - q)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ (sub_pos.mpr hq1)).mpr
    nlinarith [hgeom N, pow_nonneg hq0 N]
  apply le_trans _ hb
  apply Finset.sum_le_sum
  intro j hj
  rw [pow_add]
  nlinarith [pow_nonneg hq0 j, hpow J]
end OAI.Analysis.Fourier.BochnerRiesz
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal
namespace OAI.Analysis.Fourier.Restriction
def restrictionInputExponent (n : ℕ) : ℝ := 2 * (n : ℝ) / ((n : ℝ) + 1)
theorem restrictionInputExponent_bounds {n : ℕ} (hn : 2 ≤ n) :
    1 < restrictionInputExponent n ∧ restrictionInputExponent n < 2 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold restrictionInputExponent
  constructor
  · apply (lt_div_iff₀ (by positivity)).mpr
    linarith
  · apply (div_lt_iff₀ (by positivity)).mpr
    linarith
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal
namespace OAI.Analysis.Fourier.Restriction
def restrictionModulate {n : ℕ} (v : Space n) (f : Space n → ℂ) (x : Space n) : ℂ :=
  Complex.exp (-Complex.I * ((inner ℝ x v : ℝ) : ℂ)) * f x
theorem norm_restrictionModulate {n : ℕ} (v : Space n) (f : Space n → ℂ) (x : Space n) :
    ‖restrictionModulate v f x‖ = ‖f x‖ := by
  simp [restrictionModulate, Complex.norm_exp]
theorem measurable_restrictionModulate {n : ℕ} (v : Space n) {f : Space n → ℂ}
    (hf : Measurable f) : Measurable (restrictionModulate v f) := by
  unfold restrictionModulate
  fun_prop
theorem integrable_restrictionModulate {n : ℕ} (v : Space n) {f : Space n → ℂ}
    (hf : Integrable f) : Integrable (restrictionModulate v f) := by
  apply hf.norm.mono'
  · exact ((show Continuous (fun x : Space n ↦ Complex.exp (-Complex.I * ((inner ℝ x v : ℝ) : ℂ)))
      by fun_prop).aestronglyMeasurable).mul hf.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x ↦ (norm_restrictionModulate v f x).le
theorem eLpNorm_restrictionModulate {n : ℕ} (v : Space n) {f : Space n → ℂ}
    (hf : Measurable f) (p : ℝ≥0∞) :
    eLpNorm (restrictionModulate v f) p volume = eLpNorm f p volume := by
  exact eLpNorm_congr_norm_ae (Filter.Eventually.of_forall (norm_restrictionModulate v f))
theorem angularFourier_restrictionModulate {n : ℕ} (v : Space n) (f : Space n → ℂ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (restrictionModulate v f) ξ = OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (ξ + v) := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier restrictionModulate
  apply integral_congr_ae
  filter_upwards [] with x
  rw [inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring
theorem localSmoothing_local_restriction_translated (hls : (∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε →
    let E := EuclideanSpace ℝ (Fin n)
    let σ := (volume : Measure E).toSphere.map Subtype.val
    let q := ENNReal.ofReal (2 * (n : ℝ) / (n + 1))
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ R : ℝ, 1 ≤ R → ∀ f : E → ℂ,
      Measurable f → Integrable f → (∀ x, R < ‖x‖ → f x = 0) →
      eLpNorm (fun ξ : E => ∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * f x) q σ ≤
        C * ENNReal.ofReal (R ^ ε) * eLpNorm f q volume))
    {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ R : ℝ, 1 ≤ R → ∀ f : Space n → ℂ,
      Measurable f → Integrable f → (∀ x, R < ‖x‖ → f x = 0) → ∀ v : Space n,
      eLpNorm (fun ω ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (ω + v)) (ENNReal.ofReal (restrictionInputExponent n))
        (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * ENNReal.ofReal (R ^ ε) * eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume := by
  obtain ⟨C, hC, H⟩ := hls n hn ε hε
  refine ⟨C, hC, ?_⟩
  intro R hR f hfm hfi hfs v
  have HM := H R hR (restrictionModulate v f) (measurable_restrictionModulate v hfm)
    (integrable_restrictionModulate v hfi) (fun x hx ↦ by simp [restrictionModulate, hfs x hx])
  have he : OAI.Analysis.Fourier.LocalSmoothing.angularFourier (restrictionModulate v f) = fun ω ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (ω + v) :=
    funext (angularFourier_restrictionModulate v f)
  rw [← he]
  rw [eLpNorm_restrictionModulate v hfm] at HM
  exact HM
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Filter
open scoped ENNReal
namespace OAI.Analysis.Fourier.Restriction
def translatedFrequencyBump {n : ℕ} (f : Space n → ℂ) (R : ℝ) (v : Space n) : Space n → ℂ :=
  restrictionModulate (-v) (fun x ↦ f (R⁻¹ • x))
theorem angularFourier_translatedFrequencyBump {n : ℕ} (f : Space n → ℂ) {R : ℝ}
    (hR : 0 < R) (v ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump f R v) ξ =
      (R ^ n : ℝ) • OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (R • (ξ - v)) := by
  rw [translatedFrequencyBump, angularFourier_restrictionModulate,
    OAI.Analysis.Fourier.BochnerRiesz.angularFourier_dilate f (inv_pos.mpr hR)]
  simp only [inv_pow, inv_inv, sub_eq_add_neg]
theorem norm_translatedFrequencyBump {n : ℕ} (f : Space n → ℂ) (R : ℝ) (v x : Space n) :
    ‖translatedFrequencyBump f R v x‖ = ‖f (R⁻¹ • x)‖ := norm_restrictionModulate _ _ _
theorem integrable_translatedFrequencyBump {n : ℕ} {f : Space n → ℂ} (hf : Integrable f)
    {R : ℝ} (hR : 0 < R) (v : Space n) : Integrable (translatedFrequencyBump f R v) :=
  integrable_restrictionModulate _ (hf.comp_smul (inv_ne_zero hR.ne'))
theorem translatedFrequencyBump_weight_bound {n : ℕ} (f : SchwartzMap (Space n) ℂ)
    {R a : ℝ} (hR : 1 ≤ R) (ha : 0 ≤ a) (v : Space n) :
    Integrable (fun x ↦ ‖translatedFrequencyBump f R v x‖ * (1 + ‖x‖) ^ a) ∧
    (∫ x, ‖translatedFrequencyBump f R v x‖ * (1 + ‖x‖) ^ a) ≤
      (R ^ n * R ^ a) * ∫ x, ‖f x‖ * (1 + ‖x‖) ^ a := by
  simp only [norm_translatedFrequencyBump]
  exact dilated_schwartz_weight_bound f hR ha
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal
namespace OAI.Analysis.Fourier.Restriction
theorem translatedFrequencyBump_product_decay {n : ℕ} (hn : 1 ≤ n)
    (f g : SchwartzMap (Space n) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ v w x : Space n,
      ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (fun ω ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump f R v) ω *
        OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump g R w) ω) x‖ ≤
      C * (R ^ n * R ^ (((n : ℝ) - 1) / 2)) ^ 2 * (1 + ‖x‖) ^ (-((n : ℝ) - 1) / 2) := by
  obtain ⟨C, hC, HC⟩ := sphericalExtension_fourier_product_decay hn
  let a : ℝ := ((n : ℝ) - 1) / 2
  have ha : 0 ≤ a := by
    dsimp [a]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  let If : ℝ := ∫ y : Space n, ‖f y‖ * (1 + ‖y‖) ^ a
  let Ig : ℝ := ∫ y : Space n, ‖g y‖ * (1 + ‖y‖) ^ a
  have hIf : 0 ≤ If := by dsimp [If]; positivity
  have hIg : 0 ≤ Ig := by dsimp [Ig]; positivity
  refine ⟨C * If * Ig, by positivity, ?_⟩
  intro R hR v w x
  have hR0 : 0 < R := by linarith
  obtain ⟨hfi, hf⟩ := translatedFrequencyBump_weight_bound f hR ha v
  obtain ⟨hgi, hg⟩ := translatedFrequencyBump_weight_bound g hR ha w
  have H := HC _ _ (integrable_translatedFrequencyBump f.integrable hR0 v)
    (integrable_translatedFrequencyBump g.integrable hR0 w) hfi hgi x
  apply H.trans
  have hIfR : 0 ≤ ∫ y, ‖translatedFrequencyBump f R v y‖ * (1 + ‖y‖) ^ a := by positivity
  have hIgR : 0 ≤ ∫ y, ‖translatedFrequencyBump g R w y‖ * (1 + ‖y‖) ^ a := by positivity
  simp only [neg_div]
  change C * (∫ y, ‖translatedFrequencyBump f R v y‖ * (1 + ‖y‖) ^ a) *
      (∫ y, ‖translatedFrequencyBump g R w y‖ * (1 + ‖y‖) ^ a) * (1 + ‖x‖) ^ (-a) ≤ _
  calc
    _ ≤ C * ((R ^ n * R ^ a) * If) * ((R ^ n * R ^ a) * Ig) * (1 + ‖x‖) ^ (-a) := by
      gcongr
    _ = _ := by dsimp [a]; ring
end OAI.Analysis.Fourier.Restriction
end

section
open _root_.MeasureTheory Set
open scoped ENNReal
namespace OAI.Analysis.Fourier.Restriction
theorem schur_quadratic_bound
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {k : X × X → ℝ≥0∞} (hk : Measurable k)
    {a : X → ℝ} (ha : Measurable a) (han : ∀ x, 0 ≤ a x)
    {A : ℝ≥0∞} (hrow : ∀ x, (∫⁻ z, k (x, z) ∂μ) ≤ A)
    (hcol : ∀ z, (∫⁻ x, k (x, z) ∂μ) ≤ A) :
    (∫⁻ w, ENNReal.ofReal (a w.1) * ENNReal.ofReal (a w.2) * k w ∂μ.prod μ) ≤
      A * ∫⁻ x, ENNReal.ofReal (a x) ^ (2 : ℝ) ∂μ := by
  have hsq (x : X) : ENNReal.ofReal (a x) ^ (2 : ℝ) = ENNReal.ofReal ((a x) ^ 2) := by
    simp only [ENNReal.rpow_two, pow_two, ENNReal.ofReal_mul (han x)]
  have hm1 : Measurable (fun w : X × X ↦ ENNReal.ofReal (a w.1) ^ (2 : ℝ) * k w) := by
    fun_prop
  have hm2 : Measurable (fun w : X × X ↦ ENNReal.ofReal (a w.2) ^ (2 : ℝ) * k w) := by
    fun_prop
  have H1 : (∫⁻ w, ENNReal.ofReal (a w.1) ^ (2 : ℝ) * k w ∂μ.prod μ) ≤
      A * ∫⁻ x, ENNReal.ofReal (a x) ^ (2 : ℝ) ∂μ := by
    rw [lintegral_prod _ hm1.aemeasurable,
      ← lintegral_const_mul _ (ha.ennreal_ofReal.pow_const 2)]
    apply lintegral_mono
    intro x
    change (∫⁻ z, ENNReal.ofReal (a x) ^ (2 : ℝ) * k (x, z) ∂μ) ≤ _
    have hkr : Measurable (fun z ↦ k (x, z)) := by fun_prop
    rw [lintegral_const_mul _ hkr]
    calc
      _ ≤ ENNReal.ofReal (a x) ^ (2 : ℝ) * A := mul_le_mul le_rfl (hrow x) zero_le zero_le
      _ = _ := mul_comm _ _
  have H2 : (∫⁻ w, ENNReal.ofReal (a w.2) ^ (2 : ℝ) * k w ∂μ.prod μ) ≤
      A * ∫⁻ x, ENNReal.ofReal (a x) ^ (2 : ℝ) ∂μ := by
    rw [lintegral_prod_symm _ hm2.aemeasurable,
      ← lintegral_const_mul _ (ha.ennreal_ofReal.pow_const 2)]
    apply lintegral_mono
    intro z
    change (∫⁻ x, ENNReal.ofReal (a z) ^ (2 : ℝ) * k (x, z) ∂μ) ≤ _
    have hkc : Measurable (fun x ↦ k (x, z)) := by fun_prop
    rw [lintegral_const_mul _ hkc]
    calc
      _ ≤ ENNReal.ofReal (a z) ^ (2 : ℝ) * A := mul_le_mul le_rfl (hcol z) zero_le zero_le
      _ = _ := mul_comm _ _
  calc
    _ ≤ ∫⁻ w, ENNReal.ofReal (1 / 2 : ℝ) *
        (ENNReal.ofReal (a w.1) ^ (2 : ℝ) * k w + ENNReal.ofReal (a w.2) ^ (2 : ℝ) * k w) ∂μ.prod μ := by
      apply lintegral_mono
      intro w
      have H : ENNReal.ofReal (a w.1) * ENNReal.ofReal (a w.2) ≤
          ENNReal.ofReal (1 / 2 : ℝ) *
            (ENNReal.ofReal (a w.1) ^ (2 : ℝ) + ENNReal.ofReal (a w.2) ^ (2 : ℝ)) := by
        rw [hsq, hsq, ← ENNReal.ofReal_mul (han _),
          ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_mul (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        nlinarith [sq_nonneg (a w.1 - a w.2)]
      calc
        _ ≤ (ENNReal.ofReal (1 / 2 : ℝ) *
            (ENNReal.ofReal (a w.1) ^ (2 : ℝ) + ENNReal.ofReal (a w.2) ^ (2 : ℝ))) * k w :=
          mul_le_mul H le_rfl zero_le zero_le
        _ = _ := by ring
    _ = ENNReal.ofReal (1 / 2 : ℝ) *
        ((∫⁻ w, ENNReal.ofReal (a w.1) ^ (2 : ℝ) * k w ∂μ.prod μ) +
          ∫⁻ w, ENNReal.ofReal (a w.2) ^ (2 : ℝ) * k w ∂μ.prod μ) := by
      have hm12 : Measurable (fun w : X × X ↦
          ENNReal.ofReal (a w.1) ^ (2 : ℝ) * k w + ENNReal.ofReal (a w.2) ^ (2 : ℝ) * k w) := by
        fun_prop
      rw [lintegral_const_mul _ hm12, lintegral_add_left hm1]
    _ ≤ ENNReal.ofReal (1 / 2 : ℝ) *
        (A * (∫⁻ x, ENNReal.ofReal (a x) ^ (2 : ℝ) ∂μ) +
          A * ∫⁻ x, ENNReal.ofReal (a x) ^ (2 : ℝ) ∂μ) := by gcongr
    _ = _ := by
      rw [mul_add, ← add_mul]
      rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
theorem schur_complex_quadratic_bound
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {K : X × X → ℂ} (hK : Measurable K)
    {f : X → ℂ} (hf : Measurable f)
    {A : ℝ≥0∞} (hrow : ∀ x, (∫⁻ z, ‖K (x, z)‖ₑ ∂μ) ≤ A)
    (hcol : ∀ z, (∫⁻ x, ‖K (x, z)‖ₑ ∂μ) ≤ A) :
    ‖∫ w, f w.1 * star (f w.2) * K w ∂μ.prod μ‖ₑ ≤
      A * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
  have H := schur_quadratic_bound μ hK.enorm hf.norm (fun x ↦ norm_nonneg _) hrow hcol
  simp only [ofReal_norm] at H
  calc
    _ ≤ ∫⁻ w, ‖f w.1 * star (f w.2) * K w‖ₑ ∂μ.prod μ := enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ w, ‖f w.1‖ₑ * ‖f w.2‖ₑ * ‖K w‖ₑ ∂μ.prod μ := by
      apply lintegral_congr
      intro w
      simp
    _ ≤ _ := H
end OAI.Analysis.Fourier.Restriction
end

section
open _root_.MeasureTheory Set
open scoped ENNReal
namespace OAI.Analysis.Fourier.Restriction
def integralKernel {X Y : Type*} [MeasurableSpace X]
    (μ : Measure X) (K : Y × X → ℂ) (f : X → ℂ) (y : Y) : ℂ :=
  ∫ x, K (y, x) * f x ∂μ
theorem integralKernel_congr_ae {X Y : Type*} [MeasurableSpace X]
    (μ : Measure X) (K : Y × X → ℂ) {f g : X → ℂ} (h : f =ᵐ[μ] g) :
    integralKernel μ K f = integralKernel μ K g := by
  funext y
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]
theorem measurable_integralKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] {K : Y × X → ℂ} (hK : Measurable K)
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    Measurable (integralKernel μ K f) := by
  rw [integralKernel_congr_ae μ K hf.ae_eq_mk]
  have hm : StronglyMeasurable (fun z : Y × X ↦ K z * hf.mk f z.2) := by
    apply Measurable.stronglyMeasurable
    fun_prop
  exact hm.integral_prod_right'.measurable
theorem integrable_kernel_mul {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {K : Y × X → ℂ} (hK : Measurable K)
    {M : ℝ} (hbound : ∀ z, ‖K z‖ ≤ M)
    {f : X → ℂ} (hf : Integrable f μ) (y : Y) :
    Integrable (fun x ↦ K (y, x) * f x) μ := by
  have hKm : Measurable (fun x ↦ K (y, x)) := by fun_prop
  apply (hf.norm.const_mul M).mono' (hKm.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards [] with x
  change ‖K (y, x) * f x‖ ≤ M * ‖f x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hbound (y, x)) (norm_nonneg _)
theorem integralKernel_add {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {K : Y × X → ℂ} (hK : Measurable K)
    {M : ℝ} (hbound : ∀ z, ‖K z‖ ≤ M)
    {f g : X → ℂ} (hf : Integrable f μ) (hg : Integrable g μ) (y : Y) :
    integralKernel μ K (fun x ↦ f x + g x) y =
      integralKernel μ K f y + integralKernel μ K g y := by
  simp only [integralKernel, mul_add]
  exact integral_add (integrable_kernel_mul μ hK hbound hf y)
    (integrable_kernel_mul μ hK hbound hg y)
theorem lintegral_integralKernel_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [SFinite ν]
    {K : Y × X → ℂ} (hK : Measurable K)
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ)
    {A : ℝ≥0∞} (hcol : ∀ x, (∫⁻ y, ‖K (y, x)‖ₑ ∂ν) ≤ A) :
    (∫⁻ y, ‖integralKernel μ K f y‖ₑ ∂ν) ≤ A * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  have hm : AEMeasurable (fun z : Y × X ↦ ‖K z‖ₑ * ‖f z.2‖ₑ) (ν.prod μ) :=
    hK.enorm.aemeasurable.mul hf.comp_snd.enorm
  calc
    _ ≤ ∫⁻ y, ∫⁻ x, ‖K (y, x)‖ₑ * ‖f x‖ₑ ∂μ ∂ν := by
      apply lintegral_mono
      intro y
      simpa only [integralKernel, enorm_mul] using
        (enorm_integral_le_lintegral_enorm (fun x ↦ K (y, x) * f x) (μ := μ))
    _ = ∫⁻ x, ∫⁻ y, ‖K (y, x)‖ₑ * ‖f x‖ₑ ∂ν ∂μ := lintegral_lintegral_swap hm
    _ ≤ ∫⁻ x, A * ‖f x‖ₑ ∂μ := by
      apply lintegral_mono
      intro x
      change (∫⁻ y, ‖K (y, x)‖ₑ * ‖f x‖ₑ ∂ν) ≤ A * ‖f x‖ₑ
      have hKm : Measurable (fun y ↦ ‖K (y, x)‖ₑ) := by fun_prop
      rw [lintegral_mul_const _ hKm]
      exact mul_le_mul (hcol x) le_rfl zero_le zero_le
    _ = _ := lintegral_const_mul'' _ hf.enorm
end OAI.Analysis.Fourier.Restriction
end

section
open _root_.MeasureTheory Set
open scoped ENNReal
namespace OAI.Analysis.Fourier.Restriction
def gramKernel {X Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (K : Y × X → ℂ) (w : X × X) : ℂ :=
  ∫ y, K (y, w.1) * star (K (y, w.2)) ∂ν
theorem gramKernel_swap {X Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (K : Y × X → ℂ) (x z : X) :
    gramKernel ν K (z, x) = star (gramKernel ν K (x, z)) := by
  unfold gramKernel
  change _ = (starRingEnd ℂ) (∫ y, K (y, x) * star (K (y, z)) ∂ν)
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with y
  simp [mul_comm]
theorem measurable_gramKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) [SFinite ν] {K : Y × X → ℂ} (hK : Measurable K) :
    Measurable (gramKernel ν K) := by
  have hm : StronglyMeasurable (fun z : (X × X) × Y ↦
      K (z.2, z.1.1) * star (K (z.2, z.1.2))) := by
    apply Measurable.stronglyMeasurable
    fun_prop
  exact hm.integral_prod_right'.measurable
theorem integralKernel_mul_star {X Y : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (K : Y × X → ℂ) (f : X → ℂ) (y : Y) :
    integralKernel μ K f y * star (integralKernel μ K f y) =
      ∫ w : X × X, (K (y, w.1) * f w.1) * star (K (y, w.2) * f w.2) ∂μ.prod μ := by
  unfold integralKernel
  change (∫ x, K (y, x) * f x ∂μ) *
    (starRingEnd ℂ) (∫ x, K (y, x) * f x ∂μ) = _
  rw [← integral_conj]
  exact (integral_prod_mul _ _).symm
theorem integrable_gram_integrand
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [IsFiniteMeasure ν]
    {K : Y × X → ℂ} (hK : Measurable K)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ z, ‖K z‖ ≤ M)
    {f : X → ℂ} (hf : Integrable f μ) :
    Integrable (fun z : Y × (X × X) ↦
      (K (z.1, z.2.1) * f z.2.1) * star (K (z.1, z.2.2) * f z.2.2))
      (ν.prod (μ.prod μ)) := by
  have hdom : Integrable (fun z : Y × (X × X) ↦ M ^ 2 * (‖f z.2.1‖ * ‖f z.2.2‖))
      (ν.prod (μ.prod μ)) :=
    (integrable_const (M ^ 2 : ℝ)).mul_prod (hf.norm.mul_prod hf.norm)
  have hF1 : AEStronglyMeasurable (fun z : Y × (X × X) ↦ f z.2.1) (ν.prod (μ.prod μ)) :=
    hf.aestronglyMeasurable.comp_fst.comp_snd
  have hF2 : AEStronglyMeasurable (fun z : Y × (X × X) ↦ f z.2.2) (ν.prod (μ.prod μ)) :=
    hf.aestronglyMeasurable.comp_snd.comp_snd
  have hK1 : Measurable (fun z : Y × (X × X) ↦ K (z.1, z.2.1)) := by fun_prop
  have hK2 : Measurable (fun z : Y × (X × X) ↦ K (z.1, z.2.2)) := by fun_prop
  apply hdom.mono' ((hK1.aestronglyMeasurable.mul hF1).mul (hK2.aestronglyMeasurable.mul hF2).star)
  filter_upwards [] with z
  change ‖(K (z.1, z.2.1) * f z.2.1) * star (K (z.1, z.2.2) * f z.2.2)‖ ≤
    M ^ 2 * (‖f z.2.1‖ * ‖f z.2.2‖)
  simp only [norm_mul, norm_star]
  calc
    _ ≤ (M * ‖f z.2.1‖) * (M * ‖f z.2.2‖) := by gcongr <;> apply hbound
    _ = _ := by ring
theorem integralKernel_gram_identity
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [IsFiniteMeasure ν]
    {K : Y × X → ℂ} (hK : Measurable K)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ z, ‖K z‖ ≤ M)
    {f : X → ℂ} (hf : Integrable f μ) :
    (∫ y, integralKernel μ K f y * star (integralKernel μ K f y) ∂ν) =
      ∫ w : X × X, f w.1 * star (f w.2) * gramKernel ν K w ∂μ.prod μ := by
  calc
    _ = ∫ y, (∫ w : X × X,
        (K (y, w.1) * f w.1) * star (K (y, w.2) * f w.2) ∂μ.prod μ) ∂ν := by
      apply integral_congr_ae
      filter_upwards [] with y
      exact integralKernel_mul_star μ K f y
    _ = ∫ w : X × X, (∫ y,
        (K (y, w.1) * f w.1) * star (K (y, w.2) * f w.2) ∂ν) ∂μ.prod μ :=
      integral_integral_swap (integrable_gram_integrand μ ν hK hM hbound hf)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with w
      rw [gramKernel, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with y
      simp only [star_mul]
      ring
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal
namespace OAI.Analysis.Fourier.Restriction
def localizedFourierKernel {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (R : ℝ) (z ω ξ : Space n) : ℂ :=
  Complex.exp (-Complex.I * ((inner ℝ z ω : ℝ) : ℂ)) *
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump u R ξ) ω
theorem localizedFourierKernel_eq {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    {R : ℝ} (hR : 0 < R) (z ω ξ : Space n) :
    localizedFourierKernel u R z ω ξ =
      Complex.exp (-Complex.I * ((inner ℝ z ω : ℝ) : ℂ)) *
        ((R ^ n : ℝ) : ℂ) * OAI.Analysis.Fourier.LocalSmoothing.angularFourier u (R • (ω - ξ)) := by
  rw [localizedFourierKernel, angularFourier_translatedFrequencyBump u hR]
  simp only [Complex.real_smul, mul_assoc]
theorem continuous_localizedFourierKernel {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    {R : ℝ} (hR : 0 < R) (z : Space n) :
    Continuous (fun p : Space n × Space n ↦ localizedFourierKernel u R z p.1 p.2) := by
  simp_rw [localizedFourierKernel_eq u hR]
  have hF := continuous_angularFourier u.integrable
  fun_prop
theorem norm_localizedFourierKernel {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    {R : ℝ} (hR : 0 < R) (z ω ξ : Space n) :
    ‖localizedFourierKernel u R z ω ξ‖ = R ^ n * ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u (R • (ω - ξ))‖ := by
  rw [localizedFourierKernel_eq u hR]
  simp [Complex.norm_exp, abs_of_pos hR]
theorem star_fourier_translatedFrequencyBump {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ) = OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ)
    {R : ℝ} (hR : 0 < R) (ξ ω : Space n) :
    star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump u R ξ) ω) =
      OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump u R ξ) ω := by
  rw [angularFourier_translatedFrequencyBump u hR]
  simp only [star_smul, star_trivial, hu]
theorem localizedFourierKernel_gram {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ) = OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ)
    {R : ℝ} (hR : 0 < R) (z w ξ η : Space n) :
    (∫ ω, localizedFourierKernel u R z ω ξ *
      star (localizedFourierKernel u R w ω η) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) =
      OAI.Analysis.Fourier.Restriction.sphericalExtension (fun ω ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump u R ξ) ω *
        OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump u R η) ω) (w - z) := by
  apply integral_congr_ae
  filter_upwards [] with ω
  rw [localizedFourierKernel, localizedFourierKernel, star_mul,
    star_fourier_translatedFrequencyBump u hu hR]
  have hstar : star (Complex.exp (-Complex.I * ((inner ℝ w ω : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((inner ℝ w ω : ℝ) : ℂ)) := by
    simp [← Complex.exp_conj]
  rw [hstar]
  change _ = Complex.exp (Complex.I * ((inner ℝ (w - z) ω : ℝ) : ℂ)) * _
  rw [inner_sub_left, Complex.ofReal_sub]
  have hexp : Complex.exp (-Complex.I * ((inner ℝ z ω : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((inner ℝ w ω : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((inner ℝ w ω : ℝ) : ℂ) - ((inner ℝ z ω : ℝ) : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  calc
    _ = (Complex.exp (-Complex.I * ((inner ℝ z ω : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((inner ℝ w ω : ℝ) : ℂ))) *
      (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump u R ξ) ω *
        OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump u R η) ω) := by ring
    _ = _ := by rw [hexp]
theorem localizedFourierKernel_gram_decay {n : ℕ} (hn : 1 ≤ n)
    (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ) = OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ z w ξ η : Space n,
      ‖∫ ω, localizedFourierKernel u R z ω ξ *
        star (localizedFourierKernel u R w ω η) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n‖ ≤
      C * (R ^ n * R ^ (((n : ℝ) - 1) / 2)) ^ 2 *
        (1 + dist z w) ^ (-((n : ℝ) - 1) / 2) := by
  obtain ⟨C, hC, H⟩ := translatedFrequencyBump_product_decay hn u u
  refine ⟨C, hC, ?_⟩
  intro R hR z w ξ η
  rw [localizedFourierKernel_gram u hu (by linarith)]
  simpa only [dist_eq_norm, norm_sub_rev] using H R hR ξ η (w - z)
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal
namespace OAI.Analysis.Fourier.Restriction
theorem packetCap_subset_nearby_ball {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    {x : Space n} (hx : |‖x‖ - 1| ≤ δ) :
    OAI.MeasureTheory.Kakeya.packetCap δ (‖x‖⁻¹ • x) ⊆ ball x (2 * δ) := by
  have hx0 : 0 < ‖x‖ := by have := (abs_le.mp hx).1; linarith
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx0), inv_mul_cancel₀ hx0.ne']
  have hxu : x = ‖x‖ • u := by simp [u, smul_smul, hx0.ne']
  have hdist : dist u x = |‖x‖ - 1| := by
    rw [dist_eq_norm]
    nth_rw 1 [hxu]
    rw [show u - ‖x‖ • u = (1 - ‖x‖) • u by simp [sub_smul], norm_smul, hu,
      mul_one, Real.norm_eq_abs, abs_sub_comm]
  intro ω hω
  rw [mem_ball]
  have hcap : dist ω u ≤ δ / 32 := by simpa only [dist_eq_norm] using hω.2
  calc
    dist ω x ≤ dist ω u + dist u x := dist_triangle _ _ _
    _ ≤ δ / 32 + δ := add_le_add hcap (by simpa only [hdist] using hx)
    _ < 2 * δ := by linarith
theorem sphere_neighborhood_mass_lower {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ x : Space n,
      |‖x‖ - 1| ≤ δ → ENNReal.ofReal (c * δ ^ (n - 1)) ≤ OAI.Analysis.Fourier.Restriction.sphereMeasure n (ball x (2 * δ)) := by
  obtain ⟨c, C, hc, hC, H⟩ := packetCap_real_comparable hn
  refine ⟨c, hc, ?_⟩
  intro δ hδ hδhalf x hx
  have hx0 : 0 < ‖x‖ := by have := (abs_le.mp hx).1; linarith
  have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx0), inv_mul_cancel₀ hx0.ne']
  have HL := (H δ (‖x‖⁻¹ • x) hδ (by linarith) hu).1
  calc
    _ ≤ ENNReal.ofReal ((OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (OAI.MeasureTheory.Kakeya.packetCap δ (‖x‖⁻¹ • x))) :=
      ENNReal.ofReal_le_ofReal HL
    _ = OAI.Analysis.Fourier.Restriction.sphereMeasure n (OAI.MeasureTheory.Kakeya.packetCap δ (‖x‖⁻¹ • x)) := by
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ _ := measure_mono (packetCap_subset_nearby_ball hδ hδhalf hx)
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal
namespace OAI.Analysis.Fourier.Restriction
theorem sphere_ball_mass_upper {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 0 < ρ → ∀ x : Space n,
      OAI.Analysis.Fourier.Restriction.sphereMeasure n (ball x ρ) ≤ ENNReal.ofReal (C * ρ ^ (n - 1)) := by
  obtain ⟨c, A, hc, hA, H⟩ := packetCap_real_comparable hn
  let m := (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real univ
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  let C := (A + m + 1) * 64 ^ (n - 1)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro ρ hρ x
  have hcoeff : A ≤ A + m + 1 := by linarith
  have hfull : OAI.Analysis.Fourier.Restriction.sphereMeasure n univ = ENNReal.ofReal m := by
    dsimp [m]
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  by_cases hsmall : 64 * ρ ≤ 1
  · by_cases hex : ∃ v : Space n, ‖v‖ = 1 ∧ dist v x < ρ
    · obtain ⟨v, hv, hvx⟩ := hex
      have hsub : OAI.Analysis.Fourier.Restriction.sphereMeasure n (ball x ρ) ≤ OAI.Analysis.Fourier.Restriction.sphereMeasure n (OAI.MeasureTheory.Kakeya.packetCap (64 * ρ) v) := by
        apply measure_mono_ae
        filter_upwards [OAI.MeasureTheory.Kakeya.ae_sphereMeasure_norm n] with ω hω
        intro hωx
        refine ⟨hω, ?_⟩
        have ht := dist_triangle ω x v
        have hωx' : dist ω x < ρ := hωx
        rw [dist_comm x v] at ht
        rw [← dist_eq_norm]
        linarith
      have hcap := (H (64 * ρ) v (by positivity) hsmall hv).2
      calc
        _ ≤ OAI.Analysis.Fourier.Restriction.sphereMeasure n (OAI.MeasureTheory.Kakeya.packetCap (64 * ρ) v) := hsub
        _ = ENNReal.ofReal ((OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (OAI.MeasureTheory.Kakeya.packetCap (64 * ρ) v)) := by
          rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        _ ≤ ENNReal.ofReal (A * (64 * ρ) ^ (n - 1)) := ENNReal.ofReal_le_ofReal hcap
        _ ≤ ENNReal.ofReal (C * ρ ^ (n - 1)) := by
          apply ENNReal.ofReal_le_ofReal
          dsimp [C]
          rw [mul_pow, mul_assoc]
          exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
    · have hzero : OAI.Analysis.Fourier.Restriction.sphereMeasure n (ball x ρ) = 0 := by
        have hle : OAI.Analysis.Fourier.Restriction.sphereMeasure n (ball x ρ) ≤ OAI.Analysis.Fourier.Restriction.sphereMeasure n ∅ := by
          apply measure_mono_ae
          filter_upwards [OAI.MeasureTheory.Kakeya.ae_sphereMeasure_norm n] with ω hω
          intro hmem
          exact False.elim (hex ⟨ω, hω, hmem⟩)
        simpa only [measure_empty, nonpos_iff_eq_zero] using hle
      rw [hzero]
      exact bot_le
  · have hone : 1 ≤ (64 * ρ) ^ (n - 1) := one_le_pow₀ (by linarith)
    calc
      _ ≤ OAI.Analysis.Fourier.Restriction.sphereMeasure n univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal m := hfull
      _ ≤ ENNReal.ofReal (C * ρ ^ (n - 1)) := by
        apply ENNReal.ofReal_le_ofReal
        dsimp [C]
        rw [mul_assoc, ← mul_pow]
        calc
          m ≤ A + m + 1 := by linarith
          _ ≤ (A + m + 1) * (64 * ρ) ^ (n - 1) := le_mul_of_one_le_right (by positivity) hone
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal
namespace OAI.Analysis.Fourier.Restriction
theorem localizedFourierKernel_eq_zero {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0)
    {R : ℝ} (hR : 0 < R) (z ω ξ : Space n) (h : R⁻¹ ≤ dist ω ξ) :
    localizedFourierKernel u R z ω ξ = 0 := by
  rw [localizedFourierKernel_eq u hR, hu, mul_zero]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, ← dist_eq_norm]
  have H := mul_le_mul_of_nonneg_left h hR.le
  rw [mul_inv_cancel₀ hR.ne'] at H
  linarith
theorem enorm_localizedFourierKernel_le_indicator {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1)
    (hs : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0)
    {R : ℝ} (hR : 0 < R) (z ω ξ : Space n) :
    ‖localizedFourierKernel u R z ω ξ‖ₑ ≤
      (ball ξ R⁻¹).indicator (fun _ ↦ ENNReal.ofReal (R ^ n)) ω := by
  by_cases h : ω ∈ ball ξ R⁻¹
  · rw [indicator_of_mem h, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    rw [norm_localizedFourierKernel u hR]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hu (R • (ω - ξ))) (pow_nonneg hR.le n)
  · rw [indicator_of_notMem h, localizedFourierKernel_eq_zero u hs hR z ω ξ (by
      simpa only [mem_ball, not_lt] using h)]
    simp
theorem lintegral_localizedFourierKernel_le_ball {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1)
    (hs : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0)
    (μ : Measure (Space n)) {R : ℝ} (hR : 0 < R) (z ξ : Space n) :
    (∫⁻ ω, ‖localizedFourierKernel u R z ω ξ‖ₑ ∂μ) ≤
      ENNReal.ofReal (R ^ n) * μ (ball ξ R⁻¹) := by
  calc
    _ ≤ ∫⁻ ω, (ball ξ R⁻¹).indicator (fun _ ↦ ENNReal.ofReal (R ^ n)) ω ∂μ :=
      lintegral_mono (enorm_localizedFourierKernel_le_indicator u hu hs hR z · ξ)
    _ = _ := by rw [lintegral_indicator measurableSet_ball]; simp
theorem localizedFourierKernel_column {n : ℕ} (hn : 1 ≤ n)
    (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1)
    (hs : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ z ξ : Space n,
      (∫⁻ ω, ‖localizedFourierKernel u R z ω ξ‖ₑ ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        ENNReal.ofReal (C * R) := by
  obtain ⟨C, hC, HC⟩ := sphere_ball_mass_upper hn
  refine ⟨C, hC, ?_⟩
  intro R hR z ξ
  have hp : R ^ n = R ^ (n - 1) * R := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have he : R ^ n * (C * (R⁻¹) ^ (n - 1)) = C * R := by
    rw [hp, inv_pow]
    field_simp
  calc
    _ ≤ ENNReal.ofReal (R ^ n) * OAI.Analysis.Fourier.Restriction.sphereMeasure n (ball ξ R⁻¹) :=
      lintegral_localizedFourierKernel_le_ball u hu hs _ hR z ξ
    _ ≤ ENNReal.ofReal (R ^ n) * ENNReal.ofReal (C * (R⁻¹) ^ (n - 1)) :=
      mul_le_mul' le_rfl (HC R⁻¹ (inv_pos.mpr hR) ξ)
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity), he]
theorem localizedFourierKernel_row {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1)
    (hs : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0)
    {R : ℝ} (hR : 0 < R) (z ω : Space n) :
    (∫⁻ ξ, ‖localizedFourierKernel u R z ω ξ‖ₑ) ≤ volume (ball (0 : Space n) 1) := by
  have hpoint (ξ : Space n) : ‖localizedFourierKernel u R z ω ξ‖ₑ ≤
      (ball ω R⁻¹).indicator (fun _ ↦ ENNReal.ofReal (R ^ n)) ξ := by
    have H := enorm_localizedFourierKernel_le_indicator u hu hs hR z ω ξ
    by_cases h : ξ ∈ ball ω R⁻¹
    · have h' : ω ∈ ball ξ R⁻¹ := by simpa only [mem_ball, dist_comm] using h
      simpa only [indicator_of_mem h, indicator_of_mem h'] using H
    · have h' : ω ∉ ball ξ R⁻¹ := by simpa only [mem_ball, dist_comm] using h
      simpa only [indicator_of_notMem h, indicator_of_notMem h'] using H
  calc
    _ ≤ ∫⁻ ξ, (ball ω R⁻¹).indicator (fun _ ↦ ENNReal.ofReal (R ^ n)) ξ := lintegral_mono hpoint
    _ = ENNReal.ofReal (R ^ n) * volume (ball ω R⁻¹) := by
      rw [lintegral_indicator measurableSet_ball]; simp
    _ = volume (ball (0 : Space n) 1) := by
      rw [Measure.addHaar_ball_of_pos volume _ (inv_pos.mpr hR)]
      simp only [Space, finrank_euclideanSpace_fin]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hR.le n), ← mul_pow,
        mul_inv_cancel₀ hR.ne', one_pow, ENNReal.ofReal_one, one_mul]
end OAI.Analysis.Fourier.Restriction
end

section
open _root_.MeasureTheory Set
open scoped ENNReal
namespace OAI.Analysis.Fourier.Restriction
theorem lintegral_gramKernel_le_of_row_column
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [SFinite ν]
    {K : Y × X → ℂ} (hK : Measurable K) {A B : ℝ≥0∞}
    (hrow : ∀ y, (∫⁻ z, ‖K (y, z)‖ₑ ∂μ) ≤ B)
    (hcol : ∀ x, (∫⁻ y, ‖K (y, x)‖ₑ ∂ν) ≤ A) (x : X) :
    (∫⁻ z, ‖gramKernel ν K (x, z)‖ₑ ∂μ) ≤ B * A := by
  have hm : Measurable (fun w : X × Y ↦ ‖K (w.2, x)‖ₑ * ‖K (w.2, w.1)‖ₑ) := by
    fun_prop
  have hx : Measurable (fun y ↦ ‖K (y, x)‖ₑ) := by fun_prop
  calc
    _ ≤ ∫⁻ z, ∫⁻ y, ‖K (y, x)‖ₑ * ‖K (y, z)‖ₑ ∂ν ∂μ := by
      apply lintegral_mono
      intro z
      simpa only [gramKernel, ← ofReal_norm, norm_mul, norm_star,
        ENNReal.ofReal_mul (norm_nonneg _)] using
        enorm_integral_le_lintegral_enorm (μ := ν) (fun y ↦ K (y, x) * star (K (y, z)))
    _ = ∫⁻ y, ∫⁻ z, ‖K (y, x)‖ₑ * ‖K (y, z)‖ₑ ∂μ ∂ν :=
      lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ y, ‖K (y, x)‖ₑ * B ∂ν := by
      apply lintegral_mono
      intro y
      dsimp only
      rw [lintegral_const_mul _ (by fun_prop)]
      exact mul_le_mul' le_rfl (hrow y)
    _ = B * ∫⁻ y, ‖K (y, x)‖ₑ ∂ν := by
      simp_rw [mul_comm _ B]
      exact lintegral_const_mul B hx
    _ ≤ B * A := mul_le_mul' le_rfl (hcol x)
end OAI.Analysis.Fourier.Restriction
end

section
open _root_.MeasureTheory Set
namespace OAI.Analysis.Fourier.Restriction
theorem separated_decay_bound {a P D R N d : ℝ}
    (ha : 0 < a) (hP : P ≤ D * a) (hD : 1 ≤ D * a)
    (hR : 1 ≤ R) (hN : 1 ≤ N) (hsep : R ^ D * N ^ D ≤ d) :
    R ^ P * (1 + d) ^ (-a) ≤ N⁻¹ := by
  have hR0 : 0 < R := by linarith
  have hN0 : 0 < N := by linarith
  have hd : 0 < d := lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hR0 _) (Real.rpow_pos_of_pos hN0 _)) hsep
  have hden : R ^ P * N ≤ (1 + d) ^ a := by
    calc
      _ ≤ R ^ (D * a) * N ^ (D * a) := by
        apply mul_le_mul
        · exact Real.rpow_le_rpow_of_exponent_le hR hP
        · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN hD
        · exact hN0.le
        · positivity
      _ = (R ^ D * N ^ D) ^ a := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hR0.le,
          ← Real.rpow_mul hN0.le]
      _ ≤ (1 + d) ^ a := Real.rpow_le_rpow (by positivity) (by linarith) ha.le
  rw [Real.rpow_neg (by linarith : 0 ≤ 1 + d)]
  rw [← div_eq_mul_inv, ← one_div N,
    div_le_div_iff₀ (Real.rpow_pos_of_pos (by linarith : 0 < 1 + d) a) hN0, one_mul]
  exact hden
theorem sparse_dimension_decay {n : ℕ} (hn : 2 ≤ n) {R N d : ℝ}
    (hR : 1 ≤ R) (hN : 1 ≤ N)
    (hsep : R ^ ((16 : ℝ) * n) * N ^ ((16 : ℝ) * n) ≤ d) :
    (R ^ n * R ^ (((n : ℝ) - 1) / 2)) ^ 2 *
      (1 + d) ^ (-((n : ℝ) - 1) / 2) ≤ N⁻¹ := by
  let a : ℝ := ((n : ℝ) - 1) / 2
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < a := by dsimp [a]; linarith
  have hR0 : 0 < R := by linarith
  have hsq : (R ^ n * R ^ a) ^ 2 = R ^ (2 * ((n : ℝ) + a)) := by
    rw [← Real.rpow_natCast R n, ← Real.rpow_add hR0, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul hR0.le]
    congr 1
    ring
  simp only [neg_div]
  change (R ^ n * R ^ a) ^ 2 * (1 + d) ^ (-a) ≤ _
  rw [hsq]
  apply separated_decay_bound ha (D := 16 * n) _ _ hR hN hsep
  · dsimp [a]
    nlinarith [sq_nonneg ((n : ℝ) - 2)]
  · dsimp [a]
    nlinarith [sq_nonneg ((n : ℝ) - 2)]
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
namespace OAI.Analysis.Fourier.Restriction
def indexedLocalizedKernel {n N : ℕ} (u : SchwartzMap (Space n) ℂ)
    (R : ℝ) (z : Fin N → Space n) (p : Space n × (Fin N × Space n)) : ℂ :=
  localizedFourierKernel u R (z p.2.1) p.1 p.2.2
theorem measurable_indexedLocalizedKernel {n N : ℕ} (u : SchwartzMap (Space n) ℂ)
    {R : ℝ} (hR : 0 < R) (z : Fin N → Space n) :
    Measurable (indexedLocalizedKernel u R z) := by
  have hz : Measurable z := measurable_of_finite z
  have hF := (continuous_angularFourier u.integrable).measurable
  unfold indexedLocalizedKernel
  simp_rw [localizedFourierKernel_eq u hR]
  fun_prop
theorem norm_indexedLocalizedKernel_le {n N : ℕ} (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1) {R : ℝ} (hR : 0 < R)
    (z : Fin N → Space n) (p : Space n × (Fin N × Space n)) :
    ‖indexedLocalizedKernel u R z p‖ ≤ R ^ n := by
  rw [indexedLocalizedKernel, norm_localizedFourierKernel u hR]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (hu _) (pow_nonneg hR.le n)
theorem finite_diagonal_sum_le {N : ℕ} (i : Fin N) (f : Fin N → ℝ≥0∞)
    {A D : ℝ≥0∞} (hi : f i ≤ A) (hj : ∀ j, j ≠ i → f j ≤ D) :
    ∑ j, f j ≤ A + (N : ℝ≥0∞) * D := by
  have H (j : Fin N) : f j ≤ (if j = i then A else 0) + D := by
    by_cases h : j = i
    · subst j
      simpa only [if_pos] using hi.trans (le_add_right le_rfl)
    · simpa only [if_neg h, zero_add] using hj j h
  calc
    _ ≤ ∑ j, ((if j = i then A else 0) + D) := Finset.sum_le_sum (fun j _ ↦ H j)
    _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
namespace OAI.Analysis.Fourier.Restriction
theorem indexedLocalizedKernel_gram_bound {n : ℕ} (hn : 2 ≤ n)
    (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1)
    (hr : ∀ ξ, star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ) = OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ)
    (hs : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0) :
    ∃ A B : ℝ, 0 < A ∧ 0 ≤ B ∧ ∀ (N : ℕ) (R : ℝ), 1 ≤ R →
      ∀ z : Fin N → Space n,
      (∀ i j, i ≠ j → R ^ (16 * n) * (N : ℝ) ^ (16 * n) ≤ dist (z i) (z j)) →
      ∀ ν : Measure (Space n), SFinite ν → ν ≤ volume → ∀ x : Fin N × Space n,
      (∫⁻ y, ‖gramKernel (OAI.Analysis.Fourier.Restriction.sphereMeasure n) (indexedLocalizedKernel u R z) (x, y)‖ₑ
        ∂(Measure.count.prod ν)) ≤
        volume (ball (0 : Space n) 1) * ENNReal.ofReal (A * R) +
          ENNReal.ofReal B * ν univ := by
  obtain ⟨A, hA, HA⟩ := localizedFourierKernel_column (by omega : 1 ≤ n) u hu hs
  obtain ⟨B, hB, HB⟩ := localizedFourierKernel_gram_decay (by omega : 1 ≤ n) u hr
  refine ⟨A, B, hA, hB, ?_⟩
  intro N R hR z hsep ν hνfinite hν x
  let := hνfinite
  have hR0 : 0 < R := by linarith
  have hN : 1 ≤ N := Nat.succ_le_of_lt (Nat.zero_lt_of_lt x.1.isLt)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt x.1.isLt)
  have hNm : (1 : ℝ) ≤ N := by exact_mod_cast hN
  let K := indexedLocalizedKernel u R z
  have hK : Measurable K := measurable_indexedLocalizedKernel u hR0 z
  have hG : Measurable (fun y : Fin N × Space n ↦ ‖gramKernel (OAI.Analysis.Fourier.Restriction.sphereMeasure n) K (x, y)‖ₑ) := by
    have := measurable_gramKernel (OAI.Analysis.Fourier.Restriction.sphereMeasure n) hK
    fun_prop
  rw [lintegral_prod _ hG.aemeasurable, lintegral_count, tsum_fintype]
  have hdiag : (∫⁻ η, ‖gramKernel (OAI.Analysis.Fourier.Restriction.sphereMeasure n) K (x, (x.1, η))‖ₑ ∂ν) ≤
      volume (ball (0 : Space n) 1) * ENNReal.ofReal (A * R) := by
    have hrow (ω : Space n) : (∫⁻ η, ‖localizedFourierKernel u R (z x.1) ω η‖ₑ ∂ν) ≤
        volume (ball (0 : Space n) 1) :=
      (lintegral_mono' hν le_rfl).trans (localizedFourierKernel_row u hu hs hR0 (z x.1) ω)
    exact lintegral_gramKernel_le_of_row_column ν (OAI.Analysis.Fourier.Restriction.sphereMeasure n)
      (K := fun p : Space n × Space n ↦ localizedFourierKernel u R (z x.1) p.1 p.2)
      (continuous_localizedFourierKernel u hR0 (z x.1)).measurable hrow (HA R hR0 (z x.1)) x.2
  have hoff (j : Fin N) (hj : j ≠ x.1) :
      (∫⁻ η, ‖gramKernel (OAI.Analysis.Fourier.Restriction.sphereMeasure n) K (x, (j, η))‖ₑ ∂ν) ≤
      ENNReal.ofReal (B / N) * ν univ := by
    calc
      _ ≤ ∫⁻ _η : Space n, ENNReal.ofReal (B / N) ∂ν := by
        apply lintegral_mono
        intro η
        dsimp only
        rw [← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        have H := HB R hR (z x.1) (z j) x.2 η
        have hsep' : R ^ ((16 : ℝ) * n) * (N : ℝ) ^ ((16 : ℝ) * n) ≤ dist (z x.1) (z j) := by
          rw [show (16 : ℝ) * n = ((16 * n : ℕ) : ℝ) by push_cast; rfl,
            Real.rpow_natCast, Real.rpow_natCast]
          exact hsep x.1 j (Ne.symm hj)
        have Hd := sparse_dimension_decay hn hR hNm hsep'
        change ‖∫ ω, localizedFourierKernel u R (z x.1) ω x.2 *
          star (localizedFourierKernel u R (z j) ω η) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n‖ ≤ B / N
        apply H.trans
        calc
          _ = B * ((R ^ n * R ^ (((n : ℝ) - 1) / 2)) ^ 2 *
            (1 + dist (z x.1) (z j)) ^ (-((n : ℝ) - 1) / 2)) := by ring
          _ ≤ B * (N : ℝ)⁻¹ := mul_le_mul_of_nonneg_left Hd hB
          _ = _ := by rw [div_eq_mul_inv]
      _ = _ := lintegral_const _
  have Hsum := finite_diagonal_sum_le x.1
    (fun j ↦ ∫⁻ η, ‖gramKernel (OAI.Analysis.Fourier.Restriction.sphereMeasure n) K (x, (j, η))‖ₑ ∂ν) hdiag hoff
  apply Hsum.trans
  have hscale : (N : ℝ≥0∞) * ENNReal.ofReal (B / N) = ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    field_simp
  rw [← mul_assoc, hscale]
end OAI.Analysis.Fourier.Restriction
end

section
open _root_.MeasureTheory Set
open scoped ENNReal
namespace OAI.Analysis.Fourier.Restriction
theorem norm_integralKernel_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {K : Y × X → ℂ} (hK : Measurable K)
    {M : ℝ} (hbound : ∀ z, ‖K z‖ ≤ M)
    {f : X → ℂ} (hf : Integrable f μ) (y : Y) :
    ‖integralKernel μ K f y‖ ≤ M * ∫ x, ‖f x‖ ∂μ := by
  calc
    _ ≤ ∫ x, ‖K (y, x) * f x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, M * ‖f x‖ ∂μ := by
      apply integral_mono (integrable_kernel_mul μ hK hbound hf y).norm (hf.norm.const_mul M)
      intro x
      change ‖K (y, x) * f x‖ ≤ M * ‖f x‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hbound _) (norm_nonneg _)
    _ = _ := integral_const_mul _ _
theorem lintegral_sq_eq_enorm_integral_mul_star
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    {u : Y → ℂ} (hu : MemLp u 2 ν) :
    (∫⁻ y, ‖u y‖ₑ ^ (2 : ℝ) ∂ν) = ‖∫ y, u y * star (u y) ∂ν‖ₑ := by
  have hi : Integrable (fun y ↦ ‖u y‖ ^ 2) ν := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      hu.integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have he (y : Y) : u y * star (u y) = ((‖u y‖ ^ 2 : ℝ) : ℂ) := by
    change u y * (starRingEnd ℂ) (u y) = ((‖u y‖ ^ 2 : ℝ) : ℂ)
    simpa only [Complex.ofReal_pow] using Complex.mul_conj' (u y)
  simp_rw [he]
  rw [integral_complex_ofReal, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg (fun y ↦ sq_nonneg _)),
    ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun y ↦ sq_nonneg _))]
  apply lintegral_congr
  intro y
  simp only [ENNReal.rpow_two, pow_two, ← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg _)]
theorem lintegral_sq_integralKernel_le_of_measurable
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [IsFiniteMeasure ν]
    {K : Y × X → ℂ} (hK : Measurable K)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ z, ‖K z‖ ≤ M)
    {B : ℝ≥0∞} (hgram : ∀ x, (∫⁻ z, ‖gramKernel ν K (x, z)‖ₑ ∂μ) ≤ B)
    {f : X → ℂ} (hfm : Measurable f) (hf : Integrable f μ) :
    (∫⁻ y, ‖integralKernel μ K f y‖ₑ ^ (2 : ℝ) ∂ν) ≤
      B * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
  have hT : MemLp (integralKernel μ K f) 2 ν :=
    MemLp.of_bound (measurable_integralKernel μ hK hf.aestronglyMeasurable).aestronglyMeasurable
      (M * ∫ x, ‖f x‖ ∂μ) (Filter.Eventually.of_forall (norm_integralKernel_le μ hK hbound hf))
  rw [lintegral_sq_eq_enorm_integral_mul_star ν hT,
    integralKernel_gram_identity μ ν hK hM hbound hf]
  apply schur_complex_quadratic_bound μ (measurable_gramKernel ν hK) hfm hgram
  intro z
  have he (x : X) : ‖gramKernel ν K (x, z)‖ₑ = ‖gramKernel ν K (z, x)‖ₑ := by
    rw [gramKernel_swap ν K z x]
    simp
  simp_rw [he]
  exact hgram z
theorem lintegral_sq_integralKernel_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [IsFiniteMeasure ν]
    {K : Y × X → ℂ} (hK : Measurable K)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ z, ‖K z‖ ≤ M)
    {B : ℝ≥0∞} (hgram : ∀ x, (∫⁻ z, ‖gramKernel ν K (x, z)‖ₑ ∂μ) ≤ B)
    {f : X → ℂ} (hf : Integrable f μ) :
    (∫⁻ y, ‖integralKernel μ K f y‖ₑ ^ (2 : ℝ) ∂ν) ≤
      B * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
  let g := hf.aestronglyMeasurable.mk f
  have hfg : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg : Integrable g μ := hf.congr hfg
  rw [integralKernel_congr_ae μ K hfg]
  have H := lintegral_sq_integralKernel_le_of_measurable μ ν hK hM hbound hgram
    hf.aestronglyMeasurable.measurable_mk hg
  have he : (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hfg] with x hx
    rw [hx]
  rwa [he] at H
end OAI.Analysis.Fourier.Restriction
end

section
open _root_.MeasureTheory Set
open scoped ENNReal
namespace OAI.Analysis.Fourier.Restriction
theorem lintegral_power_Ici {b q : ℝ} (hb : 0 < b) (hq : q < -1) :
    (∫⁻ t : ℝ in Ici b, ENNReal.ofReal t ^ q) =
      ENNReal.ofReal (b ^ (q + 1) / (-q - 1)) := by
  rw [← restrict_Ioi_eq_restrict_Ici]
  have hi := integrableOn_Ioi_rpow_of_lt hq hb
  calc
    _ = ∫⁻ t : ℝ in Ioi b, ENNReal.ofReal (t ^ q) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact ENNReal.ofReal_rpow_of_pos (hb.trans ht)
    _ = ENNReal.ofReal (∫ t : ℝ in Ioi b, t ^ q) :=
      (ofReal_integral_eq_lintegral_ofReal hi (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact Real.rpow_nonneg (hb.trans ht).le _)).symm
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt hq hb]
      congr 1
      rw [show -q - 1 = -(q + 1) by ring, div_neg, neg_div]
theorem lintegral_weighted_head_square {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {f : X → ℝ} (hf : Measurable f)
    (hfn : ∀ x, 0 ≤ f x) {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    (∫⁻ t in Ioi (0 : ℝ),
      (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ (2 : ℝ) ∂μ) *
        ENNReal.ofReal t ^ (p - 3)) =
      ENNReal.ofReal (1 / (2 - p)) * ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ := by
  let F : X × ℝ → ℝ≥0∞ := {z | f z.1 ≤ z.2}.indicator
    (fun z ↦ ENNReal.ofReal (f z.1) ^ (2 : ℝ) * ENNReal.ofReal z.2 ^ (p - 3))
  have hF : Measurable F :=
    (((hf.comp measurable_fst).ennreal_ofReal.pow_const (2 : ℝ)).mul
      (measurable_snd.ennreal_ofReal.pow_const (p - 3))).indicator
      (measurableSet_le (hf.comp measurable_fst) measurable_snd)
  have hleft (t : ℝ) : (∫⁻ x, F (x, t) ∂μ) =
      (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ (2 : ℝ) ∂μ) *
        ENNReal.ofReal t ^ (p - 3) := by
    change (∫⁻ x, {x | f x ≤ t}.indicator
      (fun x ↦ ENNReal.ofReal (f x) ^ (2 : ℝ) * ENNReal.ofReal t ^ (p - 3)) x ∂μ) = _
    rw [lintegral_indicator (measurableSet_le hf measurable_const),
      lintegral_mul_const _ (hf.ennreal_ofReal.pow_const (2 : ℝ))]
  have hright (x : X) : (∫⁻ t in Ioi (0 : ℝ), F (x, t)) =
      ENNReal.ofReal (1 / (2 - p)) * ENNReal.ofReal (f x) ^ p := by
    by_cases hx0 : f x = 0
    · simp [F, Set.indicator_apply, hx0, show 0 < p by linarith]
    have hx : 0 < f x := lt_of_le_of_ne (hfn x) (Ne.symm hx0)
    change (∫⁻ t in Ioi (0 : ℝ), (Ici (f x)).indicator
      (fun t ↦ ENNReal.ofReal (f x) ^ (2 : ℝ) * ENNReal.ofReal t ^ (p - 3)) t) = _
    rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      inter_eq_left.mpr (by intro t ht; exact hx.trans_le ht),
      lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top),
      lintegral_power_Ici hx (by linarith)]
    have hd : 0 < 2 - p := by linarith
    simp only [show p - 3 + 1 = p - 2 by ring, show -(p - 3) - 1 = 2 - p by ring]
    rw [ENNReal.ofReal_div_of_pos hd, ← ENNReal.ofReal_rpow_of_pos hx,
      ENNReal.ofReal_div_of_pos hd, ENNReal.ofReal_one]
    have he : ENNReal.ofReal (f x) ^ (2 : ℝ) * ENNReal.ofReal (f x) ^ (p - 2) =
        ENNReal.ofReal (f x) ^ p := by
      rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_ne_zero_iff.mpr hx) ENNReal.ofReal_ne_top]
      congr 1
      ring
    simp only [div_eq_mul_inv, one_mul]
    rw [← mul_assoc, he, mul_comm]
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, F (x, t) ∂μ := by simp_rw [hleft]
    _ = ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), F (x, t)) ∂μ :=
      (lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Ioi (0 : ℝ)))
        (f := fun x t ↦ F (x, t)) hF.aemeasurable).symm
    _ = _ := by
      simp_rw [hright]
      exact lintegral_const_mul _ (hf.ennreal_ofReal.pow_const p)
end OAI.Analysis.Fourier.Restriction
end

section
open _root_.MeasureTheory Set
open scoped ENNReal
namespace OAI.Analysis.Fourier.Restriction
theorem measurable_tailMoment {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {f : X → ℝ} (hf : Measurable f) (a : ℝ) :
    Measurable (fun t : ℝ ↦ ∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ a ∂μ) := by
  let F : ℝ × X → ℝ≥0∞ := {z | z.1 < f z.2}.indicator
    (fun z ↦ ENNReal.ofReal (f z.2) ^ a)
  have hF : Measurable F := ((hf.comp measurable_snd).ennreal_ofReal.pow_const a).indicator
    (measurableSet_lt measurable_fst (hf.comp measurable_snd))
  have h := hF.lintegral_prod_right' (ν := μ)
  convert h using 1
  funext t
  change _ = ∫⁻ x, {x | t < f x}.indicator (fun x ↦ ENNReal.ofReal (f x) ^ a) x ∂μ
  rw [lintegral_indicator (measurableSet_lt measurable_const hf)]
theorem measurable_headMoment {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {f : X → ℝ} (hf : Measurable f) (a : ℝ) :
    Measurable (fun t : ℝ ↦ ∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ a ∂μ) := by
  let F : ℝ × X → ℝ≥0∞ := {z | f z.2 ≤ z.1}.indicator
    (fun z ↦ ENNReal.ofReal (f z.2) ^ a)
  have hF : Measurable F := ((hf.comp measurable_snd).ennreal_ofReal.pow_const a).indicator
    (measurableSet_le (hf.comp measurable_snd) measurable_fst)
  have h := hF.lintegral_prod_right' (ν := μ)
  convert h using 1
  funext t
  change _ = ∫⁻ x, {x | f x ≤ t}.indicator (fun x ↦ ENNReal.ofReal (f x) ^ a) x ∂μ
  rw [lintegral_indicator (measurableSet_le hf measurable_const)]
theorem power_moment_le_of_two_truncations
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y)
    {f : X → ℝ} {u : Y → ℝ} (hf : Measurable f) (hu : Measurable u)
    (hfn : ∀ x, 0 ≤ f x) (hun : ∀ y, 0 ≤ u y)
    {p : ℝ} (hp : 1 < p) (hp2 : p < 2) {A B : ℝ≥0∞}
    (hweak : ∀ t > 0, ν {y | t < u y} ≤
      A / ENNReal.ofReal t * (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) +
      B / ENNReal.ofReal t ^ (2 : ℝ) *
        (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ (2 : ℝ) ∂μ)) :
    (∫⁻ y, ENNReal.ofReal (u y) ^ p ∂ν) ≤
      (A * ENNReal.ofReal (p / (p - 1)) + B * ENNReal.ofReal (p / (2 - p))) *
        ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  have htail : Measurable (fun t : ℝ ↦
      (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) * ENNReal.ofReal t ^ (p - 2)) := by
    convert (measurable_tailMoment μ hf 1).mul
      (measurable_id.ennreal_ofReal.pow_const (p - 2)) using 1
    funext t
    simp only [Pi.mul_apply, ENNReal.rpow_one, id_eq]
  have hhead : Measurable (fun t : ℝ ↦
      (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ (2 : ℝ) ∂μ) * ENNReal.ofReal t ^ (p - 3)) := by
    convert (measurable_headMoment μ hf 2).mul
      (measurable_id.ennreal_ofReal.pow_const (p - 3)) using 1
    funext t
    rfl
  have hAtail : Measurable (fun t : ℝ ↦ (A * ENNReal.ofReal p) *
      ((∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) * ENNReal.ofReal t ^ (p - 2))) := by
    convert! (measurable_const (a := A * ENNReal.ofReal p)).mul htail using 1
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ν {y | t < u y} * ENNReal.ofReal p *
        ENNReal.ofReal t ^ (p - 1) := OAI.Analysis.Fourier.SquareFunction.lintegral_power_layercake ν hu hun hp0
    _ ≤ ∫⁻ t in Ioi (0 : ℝ),
        (A * ENNReal.ofReal p) *
          ((∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) * ENNReal.ofReal t ^ (p - 2)) +
        (B * ENNReal.ofReal p) *
          ((∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ (2 : ℝ) ∂μ) * ENNReal.ofReal t ^ (p - 3)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 := ENNReal.ofReal_ne_zero_iff.mpr ht
      have he1 : ENNReal.ofReal t ^ (p - 2) = ENNReal.ofReal t ^ (p - 1) / ENNReal.ofReal t := by
        simpa only [show p - 1 - 1 = p - 2 by ring, ENNReal.rpow_one] using
          ENNReal.rpow_sub (x := ENNReal.ofReal t) (p - 1) 1 ht0 ENNReal.ofReal_ne_top
      have he2 : ENNReal.ofReal t ^ (p - 3) =
          ENNReal.ofReal t ^ (p - 1) / ENNReal.ofReal t ^ (2 : ℝ) := by
        simpa only [show p - 1 - 2 = p - 3 by ring] using
          ENNReal.rpow_sub (x := ENNReal.ofReal t) (p - 1) 2 ht0 ENNReal.ofReal_ne_top
      calc
        _ ≤ (A / ENNReal.ofReal t * (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) +
            B / ENNReal.ofReal t ^ (2 : ℝ) *
              (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ (2 : ℝ) ∂μ)) *
            ENNReal.ofReal p * ENNReal.ofReal t ^ (p - 1) := by gcongr; exact hweak t ht
        _ = _ := by
          rw [he1, he2]
          simp only [div_eq_mul_inv]
          ring
    _ = (A * ENNReal.ofReal p) * (ENNReal.ofReal (1 / (p - 1)) *
          ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ) +
        (B * ENNReal.ofReal p) * (ENNReal.ofReal (1 / (2 - p)) *
          ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ) := by
      rw [lintegral_add_left hAtail,
        lintegral_const_mul _ htail, lintegral_const_mul _ hhead,
        OAI.Analysis.Fourier.SquareFunction.lintegral_weighted_tail μ hf hfn (by linarith : -1 < p - 2),
        lintegral_weighted_head_square μ hf hfn hp hp2]
      simp only [show p - 2 + 1 = p - 1 by ring, show p - 2 + 2 = p by ring]
    _ = _ := by
      have h1 : ENNReal.ofReal p * ENNReal.ofReal (1 / (p - 1)) = ENNReal.ofReal (p / (p - 1)) := by
        rw [← ENNReal.ofReal_mul hp0.le]
        congr 1
        ring
      have h2 : ENNReal.ofReal p * ENNReal.ofReal (1 / (2 - p)) = ENNReal.ofReal (p / (2 - p)) := by
        rw [← ENNReal.ofReal_mul hp0.le]
        congr 1
        ring
      simp only [← mul_assoc, add_mul]
      rw [mul_assoc A (ENNReal.ofReal p) (ENNReal.ofReal (1 / (p - 1))), h1,
        mul_assoc B (ENNReal.ofReal p) (ENNReal.ofReal (1 / (2 - p))), h2]
end OAI.Analysis.Fourier.Restriction
end

section
open _root_.MeasureTheory Set
open scoped ENNReal
namespace OAI.Analysis.Fourier.Restriction
theorem measure_norm_gt_le_moment {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) {g : Y → ℂ} (hg : Measurable g)
    {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    ν {y | t < ‖g y‖} ≤ (∫⁻ y, ‖g y‖ₑ ^ p ∂ν) / ENNReal.ofReal t ^ p := by
  have hsubset : {y | t < ‖g y‖} ⊆ {y | ENNReal.ofReal t ^ p ≤ ‖g y‖ₑ ^ p} := by
    intro y hy
    apply ENNReal.rpow_le_rpow _ hp.le
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hy.le
  exact (measure_mono hsubset).trans (meas_ge_le_lintegral_div
    (hg.enorm.pow_const p).aemeasurable (by positivity)
    (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top))
end OAI.Analysis.Fourier.Restriction
end

section
open _root_.MeasureTheory Set
open scoped ENNReal
namespace OAI.Analysis.Fourier.Restriction
theorem operator_half_moment_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y)
    (T : (X → ℂ) → Y → ℂ)
    (hTm : ∀ g, Integrable g μ → Measurable (T g))
    (hadd : ∀ g h, Integrable g μ → Integrable h μ → ∀ y,
      T (fun x ↦ g x + h x) y = T g y + T h y)
    {A B : ℝ≥0∞}
    (h1 : ∀ g, Integrable g μ → (∫⁻ y, ‖T g y‖ₑ ∂ν) ≤ A * ∫⁻ x, ‖g x‖ₑ ∂μ)
    (h2 : ∀ g, Integrable g μ → MemLp g 2 μ →
      (∫⁻ y, ‖T g y‖ₑ ^ (2 : ℝ) ∂ν) ≤ B * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ)
    {f : X → ℂ} (hf : Measurable f) (hf1 : Integrable f μ)
    {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    (∫⁻ y, ENNReal.ofReal (‖T f y‖ / 2) ^ p ∂ν) ≤
      (A * ENNReal.ofReal (p / (p - 1)) + B * ENNReal.ofReal (p / (2 - p))) *
        ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  have H := power_moment_le_of_two_truncations μ ν hf.norm
    ((hTm f hf1).norm.div_const 2) (fun x ↦ norm_nonneg _) (fun y ↦ by positivity) hp hp2
      (A := A) (B := B)
  simp only [ofReal_norm] at H
  apply H
  intro t ht
  have hhi := integrable_amplitudeHigh hf hf1 t
  have hlo := integrable_amplitudeLow hf hf1 t
  have hlo2 := memLp_amplitudeLow_two hf hf1 ht.le
  have htriangle (y : Y) : ‖T f y‖ ≤
      ‖T (amplitudeHigh f t) y‖ + ‖T (amplitudeLow f t) y‖ := by
    have heq := hadd (amplitudeHigh f t) (amplitudeLow f t) hhi hlo y
    rw [amplitudeHigh_add_low] at heq
    rw [heq]
    exact norm_add_le _ _
  have hhigh : ν {y | t < ‖T (amplitudeHigh f t) y‖} ≤
      A / ENNReal.ofReal t * ∫⁻ x in {x | t < ‖f x‖}, ‖f x‖ₑ ∂μ := by
    have HM := measure_norm_gt_le_moment ν (hTm _ hhi) (by norm_num : (0 : ℝ) < 1) ht
    simp only [ENNReal.rpow_one] at HM
    calc
      _ ≤ (∫⁻ y, ‖T (amplitudeHigh f t) y‖ₑ ∂ν) / ENNReal.ofReal t := HM
      _ ≤ (A * ∫⁻ x, ‖amplitudeHigh f t x‖ₑ ∂μ) / ENNReal.ofReal t := by gcongr; exact h1 _ hhi
      _ = _ := by rw [lintegral_amplitudeHigh μ hf]; simp only [div_eq_mul_inv]; ring
  have hlow : ν {y | t < ‖T (amplitudeLow f t) y‖} ≤
      B / ENNReal.ofReal t ^ (2 : ℝ) *
        ∫⁻ x in {x | ‖f x‖ ≤ t}, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
    calc
      _ ≤ (∫⁻ y, ‖T (amplitudeLow f t) y‖ₑ ^ (2 : ℝ) ∂ν) / ENNReal.ofReal t ^ (2 : ℝ) :=
        measure_norm_gt_le_moment ν (hTm _ hlo) (by norm_num) ht
      _ ≤ (B * ∫⁻ x, ‖amplitudeLow f t x‖ₑ ^ (2 : ℝ) ∂μ) /
          ENNReal.ofReal t ^ (2 : ℝ) := by gcongr; exact h2 _ hlo hlo2
      _ = _ := by rw [lintegral_amplitudeLow_sq μ hf]; simp only [div_eq_mul_inv]; ring
  calc
    _ ≤ ν ({y | t < ‖T (amplitudeHigh f t) y‖} ∪ {y | t < ‖T (amplitudeLow f t) y‖}) := by
      apply measure_mono
      intro y hy
      change t < ‖T f y‖ / 2 at hy
      by_contra hc
      have hc' := not_or.mp hc
      have hh : ‖T (amplitudeHigh f t) y‖ ≤ t := le_of_not_gt hc'.1
      have hl : ‖T (amplitudeLow f t) y‖ ≤ t := le_of_not_gt hc'.2
      have := htriangle y
      linarith
    _ ≤ ν {y | t < ‖T (amplitudeHigh f t) y‖} + ν {y | t < ‖T (amplitudeLow f t) y‖} :=
      measure_union_le _ _
    _ ≤ _ := add_le_add hhigh hlow
theorem eLpNorm_le_of_half_moment
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y)
    {f : X → ℂ} {u : Y → ℂ} (hf : AEStronglyMeasurable f μ) (hu : Measurable u)
    {p : ℝ} (hp : 0 < p) {C : ℝ≥0∞}
    (h : (∫⁻ y, ENNReal.ofReal (‖u y‖ / 2) ^ p ∂ν) ≤
      C * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ) :
    eLpNorm u (ENNReal.ofReal p) ν ≤
      2 * C ^ (1 / p) * eLpNorm f (ENNReal.ofReal p) μ := by
  have hm : Measurable (fun y ↦ ENNReal.ofReal (‖u y‖ / 2) ^ p) :=
    (hu.norm.div_const 2).ennreal_ofReal.pow_const p
  have H : eLpNorm u (ENNReal.ofReal p) ν ^ p ≤
      ((2 : ℝ≥0∞) ^ p * C) * eLpNorm f (ENNReal.ofReal p) μ ^ p := by
    rw [OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hp hu.aestronglyMeasurable,
      OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hp hf]
    calc
      _ = ∫⁻ y, (2 : ℝ≥0∞) ^ p * ENNReal.ofReal (‖u y‖ / 2) ^ p ∂ν := by
        apply lintegral_congr
        intro y
        have hx : ENNReal.ofReal ‖u y‖ = ENNReal.ofReal (2 : ℝ) *
            ENNReal.ofReal (‖u y‖ / 2) := by
          rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1
          ring
        rw [ofReal_norm, ENNReal.ofReal_ofNat] at hx
        rw [hx, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      _ = (2 : ℝ≥0∞) ^ p * ∫⁻ y, ENNReal.ofReal (‖u y‖ / 2) ^ p ∂ν :=
        lintegral_const_mul _ hm
      _ ≤ (2 : ℝ≥0∞) ^ p * (C * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ) := by gcongr
      _ = _ := by ring
  have H' := ENNReal.rpow_le_rpow H (le_of_lt (one_div_pos.mpr hp))
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt (one_div_pos.mpr hp)),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] using H'
theorem eLpNorm_operator_le_of_L1_L2
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y)
    (T : (X → ℂ) → Y → ℂ)
    (hTm : ∀ g, Integrable g μ → Measurable (T g))
    (hadd : ∀ g h, Integrable g μ → Integrable h μ → ∀ y,
      T (fun x ↦ g x + h x) y = T g y + T h y)
    {A B : ℝ≥0∞}
    (h1 : ∀ g, Integrable g μ → (∫⁻ y, ‖T g y‖ₑ ∂ν) ≤ A * ∫⁻ x, ‖g x‖ₑ ∂μ)
    (h2 : ∀ g, Integrable g μ → MemLp g 2 μ →
      (∫⁻ y, ‖T g y‖ₑ ^ (2 : ℝ) ∂ν) ≤ B * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ)
    {f : X → ℂ} (hf : Measurable f) (hf1 : Integrable f μ)
    {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    eLpNorm (T f) (ENNReal.ofReal p) ν ≤
      2 * (A * ENNReal.ofReal (p / (p - 1)) + B * ENNReal.ofReal (p / (2 - p))) ^ (1 / p) *
        eLpNorm f (ENNReal.ofReal p) μ :=
  eLpNorm_le_of_half_moment μ ν hf.aestronglyMeasurable (hTm f hf1) (by linarith)
    (operator_half_moment_le μ ν T hTm hadd h1 h2 hf hf1 hp hp2)
end OAI.Analysis.Fourier.Restriction
end

section
open _root_.MeasureTheory Set
open scoped ENNReal
namespace OAI.Analysis.Fourier.Restriction
theorem eLpNorm_integralKernel_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [IsFiniteMeasure ν]
    {K : Y × X → ℂ} (hK : Measurable K)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ z, ‖K z‖ ≤ M)
    {A B : ℝ≥0∞}
    (hcol : ∀ x, (∫⁻ y, ‖K (y, x)‖ₑ ∂ν) ≤ A)
    (hgram : ∀ x, (∫⁻ z, ‖gramKernel ν K (x, z)‖ₑ ∂μ) ≤ B)
    {f : X → ℂ} (hfm : Measurable f) (hf : Integrable f μ)
    {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    eLpNorm (integralKernel μ K f) (ENNReal.ofReal p) ν ≤
      2 * (A * ENNReal.ofReal (p / (p - 1)) + B * ENNReal.ofReal (p / (2 - p))) ^ (1 / p) *
        eLpNorm f (ENNReal.ofReal p) μ := by
  apply eLpNorm_operator_le_of_L1_L2 μ ν (integralKernel μ K)
    (fun g hg ↦ measurable_integralKernel μ hK hg.aestronglyMeasurable)
    (fun g h hg hh y ↦ integralKernel_add μ hK hbound hg hh y)
    (fun g hg ↦ lintegral_integralKernel_le μ ν hK hg.aestronglyMeasurable hcol)
    (fun g hg _ ↦ lintegral_sq_integralKernel_le μ ν hK hM hbound hgram hg) hfm hf hp hp2
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
namespace OAI.Analysis.Fourier.Restriction
theorem sparse_integralKernel_bound {n : ℕ} (hn : 2 ≤ n)
    (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1)
    (hr : ∀ ξ, star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ) = OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ)
    (hs : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0)
    {p : ℝ} (hp : 1 < p) (hp2 : p < 2) {V : ℝ≥0∞} (hV : V ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (N : ℕ) (R : ℝ), 1 ≤ R →
      ∀ z : Fin N → Space n,
      (∀ i j, i ≠ j → R ^ (16 * n) * (N : ℝ) ^ (16 * n) ≤ dist (z i) (z j)) →
      ∀ ν : Measure (Space n), IsFiniteMeasure ν → ν ≤ volume → ν univ ≤ V →
      ∀ f : Fin N × Space n → ℂ, Measurable f → Integrable f (Measure.count.prod ν) →
      eLpNorm (integralKernel (Measure.count.prod ν) (indexedLocalizedKernel u R z) f)
        (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      C * ENNReal.ofReal R ^ (1 / p) * eLpNorm f (ENNReal.ofReal p) (Measure.count.prod ν) := by
  obtain ⟨a, ha, Ha⟩ := localizedFourierKernel_column (by omega : 1 ≤ n) u hu hs
  obtain ⟨b, d, hb, hd, Hb⟩ := indexedLocalizedKernel_gram_bound hn u hu hr hs
  let E := volume (ball (0 : Space n) 1) * ENNReal.ofReal b + ENNReal.ofReal d * V
  let Q := ENNReal.ofReal a * ENNReal.ofReal (p / (p - 1)) + E * ENNReal.ofReal (p / (2 - p))
  let C := 2 * Q ^ (1 / p)
  have hE : E ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top
    (measure_ball_lt_top : volume (ball (0 : Space n) 1) < ⊤).ne ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV⟩
  have hQ : Q ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top, ENNReal.mul_ne_top hE ENNReal.ofReal_ne_top⟩
  refine ⟨C, ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg (by positivity) hQ), ?_⟩
  intro N R hR z hsep ν hνfinite hν hνV f hfm hfi
  let := hνfinite
  have hR0 : 0 < R := by linarith
  have hRE : (1 : ℝ≥0∞) ≤ ENNReal.ofReal R := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hR
  have hcol (x : Fin N × Space n) :
      (∫⁻ ω, ‖indexedLocalizedKernel u R z (ω, x)‖ₑ ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      ENNReal.ofReal a * ENNReal.ofReal R := by
    simpa only [indexedLocalizedKernel, ENNReal.ofReal_mul ha.le] using Ha R hR0 (z x.1) x.2
  have hgram (x : Fin N × Space n) :
      (∫⁻ y, ‖gramKernel (OAI.Analysis.Fourier.Restriction.sphereMeasure n) (indexedLocalizedKernel u R z) (x, y)‖ₑ
        ∂(Measure.count.prod ν)) ≤ E * ENNReal.ofReal R := by
    apply (Hb N R hR z hsep ν inferInstance hν x).trans
    rw [ENNReal.ofReal_mul hb.le]
    dsimp [E]
    rw [add_mul, mul_assoc]
    apply add_le_add le_rfl
    calc
      _ ≤ ENNReal.ofReal d * V := mul_le_mul' le_rfl hνV
      _ ≤ (ENNReal.ofReal d * V) * ENNReal.ofReal R := by
        simpa only [mul_one] using mul_le_mul' (le_rfl : ENNReal.ofReal d * V ≤ _) hRE
  have H := eLpNorm_integralKernel_le (Measure.count.prod ν) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)
    (measurable_indexedLocalizedKernel u hR0 z) (pow_nonneg hR0.le n)
    (norm_indexedLocalizedKernel_le u hu hR0 z) hcol hgram hfm hfi hp hp2
  have he : (ENNReal.ofReal a * ENNReal.ofReal R) * ENNReal.ofReal (p / (p - 1)) +
      (E * ENNReal.ofReal R) * ENNReal.ofReal (p / (2 - p)) = Q * ENNReal.ofReal R := by
    dsimp [Q]
    ring
  rw [he, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at H
  simpa only [C, mul_assoc] using H
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set FourierTransform
namespace OAI.Analysis.Fourier.Restriction
theorem integrable_angularFourier_schwartz {n : ℕ} (u : SchwartzMap (Space n) ℂ) :
    Integrable (OAI.Analysis.Fourier.LocalSmoothing.angularFourier u) := by
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hFu : Integrable (⇑(𝓕 u : SchwartzMap (Space n) ℂ)) volume := (𝓕 u).integrable
  have H := hFu.comp_smul (inv_ne_zero hπ)
  have he : OAI.Analysis.Fourier.LocalSmoothing.angularFourier u = fun ξ ↦ (𝓕 u : SchwartzMap (Space n) ℂ) ((2 * Real.pi)⁻¹ • ξ) := by
    funext ξ
    exact angularFourier_eq_scaled u ξ
  rwa [he]
theorem angularInverse_angularFourier_schwartz {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (x : Space n) : OAI.Analysis.Fourier.LocalSmoothing.angularInverse (OAI.Analysis.Fourier.LocalSmoothing.angularFourier u) x = u x := by
  rw [OAI.Analysis.Fourier.Wave.angularInverse_eq_fourierInv_scaled]
  simp_rw [OAI.Analysis.Fourier.Wave.angularFourier_scaled]
  change 𝓕⁻ (𝓕 (u : Space n → ℂ)) x = u x
  rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe]
  rw [FourierTransform.fourierInv_fourier_eq]
theorem angularFourier_mul_angularInverse {n : ℕ} {f g : Space n → ℂ}
    (hf : Integrable f) (hg : Integrable g) (ω : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ f x * OAI.Analysis.Fourier.LocalSmoothing.angularInverse g x) ω =
      (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
        ∫ ξ, g ξ * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (ω - ξ) := by
  let F : Space n × Space n → ℂ := fun p ↦
    Complex.exp (-Complex.I * ((inner ℝ p.1 (ω - p.2) : ℝ) : ℂ)) * f p.1 * g p.2
  have hi : Integrable F (volume.prod volume) := by
    apply (hf.norm.mul_prod hg.norm).mono'
    · have hc : Continuous (fun p : Space n × Space n ↦
          Complex.exp (-Complex.I * ((inner ℝ p.1 (ω - p.2) : ℝ) : ℂ))) := by fun_prop
      exact (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_fst).mul
        hg.aestronglyMeasurable.comp_snd
    · filter_upwards [] with p
      simp [F, Complex.norm_exp]
  have hphase (x ξ : Space n) :
      Complex.exp (-Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((inner ℝ x (ω - ξ) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, inner_sub_right, Complex.ofReal_sub]
    congr 1
    ring
  calc
    _ = (((2 * Real.pi) ^ n)⁻¹ : ℝ) • ∫ x, ∫ ξ, F (x, ξ) := by
      unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [OAI.Analysis.Fourier.LocalSmoothing.angularInverse, Complex.real_smul]
      simp only [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with ξ
      dsimp [F]
      rw [← hphase]
      ring
    _ = (((2 * Real.pi) ^ n)⁻¹ : ℝ) • ∫ ξ, ∫ x, F (x, ξ) := by
      rw [integral_integral_swap hi]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with ξ
      dsimp [F, OAI.Analysis.Fourier.LocalSmoothing.angularFourier]
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      ring
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
namespace OAI.Analysis.Fourier.Restriction
theorem angularFourier_mul_schwartz {n : ℕ} {f : Space n → ℂ}
    (hf : Integrable f) (u : SchwartzMap (Space n) ℂ) (ω : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ f x * u x) ω =
      (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
        ∫ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier u (ω - ξ) * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ := by
  have H := angularFourier_mul_angularInverse hf (integrable_angularFourier_schwartz u) ω
  simp only [angularInverse_angularFourier_schwartz] at H
  rw [H]
  congr 1
  have he := integral_sub_left_eq_self
    (fun ξ : Space n ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (ω - ξ)) volume ω
  simpa only [sub_sub_cancel] using he.symm
theorem localizedFourierKernel_reconstruction {n : ℕ} {f : Space n → ℂ}
    (hf : Integrable f) (u : SchwartzMap (Space n) ℂ) {R : ℝ} (hR : 0 < R)
    (z ω : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ f (x - z) * u (R⁻¹ • (x - z))) ω =
      (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
        ∫ ξ, localizedFourierKernel u R z ω ξ * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ := by
  let v := OAI.Analysis.Fourier.BochnerRiesz.schwartzDilate R⁻¹ (inv_ne_zero hR.ne') u
  have hv (ξ : Space n) : OAI.Analysis.Fourier.LocalSmoothing.angularFourier v ξ =
      (R ^ n : ℝ) • OAI.Analysis.Fourier.LocalSmoothing.angularFourier u (R • ξ) := by
    change OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ u (R⁻¹ • x)) ξ = _
    rw [OAI.Analysis.Fourier.BochnerRiesz.angularFourier_dilate u (inv_pos.mpr hR)]
    simp only [inv_inv, inv_pow]
  have H := angularFourier_translate (fun x ↦ f x * v x) z ω
  change OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ f (x - z) * u (R⁻¹ • (x - z))) ω = _ at H
  rw [H, angularFourier_mul_schwartz hf v]
  simp_rw [hv, localizedFourierKernel_eq u hR, Complex.real_smul]
  simp only [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with ξ
  ring
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal
namespace OAI.Analysis.Fourier.Restriction
theorem lintegral_ball_add {n : ℕ} (F : Space n → ℝ≥0∞) (ω : Space n) (ρ : ℝ) :
    (∫⁻ v in ball (0 : Space n) ρ, F (ω + v)) = ∫⁻ ξ in ball ω ρ, F ξ := by
  rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
  rw [← lintegral_add_left_eq_self ((ball ω ρ).indicator F) ω]
  apply lintegral_congr
  intro v
  have he : ω + v ∈ ball ω ρ ↔ v ∈ ball (0 : Space n) ρ := by
    simp only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero]
  by_cases hv : v ∈ ball (0 : Space n) ρ
  · simp only [indicator_of_mem hv, indicator_of_mem (he.mpr hv)]
  · simp only [indicator_of_notMem hv, indicator_of_notMem (mt he.mp hv)]
theorem sphere_ball_average_identity {n : ℕ} {F : Space n → ℝ≥0∞}
    (hF : Measurable F) (ρ : ℝ) :
    (∫⁻ v in ball (0 : Space n) ρ, ∫⁻ ω, F (ω + v) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) =
      ∫⁻ ξ, F ξ * OAI.Analysis.Fourier.Restriction.sphereMeasure n (ball ξ ρ) := by
  have hm : Measurable (fun z : Space n × Space n ↦ F (z.2 + z.1)) := by fun_prop
  let G : Space n × Space n → ℝ≥0∞ := fun z ↦ (ball z.1 ρ).indicator F z.2
  have hG : Measurable G := by
    have hset : MeasurableSet {z : Space n × Space n | z.2 ∈ ball z.1 ρ} := by
      change MeasurableSet {z : Space n × Space n | dist z.2 z.1 < ρ}
      exact (isOpen_lt (show Continuous (fun z : Space n × Space n ↦ dist z.2 z.1) by fun_prop)
        continuous_const).measurableSet
    exact (hF.comp measurable_snd).indicator hset
  calc
    _ = ∫⁻ ω, ∫⁻ v in ball (0 : Space n) ρ, F (ω + v) ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n :=
      lintegral_lintegral_swap (μ := (volume : Measure (Space n)).restrict (ball 0 ρ))
        (ν := OAI.Analysis.Fourier.Restriction.sphereMeasure n) hm.aemeasurable
    _ = ∫⁻ ω, ∫⁻ ξ, G (ω, ξ) ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
      apply lintegral_congr
      intro ω
      rw [lintegral_ball_add, ← lintegral_indicator measurableSet_ball]
    _ = ∫⁻ ξ, ∫⁻ ω, G (ω, ξ) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n :=
      lintegral_lintegral_swap (μ := OAI.Analysis.Fourier.Restriction.sphereMeasure n) (ν := (volume : Measure (Space n))) hG.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro ξ
      have he : (fun ω ↦ G (ω, ξ)) = (ball ξ ρ).indicator (fun _ ↦ F ξ) := by
        funext ω
        dsimp [G]
        have hh : ξ ∈ ball ω ρ ↔ ω ∈ ball ξ ρ := by simp only [mem_ball, dist_comm]
        by_cases hw : ω ∈ ball ξ ρ
        · simp only [indicator_of_mem hw, indicator_of_mem (hh.mpr hw)]
        · simp only [indicator_of_notMem hw, indicator_of_notMem (mt hh.mp hw)]
      rw [he, lintegral_indicator measurableSet_ball, lintegral_const, Measure.restrict_apply_univ]
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal
namespace OAI.Analysis.Fourier.Restriction
def sphericalAnnulus {n : ℕ} (δ : ℝ) : Set (Space n) := {x | |‖x‖ - 1| ≤ δ}
theorem measurableSet_sphericalAnnulus {n : ℕ} (δ : ℝ) : MeasurableSet (sphericalAnnulus (n := n) δ) := by
  exact (isClosed_le (show Continuous (fun x : Space n ↦ |‖x‖ - 1|) by fun_prop)
    continuous_const).measurableSet
theorem sphere_thickening_energy {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ F : Space n → ℝ≥0∞,
      Measurable F → ENNReal.ofReal (c * δ ^ (n - 1)) * (∫⁻ ξ in sphericalAnnulus δ, F ξ) ≤
        ∫⁻ v in ball (0 : Space n) (2 * δ), ∫⁻ ω, F (ω + v) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
  obtain ⟨c, hc, Hc⟩ := sphere_neighborhood_mass_lower hn
  refine ⟨c, hc, ?_⟩
  intro δ hδ hδhalf F hF
  rw [sphere_ball_average_identity hF]
  calc
    _ = ∫⁻ ξ in sphericalAnnulus δ, F ξ * ENNReal.ofReal (c * δ ^ (n - 1)) := by
      rw [lintegral_mul_const'' _ hF.aemeasurable]
      exact mul_comm _ _
    _ ≤ ∫⁻ ξ in sphericalAnnulus δ, F ξ * OAI.Analysis.Fourier.Restriction.sphereMeasure n (ball ξ (2 * δ)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_sphericalAnnulus δ)] with ξ hξ
      exact mul_le_mul' le_rfl (Hc δ hδ hδhalf ξ hξ)
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal
namespace OAI.Analysis.Fourier.Restriction
theorem sphere_thickening_norm {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∀ (F : Space n → ℂ), Measurable F → ∀ p : ℝ, 0 < p → ∀ B : ℝ≥0∞,
      (∀ v : Space n, eLpNorm (fun ω ↦ F (ω + v)) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤ B) →
      eLpNorm F (ENNReal.ofReal p) (volume.restrict (sphericalAnnulus δ)) ≤
        ((ENNReal.ofReal (c * δ ^ (n - 1)))⁻¹ * volume (ball (0 : Space n) (2 * δ))) ^ (1 / p) * B := by
  obtain ⟨c, hc, HC⟩ := sphere_thickening_energy hn
  refine ⟨c, hc, ?_⟩
  intro δ hδ hδhalf F hF p hp B hB
  have H := HC δ hδ hδhalf (fun ξ ↦ ‖F ξ‖ₑ ^ p) (hF.enorm.pow_const p)
  have Hup : (∫⁻ v in ball (0 : Space n) (2 * δ), ∫⁻ ω, ‖F (ω + v)‖ₑ ^ p ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      B ^ p * volume (ball (0 : Space n) (2 * δ)) := by
    calc
      _ ≤ ∫⁻ _v in ball (0 : Space n) (2 * δ), B ^ p := by
        apply lintegral_mono
        intro v
        change (∫⁻ ω, ‖F (ω + v)‖ₑ ^ p ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤ B ^ p
        have hm : AEStronglyMeasurable (fun ω ↦ F (ω + v)) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) :=
          (hF.comp (measurable_id.add_const v)).aestronglyMeasurable
        rw [OAI.Analysis.Fourier.BochnerRiesz.lintegral_enorm_rpow_eq_eLpNorm_pow hm hp]
        exact ENNReal.rpow_le_rpow (hB v) hp.le
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]
  have hA0 : ENNReal.ofReal (c * δ ^ (n - 1)) ≠ 0 := by positivity
  have HI : (∫⁻ ξ in sphericalAnnulus δ, ‖F ξ‖ₑ ^ p) ≤
      ((ENNReal.ofReal (c * δ ^ (n - 1)))⁻¹ * volume (ball (0 : Space n) (2 * δ))) * B ^ p := by
    calc
      _ = (ENNReal.ofReal (c * δ ^ (n - 1)))⁻¹ *
          (ENNReal.ofReal (c * δ ^ (n - 1)) * (∫⁻ ξ in sphericalAnnulus δ, ‖F ξ‖ₑ ^ p)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hA0 ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal (c * δ ^ (n - 1)))⁻¹ *
          (B ^ p * volume (ball (0 : Space n) (2 * δ))) := mul_le_mul' le_rfl (H.trans Hup)
      _ = _ := by ring
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  calc
    _ ≤ (((ENNReal.ofReal (c * δ ^ (n - 1)))⁻¹ * volume (ball (0 : Space n) (2 * δ))) * B ^ p) ^ (1 / p) :=
      ENNReal.rpow_le_rpow HI (by positivity)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp.ne', ENNReal.rpow_one]
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal
namespace OAI.Analysis.Fourier.Restriction
theorem inverse_ofReal_positive {a : ℝ} (ha : 0 < a) :
    (ENNReal.ofReal a)⁻¹ = ENNReal.ofReal a⁻¹ := by
  have H := ENNReal.ofReal_rpow_of_pos ha (p := -1)
  simpa only [ENNReal.rpow_neg_one, Real.rpow_neg_one] using H
theorem thin_annulus_scale {n : ℕ} (hn : 1 ≤ n) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    (ENNReal.ofReal (c * δ ^ (n - 1)))⁻¹ * volume (ball (0 : Space n) (2 * δ)) =
      (ENNReal.ofReal (2 ^ n / c) * volume (ball (0 : Space n) 1)) * ENNReal.ofReal δ := by
  rw [inverse_ofReal_positive (by positivity),
    Measure.addHaar_ball_of_pos volume _ (by positivity : 0 < 2 * δ)]
  simp only [Space, finrank_euclideanSpace_fin]
  have hp : δ ^ n = δ ^ (n - 1) * δ := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have he : (c * δ ^ (n - 1))⁻¹ * (2 * δ) ^ n = (2 ^ n / c) * δ := by
    rw [mul_pow, hp]
    field_simp
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), he, ENNReal.ofReal_mul (by positivity)]
  ring
theorem thin_annulus_norm_of_translated_sphere_bound {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ F : Space n → ℂ,
      Measurable F → ∀ B : ℝ≥0∞,
      (∀ v : Space n, eLpNorm (fun ω ↦ F (ω + v)) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤ B) →
      eLpNorm F (ENNReal.ofReal p) (volume.restrict (sphericalAnnulus δ)) ≤
        A * ENNReal.ofReal δ ^ (1 / p) * B := by
  obtain ⟨c, hc, HC⟩ := sphere_thickening_norm hn
  let A := (ENNReal.ofReal (2 ^ n / c) * volume (ball (0 : Space n) 1)) ^ (1 / p)
  have hA : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ball_lt_top : volume (ball (0 : Space n) 1) < ⊤).ne)
  refine ⟨A, hA, ?_⟩
  intro δ hδ hδhalf F hF B hB
  have H := HC δ hδ hδhalf F hF p hp B hB
  rwa [thin_annulus_scale hn hc hδ, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at H
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal
namespace OAI.Analysis.Fourier.Restriction
theorem localSmoothing_thin_annulus (hls : (∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε →
    let E := EuclideanSpace ℝ (Fin n)
    let σ := (volume : Measure E).toSphere.map Subtype.val
    let q := ENNReal.ofReal (2 * (n : ℝ) / (n + 1))
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ R : ℝ, 1 ≤ R → ∀ f : E → ℂ,
      Measurable f → Integrable f → (∀ x, R < ‖x‖ → f x = 0) →
      eLpNorm (fun ξ : E => ∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * f x) q σ ≤
        C * ENNReal.ofReal (R ^ ε) * eLpNorm f q volume))
    {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ R : ℝ, 1 ≤ R → ∀ f : Space n → ℂ,
      Measurable f → Integrable f → (∀ x, R < ‖x‖ → f x = 0) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal (restrictionInputExponent n))
        (volume.restrict (sphericalAnnulus δ)) ≤
      C * ENNReal.ofReal δ ^ (1 / restrictionInputExponent n) * ENNReal.ofReal (R ^ ε) *
        eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume := by
  have hp : 0 < restrictionInputExponent n := lt_trans zero_lt_one (restrictionInputExponent_bounds hn).1
  obtain ⟨A, hA, HA⟩ := thin_annulus_norm_of_translated_sphere_bound (by omega : 1 ≤ n) hp
  obtain ⟨B, hB, HB⟩ := localSmoothing_local_restriction_translated hls hn hε
  refine ⟨A * B, ENNReal.mul_ne_top hA hB, ?_⟩
  intro R hR f hfm hfi hfs δ hδ hδhalf
  have H := HA δ hδ hδhalf (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (continuous_angularFourier hfi).measurable
    (B * ENNReal.ofReal (R ^ ε) * eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume)
    (HB R hR f hfm hfi hfs)
  convert H using 1 ; ring
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.Fourier.Restriction
theorem sparse_annulus_width {R : ℝ} (hR : 1 ≤ R) :
    0 < (2 * R)⁻¹ ∧ (2 * R)⁻¹ ≤ 1 / 2 := by
  constructor
  · positivity
  · rw [← one_div]
    apply (div_le_iff₀ (by linarith : 0 < 2 * R)).mpr
    nlinarith
theorem sphericalAnnulus_subset_closedBall {n : ℕ} {δ : ℝ} (hδ : δ ≤ 1) :
    sphericalAnnulus (n := n) δ ⊆ closedBall 0 2 := by
  intro ξ hξ
  rw [mem_closedBall, dist_zero_right]
  change |‖ξ‖ - 1| ≤ δ at hξ
  have H := (abs_le.mp hξ).2
  linarith
theorem localizedFourierKernel_zero_off_annulus {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (hs : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0)
    {R : ℝ} (hR : 0 < R) (z ω ξ : Space n) (hω : ‖ω‖ = 1)
    (hξ : ξ ∉ sphericalAnnulus ((2 * R)⁻¹)) :
    localizedFourierKernel u R z ω ξ = 0 := by
  rw [localizedFourierKernel_eq u hR, hs, mul_zero]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have hd : |‖ξ‖ - 1| ≤ ‖ω - ξ‖ := by
    simpa only [hω, norm_sub_rev] using abs_norm_sub_norm_le ξ ω
  have hx : (2 * R)⁻¹ < |‖ξ‖ - 1| := by
    simpa only [sphericalAnnulus, Set.mem_ofPred_eq, not_le] using hξ
  have he : R * (2 * R)⁻¹ = (1 / 2 : ℝ) := by field_simp
  have H := mul_lt_mul_of_pos_left (hx.trans_le hd) hR
  rw [he] at H
  linarith
theorem localizedFourierKernel_annulus_reconstruction {n : ℕ} {f : Space n → ℂ}
    (hf : Integrable f) (u : SchwartzMap (Space n) ℂ)
    (hs : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0)
    {R : ℝ} (hR : 0 < R) (z ω : Space n) (hω : ‖ω‖ = 1) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ f (x - z) * u (R⁻¹ • (x - z))) ω =
      (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
        ∫ ξ in sphericalAnnulus ((2 * R)⁻¹),
          localizedFourierKernel u R z ω ξ * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ := by
  rw [localizedFourierKernel_reconstruction hf u hR z ω]
  congr 1
  rw [← integral_indicator (measurableSet_sphericalAnnulus _)]
  apply integral_congr_ae
  filter_upwards [] with ξ
  by_cases hξ : ξ ∈ sphericalAnnulus ((2 * R)⁻¹)
  · rw [indicator_of_mem hξ]
  · rw [indicator_of_notMem hξ, localizedFourierKernel_zero_off_annulus u hs hR z ω ξ hω hξ,
      zero_mul]
end OAI.Analysis.Fourier.Restriction
end

section
open _root_.MeasureTheory Set
open scoped ENNReal BigOperators
namespace OAI.Analysis.Fourier.Restriction
theorem eLpNorm_finite_prod {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {N : ℕ} {f : Fin N × X → ℂ} (hf : Measurable f) {p : ℝ} (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) (Measure.count.prod μ) =
      (∑ i : Fin N, eLpNorm (fun x ↦ f (i, x)) (ENNReal.ofReal p) μ ^ p) ^ (1 / p) := by
  have hi (i : Fin N) : eLpNorm (fun x ↦ f (i, x)) (ENNReal.ofReal p) μ ^ p =
      ∫⁻ x, ‖f (i, x)‖ₑ ^ p ∂μ := by
    have hfi : Measurable (fun x ↦ f (i, x)) := hf.comp (measurable_const.prodMk measurable_id)
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  simp_rw [hi]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le,
    lintegral_prod _ (by fun_prop), lintegral_count, tsum_fintype]
theorem eLpNorm_finite_family_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {N : ℕ} {f : Fin N × X → ℂ}
    (hf : Measurable f) {p : ℝ} (hp : 0 < p) (b : Fin N → ℝ≥0∞) (D : ℝ≥0∞)
    (h : ∀ i, eLpNorm (fun x ↦ f (i, x)) (ENNReal.ofReal p) μ ≤ D * b i) :
    eLpNorm f (ENNReal.ofReal p) (Measure.count.prod μ) ≤
      D * (∑ i, b i ^ p) ^ (1 / p) := by
  rw [eLpNorm_finite_prod μ hf hp]
  calc
    _ ≤ (∑ i, (D * b i) ^ p) ^ (1 / p) := by
      apply ENNReal.rpow_le_rpow _ (by positivity)
      exact Finset.sum_le_sum (fun i _ ↦ ENNReal.rpow_le_rpow (h i) hp.le)
    _ = (D ^ p * ∑ i, b i ^ p) ^ (1 / p) := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      rw [Finset.mul_sum]
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp.ne', ENNReal.rpow_one]
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
namespace OAI.Analysis.Fourier.Restriction
theorem measurable_finite_fourier {n N : ℕ} (g : Fin N → Space n → ℂ)
    (hg : ∀ i, Integrable (g i)) :
    Measurable (fun p : Fin N × Space n ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier (g p.1) p.2) := by
  exact measurable_from_prod_countable_right (fun i ↦ (continuous_angularFourier (hg i)).measurable)
theorem integrable_finite_fourier {n N : ℕ} (g : Fin N → Space n → ℂ)
    (hg : ∀ i, Integrable (g i)) (ν : Measure (Space n)) [IsFiniteMeasure ν] :
    Integrable (fun p : Fin N × Space n ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier (g p.1) p.2) (Measure.count.prod ν) := by
  let M : ℝ := ∑ i, ∫ x, ‖g i x‖
  apply (integrable_const M).mono' (measurable_finite_fourier g hg).aestronglyMeasurable
  filter_upwards [] with p
  exact (norm_angularFourier_le_integral_norm (g p.1) p.2).trans
    (Finset.single_le_sum (f := fun i : Fin N ↦ ∫ x, ‖g i x‖)
      (fun i _ ↦ integral_nonneg (fun x ↦ norm_nonneg (g i x))) (Finset.mem_univ p.1))
theorem integralKernel_finite_sum {n N : ℕ} (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1) {R : ℝ} (hR : 0 < R)
    (z : Fin N → Space n) (ν : Measure (Space n)) [IsFiniteMeasure ν]
    {f : Fin N × Space n → ℂ} (hf : Integrable f (Measure.count.prod ν)) (ω : Space n) :
    integralKernel (Measure.count.prod ν) (indexedLocalizedKernel u R z) f ω =
      ∑ i, ∫ ξ, localizedFourierKernel u R (z i) ω ξ * f (i, ξ) ∂ν := by
  have hi := integrable_kernel_mul (Measure.count.prod ν)
    (measurable_indexedLocalizedKernel u hR z) (norm_indexedLocalizedKernel_le u hu hR z) hf ω
  rw [integralKernel, integral_prod _ hi]
  simp only [integral_count, indexedLocalizedKernel]
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
namespace OAI.Analysis.Fourier.Restriction
theorem sparse_balls_disjoint {n N : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 1 ≤ R)
    (z : Fin N → Space n)
    (hsep : ∀ i j, i ≠ j → R ^ (16 * n) * (N : ℝ) ^ (16 * n) ≤ dist (z i) (z j)) :
    Pairwise (fun i j ↦ Disjoint (ball (z i) R) (ball (z j) R)) := by
  intro i j hij
  have hN : 2 ≤ N := by
    have hi := i.isLt
    have hj := j.isLt
    have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    omega
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hD : 1 ≤ 16 * n := by omega
  have hpowR : R ≤ R ^ (16 * n) := by
    simpa only [pow_one] using pow_le_pow_right₀ hR hD
  have hpowN : (N : ℝ) ≤ (N : ℝ) ^ (16 * n) := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ N) hD
  have hdist : 2 * R ≤ dist (z i) (z j) := by
    apply le_trans _ (hsep i j hij)
    nlinarith [mul_le_mul hpowR hpowN (by linarith : (0 : ℝ) ≤ N) (by positivity : 0 ≤ R ^ (16 * n))]
  rw [Set.disjoint_left]
  intro x hxi hxj
  have H := dist_triangle (z i) x (z j)
  have hxi' : dist (z i) x < R := by simpa only [mem_ball, dist_comm] using hxi
  have hxj' : dist x (z j) < R := hxj
  linarith
theorem sum_ball_indicators_eq {n N : ℕ} (z : Fin N → Space n) (R : ℝ)
    (hd : Pairwise (fun i j ↦ Disjoint (ball (z i) R) (ball (z j) R)))
    (f : Space n → ℂ) (hs : ∀ x, (∀ i, x ∉ ball (z i) R) → f x = 0) (x : Space n) :
    ∑ i, (ball (z i) R).indicator f x = f x := by
  classical
  by_cases hex : ∃ i, x ∈ ball (z i) R
  · obtain ⟨i, hi⟩ := hex
    rw [Finset.sum_eq_single i]
    · exact indicator_of_mem hi f
    · intro j hj hji
      exact indicator_of_notMem (fun h ↦ Set.disjoint_left.mp (hd hji) h hi) f
    · simp
  · have hh : ∀ i, x ∉ ball (z i) R := by simpa only [not_exists] using hex
    simp only [indicator_of_notMem (hh _), Finset.sum_const_zero, hs x hh]
theorem sum_indicator_enorm_rpow_le {X : Type*} {N : ℕ} (s : Fin N → Set X)
    (hd : Pairwise (fun i j ↦ Disjoint (s i) (s j))) (f : X → ℂ)
    {p : ℝ} (hp : 0 < p) (x : X) :
    ∑ i, ‖(s i).indicator f x‖ₑ ^ p ≤ ‖f x‖ₑ ^ p := by
  classical
  by_cases hex : ∃ i, x ∈ s i
  · obtain ⟨i, hi⟩ := hex
    rw [Finset.sum_eq_single i]
    · rw [indicator_of_mem hi]
    · intro j hj hji
      rw [indicator_of_notMem (fun h ↦ Set.disjoint_left.mp (hd hji) h hi), enorm_zero,
        ENNReal.zero_rpow_of_pos hp]
    · simp
  · have hh : ∀ i, x ∉ s i := by simpa only [not_exists] using hex
    simp only [indicator_of_notMem (hh _), enorm_zero, ENNReal.zero_rpow_of_pos hp,
      Finset.sum_const_zero]
    exact bot_le
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory FourierTransform
open scoped ContDiff
namespace OAI.Analysis.Fourier.Restriction
theorem exists_schwartz_angularInverse_pair {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ u : SchwartzMap (Space n) ℂ, (u : Space n → ℂ) = OAI.Analysis.Fourier.LocalSmoothing.angularInverse χ ∧
      ∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = χ ξ := by
  have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  let g : SchwartzMap (Space n) ℂ := OAI.Analysis.Fourier.BochnerRiesz.schwartzDilate (2 * Real.pi) hp (hc.toSchwartzMap hχ)
  refine ⟨𝓕⁻ g, ?_, ?_⟩
  · funext x
    rw [OAI.Analysis.Fourier.Wave.angularInverse_eq_fourierInv_scaled, SchwartzMap.fourierInv_coe]
    rfl
  · intro ξ
    have he : (2 * Real.pi) • ((2 * Real.pi)⁻¹ • ξ) = ξ := by
      rw [smul_smul, mul_inv_cancel₀ hp, one_smul]
    conv_lhs => rw [← he]
    rw [OAI.Analysis.Fourier.Wave.angularFourier_scaled]
    change (𝓕 (𝓕⁻ g) : SchwartzMap (Space n) ℂ) ((2 * Real.pi)⁻¹ • ξ) = _
    rw [FourierTransform.fourier_fourierInv_eq]
    change χ ((2 * Real.pi) • ((2 * Real.pi)⁻¹ • ξ)) = χ ξ
    rw [he]
end OAI.Analysis.Fourier.Restriction
end

section
open _root_.MeasureTheory Set Filter
namespace OAI.Analysis.Fourier.Restriction
theorem weighted_small_phase_lower {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w θ : X → ℝ} (hw : Integrable w μ) (hw0 : ∀ x, 0 ≤ w x) (hθ : Measurable θ)
    (hsmall : ∀ x, w x ≠ 0 → |θ x| ≤ 1 / 4) :
    (∫ x, w x ∂μ) / 2 ≤ ‖∫ x, Complex.exp (Complex.I * (θ x : ℂ)) * (w x : ℂ) ∂μ‖ := by
  have hm : AEStronglyMeasurable (fun x ↦ Complex.exp (Complex.I * (θ x : ℂ)) * (w x : ℂ)) μ := by
    exact (((Complex.measurable_ofReal.comp hθ).const_mul Complex.I).cexp.aestronglyMeasurable).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hw.aestronglyMeasurable)
  have hi : Integrable (fun x ↦ Complex.exp (Complex.I * (θ x : ℂ)) * (w x : ℂ)) μ := by
    apply hw.mono' hm
    filter_upwards [] with x
    simp [Complex.norm_exp, abs_of_nonneg (hw0 x)]
  have hl (x : X) : (1 / 2 : ℝ) * w x ≤
      (Complex.exp (Complex.I * (θ x : ℂ)) * (w x : ℂ)).re := by
    by_cases hx : w x = 0
    · simp [hx]
    · have hb := abs_le.mp (hsmall x hx)
      have hc := Real.one_sub_sq_div_two_le_cos (x := θ x)
      have hcos : (1 / 2 : ℝ) ≤ Real.cos (θ x) := by nlinarith
      have he : (Complex.exp (Complex.I * (θ x : ℂ)) * (w x : ℂ)).re =
          Real.cos (θ x) * w x := by simp [Complex.mul_re, Complex.exp_re]
      rw [he]
      exact mul_le_mul_of_nonneg_right hcos (hw0 x)
  calc
    _ = ∫ x, (1 / 2 : ℝ) * w x ∂μ := by rw [integral_const_mul]; ring
    _ ≤ ∫ x, (Complex.exp (Complex.I * (θ x : ℂ)) * (w x : ℂ)).re ∂μ :=
      integral_mono (hw.const_mul _) hi.re hl
    _ = (∫ x, Complex.exp (Complex.I * (θ x : ℂ)) * (w x : ℂ) ∂μ).re := integral_re hi
    _ ≤ _ := Complex.re_le_norm _
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ContDiff
namespace OAI.Analysis.Fourier.Restriction
theorem sparse_cutoff_exists (n : ℕ) :
    ∃ u : SchwartzMap (Space n) ℂ, ∃ c : ℝ, 0 < c ∧
      (∀ x, ‖x‖ ≤ 1 → c ≤ ‖u x‖) ∧
      (∀ ξ, star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ) = OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ) ∧
      (∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1) ∧
      (∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0) := by
  let b : ContDiffBump (0 : Space n) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  let χ : Space n → ℂ := fun ξ ↦ (b ξ : ℂ)
  have hχ : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hχs : Function.support χ = Function.support b := by
    ext ξ
    simp only [Function.mem_support, χ, ne_eq, Complex.ofReal_eq_zero]
  have hχc : HasCompactSupport χ := by
    change IsCompact (closure (Function.support χ))
    rw [hχs]
    exact b.hasCompactSupport
  have hbi : Integrable b := b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hbp : 0 < ∫ ξ, b ξ := by
    apply (integral_pos_iff_support_of_nonneg b.nonneg' hbi).mpr
    rw [b.support_eq]
    exact measure_ball_pos volume _ (by norm_num [b])
  obtain ⟨u, hu, hFu⟩ := exists_schwartz_angularInverse_pair hχ hχc
  let N : ℝ := ((2 * Real.pi) ^ n)⁻¹
  have hN : 0 < N := by dsimp [N]; positivity
  refine ⟨u, N * (∫ ξ, b ξ) / 2, by positivity, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hphase : ∀ ξ, b ξ ≠ 0 → |inner ℝ x ξ| ≤ 1 / 4 := by
      intro ξ hξ
      have hb : ‖ξ‖ < 1 / 8 := by
        have : ξ ∈ Function.support b := hξ
        rw [b.support_eq] at this
        simpa only [b, mem_ball, dist_zero_right] using this
      calc
        _ ≤ ‖x‖ * ‖ξ‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * ‖ξ‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
        _ ≤ 1 / 4 := by linarith
    have H := weighted_small_phase_lower hbi b.nonneg'
      (show Measurable (fun ξ : Space n ↦ inner ℝ x ξ) by fun_prop) hphase
    have hxU := congrFun hu x
    rw [hxU, OAI.Analysis.Fourier.LocalSmoothing.angularInverse, norm_smul, Real.norm_eq_abs, abs_of_pos hN]
    change N * (∫ ξ, b ξ) / 2 ≤ N * ‖∫ ξ, Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * (b ξ : ℂ)‖
    nlinarith
  · intro ξ
    rw [hFu]
    simp only [χ, Complex.star_def, Complex.conj_ofReal]
  · intro ξ
    rw [hFu]
    simpa only [χ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg b.nonneg] using b.le_one (x := ξ)
  · intro ξ hξ
    rw [hFu]
    have hb : b ξ = 0 := b.zero_of_le_dist (by simpa only [b, dist_zero_right] using hξ)
    simp only [χ, hb, Complex.ofReal_zero]
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
namespace OAI.Analysis.Fourier.Restriction
def sparsePiece {n : ℕ} (u : SchwartzMap (Space n) ℂ) (R : ℝ)
    (z : Space n) (f : Space n → ℂ) : Space n → ℂ :=
  (ball 0 R).indicator (fun x ↦ f (x + z) / u (R⁻¹ • x))
theorem measurable_sparsePiece {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (R : ℝ) (z : Space n) {f : Space n → ℂ} (hf : Measurable f) :
    Measurable (sparsePiece u R z f) := by
  apply Measurable.indicator _ measurableSet_ball
  exact (hf.comp (measurable_id.add_const z)).div (u.continuous.measurable.comp (by fun_prop))
theorem sparsePiece_support {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (R : ℝ) (z : Space n) (f : Space n → ℂ) (x : Space n) (hx : R < ‖x‖) :
    sparsePiece u R z f x = 0 := by
  exact indicator_of_notMem (by simpa only [mem_ball, dist_zero_right, not_lt] using hx.le) _
theorem norm_sparsePiece_le {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    {c R : ℝ} (hc : 0 < c) (hR : 0 < R) (hu : ∀ x, ‖x‖ ≤ 1 → c ≤ ‖u x‖)
    (z : Space n) (f : Space n → ℂ) (x : Space n) :
    ‖sparsePiece u R z f x‖ ≤ c⁻¹ * ‖(ball 0 R).indicator (fun x ↦ f (x + z)) x‖ := by
  by_cases hx : x ∈ ball (0 : Space n) R
  · have hx' : ‖x‖ < R := by simpa only [mem_ball, dist_zero_right] using hx
    have hunit : ‖R⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
      exact (inv_mul_le_iff₀ hR).mpr (by linarith)
    have hux := hu _ hunit
    have hpos : 0 < ‖u (R⁻¹ • x)‖ := hc.trans_le hux
    rw [sparsePiece, indicator_of_mem hx, indicator_of_mem hx, norm_div, div_eq_mul_inv, mul_comm c⁻¹]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hc hux) (norm_nonneg _)
  · rw [sparsePiece, indicator_of_notMem hx, indicator_of_notMem hx, norm_zero, mul_zero]
theorem sparsePiece_recover {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    {c R : ℝ} (hc : 0 < c) (hR : 0 < R) (hu : ∀ x, ‖x‖ ≤ 1 → c ≤ ‖u x‖)
    (z : Space n) (f : Space n → ℂ) (x : Space n) :
    sparsePiece u R z f (x - z) * u (R⁻¹ • (x - z)) = (ball z R).indicator f x := by
  by_cases hx : x ∈ ball z R
  · have hx' : x - z ∈ ball (0 : Space n) R := by
      simpa only [mem_ball, dist_zero_right, dist_eq_norm, sub_zero] using hx
    have hunit : ‖R⁻¹ • (x - z)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
      apply (inv_mul_le_iff₀ hR).mpr
      have hxnorm : ‖x - z‖ < R := by simpa only [mem_ball, dist_zero_right] using hx'
      simpa only [mul_one] using hxnorm.le
    have hne : u (R⁻¹ • (x - z)) ≠ 0 := norm_pos_iff.mp (hc.trans_le (hu _ hunit))
    rw [sparsePiece, indicator_of_mem hx', indicator_of_mem hx, sub_add_cancel,
      div_mul_cancel₀ _ hne]
  · have hx' : x - z ∉ ball (0 : Space n) R := by
      simpa only [mem_ball, dist_zero_right, dist_eq_norm, sub_zero] using hx
    rw [sparsePiece, indicator_of_notMem hx', indicator_of_notMem hx, zero_mul]
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
namespace OAI.Analysis.Fourier.Restriction
theorem integrable_sparsePiece {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    {c R : ℝ} (hc : 0 < c) (hR : 0 < R) (hu : ∀ x, ‖x‖ ≤ 1 → c ≤ ‖u x‖)
    (z : Space n) {f : Space n → ℂ} (hfm : Measurable f) (hf : Integrable f) :
    Integrable (sparsePiece u R z f) := by
  have ht : Integrable (fun x ↦ f (x + z)) :=
    (measurePreserving_add_right volume z).integrable_comp_of_integrable hf
  have hi : Integrable ((ball (0 : Space n) R).indicator (fun x ↦ f (x + z))) :=
    ht.indicator measurableSet_ball
  apply (hi.norm.const_mul c⁻¹).mono' (measurable_sparsePiece u R z hfm).aestronglyMeasurable
  exact Filter.Eventually.of_forall (norm_sparsePiece_le u hc hR hu z f)
theorem sparsePiece_indicator_translate {n : ℕ} (R : ℝ) (z : Space n)
    (f : Space n → ℂ) (x : Space n) :
    (ball (0 : Space n) R).indicator (fun y ↦ f (y + z)) x =
      (ball z R).indicator f (x + z) := by
  have he : x ∈ ball (0 : Space n) R ↔ x + z ∈ ball z R := by
    simp only [mem_ball, dist_eq_norm, sub_zero, add_sub_cancel_right]
  by_cases hx : x ∈ ball (0 : Space n) R
  · rw [indicator_of_mem hx, indicator_of_mem (he.mp hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem (fun h ↦ hx (he.mpr h))]
theorem eLpNorm_sparsePiece_le {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    {c R : ℝ} (hc : 0 < c) (hR : 0 < R) (hu : ∀ x, ‖x‖ ≤ 1 → c ≤ ‖u x‖)
    (z : Space n) {f : Space n → ℂ} (hf : Measurable f) (p : ℝ≥0∞) :
    eLpNorm (sparsePiece u R z f) p volume ≤
      ENNReal.ofReal c⁻¹ * eLpNorm ((ball z R).indicator f) p volume := by
  let g := (ball (0 : Space n) R).indicator (fun x ↦ f (x + z))
  have hg : Measurable g := (hf.comp (measurable_id.add_const z)).indicator measurableSet_ball
  have H : eLpNorm (sparsePiece u R z f) p volume ≤ eLpNorm ((c⁻¹ : ℂ) • g) p volume := by
    apply eLpNorm_mono_ae
    filter_upwards [] with x
    simpa only [Pi.smul_apply, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hc, g] using norm_sparsePiece_le u hc hR hu z f x
  have he : eLpNorm g p volume = eLpNorm ((ball z R).indicator f) p volume := by
    have htranslate : g = ((ball z R).indicator f) ∘ (fun x ↦ x + z) := by
      funext x
      exact sparsePiece_indicator_translate R z f x
    rw [htranslate]
    exact eLpNorm_comp_measurePreserving (hf.indicator measurableSet_ball).aestronglyMeasurable
      (measurePreserving_add_right volume z)
  rw [eLpNorm_const_smul, ← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hc, he] at H
  exact H
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
namespace OAI.Analysis.Fourier.Restriction
theorem finite_rpow_bound {N : ℕ} (a b : Fin N → ℝ≥0∞) (D : ℝ≥0∞)
    {p : ℝ} (hp : 0 < p) (h : ∀ i, a i ≤ D * b i) :
    (∑ i, a i ^ p) ^ (1 / p) ≤ D * (∑ i, b i ^ p) ^ (1 / p) := by
  calc
    _ ≤ (∑ i, (D * b i) ^ p) ^ (1 / p) := by
      apply ENNReal.rpow_le_rpow _ (by positivity)
      exact Finset.sum_le_sum (fun i _ ↦ ENNReal.rpow_le_rpow (h i) hp.le)
    _ = (D ^ p * ∑ i, b i ^ p) ^ (1 / p) := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      rw [Finset.mul_sum]
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp.ne', ENNReal.rpow_one]
theorem disjoint_indicator_Lp_sum_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {N : ℕ} (s : Fin N → Set X) (hs : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (fun i j ↦ Disjoint (s i) (s j)))
    {f : X → ℂ} (hf : Measurable f) {p : ℝ} (hp : 0 < p) :
    (∑ i, eLpNorm ((s i).indicator f) (ENNReal.ofReal p) μ ^ p) ^ (1 / p) ≤
      eLpNorm f (ENNReal.ofReal p) μ := by
  have hi (i : Fin N) : eLpNorm ((s i).indicator f) (ENNReal.ofReal p) μ ^ p =
      ∫⁻ x, ‖(s i).indicator f x‖ₑ ^ p ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  simp_rw [hi]
  rw [← MeasureTheory.lintegral_finsetSum _ (fun i _ ↦ (hf.indicator (hs i)).enorm.pow_const p),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  exact lintegral_mono (sum_indicator_enorm_rpow_le s hd f hp)
theorem sparsePiece_Lp_sum_le {n N : ℕ} (u : SchwartzMap (Space n) ℂ)
    {c R : ℝ} (hc : 0 < c) (hR : 0 < R) (hu : ∀ x, ‖x‖ ≤ 1 → c ≤ ‖u x‖)
    (z : Fin N → Space n)
    (hd : Pairwise (fun i j ↦ Disjoint (ball (z i) R) (ball (z j) R)))
    {f : Space n → ℂ} (hf : Measurable f) {p : ℝ} (hp : 0 < p) :
    (∑ i, eLpNorm (sparsePiece u R (z i) f) (ENNReal.ofReal p) volume ^ p) ^ (1 / p) ≤
      ENNReal.ofReal c⁻¹ * eLpNorm f (ENNReal.ofReal p) volume := by
  apply (finite_rpow_bound _ _ (ENNReal.ofReal c⁻¹) hp
    (fun i ↦ eLpNorm_sparsePiece_le u hc hR hu (z i) hf _)).trans
  exact mul_le_mul' le_rfl (disjoint_indicator_Lp_sum_le volume (fun i ↦ ball (z i) R)
    (fun _ ↦ measurableSet_ball) hd hf hp)
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
namespace OAI.Analysis.Fourier.Restriction
theorem sparse_annulus_measure_le {n : ℕ} {R : ℝ} (hR : 1 ≤ R) :
    volume (sphericalAnnulus (n := n) ((2 * R)⁻¹)) ≤ volume (closedBall (0 : Space n) 2) := by
  exact measure_mono (sphericalAnnulus_subset_closedBall (by have := (sparse_annulus_width hR).2; linarith))
theorem sparse_annulus_finite {n : ℕ} {R : ℝ} (hR : 1 ≤ R) :
    IsFiniteMeasure (volume.restrict (sphericalAnnulus (n := n) ((2 * R)⁻¹))) := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact (sparse_annulus_measure_le hR).trans_lt (measure_closedBall_lt_top)
theorem sparse_fourier_identity {n N : ℕ} (u : SchwartzMap (Space n) ℂ)
    {c R : ℝ} (hc : 0 < c) (hR : 1 ≤ R)
    (hu : ∀ x, ‖x‖ ≤ 1 → c ≤ ‖u x‖)
    (hF : ∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1)
    (hFs : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0)
    (z : Fin N → Space n)
    (hd : Pairwise (fun i j ↦ Disjoint (ball (z i) R) (ball (z j) R)))
    {f : Space n → ℂ} (hfm : Measurable f) (hfi : Integrable f)
    (hfs : ∀ x, (∀ i, x ∉ ball (z i) R) → f x = 0)
    (ω : Space n) (hω : ‖ω‖ = 1) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ω = (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
      integralKernel (Measure.count.prod (volume.restrict (sphericalAnnulus ((2 * R)⁻¹))))
        (indexedLocalizedKernel u R z)
        (fun p : Fin N × Space n ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier (sparsePiece u R (z p.1) f) p.2) ω := by
  let g (i : Fin N) := sparsePiece u R (z i) f
  let ν := volume.restrict (sphericalAnnulus (n := n) ((2 * R)⁻¹))
  have : IsFiniteMeasure ν := sparse_annulus_finite hR
  have hR0 : 0 < R := by linarith
  have hg (i : Fin N) : Integrable (g i) := integrable_sparsePiece u hc hR0 hu (z i) hfm hfi
  have hrecover (i : Fin N) : (fun x ↦ g i (x - z i) * u (R⁻¹ • (x - z i))) = (ball (z i) R).indicator f := by
    funext x
    exact sparsePiece_recover u hc hR0 hu (z i) f x
  calc
    _ = OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ ∑ i, (ball (z i) R).indicator f x) ω := by
      congr 1
      funext x
      exact (sum_ball_indicators_eq z R hd f hfs x).symm
    _ = ∑ i, OAI.Analysis.Fourier.LocalSmoothing.angularFourier ((ball (z i) R).indicator f) ω :=
      angularFourier_sum Finset.univ _ (fun i _ ↦ hfi.indicator measurableSet_ball) ω
    _ = ∑ i, (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
        ∫ ξ, localizedFourierKernel u R (z i) ω ξ * OAI.Analysis.Fourier.LocalSmoothing.angularFourier (g i) ξ ∂ν := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← hrecover i]
      exact localizedFourierKernel_annulus_reconstruction (hg i) u hFs hR0 (z i) ω hω
    _ = (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
        ∑ i, ∫ ξ, localizedFourierKernel u R (z i) ω ξ * OAI.Analysis.Fourier.LocalSmoothing.angularFourier (g i) ξ ∂ν := by
      rw [Finset.smul_sum]
    _ = _ := by
      congr 1
      exact (integralKernel_finite_sum u hF hR0 z ν (integrable_finite_fourier g hg ν) ω).symm
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
namespace OAI.Analysis.Fourier.Restriction
theorem localSmoothing_sparse_input_norm (hls : (∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε →
    let E := EuclideanSpace ℝ (Fin n)
    let σ := (volume : Measure E).toSphere.map Subtype.val
    let q := ENNReal.ofReal (2 * (n : ℝ) / (n + 1))
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ R : ℝ, 1 ≤ R → ∀ f : E → ℂ,
      Measurable f → Integrable f → (∀ x, R < ‖x‖ → f x = 0) →
      eLpNorm (fun ξ : E => ∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * f x) q σ ≤
        C * ENNReal.ofReal (R ^ ε) * eLpNorm f q volume))
    {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : SchwartzMap (Space n) ℂ) (c : ℝ), 0 < c →
      (∀ x, ‖x‖ ≤ 1 → c ≤ ‖u x‖) → ∀ (N : ℕ) (R : ℝ), 1 ≤ R →
      ∀ z : Fin N → Space n,
      Pairwise (fun i j ↦ Disjoint (ball (z i) R) (ball (z j) R)) →
      ∀ f : Space n → ℂ, Measurable f → Integrable f →
      eLpNorm (fun p : Fin N × Space n ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier (sparsePiece u R (z p.1) f) p.2)
        (ENNReal.ofReal (restrictionInputExponent n))
        (Measure.count.prod (volume.restrict (sphericalAnnulus ((2 * R)⁻¹)))) ≤
      C * ENNReal.ofReal ((2 * R)⁻¹) ^ (1 / restrictionInputExponent n) *
        ENNReal.ofReal (R ^ ε) * ENNReal.ofReal c⁻¹ *
        eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume := by
  obtain ⟨C, hC, HC⟩ := localSmoothing_thin_annulus hls hn hε
  refine ⟨C, hC, ?_⟩
  intro u c hc hu N R hR z hd f hfm hfi
  let g (i : Fin N) := sparsePiece u R (z i) f
  let ν := volume.restrict (sphericalAnnulus (n := n) ((2 * R)⁻¹))
  have : IsFiniteMeasure ν := sparse_annulus_finite hR
  have hR0 : 0 < R := by linarith
  have hp : 0 < restrictionInputExponent n := lt_trans zero_lt_one (restrictionInputExponent_bounds hn).1
  have hgi (i : Fin N) : Integrable (g i) := integrable_sparsePiece u hc hR0 hu (z i) hfm hfi
  have hgm (i : Fin N) : Measurable (g i) := measurable_sparsePiece u R (z i) hfm
  have H := eLpNorm_finite_family_bound ν (measurable_finite_fourier g hgi) hp
    (fun i ↦ eLpNorm (g i) (ENNReal.ofReal (restrictionInputExponent n)) volume)
    (C * ENNReal.ofReal ((2 * R)⁻¹) ^ (1 / restrictionInputExponent n) * ENNReal.ofReal (R ^ ε))
    (fun i ↦ HC R hR (g i) (hgm i) (hgi i) (sparsePiece_support u R (z i) f)
      ((2 * R)⁻¹) (sparse_annulus_width hR).1 (sparse_annulus_width hR).2)
  apply H.trans
  calc
    _ ≤ (C * ENNReal.ofReal ((2 * R)⁻¹) ^ (1 / restrictionInputExponent n) * ENNReal.ofReal (R ^ ε)) *
        (ENNReal.ofReal c⁻¹ * eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume) :=
      mul_le_mul' le_rfl (sparsePiece_Lp_sum_le u hc hR0 hu z hd hfm hp)
    _ = _ := by ring
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
namespace OAI.Analysis.Fourier.Restriction
theorem localSmoothing_sparse_restriction_indexed (hls : (∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε →
    let E := EuclideanSpace ℝ (Fin n)
    let σ := (volume : Measure E).toSphere.map Subtype.val
    let q := ENNReal.ofReal (2 * (n : ℝ) / (n + 1))
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ R : ℝ, 1 ≤ R → ∀ f : E → ℂ,
      Measurable f → Integrable f → (∀ x, R < ‖x‖ → f x = 0) →
      eLpNorm (fun ξ : E => ∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * f x) q σ ≤
        C * ENNReal.ofReal (R ^ ε) * eLpNorm f q volume))
    {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (N : ℕ) (R : ℝ), 1 ≤ R →
      ∀ z : Fin N → Space n,
      (∀ i j, i ≠ j → R ^ (16 * n) * (N : ℝ) ^ (16 * n) ≤ dist (z i) (z j)) →
      ∀ f : Space n → ℂ, Measurable f → Integrable f →
      (∀ x, (∀ i, x ∉ ball (z i) R) → f x = 0) →
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal (restrictionInputExponent n)) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * ENNReal.ofReal (R ^ ε) * eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume := by
  obtain ⟨u, c, hc, hu, hr, hF, hFs⟩ := sparse_cutoff_exists n
  obtain ⟨hp, hp2⟩ := restrictionInputExponent_bounds hn
  let V := volume (closedBall (0 : Space n) 2)
  have hV : V ≠ ⊤ := (measure_closedBall_lt_top).ne
  obtain ⟨A, hA, HA⟩ := sparse_integralKernel_bound hn u hF hr hFs hp hp2 hV
  obtain ⟨B, hB, HB⟩ := localSmoothing_sparse_input_norm hls hn hε
  let t : ℝ := ((2 * Real.pi) ^ n)⁻¹
  have ht : 0 < t := by dsimp [t]; positivity
  let C := ENNReal.ofReal t * A * B * ENNReal.ofReal c⁻¹
  refine ⟨C, ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA) hB) ENNReal.ofReal_ne_top, ?_⟩
  intro N R hR z hsep f hfm hfi hfs
  let ν := volume.restrict (sphericalAnnulus (n := n) ((2 * R)⁻¹))
  have : IsFiniteMeasure ν := sparse_annulus_finite hR
  let g (i : Fin N) := sparsePiece u R (z i) f
  let G : Fin N × Space n → ℂ := fun p ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier (g p.1) p.2
  let T := integralKernel (Measure.count.prod ν) (indexedLocalizedKernel u R z) G
  have hR0 : 0 < R := by linarith
  have hgi (i : Fin N) : Integrable (g i) := integrable_sparsePiece u hc hR0 hu (z i) hfm hfi
  have hGm : Measurable G := measurable_finite_fourier g hgi
  have hGi : Integrable G (Measure.count.prod ν) := integrable_finite_fourier g hgi ν
  have hd := sparse_balls_disjoint hn hR z hsep
  have Hop := HA N R hR z hsep ν inferInstance Measure.restrict_le_self
    (by simpa only [ν, Measure.restrict_apply_univ] using sparse_annulus_measure_le (n := n) hR) G hGm hGi
  have Hin := HB u c hc hu N R hR z hd f hfm hfi
  have heq : OAI.Analysis.Fourier.LocalSmoothing.angularFourier f =ᵐ[OAI.Analysis.Fourier.Restriction.sphereMeasure n] fun ω ↦ t • T ω := by
    filter_upwards [OAI.MeasureTheory.Kakeya.ae_sphereMeasure_norm n] with ω hω
    exact sparse_fourier_identity u hc hR hu hF hFs z hd hfm hfi hfs ω hω
  have hscale : ENNReal.ofReal R ^ (1 / restrictionInputExponent n) *
      ENNReal.ofReal ((2 * R)⁻¹) ^ (1 / restrictionInputExponent n) ≤ 1 := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.ofReal_mul hR0.le, show R * (2 * R)⁻¹ = (1 / 2 : ℝ) by field_simp]
    simpa only [ENNReal.one_rpow] using ENNReal.rpow_le_rpow
      (by norm_num : ENNReal.ofReal (1 / 2 : ℝ) ≤ 1) (by positivity : 0 ≤ 1 / restrictionInputExponent n)
  rw [eLpNorm_congr_ae heq]
  change eLpNorm (t • T) (ENNReal.ofReal (restrictionInputExponent n)) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤ _
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_pos ht]
  calc
    _ ≤ ENNReal.ofReal t * (A * ENNReal.ofReal R ^ (1 / restrictionInputExponent n) *
        eLpNorm G (ENNReal.ofReal (restrictionInputExponent n)) (Measure.count.prod ν)) :=
      mul_le_mul' le_rfl Hop
    _ ≤ ENNReal.ofReal t * (A * ENNReal.ofReal R ^ (1 / restrictionInputExponent n) *
        (B * ENNReal.ofReal ((2 * R)⁻¹) ^ (1 / restrictionInputExponent n) * ENNReal.ofReal (R ^ ε) *
          ENNReal.ofReal c⁻¹ * eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl Hin)
    _ = (C * ENNReal.ofReal (R ^ ε) * eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume) *
        (ENNReal.ofReal R ^ (1 / restrictionInputExponent n) *
          ENNReal.ofReal ((2 * R)⁻¹) ^ (1 / restrictionInputExponent n)) := by dsimp [C]; ring
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul' le_rfl hscale
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal
namespace OAI.Analysis.Fourier.Restriction
theorem eLpNorm_le_bound_mul_measure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {g : X → ℂ} (hg : AEStronglyMeasurable g μ)
    {E : Set X} (hE : MeasurableSet E) {A : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ x, ‖g x‖ ≤ A) (hsupport : ∀ x, x ∉ E → g x = 0)
    {p : ℝ} (hp : 0 < p) :
    eLpNorm g (ENNReal.ofReal p) μ ≤ ENNReal.ofReal A * μ E ^ (1 / p) := by
  have hmono : eLpNorm g (ENNReal.ofReal p) μ ≤
      eLpNorm (E.indicator (fun _ ↦ (A : ℂ))) (ENNReal.ofReal p) μ := by
    apply eLpNorm_mono
    intro x
    by_cases hx : x ∈ E
    · simpa [hx, Complex.norm_real, abs_of_nonneg hA] using hbound x
    · simp [hx, hsupport x hx]
  calc
    _ ≤ _ := hmono
    _ = ENNReal.ofReal A * μ E ^ (1 / p) := by
      rw [eLpNorm_indicator_const hE (by positivity) ENNReal.ofReal_ne_top]
      simp [ENNReal.toReal_ofReal hp.le, ← ofReal_norm, Complex.norm_real, abs_of_nonneg hA]
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators RealInnerProductSpace
namespace OAI.Analysis.Fourier.Restriction
def smallBallBump {n : ℕ} : Space n → ℂ :=
  (ball 0 (1 / 4)).indicator (fun _ ↦ 1)
def separatedBumpSum {n : ℕ} (E : Finset (Space n)) (a : Space n → ℂ) : Space n → ℂ :=
  fun x ↦ ∑ z ∈ E, a z * smallBallBump (x - z)
def finitePhaseSum {n : ℕ} (E : Finset (Space n)) (a : Space n → ℂ) : Space n → ℂ :=
  fun ξ ↦ ∑ z ∈ E, a z * Complex.exp (-Complex.I * ((inner ℝ z ξ : ℝ) : ℂ))
theorem smallBallBump_translate {n : ℕ} (z x : Space n) :
    smallBallBump (x - z) = (ball z (1 / 4)).indicator (fun _ ↦ (1 : ℂ)) x := by
  have he : x - z ∈ ball (0 : Space n) (1 / 4) ↔ x ∈ ball z (1 / 4) := by
    simp only [mem_ball, dist_eq_norm, sub_zero]
  unfold smallBallBump
  by_cases hx : x ∈ ball z (1 / 4)
  · rw [indicator_of_mem (he.mpr hx), indicator_of_mem hx]
  · rw [indicator_of_notMem (fun h ↦ hx (he.mp h)), indicator_of_notMem hx]
theorem measurable_smallBallBump_translate {n : ℕ} (z : Space n) :
    Measurable (fun x ↦ smallBallBump (x - z)) := by
  simp_rw [smallBallBump_translate]
  exact measurable_const.indicator measurableSet_ball
theorem integrable_smallBallBump_translate {n : ℕ} (z : Space n) :
    Integrable (fun x ↦ smallBallBump (x - z)) := by
  simp_rw [smallBallBump_translate]
  have H : IntegrableOn (fun _ : Space n ↦ (1 : ℂ)) (ball z (1 / 4)) volume :=
    integrableOn_const (measure_ball_lt_top.ne)
  exact (integrable_indicator_iff measurableSet_ball).mpr H
theorem measurable_separatedBumpSum {n : ℕ} (E : Finset (Space n)) (a : Space n → ℂ) :
    Measurable (separatedBumpSum E a) := by
  apply Finset.measurable_sum
  intro z hz
  exact (measurable_smallBallBump_translate z).const_mul (a z)
theorem integrable_separatedBumpSum {n : ℕ} (E : Finset (Space n)) (a : Space n → ℂ) :
    Integrable (separatedBumpSum E a) := by
  apply integrable_finsetSum
  intro z hz
  exact (integrable_smallBallBump_translate z).const_mul (a z)
theorem separatedBumpSum_eq_zero {n : ℕ} (E : Finset (Space n)) (a : Space n → ℂ)
    (x : Space n) (hx : ∀ z ∈ E, x ∉ ball z (1 / 4)) :
    separatedBumpSum E a x = 0 := by
  apply Finset.sum_eq_zero
  intro z hz
  rw [smallBallBump_translate, indicator_of_notMem (hx z hz), mul_zero]
theorem separatedBumpSum_norm_le_one {n : ℕ} (E : Finset (Space n)) (a : Space n → ℂ)
    (hsep : ∀ z ∈ E, ∀ w ∈ E, z ≠ w → 1 ≤ dist z w)
    (ha : ∀ z ∈ E, ‖a z‖ ≤ 1) (x : Space n) :
    ‖separatedBumpSum E a x‖ ≤ 1 := by
  by_cases hx : ∃ z ∈ E, x ∈ ball z (1 / 4)
  · obtain ⟨z, hz, hxz⟩ := hx
    have he : separatedBumpSum E a x = a z := by
      unfold separatedBumpSum
      rw [Finset.sum_eq_single z]
      · rw [smallBallBump_translate, indicator_of_mem hxz, mul_one]
      · intro w hw hwz
        have hxw : x ∉ ball w (1 / 4) := by
          intro hxw
          have H := dist_triangle w x z
          have hwx : dist w x < 1 / 4 := by simpa only [mem_ball, dist_comm] using hxw
          have hxz' : dist x z < 1 / 4 := hxz
          have HS := hsep w hw z hz hwz
          linarith
        rw [smallBallBump_translate, indicator_of_notMem hxw, mul_zero]
      · exact fun h ↦ (h hz).elim
    rw [he]
    exact ha z hz
  · have hz : ∀ z ∈ E, x ∉ ball z (1 / 4) := by simpa only [not_exists, not_and] using hx
    rw [separatedBumpSum_eq_zero E a x hz, norm_zero]
    norm_num
theorem angularFourier_separatedBumpSum {n : ℕ} (E : Finset (Space n))
    (a : Space n → ℂ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (separatedBumpSum E a) ξ =
      OAI.Analysis.Fourier.LocalSmoothing.angularFourier (smallBallBump : Space n → ℂ) ξ * finitePhaseSum E a ξ := by
  change OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ ∑ z ∈ E, a z * smallBallBump (x - z)) ξ = _
  rw [angularFourier_sum E _
    (fun z _ ↦ (integrable_smallBallBump_translate z).const_mul (a z))]
  simp_rw [angularFourier_const_mul, angularFourier_translate]
  rw [finitePhaseSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  ring
theorem continuous_finitePhaseSum {n : ℕ} (E : Finset (Space n)) (a : Space n → ℂ) :
    Continuous (finitePhaseSum E a) := by
  unfold finitePhaseSum
  fun_prop
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
namespace OAI.Analysis.Fourier.Restriction
theorem volume_finite_ball_union_le {n : ℕ} (E : Finset (Space n)) (r : ℝ) :
    volume (⋃ z ∈ E, ball z r) ≤ (E.card : ℝ≥0∞) * volume (ball (0 : Space n) r) := by
  have he (z : Space n) : volume (ball z r) = volume (ball (0 : Space n) r) := by
    have h := measure_preimage_add (volume : Measure (Space n)) z (ball z r)
    have hs : (fun x ↦ z + x) ⁻¹' ball z r = ball 0 r := by
      ext x
      simp only [mem_preimage, mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero]
    rw [hs] at h
    exact h.symm
  calc
    _ ≤ ∑ z ∈ E, volume (ball z r) := measure_biUnion_finset_le E _
    _ = _ := by simp only [he, Finset.sum_const, nsmul_eq_mul]
theorem eLpNorm_separatedBumpSum_le {n : ℕ} {p : ℝ} (hp : 0 < p)
    (E : Finset (Space n)) (a : Space n → ℂ)
    (hsep : ∀ z ∈ E, ∀ w ∈ E, z ≠ w → 1 ≤ dist z w)
    (ha : ∀ z ∈ E, ‖a z‖ ≤ 1) :
    eLpNorm (separatedBumpSum E a) (ENNReal.ofReal p) volume ≤
      ((E.card : ℝ≥0∞) * volume (ball (0 : Space n) (1 / 4))) ^ (1 / p) := by
  have H := eLpNorm_le_bound_mul_measure volume
    (measurable_separatedBumpSum E a).aestronglyMeasurable
    (E.measurableSet_biUnion (fun _ _ ↦ measurableSet_ball)) (by norm_num : (0 : ℝ) ≤ 1)
    (separatedBumpSum_norm_le_one E a hsep ha)
    (E := ⋃ z ∈ E, ball z (1 / 4))
    (by
      intro x hx
      apply separatedBumpSum_eq_zero
      simpa only [mem_iUnion, not_exists, not_and] using hx) hp
  simp only [ENNReal.ofReal_one, one_mul] at H
  exact H.trans (ENNReal.rpow_le_rpow (volume_finite_ball_union_le E _) (by positivity))
theorem eLpNorm_finitePhaseSum_le_bumps {n : ℕ} (E : Finset (Space n))
    (a : Space n → ℂ) (p : ℝ≥0∞) :
    ENNReal.ofReal (volume.real (ball (0 : Space n) (1 / 4)) / 2) *
        eLpNorm (finitePhaseSum E a) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (separatedBumpSum E a)) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  let c := volume.real (ball (0 : Space n) (1 / 4)) / 2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have H : eLpNorm ((c : ℂ) • finitePhaseSum E a) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (separatedBumpSum E a)) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
    apply eLpNorm_mono_ae
    filter_upwards [OAI.MeasureTheory.Kakeya.ae_sphereMeasure_norm n] with ξ hξ
    have Hlow := small_ball_fourier_lower (n := n) (r := 1 / 4) le_rfl (le_of_eq hξ)
    rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc,
      angularFourier_separatedBumpSum, norm_mul]
    exact mul_le_mul_of_nonneg_right Hlow (norm_nonneg _)
  simpa only [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hc] using H
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal BigOperators
namespace OAI.Analysis.Fourier.Restriction
theorem fourier_bound_of_finite_cover {n : ℕ} {ι : Type*}
    (I : Finset ι) (U : ι → Set (Space n)) (hUm : ∀ i, MeasurableSet (U i))
    (B : ι → ℝ≥0∞) {p q : ℝ≥0∞} (hq : 1 ≤ q)
    (hlocal : ∀ i ∈ I, ∀ g : Space n → ℂ, Measurable g → Integrable g →
      (∀ x, x ∉ U i → g x = 0) →
        eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier g) q (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤ B i * eLpNorm g p volume)
    {f : Space n → ℂ} (hf : Measurable f) (hfi : Integrable f)
    (hfs : ∀ x, (∀ i ∈ I, x ∉ U i) → f x = 0) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) q (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      (∑ i ∈ I, B i) * eLpNorm f p volume := by
  classical
  induction I using Finset.induction_on generalizing f with
  | empty =>
    have he : f = (fun _ ↦ 0) := funext fun x ↦ hfs x (by simp)
    have hF : OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun _ : Space n ↦ (0 : ℂ)) = (fun _ ↦ 0) := by
      funext ξ
      simp [OAI.Analysis.Fourier.LocalSmoothing.angularFourier]
    rw [he, hF]
    simp
  | @insert i I hi ih =>
    let g := (U i).indicator f
    let h := (U i)ᶜ.indicator f
    have hgm : Measurable g := hf.indicator (hUm i)
    have hhm : Measurable h := hf.indicator (hUm i).compl
    have hgi : Integrable g := hfi.indicator (hUm i)
    have hhi : Integrable h := hfi.indicator (hUm i).compl
    have hgsub : eLpNorm g p volume ≤ eLpNorm f p volume := by
      apply eLpNorm_mono
      intro x
      by_cases hx : x ∈ U i <;> simp [g, hx]
    have hhsub : eLpNorm h p volume ≤ eLpNorm f p volume := by
      apply eLpNorm_mono
      intro x
      by_cases hx : x ∈ U i <;> simp [h, hx]
    have hgs : ∀ x, x ∉ U i → g x = 0 := by
      intro x hx
      simp [g, hx]
    have hhs : ∀ x, (∀ j ∈ I, x ∉ U j) → h x = 0 := by
      intro x hx
      by_cases hxi : x ∈ U i
      · simp [h, hxi]
      · have hz : f x = 0 := hfs x (by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact hxi
          · exact hx j hj)
        simp [h, hz]
    have Hg := hlocal i (Finset.mem_insert_self _ _) g hgm hgi hgs
    have Hh := ih (fun j hj ↦ hlocal j (Finset.mem_insert_of_mem hj)) hhm hhi hhs
    have hsum : f = (fun x ↦ g x + h x) := by
      funext x
      by_cases hx : x ∈ U i <;> simp [g, h, hx]
    have hF : OAI.Analysis.Fourier.LocalSmoothing.angularFourier f = (fun ξ ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier g ξ + OAI.Analysis.Fourier.LocalSmoothing.angularFourier h ξ) := by
      funext ξ
      rw [hsum]
      exact angularFourier_add hgi hhi ξ
    rw [hF, Finset.sum_insert hi]
    calc
      _ ≤ eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier g) q (OAI.Analysis.Fourier.Restriction.sphereMeasure n) + eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier h) q (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := eLpNorm_add_le (continuous_angularFourier hgi).aestronglyMeasurable (continuous_angularFourier hhi).aestronglyMeasurable hq
      _ ≤ B i * eLpNorm g p volume + (∑ j ∈ I, B j) * eLpNorm h p volume := add_le_add Hg Hh
      _ ≤ B i * eLpNorm f p volume + (∑ j ∈ I, B j) * eLpNorm f p volume := by gcongr
      _ = _ := (add_mul _ _ _).symm
end OAI.Analysis.Fourier.Restriction
end

section
namespace OAI.Analysis.Fourier.Restriction
theorem finite_relation_coloring {X : Type*} (R : X → X → Prop) [DecidableRel R]
    (hsymm : ∀ ⦃x y⦄, R x y → R y x) (hirr : ∀ x, ¬ R x x) (k : ℕ) (hk : 0 < k)
    (S : Finset X)
    (hdeg : ∀ x ∈ S, (S.filter (R x)).card < k) :
    ∃ c : X → Fin k, ∀ x ∈ S, ∀ y ∈ S, R x y → c x ≠ c y := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      exact ⟨fun _ ↦ ⟨0, hk⟩, by simp⟩
  | @insert x S hx ih =>
      have hdegS : ∀ y ∈ S, (S.filter (R y)).card < k := by
        intro y hy
        exact (Finset.card_le_card (Finset.filter_subset_filter _
          (Finset.subset_insert x S))).trans_lt (hdeg y (Finset.mem_insert_of_mem hy))
      obtain ⟨c, hc⟩ := ih hdegS
      let used : Finset (Fin k) := (S.filter (R x)).image c
      have hu : used.card < k := (Finset.card_image_le).trans_lt
        ((Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert x S))).trans_lt
          (hdeg x (Finset.mem_insert_self x S)))
      have hex : ∃ a : Fin k, a ∉ used := by
        by_contra! h
        have he : used = Finset.univ := Finset.eq_univ_iff_forall.mpr h
        simp [he] at hu
      obtain ⟨a, ha⟩ := hex
      refine ⟨Function.update c x a, ?_⟩
      intro y hy z hz hyz
      by_cases hyx : y = x
      · subst y
        have hzx : z ≠ x := by intro he; subst z; exact hirr x hyz
        have hzS : z ∈ S := Finset.mem_of_mem_insert_of_ne hz hzx
        have hcz : c z ∈ used := Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hzS, hyz⟩, rfl⟩
        simpa [Function.update_apply, hzx] using (ne_of_mem_of_not_mem hcz ha).symm
      · by_cases hzx : z = x
        · subst z
          have hyS : y ∈ S := Finset.mem_of_mem_insert_of_ne hy hyx
          have hcy : c y ∈ used := Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyS, hsymm hyz⟩, rfl⟩
          simpa [Function.update_apply, hyx] using (ne_of_mem_of_not_mem hcy ha)
        · have hyS : y ∈ S := Finset.mem_of_mem_insert_of_ne hy hyx
          have hzS : z ∈ S := Finset.mem_of_mem_insert_of_ne hz hzx
          simpa [Function.update_apply, hyx, hzx] using hc y hyS z hzS hyz
theorem finite_metric_coloring {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (S : Finset X) (r : ℝ) (k : ℕ) (hk : 0 < k)
    (hdeg : ∀ x ∈ S, (S.filter (fun y ↦ y ≠ x ∧ dist x y < r)).card < k) :
    ∃ c : X → Fin k, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x = c y → r ≤ dist x y := by
  classical
  obtain ⟨c, hc⟩ := finite_relation_coloring
    (fun x y ↦ y ≠ x ∧ dist x y < r)
    (by intro x y h; exact ⟨h.1.symm, by simpa [dist_comm] using h.2⟩)
    (by intro x h; exact h.1 rfl) k hk S hdeg
  refine ⟨c, ?_⟩
  intro x hx y hy hxy he
  by_contra h
  exact hc x hx y hy ⟨hxy.symm, lt_of_not_ge h⟩ he
end OAI.Analysis.Fourier.Restriction
end

section
namespace OAI.Analysis.Fourier.Restriction
theorem finite_separated_cover {X : Type*} [PseudoMetricSpace X]
    (S : Finset X) {r : ℝ} (hr : 0 < r) :
    ∃ T : Finset X, T ⊆ S ∧
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → r ≤ dist x y) ∧
      ∀ x ∈ S, ∃ y ∈ T, dist x y < r := by
  classical
  let separated (T : Finset X) : Prop := ∀ x ∈ T, ∀ y ∈ T, x ≠ y → r ≤ dist x y
  let candidates := S.powerset.filter separated
  have hne : candidates.Nonempty := ⟨∅, by simp [candidates, separated]⟩
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image candidates Finset.card hne
  have hsub : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  have hsep : separated T := (Finset.mem_filter.mp hT).2
  refine ⟨T, hsub, hsep, ?_⟩
  intro x hx
  by_contra! hfar
  have hxT : x ∉ T := by
    intro h
    have H := hfar x h
    exact hr.not_ge (by simpa using H)
  have hins : separated (insert x T) := by
    intro y hy z hz hyz
    by_cases hyx : y = x
    · subst y
      exact hfar z ((Finset.mem_insert.mp hz).resolve_left hyz.symm)
    · by_cases hzx : z = x
      · subst z
        simpa [dist_comm] using hfar y (Finset.mem_of_mem_insert_of_ne hy hyx)
      · exact hsep y (Finset.mem_of_mem_insert_of_ne hy hyx)
          z (Finset.mem_of_mem_insert_of_ne hz hzx) hyz
  have hinc : insert x T ∈ candidates := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx hsub), hins⟩
  have H := hmax (insert x T) hinc
  rw [Finset.card_insert_of_notMem hxT] at H
  omega
end OAI.Analysis.Fourier.Restriction
end

section
open scoped BigOperators
namespace OAI.Analysis.Fourier.Restriction
theorem card_mul_le_of_disjoint_subsets {ι X : Type*} [DecidableEq X]
    (S : Finset ι) (F : Finset X) (B : ι → Finset X) (m : ℕ)
    (hdisj : (S : Set ι).PairwiseDisjoint B)
    (hsub : ∀ i ∈ S, B i ⊆ F) (hcard : ∀ i ∈ S, m ≤ (B i).card) :
    S.card * m ≤ F.card := by
  calc
    S.card * m = ∑ i ∈ S, m := by simp
    _ ≤ ∑ i ∈ S, (B i).card := Finset.sum_le_sum hcard
    _ = (S.biUnion B).card := (Finset.card_biUnion hdisj).symm
    _ ≤ F.card := Finset.card_le_card (by
      intro x hx
      obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
      exact hsub i hi hx)
theorem separated_local_card_bound {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (S E : Finset X) {ρ R : ℝ} (hρR : ρ ≤ R) (x : X) (m : ℕ)
    (hsep : ∀ z ∈ S, ∀ w ∈ S, z ≠ w → 2 * ρ ≤ dist z w)
    (hlower : ∀ z ∈ S, m ≤ (E.filter (fun y ↦ dist z y < ρ)).card) :
    (S.filter (fun z ↦ dist x z < R)).card * m ≤
      (E.filter (fun y ↦ dist x y < 2 * R)).card := by
  classical
  apply card_mul_le_of_disjoint_subsets
    (S.filter (fun z ↦ dist x z < R))
    (E.filter (fun y ↦ dist x y < 2 * R))
    (fun z ↦ E.filter (fun y ↦ dist z y < ρ)) m
  · intro z hz w hw hzw
    apply Finset.disjoint_left.mpr
    intro y hyz hyw
    have hzS := (Finset.mem_filter.mp hz).1
    have hwS := (Finset.mem_filter.mp hw).1
    have hzy := (Finset.mem_filter.mp hyz).2
    have hwy := (Finset.mem_filter.mp hyw).2
    have htri := dist_triangle z y w
    rw [dist_comm y w] at htri
    have hdist := hsep z hzS w hwS hzw
    linarith
  · intro z hz y hy
    have hxz := (Finset.mem_filter.mp hz).2
    obtain ⟨hyE, hzy⟩ := Finset.mem_filter.mp hy
    apply Finset.mem_filter.mpr
    refine ⟨hyE, ?_⟩
    have htri := dist_triangle x z y
    linarith
  · intro z hz
    exact hlower z (Finset.mem_filter.mp hz).1
theorem separated_density_coloring {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (S E : Finset X) {ρ R : ℝ} (hρR : ρ ≤ R) (m k : ℕ) (hm : 0 < m) (hk : 0 < k)
    (hsep : ∀ z ∈ S, ∀ w ∈ S, z ≠ w → 2 * ρ ≤ dist z w)
    (hlower : ∀ z ∈ S, m ≤ (E.filter (fun y ↦ dist z y < ρ)).card)
    (hupper : ∀ z ∈ S, (E.filter (fun y ↦ dist z y < 2 * R)).card < k * m) :
    ∃ c : X → Fin k, ∀ z ∈ S, ∀ w ∈ S, z ≠ w → c z = c w → R ≤ dist z w := by
  apply finite_metric_coloring S R k hk
  intro z hz
  have H := (separated_local_card_bound S E hρR z m hsep hlower).trans_lt (hupper z hz)
  have Hcard : (S.filter (fun w ↦ dist z w < R)).card < k :=
    (Nat.mul_lt_mul_right hm).mp H
  apply lt_of_le_of_lt (Finset.card_le_card ?_) Hcard
  intro w hw
  obtain ⟨hwS, hneq, hdist⟩ := Finset.mem_filter.mp hw
  exact Finset.mem_filter.mpr ⟨hwS, hdist⟩
end OAI.Analysis.Fourier.Restriction
end

section
namespace OAI.Analysis.Fourier.Restriction
theorem exists_density_layer {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (E : Finset X) (K N : ℕ) (hN : 0 < N) (hcard : E.card ≤ K ^ N)
    (r : ℕ → ℝ) (hr0 : 0 < r 0) (x : X) (hx : x ∈ E) :
    ∃ j < N,
      K ^ j ≤ (E.filter (fun y ↦ dist x y < 2 * r j)).card ∧
      (E.filter (fun y ↦ dist x y < 2 * r (j + 1))).card ≤ K ^ (j + 1) := by
  classical
  let P (k : ℕ) : Prop := 0 < k ∧ k ≤ N ∧
    (E.filter (fun y ↦ dist x y < 2 * r k)).card ≤ K ^ k
  have hex : ∃ k, P k := ⟨N, hN, le_rfl, (Finset.card_filter_le _ _).trans hcard⟩
  let k := Nat.find hex
  have hk : P k := Nat.find_spec hex
  have hkpos : 0 < k := hk.1
  have hkle : k ≤ N := hk.2.1
  have hnext : k - 1 + 1 = k := by omega
  refine ⟨k - 1, by omega, ?_, ?_⟩
  · by_cases hkone : k = 1
    · have hcount : 0 < (E.filter (fun y ↦ dist x y < 2 * r 0)).card := by
        apply Finset.card_pos.mpr
        exact ⟨x, Finset.mem_filter.mpr ⟨hx, by simpa using (mul_pos (by norm_num : (0 : ℝ) < 2) hr0)⟩⟩
      convert Nat.succ_le_of_lt hcount using 1 <;> simp [hkone]
    · have hnot : ¬ P (k - 1) := Nat.find_min hex (by omega)
      have hkminus : 0 < k - 1 := by omega
      have hkminusN : k - 1 ≤ N := by omega
      have hlarge : K ^ (k - 1) < (E.filter (fun y ↦ dist x y < 2 * r (k - 1))).card := by
        by_contra! h
        exact hnot ⟨hkminus, hkminusN, h⟩
      exact hlarge.le
  · simpa only [hnext] using hk.2.2
end OAI.Analysis.Fourier.Restriction
end

section
namespace OAI.Analysis.Fourier.Restriction
theorem finite_sparse_cover {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (E : Finset X) (K N : ℕ) (hK : 0 < K) (hN : 0 < N) (hcard : E.card ≤ K ^ N)
    (r : ℕ → ℝ) (hr : ∀ j, 0 < r j) (hstep : ∀ j < N, 2 * r j ≤ r (j + 1)) :
    ∃ T : Fin N → Finset X, ∃ c : Fin N → X → Fin (K + 1),
      (∀ j, T j ⊆ E) ∧
      (∀ j, ∀ z ∈ T j, ∀ w ∈ T j, z ≠ w → c j z = c j w → r (j + 1) ≤ dist z w) ∧
      ∀ x ∈ E, ∃ j : Fin N, ∃ y ∈ T j, dist x y < 4 * r j := by
  classical
  let A (j : Fin N) : Finset X := E.filter (fun x ↦
    K ^ (j : ℕ) ≤ (E.filter (fun y ↦ dist x y < 2 * r j)).card ∧
    (E.filter (fun y ↦ dist x y < 2 * r (j + 1))).card ≤ K ^ ((j : ℕ) + 1))
  have hex (j : Fin N) : ∃ T : Finset X, ∃ c : X → Fin (K + 1),
      T ⊆ E ∧
      (∀ z ∈ T, ∀ w ∈ T, z ≠ w → c z = c w → r (j + 1) ≤ dist z w) ∧
      ∀ x ∈ A j, ∃ y ∈ T, dist x y < 4 * r j := by
    obtain ⟨T, hTA, hsep, hcover⟩ := finite_separated_cover (A j)
      (show 0 < 4 * r j from mul_pos (by norm_num) (hr j))
    have hTE : T ⊆ E := hTA.trans (Finset.filter_subset _ _)
    have hsmall : ∀ z ∈ T, K ^ (j : ℕ) ≤
        (E.filter (fun y ↦ dist z y < 2 * r j)).card := by
      intro z hz
      exact (Finset.mem_filter.mp (hTA hz)).2.1
    have hlarge : ∀ z ∈ T, (E.filter (fun y ↦ dist z y < 2 * r (j + 1))).card <
        (K + 1) * K ^ (j : ℕ) := by
      intro z hz
      have H := (Finset.mem_filter.mp (hTA hz)).2.2
      have hpow : 0 < K ^ (j : ℕ) := pow_pos hK _
      rw [pow_succ] at H
      nlinarith
    obtain ⟨c, hc⟩ := separated_density_coloring T E (hstep j j.isLt)
      (K ^ (j : ℕ)) (K + 1) (pow_pos hK _) (by omega)
      (by intro z hz w hw hzw; simpa only [show 2 * (2 * r j) = 4 * r j by ring] using hsep z hz w hw hzw)
      hsmall hlarge
    exact ⟨T, c, hTE, hc, hcover⟩
  choose T c hTE hc hcover using hex
  refine ⟨T, c, hTE, hc, ?_⟩
  intro x hx
  obtain ⟨j, hj, hlo, hhi⟩ := exists_density_layer E K N hN hcard r (hr 0) x hx
  let j' : Fin N := ⟨j, hj⟩
  have hxA : x ∈ A j' := Finset.mem_filter.mpr ⟨hx, hlo, hhi⟩
  obtain ⟨y, hy, hxy⟩ := hcover j' x hxA
  exact ⟨j', y, hy, hxy⟩
end OAI.Analysis.Fourier.Restriction
end

section
namespace OAI.Analysis.Fourier.Restriction
def sparseScale (M D j : ℕ) : ℝ :=
  (4 * ((M : ℝ) + 1)) ^ ((3 * D + 1) ^ j)
theorem sparseScale_succ (M D j : ℕ) :
    sparseScale M D (j + 1) = sparseScale M D j ^ (3 * D + 1) := by
  simp only [sparseScale, pow_succ, pow_mul]
theorem sparseScale_base_le (M D j : ℕ) :
    4 * ((M : ℝ) + 1) ≤ sparseScale M D j := by
  apply le_self_pow₀
  · have h := Nat.cast_nonneg (α := ℝ) M
    linarith
  · exact (pow_pos (by omega : 0 < 3 * D + 1) j).ne'
theorem sparseScale_ge_four (M D j : ℕ) : 4 ≤ sparseScale M D j :=
  (by have h := Nat.cast_nonneg (α := ℝ) M; linarith : 4 ≤ 4 * ((M : ℝ) + 1)).trans
    (sparseScale_base_le M D j)
theorem sparseScale_step (M D j : ℕ) (hD : 0 < D) :
    2 * sparseScale M D j ≤ sparseScale M D (j + 1) := by
  rw [sparseScale_succ]
  have hfour := sparseScale_ge_four M D j
  have hsq : 2 * sparseScale M D j ≤ sparseScale M D j ^ 2 := by nlinarith
  exact hsq.trans (pow_le_pow_right₀ (by linarith) (by omega))
theorem sparseScale_mono (M D : ℕ) : Monotone (sparseScale M D) := by
  intro i j hij
  apply pow_le_pow_right₀ (by have h := Nat.cast_nonneg (α := ℝ) M; linarith)
  exact pow_le_pow_right₀ (by omega : 1 ≤ 3 * D + 1) hij
end OAI.Analysis.Fourier.Restriction
end

section
namespace OAI.Analysis.Fourier.Restriction
theorem exists_sparse_branching (M N : ℕ) (hM : 1 ≤ M) (hN : 0 < N) :
    ∃ K : ℕ, 0 < K ∧ M ≤ K ^ N ∧
      ((K + 1 : ℕ) : ℝ) ≤ 3 * (M : ℝ) ^ (1 / (N : ℝ)) := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) ≤ M := by positivity
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  let a : ℝ := (M : ℝ) ^ (1 / (N : ℝ))
  have ha : 1 ≤ a := Real.one_le_rpow hMr (one_div_nonneg.mpr hNr.le)
  have ha0 : 0 ≤ a := by linarith
  let K := Nat.floor a + 1
  have haK : a ≤ (K : ℝ) := by
    exact le_of_lt (by simpa only [K, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one a)
  have haN : a ^ N = (M : ℝ) := by
    dsimp [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM0,
      one_div_mul_cancel (ne_of_gt hNr), Real.rpow_one]
  have hpower : (M : ℝ) ≤ (K : ℝ) ^ N := by
    rw [← haN]
    exact pow_le_pow_left₀ ha0 haK N
  have hMK : M ≤ K ^ N := by exact_mod_cast hpower
  refine ⟨K, by omega, hMK, ?_⟩
  have hfloor := Nat.floor_le ha0
  simp only [K, Nat.cast_add, Nat.cast_one]
  change (Nat.floor a : ℝ) + 1 + 1 ≤ 3 * a
  linarith
end OAI.Analysis.Fourier.Restriction
end

section
namespace OAI.Analysis.Fourier.Restriction
theorem sparseScale_separation_five (M D j : ℕ) (hM : 1 ≤ M) :
    (5 * sparseScale M D j) ^ D * (M : ℝ) ^ D ≤ sparseScale M D (j + 1) := by
  have hbase := sparseScale_base_le M D j
  have hMreal : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hlarge : 8 ≤ sparseScale M D j := by linarith
  have hsmall : (M : ℝ) ≤ sparseScale M D j := by linarith
  have hsq : 5 * sparseScale M D j ≤ sparseScale M D j ^ 2 := by nlinarith
  calc
    _ ≤ (sparseScale M D j ^ 2) ^ D * sparseScale M D j ^ D := by gcongr
    _ = sparseScale M D j ^ (3 * D) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    _ ≤ sparseScale M D j ^ (3 * D + 1) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    _ = _ := (sparseScale_succ M D j).symm
theorem unit_ball_sparse_cover {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (E : Finset X) (M N D : ℕ) (hM : 1 ≤ M) (hcard : E.card ≤ M)
    (hN : 0 < N) (hD : 0 < D) :
    ∃ K : ℕ, ∃ T : Fin N → Finset X, ∃ c : Fin N → X → Fin (K + 1),
      ((N * (K + 1) : ℕ) : ℝ) ≤ 3 * N * (M : ℝ) ^ (1 / (N : ℝ)) ∧
      (∀ j, T j ⊆ E) ∧
      (∀ j, ∀ z ∈ T j, ∀ w ∈ T j, z ≠ w → c j z = c j w →
        (5 * sparseScale M D j) ^ D * (M : ℝ) ^ D ≤ dist z w) ∧
      (∀ x, (∃ e ∈ E, dist x e < 1) →
        ∃ j : Fin N, ∃ y ∈ T j, dist x y < 5 * sparseScale M D j) ∧
      ∀ j : Fin N, 5 * sparseScale M D j ≤
        5 * (4 * ((M : ℝ) + 1)) ^ ((3 * D + 1) ^ N) := by
  obtain ⟨K, hK, hMK, hcolor⟩ := exists_sparse_branching M N hM hN
  obtain ⟨T, c, hTE, hsep, hcover⟩ := finite_sparse_cover E K N hK hN (hcard.trans hMK)
    (sparseScale M D)
    (fun j ↦ (by norm_num : (0 : ℝ) < 4).trans_le (sparseScale_ge_four M D j))
    (fun j _ ↦ sparseScale_step M D j hD)
  refine ⟨K, T, c, ?_, hTE, ?_, ?_, ?_⟩
  · have H := mul_le_mul_of_nonneg_left hcolor (Nat.cast_nonneg (α := ℝ) N)
    simpa only [Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using H
  · intro j z hz w hw hzw hc
    exact (sparseScale_separation_five M D j hM).trans (hsep j z hz w hw hzw hc)
  · intro x hx
    obtain ⟨e, he, hxe⟩ := hx
    obtain ⟨j, y, hy, hey⟩ := hcover e he
    refine ⟨j, y, hy, ?_⟩
    have hr := sparseScale_ge_four M D j
    have htri := dist_triangle x e y
    linarith
  · intro j
    exact mul_le_mul_of_nonneg_left (sparseScale_mono M D (Nat.le_of_lt j.isLt)) (by norm_num)
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
namespace OAI.Analysis.Fourier.Restriction
def SparseFourierBound (n : ℕ) (p : ℝ≥0∞) (α : ℝ) (D : ℕ) (C : ℝ≥0∞) : Prop :=
  ∀ R : ℝ, 1 ≤ R → ∀ T : Finset (Space n),
    (∀ z ∈ T, ∀ w ∈ T, z ≠ w → R ^ D * (T.card : ℝ) ^ D ≤ dist z w) →
    ∀ f : Space n → ℂ, Measurable f → Integrable f →
      (∀ x, (∀ z ∈ T, x ∉ ball z R) → f x = 0) →
        eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
          C * ENNReal.ofReal (R ^ α) * eLpNorm f p volume
theorem sparseFourierBound_unit_ball_cover {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα : 0 ≤ α) {D : ℕ} (hD : 0 < D) {C : ℝ≥0∞}
    (hSparse : SparseFourierBound n p α D C)
    (E : Finset (Space n)) (M N : ℕ) (hM : 1 ≤ M) (hcard : E.card ≤ M) (hN : 0 < N)
    {f : Space n → ℂ} (hf : Measurable f) (hfi : Integrable f)
    (hfs : ∀ x, (∀ e ∈ E, x ∉ ball e 1) → f x = 0) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      ENNReal.ofReal (3 * N * (M : ℝ) ^ (1 / (N : ℝ))) *
        (C * ENNReal.ofReal ((5 * (4 * ((M : ℝ) + 1)) ^ ((3 * D + 1) ^ N)) ^ α)) *
          eLpNorm f p volume := by
  classical
  obtain ⟨K, T, c, hcount, hTE, hsep, hcover, hR⟩ :=
    unit_ball_sparse_cover E M N D hM hcard hN hD
  let S (i : Fin N × Fin (K + 1)) := (T i.1).filter (fun z ↦ c i.1 z = i.2)
  let R (j : Fin N) := 5 * sparseScale M D j
  let Rmax : ℝ := 5 * (4 * ((M : ℝ) + 1)) ^ ((3 * D + 1) ^ N)
  let U (i : Fin N × Fin (K + 1)) := ⋃ z ∈ S i, ball z (R i.1)
  have hUm : ∀ i, MeasurableSet (U i) := by
    intro i
    exact (isOpen_iUnion fun z ↦ isOpen_iUnion fun _ ↦ isOpen_ball).measurableSet
  have hRi (j : Fin N) : 1 ≤ R j := by
    have H := sparseScale_ge_four M D j
    dsimp [R]
    linarith
  have hSi (i : Fin N × Fin (K + 1)) : (S i).card ≤ M :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans
      ((Finset.card_le_card (hTE i.1)).trans hcard)
  have hSsep (i : Fin N × Fin (K + 1)) : ∀ z ∈ S i, ∀ w ∈ S i,
      z ≠ w → (R i.1) ^ D * ((S i).card : ℝ) ^ D ≤ dist z w := by
    intro z hz w hw hzw
    have hz' := Finset.mem_filter.mp hz
    have hw' := Finset.mem_filter.mp hw
    have H := hsep i.1 z hz'.1 w hw'.1 hzw (hz'.2.trans hw'.2.symm)
    apply le_trans _ H
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (le_trans zero_le_one (hRi i.1)) D)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hSi i) D
  have H := fourier_bound_of_finite_cover Finset.univ U hUm
    (fun i ↦ C * ENNReal.ofReal ((R i.1) ^ α)) hp (fun i _ g hgm hgi hgs ↦ by
      apply hSparse (R i.1) (hRi i.1) (S i) (hSsep i) g hgm hgi
      intro x hx
      apply hgs x
      simp only [U, mem_iUnion, not_exists]
      exact hx) hf hfi (fun x hx ↦ by
        apply hfs x
        intro e he hxe
        obtain ⟨j, y, hy, hxy⟩ := hcover x ⟨e, he, hxe⟩
        apply hx (j, c j y) (Finset.mem_univ _)
        change x ∈ ⋃ z ∈ S (j, c j y), ball z (R j)
        exact mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hy, rfl⟩, hxy⟩⟩)
  have hsum : (∑ i : Fin N × Fin (K + 1), C * ENNReal.ofReal ((R i.1) ^ α)) ≤
      ((N * (K + 1) : ℕ) : ℝ≥0∞) * (C * ENNReal.ofReal (Rmax ^ α)) := by
    calc
      _ ≤ ∑ _i : Fin N × Fin (K + 1), C * ENNReal.ofReal (Rmax ^ α) := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul le_rfl _ zero_le zero_le
        apply ENNReal.ofReal_le_ofReal
        exact Real.rpow_le_rpow (le_trans zero_le_one (hRi i.1)) (hR i.1) hα
      _ = _ := by simp [Fintype.card_prod, nsmul_eq_mul]
  have hcountE : ((N * (K + 1) : ℕ) : ℝ≥0∞) ≤
      ENNReal.ofReal (3 * N * (M : ℝ) ^ (1 / (N : ℝ))) := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hcount
  exact H.trans (mul_le_mul (hsum.trans (mul_le_mul hcountE le_rfl zero_le zero_le)) le_rfl zero_le zero_le)
end OAI.Analysis.Fourier.Restriction
end

section
open _root_.MeasureTheory
open scoped ENNReal
namespace OAI.Analysis.Fourier.Restriction
theorem sparse_cover_growth_bound {M α : ℝ} (hM : 1 ≤ M) (hα : 0 ≤ α)
    (N k : ℕ) :
    (3 * N * M ^ (1 / (N : ℝ))) * (5 * (4 * (M + 1)) ^ k) ^ α ≤
      (3 * N * (5 * (8 : ℝ) ^ k) ^ α) * M ^ (1 / (N : ℝ) + k * α) := by
  have hM0 : 0 < M := by linarith
  have hbase : 4 * (M + 1) ≤ 8 * M := by linarith
  calc
    _ ≤ (3 * N * M ^ (1 / (N : ℝ))) * (5 * (8 * M) ^ k) ^ α := by
      gcongr
    _ = (3 * N * M ^ (1 / (N : ℝ))) *
        ((5 * (8 : ℝ) ^ k) ^ α * M ^ ((k : ℝ) * α)) := by
      rw [mul_pow, ← mul_assoc, Real.mul_rpow (by positivity) (pow_nonneg hM0.le k),
        ← Real.rpow_natCast_mul hM0.le]
    _ = _ := by
      rw [Real.rpow_add hM0]
      ring
theorem exists_sparse_cover_loss {ε : ℝ} (hε : 0 < ε) (D : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∃ α : ℝ, 0 < α ∧
      1 / (N : ℝ) + (((3 * D + 1) ^ N : ℕ) : ℝ) * α < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  have hN0 : 0 < (N : ℝ) := (div_pos (by norm_num) hε).trans hN
  have hNnat : 0 < N := by exact_mod_cast hN0
  have hhalf : 1 / (N : ℝ) < ε / 2 := by
    apply (div_lt_iff₀ hN0).mpr
    have H := (div_lt_iff₀ hε).mp hN
    nlinarith
  let k : ℝ := (((3 * D + 1) ^ N : ℕ) : ℝ)
  have hk : 0 < k := by
    dsimp [k]
    exact_mod_cast pow_pos (by omega : 0 < 3 * D + 1) N
  refine ⟨N, hNnat, ε / (4 * k), div_pos hε (by positivity), ?_⟩
  change 1 / (N : ℝ) + k * (ε / (4 * k)) < ε
  have he : k * (ε / (4 * k)) = ε / 4 := by field_simp
  rw [he]
  linarith
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal
namespace OAI.Analysis.Fourier.Restriction
theorem unit_ball_small_loss_of_sparse {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {D : ℕ} (hD : 0 < D)
    (hSparse : ∀ α > (0 : ℝ), ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ SparseFourierBound n p α D C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ E : Finset (Space n), ∀ M : ℕ, 1 ≤ M → E.card ≤ M →
      ∀ f : Space n → ℂ, Measurable f → Integrable f →
        (∀ x, (∀ e ∈ E, x ∉ ball e 1) → f x = 0) →
          eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
            A * ENNReal.ofReal ((M : ℝ) ^ ε) * eLpNorm f p volume := by
  obtain ⟨N, hN, α, hα, hgap⟩ := exists_sparse_cover_loss hε D
  obtain ⟨C, hCt, hC⟩ := hSparse α hα
  let k : ℕ := (3 * D + 1) ^ N
  let A : ℝ := 3 * N * (5 * (8 : ℝ) ^ k) ^ α
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨C * ENNReal.ofReal A, ENNReal.mul_ne_top hCt ENNReal.ofReal_ne_top, ?_⟩
  intro E M hM hcard f hf hfi hfs
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : 0 < (M : ℝ) := by linarith
  have HG := sparse_cover_growth_bound hMR hα.le N k
  have HP : (M : ℝ) ^ (1 / (N : ℝ) + (k : ℝ) * α) ≤ (M : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hMR hgap.le
  calc
    _ ≤ ENNReal.ofReal (3 * N * (M : ℝ) ^ (1 / (N : ℝ))) *
        (C * ENNReal.ofReal ((5 * (4 * ((M : ℝ) + 1)) ^ k) ^ α)) * eLpNorm f p volume :=
      sparseFourierBound_unit_ball_cover hp hα.le hD hC E M N hM hcard hN hf hfi hfs
    _ = (C * ENNReal.ofReal ((3 * N * (M : ℝ) ^ (1 / (N : ℝ))) *
        (5 * (4 * ((M : ℝ) + 1)) ^ k) ^ α)) * eLpNorm f p volume := by
      have he : ENNReal.ofReal ((3 * N * (M : ℝ) ^ (1 / (N : ℝ))) *
          (5 * (4 * ((M : ℝ) + 1)) ^ k) ^ α) =
          ENNReal.ofReal (3 * N * (M : ℝ) ^ (1 / (N : ℝ))) *
            ENNReal.ofReal ((5 * (4 * ((M : ℝ) + 1)) ^ k) ^ α) :=
        ENNReal.ofReal_mul (by positivity)
      rw [he]
      ring
    _ ≤ (C * ENNReal.ofReal (A * (M : ℝ) ^ (1 / (N : ℝ) + (k : ℝ) * α))) *
        eLpNorm f p volume := by
      apply mul_le_mul _ le_rfl zero_le zero_le
      apply mul_le_mul le_rfl _ zero_le zero_le
      exact ENNReal.ofReal_le_ofReal HG
    _ ≤ (C * ENNReal.ofReal (A * (M : ℝ) ^ ε)) * eLpNorm f p volume := by
      apply mul_le_mul _ le_rfl zero_le zero_le
      apply mul_le_mul le_rfl _ zero_le zero_le
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left HP hA)
    _ = _ := by
      rw [ENNReal.ofReal_mul hA]
      ring
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
namespace OAI.Analysis.Fourier.Restriction
theorem bounded_phases_of_unit_ball_loss {n : ℕ} {p ε : ℝ} (hp : 0 < p)
    (_ : 0 < ε) {A : ℝ≥0∞} (hAt : A ≠ ⊤)
    (hbound : ∀ E : Finset (Space n), ∀ M : ℕ, 1 ≤ M → E.card ≤ M →
      ∀ f : Space n → ℂ, Measurable f → Integrable f →
        (∀ x, (∀ e ∈ E, x ∉ ball e 1) → f x = 0) →
          eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
            A * ENNReal.ofReal ((M : ℝ) ^ ε) * eLpNorm f (ENNReal.ofReal p) volume) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ E : Finset (Space n),
      (∀ z ∈ E, ∀ w ∈ E, z ≠ w → 1 ≤ dist z w) →
      ∀ a : Space n → ℂ, (∀ z ∈ E, ‖a z‖ ≤ 1) →
        eLpNorm (finitePhaseSum E a) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
          B * ENNReal.ofReal ((E.card : ℝ) ^ (ε + 1 / p)) := by
  let V := volume (ball (0 : Space n) (1 / 4))
  let c := ENNReal.ofReal (V.toReal / 2)
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  have hVp : 0 < V := measure_ball_pos volume _ (by norm_num)
  have hcp : 0 < c := ENNReal.ofReal_pos.mpr (by
    exact div_pos (ENNReal.toReal_pos hVp.ne' hVt) (by norm_num))
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨c⁻¹ * A * V ^ (1 / p), ?_, ?_⟩
  · apply ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hcp.ne') hAt)
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hVt
  intro E hsep a ha
  by_cases he : E.Nonempty
  · have hM : 1 ≤ E.card := he.card_pos
    have HM : 0 < (E.card : ℝ) := by exact_mod_cast he.card_pos
    have H := hbound E E.card hM le_rfl (separatedBumpSum E a)
      (measurable_separatedBumpSum E a) (integrable_separatedBumpSum E a) (by
        intro x hx
        apply separatedBumpSum_eq_zero
        intro z hz hxz
        exact hx z hz (ball_subset_ball (by norm_num) hxz))
    have HL := eLpNorm_finitePhaseSum_le_bumps E a (ENNReal.ofReal p)
    have HN := eLpNorm_separatedBumpSum_le hp E a hsep ha
    have HP : ENNReal.ofReal ((E.card : ℝ) ^ ε) *
        ((E.card : ℝ≥0∞) * V) ^ (1 / p) =
        V ^ (1 / p) * ENNReal.ofReal ((E.card : ℝ) ^ (ε + 1 / p)) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      have hcN : (E.card : ℝ≥0∞) = ENNReal.ofReal (E.card : ℝ) := by simp
      rw [hcN, ENNReal.ofReal_rpow_of_pos HM,
        Real.rpow_add HM, ENNReal.ofReal_mul (by positivity)]
      ring
    calc
      _ = c⁻¹ * (c * eLpNorm (finitePhaseSum E a) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hcp.ne' hct, one_mul]
      _ ≤ c⁻¹ * eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (separatedBumpSum E a)) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
        gcongr
        exact HL
      _ ≤ c⁻¹ * (A * ENNReal.ofReal ((E.card : ℝ) ^ ε) *
          eLpNorm (separatedBumpSum E a) (ENNReal.ofReal p) volume) := by gcongr
      _ ≤ c⁻¹ * (A * ENNReal.ofReal ((E.card : ℝ) ^ ε) *
          ((E.card : ℝ≥0∞) * V) ^ (1 / p)) := by gcongr
      _ = _ := by rw [mul_assoc A, HP]; ring
  · have he0 : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    subst E
    have hP : finitePhaseSum (∅ : Finset (Space n)) a = 0 := by
      funext x
      simp [finitePhaseSum]
    rw [hP, eLpNorm_zero]
    exact zero_le
end OAI.Analysis.Fourier.Restriction
end

section
open scoped BigOperators
namespace OAI.Analysis.Fourier.Restriction
theorem finite_card_norm_gt_le {X : Type*} (E : Finset X) (a : X → ℂ)
    {q l : ℝ} (hq : 0 < q) (hl : 0 < l)
    (hsum : (∑ z ∈ E, ‖a z‖ ^ q) ≤ 1) :
    ((E.filter (fun z ↦ l < ‖a z‖)).card : ℝ) ≤ l ^ (-q) := by
  classical
  let S := E.filter (fun z ↦ l < ‖a z‖)
  have H : (S.card : ℝ) * l ^ q ≤ 1 := by
    calc
      _ = ∑ z ∈ S, l ^ q := by simp
      _ ≤ ∑ z ∈ S, ‖a z‖ ^ q := by
        apply Finset.sum_le_sum
        intro z hz
        exact Real.rpow_le_rpow hl.le (Finset.mem_filter.mp hz).2.le hq.le
      _ ≤ ∑ z ∈ E, ‖a z‖ ^ q := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro z hz hzs
        positivity
      _ ≤ 1 := hsum
  have HH := (le_div_iff₀ (Real.rpow_pos_of_pos hl q)).mpr H
  simpa only [one_div, Real.rpow_neg hl.le] using HH
theorem finite_norm_le_one_of_sum_rpow_le_one {X : Type*} (E : Finset X) (a : X → ℂ)
    {q : ℝ} (hq : 0 < q) (hsum : (∑ z ∈ E, ‖a z‖ ^ q) ≤ 1)
    {z : X} (hz : z ∈ E) : ‖a z‖ ≤ 1 := by
  have H : ‖a z‖ ^ q ≤ 1 :=
    (Finset.single_le_sum (fun w _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hz).trans hsum
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (by norm_num) hq).mp
    (by simpa only [Real.one_rpow] using H)
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal BigOperators
namespace OAI.Analysis.Fourier.Restriction
theorem finitePhaseSum_const_mul {n : ℕ} (E : Finset (Space n))
    (a : Space n → ℂ) (c : ℂ) :
    finitePhaseSum E (fun z ↦ c * a z) = c • finitePhaseSum E a := by
  funext ξ
  simp only [finitePhaseSum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
theorem finitePhaseSum_band_filter {n : ℕ} (E : Finset (Space n))
    (a : Space n → ℂ) (l u : ℝ) :
    finitePhaseSum E (amplitudeBand a l u) =
      finitePhaseSum (E.filter (fun z ↦ l < ‖a z‖)) (amplitudeBand a l u) := by
  classical
  funext ξ
  unfold finitePhaseSum
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro z hz hzs
  have hz' : ‖a z‖ ≤ l := by
    exact le_of_not_gt (fun h ↦ hzs (Finset.mem_filter.mpr ⟨hz, h⟩))
  rw [amplitudeBand_eq_zero_of_le a l u hz', zero_mul]
theorem finitePhaseSum_band_bound {n : ℕ} (E : Finset (Space n))
    {p : ℝ≥0∞} {q s : ℝ} (hq : 0 < q) (hs : 0 ≤ s) {C : ℝ≥0∞}
    (hres : ∀ S : Finset (Space n), S ⊆ E → ∀ a : Space n → ℂ,
      (∀ z ∈ S, ‖a z‖ ≤ 1) → eLpNorm (finitePhaseSum S a) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * ENNReal.ofReal ((S.card : ℝ) ^ s))
    (a : Space n → ℂ) (hsum : (∑ z ∈ E, ‖a z‖ ^ q) ≤ 1)
    {l u : ℝ} (hl : 0 < l) (hu : 0 < u) :
    eLpNorm (finitePhaseSum E (amplitudeBand a l u)) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      C * ENNReal.ofReal (u * l ^ (-q * s)) := by
  classical
  let S := E.filter (fun z ↦ l < ‖a z‖)
  let b : Space n → ℂ := fun z ↦ (u : ℂ)⁻¹ * amplitudeBand a l u z
  have hb : ∀ z ∈ S, ‖b z‖ ≤ 1 := by
    intro z hz
    change ‖(u : ℂ)⁻¹ * amplitudeBand a l u z‖ ≤ 1
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
    calc
      _ ≤ u⁻¹ * u := mul_le_mul_of_nonneg_left (norm_amplitudeBand_le_upper a l hu.le z) (by positivity)
      _ = 1 := inv_mul_cancel₀ hu.ne'
  have H := hres S (Finset.filter_subset _ _) b hb
  have hc := finite_card_norm_gt_le E a hq hl hsum
  have hpow : (S.card : ℝ) ^ s ≤ l ^ (-q * s) := by
    calc
      _ ≤ (l ^ (-q)) ^ s := Real.rpow_le_rpow (by positivity) hc hs
      _ = _ := (Real.rpow_mul hl.le _ _).symm
  have he : amplitudeBand a l u = (fun z ↦ (u : ℂ) * b z) := by
    funext z
    dsimp [b]
    rw [← mul_assoc, mul_inv_cancel₀ (show (u : ℂ) ≠ 0 by exact_mod_cast hu.ne'), one_mul]
  rw [finitePhaseSum_band_filter, he, finitePhaseSum_const_mul, eLpNorm_const_smul]
  have hnorm : ‖(u : ℂ)‖ₑ = ENNReal.ofReal u := by
    simp only [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
  rw [hnorm]
  calc
    _ ≤ ENNReal.ofReal u * (C * ENNReal.ofReal ((S.card : ℝ) ^ s)) := by gcongr
    _ ≤ ENNReal.ofReal u * (C * ENNReal.ofReal (l ^ (-q * s))) := by gcongr
    _ = _ := by rw [ENNReal.ofReal_mul hu.le]; ring
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Filter FourierTransform
open scoped ENNReal BigOperators Topology
namespace OAI.Analysis.Fourier.Restriction
theorem dyadic_high_monotone : Monotone (fun k : ℕ ↦ (2 : ℝ) ^ k) := by
  intro i j hij
  exact pow_le_pow_right₀ (by norm_num) hij
theorem dyadic_low_antitone : Antitone (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [pow_succ]
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
theorem amplitudeBand_dyadic_decomposition {X : Type*} (f : X → ℂ) (N : ℕ) (x : X) :
    amplitudeBand f ((1 / 2 : ℝ) ^ N) ((2 : ℝ) ^ N) x =
      (∑ k ∈ Finset.range N, amplitudeBand f ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) x) +
      ∑ k ∈ Finset.range N, amplitudeBand f ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k) x := by
  rw [sum_amplitudeBand_high f _ dyadic_high_monotone,
    sum_amplitudeBand_low f _ dyadic_low_antitone,
    amplitudeBand_eq_high_sub_high f (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 2) N)]
  simp only [pow_zero]
  ring
end OAI.Analysis.Fourier.Restriction
end

section
open _root_.MeasureTheory
open scoped ENNReal BigOperators
namespace OAI.Analysis.Fourier.Restriction
theorem pow_mul_rpow_band {b : ℝ} (hb : 0 < b) (k : ℕ) (t : ℝ) :
    b ^ k * (b ^ k) ^ t = (b ^ (1 + t)) ^ k := by
  calc
    _ = (b ^ k) ^ (1 + t) := by rw [Real.rpow_add (pow_pos hb k), Real.rpow_one]
    _ = _ := by
      rw [← Real.rpow_natCast_mul hb.le,
        show (k : ℝ) * (1 + t) = (1 + t) * k by ring,
        Real.rpow_mul_natCast hb.le]
theorem sum_mul_ofReal_geometric_le (A : ℝ≥0∞) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    (∑ k ∈ Finset.range N, A * ENNReal.ofReal (r ^ k)) ≤
      A * ENNReal.ofReal ((1 - r)⁻¹) := by
  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ pow_nonneg hr0 k)]
  apply mul_le_mul le_rfl _ zero_le zero_le
  apply ENNReal.ofReal_le_ofReal
  simpa only [zero_add] using OAI.Analysis.Fourier.BochnerRiesz.sum_geometric_shift_le hr0 hr1 0 N
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
namespace OAI.Analysis.Fourier.Restriction
theorem finitePhaseSum_congr_on {n : ℕ} (E : Finset (Space n))
    {a b : Space n → ℂ} (hab : ∀ z ∈ E, a z = b z) :
    finitePhaseSum E a = finitePhaseSum E b := by
  funext ξ
  exact Finset.sum_congr rfl (fun z hz ↦ by rw [hab z hz])
theorem finitePhaseSum_sum {n : ℕ} {ι : Type*} (E : Finset (Space n))
    (I : Finset ι) (a : ι → Space n → ℂ) :
    finitePhaseSum E (fun z ↦ ∑ i ∈ I, a i z) =
      fun ξ ↦ ∑ i ∈ I, finitePhaseSum E (a i) ξ := by
  funext ξ
  simp only [finitePhaseSum, Finset.sum_mul]
  exact Finset.sum_comm
theorem finitePhaseSum_low_decomposition {n : ℕ} (E : Finset (Space n))
    (a : Space n → ℂ) (ha : ∀ z ∈ E, ‖a z‖ ≤ 1) (N : ℕ) :
    finitePhaseSum E (amplitudeBand a ((1 / 2 : ℝ) ^ N) ((2 : ℝ) ^ N)) =
      fun ξ ↦ ∑ k ∈ Finset.range N,
        finitePhaseSum E (amplitudeBand a ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k)) ξ := by
  rw [← finitePhaseSum_sum]
  apply finitePhaseSum_congr_on
  intro z hz
  rw [amplitudeBand_dyadic_decomposition]
  have H : (∑ k ∈ Finset.range N, amplitudeBand a ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) z) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    exact amplitudeBand_eq_zero_of_le a _ _ ((ha z hz).trans (one_le_pow₀ (by norm_num)))
  rw [H, zero_add]
theorem finitePhaseSum_normalized_bound {n : ℕ} (E : Finset (Space n))
    {p q s : ℝ} (hp : 1 ≤ p) (hq : 0 < q) (hs : 0 ≤ s) (hqs : q * s < 1)
    {C : ℝ≥0∞}
    (hres : ∀ S : Finset (Space n), S ⊆ E → ∀ a : Space n → ℂ,
      (∀ z ∈ S, ‖a z‖ ≤ 1) →
        eLpNorm (finitePhaseSum S a) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
          C * ENNReal.ofReal ((S.card : ℝ) ^ s))
    (a : Space n → ℂ) (hsum : (∑ z ∈ E, ‖a z‖ ^ q) ≤ 1) :
    eLpNorm (finitePhaseSum E a) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      (C * ENNReal.ofReal ((1 / 2 : ℝ) ^ (-q * s))) *
        ENNReal.ofReal ((1 - (1 / 2 : ℝ) ^ (1 + -q * s))⁻¹) := by
  have hp0 : 0 < p := by linarith
  have hpE : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have ha : ∀ z ∈ E, ‖a z‖ ≤ 1 :=
    fun z hz ↦ finite_norm_le_one_of_sum_rpow_le_one E a hq hsum hz
  let ρ : ℝ := (1 / 2 : ℝ) ^ (1 + -q * s)
  have hρ : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have Hk (k : ℕ) :
      eLpNorm (finitePhaseSum E (amplitudeBand a ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k)))
        (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      (C * ENNReal.ofReal ((1 / 2 : ℝ) ^ (-q * s))) * ENNReal.ofReal (ρ ^ k) := by
    have H := finitePhaseSum_band_bound E hq hs hres a hsum
      (l := (1 / 2 : ℝ) ^ (k + 1)) (u := (1 / 2 : ℝ) ^ k) (by positivity) (by positivity)
    have he : (1 / 2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ (k + 1)) ^ (-q * s) =
        (1 / 2 : ℝ) ^ (-q * s) * ρ ^ k := by
      rw [pow_succ, Real.mul_rpow (by positivity) (by norm_num)]
      rw [show (1 / 2 : ℝ) ^ k * (((1 / 2 : ℝ) ^ k) ^ (-q * s) *
          (1 / 2 : ℝ) ^ (-q * s)) =
        (1 / 2 : ℝ) ^ (-q * s) * ((1 / 2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k) ^ (-q * s)) by ring]
      rw [pow_mul_rpow_band (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [he, ENNReal.ofReal_mul (by positivity)] at H
    simpa only [mul_assoc] using H
  have hlim : ∀ ξ, Tendsto (fun N : ℕ ↦
      finitePhaseSum E (amplitudeBand a ((1 / 2 : ℝ) ^ N) ((2 : ℝ) ^ N)) ξ)
      atTop (𝓝 (finitePhaseSum E a ξ)) := by
    intro ξ
    exact tendsto_finsetSum E (fun z hz ↦ (tendsto_amplitudeBand a z).mul tendsto_const_nhds)
  apply OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_le_of_tendsto_pointwise (OAI.Analysis.Fourier.Restriction.sphereMeasure n)
    (fun N ↦ (continuous_finitePhaseSum E _).aestronglyMeasurable)
    (continuous_finitePhaseSum E a).aestronglyMeasurable hlim hp0
  intro N
  rw [finitePhaseSum_low_decomposition E a ha N]
  have hsumNorm : eLpNorm (fun ξ ↦ ∑ k ∈ Finset.range N,
      finitePhaseSum E (amplitudeBand a ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k)) ξ)
      (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      ∑ k ∈ Finset.range N, eLpNorm
        (finitePhaseSum E (amplitudeBand a ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k)))
        (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
    have he : (fun ξ ↦ ∑ k ∈ Finset.range N,
        finitePhaseSum E (amplitudeBand a ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k)) ξ) =
        ∑ k ∈ Finset.range N,
          finitePhaseSum E (amplitudeBand a ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k)) := by
      funext ξ
      simp only [Finset.sum_apply]
    rw [he]
    exact eLpNorm_sum_le (fun k _ => (continuous_finitePhaseSum E _).aestronglyMeasurable) hpE
  exact hsumNorm.trans ((Finset.sum_le_sum (fun k _ ↦ Hk k)).trans
    (sum_mul_ofReal_geometric_le _ (by dsimp [ρ]; positivity) hρ N))
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal BigOperators
namespace OAI.Analysis.Fourier.Restriction
def phaseInterpolationConstant (q s : ℝ) (C : ℝ≥0∞) : ℝ≥0∞ :=
  (C * ENNReal.ofReal ((1 / 2 : ℝ) ^ (-q * s))) *
    ENNReal.ofReal ((1 - (1 / 2 : ℝ) ^ (1 + -q * s))⁻¹)
theorem phaseInterpolationConstant_ne_top {q s : ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    phaseInterpolationConstant q s C ≠ ⊤ := by
  unfold phaseInterpolationConstant
  finiteness
theorem finitePhaseSum_strong_bound {n : ℕ} (E : Finset (Space n))
    {p q s : ℝ} (hp : 1 ≤ p) (hq : 0 < q) (hs : 0 ≤ s) (hqs : q * s < 1)
    {C : ℝ≥0∞}
    (hres : ∀ S : Finset (Space n), S ⊆ E → ∀ a : Space n → ℂ,
      (∀ z ∈ S, ‖a z‖ ≤ 1) →
        eLpNorm (finitePhaseSum S a) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
          C * ENNReal.ofReal ((S.card : ℝ) ^ s)) (a : Space n → ℂ) :
    eLpNorm (finitePhaseSum E a) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      phaseInterpolationConstant q s C * ENNReal.ofReal ((∑ z ∈ E, ‖a z‖ ^ q) ^ (1 / q)) := by
  let S : ℝ := ∑ z ∈ E, ‖a z‖ ^ q
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun z _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  by_cases hS : S = 0
  · have ha : ∀ z ∈ E, a z = 0 := by
      intro z hz
      have H : ‖a z‖ ^ q ≤ 0 := by
        calc
          _ ≤ S := Finset.single_le_sum (fun w _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hz
          _ = 0 := hS
      have Hzero : ‖a z‖ ^ q = 0 := le_antisymm H (Real.rpow_nonneg (norm_nonneg _) _)
      have hn : ‖a z‖ = 0 := (Real.rpow_eq_zero (norm_nonneg _) hq.ne').mp Hzero
      exact norm_eq_zero.mp hn
    have hP : finitePhaseSum E a = 0 := by
      funext ξ
      apply Finset.sum_eq_zero
      intro z hz
      rw [ha z hz, zero_mul]
    rw [hP, eLpNorm_zero]
    exact zero_le
  have hSp : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hS)
  let N := S ^ (1 / q)
  have hNp : 0 < N := Real.rpow_pos_of_pos hSp _
  have hNq : N ^ q = S := by
    dsimp [N]
    rw [← Real.rpow_mul hSp.le, one_div_mul_cancel hq.ne', Real.rpow_one]
  let b : Space n → ℂ := fun z ↦ ((N⁻¹ : ℝ) : ℂ) * a z
  have hsum : (∑ z ∈ E, ‖b z‖ ^ q) ≤ 1 := by
    have he (z : Space n) : ‖b z‖ ^ q = (N ^ q)⁻¹ * ‖a z‖ ^ q := by
      dsimp [b]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNp),
        Real.mul_rpow (inv_nonneg.mpr hNp.le) (norm_nonneg _), Real.inv_rpow hNp.le]
    simp_rw [he]
    rw [← Finset.mul_sum, hNq]
    change S⁻¹ * S ≤ 1
    rw [inv_mul_cancel₀ hS]
  have H := finitePhaseSum_normalized_bound E hp hq hs hqs hres b hsum
  have he : a = (fun z ↦ (N : ℂ) * b z) := by
    funext z
    dsimp [b]
    rw [Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ (show (N : ℂ) ≠ 0 by exact_mod_cast hNp.ne'), one_mul]
  have hPeq : finitePhaseSum E a = (N : ℂ) • finitePhaseSum E b := by
    conv_lhs => rw [he]
    exact finitePhaseSum_const_mul E b (N : ℂ)
  rw [hPeq, eLpNorm_const_smul]
  have hn : ‖(N : ℂ)‖ₑ = ENNReal.ofReal N := by
    simp only [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hNp]
  rw [hn]
  calc
    _ ≤ ENNReal.ofReal N * phaseInterpolationConstant q s C := by
      gcongr
      exact H
    _ = _ := mul_comm _ _
end OAI.Analysis.Fourier.Restriction
end

section
open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
namespace OAI.Analysis.Fourier.Restriction
theorem integerVector_dist_ge_one {n : ℕ} {k l : Fin n → ℤ} (hkl : k ≠ l) :
    1 ≤ dist (OAI.Analysis.Fourier.WavePackets.integerVector k) (OAI.Analysis.Fourier.WavePackets.integerVector l) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ l i := by
    by_contra h
    push Not at h
    exact hkl (funext h)
  have hdiff : (1 : ℝ) ≤ |(k i : ℝ) - (l i : ℝ)| := by
    rcases lt_or_gt_of_ne hi with h | h
    · have H : (k i : ℝ) + 1 ≤ l i := by exact_mod_cast (show k i + 1 ≤ l i by omega)
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have H : (l i : ℝ) + 1 ≤ k i := by exact_mod_cast (show l i + 1 ≤ k i by omega)
      rw [abs_of_nonneg (by linarith)]
      linarith
  have H := PiLp.norm_apply_le (OAI.Analysis.Fourier.WavePackets.integerVector k - OAI.Analysis.Fourier.WavePackets.integerVector l) i
  change |(k i : ℝ) - (l i : ℝ)| ≤ ‖OAI.Analysis.Fourier.WavePackets.integerVector k - OAI.Analysis.Fourier.WavePackets.integerVector l‖ at H
  exact hdiff.trans (by simpa only [dist_eq_norm] using H)
theorem integerVector_image_separated {n : ℕ} (E : Finset (Fin n → ℤ)) :
    ∀ z ∈ E.image OAI.Analysis.Fourier.WavePackets.integerVector, ∀ w ∈ E.image OAI.Analysis.Fourier.WavePackets.integerVector,
      z ≠ w → 1 ≤ dist z w := by
  classical
  intro z hz w hw hzw
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hw
  exact integerVector_dist_ge_one (fun h ↦ hzw (congrArg OAI.Analysis.Fourier.WavePackets.integerVector h))
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal BigOperators RealInnerProductSpace
namespace OAI.Analysis.Fourier.Restriction
def latticePhaseSum {n : ℕ} (E : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ) : Space n → ℂ :=
  fun ξ ↦ ∑ k ∈ E, a k * Complex.exp (-Complex.I * ((inner ℝ (OAI.Analysis.Fourier.WavePackets.integerVector k) ξ : ℝ) : ℂ))
theorem finitePhaseSum_integerVector {n : ℕ} (E : Finset (Fin n → ℤ))
    (a : (Fin n → ℤ) → ℂ) :
    finitePhaseSum (E.image OAI.Analysis.Fourier.WavePackets.integerVector)
      (Function.extend OAI.Analysis.Fourier.WavePackets.integerVector a (fun _ ↦ 0)) = latticePhaseSum E a := by
  classical
  funext ξ
  unfold finitePhaseSum latticePhaseSum
  rw [Finset.sum_image]
  · simp only [OAI.Analysis.Fourier.WavePackets.integerVector_injective.extend_apply]
  · intro i hi j hj hij
    exact OAI.Analysis.Fourier.WavePackets.integerVector_injective hij
theorem latticePhaseSum_bound_of_separated {n : ℕ} {p : ℝ≥0∞} {q : ℝ} {C : ℝ≥0∞}
    (hbound : ∀ E : Finset (Space n),
      (∀ z ∈ E, ∀ w ∈ E, z ≠ w → 1 ≤ dist z w) → ∀ a : Space n → ℂ,
        eLpNorm (finitePhaseSum E a) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
          C * ENNReal.ofReal ((∑ z ∈ E, ‖a z‖ ^ q) ^ (1 / q)))
    (E : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ) :
    eLpNorm (latticePhaseSum E a) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      C * ENNReal.ofReal ((∑ k ∈ E, ‖a k‖ ^ q) ^ (1 / q)) := by
  classical
  have H := hbound (E.image OAI.Analysis.Fourier.WavePackets.integerVector) (integerVector_image_separated E)
    (Function.extend OAI.Analysis.Fourier.WavePackets.integerVector a (fun _ ↦ 0))
  rw [finitePhaseSum_integerVector] at H
  have he : (∑ z ∈ E.image OAI.Analysis.Fourier.WavePackets.integerVector,
      ‖Function.extend OAI.Analysis.Fourier.WavePackets.integerVector a (fun _ ↦ 0) z‖ ^ q) =
      ∑ k ∈ E, ‖a k‖ ^ q := by
    rw [Finset.sum_image]
    · simp only [OAI.Analysis.Fourier.WavePackets.integerVector_injective.extend_apply]
    · intro i hi j hj hij
      exact OAI.Analysis.Fourier.WavePackets.integerVector_injective hij
  rwa [he] at H
end OAI.Analysis.Fourier.Restriction
end

section
open _root_.MeasureTheory
open scoped ENNReal BigOperators
namespace OAI.Analysis.Fourier.Restriction
theorem sparse_bound_implies_lattice_bound {n : ℕ} {p q : ℝ}
    (hq : 1 ≤ q) (hqp : q < p) {D : ℕ} (hD : 0 < D)
    (hSparse : ∀ α > (0 : ℝ), ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      SparseFourierBound n (ENNReal.ofReal p) α D C) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ E : Finset (Fin n → ℤ), ∀ a : (Fin n → ℤ) → ℂ,
      eLpNorm (latticePhaseSum E a) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * ENNReal.ofReal ((∑ k ∈ E, ‖a k‖ ^ q) ^ (1 / q)) := by
  have hq0 : 0 < q := by linarith
  have hp : 1 ≤ p := hq.trans hqp.le
  have hp0 : 0 < p := hq0.trans hqp
  have hgap : 0 < 1 / q - 1 / p := sub_pos.mpr (one_div_lt_one_div_of_lt hq0 hqp)
  let ε : ℝ := (1 / q - 1 / p) / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hs : 0 ≤ ε + 1 / p := by positivity
  have hqs : q * (ε + 1 / p) < 1 := by
    have H : ε + 1 / p < 1 / q := by dsimp [ε]; linarith
    have H' := mul_lt_mul_of_pos_left H hq0
    simpa only [mul_one_div_cancel hq0.ne'] using H'
  have hpE : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  obtain ⟨A, hAt, hA⟩ := unit_ball_small_loss_of_sparse hpE hD hSparse hε
  obtain ⟨B, hBt, hB⟩ := bounded_phases_of_unit_ball_loss hp0 hε hAt hA
  refine ⟨phaseInterpolationConstant q (ε + 1 / p) B,
    phaseInterpolationConstant_ne_top hBt, ?_⟩
  apply latticePhaseSum_bound_of_separated
  intro E hsep a
  apply finitePhaseSum_strong_bound E hp hq0 hs hqs _ a
  intro S hSE b hb
  exact hB S (fun z hz w hw hzw ↦ hsep z (hSE hz) w (hSE hw) hzw) b hb
end OAI.Analysis.Fourier.Restriction
end

section
open _root_.MeasureTheory
open scoped ENNReal BigOperators
namespace OAI.Analysis.Fourier.Restriction
theorem lattice_bound_lower_output {n : ℕ} {p q : ℝ}
    (hq : 0 < q) (hqp : q ≤ p) {C : ℝ≥0∞}
    (hbound : ∀ E : Finset (Fin n → ℤ), ∀ a : (Fin n → ℤ) → ℂ,
      eLpNorm (latticePhaseSum E a) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * ENNReal.ofReal ((∑ k ∈ E, ‖a k‖ ^ q) ^ (1 / q)))
    (E : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ) :
    eLpNorm (latticePhaseSum E a) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      (C * (OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ) ^ (1 / q - 1 / p)) *
        ENNReal.ofReal ((∑ k ∈ E, ‖a k‖ ^ q) ^ (1 / q)) := by
  have hp : 0 < p := hq.trans_le hqp
  have hm : AEStronglyMeasurable (latticePhaseSum E a) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
    rw [← finitePhaseSum_integerVector]
    exact (continuous_finitePhaseSum _ _).aestronglyMeasurable
  have H := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal hqp) hm
  have H' : eLpNorm (latticePhaseSum E a) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      eLpNorm (latticePhaseSum E a) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) *
        (OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ) ^ (1 / q - 1 / p) := by
    simpa only [ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal hp.le] using H
  calc
    _ ≤ _ := H'
    _ ≤ (C * ENNReal.ofReal ((∑ k ∈ E, ‖a k‖ ^ q) ^ (1 / q))) *
        (OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ) ^ (1 / q - 1 / p) := by gcongr; exact hbound E a
    _ = _ := by ring
end OAI.Analysis.Fourier.Restriction
end

section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal
noncomputable local instance periodicKernelCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance periodicKernelCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance periodicKernelCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem lintegral_torus_eq_unitCell {n : ℕ} (f : UnitAddTorus (Fin n) → ℝ≥0∞) :
    (∫⁻ x, f x) = ∫⁻ x in unitCell n, f (torusProjection x) := by
  rw [UnitAddTorus.lintegral_preimage f (fun _ => 0)]
  have hbox : (volume : Measure (Fin n → ℝ)).restrict
      {x | ∀ i, x i ∈ Set.Ioc 0 (0 + 1)} =
      volume.restrict {x | ∀ i, x i ∈ Set.Ico 0 1} := by
    have hset (s : Set ℝ) : {x : Fin n → ℝ | ∀ i, x i ∈ s} = Set.univ.pi (fun _ => s) := by
      ext x
      simp
    rw [hset, hset]
    change (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict
        (Set.univ.pi fun _ => Set.Ioc 0 (0 + 1)) =
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict
        (Set.univ.pi fun _ => Set.Ico 0 1)
    simp_rw [Measure.restrict_pi_pi, zero_add, ← restrict_Ico_eq_restrict_Ioc]
  rw [hbox]
  have hpres := (PiLp.volume_preserving_ofLp (Fin n)).setLIntegral_comp_preimage_emb
    (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).measurableEmbedding
    (fun x => f (fun i => (x i : UnitAddCircle))) {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ico 0 1}
  convert hpres.symm using 1
  have hcell : unitCell n = WithLp.ofLp ⁻¹'
      {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ico 0 1} := by
    ext x
    simp [unitCell, ZSpan.fundamentalDomain]
  rw [hcell]
  rfl
end OAI.Analysis.Fourier.WavePackets
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal
namespace OAI.Analysis.Fourier.Restriction
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem volume_unitCell (n : ℕ) : volume (OAI.Analysis.Fourier.WavePackets.unitCell n) = 1 := by
  have H := OAI.Analysis.Fourier.WavePackets.lintegral_torus_eq_unitCell (n := n) (fun _ ↦ (1 : ℝ≥0∞))
  simpa only [lintegral_one, Measure.restrict_apply_univ, measure_univ] using H.symm
instance unitCell_isProbabilityMeasure (n : ℕ) :
    IsProbabilityMeasure ((volume : Measure (Space n)).restrict (OAI.Analysis.Fourier.WavePackets.unitCell n)) := by
  constructor
  rw [Measure.restrict_apply_univ, volume_unitCell]
end OAI.Analysis.Fourier.Restriction
end

section
open _root_.MeasureTheory Set
open scoped ENNReal
namespace OAI.Analysis.Fourier.Restriction
theorem eLpNorm_average_rpow_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {F : X × Y → ℂ} (hF : Measurable F) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∫ y, F (x, y) ∂ν) (ENNReal.ofReal p) μ ^ p ≤
      ∫⁻ y, eLpNorm (fun x ↦ F (x, y)) (ENNReal.ofReal p) μ ^ p ∂ν := by
  have hp0 : 0 < p := by linarith
  have hm : AEStronglyMeasurable (fun x ↦ ∫ y, F (x, y) ∂ν) μ :=
    hF.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  rw [OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hp0 hm]
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, ‖F (x, y)‖ₑ ^ p ∂ν ∂μ := by
      apply lintegral_mono
      intro x
      have hx : Measurable (fun y ↦ F (x, y)) :=
        hF.comp (measurable_const.prodMk measurable_id)
      have H := OAI.Analysis.Fourier.WavePackets.lintegral_rpow_le_mass_mul
        (ν := ν) hx.enorm hp
      have HH := ENNReal.rpow_le_rpow
        (enorm_integral_le_lintegral_enorm (μ := ν) (fun y ↦ F (x, y))) hp0.le
      simpa only [measure_univ, ENNReal.one_rpow, one_mul] using HH.trans H
    _ = ∫⁻ y, ∫⁻ x, ‖F (x, y)‖ₑ ^ p ∂μ ∂ν :=
      lintegral_lintegral_swap (hF.enorm.pow_const p).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro y
      exact (OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hp0
        (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).symm
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal BigOperators RealInnerProductSpace
namespace OAI.Analysis.Fourier.Restriction
def latticeAverage {n : ℕ} (E : Finset (Fin n → ℤ)) (f : Space n → ℂ) (ξ : Space n) : ℂ :=
  ∫ y in OAI.Analysis.Fourier.WavePackets.unitCell n, Complex.exp (-Complex.I * ((inner ℝ y ξ : ℝ) : ℂ)) *
    latticePhaseSum E (fun k ↦ f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)) ξ
theorem measurable_latticeAverage_integrand {n : ℕ} (E : Finset (Fin n → ℤ))
    {f : Space n → ℂ} (hf : Measurable f) :
    Measurable (fun z : Space n × Space n ↦
      Complex.exp (-Complex.I * ((inner ℝ z.2 z.1 : ℝ) : ℂ)) *
        latticePhaseSum E (fun k ↦ f (OAI.Analysis.Fourier.WavePackets.integerVector k + z.2)) z.1) := by
  unfold latticePhaseSum
  fun_prop
theorem measurable_latticeAverage {n : ℕ} (E : Finset (Fin n → ℤ))
    {f : Space n → ℂ} (hf : Measurable f) : Measurable (latticeAverage E f) :=
  (measurable_latticeAverage_integrand E hf).stronglyMeasurable.integral_prod_right'.measurable
theorem eLpNorm_latticeAverage_le {n : ℕ} {q : ℝ} (hq : 1 ≤ q) {C : ℝ≥0∞}
    (hbound : ∀ E : Finset (Fin n → ℤ), ∀ a : (Fin n → ℤ) → ℂ,
      eLpNorm (latticePhaseSum E a) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * ENNReal.ofReal ((∑ k ∈ E, ‖a k‖ ^ q) ^ (1 / q)))
    (E : Finset (Fin n → ℤ)) {f : Space n → ℂ} (hf : Measurable f) :
    eLpNorm (latticeAverage E f) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      C * eLpNorm f (ENNReal.ofReal q) volume := by
  have hq0 : 0 < q := by linarith
  let F : Space n × Space n → ℂ := fun z ↦
    Complex.exp (-Complex.I * ((inner ℝ z.2 z.1 : ℝ) : ℂ)) *
      latticePhaseSum E (fun k ↦ f (OAI.Analysis.Fourier.WavePackets.integerVector k + z.2)) z.1
  have hFm : Measurable F := measurable_latticeAverage_integrand E hf
  have Havg := eLpNorm_average_rpow_le (OAI.Analysis.Fourier.Restriction.sphereMeasure n)
    (volume.restrict (OAI.Analysis.Fourier.WavePackets.unitCell n)) hFm hq
  have Hslice (y : Space n) :
      eLpNorm (fun ξ ↦ F (ξ, y)) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ^ q ≤
      C ^ q * ∑ k ∈ E, ‖f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)‖ₑ ^ q := by
    have he : eLpNorm (fun ξ ↦ F (ξ, y)) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) =
        eLpNorm (latticePhaseSum E (fun k ↦ f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)))
          (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
      apply eLpNorm_congr_norm_ae
      filter_upwards [] with ξ
      simp [F, Complex.norm_exp]
    rw [he]
    have H := ENNReal.rpow_le_rpow (hbound E (fun k ↦ f (OAI.Analysis.Fourier.WavePackets.integerVector k + y))) hq0.le
    have hs0 : 0 ≤ ∑ k ∈ E, ‖f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)‖ ^ q := by positivity
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le,
      ← Real.rpow_mul hs0, one_div_mul_cancel hq0.ne', Real.rpow_one] at H
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at H
    have heq (z : ℂ) : ENNReal.ofReal (‖z‖ ^ q) = ‖z‖ₑ ^ q := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg z) hq0.le, ofReal_norm]
    simpa only [heq] using H
  have Hmass : (∫⁻ y in OAI.Analysis.Fourier.WavePackets.unitCell n,
      ∑ k ∈ E, ‖f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)‖ₑ ^ q) ≤ ∫⁻ x, ‖f x‖ₑ ^ q := by
    rw [MeasureTheory.lintegral_finsetSum _ (fun k _ ↦ by fun_prop)]
    rw [OAI.Analysis.Fourier.WavePackets.lintegral_eq_tsum_unitCell (fun x ↦ ‖f x‖ₑ ^ q)]
    exact ENNReal.sum_le_tsum E
  have Hpow : eLpNorm (latticeAverage E f) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ^ q ≤
      C ^ q * eLpNorm f (ENNReal.ofReal q) volume ^ q := by
    rw [OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hq0 hf.aestronglyMeasurable]
    calc
      _ ≤ ∫⁻ y in OAI.Analysis.Fourier.WavePackets.unitCell n,
          eLpNorm (fun ξ ↦ F (ξ, y)) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ^ q := Havg
      _ ≤ ∫⁻ y in OAI.Analysis.Fourier.WavePackets.unitCell n, C ^ q *
          ∑ k ∈ E, ‖f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)‖ₑ ^ q := lintegral_mono Hslice
      _ = C ^ q * ∫⁻ y in OAI.Analysis.Fourier.WavePackets.unitCell n,
          ∑ k ∈ E, ‖f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)‖ₑ ^ q := by
        apply lintegral_const_mul''
        fun_prop
      _ ≤ _ := mul_le_mul le_rfl Hmass zero_le zero_le
  have H := ENNReal.rpow_le_rpow Hpow (one_div_nonneg.mpr hq0.le)
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq0.le),
    ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one] using H
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Filter
open scoped ENNReal BigOperators Topology
namespace OAI.Analysis.Fourier.Restriction
theorem summable_unitCell_integrals {n : ℕ} {f : Space n → ℂ} (hf : Integrable f) :
    Summable (fun k : Fin n → ℤ ↦ ∫ y in OAI.Analysis.Fourier.WavePackets.unitCell n,
      f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)) := by
  have H : (∑' k : Fin n → ℤ, ‖∫ y in OAI.Analysis.Fourier.WavePackets.unitCell n,
      f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)‖ₑ) ≤ ∫⁻ x, ‖f x‖ₑ := by
    calc
      _ ≤ ∑' k : Fin n → ℤ, ∫⁻ y in OAI.Analysis.Fourier.WavePackets.unitCell n,
          ‖f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)‖ₑ := by
        exact ENNReal.tsum_le_tsum (fun k ↦ enorm_integral_le_lintegral_enorm _)
      _ = _ := (OAI.Analysis.Fourier.WavePackets.lintegral_eq_tsum_unitCell (fun x ↦ ‖f x‖ₑ)).symm
  exact (tsum_enorm_ne_top_iff_summable_norm.mp
    (ne_of_lt (H.trans_lt hf.hasFiniteIntegral))).of_norm
theorem hasSum_unitCell_integrals {n : ℕ} {f : Space n → ℂ} (hf : Integrable f) :
    HasSum (fun k : Fin n → ℤ ↦ ∫ y in OAI.Analysis.Fourier.WavePackets.unitCell n,
      f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)) (∫ x, f x) := by
  rw [OAI.Analysis.Fourier.WavePackets.integral_eq_tsum_unitCell hf]
  exact (summable_unitCell_integrals hf).hasSum
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open Filter
open scoped BigOperators Topology
namespace OAI.Analysis.Fourier.Restriction
def latticeBox (n N : ℕ) : Finset (Fin n → ℤ) :=
  Finset.Icc (fun _ ↦ -(N : ℤ)) (fun _ ↦ (N : ℤ))
theorem latticeBox_monotone (n : ℕ) : Monotone (latticeBox n) := by
  intro M N hMN k hk
  have hMN' : (M : ℤ) ≤ N := by exact_mod_cast hMN
  simp only [latticeBox, Finset.mem_Icc] at hk ⊢
  exact ⟨fun i ↦ (neg_le_neg hMN').trans (hk.1 i), fun i ↦ (hk.2 i).trans hMN'⟩
theorem exists_mem_latticeBox {n : ℕ} (k : Fin n → ℤ) : ∃ N, k ∈ latticeBox n N := by
  classical
  let N := Finset.univ.sup (fun i : Fin n ↦ (k i).natAbs)
  have hi (i : Fin n) : |k i| ≤ (N : ℤ) := by
    have H : (k i).natAbs ≤ N := Finset.le_sup (f := fun i : Fin n ↦ (k i).natAbs) (Finset.mem_univ i)
    rw [← Int.natCast_natAbs]
    exact_mod_cast H
  refine ⟨N, ?_⟩
  simp only [latticeBox, Finset.mem_Icc]
  exact ⟨fun i ↦ (abs_le.mp (hi i)).1, fun i ↦ (abs_le.mp (hi i)).2⟩
theorem tendsto_latticeBox (n : ℕ) : Tendsto (latticeBox n) atTop atTop :=
  (latticeBox_monotone n).tendsto_atTop_finset exists_mem_latticeBox
theorem tendsto_unitCell_integral_boxes {n : ℕ} {f : Space n → ℂ} (hf : MeasureTheory.Integrable f) :
    Tendsto (fun N ↦ ∑ k ∈ latticeBox n N,
      ∫ y in OAI.Analysis.Fourier.WavePackets.unitCell n, f (OAI.Analysis.Fourier.WavePackets.integerVector k + y))
      atTop (𝓝 (∫ x, f x)) :=
  (hasSum_unitCell_integrals hf).comp (tendsto_latticeBox n)
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology RealInnerProductSpace
namespace OAI.Analysis.Fourier.Restriction
theorem latticeAverage_eq_sum_cell_integrals {n : ℕ} (E : Finset (Fin n → ℤ))
    {f : Space n → ℂ} (hf : Integrable f) (ξ : Space n) :
    latticeAverage E f ξ = ∑ k ∈ E, ∫ y in OAI.Analysis.Fourier.WavePackets.unitCell n,
      Complex.exp (-Complex.I * ((inner ℝ (OAI.Analysis.Fourier.WavePackets.integerVector k + y) ξ : ℝ) : ℂ)) *
        f (OAI.Analysis.Fourier.WavePackets.integerVector k + y) := by
  unfold latticeAverage latticePhaseSum
  simp_rw [Finset.mul_sum]
  have he (k : Fin n → ℤ) (y : Space n) :
      Complex.exp (-Complex.I * ((inner ℝ y ξ : ℝ) : ℂ)) *
        (f (OAI.Analysis.Fourier.WavePackets.integerVector k + y) *
          Complex.exp (-Complex.I * ((inner ℝ (OAI.Analysis.Fourier.WavePackets.integerVector k) ξ : ℝ) : ℂ))) =
      Complex.exp (-Complex.I * ((inner ℝ (OAI.Analysis.Fourier.WavePackets.integerVector k + y) ξ : ℝ) : ℂ)) *
        f (OAI.Analysis.Fourier.WavePackets.integerVector k + y) := by
    simp only [inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]
    ring
  simp_rw [he]
  apply integral_finsetSum
  intro k hk
  exact ((measurePreserving_add_left volume (OAI.Analysis.Fourier.WavePackets.integerVector k)).integrable_comp_of_integrable
    (angularFourier_integrand_integrable hf ξ)).integrableOn
theorem tendsto_latticeAverage {n : ℕ} {f : Space n → ℂ}
    (hf : Integrable f) (ξ : Space n) :
    Tendsto (fun N ↦ latticeAverage (latticeBox n N) f ξ)
      atTop (𝓝 (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ)) := by
  have H := tendsto_unitCell_integral_boxes (angularFourier_integrand_integrable hf ξ)
  simpa only [← latticeAverage_eq_sum_cell_integrals _ hf ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier] using H
theorem restriction_of_lattice_bound_measurable {n : ℕ} {q : ℝ}
    (hq : 1 ≤ q) {C : ℝ≥0∞}
    (hbound : ∀ E : Finset (Fin n → ℤ), ∀ a : (Fin n → ℤ) → ℂ,
      eLpNorm (latticePhaseSum E a) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * ENNReal.ofReal ((∑ k ∈ E, ‖a k‖ ^ q) ^ (1 / q)))
    {f : Space n → ℂ} (hfm : Measurable f) (hfi : Integrable f) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      C * eLpNorm f (ENNReal.ofReal q) volume := by
  apply OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_le_of_tendsto_pointwise (OAI.Analysis.Fourier.Restriction.sphereMeasure n)
    (fun N ↦ (measurable_latticeAverage (latticeBox n N) hfm).aestronglyMeasurable)
    (continuous_angularFourier hfi).aestronglyMeasurable
    (tendsto_latticeAverage hfi) (by linarith)
  intro N
  exact eLpNorm_latticeAverage_le hq hbound _ hfm
theorem restriction_of_lattice_bound {n : ℕ} {q : ℝ}
    (hq : 1 ≤ q) {C : ℝ≥0∞}
    (hbound : ∀ E : Finset (Fin n → ℤ), ∀ a : (Fin n → ℤ) → ℂ,
      eLpNorm (latticePhaseSum E a) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * ENNReal.ofReal ((∑ k ∈ E, ‖a k‖ ^ q) ^ (1 / q)))
    {f : Space n → ℂ} (hfi : Integrable f) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      C * eLpNorm f (ENNReal.ofReal q) volume := by
  let g := hfi.aestronglyMeasurable.mk f
  have heq : f =ᵐ[volume] g := hfi.aestronglyMeasurable.ae_eq_mk
  have H := restriction_of_lattice_bound_measurable hq hbound
    hfi.aestronglyMeasurable.measurable_mk (hfi.congr heq)
  have hF : OAI.Analysis.Fourier.LocalSmoothing.angularFourier f = OAI.Analysis.Fourier.LocalSmoothing.angularFourier g := funext (angularFourier_congr_ae heq)
  rwa [← hF, ← eLpNorm_congr_ae heq] at H
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal
namespace OAI.Analysis.Fourier.Restriction
theorem sparse_bound_implies_restriction {n : ℕ} {p q : ℝ}
    (hq : 1 ≤ q) (hqp : q < p) {D : ℕ} (hD : 0 < D)
    (hSparse : ∀ α > (0 : ℝ), ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      SparseFourierBound n (ENNReal.ofReal p) α D C) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : Space n → ℂ, Integrable f →
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * eLpNorm f (ENNReal.ofReal q) volume := by
  have hq0 : 0 < q := by linarith
  obtain ⟨C, hCt, hC⟩ := sparse_bound_implies_lattice_bound hq hqp hD hSparse
  have hexp : 0 ≤ 1 / q - 1 / p :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hq0 hqp.le)
  refine ⟨C * (OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ) ^ (1 / q - 1 / p), ?_, ?_⟩
  · exact ENNReal.mul_ne_top hCt
      (ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top _ _))
  · intro f hf
    exact restriction_of_lattice_bound hq
      (lattice_bound_lower_output hq0 hqp.le hC) hf
end OAI.Analysis.Fourier.Restriction
end

section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal
namespace OAI.Analysis.Fourier.Restriction
theorem localSmoothing_sparseFourierBound (hls : (∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε →
    let E := EuclideanSpace ℝ (Fin n)
    let σ := (volume : Measure E).toSphere.map Subtype.val
    let q := ENNReal.ofReal (2 * (n : ℝ) / (n + 1))
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ R : ℝ, 1 ≤ R → ∀ f : E → ℂ,
      Measurable f → Integrable f → (∀ x, R < ‖x‖ → f x = 0) →
      eLpNorm (fun ξ : E => ∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * f x) q σ ≤
        C * ENNReal.ofReal (R ^ ε) * eLpNorm f q volume))
    {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      SparseFourierBound n (ENNReal.ofReal (restrictionInputExponent n)) ε (16 * n) C := by
  classical
  obtain ⟨C, hC, HC⟩ := localSmoothing_sparse_restriction_indexed hls hn hε
  refine ⟨C, hC, ?_⟩
  intro R hR T hsep f hfm hfi hfs
  let e : Fin T.card ≃ ↥T := T.equivFin.symm
  let z : Fin T.card → Space n := fun i ↦ (e i).val
  refine HC T.card R hR z ?_ f hfm hfi ?_
  · intro i j hij
    apply hsep (z i) (e i).property (z j) (e j).property
    intro heq
    exact hij (e.injective (Subtype.ext heq))
  · intro x hx
    apply hfs x
    intro y hy
    have H := hx (T.equivFin ⟨y, hy⟩)
    simpa only [z, e, Equiv.symm_apply_apply] using H
theorem localSmoothing_global_restriction (hls : (∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε →
    let E := EuclideanSpace ℝ (Fin n)
    let σ := (volume : Measure E).toSphere.map Subtype.val
    let q := ENNReal.ofReal (2 * (n : ℝ) / (n + 1))
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ R : ℝ, 1 ≤ R → ∀ f : E → ℂ,
      Measurable f → Integrable f → (∀ x, R < ‖x‖ → f x = 0) →
      eLpNorm (fun ξ : E => ∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * f x) q σ ≤
        C * ENNReal.ofReal (R ^ ε) * eLpNorm f q volume))
    {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq : 1 ≤ q) (hqc : q < restrictionInputExponent n) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : Space n → ℂ, Integrable f →
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * eLpNorm f (ENNReal.ofReal q) volume := by
  exact sparse_bound_implies_restriction hq hqc (by omega : 0 < 16 * n)
    (fun ε hε ↦ localSmoothing_sparseFourierBound hls hn hε)
end OAI.Analysis.Fourier.Restriction
end

open MeasureTheory OAI.Analysis.Fourier.Restriction
open scoped ENNReal

theorem OMA.solution : OMA.R_wpc_restriction_conjecture_R3.H3 := by
  intro h n hn q hq hqc
  exact localSmoothing_global_restriction h hn hq hqc
