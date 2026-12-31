import OMAReductions.R_Kakeya_kakeya_set_conjecture_R2_H2_R1
import Mathlib

/-! 由 OpenAI 的 openai/math (0364b3e), Apache-2.0 修改。由周期频段估计经转移和插值推出局部光滑性。 -/
/- 下列兼容引理由 Mathlib d13f23b7 中的相应引理改写。Apache-2.0。 -/
section
open Function Module Set
open scoped Manifold ContDiff
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
lemma HasCompactSupport.exists_bound_iteratedFDeriv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F}
    (hf : HasCompactSupport f) (hf' : ContDiff 𝕜 ∞ f) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i ≤ m, ∀ y, ‖_root_.iteratedFDeriv 𝕜 i f y‖ ≤ C := by
  have key i : ∃ C, ∀ y, ‖_root_.iteratedFDeriv 𝕜 i f y‖ ≤ C :=
    (hf'.continuous_iteratedFDeriv (mod_cast le_top)).bounded_above_of_compact_support
      (hf.iteratedFDeriv i)
  choose A hA using key
  refine ⟨max 0 ((Finset.range (m + 1)).sup' ⟨0, by simp⟩ A), le_max_left _ _, fun i hi y ↦ ?_⟩
  grw [hA i y, ← le_max_right]
  exact Finset.le_sup' A (by grind)


variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace 𝕜 D]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : WithTop ℕ∞} [CompleteSpace 𝕜]
theorem contDiffWithinAt_clm_apply {f : D → E →L[𝕜] F} {s : Set D} {x : D} [FiniteDimensional 𝕜 E] :
    ContDiffWithinAt 𝕜 n f s x ↔ ∀ y, ContDiffWithinAt 𝕜 n (fun x ↦ f x y) s x := by
  refine ⟨fun h y => h.clm_apply contDiffWithinAt_const, fun h => ?_⟩
  let d := finrank 𝕜 E
  have hd : d = finrank 𝕜 (Fin d → 𝕜) := (finrank_fin_fun 𝕜).symm
  let e₁ := ContinuousLinearEquiv.ofFinrankEq hd
  let e₂ := (e₁.arrowCongr (1 : F ≃L[𝕜] F)).trans (ContinuousLinearEquiv.piRing (Fin d))
  rw [← id_comp f, ← e₂.symm_comp_self]
  exact e₂.symm.contDiff.comp_contDiffWithinAt (contDiffWithinAt_pi.mpr fun i ↦ h _)

end
section
open Function Set
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ∞}
theorem exists_contDiff_support_eq_eq_one_iff {s t : Set E} (hs : IsOpen s) (ht : IsClosed t)
    (h : t ⊆ s) :
    ∃ f : E → ℝ, ContDiff ℝ n f ∧ range f ⊆ Icc 0 1 ∧ support f = s ∧ (∀ x, x ∈ t ↔ f x = 1) := by
  simpa [contMDiff_iff_contDiff] using exists_contMDiff_support_eq_eq_one_iff (I := 𝓘(ℝ, E)) (n := n) hs ht h
end
section
open Matrix
lemma Matrix.IsHermitian.star_dotProduct_mulVec_comm {n : Type*} [Fintype n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (x y : n → ℂ) :
    star (star x ⬝ᵥ A *ᵥ y) = star y ⬝ᵥ A *ᵥ x := by
  rw [← Matrix.star_dotProduct, Matrix.star_mulVec, hA.eq, ← Matrix.dotProduct_mulVec]
lemma Matrix.IsSymm.dotProduct_mulVec_comm {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) {x y : n → ℝ} :
    x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]
end
section
open MeasureTheory Filter
open scoped ENNReal
variable {α F G : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    [NormedAddCommGroup F] [NormedAddCommGroup G]
lemma integrableMoment {ε : Type*} [TopologicalSpace ε] [ENorm ε] (hp : p ≠ 0) (ht : p ≠ ⊤)
    {f : α → ε} (_h : AEStronglyMeasurable f μ) :
    eLpNorm f p μ = (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
  eLpNorm_eq_lintegral_rpow_enorm_toReal hp ht
lemma absoluteMoment {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    {f : α → ε} (_h : AEStronglyMeasurable f μ) :
    eLpNorm f 1 μ = ∫⁻ x, ‖f x‖ₑ ∂μ := eLpNorm_one_eq_lintegral_enorm
lemma topMoment {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    {f : α → ε} (_h : AEStronglyMeasurable f μ) :
    eLpNorm f ⊤ μ = eLpNormEssSup f μ := eLpNorm_exponent_top
lemma momentNormEq {f : α → F} {g : α → G}
    (_h : AEStronglyMeasurable f μ) (_k : AEStronglyMeasurable g μ)
    (he : ∀ᵐ x ∂μ, ‖f x‖ = ‖g x‖) : eLpNorm f p μ = eLpNorm g p μ :=
  eLpNorm_congr_norm_ae he
lemma boundMoment {f : α → F} {C : ℝ} (_h : AEStronglyMeasurable f μ)
    (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    eLpNorm f p μ ≤ μ Set.univ ^ p.toReal⁻¹ * ENNReal.ofReal C :=
  eLpNorm_le_of_ae_bound hb
lemma boundMomentE {f : α → F} {C : ℝ≥0∞} (_h : AEStronglyMeasurable f μ)
    (hb : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ C) :
    eLpNorm f p μ ≤ C • μ Set.univ ^ p.toReal⁻¹ :=
  eLpNorm_le_of_ae_enorm_bound hb
lemma monoMoment {f : α → F} {g : α → G} (_h : AEStronglyMeasurable f μ)
    (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) : eLpNorm f p μ ≤ eLpNorm g p μ :=
  eLpNorm_mono_ae hb
end

/- 由 OpenAI 的 openai/math (0364b3e), Apache-2.0 修改，合并依赖并适配此处的 Mathlib。 -/
section
noncomputable section
namespace KakeyaSector.Analysis.Fourier.WavePackets
open Set
open scoped ContDiff
def angularGridBump (x : ℝ) : ℝ :=
  Real.smoothTransition (x + 1) - Real.smoothTransition x
theorem contDiff_angularGridBump : ContDiff ℝ ∞ angularGridBump :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
    Real.smoothTransition.contDiff
theorem angularGridBump_eq_zero {x : ℝ} (hx : x ≤ -1 ∨ 1 ≤ x) :
    angularGridBump x = 0 := by
  rcases hx with hx | hx
  · simp only [angularGridBump,
      Real.smoothTransition.zero_of_nonpos (show x + 1 ≤ 0 by linarith),
      Real.smoothTransition.zero_of_nonpos (show x ≤ 0 by linarith), sub_self]
  · simp only [angularGridBump,
      Real.smoothTransition.one_of_one_le (show 1 ≤ x + 1 by linarith),
      Real.smoothTransition.one_of_one_le hx, sub_self]
theorem angularGridBump_ne_zero {x : ℝ} (hx : angularGridBump x ≠ 0) :
    |x| < 1 := by
  by_contra hn
  have hn := le_of_not_gt hn
  exact hx (angularGridBump_eq_zero (by
    rcases le_abs.mp hn with h | h
    · exact Or.inr h
    · exact Or.inl (by linarith)))
theorem sum_angularGridBump_range (N : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range N, angularGridBump (x - j) =
      Real.smoothTransition (x + 1) - Real.smoothTransition (x - N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, angularGridBump]
    have he : x - (↑(N + 1) : ℝ) + 1 = x - N := by push_cast; ring
    rw [he]
    ring
theorem sum_angularGridBump_fin (M : ℕ) {x : ℝ} (hx : |x| ≤ M) :
    ∑ j : Fin (2 * M + 1), angularGridBump (x - ((j : ℕ) - (M : ℝ))) = 1 := by
  have he (j : ℕ) : x - (j - (M : ℝ)) = (x + M) - j := by ring
  simp_rw [he]
  rw [← Finset.sum_range (fun j : ℕ => angularGridBump (x + M - j)),
    sum_angularGridBump_range]
  have hlo : 1 ≤ x + M + 1 := by have := (abs_le.mp hx).1; linarith
  have hhi : x + M - (↑(2 * M + 1) : ℝ) + 1 ≤ 0 := by
    have := (abs_le.mp hx).2
    push_cast
    linarith
  rw [Real.smoothTransition.one_of_one_le hlo, Real.smoothTransition.zero_of_nonpos hhi]
  norm_num
def angularGridProduct {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∏ i, angularGridBump (x i)
theorem contDiff_angularGridProduct (d : ℕ) :
    ContDiff ℝ ∞ (angularGridProduct (d := d)) := by
  apply contDiff_prod
  intro i _
  exact contDiff_angularGridBump.comp (contDiff_apply ℝ ℝ i)
theorem angularGridProduct_ne_zero {d : ℕ} {x : Fin d → ℝ}
    (hx : angularGridProduct x ≠ 0) (i : Fin d) : |x i| < 1 := by
  apply angularGridBump_ne_zero
  intro hz
  exact hx (Finset.prod_eq_zero (Finset.mem_univ i) hz)
theorem sum_angularGridProduct (d M : ℕ) {x : Fin d → ℝ}
    (hx : ∀ i, |x i| ≤ M) :
    ∑ k : Fin d → Fin (2 * M + 1),
      angularGridProduct (fun i => x i - ((k i : ℕ) - (M : ℝ))) = 1 := by
  unfold angularGridProduct
  dsimp only
  rw [← Fintype.prod_sum (fun i (j : Fin (2 * M + 1)) =>
    angularGridBump (x i - ((j : ℕ) - (M : ℝ))))]
  simp_rw [sum_angularGridBump_fin M (hx _)]
  simp
def angularGridSize (R γ : ℝ) : ℕ := ⌈R / γ⌉₊
def angularGridCenter {d : ℕ} (R γ : ℝ)
    (k : Fin d → Fin (2 * angularGridSize R γ + 1)) (i : Fin d) : ℝ :=
  γ * ((k i : ℕ) - (angularGridSize R γ : ℝ))
theorem angularGrid_card_bound (d : ℕ) {R γ : ℝ} (hR : 0 ≤ R)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    (Fintype.card (Fin d → Fin (2 * angularGridSize R γ + 1)) : ℝ) ≤
      ((2 * R + 3) / γ) ^ d := by
  have hM := (Nat.ceil_lt_add_one (div_nonneg hR hγ.le)).le
  change (angularGridSize R γ : ℝ) ≤ R / γ + 1 at hM
  have hb : (2 * angularGridSize R γ + 1 : ℝ) ≤ (2 * R + 3) / γ := by
    apply (le_div_iff₀ hγ).mpr
    have hm := (mul_le_mul_of_nonneg_right hM hγ.le)
    rw [add_mul, div_mul_cancel₀ _ hγ.ne'] at hm
    nlinarith
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one]
  exact pow_le_pow_left₀ (by positivity) hb d
theorem angularGridCenter_bound {d : ℕ} {R γ : ℝ} (hR : 0 ≤ R)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (k : Fin d → Fin (2 * angularGridSize R γ + 1)) (i : Fin d) :
    |angularGridCenter R γ k i| ≤ R + 1 := by
  have hk : (k i : ℕ) ≤ 2 * angularGridSize R γ := Nat.le_of_lt_succ (k i).isLt
  have hk' : ((k i : ℕ) : ℝ) ≤ 2 * (angularGridSize R γ : ℝ) := by exact_mod_cast hk
  have hk0 : 0 ≤ ((k i : ℕ) : ℝ) := by positivity
  have hd : |((k i : ℕ) : ℝ) - angularGridSize R γ| ≤ angularGridSize R γ :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hM := (Nat.ceil_lt_add_one (div_nonneg hR hγ.le)).le
  change (angularGridSize R γ : ℝ) ≤ R / γ + 1 at hM
  have hm := mul_le_mul_of_nonneg_left hM hγ.le
  rw [mul_add, mul_div_cancel₀ _ hγ.ne', mul_one] at hm
  dsimp [angularGridCenter]
  rw [abs_mul, abs_of_pos hγ]
  exact (mul_le_mul_of_nonneg_left hd hγ.le).trans (by linarith)
theorem sum_scaled_angularGridProduct {d : ℕ} {R γ : ℝ} (hγ : 0 < γ)
    {x : Fin d → ℝ} (hx : ∀ i, |x i| ≤ R) :
    ∑ k : Fin d → Fin (2 * angularGridSize R γ + 1),
      angularGridProduct (fun i => (x i - angularGridCenter R γ k i) / γ) = 1 := by
  have he (k : Fin d → Fin (2 * angularGridSize R γ + 1)) (i : Fin d) :
      (x i - angularGridCenter R γ k i) / γ =
        x i / γ - ((k i : ℕ) - (angularGridSize R γ : ℝ)) := by
    dsimp [angularGridCenter]
    field_simp
  simp_rw [he]
  apply sum_angularGridProduct
  intro i
  rw [abs_div, abs_of_pos hγ]
  exact (div_le_div_of_nonneg_right (hx i) hγ.le).trans (Nat.le_ceil _)
end KakeyaSector.Analysis.Fourier.WavePackets
end
end
section
noncomputable section
namespace KakeyaSector.Analysis.Calculus.Current
open _root_.MeasureTheory
open scoped ContDiff
abbrev SpatialSpace (d : ℕ) := EuclideanSpace ℝ (Option (Fin d))
end KakeyaSector.Analysis.Calculus.Current
end
end
section
noncomputable section
namespace KakeyaSector.Analysis.PDE.Concentration
open Set Filter Metric
open scoped ContDiff Topology
open KakeyaSector.Analysis.Calculus.Current
abbrev TransverseSpace (d : ℕ) := EuclideanSpace ℂ (Fin d)
def gaussianFrequencyK {d : ℕ} (η : KakeyaSector.Analysis.Calculus.Current.SpatialSpace d) : ℝ :=
  (η none + ‖η‖) / Real.sqrt 2
def transverseFrequency {d : ℕ} : KakeyaSector.Analysis.Calculus.Current.SpatialSpace d →L[ℝ] TransverseSpace d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℂ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (EuclideanSpace.proj (some i)))
def gaussianVelocity {d : ℕ} (η : KakeyaSector.Analysis.Calculus.Current.SpatialSpace d) : TransverseSpace d :=
  (gaussianFrequencyK η)⁻¹ • transverseFrequency η
theorem continuous_gaussianFrequencyK {d : ℕ} :
    Continuous (gaussianFrequencyK : KakeyaSector.Analysis.Calculus.Current.SpatialSpace d → ℝ) := by
  exact ((EuclideanSpace.proj none).continuous.add continuous_norm).div_const _
end KakeyaSector.Analysis.PDE.Concentration
end
end
section
namespace KakeyaSector.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable def oscillation {E : Type*} (φ : E → ℝ) (h : ℝ) (x : E) : ℂ :=
  Complex.exp (((φ x / h : ℝ) : ℂ) * Complex.I)
theorem continuous_oscillation {E : Type*} [TopologicalSpace E]
    {φ : E → ℝ} (hφ : Continuous φ) (h : ℝ) : Continuous (oscillation φ h) := by
  unfold oscillation
  fun_prop
theorem norm_oscillation {E : Type*} (φ : E → ℝ) (h : ℝ) (x : E) :
    ‖oscillation φ h x‖ = 1 := by
  simp [oscillation, Complex.norm_exp]
theorem hasLineDerivAt_oscillation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} {d h : ℝ} {x v : E}
    (hφ : HasLineDerivAt ℝ φ d x v) :
    HasLineDerivAt ℝ (oscillation φ h)
      ((Complex.I / (h : ℂ)) * (d : ℂ) * oscillation φ h x) x v := by
  change HasDerivAt (fun t : ℝ => oscillation φ h (x + t • v)) _ 0
  change HasDerivAt (fun t : ℝ => φ (x + t • v)) d 0 at hφ
  convert (preTransparency := .instances) ((hφ.div_const h).ofReal_comp.mul_const Complex.I).cexp using 1
  · ext t
    rfl
  · simp [oscillation, Complex.ofReal_div]
    ring
theorem oscillatory_integration_by_parts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {φ d : E → ℝ} {b b' : E → ℂ} {h : ℝ} (hh : h ≠ 0) (v : E)
    (hφ : ∀ x ∈ tsupport b, HasLineDerivAt ℝ φ (d x) x v)
    (hb : ∀ x, HasLineDerivAt ℝ b (b' x) x v)
    (hint : Integrable (fun x => oscillation φ h x * ((d x : ℂ) * b x)) μ)
    (hint' : Integrable (fun x => oscillation φ h x * b' x) μ)
    (hintb : Integrable (fun x => oscillation φ h x * b x) μ) :
    (∫ x, oscillation φ h x * ((d x : ℂ) * b x) ∂μ) =
      Complex.I * (h : ℂ) * ∫ x, oscillation φ h x * b' x ∂μ := by
  have hleft : Integrable
      (fun x => ((Complex.I / (h : ℂ)) * (d x : ℂ) * oscillation φ h x) * b x) μ := by
    convert (preTransparency := .instances) hint.const_mul (Complex.I / (h : ℂ)) using 1
    ext x
    ring
  have hi := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℂ) hleft hint' hintb
    (fun x hx => hasLineDerivAt_oscillation (hφ x hx)) (fun x _ => hb x)
  change (∫ x, oscillation φ h x * b' x ∂μ) =
    -(∫ x, ((Complex.I / (h : ℂ)) * (d x : ℂ) * oscillation φ h x) * b x ∂μ) at hi
  have hi' : (∫ x, oscillation φ h x * b' x ∂μ) =
      -(Complex.I / (h : ℂ) * ∫ x, oscillation φ h x * ((d x : ℂ) * b x) ∂μ) := by
    rw [← integral_const_mul]
    convert (preTransparency := .instances) hi using 2
    congr 1
    ext x
    ring
  rw [hi']
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  field_simp
  simp [Complex.I_sq]
theorem iterated_oscillatory_integration_by_parts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {φ d : E → ℝ} {a b : ℕ → E → ℂ} {h : ℝ} (hh : h ≠ 0) (v : E) (N : ℕ)
    (hφ : ∀ k < N, ∀ x ∈ tsupport (b k), HasLineDerivAt ℝ φ (d x) x v)
    (hb : ∀ k < N, ∀ x, HasLineDerivAt ℝ (b k) (a (k + 1) x) x v)
    (ha : ∀ k < N, ∀ x, a k x = (d x : ℂ) * b k x)
    (hinta : ∀ k ≤ N, Integrable (fun x => oscillation φ h x * a k x) μ)
    (hintb : ∀ k < N, Integrable (fun x => oscillation φ h x * b k x) μ) :
    (∫ x, oscillation φ h x * a 0 x ∂μ) =
      (Complex.I * (h : ℂ)) ^ N * ∫ x, oscillation φ h x * a N x ∂μ := by
  have step (k : ℕ) (hk : k < N) :
      (∫ x, oscillation φ h x * a k x ∂μ) =
        Complex.I * (h : ℂ) * ∫ x, oscillation φ h x * a (k + 1) x ∂μ := by
    have hi := oscillatory_integration_by_parts hh v (hφ k hk) (hb k hk)
      (by simpa only [← ha k hk] using hinta k hk.le)
      (hinta (k + 1) hk) (hintb k hk)
    simpa only [← ha k hk] using hi
  have induction_step : ∀ k, k ≤ N →
      (∫ x, oscillation φ h x * a 0 x ∂μ) =
        (Complex.I * (h : ℂ)) ^ k * ∫ x, oscillation φ h x * a k x ∂μ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [ih (Nat.le_of_succ_le hk), step k hk, pow_succ]
      ring
  exact induction_step N le_rfl
theorem norm_integral_oscillation_mul_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {φ d : E → ℝ} {a b : ℕ → E → ℂ} {h : ℝ} (hh : 0 < h) (v : E) (N : ℕ)
    (hφ : ∀ k < N, ∀ x ∈ tsupport (b k), HasLineDerivAt ℝ φ (d x) x v)
    (hb : ∀ k < N, ∀ x, HasLineDerivAt ℝ (b k) (a (k + 1) x) x v)
    (ha : ∀ k < N, ∀ x, a k x = (d x : ℂ) * b k x)
    (hinta : ∀ k ≤ N, Integrable (fun x => oscillation φ h x * a k x) μ)
    (hintb : ∀ k < N, Integrable (fun x => oscillation φ h x * b k x) μ) :
    ‖∫ x, oscillation φ h x * a 0 x ∂μ‖ ≤ h ^ N * ∫ x, ‖a N x‖ ∂μ := by
  rw [iterated_oscillatory_integration_by_parts hh.ne' v N hφ hb ha hinta hintb]
  simp only [norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hh]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hh.le _)
  simpa only [norm_mul, norm_oscillation, one_mul] using
    norm_integral_le_integral_norm (fun x => oscillation φ h x * a N x)
noncomputable def quotientAmplitude {E : Type*} (d : E → ℂ) (a : E → ℂ) : E → ℂ :=
  fun ξ => a ξ / d ξ
theorem tsupport_quotientAmplitude_subset {E : Type*} [TopologicalSpace E]
    (d a : E → ℂ) : tsupport (quotientAmplitude d a) ⊆ tsupport a := by
  unfold quotientAmplitude
  simp_rw [div_eq_mul_inv]
  exact tsupport_mul_subset_left
end KakeyaSector.Analysis.Fourier.WavePackets
end
section
namespace KakeyaSector.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped RealInnerProductSpace ContDiff
section JointAmplitudes
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable def jointAmplitudeStep (d : P × E → ℂ) (v : P → E)
    (a : P × E → ℂ) (q : P × E) : ℂ :=
  fderiv ℝ (quotientAmplitude d a) q (0, v q.1)
theorem tsupport_jointAmplitudeStep_subset (d : P × E → ℂ) (v : P → E)
    (a : P × E → ℂ) : tsupport (jointAmplitudeStep d v a) ⊆ tsupport a := by
  apply (show tsupport (jointAmplitudeStep d v a) ⊆ tsupport (quotientAmplitude d a) from ?_).trans
    (tsupport_quotientAmplitude_subset d a)
  apply closure_minimal ?_ (isClosed_tsupport _)
  intro q hq
  by_contra h
  have hz := fderiv_of_notMem_tsupport ℝ h
  exact hq (by simp [jointAmplitudeStep, hz])
theorem joint_quotient_contDiffOn {U : Set P} (hU : IsOpen U)
    {S : Set E} {a d : P × E → ℂ}
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ Set.univ))
    (hs : tsupport a ⊆ Set.univ ×ˢ S)
    (hd : ∀ q ∈ U ×ˢ S, ContDiffAt ℝ ∞ d q)
    (hd₀ : ∀ q ∈ U ×ˢ S, d q ≠ 0) :
    ContDiffOn ℝ ∞ (quotientAmplitude d a) (U ×ˢ Set.univ) := by
  intro q hq
  apply ContDiffAt.contDiffWithinAt
  by_cases hqs : q.2 ∈ S
  · have haq : ContDiffAt ℝ ∞ a q := ha.contDiffAt ((hU.prod isOpen_univ).mem_nhds hq)
    unfold quotientAmplitude
    simp_rw [div_eq_mul_inv]
    exact haq.mul ((hd q ⟨hq.1, hqs⟩).inv (hd₀ q ⟨hq.1, hqs⟩))
  · have hqz : q ∉ tsupport (quotientAmplitude d a) := by
      intro h
      exact hqs (hs (tsupport_quotientAmplitude_subset d a h)).2
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hqz)
theorem jointAmplitudeStep_contDiffOn {U : Set P} (hU : IsOpen U)
    {S : Set E} {a d : P × E → ℂ} {v : P → E}
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ Set.univ)) (hv : ContDiff ℝ ∞ v)
    (hs : tsupport a ⊆ Set.univ ×ˢ S)
    (hd : ∀ q ∈ U ×ˢ S, ContDiffAt ℝ ∞ d q)
    (hd₀ : ∀ q ∈ U ×ˢ S, d q ≠ 0) :
    ContDiffOn ℝ ∞ (jointAmplitudeStep d v a) (U ×ˢ Set.univ) := by
  have hq := joint_quotient_contDiffOn hU ha hs hd hd₀
  apply (hq.fderiv_of_isOpen (hU.prod isOpen_univ) (by simp)).clm_apply
  exact (contDiff_const.prodMk (hv.comp contDiff_fst)).contDiffOn
noncomputable def jointAmplitude (d : P × E → ℂ) (v : P → E)
    (a : P × E → ℂ) : ℕ → P × E → ℂ
  | 0 => a
  | k + 1 => jointAmplitudeStep d v (jointAmplitude d v a k)
theorem jointAmplitude_regular {U : Set P} (hU : IsOpen U)
    {S : Set E} {a d : P × E → ℂ} {v : P → E}
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ Set.univ)) (hv : ContDiff ℝ ∞ v)
    (hs : tsupport a ⊆ Set.univ ×ˢ S)
    (hd : ∀ q ∈ U ×ˢ S, ContDiffAt ℝ ∞ d q)
    (hd₀ : ∀ q ∈ U ×ˢ S, d q ≠ 0) (k : ℕ) :
    ContDiffOn ℝ ∞ (jointAmplitude d v a k) (U ×ˢ Set.univ) ∧
      tsupport (jointAmplitude d v a k) ⊆ Set.univ ×ˢ S := by
  induction k with
  | zero => exact ⟨ha, hs⟩
  | succ k ih =>
    exact ⟨jointAmplitudeStep_contDiffOn hU ih.1 hv ih.2 hd hd₀,
      (tsupport_jointAmplitudeStep_subset d v _).trans ih.2⟩
theorem contDiff_slice {U : Set P} (hU : IsOpen U) {a : P × E → ℂ}
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ Set.univ)) {p : P} (hp : p ∈ U) :
    ContDiff ℝ ∞ (fun ξ => a (p, ξ)) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  exact (ha.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩)).comp ξ
    (contDiffAt_const.prodMk contDiffAt_id)
omit [NormedSpace ℝ P] [NormedSpace ℝ E] in
theorem tsupport_slice_subset {S : Set E} (hS : IsClosed S) {a : P × E → ℂ}
    (ha : tsupport a ⊆ Set.univ ×ˢ S) (p : P) :
    tsupport (fun ξ => a (p, ξ)) ⊆ S := by
  apply closure_minimal ?_ hS
  intro ξ hξ
  exact (ha (subset_tsupport _ hξ)).2
end JointAmplitudes
theorem integral_norm_le_of_compact_support_bound
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [T2Space E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {S : Set E} (hS : IsCompact S)
    {f : E → ℂ} (hf : Function.support f ⊆ S) {C : ℝ}
    (hC : ∀ ξ ∈ S, ‖f ξ‖ ≤ C) : (∫ ξ, ‖f ξ‖ ∂μ) ≤ C * μ.real S := by
  have heq : (∫ ξ, ‖f ξ‖ ∂μ) = ∫ ξ in S, ‖f ξ‖ ∂μ := by
    rw [← integral_indicator hS.measurableSet]
    congr 1
    ext ξ
    by_cases hξ : ξ ∈ S
    · simp [hξ]
    · have hz : f ξ = 0 := by
        by_contra hn
        exact hξ (hf hn)
      simp [hξ, hz]
  rw [heq]
  have hb := norm_setIntegral_le_of_norm_le_const_ae' (μ := μ) (s := S) (f := fun ξ => ‖f ξ‖)
    hS.measure_lt_top (Filter.Eventually.of_forall fun ξ hξ => by simpa using hC ξ hξ)
  have hn : 0 ≤ ∫ ξ in S, ‖f ξ‖ ∂μ := integral_nonneg (fun ξ => norm_nonneg (f ξ))
  simpa only [Real.norm_eq_abs, abs_of_nonneg hn] using hb
section WaveParameters
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end WaveParameters
end KakeyaSector.Analysis.Fourier.WavePackets
end
section
open _root_.MeasureTheory FourierTransform
open scoped Real
noncomputable section
namespace KakeyaSector.Analysis.Fourier.Wave
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev WaveL2 (n : ℕ) := Lp (α := Space n) ℂ 2
def wavePhase {n : ℕ} (t : ℝ) (ξ : Space n) : ℂ :=
  Complex.exp (((-2 * Real.pi * t * ‖ξ‖ : ℝ) : ℂ) * Complex.I)
@[simp] theorem norm_wavePhase {n : ℕ} (t : ℝ) (ξ : Space n) :
    ‖wavePhase t ξ‖ = 1 := by
  simp [wavePhase, Complex.norm_exp]
theorem continuous_wavePhase {n : ℕ} (t : ℝ) :
    Continuous (wavePhase (n := n) t) := by
  unfold wavePhase
  fun_prop
private theorem memLp_wavePhase_mul {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    MemLp (fun ξ ↦ wavePhase t ξ * f ξ) 2 := by
  apply (Lp.memLp f).congr_norm
    ((continuous_wavePhase t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  exact Filter.Eventually.of_forall fun ξ ↦ by simp
def phaseMultiply {n : ℕ} (t : ℝ) (f : WaveL2 n) : WaveL2 n :=
  (memLp_wavePhase_mul t f).toLp _
theorem phaseMultiply_coe {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    (phaseMultiply t f : Space n → ℂ) =ᵐ[volume] fun ξ ↦ wavePhase t ξ * f ξ :=
  MemLp.coeFn_toLp _
@[simp] theorem norm_phaseMultiply {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    ‖phaseMultiply t f‖ = ‖f‖ := by
  rw [phaseMultiply, Lp.norm_toLp, Lp.norm_def]
  congr 1
  apply momentNormEq
    ((continuous_wavePhase t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Lp.aestronglyMeasurable f)
  exact Filter.Eventually.of_forall fun ξ ↦ by simp
def halfWaveL2 {n : ℕ} (t : ℝ) (f : WaveL2 n) : WaveL2 n :=
  (Lp.fourierTransformₗᵢ (Space n) ℂ).symm
    (phaseMultiply t ((Lp.fourierTransformₗᵢ (Space n) ℂ) f))
@[simp] theorem norm_halfWaveL2 {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    ‖halfWaveL2 t f‖ = ‖f‖ := by
  simp [halfWaveL2]
@[simp] theorem wavePhase_zero {n : ℕ} (ξ : Space n) : wavePhase 0 ξ = 1 := by
  simp [wavePhase]
theorem wavePhase_add {n : ℕ} (s t : ℝ) (ξ : Space n) :
    wavePhase (s + t) ξ = wavePhase s ξ * wavePhase t ξ := by
  simp only [wavePhase, mul_add, add_mul, Complex.ofReal_add, Complex.exp_add]
@[simp] theorem phaseMultiply_zero {n : ℕ} (f : WaveL2 n) :
    phaseMultiply 0 f = f := by
  apply Lp.ext
  filter_upwards [phaseMultiply_coe 0 f] with ξ hξ
  simpa using hξ
theorem phaseMultiply_add {n : ℕ} (s t : ℝ) (f : WaveL2 n) :
    phaseMultiply (s + t) f = phaseMultiply s (phaseMultiply t f) := by
  apply Lp.ext
  filter_upwards [phaseMultiply_coe (s + t) f,
    phaseMultiply_coe s (phaseMultiply t f), phaseMultiply_coe t f] with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃, wavePhase_add, mul_assoc]
theorem phaseMultiply_map_add {n : ℕ} (t : ℝ) (f g : WaveL2 n) :
    phaseMultiply t (f + g) = phaseMultiply t f + phaseMultiply t g := by
  apply Lp.ext
  filter_upwards [phaseMultiply_coe t (f + g), phaseMultiply_coe t f,
    phaseMultiply_coe t g, Lp.coeFn_add f g,
    Lp.coeFn_add (phaseMultiply t f) (phaseMultiply t g)] with ξ h h₁ h₂ h₃ h₄
  simp only [h, h₄, h₃, Pi.add_apply, h₁, h₂, mul_add]
theorem phaseMultiply_map_smul {n : ℕ} (t : ℝ) (c : ℂ) (f : WaveL2 n) :
    phaseMultiply t (c • f) = c • phaseMultiply t f := by
  apply Lp.ext
  filter_upwards [phaseMultiply_coe t (c • f), phaseMultiply_coe t f,
    Lp.coeFn_smul c f, Lp.coeFn_smul c (phaseMultiply t f)] with ξ h h₁ h₂ h₃
  simp only [h, h₃, h₂, Pi.smul_apply, h₁, smul_eq_mul]
  ring
def phaseMultiplyEquiv {n : ℕ} (t : ℝ) : WaveL2 n ≃ₗᵢ[ℂ] WaveL2 n where
  toFun := phaseMultiply t
  invFun := phaseMultiply (-t)
  left_inv f := by rw [← phaseMultiply_add]; simp
  right_inv f := by rw [← phaseMultiply_add]; simp
  map_add' := phaseMultiply_map_add t
  map_smul' := phaseMultiply_map_smul t
  norm_map' := norm_phaseMultiply t
def halfWaveEquiv {n : ℕ} (t : ℝ) : WaveL2 n ≃ₗᵢ[ℂ] WaveL2 n :=
  (Lp.fourierTransformₗᵢ (Space n) ℂ).trans
    ((phaseMultiplyEquiv t).trans (Lp.fourierTransformₗᵢ (Space n) ℂ).symm)
@[simp] theorem halfWaveEquiv_apply {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    halfWaveEquiv t f = halfWaveL2 t f := rfl
@[simp] theorem halfWaveL2_zero {n : ℕ} (f : WaveL2 n) : halfWaveL2 0 f = f := by
  simp [halfWaveL2]
end KakeyaSector.Analysis.Fourier.Wave
end
end
section
open KakeyaSector.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace KakeyaSector.Analysis.Fourier.LocalSmoothing
def criticalExponent (n : ℕ) : ℝ := 2 * n / (n - 1)
def angularInverse {n : ℕ} (g : Space n → ℂ) (x : Space n) : ℂ :=
  (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
    ∫ ξ, Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * g ξ
end KakeyaSector.Analysis.Fourier.LocalSmoothing
end
end
section
open KakeyaSector.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ContDiff
noncomputable section
namespace KakeyaSector.Analysis.Fourier.BochnerRiesz
open KakeyaSector.Analysis.Fourier.WavePackets
theorem uniform_rapid_decay_joint_amplitude
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {U K : Set P} {S : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hS : IsCompact S) {φ : P → E → ℝ} {d : P × E → ℝ} {v : P → E} {a : P × E → ℂ}
    (hφc : ∀ p ∈ U, Continuous (φ p)) (hv : ContDiff ℝ ∞ v)
    (hφ : ∀ p ∈ U, ∀ ξ ∈ S, HasLineDerivAt ℝ (φ p) (d (p, ξ)) ξ (v p))
    (hd : ∀ q ∈ U ×ˢ S, ContDiffAt ℝ ∞ (fun q => (d q : ℂ)) q)
    (hd₀ : ∀ q ∈ U ×ˢ S, d q ≠ 0)
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ Set.univ)) (hs : tsupport a ⊆ Set.univ ×ˢ S) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ h : ℝ, 0 < h →
      ‖∫ ξ, KakeyaSector.Analysis.Fourier.WavePackets.oscillation (φ p) h ξ * a (p, ξ) ∂μ‖ ≤ h ^ N * C := by
  let A := KakeyaSector.Analysis.Fourier.WavePackets.jointAmplitude (fun q => (d q : ℂ)) v a
  let B := fun k => KakeyaSector.Analysis.Fourier.WavePackets.quotientAmplitude (fun q => (d q : ℂ)) (A k)
  have hdn : ∀ q ∈ U ×ˢ S, (d q : ℂ) ≠ 0 := by
    intro q hq
    exact_mod_cast hd₀ q hq
  have hA (k : ℕ) : ContDiffOn ℝ ∞ (A k) (U ×ˢ Set.univ) ∧
      tsupport (A k) ⊆ Set.univ ×ˢ S := KakeyaSector.Analysis.Fourier.WavePackets.jointAmplitude_regular hU ha hv hs hd hdn k
  have hB (k : ℕ) : ContDiffOn ℝ ∞ (B k) (U ×ˢ Set.univ) ∧
      tsupport (B k) ⊆ Set.univ ×ˢ S :=
    ⟨KakeyaSector.Analysis.Fourier.WavePackets.joint_quotient_contDiffOn hU (hA k).1 (hA k).2 hd hdn,
      (KakeyaSector.Analysis.Fourier.WavePackets.tsupport_quotientAmplitude_subset _ _).trans (hA k).2⟩
  have hcont : ContinuousOn (A N) (K ×ˢ S) :=
    (hA N).1.continuousOn.mono (fun q hq => ⟨hKU hq.1, trivial⟩)
  obtain ⟨C, hCp, hC⟩ := ((hK.prod hS).image_of_continuousOn hcont).isBounded.exists_pos_norm_le
  refine ⟨C * μ.real S, mul_nonneg hCp.le ENNReal.toReal_nonneg, ?_⟩
  intro p hp h hh
  have hpU := hKU hp
  have hslice (k : ℕ) : tsupport (fun ξ => A k (p, ξ)) ⊆ S :=
    KakeyaSector.Analysis.Fourier.WavePackets.tsupport_slice_subset hS.isClosed (hA k).2 p
  have hbslice (k : ℕ) : tsupport (fun ξ => B k (p, ξ)) ⊆ S :=
    KakeyaSector.Analysis.Fourier.WavePackets.tsupport_slice_subset hS.isClosed (hB k).2 p
  have hdecay : ‖∫ ξ, KakeyaSector.Analysis.Fourier.WavePackets.oscillation (φ p) h ξ * a (p, ξ) ∂μ‖ ≤
      h ^ N * ∫ ξ, ‖A N (p, ξ)‖ ∂μ := by
    apply KakeyaSector.Analysis.Fourier.WavePackets.norm_integral_oscillation_mul_le (a := fun k ξ => A k (p, ξ))
      (b := fun k ξ => B k (p, ξ)) (d := fun ξ => d (p, ξ)) hh (v p) N
    · intro k _ ξ hξ
      exact hφ p hpU ξ (hbslice k hξ)
    · intro k _ ξ
      have hdiff := ((hB k).1.contDiffAt
        ((hU.prod isOpen_univ).mem_nhds (show (p, ξ) ∈ U ×ˢ Set.univ from ⟨hpU, trivial⟩))).differentiableAt (by simp)
      simpa [HasLineDerivAt, A, KakeyaSector.Analysis.Fourier.WavePackets.jointAmplitude, KakeyaSector.Analysis.Fourier.WavePackets.jointAmplitudeStep] using
        hdiff.hasFDerivAt.hasLineDerivAt (0, v p)
    · intro k _ ξ
      dsimp [B, KakeyaSector.Analysis.Fourier.WavePackets.quotientAmplitude]
      by_cases hξ : ξ ∈ S
      · field_simp [hdn (p, ξ) ⟨hpU, hξ⟩]
      · have hz : A k (p, ξ) = 0 := image_eq_zero_of_notMem_tsupport
          (fun hmem => hξ ((hA k).2 hmem).2)
        simp [hz]
    · intro k _
      have hsa : HasCompactSupport (fun ξ => A k (p, ξ)) :=
        hS.of_isClosed_subset (isClosed_tsupport _) (hslice k)
      exact ((KakeyaSector.Analysis.Fourier.WavePackets.continuous_oscillation (hφc p hpU) h).mul
        (KakeyaSector.Analysis.Fourier.WavePackets.contDiff_slice hU (hA k).1 hpU).continuous).integrable_of_hasCompactSupport hsa.mul_left
    · intro k _
      have hsb : HasCompactSupport (fun ξ => B k (p, ξ)) :=
        hS.of_isClosed_subset (isClosed_tsupport _) (hbslice k)
      exact ((KakeyaSector.Analysis.Fourier.WavePackets.continuous_oscillation (hφc p hpU) h).mul
        (KakeyaSector.Analysis.Fourier.WavePackets.contDiff_slice hU (hB k).1 hpU).continuous).integrable_of_hasCompactSupport hsb.mul_left
  apply hdecay.trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hh.le N)
  apply KakeyaSector.Analysis.Fourier.WavePackets.integral_norm_le_of_compact_support_bound hS
    (subset_trans (subset_tsupport _) (hslice N))
  intro ξ hξ
  exact hC _ ⟨(p, ξ), ⟨hp, hξ⟩, rfl⟩
theorem uniform_fourier_integral_decay
    {Q E : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {K : Set Q} {S : Set E} (hK : IsCompact K) (hS : IsCompact S)
    {a : Q × E → ℂ} (ha : ContDiff ℝ ∞ a) (hs : tsupport a ⊆ Set.univ ×ˢ S) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ∀ x : E, x ≠ 0 →
      ‖∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * a (q, ξ) ∂μ‖ ≤
        (‖x‖⁻¹) ^ N * C := by
  let U : Set (E × Q) := {p | 0 < ‖p.1‖}
  let K' : Set (E × Q) := Metric.sphere (0 : E) 1 ×ˢ K
  let a' : (E × Q) × E → ℂ := fun z ↦ a (z.1.2, z.2)
  have hU : IsOpen U := isOpen_lt continuous_const continuous_fst.norm
  have hK' : IsCompact K' := (isCompact_sphere (0 : E) 1).prod hK
  have hKU : K' ⊆ U := by
    intro p hp
    have hu : ‖p.1‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hp.1
    change 0 < ‖p.1‖
    rw [hu]
    norm_num
  have ha' : ContDiff ℝ ∞ a' := ha.comp (contDiff_fst.snd.prodMk contDiff_snd)
  have hs' : tsupport a' ⊆ Set.univ ×ˢ S := by
    intro z hz
    refine ⟨trivial, ?_⟩
    exact (hs (tsupport_comp_subset_preimage a (continuous_fst.snd.prodMk continuous_snd) hz)).2
  obtain ⟨C, hC, hb⟩ := uniform_rapid_decay_joint_amplitude (μ := μ) hU hK' hKU hS
    (φ := fun p ξ ↦ inner ℝ p.1 ξ) (d := fun z ↦ inner ℝ z.1.1 z.1.1)
    (v := fun p ↦ p.1) (a := a')
    (fun _ _ ↦ continuous_const.inner continuous_id) contDiff_fst
    (fun p _ ξ _ ↦ (innerSL ℝ p.1).hasFDerivAt.hasLineDerivAt p.1)
    (by
      intro z _
      have hdreal : ContDiff ℝ ∞ (fun z : (E × Q) × E ↦ inner ℝ z.1.1 z.1.1) :=
        ContDiff.inner (𝕜 := ℝ) contDiff_fst.fst contDiff_fst.fst
      exact (Complex.ofRealCLM.contDiff.comp hdreal).contDiffAt)
    (by
      intro z hz
      rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero _ (ne_of_gt hz.1))
    ha'.contDiffOn hs' N
  refine ⟨C, hC, ?_⟩
  intro q hq x hx
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : E := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hnorm.ne']
  have hp : (u, q) ∈ K' := ⟨by simpa only [Metric.mem_sphere, dist_zero_right] using hu, hq⟩
  have hbound := hb (u, q) hp (‖x‖⁻¹) (inv_pos.mpr hnorm)
  have heq (ξ : E) : KakeyaSector.Analysis.Fourier.WavePackets.oscillation (fun ξ ↦ inner ℝ u ξ) (‖x‖⁻¹) ξ =
      Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) := by
    have hreal : inner ℝ u ξ / ‖x‖⁻¹ = inner ℝ x ξ := by
      dsimp only [u]
      rw [real_inner_smul_left]
      field_simp
    unfold KakeyaSector.Analysis.Fourier.WavePackets.oscillation
    rw [hreal]
    congr 1
    ring
  simpa only [heq, a'] using hbound
theorem bounded_and_power_decay {a F B D : ℝ} (ha : 0 ≤ a) (_ : 0 ≤ F)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (N : ℕ) (hsmall : F ≤ B)
    (hlarge : 0 < a → F ≤ (a⁻¹) ^ N * D) :
    F ≤ (2 ^ N * (B + D)) * (1 + a) ^ (-(N : ℝ)) := by
  have htwo : 0 ≤ (2 : ℝ) ^ N := by positivity
  have hmul : F * (1 + a) ^ N ≤ 2 ^ N * (B + D) := by
    by_cases haone : a ≤ 1
    · calc
        F * (1 + a) ^ N ≤ B * 2 ^ N :=
          mul_le_mul hsmall (pow_le_pow_left₀ (by linarith) (by linarith) N) (by positivity) hB
        _ ≤ 2 ^ N * (B + D) := by nlinarith
    · have hapos : 0 < a := by linarith
      calc
        F * (1 + a) ^ N ≤ ((a⁻¹) ^ N * D) * (2 * a) ^ N :=
          mul_le_mul (hlarge hapos) (pow_le_pow_left₀ (by linarith) (by linarith) N)
            (by positivity) (by positivity)
        _ = 2 ^ N * D := by rw [mul_pow, inv_pow]; field_simp
        _ ≤ 2 ^ N * (B + D) := by nlinarith
  rw [Real.rpow_neg (by linarith : 0 ≤ 1 + a), Real.rpow_natCast, ← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos (by linarith) N)).mpr hmul
theorem uniform_fourier_integral_bound
    {Q E : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {K : Set Q} {S : Set E} (hK : IsCompact K) (hS : IsCompact S)
    {a : Q × E → ℂ} (ha : Continuous a) (hs : tsupport a ⊆ Set.univ ×ˢ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ∀ x : E,
      ‖∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * a (q, ξ) ∂μ‖ ≤ C := by
  obtain ⟨B, hB, hb⟩ := ((hK.prod hS).image ha).isBounded.exists_pos_norm_le
  refine ⟨B * μ.real S, mul_nonneg hB.le ENNReal.toReal_nonneg, ?_⟩
  intro q hq x
  calc
    _ ≤ ∫ ξ, ‖Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * a (q, ξ)‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ = ∫ ξ, ‖a (q, ξ)‖ ∂μ := by
      congr 1
      ext ξ
      simp [Complex.norm_exp]
    _ ≤ B * μ.real S := by
      apply KakeyaSector.Analysis.Fourier.WavePackets.integral_norm_le_of_compact_support_bound hS
        ((subset_tsupport _).trans (KakeyaSector.Analysis.Fourier.WavePackets.tsupport_slice_subset hS.isClosed hs q))
      intro ξ hξ
      exact hb _ ⟨(q, ξ), ⟨hq, hξ⟩, rfl⟩
theorem uniform_fourier_integral_polynomial_decay
    {Q E : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {K : Set Q} {S : Set E} (hK : IsCompact K) (hS : IsCompact S)
    {a : Q × E → ℂ} (ha : ContDiff ℝ ∞ a) (hs : tsupport a ⊆ Set.univ ×ˢ S) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ∀ x : E,
      ‖∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * a (q, ξ) ∂μ‖ ≤
        C * (1 + ‖x‖) ^ (-(N : ℝ)) := by
  obtain ⟨B, hB, hb⟩ := uniform_fourier_integral_bound (μ := μ) hK hS ha.continuous hs
  obtain ⟨D, hD, hd⟩ := uniform_fourier_integral_decay (μ := μ) hK hS ha hs N
  refine ⟨2 ^ N * (B + D), by positivity, ?_⟩
  intro q hq x
  exact bounded_and_power_decay (norm_nonneg _) (norm_nonneg _) hB hD N (hb q hq x)
    (fun hx ↦ hd q hq x (norm_pos_iff.mp hx))
theorem continuous_positive_fourier_integral
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {g : E → ℂ}
    (hg : Integrable g μ) :
    Continuous (fun x : E ↦ ∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * g ξ ∂μ) := by
  have hnorm (x ξ : E) : ‖Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * g ξ‖ = ‖g ξ‖ := by
    simp [Complex.norm_exp]
  have hi (x : E) : Integrable (fun ξ ↦ Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * g ξ) μ := by
    have hc : Continuous (fun ξ : E ↦ Complex.exp (Complex.I * (inner ℝ x ξ : ℂ))) := by fun_prop
    exact hg.mono (hc.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ ↦ (hnorm x ξ).le)
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_integral_filter_of_dominated_convergence (fun ξ ↦ ‖g ξ‖)
  · exact Filter.Eventually.of_forall fun z ↦ (hi z).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun z ↦ Filter.Eventually.of_forall fun ξ ↦ (hnorm z ξ).le
  · exact hg.norm
  · exact Filter.Eventually.of_forall fun ξ ↦ Continuous.tendsto (by fun_prop) x
theorem uniform_fourier_integral_L1
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : ℕ}
    {K : Set Q} {S : Set (Space n)} (hK : IsCompact K) (hS : IsCompact S)
    {a : Q × Space n → ℂ} (ha : ContDiff ℝ ∞ a) (hs : tsupport a ⊆ Set.univ ×ˢ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K,
      Integrable (fun x : Space n ↦ ∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * a (q, ξ)) ∧
      (∫ x : Space n, ‖∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * a (q, ξ)‖) ≤ C := by
  obtain ⟨D, hD, hb⟩ := uniform_fourier_integral_polynomial_decay (μ := (volume : Measure (Space n)))
    hK hS ha hs (n + 1)
  let w : Space n → ℝ := fun x ↦ D * (1 + ‖x‖) ^ (-((n + 1 : ℕ) : ℝ))
  have hw : Integrable w := by
    apply Integrable.const_mul
    apply integrable_one_add_norm
    simp [Space]
  refine ⟨∫ x, w x, integral_nonneg (fun x ↦ mul_nonneg hD (Real.rpow_nonneg (by positivity) _)), ?_⟩
  intro q hq
  have hslice : HasCompactSupport (fun ξ ↦ a (q, ξ)) :=
    hS.of_isClosed_subset (isClosed_tsupport _) (KakeyaSector.Analysis.Fourier.WavePackets.tsupport_slice_subset hS.isClosed hs q)
  have hqa : Integrable (fun ξ ↦ a (q, ξ)) :=
    (ha.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport hslice
  have hi : Integrable (fun x : Space n ↦ ∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * a (q, ξ)) :=
    hw.mono' (continuous_positive_fourier_integral hqa).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ hb q hq x)
  exact ⟨hi, integral_mono_ae hi.norm hw (Filter.Eventually.of_forall fun x ↦ hb q hq x)⟩
end KakeyaSector.Analysis.Fourier.BochnerRiesz
end
end
section
namespace KakeyaSector.Analysis.Fourier.WavePackets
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
theorem lintegral_weighted_rpow_le {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {k f : α → ℝ≥0∞} (hk : Measurable k) (hf : Measurable f)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, k x * f x ∂ν) ^ p ≤
      (∫⁻ x, k x ∂ν) ^ (p - 1) * ∫⁻ x, k x * f x ^ p ∂ν := by
  have hb := lintegral_rpow_le_mass_mul (ν := ν.withDensity k) hf hp
  simpa only [lintegral_withDensity_eq_lintegral_mul _ hk hf,
    lintegral_withDensity_eq_lintegral_mul _ hk (hf.pow_const p),
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Pi.mul_apply] using hb
section Convolution
variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]
  [MeasurableAdd₂ G] [MeasurableNeg G]
  {μ : Measure G} [SFinite μ] [μ.IsAddRightInvariant]
theorem lintegral_convolution_rpow_le {k f : G → ℝ≥0∞}
    (hk : Measurable k) (hf : Measurable f) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, (∫⁻ y, k y * f (x - y) ∂μ) ^ p ∂μ) ≤
      (∫⁻ y, k y ∂μ) ^ p * ∫⁻ x, f x ^ p ∂μ := by
  calc
    _ ≤ ∫⁻ x, (∫⁻ y, k y ∂μ) ^ (p - 1) *
        (∫⁻ y, k y * f (x - y) ^ p ∂μ) ∂μ := by
      apply lintegral_mono
      intro x
      exact lintegral_weighted_rpow_le hk (hf.comp (measurable_const.sub measurable_id)) hp
    _ = (∫⁻ y, k y ∂μ) ^ (p - 1) *
        (∫⁻ x, ∫⁻ y, k y * f (x - y) ^ p ∂μ ∂μ) := by
      apply lintegral_const_mul''
      fun_prop
    _ = (∫⁻ y, k y ∂μ) ^ (p - 1) *
        (∫⁻ y, ∫⁻ x, k y * f (x - y) ^ p ∂μ ∂μ) := by
      rw [lintegral_lintegral_swap (by fun_prop)]
    _ = (∫⁻ y, k y ∂μ) ^ (p - 1) *
        ((∫⁻ y, k y ∂μ) * ∫⁻ x, f x ^ p ∂μ) := by
      congr 1
      have hid (y : G) : (∫⁻ x, k y * f (x - y) ^ p ∂μ) =
          k y * ∫⁻ x, f x ^ p ∂μ := by
        have hm : AEMeasurable (fun x : G => f (x - y) ^ p) μ := by fun_prop
        rw [lintegral_const_mul'' (k y) hm,
          lintegral_sub_right_eq_self (fun x => f x ^ p) y]
      simp_rw [hid]
      exact lintegral_mul_const'' _ hk.aemeasurable
    _ = _ := by
      rw [← mul_assoc]
      congr 1
      calc
        _ = (∫⁻ y, k y ∂μ) ^ (p - 1) * (∫⁻ y, k y ∂μ) ^ (1 : ℝ) := by
          rw [ENNReal.rpow_one]
        _ = (∫⁻ y, k y ∂μ) ^ (p - 1 + 1) :=
          (ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hp) zero_le_one).symm
        _ = _ := by congr 1; ring
noncomputable def complexConvolution (k f : G → ℂ) (μ : Measure G) (x : G) : ℂ :=
  ∫ y, k y * f (x - y) ∂μ
theorem aestronglyMeasurable_complexConvolution {k f : G → ℂ}
    (hk : AEStronglyMeasurable k μ) (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (complexConvolution k f μ) μ := by
  exact (hk.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hf).integral_prod_right'
theorem complexConvolution_rpow_integral_le {k f : G → ℂ}
    (hk : Measurable k) (hf : Measurable f) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, ‖complexConvolution k f μ x‖ₑ ^ p ∂μ) ≤
      (∫⁻ y, ‖k y‖ₑ ∂μ) ^ p * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  apply le_trans ?_ (lintegral_convolution_rpow_le hk.enorm hf.enorm hp)
  apply lintegral_mono
  intro x
  apply ENNReal.rpow_le_rpow ?_ (by linarith)
  simpa only [complexConvolution, enorm_mul] using
    enorm_integral_le_lintegral_enorm (fun y => k y * f (x - y))
theorem eLpNorm_complexConvolution_le_of_measurable {k f : G → ℂ}
    (hk : Measurable k) (hf : Measurable f) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    eLpNorm (complexConvolution k f μ) p μ ≤ eLpNorm k 1 μ * eLpNorm f p μ := by
  have hp₀ : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hpr : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top).mpr hp
  have hpr₀ : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hpr
  rw [integrableMoment hp₀ hp_top
    (aestronglyMeasurable_complexConvolution hk.aestronglyMeasurable hf.aestronglyMeasurable),
    absoluteMoment hk.aestronglyMeasurable,
    integrableMoment hp₀ hp_top hf.aestronglyMeasurable]
  have hb := ENNReal.rpow_le_rpow (complexConvolution_rpow_integral_le (μ := μ) hk hf hpr)
    (show 0 ≤ 1 / p.toReal by positivity)
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (show 0 ≤ 1 / p.toReal by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hpr₀.ne', ENNReal.rpow_one] using hb
end Convolution
section WaveTail
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]
end WaveTail
end KakeyaSector.Analysis.Fourier.WavePackets
end
section
namespace KakeyaSector.Analysis.Fourier.WavePackets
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
end KakeyaSector.Analysis.Fourier.WavePackets
end
section
namespace KakeyaSector.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable local instance unitInst12_1 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance unitInst12_2 : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance unitInst12_3 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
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
theorem finite_support_lattice_sample {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hs : HasCompactSupport φ) {c : ℝ} (hc : 0 < c) :
    (Function.support (fun k : Fin n → ℤ => φ (c • integerVector k))).Finite := by
  obtain ⟨R, hR, hb⟩ := hs.isBounded.exists_pos_norm_le
  obtain ⟨N, hN⟩ := exists_nat_ge (R / c)
  apply (Set.finite_Icc (fun _ : Fin n => -(N : ℤ)) (fun _ => (N : ℤ))).subset
  intro k hk
  have hsamp : c * ‖integerVector k‖ ≤ R := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hc] using
      hb _ (subset_tsupport φ hk)
  have hnorm : ‖integerVector k‖ ≤ N := le_trans ((le_div_iff₀ hc).mpr (by nlinarith)) hN
  constructor
  · intro i
    have hi : |((k i : ℤ) : ℝ)| ≤ (N : ℝ) := by
      exact le_trans (by simpa [integerVector, Real.norm_eq_abs] using
        PiLp.norm_apply_le (integerVector k) i) hnorm
    exact_mod_cast (abs_le.mp hi).1
  · intro i
    have hi : |((k i : ℤ) : ℝ)| ≤ (N : ℝ) := by
      exact le_trans (by simpa [integerVector, Real.norm_eq_abs] using
        PiLp.norm_apply_le (integerVector k) i) hnorm
    exact_mod_cast (abs_le.mp hi).2
noncomputable def periodicFrequency {n : ℕ} (k : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  (2 * Real.pi / 100) • integerVector k
noncomputable def periodicSymbol {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (k : Fin n → ℤ) : ℂ :=
  Complex.exp (-Complex.I * ((T * ‖periodicFrequency k‖ : ℝ) : ℂ)) *
    φ (h • periodicFrequency k)
theorem finite_support_periodicSymbol {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h) (T : ℝ) :
    (Function.support (periodicSymbol φ h T)).Finite := by
  apply (finite_support_lattice_sample hs (show 0 < h * (2 * Real.pi / 100) by positivity)).subset
  intro k hk
  change periodicSymbol φ h T k ≠ 0 at hk
  change φ ((h * (2 * Real.pi / 100)) • integerVector k) ≠ 0
  contrapose! hk
  simp [periodicSymbol, periodicFrequency, smul_smul, hk]
noncomputable def periodicKernel {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (x : UnitAddTorus (Fin n)) : ℂ :=
  ((100 : ℂ) ^ n)⁻¹ *
    ∑' k : Fin n → ℤ, periodicSymbol φ h T k * UnitAddTorus.mFourier k x
noncomputable def periodicHalfWave {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (f : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) : ℂ :=
  ∑' k : Fin n → ℤ, periodicSymbol φ h T k * UnitAddTorus.mFourierCoeff f k *
    UnitAddTorus.mFourier k x
theorem summable_periodicHalfWave {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h) (T : ℝ)
    (f : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) :
    Summable (fun k : Fin n → ℤ => periodicSymbol φ h T k *
      UnitAddTorus.mFourierCoeff f k * UnitAddTorus.mFourier k x) := by
  apply summable_of_hasFiniteSupport
  apply (finite_support_periodicSymbol hs hh T).subset
  intro k hk
  contrapose! hk
  simp only [Function.mem_support, not_not] at *
  simp [hk]
theorem mFourier_sub {n : ℕ} (k : Fin n → ℤ) (x y : UnitAddTorus (Fin n)) :
    UnitAddTorus.mFourier k (x - y) =
      UnitAddTorus.mFourier k x * UnitAddTorus.mFourier (-k) y := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply, Pi.neg_apply,
    fourier_apply, sub_eq_add_neg, zsmul_add, smul_neg, AddCircle.toCircle_add,
    Circle.coe_mul, neg_smul, Finset.prod_mul_distrib]
theorem norm_mFourier_apply {n : ℕ} (k : Fin n → ℤ) (x : UnitAddTorus (Fin n)) :
    ‖UnitAddTorus.mFourier k x‖ = 1 := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply,
    Circle.norm_coe, Finset.prod_const_one]
theorem integrable_mFourier_mul {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Integrable f) (k : Fin n → ℤ) :
    Integrable (fun y => UnitAddTorus.mFourier k y * f y) := by
  exact hf.bdd_mul (UnitAddTorus.mFourier k).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => (norm_mFourier_apply k y).le)
theorem integral_mFourier_sub_mul {n : ℕ} (k : Fin n → ℤ)
    (f : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) :
    (∫ y, UnitAddTorus.mFourier k (x - y) * f y) =
      UnitAddTorus.mFourierCoeff f k * UnitAddTorus.mFourier k x := by
  simp_rw [mFourier_sub, mul_assoc]
  rw [integral_const_mul, mul_comm]
  rfl
theorem periodicHalfWave_eq_kernel_integral {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Integrable f) (x : UnitAddTorus (Fin n)) :
    periodicHalfWave φ h T f x =
      (100 : ℂ) ^ n * ∫ y, periodicKernel φ h T (x - y) * f y := by
  classical
  let S := (finite_support_periodicSymbol hs hh T).toFinset
  have hS {k : Fin n → ℤ} (hk : k ∉ S) : periodicSymbol φ h T k = 0 := by
    simpa only [S, Set.Finite.mem_toFinset, Function.mem_support, not_not] using hk
  have hkernel (z : UnitAddTorus (Fin n)) :
      (∑' k, periodicSymbol φ h T k * UnitAddTorus.mFourier k z) =
        ∑ k ∈ S, periodicSymbol φ h T k * UnitAddTorus.mFourier k z := by
    apply tsum_eq_sum
    intro k hk
    simp [hS hk]
  have hop : periodicHalfWave φ h T f x =
      ∑ k ∈ S, periodicSymbol φ h T k * UnitAddTorus.mFourierCoeff f k *
        UnitAddTorus.mFourier k x := by
    apply tsum_eq_sum
    intro k hk
    simp [hS hk]
  have hint (k : Fin n → ℤ) : Integrable (fun y =>
      (periodicSymbol φ h T k * UnitAddTorus.mFourier k (x - y)) * f y) := by
    simp_rw [mFourier_sub, mul_assoc]
    exact ((integrable_mFourier_mul hf (-k)).const_mul
      (UnitAddTorus.mFourier k x)).const_mul (periodicSymbol φ h T k)
  rw [hop]
  simp only [periodicKernel, hkernel, mul_assoc]
  rw [integral_const_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero n (by norm_num)), one_mul]
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum S (fun k _ => hint k)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [show (fun y => (periodicSymbol φ h T k * UnitAddTorus.mFourier k (x - y)) * f y) =
      (fun y => periodicSymbol φ h T k * (UnitAddTorus.mFourier k (x - y) * f y)) by
    funext y; ring, integral_const_mul, integral_mFourier_sub_mul]
end KakeyaSector.Analysis.Fourier.WavePackets
end
section
namespace KakeyaSector.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open Topology
open scoped Pointwise ENNReal RealInnerProductSpace FourierTransform
noncomputable local instance unitInst13_1 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance unitInst13_2 : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance unitInst13_3 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
def unitCell (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
def torusProjection {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : UnitAddTorus (Fin n) :=
  fun i => (x i : UnitAddCircle)
theorem continuous_torusProjection {n : ℕ} : Continuous (@torusProjection n) := by
  apply continuous_pi
  intro i
  exact continuous_quotient_mk'.comp (PiLp.continuous_apply 2 _ i)
theorem torusProjection_add_integerVector {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (k : Fin n → ℤ) : torusProjection (integerVector k + x) = torusProjection x := by
  ext i
  simp [torusProjection, integerVector]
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
theorem integral_torus_eq_unitCell {n : ℕ} (f : UnitAddTorus (Fin n) → ℂ) :
    (∫ x, f x) = ∫ x in unitCell n, f (torusProjection x) := by
  rw [UnitAddTorus.integral_preimage f (fun _ => 0)]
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
  have hpres := (PiLp.volume_preserving_ofLp (Fin n)).setIntegral_preimage_emb
    (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).measurableEmbedding
    (fun x => f (fun i => (x i : UnitAddCircle))) {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ico 0 1}
  convert (preTransparency := .instances) hpres.symm using 1
  have hcell : unitCell n = WithLp.ofLp ⁻¹'
      {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ico 0 1} := by
    ext x
    simp [unitCell, ZSpan.fundamentalDomain]
  rw [hcell]
  rfl
noncomputable def latticeFourierSample {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (k : Fin n → ℤ) : ℂ :=
  ∫ x, UnitAddTorus.mFourier (-k) (torusProjection x) * f x
theorem integrable_lattice_character_mul {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) (k : Fin n → ℤ) :
    Integrable (fun x => UnitAddTorus.mFourier k (torusProjection x) * f x) := by
  exact hf.bdd_mul ((UnitAddTorus.mFourier k).continuous.comp
    continuous_torusProjection).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (norm_mFourier_apply k (torusProjection x)).le)
theorem mFourierCoeff_periodization {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) (F : UnitAddTorus (Fin n) → ℂ)
    (hF : ∀ x, F (torusProjection x) = ∑' k : Fin n → ℤ, f (integerVector k + x))
    (m : Fin n → ℤ) : UnitAddTorus.mFourierCoeff F m = latticeFourierSample f m := by
  let g : EuclideanSpace ℝ (Fin n) → ℂ := fun x =>
    UnitAddTorus.mFourier (-m) (torusProjection x) * f x
  have hg : Integrable g := integrable_lattice_character_mul hf (-m)
  have hgshift (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
      g (integerVector k + x) = UnitAddTorus.mFourier (-m) (torusProjection x) *
        f (integerVector k + x) := by simp [g, torusProjection_add_integerVector]
  change (∫ x, UnitAddTorus.mFourier (-m) x * F x) = ∫ x, g x
  rw [integral_torus_eq_unitCell, integral_eq_tsum_unitCell hg]
  simp_rw [hF, ← tsum_mul_left, ← hgshift]
  apply integral_tsum
  · intro k
    exact (hg.aestronglyMeasurable.comp_measurePreserving
      (measurePreserving_add_left volume (integerVector k))).restrict
  · rw [← lintegral_eq_tsum_unitCell (fun x => ‖g x‖ₑ)]
    exact hg.hasFiniteIntegral.ne
theorem poisson_of_continuous_periodization {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f)
    (F : C(UnitAddTorus (Fin n), ℂ))
    (hF : ∀ x, F (torusProjection x) = ∑' k : Fin n → ℤ, f (integerVector k + x))
    (hs : Summable (latticeFourierSample f)) (x : EuclideanSpace ℝ (Fin n)) :
    (∑' k : Fin n → ℤ, f (integerVector k + x)) =
      ∑' k : Fin n → ℤ, latticeFourierSample f k *
        UnitAddTorus.mFourier k (torusProjection x) := by
  have hcoeff := mFourierCoeff_periodization hf F hF
  have heq : UnitAddTorus.mFourierCoeff F = latticeFourierSample f := funext hcoeff
  have hs' : Summable (UnitAddTorus.mFourierCoeff F) := heq ▸ hs
  rw [← hF]
  simpa only [hcoeff, smul_eq_mul] using
    (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hs' (torusProjection x)).tsum_eq.symm
theorem torusProjection_surjective {n : ℕ} : Function.Surjective (@torusProjection n) := by
  intro x
  choose y hy using fun i => Quotient.exists_rep (x i)
  refine ⟨WithLp.toLp 2 y, ?_⟩
  ext i
  exact hy i
theorem isQuotientMap_torusProjection {n : ℕ} : IsQuotientMap (@torusProjection n) := by
  apply IsOpenMap.isQuotientMap _ continuous_torusProjection torusProjection_surjective
  change IsOpenMap ((Pi.map fun _ : Fin n => ((↑) : ℝ → UnitAddCircle)) ∘ WithLp.ofLp)
  exact (IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
    (Filter.Eventually.of_forall fun _ => Quotient.mk''_surjective)).comp
      (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).isOpenMap
theorem torusProjection_fiber {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (h : torusProjection x = torusProjection y) :
    ∃ k : Fin n → ℤ, x = integerVector k + y := by
  have hi (i : Fin n) : ∃ k : ℤ, (k : ℝ) = x i - y i := by
    have hzero : ((x i - y i : ℝ) : UnitAddCircle) = 0 := by
      simpa [torusProjection] using sub_eq_zero.mpr (congrFun h i)
    simpa only [zsmul_eq_mul, mul_one] using (AddCircle.coe_eq_zero_iff 1).mp hzero
  choose k hk using hi
  refine ⟨k, ?_⟩
  ext i
  change x i = (k i : ℝ) + y i
  linarith [hk i]
theorem integerVector_add {n : ℕ} (k l : Fin n → ℤ) :
    integerVector (k + l) = integerVector k + integerVector l := by
  ext i
  simp [integerVector]
theorem lattice_sum_periodic {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    (∑' l : Fin n → ℤ, f (integerVector l + (integerVector k + x))) =
      ∑' l : Fin n → ℤ, f (integerVector l + x) := by
  simpa only [Equiv.coe_addRight, integerVector_add, add_assoc] using
    (Equiv.addRight k).tsum_eq (fun l : Fin n → ℤ => f (integerVector l + x))
theorem exists_continuous_periodization {n : ℕ} (f : C(EuclideanSpace ℝ (Fin n), ℂ))
    (hs : ∀ K : TopologicalSpace.Compacts (EuclideanSpace ℝ (Fin n)),
      Summable fun k : Fin n → ℤ =>
        ‖(f.comp (ContinuousMap.addLeft (integerVector k))).restrict K‖) :
    ∃ F : C(UnitAddTorus (Fin n), ℂ), ∀ x,
      F (torusProjection x) = ∑' k : Fin n → ℤ, f (integerVector k + x) := by
  classical
  let g : C(EuclideanSpace ℝ (Fin n), ℂ) :=
    ∑' k : Fin n → ℤ, f.comp (ContinuousMap.addLeft (integerVector k))
  have hg (x : EuclideanSpace ℝ (Fin n)) :
      g x = ∑' k : Fin n → ℤ, f (integerVector k + x) := by
    exact (ContinuousMap.tsum_apply (ContinuousMap.summable_of_locally_summable_norm hs) x).symm
  let F : UnitAddTorus (Fin n) → ℂ := fun x => g (torusProjection_surjective x).choose
  have hF (x : EuclideanSpace ℝ (Fin n)) : F (torusProjection x) = g x := by
    have hq := (torusProjection_surjective (torusProjection x)).choose_spec
    obtain ⟨k, hk⟩ := torusProjection_fiber hq
    dsimp [F]
    rw [hk, hg, lattice_sum_periodic, ← hg]
  have hc : Continuous F := isQuotientMap_torusProjection.continuous_iff.mpr (by
    have heq : F ∘ torusProjection = g := funext hF
    rw [heq]
    exact g.continuous)
  exact ⟨⟨F, hc⟩, fun x => (hF x).trans (hg x)⟩
theorem summable_integerWeight (n M : ℕ) (hM : Module.finrank ℤ (integerLattice n) < M) :
    Summable (fun k : Fin n → ℤ => ((1 + ‖integerVector k‖) ^ M)⁻¹) := by
  classical
  have hs0 : Summable (Pi.single (0 : integerLattice n) (1 : ℝ)) :=
    (hasSum_single 0 (by intro b hb; simp [hb])).summable
  have hs := hs0.add
    (ZLattice.summable_norm_pow_inv (integerLattice n) M hM)
  have hw : Summable (fun z : integerLattice n => ((1 + ‖z‖) ^ M)⁻¹) := by
    apply hs.of_nonneg_of_le (fun z => by positivity)
    intro z
    by_cases hz : z = 0
    · subst z
      simp only [norm_zero, add_zero, one_pow, inv_one, Pi.single_eq_same]
      exact le_add_of_nonneg_right (pow_nonneg (by simp) M)
    · simp only [Pi.single_eq_of_ne hz, zero_add]
      simpa only [inv_pow] using (inv_le_inv₀ (by positivity : 0 < (1 + ‖z‖) ^ M)
        (pow_pos (norm_pos_iff.mpr hz) M)).mpr
        (pow_le_pow_left₀ (norm_nonneg z) (by linarith [norm_nonneg z]) M)
  convert (preTransparency := .instances) hw.comp_injective (integerLatticeEquiv n).injective using 1
  funext k
  rfl
theorem schwartz_lattice_locally_summable {n : ℕ}
    (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ)
    (K : TopologicalSpace.Compacts (EuclideanSpace ℝ (Fin n))) :
    Summable (fun k : Fin n → ℤ =>
      ‖(f.toContinuousMap.comp (ContinuousMap.addLeft (integerVector k))).restrict K‖) := by
  classical
  let M := Module.finrank ℤ (integerLattice n) + 1
  let C := 2 ^ M * ((Finset.Iic (M, 0)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) f
  have hC : 0 ≤ C := by positivity
  have hb (x : EuclideanSpace ℝ (Fin n)) : (1 + ‖x‖) ^ M * ‖f x‖ ≤ C := by
    simpa [C] using (SchwartzMap.one_add_le_sup_seminorm_apply
      (𝕜 := ℝ) (m := (M, 0)) (k := M) (n := 0) le_rfl le_rfl f x)
  obtain ⟨R, hR, hbound⟩ := K.isCompact.isBounded.exists_pos_norm_le
  have hmajor (k : Fin n → ℤ) (x : K) :
      ‖f (integerVector k + x)‖ ≤ C * (1 + R) ^ M * ((1 + ‖integerVector k‖) ^ M)⁻¹ := by
    have hnorm : 1 + ‖integerVector k‖ ≤ (1 + R) * (1 + ‖integerVector k + x‖) := by
      have ht := norm_sub_le (integerVector k + (x : EuclideanSpace ℝ (Fin n))) x
      have hx := hbound x x.property
      simp only [add_sub_cancel_right] at ht
      nlinarith [norm_nonneg (integerVector k + (x : EuclideanSpace ℝ (Fin n)))]
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖integerVector k‖) hnorm M
    rw [mul_pow] at hp
    have hmul := mul_le_mul_of_nonneg_right hp (norm_nonneg (f (integerVector k + x)))
    have hdecay := mul_le_mul_of_nonneg_left (hb (integerVector k + x))
      (pow_nonneg (by linarith : 0 ≤ 1 + R) M)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    nlinarith
  apply ((summable_integerWeight n M (by dsimp [M]; omega)).mul_left (C * (1 + R) ^ M)).of_nonneg_of_le
    (fun _ => norm_nonneg _)
  intro k
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  exact hmajor k x
theorem mFourier_torusProjection {n : ℕ} (k : Fin n → ℤ)
    (x : EuclideanSpace ℝ (Fin n)) :
    UnitAddTorus.mFourier k (torusProjection x) =
      Complex.exp (((2 * Real.pi * ⟪x, integerVector k⟫ : ℝ) : ℂ) * Complex.I) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, torusProjection,
    fourier_coe_apply, ← Complex.exp_sum]
  congr 1
  simp only [PiLp.inner_apply, integerVector, RCLike.inner_apply,
    starRingEnd_apply, star_trivial, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  push_cast
  ring
theorem latticeFourierSample_eq_fourier {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (k : Fin n → ℤ) :
    latticeFourierSample f k = 𝓕 f (integerVector k) := by
  rw [latticeFourierSample, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with x
  rw [mFourier_torusProjection]
  have hneg : integerVector (-k) = -integerVector k := by ext i; simp [integerVector]
  simp only [hneg, inner_neg_right, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_ofNat, smul_eq_mul]
  congr 2
  ring
theorem summable_schwartz_lattice {n : ℕ}
    (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) :
    Summable (fun k : Fin n → ℤ => f (integerVector k)) := by
  have hs := ContinuousMap.summable_of_locally_summable_norm (schwartz_lattice_locally_summable f)
  have ha := ((ContinuousMap.evalCLM ℂ (0 : EuclideanSpace ℝ (Fin n))).hasSum hs.hasSum).summable
  convert (preTransparency := .instances) ha using 1
  funext k
  simp only [ContinuousMap.evalCLM_apply, ContinuousMap.comp_apply, ContinuousMap.coe_addLeft,
    add_zero]
  rfl
theorem schwartz_poisson {n : ℕ} (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∑' k : Fin n → ℤ, f (integerVector k + x)) =
      ∑' k : Fin n → ℤ, 𝓕 f (integerVector k) *
        UnitAddTorus.mFourier k (torusProjection x) := by
  obtain ⟨F, hF⟩ := exists_continuous_periodization f.toContinuousMap
    (schwartz_lattice_locally_summable f)
  have hs : Summable (latticeFourierSample (f : EuclideanSpace ℝ (Fin n) → ℂ)) := by
    convert (preTransparency := .instances) summable_schwartz_lattice (𝓕 f) using 1
    funext k
    rw [latticeFourierSample_eq_fourier, SchwartzMap.fourier_coe]
  simpa only [latticeFourierSample_eq_fourier, ← SchwartzMap.fourier_coe] using
    poisson_of_continuous_periodization f.integrable F hF hs x
end KakeyaSector.Analysis.Fourier.WavePackets
end
section
noncomputable section
namespace KakeyaSector.Analysis.PDE.Concentration
open KakeyaSector.Analysis.Calculus.Current _root_.MeasureTheory Set
open scoped ComplexConjugate
local instance unitInst493_1 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance unitInst493_2 : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance unitInst493_3 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
def torusIndexedWave {D ι : Type*} [Fintype D] [Fintype ι]
    (m : ι → D → ℤ) (a : ι → ℂ) : C(UnitAddTorus D, ℂ) :=
  ∑ i, a i • UnitAddTorus.mFourier (m i)
end KakeyaSector.Analysis.PDE.Concentration
end
end
section
noncomputable section
namespace KakeyaSector.Analysis.PDE.Concentration
open Set Metric KakeyaSector.Analysis.Calculus.Current
open scoped ContDiff
theorem exists_compact_complex_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ f : E → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
      ∀ x ∈ K, f x = 1 := by
  obtain ⟨V, hVo, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨f, hf, hfr, hfs, hfe⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hVo hK.isClosed hKV
  have he : tsupport (fun x => (f x : ℂ)) = closure V := by
    unfold tsupport
    congr 1
    ext x
    simpa only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero] using
      (iff_of_eq (congrArg (x ∈ ·) hfs))
  refine ⟨fun x => (f x : ℂ), ?_, ?_, ?_, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp hf
  · change IsCompact (tsupport (fun x => (f x : ℂ)))
    rw [he]
    exact hVc
  · exact he ▸ hVU
  · intro x hx
    dsimp only
    rw [(hfe x).mp hx]
    simp
end KakeyaSector.Analysis.PDE.Concentration
end
end
section
noncomputable section
namespace KakeyaSector.Analysis.PDE.Concentration
open Set Filter KakeyaSector.Analysis.Calculus.Current
open scoped Topology
def packetLogScale (D h : ℝ) : ℝ := D * (1 + Real.log h⁻¹)
end KakeyaSector.Analysis.PDE.Concentration
end
end
section
noncomputable section
namespace KakeyaSector.Analysis.Fourier.WavePackets
open Set _root_.MeasureTheory KakeyaSector.Analysis.PDE.Concentration
open scoped ComplexConjugate
local instance finiteFourierCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance finiteFourierCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance finiteFourierCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem mFourierCoeff_torusIndexedWave {D ι : Type*} [Fintype D] [Fintype ι]
    (m : ι → D → ℤ) (a : ι → ℂ) (k : D → ℤ) :
    UnitAddTorus.mFourierCoeff (KakeyaSector.Analysis.PDE.Concentration.torusIndexedWave m a) k =
      ∑ i, if m i = k then a i else 0 := by
  classical
  have hi : UnitAddTorus.mFourierCoeff (KakeyaSector.Analysis.PDE.Concentration.torusIndexedWave m a) k =
      inner ℂ (UnitAddTorus.mFourierLp 2 k)
        (ContinuousMap.toLp 2 volume ℂ (KakeyaSector.Analysis.PDE.Concentration.torusIndexedWave m a)) := by
    rw [ContinuousMap.inner_toLp]
    simp only [UnitAddTorus.mFourierCoeff, ← UnitAddTorus.mFourier_neg, smul_eq_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  rw [hi]
  simp only [KakeyaSector.Analysis.PDE.Concentration.torusIndexedWave, map_sum, map_smul, inner_sum, inner_smul_right]
  apply Finset.sum_congr rfl
  intro i hi
  rw [orthonormal_iff_ite.mp UnitAddTorus.orthonormal_mFourier]
  by_cases he : m i = k
  · simp [he]
  · simp [he, Ne.symm he]
theorem mFourierCoeff_torusIndexedWave_at {D ι : Type*} [Fintype D] [Fintype ι]
    (m : ι → D → ℤ) (hm : Function.Injective m) (a : ι → ℂ) (i : ι) :
    UnitAddTorus.mFourierCoeff (KakeyaSector.Analysis.PDE.Concentration.torusIndexedWave m a) (m i) = a i := by
  classical
  rw [mFourierCoeff_torusIndexedWave]
  simp [hm.eq_iff]
theorem mFourierCoeff_torusIndexedWave_off {D ι : Type*} [Fintype D] [Fintype ι]
    (m : ι → D → ℤ) (a : ι → ℂ) (k : D → ℤ) (hk : k ∉ Set.range m) :
    UnitAddTorus.mFourierCoeff (KakeyaSector.Analysis.PDE.Concentration.torusIndexedWave m a) k = 0 := by
  rw [mFourierCoeff_torusIndexedWave]
  apply Finset.sum_eq_zero
  intro i hi
  exact if_neg (fun h => hk ⟨i, h⟩)
end KakeyaSector.Analysis.Fourier.WavePackets
end
end
section
noncomputable section
namespace KakeyaSector.Analysis.PDE.Concentration
open KakeyaSector.Analysis.Calculus.Current KakeyaSector.Analysis.Fourier.WavePackets
def spatialFinIsometry (d : ℕ) : KakeyaSector.Analysis.Calculus.Current.SpatialSpace d ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSuccEquiv d).symm
theorem spatialFinIsometry_symm_apply {d : ℕ} (η : EuclideanSpace ℝ (Fin (d + 1)))
    (i : Option (Fin d)) :
    (spatialFinIsometry d).symm η i = η ((finSuccEquiv d).symm i) := by
  simp [spatialFinIsometry, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
end KakeyaSector.Analysis.PDE.Concentration
end
end
section
noncomputable section
namespace KakeyaSector.Analysis.Fourier.WavePackets
open Set _root_.MeasureTheory KakeyaSector.Analysis.PDE.Concentration
local instance spectralPolynomialCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance spectralPolynomialCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance spectralPolynomialCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
def spectralTorusPolynomial {n : ℕ} (s : Finset (Fin n → ℤ))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ) (f : UnitAddTorus (Fin n) → ℂ) :
    C(UnitAddTorus (Fin n), ℂ) :=
  KakeyaSector.Analysis.PDE.Concentration.torusIndexedWave (fun k : s => k.val)
    (fun k => φ (h • periodicFrequency k.val) * UnitAddTorus.mFourierCoeff f k.val)
theorem periodicHalfWave_eq_finite_sum {n : ℕ} (s : Finset (Fin n → ℤ))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ)
    (hs : ∀ k ∉ s, φ (h • periodicFrequency k) = 0)
    (f : UnitAddTorus (Fin n) → ℂ) (t : ℝ) (x : UnitAddTorus (Fin n)) :
    periodicHalfWave φ h t f x =
      ∑ k : s, Complex.exp (-Complex.I * ((t * ‖periodicFrequency k.val‖ : ℝ) : ℂ)) *
        (φ (h • periodicFrequency k.val) * UnitAddTorus.mFourierCoeff f k.val) *
          UnitAddTorus.mFourier k.val x := by
  rw [Finset.sum_coe_sort s (fun k : Fin n → ℤ =>
    Complex.exp (-Complex.I * ((t * ‖periodicFrequency k‖ : ℝ) : ℂ)) *
      (φ (h • periodicFrequency k) * UnitAddTorus.mFourierCoeff f k) * UnitAddTorus.mFourier k x)]
  unfold periodicHalfWave
  rw [tsum_eq_sum (s := s)]
  · apply Finset.sum_congr rfl
    intro k hk
    simp only [periodicSymbol]
    ring
  · intro k hk
    simp [periodicSymbol, hs k hk]
theorem periodicHalfWave_zero_eq_spectralTorusPolynomial {n : ℕ} (s : Finset (Fin n → ℤ))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ)
    (hs : ∀ k ∉ s, φ (h • periodicFrequency k) = 0) (f : UnitAddTorus (Fin n) → ℂ) :
    periodicHalfWave φ h 0 f = spectralTorusPolynomial s φ h f := by
  funext x
  rw [periodicHalfWave_eq_finite_sum s φ h hs]
  simp [spectralTorusPolynomial, KakeyaSector.Analysis.PDE.Concentration.torusIndexedWave]
theorem exists_spectral_index_set {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφ : HasCompactSupport φ) {h : ℝ} (hh : 0 < h) :
    ∃ s : Finset (Fin n → ℤ),
      (∀ k ∈ s, φ (h • periodicFrequency k) ≠ 0) ∧
      (∀ k ∉ s, φ (h • periodicFrequency k) = 0) := by
  classical
  have hf : (Function.support (fun k => φ (h • periodicFrequency k))).Finite := by
    simpa only [periodicFrequency, smul_smul] using
      finite_support_lattice_sample hφ (show 0 < h * (2 * Real.pi / 100) by positivity)
  refine ⟨hf.toFinset, ?_, ?_⟩
  · intro k hk
    exact hf.mem_toFinset.mp hk
  · intro k hk
    simpa only [Set.Finite.mem_toFinset, Function.mem_support, not_not] using hk
end KakeyaSector.Analysis.Fourier.WavePackets
end
end
section
namespace KakeyaSector.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ContDiff RealInnerProductSpace FourierTransform
noncomputable def waveAmplitude {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  Complex.exp (-Complex.I * (((T / h) * ‖ξ‖ : ℝ) : ℂ)) * φ ξ
theorem hasCompactSupport_waveAmplitude {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hs : HasCompactSupport φ) (h T : ℝ) : HasCompactSupport (waveAmplitude φ h T) :=
  hs.mul_left
theorem contDiff_waveAmplitude {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    (h T : ℝ) : ContDiff ℝ ∞ (waveAmplitude φ h T) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hξ : ξ = 0
  · subst ξ
    have hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport (waveAmplitude φ h T) := by
      exact fun hz => hzero (tsupport_mul_subset_right hz)
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hz)
  · have hc := Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
      ((contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin n) => T / h) ξ).mul
        (contDiffAt_norm ℝ hξ))
    exact (((contDiffAt_const.mul hc).cexp).mul hφ.contDiffAt)
noncomputable def periodicSchwartzSymbol {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ :=
  ((hasCompactSupport_waveAmplitude hs h T).comp_smul
    (show h * (2 * Real.pi / 100) ≠ 0 by positivity)).toSchwartzMap
      ((contDiff_waveAmplitude hφ hzero h T).comp (by fun_prop))
theorem periodicSchwartzSymbol_apply {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    periodicSchwartzSymbol hs hφ hzero hh T ξ =
      waveAmplitude φ h T ((h * (2 * Real.pi / 100)) • ξ) := rfl
theorem periodicSchwartzSymbol_integer {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (k : Fin n → ℤ) :
    periodicSchwartzSymbol hs hφ hzero hh T (integerVector k) = periodicSymbol φ h T k := by
  rw [periodicSchwartzSymbol_apply]
  unfold waveAmplitude periodicSymbol periodicFrequency
  rw [← smul_smul]
  congr 2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
  field_simp
theorem periodicKernel_eq_inverseSymbol_sum {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    periodicKernel φ h T (torusProjection x) =
      ∑' k : Fin n → ℤ, ((100 : ℂ) ^ n)⁻¹ *
        (𝓕⁻ (periodicSchwartzSymbol hs hφ hzero hh T)) (integerVector k + x) := by
  rw [tsum_mul_left, periodicKernel]
  congr 1
  rw [schwartz_poisson, FourierTransform.fourier_fourierInv_eq]
  apply tsum_congr
  intro k
  rw [periodicSchwartzSymbol_integer]
end KakeyaSector.Analysis.Fourier.WavePackets
end
section
namespace KakeyaSector.Analysis.Fourier.WavePackets
open _root_.MeasureTheory UnitAddTorus
open scoped ENNReal ContDiff
noncomputable local instance unitInst253_1 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance unitInst253_2 : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance unitInst253_3 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
noncomputable def periodicSpacetimeMeasure (n : ℕ) : Measure (ℝ × UnitAddTorus (Fin n)) :=
  (volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume
theorem measurable_periodicHalfWave_spacetime {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ) (f : UnitAddTorus (Fin n) → ℂ) :
    Measurable (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 f q.2) := by
  apply Measurable.tsum
  intro k
  have hc : Continuous (fun q : ℝ × UnitAddTorus (Fin n) =>
      periodicSymbol φ h q.1 k * mFourierCoeff f k * mFourier k q.2) := by
    unfold periodicSymbol
    fun_prop
  exact hc.measurable
end KakeyaSector.Analysis.Fourier.WavePackets
end
section
noncomputable section
namespace KakeyaSector.Analysis.PDE.Concentration
open Set _root_.MeasureTheory KakeyaSector.Analysis.Fourier.WavePackets
open scoped ENNReal
local instance periodicNormCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance periodicNormCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance periodicNormCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem norm_periodicHalfWave_finite_le {n : ℕ} (s : Finset (Fin n → ℤ))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ)
    (hs : ∀ k ∉ s, φ (h • KakeyaSector.Analysis.Fourier.WavePackets.periodicFrequency k) = 0)
    (f : UnitAddTorus (Fin n) → ℂ) (t : ℝ) (x : UnitAddTorus (Fin n)) :
    ‖KakeyaSector.Analysis.Fourier.WavePackets.periodicHalfWave φ h t f x‖ ≤
      ∑ k : s, ‖φ (h • KakeyaSector.Analysis.Fourier.WavePackets.periodicFrequency k.val) * UnitAddTorus.mFourierCoeff f k.val‖ := by
  rw [KakeyaSector.Analysis.Fourier.WavePackets.periodicHalfWave_eq_finite_sum s φ h hs]
  calc
    _ ≤ ∑ k : s, ‖Complex.exp (-Complex.I * ((t * ‖KakeyaSector.Analysis.Fourier.WavePackets.periodicFrequency k.val‖ : ℝ) : ℂ)) *
        (φ (h • KakeyaSector.Analysis.Fourier.WavePackets.periodicFrequency k.val) * UnitAddTorus.mFourierCoeff f k.val) *
          UnitAddTorus.mFourier k.val x‖ := norm_sum_le _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      simp [Complex.norm_exp, KakeyaSector.Analysis.Fourier.WavePackets.norm_mFourier_apply]
end KakeyaSector.Analysis.PDE.Concentration
end
end
section
open KakeyaSector.Analysis.Fourier.Wave
noncomputable section
namespace KakeyaSector.Analysis.Fourier.WavePackets
open Set _root_.MeasureTheory KakeyaSector.Analysis.PDE.Concentration
open scoped ENNReal
local instance bernsteinCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance bernsteinCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance bernsteinCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
def frequencyBox (n M : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Icc (-(M : ℤ)) (M : ℤ))
theorem card_frequencyBox (n M : ℕ) : (frequencyBox n M).card = (2 * M + 1) ^ n := by
  have he : (M : ℤ) + 1 - -(M : ℤ) = ((2 * M + 1 : ℕ) : ℤ) := by push_cast; ring
  simp only [frequencyBox, Fintype.card_piFinset, Int.card_Icc, he, Int.toNat_natCast]
  simp
theorem exists_uniform_frequency_count {n : ℕ} {φ : Space n → ℂ}
    (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∃ s : Finset (Fin n → ℤ), (s.card : ℝ) ≤ C * (h⁻¹) ^ n ∧
        ∀ k ∉ s, φ (h • periodicFrequency k) = 0 := by
  obtain ⟨B, hB, hbound⟩ := hc.isBounded.exists_pos_norm_le
  let c : ℝ := 2 * Real.pi / 100
  have hc0 : 0 < c := by dsimp [c]; positivity
  let R : ℝ := B / c
  have hR : 0 < R := div_pos hB hc0
  refine ⟨(2 * R + 3) ^ n, by positivity, ?_⟩
  intro h hh hh1
  let M := angularGridSize R h
  refine ⟨frequencyBox n M, ?_, ?_⟩
  · rw [card_frequencyBox, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have ht := angularGrid_card_bound n hR.le hh hh1
    simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_eq_mul_inv, mul_pow, M] using ht
  · intro k hk
    by_contra hn
    have hnorm : h * c * ‖integerVector k‖ ≤ B := by
      have hb := hbound _ (subset_tsupport φ hn)
      simpa only [periodicFrequency, norm_smul, Real.norm_eq_abs, abs_of_pos hh,
        abs_of_pos hc0, ← mul_assoc, c] using hb
    have hnorm' : ‖integerVector k‖ ≤ R / h := by
      apply (le_div_iff₀ hh).mpr
      dsimp [R]
      apply (le_div_iff₀ hc0).mpr
      nlinarith
    have hall (i : Fin n) : |((k i : ℤ) : ℝ)| ≤ (M : ℝ) := by
      have hi : |((k i : ℤ) : ℝ)| ≤ ‖integerVector k‖ := by
        simpa only [integerVector, Real.norm_eq_abs] using PiLp.norm_apply_le (integerVector k) i
      exact hi.trans (hnorm'.trans (Nat.le_ceil _))
    apply hk
    simp only [frequencyBox, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    constructor
    · exact_mod_cast (abs_le.mp (hall i)).1
    · exact_mod_cast (abs_le.mp (hall i)).2
theorem norm_mFourierCoeff_le_integral {n : ℕ} (f : UnitAddTorus (Fin n) → ℂ)
    (k : Fin n → ℤ) : ‖UnitAddTorus.mFourierCoeff f k‖ ≤ ∫ x, ‖f x‖ := by
  unfold UnitAddTorus.mFourierCoeff
  have ht := norm_integral_le_integral_norm (μ := volume)
    (fun x => UnitAddTorus.mFourier (-k) x • f x)
  simpa only [norm_smul, norm_mFourier_apply, one_mul] using ht
theorem periodic_coarse_bernstein {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ f : UnitAddTorus (Fin n) → ℂ, ∀ t x,
        ‖periodicHalfWave φ h t f x‖ ≤ C * (h⁻¹) ^ n * ∫ y, ‖f y‖ := by
  obtain ⟨C, hC, hcount⟩ := exists_uniform_frequency_count hc
  obtain ⟨B, hφB⟩ := hφ.norm.bddAbove_range_of_hasCompactSupport hc.norm
  let D : ℝ := max 1 B
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hφD (ξ : Space n) : ‖φ ξ‖ ≤ D := (hφB ⟨ξ, rfl⟩).trans (le_max_right _ _)
  refine ⟨C * D, mul_pos hC hD, ?_⟩
  intro h hh hh1 f t x
  obtain ⟨s, hs, hoff⟩ := hcount h hh hh1
  have hfi : 0 ≤ ∫ y, ‖f y‖ := integral_nonneg (fun _ => norm_nonneg _)
  calc
    _ ≤ ∑ k : s, ‖φ (h • periodicFrequency k.val) * UnitAddTorus.mFourierCoeff f k.val‖ :=
      KakeyaSector.Analysis.PDE.Concentration.norm_periodicHalfWave_finite_le s φ h hoff f t x
    _ ≤ ∑ _k : s, D * ∫ y, ‖f y‖ := by
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_mul]
      exact mul_le_mul (hφD _) (norm_mFourierCoeff_le_integral f k.val)
        (norm_nonneg _) hD.le
    _ = (s.card : ℝ) * (D * ∫ y, ‖f y‖) := by simp
    _ ≤ (C * (h⁻¹) ^ n) * (D * ∫ y, ‖f y‖) :=
      mul_le_mul_of_nonneg_right hs (mul_nonneg hD.le hfi)
    _ = (C * D) * (h⁻¹) ^ n * ∫ y, ‖f y‖ := by ring
theorem periodic_coarse_bernstein_normalized {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : UnitAddTorus (Fin n) → ℂ,
        Integrable f → eLpNorm f p volume ≤ 1 → ∀ t x,
          ‖periodicHalfWave φ h t f x‖ ≤ C * (h⁻¹) ^ n := by
  obtain ⟨C, hC, hbound⟩ := periodic_coarse_bernstein hφ hc
  refine ⟨C, hC, ?_⟩
  intro h hh hh1 p hp f hf hfn t x
  have hL1 : ENNReal.ofReal (∫ y, ‖f y‖) ≤ 1 := by
    rw [ofReal_integral_norm_eq_lintegral_enorm hf,
      ← absoluteMoment hf.aestronglyMeasurable]
    exact (eLpNorm_le_eLpNorm_of_exponent_le hp hf.aestronglyMeasurable).trans hfn
  have hL1' : (∫ y, ‖f y‖) ≤ 1 := by exact_mod_cast hL1
  exact (hbound h hh hh1 f t x).trans
    (by simpa only [mul_one] using (mul_le_mul_of_nonneg_left hL1'
      (show 0 ≤ C * (h⁻¹) ^ n by positivity)))
end KakeyaSector.Analysis.Fourier.WavePackets
end
end
section
open KakeyaSector.Analysis.Fourier.Wave
noncomputable section
namespace KakeyaSector.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal
theorem exists_logarithmic_amplitude_count (n : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∃ N : ℕ, (N + 1 : ℝ) ≤ D * (1 + Real.log h⁻¹) ∧
        C * (h⁻¹) ^ n < (2 : ℝ) ^ N := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogC : 0 ≤ Real.log (C + 1) := Real.log_nonneg (by linarith)
  let a := Real.log (C + 1) / Real.log 2
  let b := (n : ℝ) / Real.log 2
  have ha : 0 ≤ a := div_nonneg hlogC hlog2.le
  have hb : 0 ≤ b := div_nonneg (by positivity) hlog2.le
  refine ⟨a + b + 3, by linarith, ?_⟩
  intro h hh hh1
  have hhi : 0 < h⁻¹ := inv_pos.mpr hh
  have hl : 0 ≤ Real.log h⁻¹ := Real.log_nonneg ((one_le_inv₀ hh).mpr hh1)
  let x := (Real.log (C + 1) + (n : ℝ) * Real.log h⁻¹) / Real.log 2
  have hx : 0 ≤ x := div_nonneg (by positivity) hlog2.le
  let N := ⌈x⌉₊ + 1
  have hround : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
  have hxexpand : x = a + b * Real.log h⁻¹ := by dsimp [x, a, b]; ring
  refine ⟨N, ?_, ?_⟩
  · have hN : (N + 1 : ℝ) < x + 3 := by
      dsimp [N]
      push_cast
      linarith
    apply hN.le.trans
    rw [hxexpand]
    nlinarith [mul_nonneg ha hl, mul_nonneg hb hl]
  · have hceil : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    have hxmul : x * Real.log 2 = Real.log (C + 1) + (n : ℝ) * Real.log h⁻¹ :=
      div_mul_cancel₀ _ hlog2.ne'
    have hNlog : Real.log (C + 1) + (n : ℝ) * Real.log h⁻¹ < (N : ℝ) * Real.log 2 := by
      have ht := mul_le_mul_of_nonneg_right hceil hlog2.le
      rw [hxmul] at ht
      dsimp [N]
      push_cast
      nlinarith
    calc
      C * (h⁻¹) ^ n < (C + 1) * (h⁻¹) ^ n :=
        mul_lt_mul_of_pos_right (by linarith) (pow_pos hhi n)
      _ = Real.exp (Real.log (C + 1) + (n : ℝ) * Real.log h⁻¹) := by
        rw [Real.exp_add, Real.exp_log (by linarith : 0 < C + 1),
          Real.exp_nat_mul, Real.exp_log hhi]
      _ < Real.exp ((N : ℝ) * Real.log 2) := Real.exp_lt_exp.mpr hNlog
      _ = (2 : ℝ) ^ N := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
local instance amplitudeCountCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance amplitudeCountCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance amplitudeCountCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem periodic_projected_amplitude_count {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ D : ℝ, 0 < D ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∃ N : ℕ, (N + 1 : ℝ) ≤ D * (1 + Real.log h⁻¹) ∧
        ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : UnitAddTorus (Fin n) → ℂ,
          Integrable f → eLpNorm f p volume ≤ 1 →
          ∀ x, ‖periodicHalfWave φ h 0 f x‖ < (2 : ℝ) ^ N := by
  obtain ⟨C, hC, hbound⟩ := periodic_coarse_bernstein_normalized hφ hc
  obtain ⟨D, hD, hcount⟩ := exists_logarithmic_amplitude_count n hC.le
  refine ⟨D, hD, ?_⟩
  intro h hh hh1
  obtain ⟨N, hN, hCN⟩ := hcount h hh hh1
  exact ⟨N, hN, fun p hp f hf hfn x => (hbound h hh hh1 p hp f hf hfn 0 x).trans_lt hCN⟩
end KakeyaSector.Analysis.Fourier.WavePackets
end
end
section
namespace KakeyaSector.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal FourierTransform RealInnerProductSpace
theorem det_adjoint_real {n : ℕ} (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin n)) : LinearMap.det A.adjoint = LinearMap.det A := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis, LinearMap.toMatrix_adjoint b b,
    Matrix.det_conjTranspose, LinearMap.det_toMatrix]
  simp
theorem fourierInv_comp_linearEquiv {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    𝓕⁻ (φ ∘ A) x = |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹| •
      𝓕⁻ φ (A.symm.toLinearEquiv.toLinearMap.adjoint x) := by
  rw [Real.fourierInv_eq, Real.fourierInv_eq]
  let g := fun ξ : EuclideanSpace ℝ (Fin n) =>
    Real.fourierChar ⟪A.symm ξ, x⟫ • φ ξ
  have hchange := A.toHomeomorph.measurableEmbedding.integral_map (μ := volume) g
  change (∫ ξ, g ξ ∂Measure.map A volume) = ∫ ξ, g (A ξ) at hchange
  have hd : LinearMap.det A.toLinearEquiv.toLinearMap ≠ 0 :=
    A.toLinearEquiv.isUnit_det'.ne_zero
  have hmap : Measure.map A volume =
      ENNReal.ofReal |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)] at hchange
  calc
    _ = ∫ ξ, g (A ξ) := by simp [g]
    _ = |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹| • ∫ ξ, g ξ := hchange.symm
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with ξ
      dsimp [g]
      rw [LinearMap.adjoint_inner_right]
      rfl
theorem eLpNorm_normalized_linear_kernel {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {K : EuclideanSpace ℝ (Fin n) → ℂ} (hK : Measurable K) :
    eLpNorm (fun x => |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹| •
      K (A.symm.toLinearEquiv.toLinearMap.adjoint x)) 1 volume = eLpNorm K 1 volume := by
  let B := A.symm.toLinearEquiv.toLinearMap.adjoint
  let d := LinearMap.det A.toLinearEquiv.toLinearMap
  have hd : d ≠ 0 := A.toLinearEquiv.isUnit_det'.ne_zero
  have hB : LinearMap.det B = d⁻¹ := by
    rw [det_adjoint_real]
    exact A.toLinearEquiv.det_coe_symm
  have hBm : Measurable B := B.continuous_of_finiteDimensional.measurable
  have hmap : Measure.map B volume = ENNReal.ofReal |d| • volume := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hB]; exact inv_ne_zero hd), hB, inv_inv]
  have hKB : Measurable (fun x => K (B x)) := hK.comp hBm
  change eLpNorm (|d⁻¹| • (fun x => K (B x))) 1 volume = _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (abs_nonneg _),
    absoluteMoment hKB.aestronglyMeasurable,
    absoluteMoment hK.aestronglyMeasurable]
  rw [← lintegral_map hK.enorm hBm, hmap, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  simp [hd]
theorem eLpNorm_fourierInv_comp_linearEquiv {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (hφ : Measurable (𝓕⁻ φ)) :
    eLpNorm (𝓕⁻ (φ ∘ A)) 1 volume = eLpNorm (𝓕⁻ φ) 1 volume := by
  have he := funext (fourierInv_comp_linearEquiv A φ)
  rw [he]
  exact eLpNorm_normalized_linear_kernel A hφ
end KakeyaSector.Analysis.Fourier.WavePackets
end
section
namespace KakeyaSector.Analysis.Fourier.WavePackets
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
  convert (preTransparency := .instances) hpres.symm using 1
  have hcell : unitCell n = WithLp.ofLp ⁻¹'
      {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ico 0 1} := by
    ext x
    simp [unitCell, ZSpan.fundamentalDomain]
  rw [hcell]
  rfl
noncomputable def torusRepresentative {n : ℕ} (x : UnitAddTorus (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => 0)) x).val
theorem measurable_torusRepresentative {n : ℕ} : Measurable (@torusRepresentative n) := by
  exact (PiLp.continuous_toLp 2 _).measurable.comp (measurable_subtype_coe.comp
    (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => 0)).measurable)
theorem torusProjection_representative {n : ℕ} (x : UnitAddTorus (Fin n)) :
    torusProjection (torusRepresentative x) = x := by
  change (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => 0)).symm
    ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => 0)) x) = x
  exact MeasurableEquiv.symm_apply_apply _ x
noncomputable def latticePeriodization {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : UnitAddTorus (Fin n)) : ℂ :=
  ∑' k : Fin n → ℤ, K (integerVector k + torusRepresentative x)
theorem measurable_latticePeriodization {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℂ}
    (hK : Measurable K) : Measurable (latticePeriodization K) := by
  apply Measurable.tsum
  intro k
  exact hK.comp (measurable_const.add measurable_torusRepresentative)
theorem latticePeriodization_projection {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    latticePeriodization K (torusProjection x) = ∑' k : Fin n → ℤ, K (integerVector k + x) := by
  obtain ⟨k, hk⟩ := torusProjection_fiber (torusProjection_representative (torusProjection x))
  unfold latticePeriodization
  rw [hk, lattice_sum_periodic]
theorem eLpNorm_latticePeriodization_le {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℂ}
    (hK : Measurable K) :
    eLpNorm (latticePeriodization K) 1 volume ≤ eLpNorm K 1 volume := by
  rw [absoluteMoment (measurable_latticePeriodization hK).aestronglyMeasurable,
    absoluteMoment hK.aestronglyMeasurable, lintegral_torus_eq_unitCell,
    lintegral_eq_tsum_unitCell]
  simp_rw [latticePeriodization_projection]
  calc
    _ ≤ ∫⁻ x in unitCell n, ∑' k : Fin n → ℤ, ‖K (integerVector k + x)‖ₑ :=
      lintegral_mono fun _ => enorm_tsum_le_tsum_enorm
    _ = _ := by
      rw [lintegral_tsum]
      intro k
      exact (hK.enorm.comp (measurable_const.add measurable_id)).aemeasurable
theorem eLpNorm_periodized_convolution_le {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℂ}
    (hK : Measurable K) {f : UnitAddTorus (Fin n) → ℂ} (hf : Measurable f)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    eLpNorm (complexConvolution (latticePeriodization K) f volume) p volume ≤
      eLpNorm K 1 volume * eLpNorm f p volume :=
  (eLpNorm_complexConvolution_le_of_measurable (measurable_latticePeriodization hK) hf hp hp_top).trans
    (mul_le_mul' (eLpNorm_latticePeriodization_le hK) le_rfl)
theorem enorm_complexConvolution_le_of_enorm_bound {G : Type*} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {μ : Measure G} [SFinite μ] [μ.IsAddRightInvariant]
    {k f : G → ℂ} (hk : Measurable k) {B : ℝ≥0∞}
    (hf : ∀ y, ‖f y‖ₑ ≤ B) (x : G) :
    ‖complexConvolution k f μ x‖ₑ ≤ eLpNorm k 1 μ * B := by
  rw [absoluteMoment hk.aestronglyMeasurable]
  calc
    _ ≤ ∫⁻ y, ‖k y * f (x - y)‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ y, ‖k y‖ₑ * B ∂μ := lintegral_mono fun y => by
      rw [enorm_mul]
      exact mul_le_mul' le_rfl (hf (x - y))
    _ = _ := lintegral_mul_const B hk.enorm
theorem eLpNorm_periodized_convolution_top_le {n : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → ℂ} (hK : Measurable K)
    {f : UnitAddTorus (Fin n) → ℂ} (hfm : Measurable f) {B : ℝ≥0∞}
    (hf : ∀ y, ‖f y‖ₑ ≤ B) :
    eLpNorm (complexConvolution (latticePeriodization K) f volume) ∞ volume ≤
      eLpNorm K 1 volume * B := by
  rw [topMoment (aestronglyMeasurable_complexConvolution
    (measurable_latticePeriodization hK).aestronglyMeasurable hfm.aestronglyMeasurable)]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  exact Filter.Eventually.of_forall fun x =>
    (enorm_complexConvolution_le_of_enorm_bound (measurable_latticePeriodization hK) hf x).trans
      (mul_le_mul' (eLpNorm_latticePeriodization_le hK) le_rfl)
end KakeyaSector.Analysis.Fourier.WavePackets
end
section
namespace KakeyaSector.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal FourierTransform ContDiff
noncomputable local instance sectorCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance sectorCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance sectorCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance sectorTorusNegInvariant (n : ℕ) : (volume : Measure (UnitAddTorus (Fin n))).IsNegInvariant := by
  constructor
  exact (measurePreserving_pi (fun _ : Fin n => (volume : Measure UnitAddCircle))
    (fun _ : Fin n => (volume : Measure UnitAddCircle)) (fun _ => Measure.measurePreserving_neg volume)).map_eq
noncomputable def periodicSchwartzKernel {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ :=
  𝓕⁻ (periodicSchwartzSymbol hs hφ hz hh T)
theorem periodicHalfWave_eq_periodized_convolution {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Integrable f) :
    periodicHalfWave φ h T f = complexConvolution
      (latticePeriodization (periodicSchwartzKernel hs hφ hz hh T)) f volume := by
  let K : EuclideanSpace ℝ (Fin n) → ℂ := periodicSchwartzKernel hs hφ hz hh T
  have hk (z : UnitAddTorus (Fin n)) : periodicKernel φ h T z =
      ((100 : ℂ) ^ n)⁻¹ * latticePeriodization K z := by
    obtain ⟨y, rfl⟩ := torusProjection_surjective z
    rw [periodicKernel_eq_inverseSymbol_sum hs hφ hz hh, latticePeriodization_projection,
      tsum_mul_left]
    rfl
  funext x
  rw [periodicHalfWave_eq_kernel_integral hs hh T hf]
  simp_rw [hk, mul_assoc]
  rw [integral_const_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero n (by norm_num)), one_mul]
  change (∫ y, latticePeriodization K (x - y) * f y) =
    ∫ y, latticePeriodization K y * f (x - y)
  simpa only [sub_sub_cancel] using integral_sub_left_eq_self
    (fun y => latticePeriodization K y * f (x - y)) volume x
theorem periodicSchwartzSymbol_zero_kernel_norm {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) :
    eLpNorm (periodicSchwartzKernel hs hφ hz hh 0) 1 volume =
      eLpNorm (𝓕⁻ φ) 1 volume := by
  let a := h * (2 * Real.pi / 100)
  have ha : a ≠ 0 := by dsimp [a]; positivity
  let A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := EuclideanSpace ℝ (Fin n)) (Units.mk0 a ha)
  have he : (periodicSchwartzSymbol hs hφ hz hh 0 : EuclideanSpace ℝ (Fin n) → ℂ) = φ ∘ A := by
    funext ξ
    change waveAmplitude φ h 0 (a • ξ) = φ (a • ξ)
    simp [waveAmplitude]
  have hi : Measurable (𝓕⁻ φ) := by
    have heq : ((𝓕⁻ (hs.toSchwartzMap hφ) : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) :
        EuclideanSpace ℝ (Fin n) → ℂ) = 𝓕⁻ φ := by
      rw [SchwartzMap.fourierInv_coe]
      rfl
    rw [← heq]
    exact (𝓕⁻ (hs.toSchwartzMap hφ)).continuous.measurable
  unfold periodicSchwartzKernel
  rw [SchwartzMap.fourierInv_coe, he]
  exact eLpNorm_fourierInv_comp_linearEquiv A φ hi
theorem periodic_cutoff_norm_bound {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Measurable f) (hfi : Integrable f) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) :
    eLpNorm (periodicHalfWave φ h 0 f) p volume ≤
      eLpNorm (𝓕⁻ φ) 1 volume * eLpNorm f p volume := by
  rw [periodicHalfWave_eq_periodized_convolution hs hφ hz hh 0 hfi]
  have hb := eLpNorm_periodized_convolution_le
    (periodicSchwartzKernel hs hφ hz hh 0).continuous.measurable hf hp hp_top
  rwa [periodicSchwartzSymbol_zero_kernel_norm hs hφ hz hh] at hb
theorem periodic_cutoff_top_norm_bound {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Measurable f) (hfi : Integrable f) {B : ℝ≥0∞}
    (hb : ∀ x, ‖f x‖ₑ ≤ B) :
    eLpNorm (periodicHalfWave φ h 0 f) ⊤ volume ≤ eLpNorm (𝓕⁻ φ) 1 volume * B := by
  rw [periodicHalfWave_eq_periodized_convolution hs hφ hz hh 0 hfi]
  have he := eLpNorm_periodized_convolution_top_le
    (periodicSchwartzKernel hs hφ hz hh 0).continuous.measurable hf hb
  rwa [periodicSchwartzSymbol_zero_kernel_norm hs hφ hz hh] at he
end KakeyaSector.Analysis.Fourier.WavePackets
end
section
open KakeyaSector.Analysis.Fourier.Wave
noncomputable section
namespace KakeyaSector.Analysis.Fourier.WavePackets
open Set _root_.MeasureTheory KakeyaSector.Analysis.PDE.Concentration
open scoped ENNReal FourierTransform ContDiff
local instance preprojectionCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance preprojectionCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance preprojectionCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem mFourierCoeff_periodic_cutoff {n : ℕ} {ψ : Space n → ℂ}
    (hc : HasCompactSupport ψ) {h : ℝ} (hh : 0 < h)
    (f : UnitAddTorus (Fin n) → ℂ) (k : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff (periodicHalfWave ψ h 0 f) k =
      ψ (h • periodicFrequency k) * UnitAddTorus.mFourierCoeff f k := by
  classical
  obtain ⟨s, hs, hoff⟩ := exists_spectral_index_set hc hh
  rw [periodicHalfWave_zero_eq_spectralTorusPolynomial s ψ h hoff]
  unfold spectralTorusPolynomial
  by_cases hk : k ∈ s
  · exact mFourierCoeff_torusIndexedWave_at (fun j : s => j.val)
      Subtype.val_injective _ ⟨k, hk⟩
  · rw [mFourierCoeff_torusIndexedWave_off]
    · simp [hoff k hk]
    · simpa using hk
theorem periodicHalfWave_preproject {n : ℕ} {φ ψ : Space n → ℂ}
    (hψ : HasCompactSupport ψ) (hψφ : ∀ ξ ∈ tsupport φ, ψ ξ = 1)
    {h : ℝ} (hh : 0 < h) (t : ℝ) (f : UnitAddTorus (Fin n) → ℂ) :
    periodicHalfWave φ h t (periodicHalfWave ψ h 0 f) = periodicHalfWave φ h t f := by
  funext x
  change (∑' k, periodicSymbol φ h t k *
      UnitAddTorus.mFourierCoeff (periodicHalfWave ψ h 0 f) k * UnitAddTorus.mFourier k x) =
    ∑' k, periodicSymbol φ h t k * UnitAddTorus.mFourierCoeff f k * UnitAddTorus.mFourier k x
  apply tsum_congr
  intro k
  rw [mFourierCoeff_periodic_cutoff hψ hh]
  by_cases hφk : φ (h • periodicFrequency k) = 0
  · simp [periodicSymbol, hφk]
  · rw [hψφ _ (subset_tsupport φ hφk), one_mul]
theorem exists_enlarged_annular_projection {n : ℕ} {φ : Space n → ℂ}
    (hc : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ ψ : Space n → ℂ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      0 ∉ tsupport ψ ∧ ∀ ξ ∈ tsupport φ, ψ ξ = 1 := by
  obtain ⟨ψ, hψ, hcψ, hsψ, heψ⟩ := KakeyaSector.Analysis.PDE.Concentration.exists_compact_complex_cutoff hc
    (isOpen_compl_singleton : IsOpen ({0}ᶜ : Set (Space n))) (by
      intro ξ hξ
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using
        (show ξ ≠ 0 from fun he => hz (he ▸ hξ)))
  refine ⟨ψ, hψ, hcψ, ?_, heψ⟩
  intro h0
  simpa using hsψ h0
set_option maxHeartbeats 1200000 in
theorem inverse_kernel_norm_lt_top {n : ℕ} {ψ : Space n → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    eLpNorm (𝓕⁻ ψ) 1 volume < ⊤ := by
  have he : ((𝓕⁻ (hcψ.toSchwartzMap hψ) : SchwartzMap (Space n) ℂ) : Space n → ℂ) =
      𝓕⁻ ψ := by rw [SchwartzMap.fourierInv_coe]; rfl
  rw [← he]
  exact SchwartzMap.eLpNorm_lt_top (𝓕⁻ (hcψ.toSchwartzMap hψ) : SchwartzMap (Space n) ℂ) 1 volume
theorem uniform_preprojection {n : ℕ} {φ : Space n → ℂ}
    (hc : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ (ψ : Space n → ℂ) (B D : ℝ),
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ 0 ∉ tsupport ψ ∧
      (∀ ξ ∈ tsupport φ, ψ ξ = 1) ∧ 1 ≤ B ∧ 0 < D ∧
      ∀ h : ℝ, 0 < h → h ≤ 1 →
        ∃ N : ℕ, (N + 1 : ℝ) ≤ D * (1 + Real.log h⁻¹) ∧
          ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ → ∀ f : UnitAddTorus (Fin n) → ℂ,
            Measurable f → Integrable f → eLpNorm f p volume ≤ 1 →
            eLpNorm (periodicHalfWave ψ h 0 f) p volume ≤ ENNReal.ofReal B ∧
            (∀ x, ‖periodicHalfWave ψ h 0 f x‖ < (2 : ℝ) ^ N) ∧
            ∀ t, periodicHalfWave φ h t (periodicHalfWave ψ h 0 f) = periodicHalfWave φ h t f := by
  obtain ⟨ψ, hψ, hcψ, hzψ, heψ⟩ := exists_enlarged_annular_projection hc hz
  obtain ⟨D, hD, hcount⟩ := periodic_projected_amplitude_count hψ.continuous hcψ
  let B := (eLpNorm (𝓕⁻ ψ) 1 volume).toReal + 1
  have hB : 1 ≤ B := by dsimp [B]; linarith [ENNReal.toReal_nonneg (a := eLpNorm (𝓕⁻ ψ) 1 volume)]
  have hk : eLpNorm (𝓕⁻ ψ) 1 volume ≤ ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_toReal (inverse_kernel_norm_lt_top hψ hcψ).ne]
    apply ENNReal.ofReal_le_ofReal
    dsimp [B]
    linarith
  refine ⟨ψ, B, D, hψ, hcψ, hzψ, heψ, hB, hD, ?_⟩
  intro h hh hh1
  obtain ⟨N, hN, hNf⟩ := hcount h hh hh1
  refine ⟨N, hN, ?_⟩
  intro p hp hpt f hf hfi hfn
  refine ⟨?_, hNf p hp f hfi hfn, fun t => periodicHalfWave_preproject hcψ heψ hh t f⟩
  exact (periodic_cutoff_norm_bound hcψ hψ hzψ hh hf hfi hp hpt).trans
    (by simpa only [mul_one] using mul_le_mul' hk hfn)
end KakeyaSector.Analysis.Fourier.WavePackets
end
end
section
open KakeyaSector.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace KakeyaSector.Analysis.Fourier.BochnerRiesz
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
@[simp] theorem schwartzDilate_apply {n : ℕ} (r : ℝ) (hr : r ≠ 0)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) : schwartzDilate r hr f x = f (r • x) := rfl
theorem eLpNorm_dilate {n : ℕ} (f : Space n → ℂ) (hf : Measurable f) (p : ℝ≥0∞)
    {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun x ↦ f (r • x)) p (volume : Measure (Space n)) =
      ENNReal.ofReal ((r ^ n)⁻¹) ^ (1 / p.toReal) * eLpNorm f p (volume : Measure (Space n)) := by
  have hcont : Continuous (fun x : Space n ↦ r • x) := by fun_prop
  have hm : AEMeasurable (fun x : Space n ↦ r • x) (volume : Measure (Space n)) :=
    hcont.measurable.aemeasurable
  have h := (eLpNorm_map_measure (p := p) (g := f) hf.aestronglyMeasurable hm).symm
  rw [Measure.map_addHaar_smul (volume : Measure (Space n)) hr.ne'] at h
  simp only [Space, finrank_euclideanSpace_fin,
    abs_of_pos (inv_pos.mpr (pow_pos hr n))] at h
  rw [eLpNorm_smul_measure_of_ne_zero (by positivity) _ _ _] at h
  simpa only [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_one, smul_eq_mul] using h
end KakeyaSector.Analysis.Fourier.BochnerRiesz
end
end
section
open KakeyaSector.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace KakeyaSector.Analysis.Fourier.BochnerRiesz
theorem eLpNorm_normalized_dilate_one {n : ℕ} (K : Space n → ℂ) (hK : Measurable K)
    {h : ℝ} (hh : 0 < h) :
    eLpNorm (fun x ↦ (h ^ n)⁻¹ • K (h⁻¹ • x)) 1 volume = eLpNorm K 1 volume := by
  change eLpNorm ((h ^ n)⁻¹ • (fun x ↦ K (h⁻¹ • x))) 1 volume = _
  rw [eLpNorm_const_smul, eLpNorm_dilate K hK 1 (inv_pos.mpr hh)]
  simp only [ENNReal.toReal_one, div_one, ENNReal.rpow_one, inv_pow, inv_inv]
  rw [Real.enorm_eq_ofReal (inv_nonneg.mpr (pow_nonneg hh.le n)), ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hh.le n))]
  simp [hh.ne']
theorem continuous_angularInverse {n : ℕ} {g : Space n → ℂ} (hg : Integrable g) :
    Continuous (KakeyaSector.Analysis.Fourier.LocalSmoothing.angularInverse g) := by
  change Continuous ((((2 * Real.pi) ^ n)⁻¹ : ℝ) •
    (fun x : Space n ↦ ∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * g ξ))
  exact (continuous_positive_fourier_integral hg).const_smul _
theorem uniform_angularInverse_L1 {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {n : ℕ} {K : Set Q} {S : Set (Space n)} (hK : IsCompact K) (hS : IsCompact S)
    {a : Q × Space n → ℂ} (ha : ContDiff ℝ ∞ a)
    (hs : tsupport a ⊆ Set.univ ×ˢ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K,
      Integrable (KakeyaSector.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ a (q, ξ))) ∧
      eLpNorm (KakeyaSector.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ a (q, ξ))) 1 volume ≤ ENNReal.ofReal C := by
  obtain ⟨B, hB, hb⟩ := uniform_fourier_integral_L1 hK hS ha hs
  let κ : ℝ := ((2 * Real.pi) ^ n)⁻¹
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  refine ⟨κ * B, mul_nonneg hκ hB, ?_⟩
  intro q hq
  obtain ⟨hi, hn⟩ := hb q hq
  refine ⟨hi.smul κ, ?_⟩
  change eLpNorm (κ • (fun x : Space n ↦ ∫ ξ,
    Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * a (q, ξ))) 1 volume ≤ _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hκ,
    absoluteMoment hi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm hi, ENNReal.ofReal_mul hκ]
  gcongr
end KakeyaSector.Analysis.Fourier.BochnerRiesz
end
end
section
open KakeyaSector.Analysis.Fourier.Wave
namespace KakeyaSector.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal FourierTransform ContDiff RealInnerProductSpace
theorem fourierInv_eq_normalized_angularInverse {n : ℕ} (φ : Space n → ℂ) (x : Space n) :
    𝓕⁻ φ x = ((2 * Real.pi) ^ n) • KakeyaSector.Analysis.Fourier.LocalSmoothing.angularInverse φ ((2 * Real.pi) • x) := by
  rw [KakeyaSector.Analysis.Fourier.LocalSmoothing.angularInverse, smul_smul, mul_inv_cancel₀ (pow_ne_zero n (by positivity)), one_smul,
    Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards [] with ξ
  simp only [inner_smul_left, starRingEnd_apply, star_trivial, smul_eq_mul, Complex.ofReal_mul]
  rw [real_inner_comm ξ x]
  congr 2
  ring
theorem eLpNorm_fourierInv_eq_angularInverse {n : ℕ} {φ : Space n → ℂ}
    (hφ : Integrable φ) : eLpNorm (𝓕⁻ φ) 1 volume = eLpNorm (KakeyaSector.Analysis.Fourier.LocalSmoothing.angularInverse φ) 1 volume := by
  let h : ℝ := (2 * Real.pi)⁻¹
  have hh : 0 < h := by dsimp [h]; positivity
  have he : 𝓕⁻ φ = fun x => (h ^ n)⁻¹ • KakeyaSector.Analysis.Fourier.LocalSmoothing.angularInverse φ (h⁻¹ • x) := by
    funext x
    rw [fourierInv_eq_normalized_angularInverse]
    simp only [h, inv_pow, inv_inv]
  rw [he]
  exact KakeyaSector.Analysis.Fourier.BochnerRiesz.eLpNorm_normalized_dilate_one _
    (KakeyaSector.Analysis.Fourier.BochnerRiesz.continuous_angularInverse hφ).measurable hh
theorem uniform_linearly_rescaled_inverse_kernel_bound {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : ℕ}
    {K : Set Q} {S : Set (Space n)} (hK : IsCompact K) (hS : IsCompact S)
    {a : Q × Space n → ℂ} (ha : ContDiff ℝ ∞ a) (hs : tsupport a ⊆ Set.univ ×ˢ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ∀ A : Space n ≃L[ℝ] Space n,
      eLpNorm (𝓕⁻ (fun ξ => a (q, A ξ))) 1 volume ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, hc⟩ := KakeyaSector.Analysis.Fourier.BochnerRiesz.uniform_angularInverse_L1 hK hS ha hs
  refine ⟨C, hC, ?_⟩
  intro q hq A
  let φ : Space n → ℂ := fun ξ => a (q, ξ)
  have hcont : ContDiff ℝ ∞ φ := ha.comp (contDiff_const.prodMk contDiff_id)
  have hcompact : HasCompactSupport φ := by
    apply hS.of_isClosed_subset (isClosed_tsupport _)
    intro ξ hξ
    exact (hs (tsupport_comp_subset_preimage a (continuous_const.prodMk continuous_id) hξ)).2
  have hφint : Integrable φ := hcont.continuous.integrable_of_hasCompactSupport hcompact
  have hmeas : Measurable (𝓕⁻ φ) := by
    have he : ((𝓕⁻ (hcompact.toSchwartzMap hcont) : SchwartzMap (Space n) ℂ) : Space n → ℂ) =
        𝓕⁻ φ := by rw [SchwartzMap.fourierInv_coe]; rfl
    rw [← he]
    exact (𝓕⁻ (hcompact.toSchwartzMap hcont)).continuous.measurable
  change eLpNorm (𝓕⁻ (φ ∘ A)) 1 volume ≤ ENNReal.ofReal C
  rw [eLpNorm_fourierInv_comp_linearEquiv A φ hmeas, eLpNorm_fourierInv_eq_angularInverse hφint]
  exact (hc q hq).2
section Periodic
noncomputable local instance uniformSectorCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance uniformSectorCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance uniformSectorCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
end Periodic
end KakeyaSector.Analysis.Fourier.WavePackets
end
section
open KakeyaSector.Analysis.Fourier.Wave
noncomputable section
namespace KakeyaSector.Analysis.Fourier.WavePackets
open Set Filter
open scoped ContDiff Topology ENNReal FourierTransform
def angularChartRescale {d : ℕ} (γ : ℝ) (c : Fin d → ℝ)
    (ξ : Space (d + 1)) : Space (d + 1) :=
  WithLp.toLp 2 (Fin.cases (ξ 0) (fun i => γ * ξ i.succ + c i * ξ 0))
@[simp] theorem angularChartRescale_zero {d : ℕ} (γ : ℝ) (c : Fin d → ℝ)
    (ξ : Space (d + 1)) : angularChartRescale γ c ξ 0 = ξ 0 := rfl
@[simp] theorem angularChartRescale_succ {d : ℕ} (γ : ℝ) (c : Fin d → ℝ)
    (ξ : Space (d + 1)) (i : Fin d) :
    angularChartRescale γ c ξ i.succ = γ * ξ i.succ + c i * ξ 0 := by
  simp [angularChartRescale]
theorem contDiff_angularChartRescale (d : ℕ) :
    ContDiff ℝ ∞ (fun q : (ℝ × (Fin d → ℝ)) × Space (d + 1) =>
      angularChartRescale q.1.1 q.1.2 q.2) := by
  have heval (j : Fin (d + 1)) : ContDiff ℝ ∞ (fun ξ : Space (d + 1) => ξ j) := by
    fun_prop
  apply (contDiff_piLp 2).mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [angularChartRescale_zero, Function.comp_def] using
      ((heval 0).comp contDiff_snd :
        ContDiff ℝ ∞ (fun q : (ℝ × (Fin d → ℝ)) × Space (d + 1) => q.2 0))
  · simp only [angularChartRescale_succ]
    exact (contDiff_fst.fst.mul ((heval j.succ).comp contDiff_snd)).add
      (((contDiff_apply ℝ ℝ j).comp contDiff_fst.snd).mul
        ((heval 0).comp contDiff_snd))
def angularChartLinearEquiv {d : ℕ} (γ : ℝ) (hγ : γ ≠ 0) (c : Fin d → ℝ) :
    Space (d + 1) ≃L[ℝ] Space (d + 1) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := angularChartRescale γ c
    invFun := angularChartRescale γ⁻¹ (fun i => -γ⁻¹ * c i)
    map_add' := by
      intro x y
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp only [angularChartRescale_succ, PiLp.add_apply]
        ring
    map_smul' := by
      intro r x
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp only [angularChartRescale_succ, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring
    left_inv := by
      intro x
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp only [angularChartRescale_succ, angularChartRescale_zero]
        field_simp
        ring
    right_inv := by
      intro x
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp only [angularChartRescale_succ, angularChartRescale_zero]
        field_simp
        ring }
def angularChartFamily {d : ℕ} (b : Space (d + 1) → ℂ)
    (q : (ℝ × (Fin d → ℝ)) × Space (d + 1)) : ℂ :=
  b (angularChartRescale q.1.1 q.1.2 q.2) *
    (angularGridProduct (fun i => q.2 i.succ / q.2 0) : ℂ)
def angularChartSymbol {d : ℕ} (b : Space (d + 1) → ℂ)
    (γ : ℝ) (c : Fin d → ℝ) (ξ : Space (d + 1)) : ℂ :=
  b ξ * (angularGridProduct (fun i => (ξ i.succ / ξ 0 - c i) / γ) : ℂ)
theorem contDiff_angularChartFamily {d : ℕ} {b : Space (d + 1) → ℂ}
    (hb : ContDiff ℝ ∞ b) {a : ℝ} (ha : 0 < a)
    (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0) :
    ContDiff ℝ ∞ (angularChartFamily b) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hq : q.2 0 = 0
  · have hnot : angularChartRescale q.1.1 q.1.2 q.2 ∉ tsupport b := by
      intro hm
      have := hs _ hm
      simp only [angularChartRescale_zero, hq] at this
      linarith
    apply (contDiffAt_const : ContDiffAt ℝ ∞
      (fun _ : (ℝ × (Fin d → ℝ)) × Space (d + 1) => (0 : ℂ)) q).congr_of_eventuallyEq
    filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hnot).comp_tendsto
      (contDiff_angularChartRescale d).continuous.continuousAt] with p hp
    change b (angularChartRescale p.1.1 p.1.2 p.2) = 0 at hp
    simp only [angularChartFamily, hp, zero_mul]
  · apply (hb.comp (contDiff_angularChartRescale d)).contDiffAt.mul
    apply Complex.ofRealCLM.contDiff.contDiffAt.comp
    apply (contDiff_angularGridProduct d).contDiffAt.comp
    apply contDiffAt_pi.mpr
    intro i
    have hi : ContDiffAt ℝ ∞ (fun p : (ℝ × (Fin d → ℝ)) × Space (d + 1) =>
        p.2 i.succ) q := by fun_prop
    have h0 : ContDiffAt ℝ ∞ (fun p : (ℝ × (Fin d → ℝ)) × Space (d + 1) =>
        p.2 0) q := by fun_prop
    exact hi.div h0 hq
theorem angularChartFamily_common_support {d : ℕ} {b : Space (d + 1) → ℂ}
    {B : ℝ} (hs : ∀ ξ ∈ tsupport b, ξ 0 ≠ 0 ∧ |ξ 0| ≤ B) :
    tsupport (angularChartFamily b) ⊆ Set.univ ×ˢ
      (WithLp.toLp 2 '' Set.Icc (fun _ : Fin (d + 1) => -B) (fun _ => B)) := by
  have hc : IsClosed (WithLp.toLp 2 ''
      Set.Icc (fun _ : Fin (d + 1) => -B) (fun _ => B)) :=
    (isCompact_Icc.image (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) => ℝ))).isClosed
  apply closure_minimal _ (isClosed_univ.prod hc)
  rintro ⟨q, ξ⟩ hξ
  have hb : b (angularChartRescale q.1 q.2 ξ) ≠ 0 := by
    intro hz
    exact hξ (by simp [angularChartFamily, hz])
  have hg : angularGridProduct (fun i => ξ i.succ / ξ 0) ≠ 0 := by
    intro hz
    exact hξ (by simp [angularChartFamily, hz])
  have hslab : ξ 0 ≠ 0 ∧ |ξ 0| ≤ B := by simpa using hs _ (subset_tsupport b hb)
  have h0 : |ξ 0| ≤ B := hslab.2
  refine ⟨Set.mem_univ _, ξ.ofLp, ?_, by simp⟩
  have hall (i : Fin (d + 1)) : |ξ i| ≤ B := by
    refine Fin.cases h0 (fun j => ?_) i
    have hratio := (angularGridProduct_ne_zero hg j).le
    rw [abs_div] at hratio
    have habs : 0 < |ξ 0| := abs_pos.mpr hslab.1
    exact ((div_le_iff₀ habs).mp hratio).trans (by simpa using h0)
  exact ⟨fun i => (abs_le.mp (hall i)).1, fun i => (abs_le.mp (hall i)).2⟩
theorem angularChartSymbol_eq_rescaled {d : ℕ} {b : Space (d + 1) → ℂ}
    (hb0 : ∀ ξ, ξ 0 = 0 → b ξ = 0) {γ : ℝ} (hγ : γ ≠ 0) (c : Fin d → ℝ) :
    angularChartSymbol b γ c = fun ξ =>
      angularChartFamily b ((γ, c), (angularChartLinearEquiv γ hγ c).symm ξ) := by
  funext ξ
  let A := angularChartLinearEquiv γ hγ c
  have hA : angularChartRescale γ c (A.symm ξ) = ξ := A.apply_symm_apply ξ
  change b ξ * _ = b (angularChartRescale γ c (A.symm ξ)) * _
  rw [hA]
  by_cases hξ : ξ 0 = 0
  · simp [hb0 ξ hξ]
  · congr 2
    congr 1
    funext i
    change (ξ i.succ / ξ 0 - c i) / γ =
      (γ⁻¹ * ξ i.succ + (-γ⁻¹ * c i) * ξ 0) / ξ 0
    field_simp
    ring
theorem uniform_angularChartSymbol_kernel {d : ℕ} {b : Space (d + 1) → ℂ}
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) {a : ℝ} (ha : 0 < a)
    (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
      ∀ c : Fin d → ℝ, (∀ i, |c i| ≤ R) →
      MeasureTheory.eLpNorm (𝓕⁻ (angularChartSymbol b γ c)) 1 MeasureTheory.volume ≤
        ENNReal.ofReal C := by
  obtain ⟨B, hB, hbound⟩ := hc.isBounded.exists_pos_norm_le
  have hslab : ∀ ξ ∈ tsupport b, ξ 0 ≠ 0 ∧ |ξ 0| ≤ B := by
    intro ξ hξ
    refine ⟨ne_of_gt (ha.trans_le (hs ξ hξ)), ?_⟩
    have hcoord : |ξ 0| ≤ ‖ξ‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ 0
    exact hcoord.trans (hbound ξ hξ)
  let K : Set (ℝ × (Fin d → ℝ)) := Icc 0 1 ×ˢ Icc (fun _ => -R) (fun _ => R)
  let S : Set (Space (d + 1)) :=
    WithLp.toLp 2 '' Icc (fun _ : Fin (d + 1) => -B) (fun _ => B)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hS : IsCompact S := isCompact_Icc.image (PiLp.continuous_toLp 2 _)
  obtain ⟨C, hC, hkernel⟩ := uniform_linearly_rescaled_inverse_kernel_bound hK hS
    (contDiff_angularChartFamily hb ha hs) (angularChartFamily_common_support hslab)
  refine ⟨C, hC, ?_⟩
  intro γ hγ hγ1 c hcR
  have hb0 : ∀ ξ, ξ 0 = 0 → b ξ = 0 := by
    intro ξ hξ
    by_contra hn
    have hh := hs ξ (subset_tsupport b hn)
    rw [hξ] at hh
    linarith
  rw [angularChartSymbol_eq_rescaled hb0 hγ.ne' c]
  apply hkernel (γ, c)
  exact ⟨⟨hγ.le, hγ1⟩, ⟨fun i => (abs_le.mp (hcR i)).1, fun i => (abs_le.mp (hcR i)).2⟩⟩
end KakeyaSector.Analysis.Fourier.WavePackets
end
end
section
open KakeyaSector.Analysis.Fourier.Wave
noncomputable section
namespace KakeyaSector.Analysis.Fourier.WavePackets
open Set Filter
open scoped ContDiff Topology ENNReal FourierTransform
theorem tsupport_angularChartSymbol_subset {d : ℕ}
    (b : Space (d + 1) → ℂ) (γ : ℝ) (c : Fin d → ℝ) :
    tsupport (angularChartSymbol b γ c) ⊆ tsupport b := by
  apply closure_minimal _ (isClosed_tsupport b)
  intro ξ hξ
  apply subset_tsupport b
  intro hz
  exact hξ (by simp [angularChartSymbol, hz])
theorem contDiff_angularChartSymbol {d : ℕ} {b : Space (d + 1) → ℂ}
    (hb : ContDiff ℝ ∞ b) {a : ℝ} (ha : 0 < a)
    (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0) {γ : ℝ} (hγ : γ ≠ 0) (c : Fin d → ℝ) :
    ContDiff ℝ ∞ (angularChartSymbol b γ c) := by
  have hb0 : ∀ ξ, ξ 0 = 0 → b ξ = 0 := by
    intro ξ hξ
    by_contra hn
    have h := hs ξ (subset_tsupport b hn)
    rw [hξ] at h
    linarith
  rw [angularChartSymbol_eq_rescaled hb0 hγ c]
  exact (contDiff_angularChartFamily hb ha hs).comp
    (contDiff_const.prodMk (angularChartLinearEquiv γ hγ c).symm.contDiff)
theorem angularChartSymbol_narrow {d : ℕ} {b : Space (d + 1) → ℂ}
    {a : ℝ} (ha : 0 < a) (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0)
    {γ : ℝ} (hγ : 0 < γ) (c : Fin d → ℝ) {ξ : Space (d + 1)}
    (hξ : ξ ∈ tsupport (angularChartSymbol b γ c)) (i : Fin d) :
    |ξ i.succ - c i * ξ 0| ≤ γ * ξ 0 := by
  have hclosed : IsClosed {η : Space (d + 1) | |η i.succ - c i * η 0| ≤ γ * η 0} := by
    apply isClosed_le <;> fun_prop
  apply closure_minimal ?_ hclosed hξ
  intro η hη
  have hb : b η ≠ 0 := by intro hz; exact hη (by simp [angularChartSymbol, hz])
  have h0 : 0 < η 0 := ha.trans_le (hs η (subset_tsupport b hb))
  have hg : angularGridProduct (fun j => (η j.succ / η 0 - c j) / γ) ≠ 0 := by
    intro hz
    exact hη (by simp [angularChartSymbol, hz])
  have hi := (angularGridProduct_ne_zero hg i).le
  rw [abs_div, abs_of_pos hγ] at hi
  have hi' : |η i.succ / η 0 - c i| ≤ γ := by
    simpa only [one_mul] using (div_le_iff₀ hγ).mp hi
  have he : η i.succ - c i * η 0 = (η i.succ / η 0 - c i) * η 0 := by
    field_simp
  change |η i.succ - c i * η 0| ≤ γ * η 0
  rw [he, abs_mul, abs_of_pos h0]
  exact mul_le_mul_of_nonneg_right hi' h0.le
theorem sum_angularChartSymbol {d : ℕ} {b : Space (d + 1) → ℂ}
    {R γ : ℝ} (hγ : 0 < γ)
    (hR : ∀ ξ ∈ tsupport b, ∀ i : Fin d, |ξ i.succ / ξ 0| ≤ R) :
    (fun ξ => ∑ k : Fin d → Fin (2 * angularGridSize R γ + 1),
      angularChartSymbol b γ (angularGridCenter R γ k) ξ) = b := by
  funext ξ
  by_cases hb : b ξ = 0
  · simp [angularChartSymbol, hb]
  · have hp := sum_scaled_angularGridProduct hγ (hR ξ (subset_tsupport b hb))
    simp only [angularChartSymbol, ← Finset.mul_sum, ← Complex.ofReal_sum]
    rw [hp]
    simp
theorem angular_chart_partition {d : ℕ} {b : Space (d + 1) → ℂ}
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) {a : ℝ} (ha : 0 < a)
    (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0) :
    ∃ R C : ℝ, 0 ≤ R ∧ 0 ≤ C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
      let I := Fin d → Fin (2 * angularGridSize R γ + 1)
      let φ := fun k : I => angularChartSymbol b γ (angularGridCenter R γ k)
      (Fintype.card I : ℝ) ≤ ((2 * R + 3) / γ) ^ d ∧
      (fun ξ => ∑ k : I, φ k ξ) = b ∧
      ∀ k : I, ContDiff ℝ ∞ (φ k) ∧ HasCompactSupport (φ k) ∧
        tsupport (φ k) ⊆ tsupport b ∧
        MeasureTheory.eLpNorm (𝓕⁻ (φ k)) 1 MeasureTheory.volume ≤ ENNReal.ofReal C ∧
        ∀ ξ ∈ tsupport (φ k), ∀ i : Fin d,
          |ξ i.succ - angularGridCenter R γ k i * ξ 0| ≤ γ * ξ 0 := by
  obtain ⟨B, hB, hbound⟩ := hc.isBounded.exists_pos_norm_le
  let R := B / a
  have hR : 0 ≤ R := div_nonneg hB.le ha.le
  have hratio : ∀ ξ ∈ tsupport b, ∀ i : Fin d, |ξ i.succ / ξ 0| ≤ R := by
    intro ξ hξ i
    have h0 : 0 < ξ 0 := ha.trans_le (hs ξ hξ)
    have hi : |ξ i.succ| ≤ B := by
      have hh : |ξ i.succ| ≤ ‖ξ‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i.succ
      exact hh.trans (hbound ξ hξ)
    rw [abs_div, abs_of_pos h0]
    exact div_le_div₀ hB.le hi ha (hs ξ hξ)
  obtain ⟨C, hC, hk⟩ := uniform_angularChartSymbol_kernel hb hc ha hs (R + 1)
  refine ⟨R, C, hR, hC, ?_⟩
  intro γ hγ hγ1
  dsimp only
  refine ⟨angularGrid_card_bound d hR hγ hγ1, sum_angularChartSymbol hγ hratio, ?_⟩
  intro k
  refine ⟨contDiff_angularChartSymbol hb ha hs hγ.ne' _, ?_,
    tsupport_angularChartSymbol_subset _ _ _, ?_, ?_⟩
  · exact hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_angularChartSymbol_subset _ _ _)
  · exact hk γ hγ hγ1 _ (angularGridCenter_bound hR hγ hγ1 k)
  · exact fun ξ hξ i => angularChartSymbol_narrow ha hs hγ _ hξ i
end KakeyaSector.Analysis.Fourier.WavePackets
end
end
section
open KakeyaSector.Analysis.Fourier.Wave
noncomputable section
namespace KakeyaSector.Analysis.Fourier.WavePackets
open Set
open scoped ContDiff Manifold
theorem exists_positive_axis_rotation {d : ℕ} {ξ : Space (d + 1)} (hξ : ξ ≠ 0) :
    ∃ R : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1), 0 < R ξ 0 := by
  let e : Space (d + 1) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hn : ‖ξ‖ = ‖‖ξ‖ • e‖ := by simp [norm_smul, he]
  let R : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1) :=
    Submodule.reflection (ℝ ∙ (ξ - ‖ξ‖ • e))ᗮ
  have hR : R ξ = ‖ξ‖ • e := Submodule.reflection_sub hn
  refine ⟨R, ?_⟩
  rw [hR]
  simpa [e] using norm_pos_iff.mpr hξ
theorem compact_positive_axis_lower_bound {d : ℕ} {b : Space (d + 1) → ℂ}
    (hc : HasCompactSupport b) (hp : ∀ ξ ∈ tsupport b, 0 < ξ 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ ξ ∈ tsupport b, a ≤ ξ 0 := by
  by_cases hne : (tsupport b).Nonempty
  · have he : ContinuousOn (fun ξ : Space (d + 1) => ξ 0) (tsupport b) := by
      fun_prop
    obtain ⟨ξ, hξ, hmin⟩ := hc.exists_isMinOn hne he
    exact ⟨ξ 0, hp ξ hξ, hmin⟩
  · exact ⟨1, by norm_num, fun ξ hξ => False.elim (hne ⟨ξ, hξ⟩)⟩
theorem finite_angular_atlas {d : ℕ} {φ : Space (d + 1) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ s : Finset (Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1)),
      ∃ b : s → Space (d + 1) → ℂ, ∃ a : s → ℝ,
      (∀ i, ContDiff ℝ ∞ (b i) ∧ HasCompactSupport (b i) ∧
        0 < a i ∧ (∀ ξ ∈ tsupport (b i), a i ≤ ξ 0) ∧
        tsupport (fun ξ => b i (i.val ξ)) ⊆ tsupport φ) ∧
      (fun ξ => ∑ i : s, b i (i.val ξ)) = φ := by
  classical
  let U := fun R : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1) =>
    {ξ : Space (d + 1) | 0 < R ξ 0}
  have hU : ∀ R, IsOpen (U R) := by
    intro R
    apply isOpen_lt continuous_const
    fun_prop
  have hcover : tsupport φ ⊆ ⋃ R, U R := by
    intro ξ hξ
    have hξ0 : ξ ≠ 0 := by intro he; subst ξ; exact hz hξ
    obtain ⟨R, hR⟩ := exists_positive_axis_rotation hξ0
    exact mem_iUnion.mpr ⟨R, hR⟩
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover U hU hcover
  have hcover' : tsupport φ ⊆ ⋃ i : s, U i.val := by
    intro ξ hξ
    obtain ⟨R, hR⟩ := mem_iUnion.mp (hs hξ)
    obtain ⟨hRs, hξR⟩ := mem_iUnion.mp hR
    exact mem_iUnion.mpr ⟨⟨R, hRs⟩, hξR⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ, Space (d + 1))) (isClosed_tsupport φ) (fun i : s => U i.val)
      (fun i => hU i.val) hcover'
  let g : s → Space (d + 1) → ℂ := fun i ξ => (ρ i ξ : ℂ) * φ ξ
  have hg (i : s) : ContDiff ℝ ∞ (g i) := by
    have hr : ContDiff ℝ ∞ (ρ i) := contMDiff_iff_contDiff.mp (ρ i).contMDiff
    exact (Complex.ofRealCLM.contDiff.comp hr).mul hφ
  have hgc (i : s) : HasCompactSupport (g i) := hc.mul_left
  have hgφ (i : s) : tsupport (g i) ⊆ tsupport φ := tsupport_mul_subset_right
  have hgU (i : s) : tsupport (g i) ⊆ U i.val := by
    apply Set.Subset.trans ?_ (hρ i)
    apply closure_minimal _ (isClosed_tsupport (ρ i))
    intro ξ hξ
    apply subset_tsupport (ρ i)
    intro he
    exact hξ (by simp [g, he])
  let b : s → Space (d + 1) → ℂ := fun i ξ => g i (i.val.symm ξ)
  have hbc (i : s) : HasCompactSupport (b i) :=
    (hgc i).comp_homeomorph i.val.symm.toHomeomorph
  have hbp (i : s) : ∀ ξ ∈ tsupport (b i), 0 < ξ 0 := by
    intro ξ hξ
    have hgξ : i.val.symm ξ ∈ tsupport (g i) :=
      tsupport_comp_subset_preimage (g i) i.val.symm.continuous hξ
    have ht := hgU i hgξ
    change 0 < i.val (i.val.symm ξ) 0 at ht
    simpa using ht
  choose a ha hamin using fun i => compact_positive_axis_lower_bound (hbc i) (hbp i)
  refine ⟨s, b, a, ?_, ?_⟩
  · intro i
    refine ⟨(hg i).comp i.val.symm.contDiff, hbc i, ha i, hamin i, ?_⟩
    have he : (fun ξ => b i (i.val ξ)) = g i := by
      funext ξ
      simp [b]
    rw [he]
    exact hgφ i
  · funext ξ
    change (∑ i : s, (ρ i (i.val.symm (i.val ξ)) : ℂ) *
      φ (i.val.symm (i.val ξ))) = φ ξ
    simp only [LinearIsometryEquiv.symm_apply_apply, ← Finset.sum_mul, ← Complex.ofReal_sum]
    by_cases hξ : φ ξ = 0
    · simp [hξ]
    · have hsum := ρ.sum_eq_one (subset_tsupport φ hξ)
      rw [finsum_eq_sum_of_fintype] at hsum
      rw [hsum]
      simp
end KakeyaSector.Analysis.Fourier.WavePackets
end
end
section
open KakeyaSector.Analysis.Fourier.Wave
noncomputable section
namespace KakeyaSector.Analysis.Fourier.WavePackets
open Set KakeyaSector.Analysis.Calculus.Current KakeyaSector.Analysis.PDE.Concentration
open scoped RealInnerProductSpace
def angularChartAxis {d : ℕ} (c : Fin d → ℝ) : Space (d + 1) :=
  WithLp.toLp 2 (Fin.cases 1 c)
@[simp] theorem angularChartAxis_zero {d : ℕ} (c : Fin d → ℝ) :
    angularChartAxis c 0 = 1 := rfl
@[simp] theorem angularChartAxis_succ {d : ℕ} (c : Fin d → ℝ) (i : Fin d) :
    angularChartAxis c i.succ = c i := by simp [angularChartAxis]
theorem angularChartAxis_norm_ge_one {d : ℕ} (c : Fin d → ℝ) :
    1 ≤ ‖angularChartAxis c‖ := by
  simpa using PiLp.norm_apply_le (angularChartAxis c) 0
def angularChartRotation {d : ℕ} (c : Fin d → ℝ) :
    Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1) :=
  Submodule.reflection (ℝ ∙ (angularChartAxis c -
    ‖angularChartAxis c‖ • EuclideanSpace.single 0 1))ᗮ
theorem angularChartRotation_axis {d : ℕ} (c : Fin d → ℝ) :
    angularChartRotation c (angularChartAxis c) =
      ‖angularChartAxis c‖ • EuclideanSpace.single 0 1 := by
  apply Submodule.reflection_sub
  simp [norm_smul]
theorem euclidean_norm_le_sum_abs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) : ‖x‖ ≤ ∑ i, |x i| := by
  have he : (∑ i, EuclideanSpace.single i (x i)) = x := by
    ext j
    simp
  calc
    ‖x‖ = ‖∑ i, EuclideanSpace.single i (x i)‖ := congrArg norm he.symm
    _ ≤ ∑ i, ‖EuclideanSpace.single i (x i)‖ := norm_sum_le _ _
    _ = ∑ i, |x i| := by simp
theorem angular_chart_residual_bound {d : ℕ} {γ : ℝ} (_ : 0 ≤ γ)
    (c : Fin d → ℝ) {ξ : Space (d + 1)} (_ : 0 ≤ ξ 0)
    (hw : ∀ i : Fin d, |ξ i.succ - c i * ξ 0| ≤ γ * ξ 0) :
    ‖ξ - ξ 0 • angularChartAxis c‖ ≤ (d : ℝ) * γ * ξ 0 := by
  calc
    ‖ξ - ξ 0 • angularChartAxis c‖ ≤
        ∑ i : Fin (d + 1), |(ξ - ξ 0 • angularChartAxis c) i| :=
      euclidean_norm_le_sum_abs _
    _ = ∑ i : Fin d, |ξ i.succ - c i * ξ 0| := by
      rw [Fin.sum_univ_succ]
      simp [mul_comm]
    _ ≤ ∑ _ : Fin d, γ * ξ 0 := Finset.sum_le_sum (fun i _ => hw i)
    _ = (d : ℝ) * γ * ξ 0 := by simp; ring
theorem angular_chart_rotated_residual_bound {d : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (c : Fin d → ℝ) {ξ : Space (d + 1)} (hξ : 0 ≤ ξ 0)
    (hw : ∀ i : Fin d, |ξ i.succ - c i * ξ 0| ≤ γ * ξ 0) :
    ‖angularChartRotation c ξ -
      (ξ 0 * ‖angularChartAxis c‖) • EuclideanSpace.single 0 1‖ ≤
        (d : ℝ) * γ * ξ 0 := by
  have he : angularChartRotation c (ξ - ξ 0 • angularChartAxis c) =
      angularChartRotation c ξ -
        (ξ 0 * ‖angularChartAxis c‖) • EuclideanSpace.single 0 1 := by
    rw [map_sub, map_smul, angularChartRotation_axis, smul_smul]
  rw [← he, (angularChartRotation c).norm_map]
  exact angular_chart_residual_bound hγ c hξ hw
theorem angular_chart_positive_rotated_axis {d : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hsmall : (d : ℝ) * γ ≤ 1 / 2)
    (c : Fin d → ℝ) {ξ : Space (d + 1)} (hξ : 0 ≤ ξ 0)
    (hw : ∀ i : Fin d, |ξ i.succ - c i * ξ 0| ≤ γ * ξ 0) :
    ξ 0 / 2 ≤ angularChartRotation c ξ 0 := by
  have hr := angular_chart_rotated_residual_bound hγ c hξ hw
  have hc := PiLp.norm_apply_le (angularChartRotation c ξ -
      (ξ 0 * ‖angularChartAxis c‖) • EuclideanSpace.single 0 1) 0
  have hc' : |angularChartRotation c ξ 0 - ξ 0 * ‖angularChartAxis c‖| ≤
      (d : ℝ) * γ * ξ 0 := by
    simpa using hc.trans hr
  have haxis := mul_le_mul_of_nonneg_left (angularChartAxis_norm_ge_one c) hξ
  have hsize := mul_le_mul_of_nonneg_right hsmall hξ
  have hlo := (abs_le.mp hc').1
  nlinarith
theorem norm_transverseFrequency_le {d : ℕ} (η : KakeyaSector.Analysis.Calculus.Current.SpatialSpace d) :
    ‖KakeyaSector.Analysis.PDE.Concentration.transverseFrequency η‖ ≤ ‖η‖ := by
  have ht : ‖KakeyaSector.Analysis.PDE.Concentration.transverseFrequency η‖ ^ 2 = ∑ i : Fin d, η (some i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i hi
    simp [KakeyaSector.Analysis.PDE.Concentration.transverseFrequency, Complex.norm_real]
  have hη : ‖η‖ ^ 2 = η none ^ 2 + ∑ i : Fin d, η (some i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
    simp
  nlinarith [sq_nonneg (η none), norm_nonneg η, norm_nonneg (KakeyaSector.Analysis.PDE.Concentration.transverseFrequency η)]
theorem norm_transverse_rotated_chart_le {d : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (c : Fin d → ℝ) {ξ : Space (d + 1)} (hξ : 0 ≤ ξ 0)
    (hw : ∀ i : Fin d, |ξ i.succ - c i * ξ 0| ≤ γ * ξ 0) :
    ‖KakeyaSector.Analysis.PDE.Concentration.transverseFrequency ((KakeyaSector.Analysis.PDE.Concentration.spatialFinIsometry d).symm (angularChartRotation c ξ))‖ ≤
      (d : ℝ) * γ * ξ 0 := by
  let v := angularChartRotation c ξ -
      (ξ 0 * ‖angularChartAxis c‖) • EuclideanSpace.single 0 1
  have he : KakeyaSector.Analysis.PDE.Concentration.transverseFrequency ((KakeyaSector.Analysis.PDE.Concentration.spatialFinIsometry d).symm v) =
      KakeyaSector.Analysis.PDE.Concentration.transverseFrequency ((KakeyaSector.Analysis.PDE.Concentration.spatialFinIsometry d).symm (angularChartRotation c ξ)) := by
    ext i
    simp [KakeyaSector.Analysis.PDE.Concentration.transverseFrequency, KakeyaSector.Analysis.PDE.Concentration.spatialFinIsometry_symm_apply, v]
  rw [← he]
  exact (norm_transverseFrequency_le _).trans
    (by rw [(KakeyaSector.Analysis.PDE.Concentration.spatialFinIsometry d).symm.norm_map];
        exact angular_chart_rotated_residual_bound hγ c hξ hw)
theorem angular_chart_gaussian_velocity_bound {d : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hsmall : (d : ℝ) * γ ≤ 1 / 2)
    (c : Fin d → ℝ) {ξ : Space (d + 1)} (hξ : 0 < ξ 0)
    (hw : ∀ i : Fin d, |ξ i.succ - c i * ξ 0| ≤ γ * ξ 0) :
    let η := (KakeyaSector.Analysis.PDE.Concentration.spatialFinIsometry d).symm (angularChartRotation c ξ)
    0 < KakeyaSector.Analysis.PDE.Concentration.gaussianFrequencyK η ∧ ‖KakeyaSector.Analysis.PDE.Concentration.gaussianVelocity η‖ ≤ 4 * d * γ := by
  dsimp only
  let η := (KakeyaSector.Analysis.PDE.Concentration.spatialFinIsometry d).symm (angularChartRotation c ξ)
  have hη0 : ξ 0 / 2 ≤ η none := by
    simpa [η, KakeyaSector.Analysis.PDE.Concentration.spatialFinIsometry_symm_apply] using
      angular_chart_positive_rotated_axis hγ hsmall c hξ.le hw
  have hsqrt0 : 0 < Real.sqrt 2 := by positivity
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hk : ξ 0 / 4 ≤ KakeyaSector.Analysis.PDE.Concentration.gaussianFrequencyK η := by
    rw [KakeyaSector.Analysis.PDE.Concentration.gaussianFrequencyK, le_div_iff₀ hsqrt0]
    have hh := mul_le_mul_of_nonneg_left hsqrt2 (show 0 ≤ ξ 0 / 4 by positivity)
    nlinarith [norm_nonneg η]
  have hk0 : 0 < KakeyaSector.Analysis.PDE.Concentration.gaussianFrequencyK η := lt_of_lt_of_le (by positivity) hk
  refine ⟨hk0, ?_⟩
  change ‖(KakeyaSector.Analysis.PDE.Concentration.gaussianFrequencyK η)⁻¹ • KakeyaSector.Analysis.PDE.Concentration.transverseFrequency η‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk0), ← div_eq_inv_mul]
  apply (div_le_iff₀ hk0).mpr
  have ht := norm_transverse_rotated_chart_le hγ c hξ.le hw
  change ‖KakeyaSector.Analysis.PDE.Concentration.transverseFrequency η‖ ≤ (d : ℝ) * γ * ξ 0 at ht
  have hh := mul_le_mul_of_nonneg_left hk (show 0 ≤ 4 * (d : ℝ) * γ by positivity)
  nlinarith
end KakeyaSector.Analysis.Fourier.WavePackets
end
end
section
open KakeyaSector.Analysis.Fourier.Wave
noncomputable section
namespace KakeyaSector.Analysis.Fourier.WavePackets
open Set _root_.MeasureTheory KakeyaSector.Analysis.Calculus.Current KakeyaSector.Analysis.PDE.Concentration
open scoped ContDiff ENNReal FourierTransform
theorem eLpNorm_fourierInv_comp_smooth {n : ℕ} {φ : Space n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (R : Space n ≃L[ℝ] Space n) :
    eLpNorm (𝓕⁻ (φ ∘ R)) 1 volume = eLpNorm (𝓕⁻ φ) 1 volume := by
  apply eLpNorm_fourierInv_comp_linearEquiv R φ
  have he : ((𝓕⁻ (hc.toSchwartzMap hφ) : SchwartzMap (Space n) ℂ) : Space n → ℂ) =
      𝓕⁻ φ := by rw [SchwartzMap.fourierInv_coe]; rfl
  rw [← he]
  exact (𝓕⁻ (hc.toSchwartzMap hφ)).continuous.measurable
theorem finite_positive_lower_bound {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (ha : ∀ i, 0 < a i) : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ a i := by
  classical
  have h (s : Finset ι) : ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ s, ε ≤ a i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨ε, hε, hεs⟩ := ih
      refine ⟨min ε (a i), lt_min hε (ha i), ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hεs j hjs)
  obtain ⟨ε, hε, hεall⟩ := h Finset.univ
  exact ⟨ε, hε, fun i => hεall i (Finset.mem_univ i)⟩
def angularPacketCompact (d : ℕ) (ε B : ℝ) : Set (KakeyaSector.Analysis.Calculus.Current.SpatialSpace d) :=
  {η | ‖η‖ ≤ B ∧ ε ≤ η none ∧
    ‖KakeyaSector.Analysis.PDE.Concentration.transverseFrequency η‖ ≤ KakeyaSector.Analysis.PDE.Concentration.gaussianFrequencyK η / 40}
theorem isCompact_angularPacketCompact (d : ℕ) (ε B : ℝ) :
    IsCompact (angularPacketCompact d ε B) := by
  apply (isCompact_closedBall (0 : KakeyaSector.Analysis.Calculus.Current.SpatialSpace d) B).of_isClosed_subset
  · exact (isClosed_le continuous_norm continuous_const).inter
      ((isClosed_le continuous_const (EuclideanSpace.proj none).continuous).inter
        (isClosed_le (KakeyaSector.Analysis.PDE.Concentration.transverseFrequency.continuous.norm)
          (KakeyaSector.Analysis.PDE.Concentration.continuous_gaussianFrequencyK.div_const 40)))
  · intro η hη
    simpa only [Metric.mem_closedBall, dist_zero_right] using hη.1
theorem angularPacketCompact_positive {d : ℕ} {ε B : ℝ} (hε : 0 < ε)
    {η : KakeyaSector.Analysis.Calculus.Current.SpatialSpace d} (hη : η ∈ angularPacketCompact d ε B) :
    0 < KakeyaSector.Analysis.PDE.Concentration.gaussianFrequencyK η := by
  change 0 < (η none + ‖η‖) / Real.sqrt 2
  exact div_pos (add_pos_of_pos_of_nonneg (hε.trans_le hη.2.1) (norm_nonneg _)) (by positivity)
theorem angularPacketCompact_velocity {d : ℕ} {ε B : ℝ} (hε : 0 < ε)
    {η : KakeyaSector.Analysis.Calculus.Current.SpatialSpace d} (hη : η ∈ angularPacketCompact d ε B) :
    ‖KakeyaSector.Analysis.PDE.Concentration.gaussianVelocity η‖ ≤ 1 / 40 := by
  have hk := angularPacketCompact_positive hε hη
  rw [KakeyaSector.Analysis.PDE.Concentration.gaussianVelocity, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk),
    ← div_eq_inv_mul]
  apply (div_le_iff₀ hk).mpr
  simpa only [div_eq_mul_inv, one_mul, mul_comm] using hη.2.2
theorem mem_angularPacketCompact {d : ℕ} {ε B : ℝ} {η : KakeyaSector.Analysis.Calculus.Current.SpatialSpace d}
    (hB : ‖η‖ ≤ B) (hε : ε ≤ η none) (hk : 0 < KakeyaSector.Analysis.PDE.Concentration.gaussianFrequencyK η)
    (hv : ‖KakeyaSector.Analysis.PDE.Concentration.gaussianVelocity η‖ ≤ 1 / 40) :
    η ∈ angularPacketCompact d ε B := by
  refine ⟨hB, hε, ?_⟩
  rw [KakeyaSector.Analysis.PDE.Concentration.gaussianVelocity, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk),
    ← div_eq_inv_mul] at hv
  simpa only [div_eq_mul_inv, one_mul, mul_comm] using (div_le_iff₀ hk).mp hv
end KakeyaSector.Analysis.Fourier.WavePackets
end
end
section
open KakeyaSector.Analysis.Fourier.Wave
noncomputable section
namespace KakeyaSector.Analysis.Fourier.WavePackets
open Set _root_.MeasureTheory KakeyaSector.Analysis.Calculus.Current KakeyaSector.Analysis.PDE.Concentration
open scoped ContDiff ENNReal FourierTransform
theorem uniform_angular_partition {d : ℕ} {φ : Space (d + 1) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ Ccount Ckernel γ₀ : ℝ, ∃ K : Set (KakeyaSector.Analysis.Calculus.Current.SpatialSpace d),
      0 < Ccount ∧ 0 ≤ Ckernel ∧ 0 < γ₀ ∧ IsCompact K ∧
      (∀ η ∈ K, 0 < KakeyaSector.Analysis.PDE.Concentration.gaussianFrequencyK η) ∧
      (∀ η ∈ K, ‖KakeyaSector.Analysis.PDE.Concentration.gaussianVelocity η‖ ≤ 1 / 40) ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∃ (I : Type) (_ : Fintype I) (ψ : I → Space (d + 1) → ℂ)
          (R : I → Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1)),
          (Fintype.card I : ℝ) ≤ Ccount * (γ⁻¹) ^ d ∧
          (fun ξ => ∑ i : I, ψ i ξ) = φ ∧
          ∀ i, ContDiff ℝ ∞ (ψ i) ∧ HasCompactSupport (ψ i) ∧
            tsupport (ψ i) ⊆ tsupport φ ∧
            eLpNorm (𝓕⁻ (ψ i)) 1 volume ≤ ENNReal.ofReal Ckernel ∧
            ∀ ξ ∈ tsupport (ψ i),
              (KakeyaSector.Analysis.PDE.Concentration.spatialFinIsometry d).symm (R i ξ) ∈ K ∧
              ‖KakeyaSector.Analysis.PDE.Concentration.gaussianVelocity ((KakeyaSector.Analysis.PDE.Concentration.spatialFinIsometry d).symm (R i ξ))‖ ≤ 4 * d * γ := by
  classical
  obtain ⟨s, b, a, hb, hsum⟩ := finite_angular_atlas hφ hc hz
  obtain ⟨a₀, ha₀, ha₀le⟩ := finite_positive_lower_bound a (fun i => (hb i).2.2.1)
  obtain ⟨B, hB, hbound⟩ := hc.isBounded.exists_pos_norm_le
  choose r C hr hC hpart using fun i : s =>
    angular_chart_partition (hb i).1 (hb i).2.1 (hb i).2.2.1 (hb i).2.2.2.1
  let Ccount : ℝ := 1 + ∑ i : s, (2 * r i + 3) ^ d
  let Ckernel : ℝ := ∑ i : s, C i
  let γ₀ : ℝ := (160 * ((d : ℝ) + 1))⁻¹
  let K := angularPacketCompact d (a₀ / 2) B
  have hcount : 0 < Ccount := by
    have hh : 0 ≤ ∑ i : s, (2 * r i + 3) ^ d :=
      Finset.sum_nonneg (fun i _ => pow_nonneg (by linarith [hr i]) d)
    exact add_pos_of_pos_of_nonneg zero_lt_one hh
  refine ⟨Ccount, Ckernel, γ₀, K, hcount, Finset.sum_nonneg (fun i _ => hC i),
    by dsimp [γ₀]; positivity, isCompact_angularPacketCompact _ _ _,
    fun η hη => angularPacketCompact_positive (by positivity) hη,
    fun η hη => angularPacketCompact_velocity (by positivity) hη, ?_⟩
  intro γ hγ hγ₀
  have hd0 : 0 ≤ (d : ℝ) := by positivity
  have hden : 0 < 160 * ((d : ℝ) + 1) := by positivity
  have hscale : γ * (160 * ((d : ℝ) + 1)) ≤ 1 := by
    apply (le_div_iff₀ hden).mp
    simpa only [one_div] using hγ₀
  have hγ1 : γ ≤ 1 := by nlinarith
  have hsmall : (d : ℝ) * γ ≤ 1 / 2 := by nlinarith
  have hvelsmall : 4 * (d : ℝ) * γ ≤ 1 / 40 := by nlinarith
  let J := fun i : s => Fin d → Fin (2 * angularGridSize (r i) γ + 1)
  let I := (i : s) × J i
  let χ := fun (i : s) (k : J i) => angularChartSymbol (b i) γ (angularGridCenter (r i) γ k)
  let ψ : I → Space (d + 1) → ℂ := fun j ξ => χ j.1 j.2 (j.1.val ξ)
  let R : I → Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1) := fun j =>
    j.1.val.trans (angularChartRotation (angularGridCenter (r j.1) γ j.2))
  have hj (i : s) := hpart i γ hγ hγ1
  change ∀ i : s,
    (Fintype.card (J i) : ℝ) ≤ ((2 * r i + 3) / γ) ^ d ∧
      (fun ξ => ∑ k : J i, χ i k ξ) = b i ∧
      ∀ k : J i, ContDiff ℝ ∞ (χ i k) ∧ HasCompactSupport (χ i k) ∧
        tsupport (χ i k) ⊆ tsupport (b i) ∧
        eLpNorm (𝓕⁻ (χ i k)) 1 volume ≤ ENNReal.ofReal (C i) ∧
        ∀ ξ ∈ tsupport (χ i k), ∀ l : Fin d,
          |ξ l.succ - angularGridCenter (r i) γ k l * ξ 0| ≤ γ * ξ 0 at hj
  refine ⟨I, inferInstance, ψ, R, ?_, ?_, ?_⟩
  · have he : (Fintype.card I : ℝ) = ∑ i : s, (Fintype.card (J i) : ℝ) := by
      simp [I, Fintype.card_sigma]
    rw [he]
    calc
      _ ≤ ∑ i : s, ((2 * r i + 3) / γ) ^ d := Finset.sum_le_sum (fun i _ => (hj i).1)
      _ = (∑ i : s, (2 * r i + 3) ^ d) * (γ⁻¹) ^ d := by
        simp_rw [div_eq_mul_inv, mul_pow]
        rw [Finset.sum_mul]
      _ ≤ Ccount * (γ⁻¹) ^ d := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [Ccount]
        linarith
  · funext ξ
    change (∑ j : (i : s) × J i, χ j.1 j.2 (j.1.val ξ)) = φ ξ
    rw [Fintype.sum_sigma]
    calc
      _ = ∑ i : s, b i (i.val ξ) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact congrFun (hj i).2.1 (i.val ξ)
      _ = φ ξ := congrFun hsum ξ
  · rintro ⟨i, k⟩
    have hdata := (hj i).2.2 k
    have hsψ : tsupport (ψ ⟨i, k⟩) ⊆ tsupport φ := by
      intro ξ hξ
      have hx : i.val ξ ∈ tsupport (χ i k) :=
        tsupport_comp_subset_preimage (χ i k) i.val.continuous hξ
      have hx' := hdata.2.2.1 hx
      have hbpre : ξ ∈ tsupport (fun x => b i (i.val x)) := by
        change ξ ∈ tsupport (b i ∘ i.val.toHomeomorph)
        rw [tsupport_comp_eq_preimage]
        exact hx'
      exact (hb i).2.2.2.2 hbpre
    refine ⟨hdata.1.comp i.val.contDiff,
      hdata.2.1.comp_homeomorph i.val.toHomeomorph, hsψ, ?_, ?_⟩
    · have he : eLpNorm (𝓕⁻ (ψ ⟨i, k⟩)) 1 volume =
          eLpNorm (𝓕⁻ (χ i k)) 1 volume :=
        eLpNorm_fourierInv_comp_smooth hdata.1 hdata.2.1 i.val.toContinuousLinearEquiv
      rw [he]
      apply hdata.2.2.2.1.trans
      apply ENNReal.ofReal_le_ofReal
      exact Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)
    · intro ξ hξ
      have hx : i.val ξ ∈ tsupport (χ i k) :=
        tsupport_comp_subset_preimage (χ i k) i.val.continuous hξ
      have hxi : a i ≤ i.val ξ 0 := (hb i).2.2.2.1 _ (hdata.2.2.1 hx)
      have hx0 : 0 < i.val ξ 0 := lt_of_lt_of_le (hb i).2.2.1 hxi
      have hw := hdata.2.2.2.2 (i.val ξ) hx
      have hv := angular_chart_gaussian_velocity_bound hγ.le hsmall
        (angularGridCenter (r i) γ k) hx0 hw
      have hpos := angular_chart_positive_rotated_axis hγ.le hsmall
        (angularGridCenter (r i) γ k) hx0.le hw
      change (KakeyaSector.Analysis.PDE.Concentration.spatialFinIsometry d).symm
          (angularChartRotation (angularGridCenter (r i) γ k) (i.val ξ)) ∈ K ∧ _
      refine ⟨mem_angularPacketCompact ?_ ?_ hv.1 (hv.2.trans hvelsmall), hv.2⟩
      · rw [(KakeyaSector.Analysis.PDE.Concentration.spatialFinIsometry d).symm.norm_map, (angularChartRotation _).norm_map,
          i.val.norm_map]
        exact hbound ξ (hsψ hξ)
      · simp only [KakeyaSector.Analysis.PDE.Concentration.spatialFinIsometry_symm_apply]
        change a₀ / 2 ≤ angularChartRotation (angularGridCenter (r i) γ k) (i.val ξ) 0
        have := ha₀le i
        linarith
end KakeyaSector.Analysis.Fourier.WavePackets
end
end
section
open KakeyaSector.Analysis.Fourier.Wave
noncomputable section
namespace KakeyaSector.Analysis.Fourier.WavePackets
open Set Filter KakeyaSector.Analysis.Calculus.Current KakeyaSector.Analysis.PDE.Concentration
open scoped Topology
def logarithmicSectorWidth (γ₀ L : ℝ) : ℝ := γ₀ / Real.sqrt L
theorem logarithmicSectorWidth_bounds {γ₀ L : ℝ} (hγ₀ : 0 < γ₀) (hL : 1 ≤ L) :
    0 < logarithmicSectorWidth γ₀ L ∧ logarithmicSectorWidth γ₀ L ≤ γ₀ := by
  have hs : 1 ≤ Real.sqrt L := (Real.one_le_sqrt).mpr hL
  refine ⟨div_pos hγ₀ (lt_of_lt_of_le zero_lt_one hs), ?_⟩
  exact div_le_self hγ₀.le hs
theorem logarithmicSectorWidth_cancel {γ₀ L : ℝ} (hL : 0 < L) :
    Real.sqrt L * logarithmicSectorWidth γ₀ L = γ₀ := by
  exact mul_div_cancel₀ _ (ne_of_gt (Real.sqrt_pos.mpr hL))
theorem logarithmicSectorWidth_count (d : ℕ) {γ₀ L : ℝ} (_ : 0 < γ₀) (hL : 0 < L) :
    ((logarithmicSectorWidth γ₀ L)⁻¹) ^ d = (γ₀⁻¹) ^ d * L ^ ((d : ℝ) / 2) := by
  rw [logarithmicSectorWidth, inv_div, div_eq_mul_inv, mul_pow, mul_comm]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL.le]
  congr 1
  ring
theorem one_le_packetLogScale {D h : ℝ} (hD : 1 ≤ D) (hh : 0 < h) (hh1 : h ≤ 1) :
    1 ≤ KakeyaSector.Analysis.PDE.Concentration.packetLogScale D h := by
  have hl : 0 ≤ Real.log h⁻¹ := Real.log_nonneg ((one_le_inv₀ hh).mpr hh1)
  exact hD.trans (le_mul_of_one_le_right (zero_le_one.trans hD) (by linarith))
end KakeyaSector.Analysis.Fourier.WavePackets
end
end
section
noncomputable section
namespace KakeyaSector.Analysis.Fourier.WavePackets
open scoped ENNReal
theorem sector_root_log_factor {c k p α x : ℝ} (hc : 0 ≤ c) (hk : 0 ≤ k)
    (hp : 2 ≤ p) (hx : 0 < x) :
    (ENNReal.ofReal (c * x ^ (p * α)) * ENNReal.ofReal k ^ p *
      (2 : ℝ≥0∞) ^ (p - 2)) ^ (1 / p) =
    ENNReal.ofReal ((c * k ^ p * (2 : ℝ) ^ (p - 2)) ^ (1 / p) * x ^ α) := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 ≤ p - 2 := by linarith
  have hreal : ((c * x ^ (p * α)) * k ^ p * (2 : ℝ) ^ (p - 2)) ^ (1 / p) =
      (c * k ^ p * (2 : ℝ) ^ (p - 2)) ^ (1 / p) * x ^ α := by
    rw [show c * x ^ (p * α) * k ^ p * (2 : ℝ) ^ (p - 2) =
      (c * k ^ p * (2 : ℝ) ^ (p - 2)) * x ^ (p * α) by ring]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx.le]
    congr 1
    congr 1
    field_simp
  rw [ENNReal.ofReal_rpow_of_nonneg hk hp0.le,
    show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
    ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp2,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_pos.mpr hp0).le,
    hreal]
theorem assembled_log_factor (d : ℕ) {a b c k B D γ₀ p x : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hk : 0 ≤ k) (_ : 0 ≤ B)
    (hD : 0 < D) (hγ₀ : 0 < γ₀) (hp : 2 ≤ p) (hx : 0 < x) :
    ENNReal.ofReal (a * (logarithmicSectorWidth γ₀ (D * x))⁻¹ ^ d) *
      ENNReal.ofReal (b * x) *
      ((ENNReal.ofReal (c * x ^ (p * (3 * ((d : ℝ) + 4) / 2))) *
        ENNReal.ofReal k ^ p * (2 : ℝ≥0∞) ^ (p - 2)) ^ (1 / p) * ENNReal.ofReal B) =
      ENNReal.ofReal
        ((a * (γ₀⁻¹) ^ d * D ^ ((d : ℝ) / 2) * b *
          (c * k ^ p * (2 : ℝ) ^ (p - 2)) ^ (1 / p) * B) * x ^ (2 * d + 7)) := by
  rw [sector_root_log_factor hc hk hp hx, logarithmicSectorWidth_count d hγ₀ (mul_pos hD hx),
    Real.mul_rpow hD.le hx.le]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hexp : (d : ℝ) / 2 + 1 + 3 * ((d : ℝ) + 4) / 2 = (2 * d + 7 : ℕ) := by
    push_cast
    ring
  rw [← Real.rpow_natCast x (2 * d + 7), ← hexp, Real.rpow_add hx, Real.rpow_add hx, Real.rpow_one]
  ring
end KakeyaSector.Analysis.Fourier.WavePackets
end
end
section
namespace KakeyaSector.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal
theorem eLpNorm_rpow_eq_lintegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℂ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p μ ^ p.toReal = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ := by
  rw [integrableMoment hp0 hptop hf, ← ENNReal.rpow_mul]
  simp [ENNReal.toReal_ne_zero.mpr ⟨hp0, hptop⟩]
end KakeyaSector.Analysis.Fourier.WavePackets
end
section
namespace KakeyaSector.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal FourierTransform ContDiff
noncomputable def amplitudeTruncation {X : Type*} (a : ℝ) (f : X → ℂ) : X → ℂ :=
  {x | ‖f x‖ < a}.indicator f
noncomputable def amplitudePiece {X : Type*} (j : ℕ) (f : X → ℂ) : X → ℂ :=
  {x | (2 : ℝ) ^ j ≤ ‖f x‖ ∧ ‖f x‖ < (2 : ℝ) ^ (j + 1)}.indicator f
theorem measurable_amplitudeTruncation {X : Type*} [MeasurableSpace X]
    {f : X → ℂ} (hf : Measurable f) (a : ℝ) : Measurable (amplitudeTruncation a f) :=
  hf.indicator (measurableSet_lt hf.norm measurable_const)
theorem measurable_amplitudePiece {X : Type*} [MeasurableSpace X]
    {f : X → ℂ} (hf : Measurable f) (j : ℕ) : Measurable (amplitudePiece j f) :=
  hf.indicator ((measurableSet_le measurable_const hf.norm).inter
    (measurableSet_lt hf.norm measurable_const))
theorem amplitudeTruncation_succ {X : Type*} (f : X → ℂ) (j : ℕ) :
    amplitudeTruncation ((2 : ℝ) ^ (j + 1)) f =
      amplitudeTruncation ((2 : ℝ) ^ j) f + amplitudePiece j f := by
  funext x
  have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 1) := by
    rw [pow_succ]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) j]
  by_cases h₀ : ‖f x‖ < (2 : ℝ) ^ j
  · have h₁ := lt_of_lt_of_le h₀ hpow
    simp [amplitudeTruncation, amplitudePiece, h₀, h₁, not_le.mpr h₀]
  · by_cases h₁ : ‖f x‖ < (2 : ℝ) ^ (j + 1)
    · simp [amplitudeTruncation, amplitudePiece, h₀, h₁, le_of_not_gt h₀]
    · simp [amplitudeTruncation, amplitudePiece, h₀, h₁]
theorem amplitude_decomposition {X : Type*} (f : X → ℂ) (N : ℕ)
    (hN : ∀ x, ‖f x‖ < (2 : ℝ) ^ N) :
    f = amplitudeTruncation 1 f + ∑ j ∈ Finset.range N, amplitudePiece j f := by
  have hsum : amplitudeTruncation ((2 : ℝ) ^ N) f =
      amplitudeTruncation 1 f + ∑ j ∈ Finset.range N, amplitudePiece j f := by
    clear hN
    induction N with
    | zero => simp
    | succ N ih => rw [amplitudeTruncation_succ, ih, Finset.sum_range_succ, add_assoc]
  rw [← hsum]
  funext x
  simp [amplitudeTruncation, hN x]
theorem amplitudeTruncation_one_enorm_le {X : Type*} (f : X → ℂ) (x : X) :
    ‖amplitudeTruncation 1 f x‖ₑ ≤ 1 := by
  by_cases hx : ‖f x‖ < 1
  · rw [amplitudeTruncation, Set.indicator_of_mem (show x ∈ {x | ‖f x‖ < 1} from hx),
      ← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hx.le
  · simp [amplitudeTruncation, hx]
theorem amplitudeTruncation_one_norm_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℂ} (hf : Measurable f) (p : ℝ≥0∞) :
    eLpNorm (amplitudeTruncation 1 f) p μ ≤ 1 := by
  simpa using boundMomentE (μ := μ) (p := p)
    (measurable_amplitudeTruncation hf 1).aestronglyMeasurable
    (Filter.Eventually.of_forall (amplitudeTruncation_one_enorm_le f))
theorem amplitudePiece_enorm_le {X : Type*} (f : X → ℂ) (j : ℕ) (x : X) :
    ‖amplitudePiece j f x‖ₑ ≤ (2 : ℝ≥0∞) ^ (j + 1) := by
  by_cases hx : (2 : ℝ) ^ j ≤ ‖f x‖ ∧ ‖f x‖ < (2 : ℝ) ^ (j + 1)
  · rw [amplitudePiece, Set.indicator_of_mem (show x ∈
      {x | (2 : ℝ) ^ j ≤ ‖f x‖ ∧ ‖f x‖ < (2 : ℝ) ^ (j + 1)} from hx)]
    rw [← ofReal_norm, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hx.2.le
  · simp [amplitudePiece, hx]
theorem amplitudePiece_mixed_integral_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : Measurable f) (j : ℕ)
    {p : ℝ} (hp : 2 ≤ p) :
    ((2 : ℝ≥0∞) ^ j) ^ (p - 2) * (∫⁻ x, ‖amplitudePiece j f x‖ₑ ^ (2 : ℝ) ∂μ) ≤
      ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  rw [← lintegral_const_mul _ ((measurable_amplitudePiece hf j).enorm.pow_const _)]
  apply lintegral_mono
  intro x
  dsimp only
  by_cases hx : (2 : ℝ) ^ j ≤ ‖f x‖ ∧ ‖f x‖ < (2 : ℝ) ^ (j + 1)
  · rw [amplitudePiece, Set.indicator_of_mem (show x ∈
      {x | (2 : ℝ) ^ j ≤ ‖f x‖ ∧ ‖f x‖ < (2 : ℝ) ^ (j + 1)} from hx)]
    have ha : (2 : ℝ≥0∞) ^ j ≤ ‖f x‖ₑ := by
      rw [← ofReal_norm, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num)]
      exact ENNReal.ofReal_le_ofReal hx.1
    calc
      _ ≤ ‖f x‖ₑ ^ (p - 2) * ‖f x‖ₑ ^ (2 : ℝ) :=
        mul_le_mul' (ENNReal.rpow_le_rpow ha (by linarith)) le_rfl
      _ = ‖f x‖ₑ ^ p := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num)]
        congr 1
        ring
  · simp [amplitudePiece, hx]
theorem amplitudePiece_mixed_norm_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : Measurable f) (j : ℕ)
    {p : ℝ} (hp : 2 ≤ p) :
    ((2 : ℝ≥0∞) ^ j) ^ (p - 2) * (eLpNorm (amplitudePiece j f) 2 μ) ^ (2 : ℝ) ≤
      (eLpNorm f (ENNReal.ofReal p) μ) ^ p := by
  have hp₀ : 0 < p := by linarith
  have htwo : (eLpNorm (amplitudePiece j f) 2 μ) ^ (2 : ℝ) =
      ∫⁻ x, ‖amplitudePiece j f x‖ₑ ^ (2 : ℝ) ∂μ := by
    simpa using eLpNorm_rpow_eq_lintegral (p := 2) (by norm_num) (by simp)
      (measurable_amplitudePiece hf j).aestronglyMeasurable
  have hpow : (eLpNorm f (ENNReal.ofReal p) μ) ^ p = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
    simpa only [ENNReal.toReal_ofReal hp₀.le] using eLpNorm_rpow_eq_lintegral
      (ENNReal.ofReal_ne_zero_iff.mpr hp₀) ENNReal.ofReal_ne_top hf.aestronglyMeasurable
  rw [htwo, hpow]
  exact amplitudePiece_mixed_integral_le hf j hp
theorem integrable_amplitudePiece {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℂ} (hf : Measurable f) (j : ℕ) :
    Integrable (amplitudePiece j f) μ := by
  apply memLp_one_iff_integrable.mp
  refine ⟨(measurable_amplitudePiece hf j).aestronglyMeasurable, ?_⟩
  apply lt_of_le_of_lt (boundMomentE (μ := μ) (p := 1)
    (measurable_amplitudePiece hf j).aestronglyMeasurable
    (Filter.Eventually.of_forall (amplitudePiece_enorm_le f j)))
  simp only [ENNReal.toReal_one, inv_one, ENNReal.rpow_one, smul_eq_mul]
  exact ENNReal.mul_lt_top (by finiteness) (measure_lt_top _ _)
theorem integrable_amplitudeTruncation_one {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℂ} (hf : Measurable f) :
    Integrable (amplitudeTruncation 1 f) μ := by
  apply memLp_one_iff_integrable.mp
  refine ⟨(measurable_amplitudeTruncation hf 1).aestronglyMeasurable, ?_⟩
  apply lt_of_le_of_lt (boundMomentE (μ := μ) (p := 1)
    (measurable_amplitudeTruncation hf 1).aestronglyMeasurable
    (Filter.Eventually.of_forall (amplitudeTruncation_one_enorm_le f)))
  simp
theorem mixed_product_bound {K X Y A : ℝ≥0∞} {p : ℝ} (hp : 2 ≤ p)
    (hY : Y ≤ K * (2 * A)) :
    Y ^ (p - 2) * (K * X) ^ (2 : ℝ) ≤
      K ^ p * (2 : ℝ≥0∞) ^ (p - 2) * (A ^ (p - 2) * X ^ (2 : ℝ)) := by
  calc
    _ ≤ (K * (2 * A)) ^ (p - 2) * (K * X) ^ (2 : ℝ) :=
      mul_le_mul' (ENNReal.rpow_le_rpow hY (by linarith)) le_rfl
    _ = (K ^ (p - 2) * K ^ (2 : ℝ)) *
        (2 ^ (p - 2) * (A ^ (p - 2) * X ^ (2 : ℝ))) := by
      simp only [ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ p - 2),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      ac_rfl
    _ = _ := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num),
        sub_add_cancel]
      ac_rfl
section Periodic
noncomputable local instance amplitudeCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance amplitudeCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance amplitudeCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem projected_amplitudePiece_mixed_norm_le {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) {f : UnitAddTorus (Fin n) → ℂ} (hf : Measurable f)
    (j : ℕ) {p : ℝ} (hp : 2 ≤ p) :
    (eLpNorm (periodicHalfWave φ h 0 (amplitudePiece j f)) ⊤ volume) ^ (p - 2) *
      (eLpNorm (periodicHalfWave φ h 0 (amplitudePiece j f)) 2 volume) ^ (2 : ℝ) ≤
    (eLpNorm (𝓕⁻ φ) 1 volume) ^ p * (2 : ℝ≥0∞) ^ (p - 2) *
      (eLpNorm f (ENNReal.ofReal p) volume) ^ p := by
  let K := eLpNorm (𝓕⁻ φ) 1 volume
  have hi := integrable_amplitudePiece (μ := volume) hf j
  have htwo := periodic_cutoff_norm_bound hs hφ hz hh
    (measurable_amplitudePiece hf j) hi (p := 2) (by norm_num) (by simp)
  have htop := periodic_cutoff_top_norm_bound hs hφ hz hh
    (measurable_amplitudePiece hf j) hi (amplitudePiece_enorm_le f j)
  have htop' : eLpNorm (periodicHalfWave φ h 0 (amplitudePiece j f)) ⊤ volume ≤
      K * (2 * (2 : ℝ≥0∞) ^ j) := by simpa [K, pow_succ, mul_comm] using htop
  calc
    _ ≤ (eLpNorm (periodicHalfWave φ h 0 (amplitudePiece j f)) ⊤ volume) ^ (p - 2) *
        (K * eLpNorm (amplitudePiece j f) 2 volume) ^ (2 : ℝ) :=
      mul_le_mul' le_rfl (ENNReal.rpow_le_rpow htwo (by norm_num))
    _ ≤ K ^ p * (2 : ℝ≥0∞) ^ (p - 2) *
        (((2 : ℝ≥0∞) ^ j) ^ (p - 2) * (eLpNorm (amplitudePiece j f) 2 volume) ^ (2 : ℝ)) :=
      mixed_product_bound hp htop'
    _ ≤ _ := mul_le_mul' le_rfl (amplitudePiece_mixed_norm_le hf j hp)
theorem projected_lowAmplitude_mixed_norm_le {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) {f : UnitAddTorus (Fin n) → ℂ} (hf : Measurable f)
    {p : ℝ} (hp : 2 ≤ p) :
    (eLpNorm (periodicHalfWave φ h 0 (amplitudeTruncation 1 f)) ⊤ volume) ^ (p - 2) *
      (eLpNorm (periodicHalfWave φ h 0 (amplitudeTruncation 1 f)) 2 volume) ^ (2 : ℝ) ≤
      (eLpNorm (𝓕⁻ φ) 1 volume) ^ p := by
  let K := eLpNorm (𝓕⁻ φ) 1 volume
  have hi := integrable_amplitudeTruncation_one (μ := volume) hf
  have ht : eLpNorm (periodicHalfWave φ h 0 (amplitudeTruncation 1 f)) ⊤ volume ≤ K := by
    simpa only [mul_one] using periodic_cutoff_top_norm_bound hs hφ hz hh
      (measurable_amplitudeTruncation hf 1) hi (amplitudeTruncation_one_enorm_le f)
  have htwo : eLpNorm (periodicHalfWave φ h 0 (amplitudeTruncation 1 f)) 2 volume ≤ K := by
    have hb := periodic_cutoff_norm_bound hs hφ hz hh
      (measurable_amplitudeTruncation hf 1) hi (p := 2) (by norm_num) (by simp)
    calc
      _ ≤ K * eLpNorm (amplitudeTruncation 1 f) 2 volume := hb
      _ ≤ K * 1 := mul_le_mul' le_rfl (amplitudeTruncation_one_norm_le (μ := volume) hf 2)
      _ = K := mul_one K
  calc
    _ ≤ K ^ (p - 2) * K ^ (2 : ℝ) := mul_le_mul'
      (ENNReal.rpow_le_rpow ht (by linarith)) (ENNReal.rpow_le_rpow htwo (by norm_num))
    _ = _ := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num), sub_add_cancel]
end Periodic
end KakeyaSector.Analysis.Fourier.WavePackets
end
section
namespace KakeyaSector.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal FourierTransform
noncomputable local instance assemblyCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance assemblyCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance assemblyCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem periodicHalfWave_finset_symbol_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (φ : ι → EuclideanSpace ℝ (Fin n) → ℂ) (hs : ∀ i ∈ s, HasCompactSupport (φ i))
    {h : ℝ} (hh : 0 < h) (T : ℝ) (f : UnitAddTorus (Fin n) → ℂ) :
    periodicHalfWave (∑ i ∈ s, φ i) h T f = ∑ i ∈ s, periodicHalfWave (φ i) h T f := by
  funext x
  have ht := Summable.tsum_finsetSum (fun i hi => summable_periodicHalfWave (hs i hi) hh T f x)
  simpa only [periodicHalfWave, periodicSymbol, Finset.sum_apply, Finset.mul_sum,
    Finset.sum_mul] using ht
theorem mFourierCoeff_finset_input_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → UnitAddTorus (Fin n) → ℂ) (hf : ∀ i ∈ s, Integrable (f i)) (k : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff (∑ i ∈ s, f i) k =
      ∑ i ∈ s, UnitAddTorus.mFourierCoeff (f i) k := by
  simp only [UnitAddTorus.mFourierCoeff, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  exact integral_finsetSum s (fun i hi => integrable_mFourier_mul (hf i hi) (-k))
theorem periodicHalfWave_finset_input_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (f : ι → UnitAddTorus (Fin n) → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    periodicHalfWave φ h T (∑ i ∈ s, f i) = ∑ i ∈ s, periodicHalfWave φ h T (f i) := by
  funext x
  have ht := Summable.tsum_finsetSum (fun i (_ : i ∈ s) => summable_periodicHalfWave hs hh T (f i) x)
  simpa only [periodicHalfWave, mFourierCoeff_finset_input_sum s f hf,
    Finset.sum_apply, Finset.mul_sum, Finset.sum_mul] using ht
theorem periodicHalfWave_add_input {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) {f g : UnitAddTorus (Fin n) → ℂ}
    (hf : Integrable f) (hg : Integrable g) :
    periodicHalfWave φ h T (f + g) = periodicHalfWave φ h T f + periodicHalfWave φ h T g := by
  have hc (k : Fin n → ℤ) : UnitAddTorus.mFourierCoeff (f + g) k =
      UnitAddTorus.mFourierCoeff f k + UnitAddTorus.mFourierCoeff g k := by
    simp only [UnitAddTorus.mFourierCoeff, Pi.add_apply, smul_eq_mul, mul_add]
    exact integral_add (integrable_mFourier_mul hf (-k)) (integrable_mFourier_mul hg (-k))
  funext x
  simp only [periodicHalfWave, hc, mul_add, add_mul, Pi.add_apply]
  exact (summable_periodicHalfWave hs hh T f x).tsum_add (summable_periodicHalfWave hs hh T g x)
theorem periodicHalfWave_amplitude_decomposition {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Measurable f) (N : ℕ) (hN : ∀ x, ‖f x‖ < (2 : ℝ) ^ N) :
    periodicHalfWave φ h T f = periodicHalfWave φ h T (amplitudeTruncation 1 f) +
      ∑ j ∈ Finset.range N, periodicHalfWave φ h T (amplitudePiece j f) := by
  have hsum : Integrable (∑ j ∈ Finset.range N, amplitudePiece j f) := by
    convert (preTransparency := .instances) integrable_finsetSum (Finset.range N)
      (fun j _ => integrable_amplitudePiece (μ := volume) hf j) using 1
    ext x
    simp only [Finset.sum_apply]
  calc
    _ = periodicHalfWave φ h T (amplitudeTruncation 1 f +
        ∑ j ∈ Finset.range N, amplitudePiece j f) :=
      congrArg (periodicHalfWave φ h T) (amplitude_decomposition f N hN)
    _ = _ := by
      rw [periodicHalfWave_add_input hs hh T (integrable_amplitudeTruncation_one hf) hsum,
        periodicHalfWave_finset_input_sum _ hs hh T _ (fun j _ => integrable_amplitudePiece hf j)]
theorem periodic_amplitude_norm_bound {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    {h : ℝ} (hh : 0 < h) {f : UnitAddTorus (Fin n) → ℂ} (hf : Measurable f)
    (N : ℕ) (hN : ∀ x, ‖f x‖ < (2 : ℝ) ^ N)
    {μ : Measure (ℝ × UnitAddTorus (Fin n))} {p D : ℝ≥0∞} (hp : 1 ≤ p)
    (hlo : eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
      periodicHalfWave φ h q.1 (amplitudeTruncation 1 f) q.2) p μ ≤ D)
    (hhi : ∀ j < N, eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
      periodicHalfWave φ h q.1 (amplitudePiece j f) q.2) p μ ≤ D) :
    eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 f q.2) p μ ≤
      (N + 1 : ℝ≥0∞) * D := by
  have he : (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 f q.2) =
      (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 (amplitudeTruncation 1 f) q.2) +
      ∑ j ∈ Finset.range N, (fun q : ℝ × UnitAddTorus (Fin n) =>
        periodicHalfWave φ h q.1 (amplitudePiece j f) q.2) := by
    funext q
    rw [periodicHalfWave_amplitude_decomposition hs hh q.1 hf N hN]
    simp only [Pi.add_apply, Finset.sum_apply]
  rw [he]
  calc
    _ ≤ eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
          periodicHalfWave φ h q.1 (amplitudeTruncation 1 f) q.2) p μ +
        eLpNorm (∑ j ∈ Finset.range N, (fun q : ℝ × UnitAddTorus (Fin n) =>
          periodicHalfWave φ h q.1 (amplitudePiece j f) q.2)) p μ := eLpNorm_add_le
          (measurable_periodicHalfWave_spacetime φ h (amplitudeTruncation 1 f)).aestronglyMeasurable
          (Finset.aestronglyMeasurable_sum _ (fun j _ => (measurable_periodicHalfWave_spacetime φ h (amplitudePiece j f)).aestronglyMeasurable)) hp
    _ ≤ D + ∑ _j ∈ Finset.range N, D := add_le_add hlo
      ((eLpNorm_sum_le (fun j _ => (measurable_periodicHalfWave_spacetime φ h (amplitudePiece j f)).aestronglyMeasurable) hp).trans (Finset.sum_le_sum (fun j hj => hhi j (Finset.mem_range.mp hj))))
    _ = _ := by simp [nsmul_eq_mul, add_mul, add_comm]
theorem periodic_sector_amplitude_norm_bound {n : ℕ} {ι : Type*} (s : Finset ι)
    (φ : ι → EuclideanSpace ℝ (Fin n) → ℂ) (hs : ∀ i ∈ s, HasCompactSupport (φ i))
    {h : ℝ} (hh : 0 < h) {f : UnitAddTorus (Fin n) → ℂ} (hf : Measurable f)
    (N : ℕ) (hN : ∀ x, ‖f x‖ < (2 : ℝ) ^ N)
    {μ : Measure (ℝ × UnitAddTorus (Fin n))} {p D : ℝ≥0∞} (hp : 1 ≤ p)
    (hlo : ∀ i ∈ s, eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
      periodicHalfWave (φ i) h q.1 (amplitudeTruncation 1 f) q.2) p μ ≤ D)
    (hhi : ∀ i ∈ s, ∀ j < N, eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
      periodicHalfWave (φ i) h q.1 (amplitudePiece j f) q.2) p μ ≤ D) :
    eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
      periodicHalfWave (∑ i ∈ s, φ i) h q.1 f q.2) p μ ≤
      (s.card : ℝ≥0∞) * (N + 1 : ℝ≥0∞) * D := by
  have he : (fun q : ℝ × UnitAddTorus (Fin n) =>
      periodicHalfWave (∑ i ∈ s, φ i) h q.1 f q.2) =
      ∑ i ∈ s, (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave (φ i) h q.1 f q.2) := by
    funext q
    rw [periodicHalfWave_finset_symbol_sum s φ hs hh]
    simp only [Finset.sum_apply]
  rw [he]
  calc
    _ ≤ ∑ i ∈ s, eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
        periodicHalfWave (φ i) h q.1 f q.2) p μ := eLpNorm_sum_le (fun i _ => (measurable_periodicHalfWave_spacetime (φ i) h f).aestronglyMeasurable) hp
    _ ≤ ∑ _i ∈ s, (N + 1 : ℝ≥0∞) * D := Finset.sum_le_sum fun i hi =>
      periodic_amplitude_norm_bound (hs i hi) hh hf N hN hp (hlo i hi) (hhi i hi)
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]
end KakeyaSector.Analysis.Fourier.WavePackets
end
section
namespace KakeyaSector.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal FourierTransform ContDiff
noncomputable local instance restrictedCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance restrictedCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance restrictedCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem ennreal_le_root_mul_of_rpow_le {A R B : ℝ≥0∞} {p : ℝ} (hp : 0 < p)
    (h : A ^ p ≤ R * B ^ p) : A ≤ R ^ (1 / p) * B := by
  have hh := ENNReal.rpow_le_rpow h (le_of_lt (one_div_pos.mpr hp))
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt (one_div_pos.mpr hp)),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] using hh
theorem restricted_sector_amplitude_bounds {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) {f : UnitAddTorus (Fin n) → ℂ} (hf : Measurable f)
    {p : ℝ} (hp : 2 ≤ p) {R : ℝ≥0∞}
    {μ : Measure (ℝ × UnitAddTorus (Fin n))}
    (hr : ∀ g : UnitAddTorus (Fin n) → ℂ, Measurable g → Integrable g →
      (eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 g q.2)
        (.ofReal p) μ) ^ p ≤
      R * ((eLpNorm (periodicHalfWave φ h 0 g) ⊤ volume) ^ (p - 2) *
        (eLpNorm (periodicHalfWave φ h 0 g) 2 volume) ^ (2 : ℝ))) :
    let D := (R * (eLpNorm (𝓕⁻ φ) 1 volume) ^ p * (2 : ℝ≥0∞) ^ (p - 2)) ^ (1 / p) *
      max 1 (eLpNorm f (.ofReal p) volume)
    eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
      periodicHalfWave φ h q.1 (amplitudeTruncation 1 f) q.2) (.ofReal p) μ ≤ D ∧
    ∀ j, eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
      periodicHalfWave φ h q.1 (amplitudePiece j f) q.2) (.ofReal p) μ ≤ D := by
  dsimp only
  have hp0 : 0 < p := by linarith
  have h2 : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ (p - 2) := by
    simpa only [ENNReal.one_rpow] using ENNReal.rpow_le_rpow
      (show (1 : ℝ≥0∞) ≤ 2 by norm_num) (show 0 ≤ p - 2 by linarith)
  constructor
  · have hl := (hr _ (measurable_amplitudeTruncation hf 1)
      (integrable_amplitudeTruncation_one hf)).trans
      (mul_le_mul' le_rfl (projected_lowAmplitude_mixed_norm_le hs hφ hz hh hf hp))
    have hl' : (eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
        periodicHalfWave φ h q.1 (amplitudeTruncation 1 f) q.2) (.ofReal p) μ) ^ p ≤
        (R * (eLpNorm (𝓕⁻ φ) 1 volume) ^ p * (2 : ℝ≥0∞) ^ (p - 2)) * 1 ^ p := by
      simpa only [ENNReal.one_rpow, mul_one] using hl.trans
        (show R * (eLpNorm (𝓕⁻ φ) 1 volume) ^ p ≤
            R * (eLpNorm (𝓕⁻ φ) 1 volume) ^ p * (2 : ℝ≥0∞) ^ (p - 2) from
          le_mul_of_one_le_right' h2)
    exact (ennreal_le_root_mul_of_rpow_le hp0 hl').trans
      (mul_le_mul' le_rfl (le_max_left _ _))
  · intro j
    have hj := (hr _ (measurable_amplitudePiece hf j) (integrable_amplitudePiece hf j)).trans
      (mul_le_mul' le_rfl (projected_amplitudePiece_mixed_norm_le hs hφ hz hh hf j hp))
    have hj' : (eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
        periodicHalfWave φ h q.1 (amplitudePiece j f) q.2) (.ofReal p) μ) ^ p ≤
        (R * (eLpNorm (𝓕⁻ φ) 1 volume) ^ p * (2 : ℝ≥0∞) ^ (p - 2)) *
          (eLpNorm f (.ofReal p) volume) ^ p := by
      simpa only [mul_assoc] using hj
    exact (ennreal_le_root_mul_of_rpow_le hp0 hj').trans
      (mul_le_mul' le_rfl (le_max_right _ _))
theorem periodic_bound_of_restricted_sectors {n : ℕ} {ι : Type*} (s : Finset ι)
    (φ : ι → EuclideanSpace ℝ (Fin n) → ℂ)
    (hs : ∀ i ∈ s, HasCompactSupport (φ i))
    (hφ : ∀ i ∈ s, ContDiff ℝ ∞ (φ i))
    (hz : ∀ i ∈ s, (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport (φ i))
    {h : ℝ} (hh : 0 < h) {f : UnitAddTorus (Fin n) → ℂ} (hf : Measurable f)
    (N : ℕ) (hN : ∀ x, ‖f x‖ < (2 : ℝ) ^ N)
    {p : ℝ} (hp : 2 ≤ p) {R K : ℝ≥0∞}
    {μ : Measure (ℝ × UnitAddTorus (Fin n))}
    (hK : ∀ i ∈ s, eLpNorm (𝓕⁻ (φ i)) 1 volume ≤ K)
    (hr : ∀ i ∈ s, ∀ g : UnitAddTorus (Fin n) → ℂ, Measurable g → Integrable g →
      (eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave (φ i) h q.1 g q.2)
        (.ofReal p) μ) ^ p ≤
      R * ((eLpNorm (periodicHalfWave (φ i) h 0 g) ⊤ volume) ^ (p - 2) *
        (eLpNorm (periodicHalfWave (φ i) h 0 g) 2 volume) ^ (2 : ℝ))) :
    eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
      periodicHalfWave (∑ i ∈ s, φ i) h q.1 f q.2) (.ofReal p) μ ≤
      (s.card : ℝ≥0∞) * (N + 1 : ℝ≥0∞) *
        ((R * K ^ p * (2 : ℝ≥0∞) ^ (p - 2)) ^ (1 / p) *
          max 1 (eLpNorm f (.ofReal p) volume)) := by
  have hp0 : 0 < p := by linarith
  have hpc : (1 : ℝ≥0∞) ≤ .ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)
  have hm (i : ι) (hi : i ∈ s) :
      (R * (eLpNorm (𝓕⁻ (φ i)) 1 volume) ^ p * (2 : ℝ≥0∞) ^ (p - 2)) ^ (1 / p) *
          max 1 (eLpNorm f (.ofReal p) volume) ≤
      (R * K ^ p * (2 : ℝ≥0∞) ^ (p - 2)) ^ (1 / p) *
          max 1 (eLpNorm f (.ofReal p) volume) := by
    exact mul_le_mul' (ENNReal.rpow_le_rpow
      (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hK i hi) hp0.le)) le_rfl)
      (one_div_nonneg.mpr hp0.le)) le_rfl
  apply periodic_sector_amplitude_norm_bound s φ hs hh hf N hN hpc
  · intro i hi
    exact (restricted_sector_amplitude_bounds (hs i hi) (hφ i hi) (hz i hi) hh hf hp
      (hr i hi)).1.trans (hm i hi)
  · intro i hi j _
    exact ((restricted_sector_amplitude_bounds (hs i hi) (hφ i hi) (hz i hi) hh hf hp
      (hr i hi)).2 j).trans (hm i hi)
end KakeyaSector.Analysis.Fourier.WavePackets
end
section
open KakeyaSector.Analysis.Fourier.Wave
noncomputable section
namespace KakeyaSector.Analysis.Fourier.WavePackets
open Set _root_.MeasureTheory KakeyaSector.Analysis.Calculus.Current KakeyaSector.Analysis.PDE.Concentration
open scoped ENNReal
local instance sectorFromPDECircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance sectorFromPDECircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance sectorFromPDECircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
def SectorEstimate (n : ℕ) : Prop :=
  ∀ {K : Set (KakeyaSector.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hKpos : ∀ η ∈ K, 0 < KakeyaSector.Analysis.PDE.Concentration.gaussianFrequencyK η)
    (hKvel : ∀ η ∈ K, ‖KakeyaSector.Analysis.PDE.Concentration.gaussianVelocity η‖ ≤ 1 / 40) {A : ℝ} (hA : 0 ≤ A),
    ∃ C D h₀ : ℝ, 0 < C ∧ 1 ≤ D ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
        ∀ (R : Space (n + 2) ≃ₗᵢ[ℝ] Space (n + 2)) (φ : Space (n + 2) → ℂ),
          HasCompactSupport φ →
          (∀ ξ ∈ tsupport φ, (KakeyaSector.Analysis.PDE.Concentration.spatialFinIsometry (n + 1)).symm (R ξ) ∈ K) →
          (∀ ξ ∈ tsupport φ, Real.sqrt (KakeyaSector.Analysis.PDE.Concentration.packetLogScale D h) *
            ‖KakeyaSector.Analysis.PDE.Concentration.gaussianVelocity ((KakeyaSector.Analysis.PDE.Concentration.spatialFinIsometry (n + 1)).symm (R ξ))‖ ≤ A) →
          ∀ g : UnitAddTorus (Fin (n + 2)) → ℂ,
            let p : ℝ := 2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))
            eLpNorm (fun q : ℝ × UnitAddTorus (Fin (n + 2)) => periodicHalfWave φ h q.1 g q.2)
              (.ofReal p) (periodicSpacetimeMeasure (n + 2)) ^ p ≤
            ENNReal.ofReal (C * (1 + Real.log h⁻¹) ^ (p * (3 * ((n : ℝ) + 5) / 2))) *
              (eLpNorm (periodicHalfWave φ h 0 g) ⊤ volume ^ (p - 2) *
                eLpNorm (periodicHalfWave φ h 0 g) 2 volume ^ (2 : ℝ))
end KakeyaSector.Analysis.Fourier.WavePackets
end
end
section
open KakeyaSector.Analysis.Fourier.Wave
noncomputable section
namespace KakeyaSector.Analysis.Fourier.WavePackets
open Set _root_.MeasureTheory KakeyaSector.Analysis.Calculus.Current KakeyaSector.Analysis.PDE.Concentration
open scoped ENNReal ContDiff
local instance normalizedCriticalCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance normalizedCriticalCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance normalizedCriticalCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem normalized_periodic_critical_of_packet_solvability {n : ℕ}
    (hsolve : SectorEstimate n) {φ : Space (n + 2) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
        ∀ f : UnitAddTorus (Fin (n + 2)) → ℂ, Measurable f → Integrable f →
          let p : ℝ := 2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))
          eLpNorm f (.ofReal p) volume ≤ 1 →
          eLpNorm (fun q : ℝ × UnitAddTorus (Fin (n + 2)) => periodicHalfWave φ h q.1 f q.2)
            (.ofReal p) (periodicSpacetimeMeasure (n + 2)) ≤
              ENNReal.ofReal (C * (1 + Real.log h⁻¹) ^ (2 * (n + 2) + 5)) := by
  let p : ℝ := 2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))
  have hp : 2 ≤ p := by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have hh : 1 ≤ ((n : ℝ) + 2) / ((n : ℝ) + 1) := (le_div_iff₀ hn).mpr (by linarith)
    dsimp [p]
    linarith
  have hpe : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)
  obtain ⟨Cc, Ck, γ₀, K, hCc, hCk, hγ₀, hK, hKpos, hKvel, hpartition⟩ :=
    uniform_angular_partition hφ hc hz
  let A : ℝ := 4 * (n + 1 : ℕ) * γ₀
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨Cs, D, hs, hCs, hD, hhs, hhs1, hsector⟩ :=
    hsolve hK hKpos hKvel hA
  obtain ⟨ψ, B, Da, hψ, hcψ, hzψ, heψ, hB, hDa, hpre⟩ := uniform_preprojection hc hz
  let Craw : ℝ := Cc * (γ₀⁻¹) ^ (n + 1) * D ^ (((n + 1 : ℕ) : ℝ) / 2) * Da *
    (Cs * Ck ^ p * (2 : ℝ) ^ (p - 2)) ^ (1 / p) * B
  have hCraw : 0 ≤ Craw := by dsimp [Craw]; positivity
  refine ⟨Craw + 1, hs, by linarith, hhs, hhs1, ?_⟩
  intro h hh hsmall f hf hfi
  dsimp only
  intro hfn
  change eLpNorm f (.ofReal p) volume ≤ 1 at hfn
  change eLpNorm (fun q : ℝ × UnitAddTorus (Fin (n + 2)) => periodicHalfWave φ h q.1 f q.2)
    (.ofReal p) (periodicSpacetimeMeasure (n + 2)) ≤ _
  have hh1 : h ≤ 1 := hsmall.trans hhs1
  let L := KakeyaSector.Analysis.PDE.Concentration.packetLogScale D h
  let γ := logarithmicSectorWidth γ₀ L
  have hL1 : 1 ≤ L := one_le_packetLogScale hD hh hh1
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hγ := logarithmicSectorWidth_bounds hγ₀ hL1
  obtain ⟨I, hI, χ, R, hcard, hsum, hχ⟩ := hpartition γ hγ.1 hγ.2
  let : Fintype I := hI
  obtain ⟨N, hN, hNF⟩ := hpre h hh hh1
  obtain ⟨hFp, hFamp, hFpre⟩ := hNF (.ofReal p) hpe ENNReal.ofReal_ne_top f hf hfi hfn
  let F := periodicHalfWave ψ h 0 f
  have hF : Measurable F := by
    unfold F periodicHalfWave
    apply Measurable.tsum
    intro k
    exact (continuous_const.mul (UnitAddTorus.mFourier k).continuous).measurable
  have hχzero (i : I) : (0 : Space (n + 2)) ∉ tsupport (χ i) :=
    fun h0 => hz ((hχ i).2.2.1 h0)
  have hmix (i : I) (g : UnitAddTorus (Fin (n + 2)) → ℂ) :
      eLpNorm (fun q : ℝ × UnitAddTorus (Fin (n + 2)) => periodicHalfWave (χ i) h q.1 g q.2)
        (.ofReal p) (periodicSpacetimeMeasure (n + 2)) ^ p ≤
      ENNReal.ofReal (Cs * (1 + Real.log h⁻¹) ^ (p * (3 * ((n : ℝ) + 5) / 2))) *
        (eLpNorm (periodicHalfWave (χ i) h 0 g) ⊤ volume ^ (p - 2) *
          eLpNorm (periodicHalfWave (χ i) h 0 g) 2 volume ^ (2 : ℝ)) := by
    refine hsector h hh hsmall (R i) (χ i) (hχ i).2.1
      (fun ξ hξ => ((hχ i).2.2.2.2 ξ hξ).1) ?_ g
    intro ξ hξ
    have hv := ((hχ i).2.2.2.2 ξ hξ).2
    change Real.sqrt L * ‖KakeyaSector.Analysis.PDE.Concentration.gaussianVelocity ((KakeyaSector.Analysis.PDE.Concentration.spatialFinIsometry (n + 1)).symm (R i ξ))‖ ≤ A
    apply (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg L)).trans
    have hcancel := logarithmicSectorWidth_cancel (γ₀ := γ₀) hL
    change Real.sqrt L * γ = γ₀ at hcancel
    calc
      Real.sqrt L * (4 * ↑(n + 1) * γ) = (4 * ↑(n + 1)) * (Real.sqrt L * γ) := by ring
      _ = A := by rw [hcancel]
      _ ≤ A := le_rfl
  have hout := periodic_bound_of_restricted_sectors Finset.univ χ
    (fun i _ => (hχ i).2.1) (fun i _ => (hχ i).1) (fun i _ => hχzero i)
    hh hF N hFamp hp (fun i _ => (hχ i).2.2.2.1)
    (fun i _ g _ _ => hmix i g)
  have hsum' : (∑ i ∈ Finset.univ, χ i) = φ := by
    funext ξ
    simpa only [Finset.sum_apply] using congrFun hsum ξ
  rw [hsum'] at hout
  have houtput : (fun q : ℝ × UnitAddTorus (Fin (n + 2)) => periodicHalfWave φ h q.1 F q.2) =
      (fun q : ℝ × UnitAddTorus (Fin (n + 2)) => periodicHalfWave φ h q.1 f q.2) := by
    funext q
    exact congrFun (hFpre q.1) q.2
  rw [houtput] at hout
  have hcardE : ((Finset.univ : Finset I).card : ℝ≥0∞) ≤ ENNReal.ofReal (Cc * (γ⁻¹) ^ (n + 1)) := by
    simpa only [Finset.card_univ, ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hcard
  have hNE : (N + 1 : ℝ≥0∞) ≤ ENNReal.ofReal (Da * (1 + Real.log h⁻¹)) := by
    simpa only [ENNReal.ofReal_add (Nat.cast_nonneg N) zero_le_one,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hN
  have hFE : max 1 (eLpNorm F (.ofReal p) volume) ≤ ENNReal.ofReal B := by
    apply max_le _ hFp
    simpa using ENNReal.ofReal_le_ofReal hB
  apply hout.trans
  apply le_trans (mul_le_mul' (mul_le_mul' hcardE hNE) (mul_le_mul' le_rfl hFE))
  have hlog : 0 < 1 + Real.log h⁻¹ := by
    have := Real.log_nonneg ((one_le_inv₀ hh).mpr hh1)
    linarith
  have hfactors := assembled_log_factor (n + 1) hCc.le hDa.le hCs.le hCk
    (zero_le_one.trans hB) (zero_lt_one.trans_le hD) hγ₀ hp hlog
  have hexp : 2 * (n + 1) + 7 = 2 * (n + 2) + 5 := by omega
  have halpha : 3 * (((n + 1 : ℕ) : ℝ) + 4) / 2 = 3 * ((n : ℝ) + 5) / 2 := by push_cast; ring
  simp only [halpha, hexp] at hfactors
  change ENNReal.ofReal (Cc * (logarithmicSectorWidth γ₀ (D * (1 + Real.log h⁻¹)))⁻¹ ^ (n + 1)) *
    ENNReal.ofReal (Da * (1 + Real.log h⁻¹)) * _ ≤ _
  rw [hfactors]
  apply ENNReal.ofReal_le_ofReal
  change Craw * (1 + Real.log h⁻¹) ^ (2 * (n + 2) + 5) ≤ _
  exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hlog.le _)
end KakeyaSector.Analysis.Fourier.WavePackets
end
end
section
open KakeyaSector.Analysis.Fourier.Wave
noncomputable section
namespace KakeyaSector.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal
local instance homogeneityCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance homogeneityCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance homogeneityCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem periodicHalfWave_congr_ae {n : ℕ} (φ : Space n → ℂ) (h t : ℝ)
    {f g : UnitAddTorus (Fin n) → ℂ} (hfg : f =ᵐ[volume] g) :
    periodicHalfWave φ h t f = periodicHalfWave φ h t g := by
  funext x
  apply tsum_congr
  intro k
  have he : UnitAddTorus.mFourierCoeff f k = UnitAddTorus.mFourierCoeff g k := by
    apply integral_congr_ae
    filter_upwards [hfg] with y hy
    rw [hy]
  rw [he]
@[simp] theorem periodicHalfWave_zero {n : ℕ} (φ : Space n → ℂ) (h t : ℝ) :
    periodicHalfWave φ h t (0 : UnitAddTorus (Fin n) → ℂ) = 0 := by
  funext x
  simp [periodicHalfWave, UnitAddTorus.mFourierCoeff]
theorem periodicHalfWave_real_smul {n : ℕ} (φ : Space n → ℂ) (h t c : ℝ)
    (f : UnitAddTorus (Fin n) → ℂ) :
    periodicHalfWave φ h t (c • f) = c • periodicHalfWave φ h t f := by
  funext x
  have he (k : Fin n → ℤ) : UnitAddTorus.mFourierCoeff (c • f) k =
      c • UnitAddTorus.mFourierCoeff f k := by
    unfold UnitAddTorus.mFourierCoeff
    simp only [Pi.smul_apply, smul_comm (UnitAddTorus.mFourier (-k) _) c]
    exact integral_smul c _
  simp only [periodicHalfWave, he, Pi.smul_apply]
  simp only [mul_smul_comm, smul_mul_assoc, tsum_const_smul'']
theorem periodic_bound_of_normalized {n : ℕ} (φ : Space n → ℂ) (h : ℝ)
    (μ : Measure (ℝ × UnitAddTorus (Fin n))) {p C : ℝ≥0∞} (hp : p ≠ 0)
    (hbound : ∀ g : UnitAddTorus (Fin n) → ℂ, Measurable g → Integrable g →
      eLpNorm g p volume ≤ 1 →
      eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 g q.2) p μ ≤ C)
    (f : UnitAddTorus (Fin n) → ℂ) (hf : Measurable f) (hfi : Integrable f)
    (hfp : MemLp f p volume) :
    eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 f q.2) p μ ≤
      C * eLpNorm f p volume := by
  by_cases hz : eLpNorm f p volume = 0
  · have he := (eLpNorm_eq_zero_iff hfp.aestronglyMeasurable hp).mp hz
    have ht (t : ℝ) := periodicHalfWave_congr_ae φ h t he
    simp only [periodicHalfWave_zero] at ht
    simp [ht, hz]
  let c : ℝ := (eLpNorm f p volume).toReal
  have hc : 0 < c := ENNReal.toReal_pos hz hfp.eLpNorm_ne_top
  have hcE : ENNReal.ofReal c = eLpNorm f p volume :=
    ENNReal.ofReal_toReal hfp.eLpNorm_ne_top
  let g : UnitAddTorus (Fin n) → ℂ := c⁻¹ • f
  have hg : Measurable g := hf.const_smul _
  have hgi : Integrable g := hfi.smul _
  have hgn : eLpNorm g p volume ≤ 1 := by
    rw [show g = c⁻¹ • f from rfl, eLpNorm_const_smul]
    rw [Real.enorm_eq_ofReal (inv_nonneg.mpr hc.le),
      ENNReal.ofReal_inv_of_pos hc, hcE]
    exact (ENNReal.inv_mul_cancel hz hfp.eLpNorm_ne_top).le
  have hfg : f = c • g := by simp [g, smul_smul, hc.ne']
  have houtput : (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 f q.2) =
      c • (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 g q.2) := by
    funext q
    rw [hfg, periodicHalfWave_real_smul]
    rfl
  rw [houtput, eLpNorm_const_smul, Real.enorm_eq_ofReal hc.le, hcE]
  exact (mul_le_mul' le_rfl (hbound g hg hgi hgn)).trans_eq (mul_comm _ _)
end KakeyaSector.Analysis.Fourier.WavePackets
end
end
section
open KakeyaSector.Analysis.Fourier.Wave
namespace KakeyaSector.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal ContDiff
noncomputable local instance unitInst842_1 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance unitInst842_2 : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance unitInst842_3 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem one_le_criticalExponent {n : ℕ} (hn : 2 ≤ n) : 1 ≤ KakeyaSector.Analysis.Fourier.LocalSmoothing.criticalExponent n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold KakeyaSector.Analysis.Fourier.LocalSmoothing.criticalExponent
  apply (le_div_iff₀ (by linarith)).mpr
  linarith
end KakeyaSector.Analysis.Fourier.WavePackets
end
section
open KakeyaSector.Analysis.Fourier.Wave
noncomputable section
namespace KakeyaSector.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal ContDiff
local instance allScalesCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance allScalesCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance allScalesCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem periodicSpacetimeMeasure_univ (n : ℕ) : periodicSpacetimeMeasure n Set.univ = 1 := by
  norm_num [periodicSpacetimeMeasure, Measure.prod_apply, Real.volume_Icc]
theorem normalized_periodic_all_scales_of_packet_solvability {n : ℕ}
    (hsolve : SectorEstimate n) {φ : Space (n + 2) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ f : UnitAddTorus (Fin (n + 2)) → ℂ, Measurable f → Integrable f →
        eLpNorm f (.ofReal (KakeyaSector.Analysis.Fourier.LocalSmoothing.criticalExponent (n + 2))) volume ≤ 1 →
        eLpNorm (fun q : ℝ × UnitAddTorus (Fin (n + 2)) => periodicHalfWave φ h q.1 f q.2)
          (.ofReal (KakeyaSector.Analysis.Fourier.LocalSmoothing.criticalExponent (n + 2))) (periodicSpacetimeMeasure (n + 2)) ≤
            ENNReal.ofReal (C * (1 + Real.log h⁻¹) ^ (2 * (n + 2) + 5)) := by
  obtain ⟨Cs, h₀, hCs, hh₀, hh₀1, hsmall⟩ :=
    normalized_periodic_critical_of_packet_solvability hsolve hφ hc hz
  obtain ⟨Cb, hCb, hlarge⟩ := periodic_coarse_bernstein_normalized hφ.continuous hc
  let B := Cb * (h₀⁻¹) ^ (n + 2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨Cs + B, by linarith, ?_⟩
  intro h hh hh1 f hf hfi hfn
  have hlog : 1 ≤ 1 + Real.log h⁻¹ := by
    have := Real.log_nonneg ((one_le_inv₀ hh).mpr hh1)
    linarith
  have hpow : 1 ≤ (1 + Real.log h⁻¹) ^ (2 * (n + 2) + 5) := one_le_pow₀ hlog
  by_cases hhs : h ≤ h₀
  · have hp : KakeyaSector.Analysis.Fourier.LocalSmoothing.criticalExponent (n + 2) = 2 * (((n : ℝ) + 2) / ((n : ℝ) + 1)) := by
      unfold KakeyaSector.Analysis.Fourier.LocalSmoothing.criticalExponent
      push_cast
      ring
    rw [hp] at hfn ⊢
    exact (hsmall h hh hhs f hf hfi hfn).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  · have hp : (1 : ℝ≥0∞) ≤ .ofReal (KakeyaSector.Analysis.Fourier.LocalSmoothing.criticalExponent (n + 2)) := by
      simpa using ENNReal.ofReal_le_ofReal (one_le_criticalExponent (n := n + 2) (by omega))
    have hpoint (q : ℝ × UnitAddTorus (Fin (n + 2))) :
        ‖periodicHalfWave φ h q.1 f q.2‖ ≤ B := by
      apply (hlarge h hh hh1 _ hp f hfi hfn q.1 q.2).trans
      apply mul_le_mul_of_nonneg_left _ hCb.le
      exact pow_le_pow_left₀ (by positivity) ((inv_le_inv₀ hh hh₀).mpr (le_of_not_ge hhs)) _
    have hout := boundMoment
      (p := ENNReal.ofReal (KakeyaSector.Analysis.Fourier.LocalSmoothing.criticalExponent (n + 2)))
      (μ := periodicSpacetimeMeasure (n + 2))
      (measurable_periodicHalfWave_spacetime φ h f).aestronglyMeasurable
      (Filter.Eventually.of_forall hpoint)
    rw [periodicSpacetimeMeasure_univ, ENNReal.one_rpow, one_mul] at hout
    apply hout.trans (ENNReal.ofReal_le_ofReal _)
    nlinarith [mul_nonneg hB (sub_nonneg.mpr hpow)]
theorem periodic_critical_of_packet_solvability {n : ℕ}
    (hsolve : SectorEstimate n) {φ : Space (n + 2) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ f : UnitAddTorus (Fin (n + 2)) → ℂ, Measurable f →
        MemLp f (.ofReal (KakeyaSector.Analysis.Fourier.LocalSmoothing.criticalExponent (n + 2))) volume →
        eLpNorm (fun q : ℝ × UnitAddTorus (Fin (n + 2)) => periodicHalfWave φ h q.1 f q.2)
          (.ofReal (KakeyaSector.Analysis.Fourier.LocalSmoothing.criticalExponent (n + 2))) (periodicSpacetimeMeasure (n + 2)) ≤
            ENNReal.ofReal (C * (1 + Real.log h⁻¹) ^ (2 * (n + 2) + 5)) *
              eLpNorm f (.ofReal (KakeyaSector.Analysis.Fourier.LocalSmoothing.criticalExponent (n + 2))) volume := by
  obtain ⟨C, hC, hbound⟩ := normalized_periodic_all_scales_of_packet_solvability hsolve hφ hc hz
  refine ⟨C, hC, ?_⟩
  intro h hh hh1 f hf hfp
  have hp : (1 : ℝ≥0∞) ≤ .ofReal (KakeyaSector.Analysis.Fourier.LocalSmoothing.criticalExponent (n + 2)) := by
    simpa using ENNReal.ofReal_le_ofReal (one_le_criticalExponent (n := n + 2) (by omega))
  exact periodic_bound_of_normalized φ h _ (ne_of_gt (lt_of_lt_of_le zero_lt_one hp))
    (hbound h hh hh1) f hf (hfp.integrable hp) hfp
end KakeyaSector.Analysis.Fourier.WavePackets
end
end

section
namespace KakeyaTransfer.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped RealInnerProductSpace ContDiff
theorem hasLineDerivAt_euclidean_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ξ v : E) (hξ : ξ ≠ 0) :
    HasLineDerivAt ℝ (fun y : E => ‖y‖) (⟪ξ, v⟫ / ‖ξ‖) ξ v := by
  have hline : HasDerivAt (fun t : ℝ => ξ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ξ
  have hnorm := hline.norm_sq
  have hsqrt := hnorm.sqrt (by simp [hξ])
  change HasDerivAt (fun t : ℝ => ‖ξ + t • v‖) _ 0
  convert (preTransparency := .instances) hsqrt using 1
  · ext t
    simp
  · simp
    ring
noncomputable def euclideanWavePhase {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : E) (T : ℝ) (ξ : E) : ℝ :=
  ⟪X, ξ⟫ - T * ‖ξ‖
theorem hasLineDerivAt_euclideanWavePhase {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X ξ v : E) (T : ℝ) (hξ : ξ ≠ 0) :
    HasLineDerivAt ℝ (euclideanWavePhase X T)
      (⟪X, v⟫ - T * (⟪ξ, v⟫ / ‖ξ‖)) ξ v := by
  have hline : HasDerivAt (fun t : ℝ => ξ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ξ
  have hi := (innerSL ℝ X).hasFDerivAt.comp_hasDerivAt 0 hline
  have hn := hasLineDerivAt_euclidean_norm ξ v hξ
  change HasDerivAt (fun t : ℝ => ‖ξ + t • v‖) _ 0 at hn
  change HasDerivAt (fun t : ℝ => ⟪X, ξ + t • v⟫ - T * ‖ξ + t • v‖) _ 0
  exact hi.sub (hn.const_mul T)
noncomputable def oscillation {E : Type*} (φ : E → ℝ) (h : ℝ) (x : E) : ℂ :=
  Complex.exp (((φ x / h : ℝ) : ℂ) * Complex.I)
theorem continuous_oscillation {E : Type*} [TopologicalSpace E]
    {φ : E → ℝ} (hφ : Continuous φ) (h : ℝ) : Continuous (oscillation φ h) := by
  unfold oscillation
  fun_prop
theorem norm_oscillation {E : Type*} (φ : E → ℝ) (h : ℝ) (x : E) :
    ‖oscillation φ h x‖ = 1 := by
  simp [oscillation, Complex.norm_exp]
theorem hasLineDerivAt_oscillation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} {d h : ℝ} {x v : E}
    (hφ : HasLineDerivAt ℝ φ d x v) :
    HasLineDerivAt ℝ (oscillation φ h)
      ((Complex.I / (h : ℂ)) * (d : ℂ) * oscillation φ h x) x v := by
  change HasDerivAt (fun t : ℝ => oscillation φ h (x + t • v)) _ 0
  change HasDerivAt (fun t : ℝ => φ (x + t • v)) d 0 at hφ
  convert (preTransparency := .instances) ((hφ.div_const h).ofReal_comp.mul_const Complex.I).cexp using 1
  · ext t
    rfl
  · simp [oscillation, Complex.ofReal_div]
    ring
theorem oscillatory_integration_by_parts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {φ d : E → ℝ} {b b' : E → ℂ} {h : ℝ} (hh : h ≠ 0) (v : E)
    (hφ : ∀ x ∈ tsupport b, HasLineDerivAt ℝ φ (d x) x v)
    (hb : ∀ x, HasLineDerivAt ℝ b (b' x) x v)
    (hint : Integrable (fun x => oscillation φ h x * ((d x : ℂ) * b x)) μ)
    (hint' : Integrable (fun x => oscillation φ h x * b' x) μ)
    (hintb : Integrable (fun x => oscillation φ h x * b x) μ) :
    (∫ x, oscillation φ h x * ((d x : ℂ) * b x) ∂μ) =
      Complex.I * (h : ℂ) * ∫ x, oscillation φ h x * b' x ∂μ := by
  have hleft : Integrable
      (fun x => ((Complex.I / (h : ℂ)) * (d x : ℂ) * oscillation φ h x) * b x) μ := by
    convert (preTransparency := .instances) hint.const_mul (Complex.I / (h : ℂ)) using 1
    ext x
    ring
  have hi := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℂ) hleft hint' hintb
    (fun x hx => hasLineDerivAt_oscillation (hφ x hx)) (fun x _ => hb x)
  change (∫ x, oscillation φ h x * b' x ∂μ) =
    -(∫ x, ((Complex.I / (h : ℂ)) * (d x : ℂ) * oscillation φ h x) * b x ∂μ) at hi
  have hi' : (∫ x, oscillation φ h x * b' x ∂μ) =
      -(Complex.I / (h : ℂ) * ∫ x, oscillation φ h x * ((d x : ℂ) * b x) ∂μ) := by
    rw [← integral_const_mul]
    convert (preTransparency := .instances) hi using 2
    congr 1
    ext x
    ring
  rw [hi']
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  field_simp
  simp [Complex.I_sq]
theorem iterated_oscillatory_integration_by_parts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {φ d : E → ℝ} {a b : ℕ → E → ℂ} {h : ℝ} (hh : h ≠ 0) (v : E) (N : ℕ)
    (hφ : ∀ k < N, ∀ x ∈ tsupport (b k), HasLineDerivAt ℝ φ (d x) x v)
    (hb : ∀ k < N, ∀ x, HasLineDerivAt ℝ (b k) (a (k + 1) x) x v)
    (ha : ∀ k < N, ∀ x, a k x = (d x : ℂ) * b k x)
    (hinta : ∀ k ≤ N, Integrable (fun x => oscillation φ h x * a k x) μ)
    (hintb : ∀ k < N, Integrable (fun x => oscillation φ h x * b k x) μ) :
    (∫ x, oscillation φ h x * a 0 x ∂μ) =
      (Complex.I * (h : ℂ)) ^ N * ∫ x, oscillation φ h x * a N x ∂μ := by
  have step (k : ℕ) (hk : k < N) :
      (∫ x, oscillation φ h x * a k x ∂μ) =
        Complex.I * (h : ℂ) * ∫ x, oscillation φ h x * a (k + 1) x ∂μ := by
    have hi := oscillatory_integration_by_parts hh v (hφ k hk) (hb k hk)
      (by simpa only [← ha k hk] using hinta k hk.le)
      (hinta (k + 1) hk) (hintb k hk)
    simpa only [← ha k hk] using hi
  have induction_step : ∀ k, k ≤ N →
      (∫ x, oscillation φ h x * a 0 x ∂μ) =
        (Complex.I * (h : ℂ)) ^ k * ∫ x, oscillation φ h x * a k x ∂μ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [ih (Nat.le_of_succ_le hk), step k hk, pow_succ]
      ring
  exact induction_step N le_rfl
theorem norm_integral_oscillation_mul_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {φ d : E → ℝ} {a b : ℕ → E → ℂ} {h : ℝ} (hh : 0 < h) (v : E) (N : ℕ)
    (hφ : ∀ k < N, ∀ x ∈ tsupport (b k), HasLineDerivAt ℝ φ (d x) x v)
    (hb : ∀ k < N, ∀ x, HasLineDerivAt ℝ (b k) (a (k + 1) x) x v)
    (ha : ∀ k < N, ∀ x, a k x = (d x : ℂ) * b k x)
    (hinta : ∀ k ≤ N, Integrable (fun x => oscillation φ h x * a k x) μ)
    (hintb : ∀ k < N, Integrable (fun x => oscillation φ h x * b k x) μ) :
    ‖∫ x, oscillation φ h x * a 0 x ∂μ‖ ≤ h ^ N * ∫ x, ‖a N x‖ ∂μ := by
  rw [iterated_oscillatory_integration_by_parts hh.ne' v N hφ hb ha hinta hintb]
  simp only [norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hh]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hh.le _)
  simpa only [norm_mul, norm_oscillation, one_mul] using
    norm_integral_le_integral_norm (fun x => oscillation φ h x * a N x)
noncomputable def quotientAmplitude {E : Type*} (d : E → ℂ) (a : E → ℂ) : E → ℂ :=
  fun ξ => a ξ / d ξ
theorem tsupport_quotientAmplitude_subset {E : Type*} [TopologicalSpace E]
    (d a : E → ℂ) : tsupport (quotientAmplitude d a) ⊆ tsupport a := by
  unfold quotientAmplitude
  simp_rw [div_eq_mul_inv]
  exact tsupport_mul_subset_left
end KakeyaTransfer.Analysis.Fourier.WavePackets
end
section
namespace KakeyaTransfer.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped RealInnerProductSpace ContDiff
section JointAmplitudes
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable def jointAmplitudeStep (d : P × E → ℂ) (v : P → E)
    (a : P × E → ℂ) (q : P × E) : ℂ :=
  fderiv ℝ (quotientAmplitude d a) q (0, v q.1)
theorem tsupport_jointAmplitudeStep_subset (d : P × E → ℂ) (v : P → E)
    (a : P × E → ℂ) : tsupport (jointAmplitudeStep d v a) ⊆ tsupport a := by
  apply (show tsupport (jointAmplitudeStep d v a) ⊆ tsupport (quotientAmplitude d a) from ?_).trans
    (tsupport_quotientAmplitude_subset d a)
  apply closure_minimal ?_ (isClosed_tsupport _)
  intro q hq
  by_contra h
  have hz := fderiv_of_notMem_tsupport ℝ h
  exact hq (by simp [jointAmplitudeStep, hz])
theorem joint_quotient_contDiffOn {U : Set P} (hU : IsOpen U)
    {S : Set E} {a d : P × E → ℂ}
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ Set.univ))
    (hs : tsupport a ⊆ Set.univ ×ˢ S)
    (hd : ∀ q ∈ U ×ˢ S, ContDiffAt ℝ ∞ d q)
    (hd₀ : ∀ q ∈ U ×ˢ S, d q ≠ 0) :
    ContDiffOn ℝ ∞ (quotientAmplitude d a) (U ×ˢ Set.univ) := by
  intro q hq
  apply ContDiffAt.contDiffWithinAt
  by_cases hqs : q.2 ∈ S
  · have haq : ContDiffAt ℝ ∞ a q := ha.contDiffAt ((hU.prod isOpen_univ).mem_nhds hq)
    unfold quotientAmplitude
    simp_rw [div_eq_mul_inv]
    exact haq.mul ((hd q ⟨hq.1, hqs⟩).inv (hd₀ q ⟨hq.1, hqs⟩))
  · have hqz : q ∉ tsupport (quotientAmplitude d a) := by
      intro h
      exact hqs (hs (tsupport_quotientAmplitude_subset d a h)).2
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hqz)
theorem jointAmplitudeStep_contDiffOn {U : Set P} (hU : IsOpen U)
    {S : Set E} {a d : P × E → ℂ} {v : P → E}
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ Set.univ)) (hv : ContDiff ℝ ∞ v)
    (hs : tsupport a ⊆ Set.univ ×ˢ S)
    (hd : ∀ q ∈ U ×ˢ S, ContDiffAt ℝ ∞ d q)
    (hd₀ : ∀ q ∈ U ×ˢ S, d q ≠ 0) :
    ContDiffOn ℝ ∞ (jointAmplitudeStep d v a) (U ×ˢ Set.univ) := by
  have hq := joint_quotient_contDiffOn hU ha hs hd hd₀
  apply (hq.fderiv_of_isOpen (hU.prod isOpen_univ) (by simp)).clm_apply
  exact (contDiff_const.prodMk (hv.comp contDiff_fst)).contDiffOn
noncomputable def jointAmplitude (d : P × E → ℂ) (v : P → E)
    (a : P × E → ℂ) : ℕ → P × E → ℂ
  | 0 => a
  | k + 1 => jointAmplitudeStep d v (jointAmplitude d v a k)
theorem jointAmplitude_regular {U : Set P} (hU : IsOpen U)
    {S : Set E} {a d : P × E → ℂ} {v : P → E}
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ Set.univ)) (hv : ContDiff ℝ ∞ v)
    (hs : tsupport a ⊆ Set.univ ×ˢ S)
    (hd : ∀ q ∈ U ×ˢ S, ContDiffAt ℝ ∞ d q)
    (hd₀ : ∀ q ∈ U ×ˢ S, d q ≠ 0) (k : ℕ) :
    ContDiffOn ℝ ∞ (jointAmplitude d v a k) (U ×ˢ Set.univ) ∧
      tsupport (jointAmplitude d v a k) ⊆ Set.univ ×ˢ S := by
  induction k with
  | zero => exact ⟨ha, hs⟩
  | succ k ih =>
    exact ⟨jointAmplitudeStep_contDiffOn hU ih.1 hv ih.2 hd hd₀,
      (tsupport_jointAmplitudeStep_subset d v _).trans ih.2⟩
theorem contDiff_slice {U : Set P} (hU : IsOpen U) {a : P × E → ℂ}
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ Set.univ)) {p : P} (hp : p ∈ U) :
    ContDiff ℝ ∞ (fun ξ => a (p, ξ)) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  exact (ha.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩)).comp ξ
    (contDiffAt_const.prodMk contDiffAt_id)
omit [NormedSpace ℝ P] [NormedSpace ℝ E] in
theorem tsupport_slice_subset {S : Set E} (hS : IsClosed S) {a : P × E → ℂ}
    (ha : tsupport a ⊆ Set.univ ×ˢ S) (p : P) :
    tsupport (fun ξ => a (p, ξ)) ⊆ S := by
  apply closure_minimal ?_ hS
  intro ξ hξ
  exact (ha (subset_tsupport _ hξ)).2
end JointAmplitudes
theorem integral_norm_le_of_compact_support_bound
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [T2Space E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {S : Set E} (hS : IsCompact S)
    {f : E → ℂ} (hf : Function.support f ⊆ S) {C : ℝ}
    (hC : ∀ ξ ∈ S, ‖f ξ‖ ≤ C) : (∫ ξ, ‖f ξ‖ ∂μ) ≤ C * μ.real S := by
  have heq : (∫ ξ, ‖f ξ‖ ∂μ) = ∫ ξ in S, ‖f ξ‖ ∂μ := by
    rw [← integral_indicator hS.measurableSet]
    congr 1
    ext ξ
    by_cases hξ : ξ ∈ S
    · simp [hξ]
    · have hz : f ξ = 0 := by
        by_contra hn
        exact hξ (hf hn)
      simp [hξ, hz]
  rw [heq]
  have hb := norm_setIntegral_le_of_norm_le_const_ae' (μ := μ) (s := S) (f := fun ξ => ‖f ξ‖)
    hS.measure_lt_top (Filter.Eventually.of_forall fun ξ hξ => by simpa using hC ξ hξ)
  have hn : 0 ≤ ∫ ξ in S, ‖f ξ‖ ∂μ := integral_nonneg (fun ξ => norm_nonneg (f ξ))
  simpa only [Real.norm_eq_abs, abs_of_nonneg hn] using hb
theorem uniform_rapid_decay_of_nonstationary_phase
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {U K : Set P} {S : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hS : IsCompact S) {φ : P → E → ℝ} {d : P × E → ℝ} {v : P → E} {a : E → ℂ}
    (hφc : ∀ p ∈ U, Continuous (φ p)) (hv : ContDiff ℝ ∞ v)
    (hφ : ∀ p ∈ U, ∀ ξ ∈ S, HasLineDerivAt ℝ (φ p) (d (p, ξ)) ξ (v p))
    (hd : ∀ q ∈ U ×ˢ S, ContDiffAt ℝ ∞ (fun q => (d q : ℂ)) q)
    (hd₀ : ∀ q ∈ U ×ˢ S, d q ≠ 0)
    (ha : ContDiff ℝ ∞ a) (hs : tsupport a ⊆ S) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ h : ℝ, 0 < h →
      ‖∫ ξ, oscillation (φ p) h ξ * a ξ ∂μ‖ ≤ h ^ N * C := by
  let A := jointAmplitude (fun q => (d q : ℂ)) v (fun q : P × E => a q.2)
  let B := fun k => quotientAmplitude (fun q => (d q : ℂ)) (A k)
  have hdn : ∀ q ∈ U ×ˢ S, (d q : ℂ) ≠ 0 := by
    intro q hq
    exact_mod_cast hd₀ q hq
  have hstart : tsupport (fun q : P × E => a q.2) ⊆ Set.univ ×ˢ S := by
    intro q hq
    exact ⟨trivial, hs (tsupport_comp_subset_preimage a continuous_snd hq)⟩
  have hA (k : ℕ) : ContDiffOn ℝ ∞ (A k) (U ×ˢ Set.univ) ∧
      tsupport (A k) ⊆ Set.univ ×ˢ S :=
    jointAmplitude_regular hU (ha.comp contDiff_snd).contDiffOn hv hstart hd hdn k
  have hB (k : ℕ) : ContDiffOn ℝ ∞ (B k) (U ×ˢ Set.univ) ∧
      tsupport (B k) ⊆ Set.univ ×ˢ S :=
    ⟨joint_quotient_contDiffOn hU (hA k).1 (hA k).2 hd hdn,
      (tsupport_quotientAmplitude_subset _ _).trans (hA k).2⟩
  have hcont : ContinuousOn (A N) (K ×ˢ S) :=
    (hA N).1.continuousOn.mono (fun q hq => ⟨hKU hq.1, trivial⟩)
  obtain ⟨C, hCp, hC⟩ := ((hK.prod hS).image_of_continuousOn hcont).isBounded.exists_pos_norm_le
  refine ⟨C * μ.real S, mul_nonneg hCp.le ENNReal.toReal_nonneg, ?_⟩
  intro p hp h hh
  have hpU := hKU hp
  have hslice (k : ℕ) : tsupport (fun ξ => A k (p, ξ)) ⊆ S :=
    tsupport_slice_subset hS.isClosed (hA k).2 p
  have hbslice (k : ℕ) : tsupport (fun ξ => B k (p, ξ)) ⊆ S :=
    tsupport_slice_subset hS.isClosed (hB k).2 p
  have hdecay : ‖∫ ξ, oscillation (φ p) h ξ * a ξ ∂μ‖ ≤
      h ^ N * ∫ ξ, ‖A N (p, ξ)‖ ∂μ := by
    apply norm_integral_oscillation_mul_le (a := fun k ξ => A k (p, ξ))
      (b := fun k ξ => B k (p, ξ)) (d := fun ξ => d (p, ξ)) hh (v p) N
    · intro k _ ξ hξ
      exact hφ p hpU ξ (hbslice k hξ)
    · intro k _ ξ
      have hdiff := ((hB k).1.contDiffAt
        ((hU.prod isOpen_univ).mem_nhds (show (p, ξ) ∈ U ×ˢ Set.univ from ⟨hpU, trivial⟩))).differentiableAt (by simp)
      simpa [HasLineDerivAt, A, jointAmplitude, jointAmplitudeStep] using
        hdiff.hasFDerivAt.hasLineDerivAt (0, v p)
    · intro k _ ξ
      dsimp [B, quotientAmplitude]
      by_cases hξ : ξ ∈ S
      · field_simp [hdn (p, ξ) ⟨hpU, hξ⟩]
      · have hz : A k (p, ξ) = 0 := image_eq_zero_of_notMem_tsupport
          (fun hmem => hξ ((hA k).2 hmem).2)
        simp [hz]
    · intro k _
      have hsa : HasCompactSupport (fun ξ => A k (p, ξ)) :=
        hS.of_isClosed_subset (isClosed_tsupport _) (hslice k)
      exact ((continuous_oscillation (hφc p hpU) h).mul
        (contDiff_slice hU (hA k).1 hpU).continuous).integrable_of_hasCompactSupport
        hsa.mul_left
    · intro k _
      have hsb : HasCompactSupport (fun ξ => B k (p, ξ)) :=
        hS.of_isClosed_subset (isClosed_tsupport _) (hbslice k)
      exact ((continuous_oscillation (hφc p hpU) h).mul
        (contDiff_slice hU (hB k).1 hpU).continuous).integrable_of_hasCompactSupport
        hsb.mul_left
  apply hdecay.trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hh.le N)
  apply integral_norm_le_of_compact_support_bound hS
    (subset_trans (subset_tsupport _) (hslice N))
  intro ξ hξ
  exact hC _ ⟨(p, ξ), ⟨hp, hξ⟩, rfl⟩
section WaveParameters
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def waveParameterDomain : Set (E × ℝ) :=
  {p | (3 : ℝ) / 4 < ‖p.1‖ ∧ |p.2| < (7 : ℝ) / 10}
def waveParameterCompact : Set (E × ℝ) :=
  Metric.sphere 0 1 ×ˢ Set.Icc 0 ((2 : ℝ) / 3)
noncomputable def jointWaveSlope (q : (E × ℝ) × E) : ℝ :=
  ‖q.1.1‖ ^ 2 - q.1.2 * (⟪q.2, q.1.1⟫ / ‖q.2‖)
omit [InnerProductSpace ℝ E] in
theorem isOpen_waveParameterDomain : IsOpen (waveParameterDomain (E := E)) := by
  apply (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).inter
  exact isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
omit [InnerProductSpace ℝ E] in
theorem waveParameterCompact_subset_domain :
    waveParameterCompact (E := E) ⊆ waveParameterDomain := by
  intro p hp
  have hn : ‖p.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp.1
  change (3 : ℝ) / 4 < ‖p.1‖ ∧ |p.2| < (7 : ℝ) / 10
  rw [hn, abs_of_nonneg hp.2.1]
  constructor <;> linarith [hp.2.2]
theorem jointWaveSlope_pos {p : E × ℝ} (hp : p ∈ waveParameterDomain) (ξ : E) :
    0 < jointWaveSlope (p, ξ) := by
  have hr : |⟪ξ, p.1⟫ / ‖ξ‖| ≤ ‖p.1‖ := by
    by_cases hz : ξ = 0
    · simp [hz]
    · rw [abs_div, abs_of_pos (norm_pos_iff.mpr hz)]
      apply (div_le_iff₀ (norm_pos_iff.mpr hz)).mpr
      simpa only [mul_comm] using abs_real_inner_le_norm ξ p.1
  have hm := mul_le_mul_of_nonneg_left hr (abs_nonneg p.2)
  have ht : p.2 * (⟪ξ, p.1⟫ / ‖ξ‖) ≤ |p.2| * ‖p.1‖ := by
    calc
      _ ≤ |p.2 * (⟪ξ, p.1⟫ / ‖ξ‖)| := le_abs_self _
      _ ≤ _ := by simpa only [abs_mul] using hm
  have hn : 0 < ‖p.1‖ := by have := hp.1; linarith
  have hd : |p.2| < ‖p.1‖ := by have := hp.1; have := hp.2; linarith
  have hprod := mul_lt_mul_of_pos_right hd hn
  dsimp [jointWaveSlope]
  nlinarith
theorem jointWaveSlope_contDiffAt {q : (E × ℝ) × E} (hq : q.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q => (jointWaveSlope q : ℂ)) q := by
  have hw : ContDiffAt ℝ ∞ (fun q : (E × ℝ) × E => q.1.1) q := contDiffAt_fst.fst
  have ht : ContDiffAt ℝ ∞ (fun q : (E × ℝ) × E => q.1.2) q := contDiffAt_fst.snd
  have hξ : ContDiffAt ℝ ∞ (fun q : (E × ℝ) × E => q.2) q := contDiffAt_snd
  have hn := (contDiffAt_norm ℝ hq).comp q hξ
  have hs : ContDiffAt ℝ ∞ jointWaveSlope q :=
    (hw.norm_sq ℝ).sub (ht.mul ((hξ.inner ℝ hw).div hn (norm_ne_zero_iff.mpr hq)))
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp q hs
theorem uniform_normalized_wave_decay [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {a : E → ℂ} (ha : ContDiff ℝ ∞ a) (hzero : (0 : E) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (omega : E) (t : ℝ), ‖omega‖ = 1 → 0 ≤ t → t ≤ (2 : ℝ) / 3 →
      ∀ h : ℝ, 0 < h →
        ‖∫ ξ, oscillation (euclideanWavePhase omega t) h ξ * a ξ ∂μ‖ ≤ h ^ N * C := by
  have hk : IsCompact (waveParameterCompact (E := E)) :=
    (isCompact_sphere 0 1).prod isCompact_Icc
  obtain ⟨C, hC, hb⟩ := uniform_rapid_decay_of_nonstationary_phase
    (μ := μ) (φ := fun p => euclideanWavePhase p.1 p.2) (d := jointWaveSlope)
    (v := fun p : E × ℝ => p.1) isOpen_waveParameterDomain hk
    waveParameterCompact_subset_domain hs
    (by intro p _; unfold euclideanWavePhase; fun_prop) contDiff_fst
    (by
      intro p _ ξ hξ
      have hξ₀ : ξ ≠ 0 := by intro hz; exact hzero (hz ▸ hξ)
      simpa only [jointWaveSlope, real_inner_self_eq_norm_sq] using
        hasLineDerivAt_euclideanWavePhase p.1 ξ p.1 p.2 hξ₀)
    (by
      intro q hq
      apply jointWaveSlope_contDiffAt
      intro hz
      exact hzero (hz ▸ hq.2))
    (by intro q hq; exact (jointWaveSlope_pos hq.1 q.2).ne') ha (Set.Subset.refl _) N
  refine ⟨C, hC, ?_⟩
  intro omega t homega ht₀ ht₁ h hh
  apply hb (omega, t) ?_ h hh
  exact ⟨by simpa [Metric.mem_sphere, dist_zero_right] using homega, ht₀, ht₁⟩
theorem uniform_wave_integral_off_cone [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {a : E → ℂ} (ha : ContDiff ℝ ∞ a) (hzero : (0 : E) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : E) (T h : ℝ), 3 ≤ ‖X‖ → 0 ≤ T → T ≤ 2 → 0 < h →
      ‖∫ ξ, oscillation (euclideanWavePhase X T) h ξ * a ξ ∂μ‖ ≤ (h / ‖X‖) ^ N * C := by
  obtain ⟨C, hC, hb⟩ := uniform_normalized_wave_decay (μ := μ) ha hzero hs N
  refine ⟨C, hC, ?_⟩
  intro X T h hX hT₀ hT₁ hh
  have hr : 0 < ‖X‖ := by linarith
  let omega : E := ‖X‖⁻¹ • X
  let t : ℝ := T / ‖X‖
  have homega : ‖omega‖ = 1 := by
    simp only [omega, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    exact inv_mul_cancel₀ hr.ne'
  have ht₀ : 0 ≤ t := div_nonneg hT₀ hr.le
  have ht₁ : t ≤ (2 : ℝ) / 3 := by
    apply (div_le_iff₀ hr).mpr
    nlinarith
  have heq (ξ : E) : oscillation (euclideanWavePhase omega t) (h / ‖X‖) ξ =
      oscillation (euclideanWavePhase X T) h ξ := by
    have hp : euclideanWavePhase omega t ξ / (h / ‖X‖) = euclideanWavePhase X T ξ / h := by
      simp only [euclideanWavePhase, omega, t, real_inner_smul_left]
      field_simp
    simp only [oscillation, hp]
  simpa only [heq] using hb omega t homega ht₀ ht₁ (h / ‖X‖) (div_pos hh hr)
noncomputable def semiclassicalWaveKernel [MeasurableSpace E]
    (μ : Measure E) (a : E → ℂ) (h T : ℝ) (X : E) : ℂ :=
  ((h : ℂ) ^ Module.finrank ℝ E)⁻¹ *
    ∫ ξ, oscillation (euclideanWavePhase X T) h ξ * a ξ ∂μ
theorem semiclassicalWaveKernel_off_cone [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {a : E → ℂ} (ha : ContDiff ℝ ∞ a) (hzero : (0 : E) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : E) (T h : ℝ), 3 ≤ ‖X‖ → 0 ≤ T → T ≤ 2 → 0 < h →
      ‖semiclassicalWaveKernel μ a h T X‖ ≤ C * h ^ N / (1 + ‖X‖) ^ N := by
  let n := Module.finrank ℝ E
  obtain ⟨C, hC, hb⟩ := uniform_wave_integral_off_cone (μ := μ) ha hzero hs (N + n)
  refine ⟨C * 2 ^ N, mul_nonneg hC (by positivity), ?_⟩
  intro X T h hX hT₀ hT₁ hh
  have hr : 0 < ‖X‖ := by linarith
  have hr₁ : 1 ≤ ‖X‖ := by linarith
  have hbase : 1 + ‖X‖ ≤ 2 * ‖X‖ := by linarith
  have hpowers : (1 + ‖X‖) ^ N ≤ 2 ^ N * ‖X‖ ^ (N + n) := by
    calc
      _ ≤ (2 * ‖X‖) ^ N := pow_le_pow_left₀ (by positivity) hbase N
      _ = 2 ^ N * ‖X‖ ^ N := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr₁ (Nat.le_add_right N n)) (by positivity)
  calc
    ‖semiclassicalWaveKernel μ a h T X‖ =
        (h ^ n)⁻¹ * ‖∫ ξ, oscillation (euclideanWavePhase X T) h ξ * a ξ ∂μ‖ := by
      simp only [semiclassicalWaveKernel, n, norm_mul, norm_inv, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
    _ ≤ (h ^ n)⁻¹ * ((h / ‖X‖) ^ (N + n) * C) :=
      mul_le_mul_of_nonneg_left (hb X T h hX hT₀ hT₁ hh) (by positivity)
    _ = C * h ^ N / ‖X‖ ^ (N + n) := by
      rw [div_pow, pow_add h]
      field_simp
    _ ≤ C * 2 ^ N * h ^ N / (1 + ‖X‖) ^ N := by
      apply (div_le_div_iff₀ (pow_pos hr _) (by positivity)).mpr
      convert (preTransparency := .instances) mul_le_mul_of_nonneg_left hpowers (mul_nonneg hC (pow_nonneg hh.le N)) using 1
      ring
end WaveParameters
end KakeyaTransfer.Analysis.Fourier.WavePackets
end
section
namespace KakeyaTransfer.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped RealInnerProductSpace ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]
noncomputable def waveTail (μ : Measure E) (a : E → ℂ) (h T : ℝ) : E → ℂ :=
  {X : E | 3 ≤ ‖X‖}.indicator (semiclassicalWaveKernel μ a h T)
theorem waveTail_uniform_majorant {a : E → ℂ}
    (ha : ContDiff ℝ ∞ a) (hzero : (0 : E) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T h : ℝ), 0 ≤ T → T ≤ 2 → 0 < h → h ≤ 1 →
      ∀ X, ‖waveTail μ a h T X‖ ≤
        C * h ^ N * (1 + ‖X‖) ^ (-(Module.finrank ℝ E + 1 : ℝ)) := by
  let d := Module.finrank ℝ E + 1
  obtain ⟨C, hC, hb⟩ := semiclassicalWaveKernel_off_cone (μ := μ) ha hzero hs (N + d)
  refine ⟨C, hC, ?_⟩
  intro T h hT₀ hT₁ hh hh₁ X
  by_cases hX : 3 ≤ ‖X‖
  · rw [waveTail, Set.indicator_of_mem (show X ∈ {X : E | 3 ≤ ‖X‖} from hX)]
    have hw : 1 ≤ 1 + ‖X‖ := by linarith [norm_nonneg X]
    have hp : h ^ (N + d) ≤ h ^ N := by
      rw [pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hh.le N) (pow_le_one₀ hh.le hh₁)
    have hwp : (1 + ‖X‖) ^ d ≤ (1 + ‖X‖) ^ (N + d) :=
      pow_le_pow_right₀ hw (Nat.le_add_left d N)
    calc
      _ ≤ C * h ^ (N + d) / (1 + ‖X‖) ^ (N + d) := hb X T h hX hT₀ hT₁ hh
      _ ≤ C * h ^ N / (1 + ‖X‖) ^ d := by
        apply div_le_div₀ (mul_nonneg hC (pow_nonneg hh.le _))
          (mul_le_mul_of_nonneg_left hp hC) (by positivity) hwp
      _ = _ := by
        rw [Real.rpow_neg (by positivity), ← Nat.cast_one, ← Nat.cast_add,
          Real.rpow_natCast]
        rfl
  · simp only [waveTail, Set.indicator_of_notMem (show X ∉ {X : E | 3 ≤ ‖X‖} from hX), norm_zero]
    positivity
end KakeyaTransfer.Analysis.Fourier.WavePackets
end
section
namespace KakeyaTransfer.Analysis.Fourier.WavePackets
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
theorem lintegral_weighted_rpow_le {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {k f : α → ℝ≥0∞} (hk : Measurable k) (hf : Measurable f)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, k x * f x ∂ν) ^ p ≤
      (∫⁻ x, k x ∂ν) ^ (p - 1) * ∫⁻ x, k x * f x ^ p ∂ν := by
  have hb := lintegral_rpow_le_mass_mul (ν := ν.withDensity k) hf hp
  simpa only [lintegral_withDensity_eq_lintegral_mul _ hk hf,
    lintegral_withDensity_eq_lintegral_mul _ hk (hf.pow_const p),
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Pi.mul_apply] using hb
section Convolution
variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]
  [MeasurableAdd₂ G] [MeasurableNeg G]
  {μ : Measure G} [SFinite μ] [μ.IsAddRightInvariant]
theorem lintegral_convolution_rpow_le {k f : G → ℝ≥0∞}
    (hk : Measurable k) (hf : Measurable f) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, (∫⁻ y, k y * f (x - y) ∂μ) ^ p ∂μ) ≤
      (∫⁻ y, k y ∂μ) ^ p * ∫⁻ x, f x ^ p ∂μ := by
  calc
    _ ≤ ∫⁻ x, (∫⁻ y, k y ∂μ) ^ (p - 1) *
        (∫⁻ y, k y * f (x - y) ^ p ∂μ) ∂μ := by
      apply lintegral_mono
      intro x
      exact lintegral_weighted_rpow_le hk (hf.comp (measurable_const.sub measurable_id)) hp
    _ = (∫⁻ y, k y ∂μ) ^ (p - 1) *
        (∫⁻ x, ∫⁻ y, k y * f (x - y) ^ p ∂μ ∂μ) := by
      apply lintegral_const_mul''
      fun_prop
    _ = (∫⁻ y, k y ∂μ) ^ (p - 1) *
        (∫⁻ y, ∫⁻ x, k y * f (x - y) ^ p ∂μ ∂μ) := by
      rw [lintegral_lintegral_swap (by fun_prop)]
    _ = (∫⁻ y, k y ∂μ) ^ (p - 1) *
        ((∫⁻ y, k y ∂μ) * ∫⁻ x, f x ^ p ∂μ) := by
      congr 1
      have hid (y : G) : (∫⁻ x, k y * f (x - y) ^ p ∂μ) =
          k y * ∫⁻ x, f x ^ p ∂μ := by
        have hm : AEMeasurable (fun x : G => f (x - y) ^ p) μ := by fun_prop
        rw [lintegral_const_mul'' (k y) hm,
          lintegral_sub_right_eq_self (fun x => f x ^ p) y]
      simp_rw [hid]
      exact lintegral_mul_const'' _ hk.aemeasurable
    _ = _ := by
      rw [← mul_assoc]
      congr 1
      calc
        _ = (∫⁻ y, k y ∂μ) ^ (p - 1) * (∫⁻ y, k y ∂μ) ^ (1 : ℝ) := by
          rw [ENNReal.rpow_one]
        _ = (∫⁻ y, k y ∂μ) ^ (p - 1 + 1) :=
          (ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hp) zero_le_one).symm
        _ = _ := by congr 1; ring
end Convolution
section WaveTail
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]
end WaveTail
end KakeyaTransfer.Analysis.Fourier.WavePackets
end
section
namespace KakeyaTransfer.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal
theorem eLpNorm_prod_le_of_slice_bound {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {ν : Measure A} {μ : Measure B} [SFinite ν] [SFinite μ]
    (hmass : ν Set.univ = 1) {F : A × B → ℂ}
    (hF : AEStronglyMeasurable F (ν.prod μ)) {p : ℝ≥0∞}
    (hp₀ : p ≠ 0) (hp_top : p ≠ ∞) {C : ℝ≥0∞}
    (hb : ∀ᵐ t ∂ν, eLpNorm (fun x => F (t, x)) p μ ≤ C) :
    eLpNorm F p (ν.prod μ) ≤ C := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp_top
  rw [integrableMoment hp₀ hp_top hF,
    lintegral_prod _ (hF.enorm.pow_const p.toReal)]
  have hs : (∫⁻ t, ∫⁻ x, ‖F (t, x)‖ₑ ^ p.toReal ∂μ ∂ν) ≤ C ^ p.toReal := by
    calc
      _ ≤ ∫⁻ _t, C ^ p.toReal ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [hb, hF.prodMk_left] with t ht htm
        rw [integrableMoment hp₀ hp_top htm] at ht
        have htp := ENNReal.rpow_le_rpow ht hpr.le
        simpa only [← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one] using htp
      _ = _ := by rw [lintegral_const, hmass, mul_one]
  have hsp := ENNReal.rpow_le_rpow hs (show 0 ≤ 1 / p.toReal by positivity)
  simpa only [← ENNReal.rpow_mul, mul_one_div_cancel hpr.ne', ENNReal.rpow_one] using hsp
section WaveTail
open scoped ContDiff RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]
omit [FiniteDimensional ℝ E] in
theorem continuous_semiclassicalWaveKernel_spacetime {a : E → ℂ}
    (ha : Continuous a) (hs : HasCompactSupport a) (h : ℝ) :
    Continuous (fun q : ℝ × E => semiclassicalWaveKernel μ a h q.1 q.2) := by
  apply continuous_const.mul
  apply continuous_of_dominated (bound := fun ξ => ‖a ξ‖)
  · intro q
    apply Continuous.aestronglyMeasurable
    exact (continuous_oscillation (by unfold euclideanWavePhase; fun_prop) h).mul ha
  · intro q
    exact Filter.Eventually.of_forall fun ξ => by simp [norm_oscillation]
  · exact (ha.integrable_of_hasCompactSupport hs).norm
  · apply Filter.Eventually.of_forall
    intro ξ
    unfold oscillation euclideanWavePhase
    fun_prop
end WaveTail
end KakeyaTransfer.Analysis.Fourier.WavePackets
end
section
namespace KakeyaTransfer.Analysis.Fourier.WavePackets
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
theorem integerLattice_norm_ge_one {n : ℕ} {k : integerLattice n} (hk : k ≠ 0) :
    1 ≤ ‖(k : EuclideanSpace ℝ (Fin n))‖ := by
  have hex : ∃ i, (k : EuclideanSpace ℝ (Fin n)) i ≠ 0 := by
    by_contra! h
    apply hk
    apply Subtype.ext
    ext i
    exact h i
  obtain ⟨i, hi⟩ := hex
  obtain ⟨m, hm⟩ := integerLattice_coordinate k i
  have hm₀ : m ≠ 0 := by intro hz; apply hi; simpa [hz] using hm.symm
  have hm₁ : (1 : ℝ) ≤ |(m : ℝ)| := by
    have : 0 < |m| := abs_pos.mpr hm₀
    exact_mod_cast (show (1 : ℤ) ≤ |m| by omega)
  calc
    (1 : ℝ) ≤ |(k : EuclideanSpace ℝ (Fin n)) i| := hm ▸ hm₁
    _ ≤ ‖(k : EuclideanSpace ℝ (Fin n))‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (k : EuclideanSpace ℝ (Fin n)) i
theorem euclidean_norm_le_of_coordinate_abs_le {n : ℕ}
    {x y : EuclideanSpace ℝ (Fin n)} (h : ∀ i, |x i| ≤ |y i|) : ‖x‖ ≤ ‖y‖ := by
  apply (sq_le_sq₀ (norm_nonneg x) (norm_nonneg y)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (x i)) (abs_nonneg (y i))).mpr (h i)
theorem periodization_separation {n : ℕ} (z : EuclideanSpace ℝ (Fin n))
    (hz : ∀ i, |z i| ≤ (11 : ℝ) / 2) (k : integerLattice n) :
    (189 : ℝ) / 2 * ‖(k : EuclideanSpace ℝ (Fin n))‖ ≤
      ‖z + (100 : ℝ) • (k : EuclideanSpace ℝ (Fin n))‖ := by
  have hc : ∀ i, |(((189 : ℝ) / 2) • (k : EuclideanSpace ℝ (Fin n))) i| ≤
      |(z + (100 : ℝ) • (k : EuclideanSpace ℝ (Fin n))) i| := by
    intro i
    obtain ⟨m, hm⟩ := integerLattice_coordinate k i
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.add_apply, ← hm, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 189 / 2)]
    by_cases hm₀ : m = 0
    · simp [hm₀]
    · have hm₁ : (1 : ℝ) ≤ |(m : ℝ)| := by
        have : 0 < |m| := abs_pos.mpr hm₀
        exact_mod_cast (show (1 : ℤ) ≤ |m| by omega)
      have ht : 100 * |(m : ℝ)| ≤ |z i + 100 * (m : ℝ)| + |z i| := by
        calc
          _ = |(z i + 100 * (m : ℝ)) - z i| := by
            rw [add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
          _ ≤ _ := abs_sub _ _
      linarith [hz i]
  have hb := euclidean_norm_le_of_coordinate_abs_le hc
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 189 / 2)] using hb
theorem periodization_off_cone {n : ℕ} (z : EuclideanSpace ℝ (Fin n))
    (hz : ∀ i, |z i| ≤ (11 : ℝ) / 2) {k : integerLattice n} (hk : k ≠ 0) :
    3 ≤ ‖z + (100 : ℝ) • (k : EuclideanSpace ℝ (Fin n))‖ := by
  have h₁ := integerLattice_norm_ge_one hk
  have h₂ := periodization_separation z hz k
  linarith
noncomputable def periodizationRemainderTerm {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (a : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (z : EuclideanSpace ℝ (Fin n)) (k : integerLattice n) : ℂ :=
  if k = 0 then 0 else semiclassicalWaveKernel μ a h T (z + (100 : ℝ) • (k : EuclideanSpace ℝ (Fin n)))
noncomputable def periodizationRemainder {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (a : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∑' k : integerLattice n, periodizationRemainderTerm μ a h T z k
theorem periodizationRemainder_bound {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]
    {a : EuclideanSpace ℝ (Fin n) → ℂ}
    (ha : ContDiff ℝ ∞ a) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : EuclideanSpace ℝ (Fin n)) (T h : ℝ),
      (∀ i, |z i| ≤ (11 : ℝ) / 2) → 0 ≤ T → T ≤ 2 → 0 < h → h ≤ 1 →
      Summable (fun k : integerLattice n => ‖periodizationRemainderTerm μ a h T z k‖) ∧
      ‖periodizationRemainder μ a h T z‖ ≤ C * h ^ N := by
  let d := Module.finrank ℤ (integerLattice n) + 1
  let M := N + d
  let w : integerLattice n → ℝ := fun k => ‖k‖⁻¹ ^ M
  have hw : Summable w := ZLattice.summable_norm_pow_inv (integerLattice n) M (by dsimp [M, d]; omega)
  obtain ⟨C, hC, hb⟩ := semiclassicalWaveKernel_off_cone (μ := μ) ha hzero hs M
  refine ⟨C * ∑' k, w k, mul_nonneg hC (tsum_nonneg fun k => by positivity), ?_⟩
  intro z T h hz hT₀ hT₁ hh hh₁
  have hbound (k : integerLattice n) :
      ‖periodizationRemainderTerm μ a h T z k‖ ≤ (C * h ^ N) * w k := by
    by_cases hk : k = 0
    · simp only [periodizationRemainderTerm, if_pos hk, norm_zero]
      positivity
    · simp only [periodizationRemainderTerm, if_neg hk]
      have hk₁ := integerLattice_norm_ge_one hk
      have hk₀ : 0 < ‖(k : EuclideanSpace ℝ (Fin n))‖ := lt_of_lt_of_le zero_lt_one hk₁
      have hr := periodization_separation z hz k
      have hr' : ‖(k : EuclideanSpace ℝ (Fin n))‖ ≤
          1 + ‖z + (100 : ℝ) • (k : EuclideanSpace ℝ (Fin n))‖ := by linarith
      have hp : h ^ M ≤ h ^ N := by
        dsimp [M]
        rw [pow_add]
        exact mul_le_of_le_one_right (pow_nonneg hh.le N) (pow_le_one₀ hh.le hh₁)
      calc
        _ ≤ C * h ^ M / (1 + ‖z + (100 : ℝ) • (k : EuclideanSpace ℝ (Fin n))‖) ^ M :=
          hb _ T h (periodization_off_cone z hz hk) hT₀ hT₁ hh
        _ ≤ C * h ^ N / ‖(k : EuclideanSpace ℝ (Fin n))‖ ^ M :=
          div_le_div₀ (mul_nonneg hC (pow_nonneg hh.le N))
            (mul_le_mul_of_nonneg_left hp hC) (pow_pos hk₀ M)
            (pow_le_pow_left₀ hk₀.le hr' M)
        _ = _ := by simp only [w, div_eq_mul_inv, inv_pow, Submodule.norm_coe]
  have hsbound := hw.mul_left (C * h ^ N)
  have hsnorm : Summable (fun k : integerLattice n => ‖periodizationRemainderTerm μ a h T z k‖) :=
    hsbound.of_nonneg_of_le (fun k => norm_nonneg _) hbound
  refine ⟨hsnorm, ?_⟩
  have hsum := hsnorm.of_norm.hasSum.norm_le_of_bounded hsbound.hasSum hbound
  simpa only [periodizationRemainder, tsum_mul_left, mul_assoc, mul_left_comm, mul_comm] using hsum
theorem measurable_periodizationRemainder_spacetime {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]
    {a : EuclideanSpace ℝ (Fin n) → ℂ}
    (ha : Continuous a) (hs : HasCompactSupport a) (h : ℝ) :
    Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin n) => periodizationRemainder μ a h q.1 q.2) := by
  apply Measurable.tsum
  intro k
  by_cases hk : k = 0
  · simp only [periodizationRemainderTerm, if_pos hk]
    fun_prop
  · simp only [periodizationRemainderTerm, if_neg hk]
    apply Continuous.measurable
    have hmap : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
        (q.1, q.2 + (100 : ℝ) • (k : EuclideanSpace ℝ (Fin n)))) :=
      continuous_fst.prodMk (continuous_snd.add continuous_const)
    have hc : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
        semiclassicalWaveKernel μ a h q.1 q.2) :=
      continuous_semiclassicalWaveKernel_spacetime (E := EuclideanSpace ℝ (Fin n))
        (μ := μ) ha hs h
    convert (preTransparency := .instances) hc.comp hmap using 1
    rfl
def coordinateCube (n : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, |x i| ≤ r}
theorem coordinateCube_displacement {n : ℕ} {X Y : EuclideanSpace ℝ (Fin n)}
    (hX : X ∈ coordinateCube n (1 / 2)) (hY : Y ∈ coordinateCube n 5) :
    ∀ i, |(X - Y) i| ≤ (11 : ℝ) / 2 := by
  intro i
  calc
    _ ≤ |X i| + |Y i| := abs_sub _ _
    _ ≤ _ := by linarith [hX i, hY i]
noncomputable def periodizationError {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (a f : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (X : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∫ Y, periodizationRemainder μ a h T (X - Y) * f Y ∂μ
theorem periodizationError_bound {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]
    {a : EuclideanSpace ℝ (Fin n) → ℂ}
    (ha : ContDiff ℝ ∞ a) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : EuclideanSpace ℝ (Fin n) → ℂ),
      Integrable f μ → (∀ᵐ Y ∂μ, f Y ≠ 0 → Y ∈ coordinateCube n 5) →
      ∀ (X : EuclideanSpace ℝ (Fin n)) (T h : ℝ),
        X ∈ coordinateCube n (1 / 2) → 0 ≤ T → T ≤ 2 → 0 < h → h ≤ 1 →
        Integrable (fun Y => periodizationRemainder μ a h T (X - Y) * f Y) μ ∧
        ‖periodizationError μ a f h T X‖ ≤ C * h ^ N * ∫ Y, ‖f Y‖ ∂μ := by
  obtain ⟨C, hC, hb⟩ := periodizationRemainder_bound (μ := μ) ha hzero hs N
  refine ⟨C, hC, ?_⟩
  intro f hf hsupport X T h hX hT₀ hT₁ hh hh₁
  have hpoint : ∀ᵐ Y ∂μ, ‖periodizationRemainder μ a h T (X - Y) * f Y‖ ≤
      C * h ^ N * ‖f Y‖ := by
    filter_upwards [hsupport] with Y hY
    by_cases hfY : f Y = 0
    · simp [hfY]
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (hb (X - Y) T h (coordinateCube_displacement hX (hY hfY)) hT₀ hT₁ hh hh₁).2
        (norm_nonneg _)
  have hmeas : AEStronglyMeasurable
      (fun Y => periodizationRemainder μ a h T (X - Y) * f Y) μ :=
    (((measurable_periodizationRemainder_spacetime ha.continuous hs h).comp
      (measurable_const.prodMk (measurable_const.sub measurable_id))).aestronglyMeasurable).mul
      hf.aestronglyMeasurable
  have hint := (hf.norm.const_mul (C * h ^ N)).mono' hmeas hpoint
  refine ⟨hint, ?_⟩
  calc
    _ ≤ ∫ Y, ‖periodizationRemainder μ a h T (X - Y) * f Y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ Y, C * h ^ N * ‖f Y‖ ∂μ := integral_mono_ae hint.norm (hf.norm.const_mul _) hpoint
    _ = _ := integral_const_mul _ _
end KakeyaTransfer.Analysis.Fourier.WavePackets
end
section
namespace KakeyaTransfer.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ContDiff ENNReal
theorem isCompact_coordinateCube (n : ℕ) (r : ℝ) : IsCompact (coordinateCube n r) := by
  have heq : coordinateCube n r =
      WithLp.toLp 2 '' Set.Icc (fun _ : Fin n => -r) (fun _ => r) := by
    ext x
    constructor
    · intro hx
      refine ⟨WithLp.ofLp x, ⟨?_, ?_⟩, rfl⟩
      · intro i; exact (abs_le.mp (hx i)).1
      · intro i; exact (abs_le.mp (hx i)).2
    · rintro ⟨y, hy, rfl⟩ i
      exact abs_le.mpr ⟨hy.1 i, hy.2 i⟩
  rw [heq]
  exact isCompact_Icc.image (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ))
theorem measurableSet_coordinateCube (n : ℕ) (r : ℝ) : MeasurableSet (coordinateCube n r) :=
  (isCompact_coordinateCube n r).isClosed.measurableSet
theorem volume_coordinateCube (n : ℕ) (r : ℝ) :
    volume (coordinateCube n r) = ENNReal.ofReal (2 * r) ^ n := by
  have heq : coordinateCube n r =
      WithLp.ofLp ⁻¹' Set.Icc (fun _ : Fin n => -r) (fun _ => r) := by
    ext x
    simp only [coordinateCube, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc,
      Pi.le_def, abs_le, forall_and]
  rw [heq, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage measurableSet_Icc.nullMeasurableSet]
  simp [Real.volume_Icc_pi, sub_neg_eq_add, two_mul]
theorem one_sub_inv_toReal_nonneg {p : ℝ≥0∞} (hp : 1 ≤ p) :
    0 ≤ 1 - 1 / p.toReal := by
  by_cases hp_top : p = ⊤
  · simp [hp_top]
  · have hpr : 1 ≤ p.toReal := by
      simpa only [ENNReal.toReal_one] using
        (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top).mpr hp
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hpr)
theorem eLpNorm_eq_restrict_of_ae_support {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {f : α → F} {s : Set α}
    (hs : MeasurableSet s) (hf : ∀ᵐ x ∂μ, f x ≠ 0 → x ∈ s) (p : ℝ≥0∞) :
    eLpNorm f p μ = eLpNorm f p (μ.restrict s) := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hs]
  apply eLpNorm_congr_ae
  filter_upwards [hf] with x hx
  by_cases hxs : x ∈ s
  · simp [hxs]
  · have hz : f x = 0 := by by_contra h; exact hxs (hx h)
    simp [hxs, hz]
theorem integrable_of_memLp_of_ae_support {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {f : α → F} {s : Set α}
    (hs : MeasurableSet s) (hμs : μ s < ⊤) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hf : MemLp f p μ) (hsupport : ∀ᵐ x ∂μ, f x ≠ 0 → x ∈ s) :
    Integrable f μ := by
  apply memLp_one_iff_integrable.mp
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [eLpNorm_eq_restrict_of_ae_support hs hsupport 1]
  apply (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hf.aestronglyMeasurable.restrict).trans_lt
  apply ENNReal.mul_lt_top (hf.mono_measure Measure.restrict_le_self).eLpNorm_lt_top
  apply ENNReal.rpow_lt_top_of_nonneg
  · simpa using one_sub_inv_toReal_nonneg hp
  · simpa using hμs.ne
section Periodization
variable {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]
theorem stronglyMeasurable_periodizationError_spacetime
    {a f : EuclideanSpace ℝ (Fin n) → ℂ}
    (ha : Continuous a) (hs : HasCompactSupport a) (h : ℝ)
    (hf : AEStronglyMeasurable f μ) :
    StronglyMeasurable (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
      periodizationError μ a f h q.1 q.2) := by
  have hm : StronglyMeasurable (fun q : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) =>
      periodizationRemainder μ a h q.1.1 (q.1.2 - q.2) * hf.mk f q.2) := by
    apply Measurable.stronglyMeasurable
    exact ((measurable_periodizationRemainder_spacetime ha hs h).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).sub measurable_snd))).mul
      (hf.stronglyMeasurable_mk.measurable.comp measurable_snd)
  have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
      periodizationError μ a f h q.1 q.2) =
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
        ∫ Y, periodizationRemainder μ a h q.1 (q.2 - Y) * hf.mk f Y ∂μ) := by
    funext q
    apply integral_congr_ae
    filter_upwards [hf.ae_eq_mk] with Y hY
    rw [hY]
  rw [heq]
  exact hm.integral_prod_right'
noncomputable def localSpacetimeMeasure
    (μ : Measure (EuclideanSpace ℝ (Fin n))) : Measure (ℝ × EuclideanSpace ℝ (Fin n)) :=
  (volume.restrict (Set.Icc (1 : ℝ) 2)).prod (μ.restrict (coordinateCube n (1 / 2)))
theorem periodizationError_local_eLpNorm_bound
    {a : EuclideanSpace ℝ (Fin n) → ℂ}
    (ha : ContDiff ℝ ∞ a) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : EuclideanSpace ℝ (Fin n) → ℂ),
      Integrable f μ → (∀ᵐ Y ∂μ, f Y ≠ 0 → Y ∈ coordinateCube n 5) →
      ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ h : ℝ, 0 < h → h ≤ 1 →
        eLpNorm (fun q : ℝ × EuclideanSpace ℝ (Fin n) => periodizationError μ a f h q.1 q.2)
          p (localSpacetimeMeasure μ) ≤
          μ (coordinateCube n (1 / 2)) ^ p.toReal⁻¹ *
            ENNReal.ofReal (C * h ^ N) *
            (eLpNorm f p μ * μ (coordinateCube n 5) ^ (1 - 1 / p.toReal)) := by
  obtain ⟨C, hC, hb⟩ := periodizationError_bound (μ := μ) ha hzero hs N
  refine ⟨C, hC, ?_⟩
  intro f hf hsupport p hp h hh hh₁
  have hpoint : ∀ᵐ q ∂localSpacetimeMeasure μ,
      ‖periodizationError μ a f h q.1 q.2‖ ≤ C * h ^ N * ∫ Y, ‖f Y‖ ∂μ := by
    have ht := ae_restrict_mem (μ := volume) (s := Set.Icc (1 : ℝ) 2) measurableSet_Icc
    have hx := ae_restrict_mem (μ := μ) (s := coordinateCube n (1 / 2)) (measurableSet_coordinateCube _ _)
    have hboth : ∀ᵐ q ∂localSpacetimeMeasure μ,
        q.1 ∈ Set.Icc (1 : ℝ) 2 ∧ q.2 ∈ coordinateCube n (1 / 2) :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod (measurableSet_coordinateCube _ _))).mpr
        (ht.mono fun T hT => hx.mono fun X hX => ⟨hT, hX⟩)
    filter_upwards [hboth] with q hq
    exact (hb f hf hsupport q.2 q.1 h hq.2 (by linarith [hq.1.1]) hq.1.2 hh hh₁).2
  have he := boundMoment (p := p)
    (stronglyMeasurable_periodizationError_spacetime ha.continuous hs h hf.aestronglyMeasurable).aestronglyMeasurable hpoint
  have hm : localSpacetimeMeasure μ Set.univ = μ (coordinateCube n (1 / 2)) := by
    rw [localSpacetimeMeasure, ← Set.univ_prod_univ, Measure.prod_prod]
    norm_num [Real.volume_Icc]
  rw [hm, ENNReal.ofReal_mul (mul_nonneg hC (pow_nonneg hh.le N))] at he
  have hnorm : ENNReal.ofReal (∫ Y, ‖f Y‖ ∂μ) = eLpNorm f 1 μ := by
    have heq := (memLp_one_iff_integrable.mpr hf).eLpNorm_eq_integral_rpow_norm
      one_ne_zero ENNReal.one_ne_top
    simpa using heq.symm
  rw [hnorm] at he
  apply he.trans
  rw [← mul_assoc]
  apply mul_le_mul' le_rfl
  rw [eLpNorm_eq_restrict_of_ae_support (measurableSet_coordinateCube _ _) hsupport 1,
    eLpNorm_eq_restrict_of_ae_support (measurableSet_coordinateCube _ _) hsupport p]
  simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hf.aestronglyMeasurable.restrict
end Periodization
theorem periodizationError_local_bound {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n) → ℂ}
    (ha : ContDiff ℝ ∞ a) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : EuclideanSpace ℝ (Fin n) → ℂ) (p : ℝ≥0∞),
      1 ≤ p → MemLp f p volume →
      (∀ᵐ Y ∂volume, f Y ≠ 0 → Y ∈ coordinateCube n 5) →
      ∀ h : ℝ, 0 < h → h ≤ 1 →
        MemLp (fun q : ℝ × EuclideanSpace ℝ (Fin n) => periodizationError volume a f h q.1 q.2)
          p (localSpacetimeMeasure volume) ∧
        eLpNorm (fun q : ℝ × EuclideanSpace ℝ (Fin n) => periodizationError volume a f h q.1 q.2)
          p (localSpacetimeMeasure volume) ≤ ENNReal.ofReal (C * h ^ N) * eLpNorm f p volume := by
  obtain ⟨C, hC, hb⟩ := periodizationError_local_eLpNorm_bound (μ := volume) ha hzero hs N
  refine ⟨C * 10 ^ n, mul_nonneg hC (by positivity), ?_⟩
  intro f p hp hf hsupport h hh hh₁
  have hfi : Integrable f volume := integrable_of_memLp_of_ae_support
    (measurableSet_coordinateCube n 5) (by rw [volume_coordinateCube]; finiteness) hp hf hsupport
  have he := hb f hfi hsupport p hp h hh hh₁
  norm_num [volume_coordinateCube] at he
  have hfac : ((10 : ℝ≥0∞) ^ n) ^ (1 - 1 / p.toReal) ≤ (10 : ℝ≥0∞) ^ n := by
    calc
      _ ≤ ((10 : ℝ≥0∞) ^ n) ^ (1 : ℝ) := by
        apply ENNReal.rpow_le_rpow_of_exponent_le
        · exact one_le_pow₀ (by norm_num)
        · have : 0 ≤ 1 / p.toReal := by positivity
          linarith
      _ = _ := ENNReal.rpow_one _
  have hbound : eLpNorm
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) => periodizationError volume a f h q.1 q.2)
      p (localSpacetimeMeasure volume) ≤
      ENNReal.ofReal (C * 10 ^ n * h ^ N) * eLpNorm f p volume := by
    apply he.trans
    calc
      _ ≤ ENNReal.ofReal (C * h ^ N) * (eLpNorm f p volume * (10 : ℝ≥0∞) ^ n) := by
        gcongr
        simpa only [one_div] using hfac
      _ = _ := by
        rw [show C * 10 ^ n * h ^ N = (C * h ^ N) * 10 ^ n by ring,
          ENNReal.ofReal_mul (mul_nonneg hC (pow_nonneg hh.le N)), ENNReal.ofReal_pow (by norm_num)]
        norm_num [mul_assoc, mul_comm, mul_left_comm]
  exact ⟨⟨(stronglyMeasurable_periodizationError_spacetime ha.continuous hs h
      hf.aestronglyMeasurable).aestronglyMeasurable,
    hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)⟩, hbound⟩
end KakeyaTransfer.Analysis.Fourier.WavePackets
end
section
namespace KakeyaTransfer.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable local instance unitInst12_1 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance unitInst12_2 : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance unitInst12_3 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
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
theorem finite_support_lattice_sample {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hs : HasCompactSupport φ) {c : ℝ} (hc : 0 < c) :
    (Function.support (fun k : Fin n → ℤ => φ (c • integerVector k))).Finite := by
  obtain ⟨R, hR, hb⟩ := hs.isBounded.exists_pos_norm_le
  obtain ⟨N, hN⟩ := exists_nat_ge (R / c)
  apply (Set.finite_Icc (fun _ : Fin n => -(N : ℤ)) (fun _ => (N : ℤ))).subset
  intro k hk
  have hsamp : c * ‖integerVector k‖ ≤ R := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hc] using
      hb _ (subset_tsupport φ hk)
  have hnorm : ‖integerVector k‖ ≤ N := le_trans ((le_div_iff₀ hc).mpr (by nlinarith)) hN
  constructor
  · intro i
    have hi : |((k i : ℤ) : ℝ)| ≤ (N : ℝ) := by
      exact le_trans (by simpa [integerVector, Real.norm_eq_abs] using
        PiLp.norm_apply_le (integerVector k) i) hnorm
    exact_mod_cast (abs_le.mp hi).1
  · intro i
    have hi : |((k i : ℤ) : ℝ)| ≤ (N : ℝ) := by
      exact le_trans (by simpa [integerVector, Real.norm_eq_abs] using
        PiLp.norm_apply_le (integerVector k) i) hnorm
    exact_mod_cast (abs_le.mp hi).2
noncomputable def periodicFrequency {n : ℕ} (k : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  (2 * Real.pi / 100) • integerVector k
noncomputable def periodicSymbol {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (k : Fin n → ℤ) : ℂ :=
  Complex.exp (-Complex.I * ((T * ‖periodicFrequency k‖ : ℝ) : ℂ)) *
    φ (h • periodicFrequency k)
theorem finite_support_periodicSymbol {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h) (T : ℝ) :
    (Function.support (periodicSymbol φ h T)).Finite := by
  apply (finite_support_lattice_sample hs (show 0 < h * (2 * Real.pi / 100) by positivity)).subset
  intro k hk
  change periodicSymbol φ h T k ≠ 0 at hk
  change φ ((h * (2 * Real.pi / 100)) • integerVector k) ≠ 0
  contrapose! hk
  simp [periodicSymbol, periodicFrequency, smul_smul, hk]
noncomputable def periodicKernel {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (x : UnitAddTorus (Fin n)) : ℂ :=
  ((100 : ℂ) ^ n)⁻¹ *
    ∑' k : Fin n → ℤ, periodicSymbol φ h T k * UnitAddTorus.mFourier k x
noncomputable def periodicHalfWave {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (f : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) : ℂ :=
  ∑' k : Fin n → ℤ, periodicSymbol φ h T k * UnitAddTorus.mFourierCoeff f k *
    UnitAddTorus.mFourier k x
theorem mFourier_sub {n : ℕ} (k : Fin n → ℤ) (x y : UnitAddTorus (Fin n)) :
    UnitAddTorus.mFourier k (x - y) =
      UnitAddTorus.mFourier k x * UnitAddTorus.mFourier (-k) y := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply, Pi.neg_apply,
    fourier_apply, sub_eq_add_neg, zsmul_add, smul_neg, AddCircle.toCircle_add,
    Circle.coe_mul, neg_smul, Finset.prod_mul_distrib]
theorem norm_mFourier_apply {n : ℕ} (k : Fin n → ℤ) (x : UnitAddTorus (Fin n)) :
    ‖UnitAddTorus.mFourier k x‖ = 1 := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply,
    Circle.norm_coe, Finset.prod_const_one]
theorem integrable_mFourier_mul {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Integrable f) (k : Fin n → ℤ) :
    Integrable (fun y => UnitAddTorus.mFourier k y * f y) := by
  exact hf.bdd_mul (UnitAddTorus.mFourier k).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => (norm_mFourier_apply k y).le)
theorem integral_mFourier_sub_mul {n : ℕ} (k : Fin n → ℤ)
    (f : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) :
    (∫ y, UnitAddTorus.mFourier k (x - y) * f y) =
      UnitAddTorus.mFourierCoeff f k * UnitAddTorus.mFourier k x := by
  simp_rw [mFourier_sub, mul_assoc]
  rw [integral_const_mul, mul_comm]
  rfl
theorem periodicHalfWave_eq_kernel_integral {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Integrable f) (x : UnitAddTorus (Fin n)) :
    periodicHalfWave φ h T f x =
      (100 : ℂ) ^ n * ∫ y, periodicKernel φ h T (x - y) * f y := by
  classical
  let S := (finite_support_periodicSymbol hs hh T).toFinset
  have hS {k : Fin n → ℤ} (hk : k ∉ S) : periodicSymbol φ h T k = 0 := by
    simpa only [S, Set.Finite.mem_toFinset, Function.mem_support, not_not] using hk
  have hkernel (z : UnitAddTorus (Fin n)) :
      (∑' k, periodicSymbol φ h T k * UnitAddTorus.mFourier k z) =
        ∑ k ∈ S, periodicSymbol φ h T k * UnitAddTorus.mFourier k z := by
    apply tsum_eq_sum
    intro k hk
    simp [hS hk]
  have hop : periodicHalfWave φ h T f x =
      ∑ k ∈ S, periodicSymbol φ h T k * UnitAddTorus.mFourierCoeff f k *
        UnitAddTorus.mFourier k x := by
    apply tsum_eq_sum
    intro k hk
    simp [hS hk]
  have hint (k : Fin n → ℤ) : Integrable (fun y =>
      (periodicSymbol φ h T k * UnitAddTorus.mFourier k (x - y)) * f y) := by
    simp_rw [mFourier_sub, mul_assoc]
    exact ((integrable_mFourier_mul hf (-k)).const_mul
      (UnitAddTorus.mFourier k x)).const_mul (periodicSymbol φ h T k)
  rw [hop]
  simp only [periodicKernel, hkernel, mul_assoc]
  rw [integral_const_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero n (by norm_num)), one_mul]
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum S (fun k _ => hint k)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [show (fun y => (periodicSymbol φ h T k * UnitAddTorus.mFourier k (x - y)) * f y) =
      (fun y => periodicSymbol φ h T k * (UnitAddTorus.mFourier k (x - y) * f y)) by
    funext y; ring, integral_const_mul, integral_mFourier_sub_mul]
end KakeyaTransfer.Analysis.Fourier.WavePackets
end
section
namespace KakeyaTransfer.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open Topology
open scoped Pointwise ENNReal RealInnerProductSpace FourierTransform
noncomputable local instance unitInst13_1 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance unitInst13_2 : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance unitInst13_3 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
def unitCell (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
def torusProjection {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : UnitAddTorus (Fin n) :=
  fun i => (x i : UnitAddCircle)
theorem continuous_torusProjection {n : ℕ} : Continuous (@torusProjection n) := by
  apply continuous_pi
  intro i
  exact continuous_quotient_mk'.comp (PiLp.continuous_apply 2 _ i)
theorem torusProjection_add_integerVector {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (k : Fin n → ℤ) : torusProjection (integerVector k + x) = torusProjection x := by
  ext i
  simp [torusProjection, integerVector]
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
theorem integral_torus_eq_unitCell {n : ℕ} (f : UnitAddTorus (Fin n) → ℂ) :
    (∫ x, f x) = ∫ x in unitCell n, f (torusProjection x) := by
  rw [UnitAddTorus.integral_preimage f (fun _ => 0)]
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
  have hpres := (PiLp.volume_preserving_ofLp (Fin n)).setIntegral_preimage_emb
    (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).measurableEmbedding
    (fun x => f (fun i => (x i : UnitAddCircle))) {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ico 0 1}
  convert (preTransparency := .instances) hpres.symm using 1
  have hcell : unitCell n = WithLp.ofLp ⁻¹'
      {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ico 0 1} := by
    ext x
    simp [unitCell, ZSpan.fundamentalDomain]
  rw [hcell]
  rfl
noncomputable def latticeFourierSample {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (k : Fin n → ℤ) : ℂ :=
  ∫ x, UnitAddTorus.mFourier (-k) (torusProjection x) * f x
theorem integrable_lattice_character_mul {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) (k : Fin n → ℤ) :
    Integrable (fun x => UnitAddTorus.mFourier k (torusProjection x) * f x) := by
  exact hf.bdd_mul ((UnitAddTorus.mFourier k).continuous.comp
    continuous_torusProjection).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (norm_mFourier_apply k (torusProjection x)).le)
theorem mFourierCoeff_periodization {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) (F : UnitAddTorus (Fin n) → ℂ)
    (hF : ∀ x, F (torusProjection x) = ∑' k : Fin n → ℤ, f (integerVector k + x))
    (m : Fin n → ℤ) : UnitAddTorus.mFourierCoeff F m = latticeFourierSample f m := by
  let g : EuclideanSpace ℝ (Fin n) → ℂ := fun x =>
    UnitAddTorus.mFourier (-m) (torusProjection x) * f x
  have hg : Integrable g := integrable_lattice_character_mul hf (-m)
  have hgshift (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
      g (integerVector k + x) = UnitAddTorus.mFourier (-m) (torusProjection x) *
        f (integerVector k + x) := by simp [g, torusProjection_add_integerVector]
  change (∫ x, UnitAddTorus.mFourier (-m) x * F x) = ∫ x, g x
  rw [integral_torus_eq_unitCell, integral_eq_tsum_unitCell hg]
  simp_rw [hF, ← tsum_mul_left, ← hgshift]
  apply integral_tsum
  · intro k
    exact (hg.aestronglyMeasurable.comp_measurePreserving
      (measurePreserving_add_left volume (integerVector k))).restrict
  · rw [← lintegral_eq_tsum_unitCell (fun x => ‖g x‖ₑ)]
    exact hg.hasFiniteIntegral.ne
theorem poisson_of_continuous_periodization {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f)
    (F : C(UnitAddTorus (Fin n), ℂ))
    (hF : ∀ x, F (torusProjection x) = ∑' k : Fin n → ℤ, f (integerVector k + x))
    (hs : Summable (latticeFourierSample f)) (x : EuclideanSpace ℝ (Fin n)) :
    (∑' k : Fin n → ℤ, f (integerVector k + x)) =
      ∑' k : Fin n → ℤ, latticeFourierSample f k *
        UnitAddTorus.mFourier k (torusProjection x) := by
  have hcoeff := mFourierCoeff_periodization hf F hF
  have heq : UnitAddTorus.mFourierCoeff F = latticeFourierSample f := funext hcoeff
  have hs' : Summable (UnitAddTorus.mFourierCoeff F) := heq ▸ hs
  rw [← hF]
  simpa only [hcoeff, smul_eq_mul] using
    (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hs' (torusProjection x)).tsum_eq.symm
theorem torusProjection_surjective {n : ℕ} : Function.Surjective (@torusProjection n) := by
  intro x
  choose y hy using fun i => Quotient.exists_rep (x i)
  refine ⟨WithLp.toLp 2 y, ?_⟩
  ext i
  exact hy i
theorem isQuotientMap_torusProjection {n : ℕ} : IsQuotientMap (@torusProjection n) := by
  apply IsOpenMap.isQuotientMap _ continuous_torusProjection torusProjection_surjective
  change IsOpenMap ((Pi.map fun _ : Fin n => ((↑) : ℝ → UnitAddCircle)) ∘ WithLp.ofLp)
  exact (IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
    (Filter.Eventually.of_forall fun _ => Quotient.mk''_surjective)).comp
      (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).isOpenMap
theorem torusProjection_fiber {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (h : torusProjection x = torusProjection y) :
    ∃ k : Fin n → ℤ, x = integerVector k + y := by
  have hi (i : Fin n) : ∃ k : ℤ, (k : ℝ) = x i - y i := by
    have hzero : ((x i - y i : ℝ) : UnitAddCircle) = 0 := by
      simpa [torusProjection] using sub_eq_zero.mpr (congrFun h i)
    simpa only [zsmul_eq_mul, mul_one] using (AddCircle.coe_eq_zero_iff 1).mp hzero
  choose k hk using hi
  refine ⟨k, ?_⟩
  ext i
  change x i = (k i : ℝ) + y i
  linarith [hk i]
theorem integerVector_add {n : ℕ} (k l : Fin n → ℤ) :
    integerVector (k + l) = integerVector k + integerVector l := by
  ext i
  simp [integerVector]
theorem lattice_sum_periodic {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    (∑' l : Fin n → ℤ, f (integerVector l + (integerVector k + x))) =
      ∑' l : Fin n → ℤ, f (integerVector l + x) := by
  simpa only [Equiv.coe_addRight, integerVector_add, add_assoc] using
    (Equiv.addRight k).tsum_eq (fun l : Fin n → ℤ => f (integerVector l + x))
theorem exists_continuous_periodization {n : ℕ} (f : C(EuclideanSpace ℝ (Fin n), ℂ))
    (hs : ∀ K : TopologicalSpace.Compacts (EuclideanSpace ℝ (Fin n)),
      Summable fun k : Fin n → ℤ =>
        ‖(f.comp (ContinuousMap.addLeft (integerVector k))).restrict K‖) :
    ∃ F : C(UnitAddTorus (Fin n), ℂ), ∀ x,
      F (torusProjection x) = ∑' k : Fin n → ℤ, f (integerVector k + x) := by
  classical
  let g : C(EuclideanSpace ℝ (Fin n), ℂ) :=
    ∑' k : Fin n → ℤ, f.comp (ContinuousMap.addLeft (integerVector k))
  have hg (x : EuclideanSpace ℝ (Fin n)) :
      g x = ∑' k : Fin n → ℤ, f (integerVector k + x) := by
    exact (ContinuousMap.tsum_apply (ContinuousMap.summable_of_locally_summable_norm hs) x).symm
  let F : UnitAddTorus (Fin n) → ℂ := fun x => g (torusProjection_surjective x).choose
  have hF (x : EuclideanSpace ℝ (Fin n)) : F (torusProjection x) = g x := by
    have hq := (torusProjection_surjective (torusProjection x)).choose_spec
    obtain ⟨k, hk⟩ := torusProjection_fiber hq
    dsimp [F]
    rw [hk, hg, lattice_sum_periodic, ← hg]
  have hc : Continuous F := isQuotientMap_torusProjection.continuous_iff.mpr (by
    have heq : F ∘ torusProjection = g := funext hF
    rw [heq]
    exact g.continuous)
  exact ⟨⟨F, hc⟩, fun x => (hF x).trans (hg x)⟩
theorem summable_integerWeight (n M : ℕ) (hM : Module.finrank ℤ (integerLattice n) < M) :
    Summable (fun k : Fin n → ℤ => ((1 + ‖integerVector k‖) ^ M)⁻¹) := by
  classical
  have hs0 : Summable (Pi.single (0 : integerLattice n) (1 : ℝ)) :=
    (hasSum_single 0 (by intro b hb; simp [hb])).summable
  have hs := hs0.add
    (ZLattice.summable_norm_pow_inv (integerLattice n) M hM)
  have hw : Summable (fun z : integerLattice n => ((1 + ‖z‖) ^ M)⁻¹) := by
    apply hs.of_nonneg_of_le (fun z => by positivity)
    intro z
    by_cases hz : z = 0
    · subst z
      simp only [norm_zero, add_zero, one_pow, inv_one, Pi.single_eq_same]
      exact le_add_of_nonneg_right (pow_nonneg (by simp) M)
    · simp only [Pi.single_eq_of_ne hz, zero_add]
      simpa only [inv_pow] using (inv_le_inv₀ (by positivity : 0 < (1 + ‖z‖) ^ M)
        (pow_pos (norm_pos_iff.mpr hz) M)).mpr
        (pow_le_pow_left₀ (norm_nonneg z) (by linarith [norm_nonneg z]) M)
  convert (preTransparency := .instances) hw.comp_injective (integerLatticeEquiv n).injective using 1
  funext k
  rfl
theorem schwartz_lattice_locally_summable {n : ℕ}
    (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ)
    (K : TopologicalSpace.Compacts (EuclideanSpace ℝ (Fin n))) :
    Summable (fun k : Fin n → ℤ =>
      ‖(f.toContinuousMap.comp (ContinuousMap.addLeft (integerVector k))).restrict K‖) := by
  classical
  let M := Module.finrank ℤ (integerLattice n) + 1
  let C := 2 ^ M * ((Finset.Iic (M, 0)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) f
  have hC : 0 ≤ C := by positivity
  have hb (x : EuclideanSpace ℝ (Fin n)) : (1 + ‖x‖) ^ M * ‖f x‖ ≤ C := by
    simpa [C] using (SchwartzMap.one_add_le_sup_seminorm_apply
      (𝕜 := ℝ) (m := (M, 0)) (k := M) (n := 0) le_rfl le_rfl f x)
  obtain ⟨R, hR, hbound⟩ := K.isCompact.isBounded.exists_pos_norm_le
  have hmajor (k : Fin n → ℤ) (x : K) :
      ‖f (integerVector k + x)‖ ≤ C * (1 + R) ^ M * ((1 + ‖integerVector k‖) ^ M)⁻¹ := by
    have hnorm : 1 + ‖integerVector k‖ ≤ (1 + R) * (1 + ‖integerVector k + x‖) := by
      have ht := norm_sub_le (integerVector k + (x : EuclideanSpace ℝ (Fin n))) x
      have hx := hbound x x.property
      simp only [add_sub_cancel_right] at ht
      nlinarith [norm_nonneg (integerVector k + (x : EuclideanSpace ℝ (Fin n)))]
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖integerVector k‖) hnorm M
    rw [mul_pow] at hp
    have hmul := mul_le_mul_of_nonneg_right hp (norm_nonneg (f (integerVector k + x)))
    have hdecay := mul_le_mul_of_nonneg_left (hb (integerVector k + x))
      (pow_nonneg (by linarith : 0 ≤ 1 + R) M)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    nlinarith
  apply ((summable_integerWeight n M (by dsimp [M]; omega)).mul_left (C * (1 + R) ^ M)).of_nonneg_of_le
    (fun _ => norm_nonneg _)
  intro k
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  exact hmajor k x
theorem mFourier_torusProjection {n : ℕ} (k : Fin n → ℤ)
    (x : EuclideanSpace ℝ (Fin n)) :
    UnitAddTorus.mFourier k (torusProjection x) =
      Complex.exp (((2 * Real.pi * ⟪x, integerVector k⟫ : ℝ) : ℂ) * Complex.I) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, torusProjection,
    fourier_coe_apply, ← Complex.exp_sum]
  congr 1
  simp only [PiLp.inner_apply, integerVector, RCLike.inner_apply,
    starRingEnd_apply, star_trivial, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  push_cast
  ring
theorem latticeFourierSample_eq_fourier {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (k : Fin n → ℤ) :
    latticeFourierSample f k = 𝓕 f (integerVector k) := by
  rw [latticeFourierSample, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with x
  rw [mFourier_torusProjection]
  have hneg : integerVector (-k) = -integerVector k := by ext i; simp [integerVector]
  simp only [hneg, inner_neg_right, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_ofNat, smul_eq_mul]
  congr 2
  ring
theorem summable_schwartz_lattice {n : ℕ}
    (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) :
    Summable (fun k : Fin n → ℤ => f (integerVector k)) := by
  have hs := ContinuousMap.summable_of_locally_summable_norm (schwartz_lattice_locally_summable f)
  have ha := ((ContinuousMap.evalCLM ℂ (0 : EuclideanSpace ℝ (Fin n))).hasSum hs.hasSum).summable
  convert (preTransparency := .instances) ha using 1
  funext k
  simp only [ContinuousMap.evalCLM_apply, ContinuousMap.comp_apply, ContinuousMap.coe_addLeft,
    add_zero]
  rfl
theorem summable_norm_schwartz_lattice_add {n : ℕ}
    (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    Summable (fun k : Fin n → ℤ => ‖f (integerVector k + x)‖) := by
  let K : TopologicalSpace.Compacts (EuclideanSpace ℝ (Fin n)) :=
    ⟨{x}, isCompact_singleton⟩
  apply (schwartz_lattice_locally_summable f K).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro k
  exact ((f.toContinuousMap.comp (ContinuousMap.addLeft (integerVector k))).restrict K).norm_coe_le_norm
    ⟨x, rfl⟩
theorem schwartz_poisson {n : ℕ} (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∑' k : Fin n → ℤ, f (integerVector k + x)) =
      ∑' k : Fin n → ℤ, 𝓕 f (integerVector k) *
        UnitAddTorus.mFourier k (torusProjection x) := by
  obtain ⟨F, hF⟩ := exists_continuous_periodization f.toContinuousMap
    (schwartz_lattice_locally_summable f)
  have hs : Summable (latticeFourierSample (f : EuclideanSpace ℝ (Fin n) → ℂ)) := by
    convert (preTransparency := .instances) summable_schwartz_lattice (𝓕 f) using 1
    funext k
    rw [latticeFourierSample_eq_fourier, SchwartzMap.fourier_coe]
  simpa only [latticeFourierSample_eq_fourier, ← SchwartzMap.fourier_coe] using
    poisson_of_continuous_periodization f.integrable F hF hs x
end KakeyaTransfer.Analysis.Fourier.WavePackets
end
section
namespace KakeyaTransfer.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ContDiff RealInnerProductSpace FourierTransform
noncomputable def waveAmplitude {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  Complex.exp (-Complex.I * (((T / h) * ‖ξ‖ : ℝ) : ℂ)) * φ ξ
theorem hasCompactSupport_waveAmplitude {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hs : HasCompactSupport φ) (h T : ℝ) : HasCompactSupport (waveAmplitude φ h T) :=
  hs.mul_left
theorem contDiff_waveAmplitude {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    (h T : ℝ) : ContDiff ℝ ∞ (waveAmplitude φ h T) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hξ : ξ = 0
  · subst ξ
    have hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport (waveAmplitude φ h T) := by
      exact fun hz => hzero (tsupport_mul_subset_right hz)
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hz)
  · have hc := Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
      ((contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin n) => T / h) ξ).mul
        (contDiffAt_norm ℝ hξ))
    exact (((contDiffAt_const.mul hc).cexp).mul hφ.contDiffAt)
noncomputable def periodicSchwartzSymbol {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ :=
  ((hasCompactSupport_waveAmplitude hs h T).comp_smul
    (show h * (2 * Real.pi / 100) ≠ 0 by positivity)).toSchwartzMap
      ((contDiff_waveAmplitude hφ hzero h T).comp (by fun_prop))
theorem periodicSchwartzSymbol_apply {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    periodicSchwartzSymbol hs hφ hzero hh T ξ =
      waveAmplitude φ h T ((h * (2 * Real.pi / 100)) • ξ) := rfl
theorem periodicSchwartzSymbol_integer {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (k : Fin n → ℤ) :
    periodicSchwartzSymbol hs hφ hzero hh T (integerVector k) = periodicSymbol φ h T k := by
  rw [periodicSchwartzSymbol_apply]
  unfold waveAmplitude periodicSymbol periodicFrequency
  rw [← smul_smul]
  congr 2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
  field_simp
theorem periodicKernel_eq_inverseSymbol_sum {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    periodicKernel φ h T (torusProjection x) =
      ∑' k : Fin n → ℤ, ((100 : ℂ) ^ n)⁻¹ *
        (𝓕⁻ (periodicSchwartzSymbol hs hφ hzero hh T)) (integerVector k + x) := by
  rw [tsum_mul_left, periodicKernel]
  congr 1
  rw [schwartz_poisson, FourierTransform.fourier_fourierInv_eq]
  apply tsum_congr
  intro k
  rw [periodicSchwartzSymbol_integer]
theorem waveFourier_integrand_identity {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) {h : ℝ} (hh : h ≠ 0) (T : ℝ)
    (X ξ : EuclideanSpace ℝ (Fin n)) :
    Complex.exp (((2 * Real.pi * ⟪ξ, (1 / 100 : ℝ) • X⟫ : ℝ) : ℂ) * Complex.I) *
        waveAmplitude φ h T ((h * (2 * Real.pi / 100)) • ξ) =
      oscillation (euclideanWavePhase X T) h ((h * (2 * Real.pi / 100)) • ξ) *
        φ ((h * (2 * Real.pi / 100)) • ξ) := by
  unfold waveAmplitude oscillation euclideanWavePhase
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [inner_smul_right, real_inner_comm ξ X]
  push_cast
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  field_simp [hh']
  ring
theorem inverseSymbol_eq_semiclassicalKernel {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (X : EuclideanSpace ℝ (Fin n)) :
    ((100 : ℂ) ^ n)⁻¹ * (𝓕⁻ (periodicSchwartzSymbol hs hφ hzero hh T))
      ((1 / 100 : ℝ) • X) =
      (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ * semiclassicalWaveKernel volume φ h T X := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  simp only [smul_eq_mul, periodicSchwartzSymbol_apply]
  simp_rw [waveFourier_integrand_identity φ hh.ne' T X]
  rw [Measure.integral_comp_smul_of_nonneg volume
    (fun ξ => oscillation (euclideanWavePhase X T) h ξ * φ ξ)
    (h * (2 * Real.pi / 100)) (hR := by positivity)]
  simp only [semiclassicalWaveKernel, finrank_euclideanSpace, Fintype.card_fin,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_ofNat]
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hh', hpi]
  have hfactor : (1 / 50 : ℂ) ^ n * (100 : ℂ) ^ n = (2 : ℂ) ^ n := by
    rw [← mul_pow]
    norm_num
  linear_combination -(∫ ξ, oscillation (euclideanWavePhase X T) h ξ * φ ξ) *
    (Real.pi : ℂ) ^ n * (h : ℂ) ^ n * hfactor
theorem periodicKernel_eq_lattice_sum {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (X : EuclideanSpace ℝ (Fin n)) :
    periodicKernel φ h T (torusProjection ((1 / 100 : ℝ) • X)) =
      ∑' k : Fin n → ℤ, (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ *
        semiclassicalWaveKernel volume φ h T (X + (100 : ℝ) • integerVector k) := by
  rw [periodicKernel_eq_inverseSymbol_sum hs hφ hzero hh]
  apply tsum_congr
  intro k
  have hx : integerVector k + (1 / 100 : ℝ) • X =
      (1 / 100 : ℝ) • (X + (100 : ℝ) • integerVector k) := by module
  rw [hx, inverseSymbol_eq_semiclassicalKernel hs hφ hzero hh]
theorem periodicKernel_eq_kernel_add_remainder {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (X : EuclideanSpace ℝ (Fin n)) :
    periodicKernel φ h T (torusProjection ((1 / 100 : ℝ) • X)) =
      (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ *
        (semiclassicalWaveKernel volume φ h T X + periodizationRemainder volume φ h T X) := by
  classical
  have hx (k : Fin n → ℤ) : integerVector k + (1 / 100 : ℝ) • X =
      (1 / 100 : ℝ) • (X + (100 : ℝ) • integerVector k) := by module
  have hsum : Summable (fun k : Fin n → ℤ => (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ *
      semiclassicalWaveKernel volume φ h T (X + (100 : ℝ) • integerVector k)) := by
    apply ((summable_norm_schwartz_lattice_add
      (𝓕⁻ (periodicSchwartzSymbol hs hφ hzero hh T)) ((1 / 100 : ℝ) • X)).of_norm.mul_left
        (((100 : ℂ) ^ n)⁻¹)).congr
    intro k
    rw [hx, inverseSymbol_eq_semiclassicalKernel hs hφ hzero hh]
  have hzeroEq : integerLatticeEquiv n 0 = 0 := by
    apply Subtype.ext
    ext i
    simp [integerLatticeEquiv, integerVector]
  have hz (k : Fin n → ℤ) : integerLatticeEquiv n k = 0 ↔ k = 0 := by
    rw [← hzeroEq]
    exact (integerLatticeEquiv n).injective.eq_iff
  have htail : (∑' k : Fin n → ℤ,
      if k = 0 then 0 else semiclassicalWaveKernel volume φ h T (X + (100 : ℝ) • integerVector k)) =
      periodizationRemainder volume φ h T X := by
    have he := (integerLatticeEquiv n).tsum_eq (periodizationRemainderTerm volume φ h T X)
    unfold periodizationRemainder
    convert (preTransparency := .instances) he using 1
    congr 1
    funext k
    simp only [periodizationRemainderTerm, hz]
    rfl
  rw [periodicKernel_eq_lattice_sum hs hφ hzero hh, hsum.tsum_eq_add_tsum_ite 0]
  have hvec : integerVector (0 : Fin n → ℤ) = 0 := by ext i; simp [integerVector]
  simp only [hvec, smul_zero, add_zero]
  rw [mul_add]
  congr 1
  rw [← htail, ← tsum_mul_left]
  apply tsum_congr
  intro k
  split_ifs <;> simp
end KakeyaTransfer.Analysis.Fourier.WavePackets
end
section
open _root_.MeasureTheory FourierTransform
open scoped Real
noncomputable section
namespace KakeyaTransfer.Analysis.Fourier.Wave
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev WaveL2 (n : ℕ) := Lp (α := Space n) ℂ 2
def wavePhase {n : ℕ} (t : ℝ) (ξ : Space n) : ℂ :=
  Complex.exp (((-2 * Real.pi * t * ‖ξ‖ : ℝ) : ℂ) * Complex.I)
@[simp] theorem norm_wavePhase {n : ℕ} (t : ℝ) (ξ : Space n) :
    ‖wavePhase t ξ‖ = 1 := by
  simp [wavePhase, Complex.norm_exp]
theorem continuous_wavePhase {n : ℕ} (t : ℝ) :
    Continuous (wavePhase (n := n) t) := by
  unfold wavePhase
  fun_prop
private theorem memLp_wavePhase_mul {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    MemLp (fun ξ ↦ wavePhase t ξ * f ξ) 2 := by
  apply (Lp.memLp f).congr_norm
    ((continuous_wavePhase t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  exact Filter.Eventually.of_forall fun ξ ↦ by simp
def phaseMultiply {n : ℕ} (t : ℝ) (f : WaveL2 n) : WaveL2 n :=
  (memLp_wavePhase_mul t f).toLp _
theorem phaseMultiply_coe {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    (phaseMultiply t f : Space n → ℂ) =ᵐ[volume] fun ξ ↦ wavePhase t ξ * f ξ :=
  MemLp.coeFn_toLp _
@[simp] theorem norm_phaseMultiply {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    ‖phaseMultiply t f‖ = ‖f‖ := by
  rw [phaseMultiply, Lp.norm_toLp, Lp.norm_def]
  congr 1
  apply momentNormEq
    ((continuous_wavePhase t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Lp.aestronglyMeasurable f)
  exact Filter.Eventually.of_forall fun ξ ↦ by simp
def halfWaveL2 {n : ℕ} (t : ℝ) (f : WaveL2 n) : WaveL2 n :=
  (Lp.fourierTransformₗᵢ (Space n) ℂ).symm
    (phaseMultiply t ((Lp.fourierTransformₗᵢ (Space n) ℂ) f))
@[simp] theorem norm_halfWaveL2 {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    ‖halfWaveL2 t f‖ = ‖f‖ := by
  simp [halfWaveL2]
@[simp] theorem wavePhase_zero {n : ℕ} (ξ : Space n) : wavePhase 0 ξ = 1 := by
  simp [wavePhase]
theorem wavePhase_add {n : ℕ} (s t : ℝ) (ξ : Space n) :
    wavePhase (s + t) ξ = wavePhase s ξ * wavePhase t ξ := by
  simp only [wavePhase, mul_add, add_mul, Complex.ofReal_add, Complex.exp_add]
@[simp] theorem phaseMultiply_zero {n : ℕ} (f : WaveL2 n) :
    phaseMultiply 0 f = f := by
  apply Lp.ext
  filter_upwards [phaseMultiply_coe 0 f] with ξ hξ
  simpa using hξ
theorem phaseMultiply_add {n : ℕ} (s t : ℝ) (f : WaveL2 n) :
    phaseMultiply (s + t) f = phaseMultiply s (phaseMultiply t f) := by
  apply Lp.ext
  filter_upwards [phaseMultiply_coe (s + t) f,
    phaseMultiply_coe s (phaseMultiply t f), phaseMultiply_coe t f] with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃, wavePhase_add, mul_assoc]
theorem phaseMultiply_map_add {n : ℕ} (t : ℝ) (f g : WaveL2 n) :
    phaseMultiply t (f + g) = phaseMultiply t f + phaseMultiply t g := by
  apply Lp.ext
  filter_upwards [phaseMultiply_coe t (f + g), phaseMultiply_coe t f,
    phaseMultiply_coe t g, Lp.coeFn_add f g,
    Lp.coeFn_add (phaseMultiply t f) (phaseMultiply t g)] with ξ h h₁ h₂ h₃ h₄
  simp only [h, h₄, h₃, Pi.add_apply, h₁, h₂, mul_add]
theorem phaseMultiply_map_smul {n : ℕ} (t : ℝ) (c : ℂ) (f : WaveL2 n) :
    phaseMultiply t (c • f) = c • phaseMultiply t f := by
  apply Lp.ext
  filter_upwards [phaseMultiply_coe t (c • f), phaseMultiply_coe t f,
    Lp.coeFn_smul c f, Lp.coeFn_smul c (phaseMultiply t f)] with ξ h h₁ h₂ h₃
  simp only [h, h₃, h₂, Pi.smul_apply, h₁, smul_eq_mul]
  ring
def phaseMultiplyEquiv {n : ℕ} (t : ℝ) : WaveL2 n ≃ₗᵢ[ℂ] WaveL2 n where
  toFun := phaseMultiply t
  invFun := phaseMultiply (-t)
  left_inv f := by rw [← phaseMultiply_add]; simp
  right_inv f := by rw [← phaseMultiply_add]; simp
  map_add' := phaseMultiply_map_add t
  map_smul' := phaseMultiply_map_smul t
  norm_map' := norm_phaseMultiply t
def halfWaveEquiv {n : ℕ} (t : ℝ) : WaveL2 n ≃ₗᵢ[ℂ] WaveL2 n :=
  (Lp.fourierTransformₗᵢ (Space n) ℂ).trans
    ((phaseMultiplyEquiv t).trans (Lp.fourierTransformₗᵢ (Space n) ℂ).symm)
@[simp] theorem halfWaveEquiv_apply {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    halfWaveEquiv t f = halfWaveL2 t f := rfl
@[simp] theorem halfWaveL2_zero {n : ℕ} (f : WaveL2 n) : halfWaveL2 0 f = f := by
  simp [halfWaveL2]
end KakeyaTransfer.Analysis.Fourier.Wave
end
end
section
open KakeyaTransfer.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace KakeyaTransfer.Analysis.Fourier.LocalSmoothing
def criticalExponent (n : ℕ) : ℝ := 2 * n / (n - 1)
def angularFourier {n : ℕ} (f : Space n → ℂ) (ξ : Space n) : ℂ :=
  ∫ x, Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * f x
def angularInverse {n : ℕ} (g : Space n → ℂ) (x : Space n) : ℂ :=
  (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
    ∫ ξ, Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * g ξ
def frequencyHalfWave {n : ℕ} (φ : Space n → ℂ) (h t : ℝ)
    (f : Space n → ℂ) : Space n → ℂ :=
  angularInverse (fun ξ ↦ Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) *
    φ (h • ξ) * angularFourier f ξ)
def observationMeasure (n : ℕ) : Measure (Space n × ℝ) :=
  volume.prod (volume.restrict (Set.Icc 1 2))
def LogarithmicRefinement : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ φ : Space n → ℂ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → 0 ∉ tsupport φ →
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (fun z : Space n × ℝ ↦ frequencyHalfWave φ h z.2 f z.1)
        (ENNReal.ofReal (criticalExponent n)) (observationMeasure n) ∧
      eLpNorm (fun z : Space n × ℝ ↦ frequencyHalfWave φ h z.2 f z.1)
        (ENNReal.ofReal (criticalExponent n)) (observationMeasure n) ≤
      ENNReal.ofReal (C * (1 + Real.log (1 / h)) ^ (2 * n + 5)) *
        eLpNorm f (ENNReal.ofReal (criticalExponent n)) volume
end KakeyaTransfer.Analysis.Fourier.LocalSmoothing
end
end
section
namespace KakeyaTransfer.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ContDiff RealInnerProductSpace
theorem scaled_wave_integral {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (X : EuclideanSpace ℝ (Fin n)) :
    (∫ ξ, oscillation (euclideanWavePhase X T) 1 ξ * φ (h • ξ)) =
      semiclassicalWaveKernel volume φ h T X := by
  have hp (ξ : EuclideanSpace ℝ (Fin n)) :
      oscillation (euclideanWavePhase X T) 1 ξ =
        oscillation (euclideanWavePhase X T) h (h • ξ) := by
    unfold oscillation euclideanWavePhase
    congr 2
    rw [inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    field_simp
  simp_rw [hp]
  rw [Measure.integral_comp_smul_of_nonneg volume
    (fun ξ => oscillation (euclideanWavePhase X T) h ξ * φ ξ) h (hR := hh.le)]
  simp only [semiclassicalWaveKernel, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
theorem wave_phase_factorization {n : ℕ} (X Y ξ : EuclideanSpace ℝ (Fin n)) (T : ℝ) :
    Complex.exp (Complex.I * (⟪X, ξ⟫ : ℂ)) *
        (Complex.exp (-Complex.I * ((T * ‖ξ‖ : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (⟪Y, ξ⟫ : ℂ))) =
      oscillation (euclideanWavePhase (X - Y) T) 1 ξ := by
  rw [← Complex.exp_add, ← Complex.exp_add]
  unfold oscillation euclideanWavePhase
  congr 1
  simp only [inner_sub_left, div_one]
  push_cast
  ring
theorem frequencyHalfWave_eq_integral_kernel {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : Continuous φ) (hs : HasCompactSupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) (X : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun Y => semiclassicalWaveKernel volume φ h T (X - Y) * f Y) ∧
    KakeyaTransfer.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h T f X =
      (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ *
        ∫ Y, semiclassicalWaveKernel volume φ h T (X - Y) * f Y := by
  let G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℂ := fun q =>
    oscillation (euclideanWavePhase (X - q.2) T) 1 q.1 * φ (h • q.1) * f q.2
  have hcut : Integrable (fun ξ => φ (h • ξ)) :=
    (hφ.comp (continuous_const.smul continuous_id)).integrable_of_hasCompactSupport
      (hs.comp_smul hh.ne')
  have hosc : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      oscillation (euclideanWavePhase (X - q.2) T) 1 q.1) := by
    unfold oscillation euclideanWavePhase
    fun_prop
  have hG : Integrable G (volume.prod volume) := by
    apply (hcut.norm.mul_prod hf.norm).mono
      ((hosc.aestronglyMeasurable.mul hcut.aestronglyMeasurable.comp_fst).mul
        hf.aestronglyMeasurable.comp_snd)
    filter_upwards [] with q
    simp [norm_mul, norm_oscillation]
  have hinner (Y : EuclideanSpace ℝ (Fin n)) :
      (∫ ξ, G (ξ, Y)) = semiclassicalWaveKernel volume φ h T (X - Y) * f Y := by
    dsimp [G]
    rw [integral_mul_const, scaled_wave_integral φ hh]
  refine ⟨?_, ?_⟩
  · simpa only [hinner] using hG.integral_prod_right
  · unfold KakeyaTransfer.Analysis.Fourier.LocalSmoothing.frequencyHalfWave KakeyaTransfer.Analysis.Fourier.LocalSmoothing.angularInverse KakeyaTransfer.Analysis.Fourier.LocalSmoothing.angularFourier
    simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
    congr 1
    trans ∫ ξ, ∫ Y, G (ξ, Y)
    · apply integral_congr_ae
      filter_upwards [] with ξ
      simp_rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with Y
      dsimp [G]
      rw [← wave_phase_factorization X Y ξ T]
      ring
    · rw [integral_integral_swap hG]
      apply integral_congr_ae
      filter_upwards [] with Y
      exact hinner Y
end KakeyaTransfer.Analysis.Fourier.WavePackets
end
section
namespace KakeyaTransfer.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable local instance unitInst252_1 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance unitInst252_2 : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance unitInst252_3 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
noncomputable def torusInput {n : ℕ} {F : Type*} (f : EuclideanSpace ℝ (Fin n) → F)
    (x : UnitAddTorus (Fin n)) : F :=
  f ((100 : ℝ) • WithLp.toLp 2
    ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => -(1/2 : ℝ))) x).val)
theorem torusInput_coe {n : ℕ} {F : Type*} (f : EuclideanSpace ℝ (Fin n) → F) (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ Set.Ioc (-(1/2 : ℝ)) (-(1/2 : ℝ) + 1)) :
    torusInput f (fun i => (x i : UnitAddCircle)) = f ((100 : ℝ) • WithLp.toLp 2 x) := by
  have he : (fun i => (x i : UnitAddCircle)) =
      (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => -(1/2 : ℝ))).symm ⟨x, hx⟩ := rfl
  unfold torusInput
  rw [he, MeasurableEquiv.apply_symm_apply]
theorem measurable_torusInput {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Measurable f) :
    Measurable (torusInput f) := by
  have hc : Continuous (fun x : Fin n → ℝ => (100 : ℝ) • WithLp.toLp 2 x) := by fun_prop
  exact hf.comp (hc.measurable.comp (measurable_subtype_coe.comp
    (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => -(1/2 : ℝ))).measurable))
theorem integral_torusInput_pairing {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (hs : Function.support f ⊆ coordinateCube n 5) (g : UnitAddTorus (Fin n) → ℂ) :
    (∫ x, g x * torusInput f x) = ((100 : ℂ) ^ n)⁻¹ *
      ∫ Y, g (torusProjection ((1 / 100 : ℝ) • Y)) * f Y := by
  rw [UnitAddTorus.integral_preimage _ (fun _ : Fin n => -(1/2 : ℝ))]
  have hp : (fun x : Fin n → ℝ => g (fun i => (x i : UnitAddCircle)) *
      torusInput f (fun i => (x i : UnitAddCircle))) =ᵐ[
      volume.restrict {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ioc (-(1/2 : ℝ)) (-(1/2 : ℝ) + 1)}]
      (fun x => g (fun i => (x i : UnitAddCircle)) * f ((100 : ℝ) • WithLp.toLp 2 x)) := by
    apply ae_restrict_of_forall_mem (by measurability)
    intro x hx
    dsimp only
    rw [torusInput_coe f x hx]
  rw [integral_congr_ae hp]
  have hsupport : Function.support (fun x : Fin n → ℝ =>
      g (fun i => (x i : UnitAddCircle)) * f ((100 : ℝ) • WithLp.toLp 2 x)) ⊆
      {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ioc (-(1/2 : ℝ)) (-(1/2 : ℝ) + 1)} := by
    intro x hx i
    have hf : f ((100 : ℝ) • WithLp.toLp 2 x) ≠ 0 := (mul_ne_zero_iff.mp hx).2
    have hi := hs hf i
    change |100 * x i| ≤ 5 at hi
    constructor <;> nlinarith [abs_le.mp hi]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    by_contra hfx
    exact hx (hsupport hfx))]
  have hchange := (PiLp.volume_preserving_ofLp (Fin n)).integral_comp
    (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).measurableEmbedding
    (fun x : Fin n → ℝ => g (fun i => (x i : UnitAddCircle)) * f ((100 : ℝ) • WithLp.toLp 2 x))
  rw [← hchange]
  have hpoint (x : EuclideanSpace ℝ (Fin n)) :
      g (fun i => (x i : UnitAddCircle)) * f ((100 : ℝ) • x) =
      (fun Y => g (torusProjection ((1 / 100 : ℝ) • Y)) * f Y) ((100 : ℝ) • x) := by
    have he : (1 / 100 : ℝ) • ((100 : ℝ) • x) = x := by module
    dsimp only
    rw [he]
    rfl
  simp_rw [hpoint]
  have hi := Measure.integral_comp_smul_of_nonneg volume
    (fun Y : EuclideanSpace ℝ (Fin n) => g (torusProjection ((1 / 100 : ℝ) • Y)) * f Y)
    (100 : ℝ) (hR := by norm_num)
  simpa only [finrank_euclideanSpace, Fintype.card_fin, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat] using hi
theorem lintegral_torusInput {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (hs : Function.support f ⊆ coordinateCube n 5) :
    (∫⁻ x, torusInput f x) = ((100 : ℝ≥0∞) ^ n)⁻¹ * ∫⁻ Y, f Y := by
  rw [UnitAddTorus.lintegral_preimage _ (fun _ : Fin n => -(1/2 : ℝ))]
  have hp : (fun x : Fin n → ℝ => torusInput f (fun i => (x i : UnitAddCircle))) =ᵐ[
      volume.restrict {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ioc (-(1/2 : ℝ)) (-(1/2 : ℝ) + 1)}]
      (fun x => f ((100 : ℝ) • WithLp.toLp 2 x)) := by
    apply ae_restrict_of_forall_mem (by measurability)
    intro x hx
    exact torusInput_coe f x hx
  rw [lintegral_congr_ae hp]
  have hsupport : Function.support (fun x : Fin n → ℝ => f ((100 : ℝ) • WithLp.toLp 2 x)) ⊆
      {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ioc (-(1/2 : ℝ)) (-(1/2 : ℝ) + 1)} := by
    intro x hx i
    have hi := hs hx i
    change |100 * x i| ≤ 5 at hi
    constructor <;> nlinarith [abs_le.mp hi]
  rw [setLIntegral_eq_of_support_subset hsupport]
  have hchange := (PiLp.volume_preserving_ofLp (Fin n)).lintegral_comp_emb
    (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).measurableEmbedding
    (fun x : Fin n → ℝ => f ((100 : ℝ) • WithLp.toLp 2 x))
  rw [← hchange]
  have hi := lintegral_map_equiv (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) f
    (Homeomorph.smulOfNeZero (100 : ℝ) (by norm_num)).toMeasurableEquiv
  change (∫⁻ x, f x ∂Measure.map (fun x => (100 : ℝ) • x) volume) =
    (∫⁻ x, f ((100 : ℝ) • x)) at hi
  change (∫⁻ x, f ((100 : ℝ) • x)) = _
  rw [← hi]
  rw [Measure.map_addHaar_smul volume (by norm_num), lintegral_smul_measure]
  simp [finrank_euclideanSpace, ENNReal.ofReal_pow, ENNReal.ofReal_inv_of_pos]
theorem eLpNorm_torusInput {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (hm : Measurable f) (hs : Function.support f ⊆ coordinateCube n 5)
    {p : ℝ≥0∞} (hp : p ≠ 0) (hptop : p ≠ ⊤) :
    eLpNorm (torusInput f) p volume =
      (((100 : ℝ≥0∞) ^ n)⁻¹) ^ (1 / p.toReal) * eLpNorm f p volume := by
  rw [integrableMoment hp hptop
      (measurable_torusInput hm).aestronglyMeasurable,
    integrableMoment hp hptop hm.aestronglyMeasurable]
  have hsp : Function.support (fun x => ‖f x‖ₑ ^ p.toReal) ⊆ coordinateCube n 5 := by
    intro x hx
    apply hs
    intro hf
    apply hx
    simp [hf, ENNReal.toReal_pos hp hptop]
  have he : (fun x => ‖torusInput f x‖ₑ ^ p.toReal) =
      torusInput (fun x => ‖f x‖ₑ ^ p.toReal) := rfl
  rw [he, lintegral_torusInput _ hsp, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
theorem integrable_torusInput {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hm : Measurable f) (hf : Integrable f)
    (hs : Function.support f ⊆ coordinateCube n 5) : Integrable (torusInput f) := by
  apply memLp_one_iff_integrable.mp
  refine ⟨(measurable_torusInput hm).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_torusInput f hm hs one_ne_zero ENNReal.one_ne_top]
  apply ENNReal.mul_lt_top
  · norm_num; positivity
  · exact (memLp_one_iff_integrable.mpr hf).eLpNorm_lt_top
theorem torusProjection_sub {n : ℕ} (X Y : EuclideanSpace ℝ (Fin n)) :
    torusProjection X - torusProjection Y = torusProjection (X - Y) := by
  ext i
  simp [torusProjection]
theorem periodicHalfWave_local_comparison {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hm : Measurable f) (hf : Integrable f)
    (hsf : Function.support f ⊆ coordinateCube n 5)
    {h T : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hT₀ : 0 ≤ T) (hT₁ : T ≤ 2)
    {X : EuclideanSpace ℝ (Fin n)} (hX : X ∈ coordinateCube n (1 / 2)) :
    periodicHalfWave φ h T (torusInput f) (torusProjection ((1 / 100 : ℝ) • X)) =
      KakeyaTransfer.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h T f X +
        (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ * periodizationError volume φ f h T X := by
  obtain ⟨C, hC, hb⟩ := periodizationError_bound (μ := volume) hφ hzero hs 0
  have hR := (hb f hf (Filter.Eventually.of_forall fun Y hY => hsf hY)
    X T h hX hT₀ hT₁ hh hh₁).1
  have hK := (frequencyHalfWave_eq_integral_kernel hφ.continuous hs hh T hf X).1
  rw [periodicHalfWave_eq_kernel_integral hs hh T (integrable_torusInput hm hf hsf),
    integral_torusInput_pairing f hsf]
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n (by norm_num)), one_mul]
  have hq (Y : EuclideanSpace ℝ (Fin n)) :
      torusProjection ((1 / 100 : ℝ) • X) - torusProjection ((1 / 100 : ℝ) • Y) =
        torusProjection ((1 / 100 : ℝ) • (X - Y)) := by
    rw [torusProjection_sub, smul_sub]
  simp_rw [hq, periodicKernel_eq_kernel_add_remainder hs hφ hzero hh, mul_assoc,
    add_mul]
  rw [integral_const_mul, integral_add hK hR,
    (frequencyHalfWave_eq_integral_kernel hφ.continuous hs hh T hf X).2]
  unfold periodizationError
  ring
end KakeyaTransfer.Analysis.Fourier.WavePackets
end
section
namespace KakeyaTransfer.Analysis.Fourier.WavePackets
open _root_.MeasureTheory UnitAddTorus
open scoped ENNReal ContDiff
noncomputable local instance unitInst253_1 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance unitInst253_2 : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance unitInst253_3 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem lintegral_local_torus_pullback_le {n : ℕ} (g : UnitAddTorus (Fin n) → ℝ≥0∞) :
    (∫⁻ Y in coordinateCube n (1 / 2), g (torusProjection ((1 / 100 : ℝ) • Y))) ≤
      (100 : ℝ≥0∞) ^ n * ∫⁻ x, g x := by
  let F : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    (coordinateCube n (1 / 2)).indicator (fun Y => g (torusProjection ((1 / 100 : ℝ) • Y)))
  have hsF : Function.support F ⊆ coordinateCube n 5 := by
    intro Y hY i
    have hmem : Y ∈ coordinateCube n (1 / 2) := Set.support_indicator_subset hY
    exact (hmem i).trans (by norm_num)
  have hpoint (x : UnitAddTorus (Fin n)) : torusInput F x ≤ g x := by
    let r := WithLp.toLp 2
      ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => -(1/2 : ℝ))) x).val
    have hq : torusProjection r = x := by
      exact (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => -(1/2 : ℝ))).symm_apply_apply x
    change F ((100 : ℝ) • r) ≤ g x
    by_cases hr : (100 : ℝ) • r ∈ coordinateCube n (1 / 2)
    · simp only [F, Set.indicator_of_mem hr]
      have he : (1 / 100 : ℝ) • ((100 : ℝ) • r) = r := by module
      rw [he, hq]
    · simp only [F, Set.indicator_of_notMem hr, zero_le]
  have hi : ((100 : ℝ≥0∞) ^ n)⁻¹ * ∫⁻ Y, F Y ≤ ∫⁻ x, g x := by
    rw [← lintegral_torusInput F hsF]
    exact lintegral_mono hpoint
  have hm := mul_le_mul_right hi ((100 : ℝ≥0∞) ^ n)
  rw [← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul] at hm
  simpa only [F, lintegral_indicator (measurableSet_coordinateCube n (1 / 2))] using hm
noncomputable def periodicSpacetimeMeasure (n : ℕ) : Measure (ℝ × UnitAddTorus (Fin n)) :=
  (volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume
theorem measurable_periodicHalfWave_spacetime {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ) (f : UnitAddTorus (Fin n) → ℂ) :
    Measurable (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 f q.2) := by
  apply Measurable.tsum
  intro k
  have hc : Continuous (fun q : ℝ × UnitAddTorus (Fin n) =>
      periodicSymbol φ h q.1 k * mFourierCoeff f k * mFourier k q.2) := by
    unfold periodicSymbol
    fun_prop
  exact hc.measurable
theorem eLpNorm_local_torus_pullback_le {n : ℕ}
    (g : ℝ × UnitAddTorus (Fin n) → ℂ) (hg : Measurable g)
    {p : ℝ≥0∞} (hp : p ≠ 0) (hptop : p ≠ ⊤) :
    eLpNorm (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
      g (q.1, torusProjection ((1 / 100 : ℝ) • q.2))) p (localSpacetimeMeasure volume) ≤
      ((100 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) * eLpNorm g p (periodicSpacetimeMeasure n) := by
  have hpull : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
      g (q.1, torusProjection ((1 / 100 : ℝ) • q.2))) :=
    hg.comp (measurable_fst.prodMk ((continuous_torusProjection.measurable).comp
      (by fun_prop)))
  rw [integrableMoment hp hptop hpull.aestronglyMeasurable,
    integrableMoment hp hptop hg.aestronglyMeasurable,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  apply ENNReal.rpow_le_rpow
  · rw [localSpacetimeMeasure, periodicSpacetimeMeasure,
      lintegral_prod _ (hpull.enorm.pow_const _).aemeasurable,
      lintegral_prod _ (hg.enorm.pow_const _).aemeasurable,
      ← lintegral_const_mul' _ _ (by finiteness)]
    apply lintegral_mono
    intro T
    exact lintegral_local_torus_pullback_le (fun x => ‖g (T, x)‖ₑ ^ p.toReal)
  · positivity
theorem frequencyHalfWave_local_transfer {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ≥0∞), 1 ≤ p → p ≠ ⊤ →
      ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, Measurable f → MemLp f p volume →
      Function.support f ⊆ coordinateCube n 5 →
      ∀ h : ℝ, 0 < h → h ≤ 1 →
      eLpNorm (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
        KakeyaTransfer.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2) p (localSpacetimeMeasure volume) ≤
        ((100 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) *
          eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
            periodicHalfWave φ h q.1 (torusInput f) q.2) p (periodicSpacetimeMeasure n) +
          ENNReal.ofReal (C * h ^ N) * eLpNorm f p volume := by
  obtain ⟨C, hC, hbound⟩ := periodizationError_local_bound hφ hzero hs N
  let P : ℂ := (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹
  refine ⟨‖P‖ * C, mul_nonneg (norm_nonneg P) hC, ?_⟩
  intro p hp hptop f hm hf hsupport h hh hh₁
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hp)
  have hsAE : ∀ᵐ Y ∂volume, f Y ≠ 0 → Y ∈ coordinateCube n 5 :=
    Filter.Eventually.of_forall fun Y hY => hsupport hY
  have hfi : Integrable f := integrable_of_memLp_of_ae_support
    (measurableSet_coordinateCube n 5) (by rw [volume_coordinateCube]; finiteness) hp hf hsAE
  let G := fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 (torusInput f) q.2
  let E := fun q : ℝ × EuclideanSpace ℝ (Fin n) => periodizationError volume φ f h q.1 q.2
  have hG : Measurable G := measurable_periodicHalfWave_spacetime φ h (torusInput f)
  have hboth : ∀ᵐ q ∂localSpacetimeMeasure (volume : Measure (EuclideanSpace ℝ (Fin n))),
      q.1 ∈ Set.Icc (1 : ℝ) 2 ∧ q.2 ∈ coordinateCube n (1 / 2) :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod (measurableSet_coordinateCube _ _))).mpr
      ((ae_restrict_mem measurableSet_Icc).mono fun T hT =>
        (ae_restrict_mem (measurableSet_coordinateCube _ _)).mono fun X hX => ⟨hT, hX⟩)
  have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin n) => KakeyaTransfer.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2) =ᵐ[
      localSpacetimeMeasure volume]
      (fun q => G (q.1, torusProjection ((1 / 100 : ℝ) • q.2)) - P * E q) := by
    filter_upwards [hboth] with q hq
    have he := periodicHalfWave_local_comparison hφ hs hzero hm hfi hsupport hh hh₁
      (by linarith [hq.1.1]) hq.1.2 hq.2
    dsimp [G, E, P]
    exact (eq_sub_iff_add_eq.mpr he.symm)
  rw [eLpNorm_congr_ae heq]
  have hme : Measurable E := (stronglyMeasurable_periodizationError_spacetime
    hφ.continuous hs h hfi.aestronglyMeasurable).measurable
  have hmg : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
      G (q.1, torusProjection ((1 / 100 : ℝ) • q.2))) :=
    hG.comp (measurable_fst.prodMk ((continuous_torusProjection.measurable).comp
      (by fun_prop)))
  apply (eLpNorm_sub_le hmg.aestronglyMeasurable
    (measurable_const.mul hme).aestronglyMeasurable hp).trans
  apply add_le_add (eLpNorm_local_torus_pullback_le G hG hp0 hptop)
  have hmul : eLpNorm (fun q => P * E q) p (localSpacetimeMeasure volume) =
      ENNReal.ofReal ‖P‖ * eLpNorm E p (localSpacetimeMeasure volume) := by
    rw [ofReal_norm]
    convert (preTransparency := .instances) eLpNorm_const_smul P E p (localSpacetimeMeasure volume) using 1
  change eLpNorm (fun q => P * E q) p (localSpacetimeMeasure volume) ≤ _
  rw [hmul]
  calc
    _ ≤ ENNReal.ofReal ‖P‖ * (ENNReal.ofReal (C * h ^ N) * eLpNorm f p volume) := by
      gcongr
      exact (hbound f p hp hf hsAE h hh hh₁).2
    _ = ENNReal.ofReal (‖P‖ * C * h ^ N) * eLpNorm f p volume := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (norm_nonneg P)]
      congr 2
      ring
theorem local_bound_of_periodic_bound {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ≥0∞), 1 ≤ p → p ≠ ⊤ →
      ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ B : ℝ≥0∞,
      (∀ g : UnitAddTorus (Fin n) → ℂ, Measurable g → MemLp g p volume →
        eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 g q.2)
          p (periodicSpacetimeMeasure n) ≤ B * eLpNorm g p volume) →
      ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, Measurable f → MemLp f p volume →
      Function.support f ⊆ coordinateCube n 5 →
      eLpNorm (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
        KakeyaTransfer.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2) p (localSpacetimeMeasure volume) ≤
        (B + ENNReal.ofReal (C * h ^ N)) * eLpNorm f p volume := by
  obtain ⟨C, hC, hb⟩ := frequencyHalfWave_local_transfer hφ hs hzero N
  refine ⟨C, hC, ?_⟩
  intro p hp hptop h hh hh₁ B hper f hm hf hsf
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hp)
  have hinput : MemLp (torusInput f) p volume := by
    refine ⟨(measurable_torusInput hm).aestronglyMeasurable, ?_⟩
    rw [eLpNorm_torusInput f hm hsf hp0 hptop]
    exact ENNReal.mul_lt_top (by finiteness) hf.eLpNorm_lt_top
  have hscale : ((100 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) *
      eLpNorm (torusInput f) p volume = eLpNorm f p volume := by
    rw [eLpNorm_torusInput f hm hsf hp0 hptop, ← mul_assoc,
      ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_inv_cancel (by positivity) (by finiteness), ENNReal.one_rpow, one_mul]
  calc
    _ ≤ ((100 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) *
          eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
            periodicHalfWave φ h q.1 (torusInput f) q.2) p (periodicSpacetimeMeasure n) +
          ENNReal.ofReal (C * h ^ N) * eLpNorm f p volume := hb p hp hptop f hm hf hsf h hh hh₁
    _ ≤ ((100 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) *
          (B * eLpNorm (torusInput f) p volume) +
          ENNReal.ofReal (C * h ^ N) * eLpNorm f p volume := by
      gcongr
      exact hper (torusInput f) (measurable_torusInput hm) hinput
    _ = _ := by rw [mul_left_comm _ B, hscale, add_mul]
end KakeyaTransfer.Analysis.Fourier.WavePackets
end
section
namespace KakeyaTransfer.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal
def translatedCube (n : ℕ) (r : ℝ) (k : Fin n → ℤ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x - integerVector k ∈ coordinateCube n r}
theorem measurableSet_translatedCube (n : ℕ) (r : ℝ) (k : Fin n → ℤ) :
    MeasurableSet (translatedCube n r k) :=
  (measurableSet_coordinateCube n r).preimage (by fun_prop)
theorem enlarged_cube_multiplicity {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (a : ℝ≥0∞) :
    (∑' k : Fin n → ℤ, (translatedCube n 5 k).indicator (fun _ => a) x) ≤
      (11 : ℝ≥0∞) ^ n * a := by
  classical
  let S : Finset (Fin n → ℤ) := Fintype.piFinset fun i => Finset.Icc (⌊x i⌋ - 5) (⌊x i⌋ + 5)
  have hS : ∀ k, x ∈ translatedCube n 5 k → k ∈ S := by
    intro k hk
    apply Fintype.mem_piFinset.mpr
    intro i
    have hi := hk i
    change |x i - (k i : ℝ)| ≤ 5 at hi
    have hl := Int.floor_le (x i)
    have hu := Int.lt_floor_add_one (x i)
    apply Finset.mem_Icc.mpr
    constructor
    · exact_mod_cast (show (⌊x i⌋ : ℝ) - 5 ≤ k i by linarith [abs_le.mp hi])
    · have hh : k i < ⌊x i⌋ + 6 := by
        exact_mod_cast (show (k i : ℝ) < (⌊x i⌋ : ℝ) + 6 by linarith [abs_le.mp hi])
      omega
  have hcard : S.card = 11 ^ n := by
    simp [S, Fintype.card_piFinset, Int.card_Icc, show ∀ z : ℤ, z + 5 + 1 - (z - 5) = 11 by omega]
  rw [tsum_eq_sum (s := S) (fun k hk => Set.indicator_of_notMem (fun hx => hk (hS k hx)) _)]
  calc
    _ ≤ ∑ k ∈ S, a := Finset.sum_le_sum fun k _ => Set.indicator_le_self _ _ x
    _ = (11 : ℝ≥0∞) ^ n * a := by simp [hcard]
theorem tsum_lintegral_enlargedCube_le {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hu : Measurable u) :
    (∑' k : Fin n → ℤ, ∫⁻ x in translatedCube n 5 k, u x) ≤
      (11 : ℝ≥0∞) ^ n * ∫⁻ x, u x := by
  simp_rw [← lintegral_indicator (measurableSet_translatedCube n 5 _)]
  rw [← lintegral_tsum fun k => (hu.indicator (measurableSet_translatedCube n 5 k)).aemeasurable,
    ← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono
  intro x
  exact enlarged_cube_multiplicity x (u x)
noncomputable def cubeSpacetimeMeasure (n : ℕ) (k : Fin n → ℤ) :
    Measure (ℝ × EuclideanSpace ℝ (Fin n)) :=
  (volume.restrict (Set.Icc (1 : ℝ) 2)).prod (volume.restrict (translatedCube n (1 / 2) k))
theorem eLpNorm_rpow_eq_lintegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℂ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p μ ^ p.toReal = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ := by
  rw [integrableMoment hp0 hptop hf, ← ENNReal.rpow_mul]
  simp [ENNReal.toReal_ne_zero.mpr ⟨hp0, hptop⟩]
end KakeyaTransfer.Analysis.Fourier.WavePackets
end
section
namespace KakeyaTransfer.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal ContDiff
noncomputable local instance unitInst255_1 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance unitInst255_2 : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance unitInst255_3 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem measurable_frequencyHalfWave_spacetime {n : ℕ}
    {φ f : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : Continuous φ)
    (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h) (hm : Measurable f) (hf : Integrable f) :
    Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin n) => KakeyaTransfer.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2) := by
  have he : (fun q : ℝ × EuclideanSpace ℝ (Fin n) => KakeyaTransfer.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2) =
      (fun q => (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ *
        ∫ Y, semiclassicalWaveKernel volume φ h q.1 (q.2 - Y) * f Y) := by
    funext q
    exact (frequencyHalfWave_eq_integral_kernel hφ hs hh q.1 hf q.2).2
  rw [he]
  apply measurable_const.mul
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right' (f := fun q :
    (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) =>
      semiclassicalWaveKernel volume φ h q.1.1 (q.1.2 - q.2) * f q.2)
  apply Measurable.stronglyMeasurable
  exact ((continuous_semiclassicalWaveKernel_spacetime hφ hs h).measurable.comp
    ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).sub measurable_snd))).mul
    (hm.comp measurable_snd)
theorem frequencyHalfWave_translate {n : ℕ}
    {φ f : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : Continuous φ)
    (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h) (hf : Integrable f)
    (c X : EuclideanSpace ℝ (Fin n)) (T : ℝ) :
    KakeyaTransfer.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h T (fun Y => f (c + Y)) X =
      KakeyaTransfer.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h T f (c + X) := by
  have hshift : Integrable (fun Y => f (c + Y)) :=
    (measurePreserving_add_left volume c).integrable_comp_of_integrable hf
  rw [(frequencyHalfWave_eq_integral_kernel hφ hs hh T hshift X).2,
    (frequencyHalfWave_eq_integral_kernel hφ hs hh T hf (c + X)).2]
  congr 1
  have hi := (measurePreserving_add_left volume c).integral_comp
    (Homeomorph.addLeft c).measurableEmbedding
    (fun Y => semiclassicalWaveKernel volume φ h T (c + X - Y) * f Y)
  simpa only [add_sub_add_left_eq_sub] using hi
theorem lintegral_translatedCube {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (r : ℝ) (k : Fin n → ℤ) :
    (∫⁻ X in coordinateCube n r, u (integerVector k + X)) =
      ∫⁻ X in translatedCube n r k, u X := by
  have hi := (measurePreserving_add_left volume (integerVector k)).setLIntegral_comp_preimage_emb
    (Homeomorph.addLeft (integerVector k)).measurableEmbedding u (translatedCube n r k)
  have he : (fun X => integerVector k + X) ⁻¹' translatedCube n r k = coordinateCube n r := by
    ext X
    simp [translatedCube, add_sub_cancel_left]
  rw [he] at hi
  exact hi
theorem eLpNorm_spacetime_translate {n : ℕ}
    {u : ℝ × EuclideanSpace ℝ (Fin n) → ℂ} (hu : Measurable u)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤) (k : Fin n → ℤ) :
    eLpNorm (fun q : ℝ × EuclideanSpace ℝ (Fin n) => u (q.1, integerVector k + q.2))
      p (localSpacetimeMeasure volume) = eLpNorm u p (cubeSpacetimeMeasure n k) := by
  have hm : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin n) => u (q.1, integerVector k + q.2)) :=
    hu.comp (by fun_prop)
  rw [integrableMoment hp0 hptop hm.aestronglyMeasurable,
    integrableMoment hp0 hptop hu.aestronglyMeasurable,
    localSpacetimeMeasure, cubeSpacetimeMeasure,
    lintegral_prod _ (hm.enorm.pow_const _).aemeasurable,
    lintegral_prod _ (hu.enorm.pow_const _).aemeasurable]
  congr 1
  apply lintegral_congr
  intro T
  exact lintegral_translatedCube (fun X => ‖u (T, X)‖ₑ ^ p.toReal) _ k
noncomputable def localizedData {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (k : Fin n → ℤ) := (translatedCube n 5 k).indicator f
noncomputable def centeredData {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (k : Fin n → ℤ) := (coordinateCube n 5).indicator (fun X => f (integerVector k + X))
theorem centeredData_eq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (k : Fin n → ℤ) (X : EuclideanSpace ℝ (Fin n)) :
    centeredData f k X = localizedData f k (integerVector k + X) := by
  classical
  by_cases hx : X ∈ coordinateCube n 5
  · have hy : integerVector k + X ∈ translatedCube n 5 k := by simpa [translatedCube] using hx
    simp only [centeredData, localizedData, Set.indicator_of_mem hx, Set.indicator_of_mem hy]
  · have hy : integerVector k + X ∉ translatedCube n 5 k := by simpa [translatedCube] using hx
    simp only [centeredData, localizedData, Set.indicator_of_notMem hx, Set.indicator_of_notMem hy]
theorem eLpNorm_centeredData {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Measurable f) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤) (k : Fin n → ℤ) :
    eLpNorm (centeredData f k) p volume = eLpNorm f p (volume.restrict (translatedCube n 5 k)) := by
  rw [centeredData, eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_coordinateCube _ _)]
  have hm : Measurable (fun X => f (integerVector k + X)) := hf.comp (by fun_prop)
  rw [integrableMoment hp0 hptop hm.aestronglyMeasurable,
    integrableMoment hp0 hptop hf.aestronglyMeasurable]
  congr 1
  exact lintegral_translatedCube (fun x => ‖f x‖ₑ ^ p.toReal) 5 k
noncomputable def nearestCube {n : ℕ} (X : EuclideanSpace ℝ (Fin n)) : Fin n → ℤ :=
  fun i => ⌊X i + 1 / 2⌋
theorem measurable_nearestCube {n : ℕ} : Measurable (@nearestCube n) := by
  apply measurable_pi_iff.mpr
  intro i
  unfold nearestCube
  fun_prop
theorem mem_nearestCube {n : ℕ} (X : EuclideanSpace ℝ (Fin n)) :
    X ∈ translatedCube n (1 / 2) (nearestCube X) := by
  intro i
  change |X i - (⌊X i + 1 / 2⌋ : ℝ)| ≤ 1 / 2
  exact abs_le.mpr ⟨by linarith [Int.floor_le (X i + 1 / 2)],
    by linarith [Int.lt_floor_add_one (X i + 1 / 2)]⟩
noncomputable def cubeAssembly {n : ℕ}
    (v : (Fin n → ℤ) → ℝ × EuclideanSpace ℝ (Fin n) → ℂ)
    (q : ℝ × EuclideanSpace ℝ (Fin n)) : ℂ := v (nearestCube q.2) q
theorem measurable_cubeAssembly {n : ℕ}
    {v : (Fin n → ℤ) → ℝ × EuclideanSpace ℝ (Fin n) → ℂ}
    (hv : ∀ k, Measurable (v k)) : Measurable (cubeAssembly v) := by
  classical
  have he : cubeAssembly v = fun q => ∑' k : Fin n → ℤ,
      {q : ℝ × EuclideanSpace ℝ (Fin n) | nearestCube q.2 = k}.indicator (v k) q := by
    funext q
    rw [tsum_eq_single (nearestCube q.2)]
    · simp [cubeAssembly]
    · intro k hk
      exact Set.indicator_of_notMem (by exact Ne.symm hk) _
  rw [he]
  apply Measurable.tsum
  intro k
  exact (hv k).indicator (measurableSet_eq_fun (measurable_nearestCube.comp measurable_snd) measurable_const)
theorem lintegral_cubeAssembly_le {n : ℕ}
    {v : (Fin n → ℤ) → ℝ × EuclideanSpace ℝ (Fin n) → ℂ}
    (hv : ∀ k, Measurable (v k)) (s : ℝ) :
    (∫⁻ q, ‖cubeAssembly v q‖ₑ ^ s ∂(volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) ≤
      ∑' k : Fin n → ℤ, ∫⁻ q, ‖v k q‖ₑ ^ s ∂cubeSpacetimeMeasure n k := by
  let W := fun k : Fin n → ℤ => fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
    {q | q.2 ∈ translatedCube n (1 / 2) k}.indicator (fun q => ‖v k q‖ₑ ^ s) q
  have hW (k) : Measurable (W k) :=
    ((hv k).enorm.pow_const _).indicator ((measurableSet_translatedCube _ _ _).preimage measurable_snd)
  have hp (q : ℝ × EuclideanSpace ℝ (Fin n)) : ‖cubeAssembly v q‖ₑ ^ s ≤ ∑' k, W k q := by
    calc
      _ = W (nearestCube q.2) q := by
        exact (Set.indicator_of_mem (show q ∈ {z : ℝ × EuclideanSpace ℝ (Fin n) |
          z.2 ∈ translatedCube n (1 / 2) (nearestCube q.2)} from mem_nearestCube q.2)
          (fun z => ‖v (nearestCube q.2) z‖ₑ ^ s)).symm
      _ ≤ _ := ENNReal.le_tsum (f := fun k => W k q) _
  apply (lintegral_mono hp).trans
  rw [lintegral_tsum fun k => (hW k).aemeasurable]
  apply le_of_eq
  congr 1
  funext k
  rw [lintegral_prod _ (hW k).aemeasurable]
  change _ = ∫⁻ q, ‖v k q‖ₑ ^ s ∂(volume.restrict (Set.Icc (1 : ℝ) 2)).prod
    (volume.restrict (translatedCube n (1 / 2) k))
  rw [lintegral_prod _ ((hv k).enorm.pow_const _).aemeasurable]
  apply lintegral_congr
  intro T
  have he : (fun X => W k (T, X)) = (translatedCube n (1 / 2) k).indicator (fun X => ‖v k (T, X)‖ₑ ^ s) := by
    funext X
    rfl
  rw [he, lintegral_indicator (measurableSet_translatedCube _ _ _)]
theorem eLpNorm_cubeAssembly_le {n : ℕ}
    {v : (Fin n → ℤ) → ℝ × EuclideanSpace ℝ (Fin n) → ℂ} (hv : ∀ k, Measurable (v k))
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Measurable f)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤) (A : ℝ≥0∞)
    (hlocal : ∀ k : Fin n → ℤ, eLpNorm (v k) p (cubeSpacetimeMeasure n k) ≤
      A * eLpNorm f p (volume.restrict (translatedCube n 5 k))) :
    eLpNorm (cubeAssembly v) p ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) ≤
      A * ((11 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) * eLpNorm f p volume := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hi : (∫⁻ q, ‖cubeAssembly v q‖ₑ ^ p.toReal ∂(volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) ≤
      A ^ p.toReal * ((11 : ℝ≥0∞) ^ n * ∫⁻ x, ‖f x‖ₑ ^ p.toReal) := by
    calc
      _ ≤ ∑' k : Fin n → ℤ, ∫⁻ q, ‖v k q‖ₑ ^ p.toReal ∂cubeSpacetimeMeasure n k :=
        lintegral_cubeAssembly_le hv _
      _ ≤ ∑' k : Fin n → ℤ,
          A ^ p.toReal * ∫⁻ x in translatedCube n 5 k, ‖f x‖ₑ ^ p.toReal := by
        apply ENNReal.tsum_le_tsum
        intro k
        have he := ENNReal.rpow_le_rpow (hlocal k) hp.le
        rw [eLpNorm_rpow_eq_lintegral hp0 hptop (hv k).aestronglyMeasurable,
          ENNReal.mul_rpow_of_nonneg _ _ hp.le,
          eLpNorm_rpow_eq_lintegral hp0 hptop hf.aestronglyMeasurable] at he
        exact he
      _ = A ^ p.toReal * ∑' k : Fin n → ℤ,
          ∫⁻ x in translatedCube n 5 k, ‖f x‖ₑ ^ p.toReal := ENNReal.tsum_mul_left
      _ ≤ _ := mul_le_mul_right (tsum_lintegral_enlargedCube_le (hf.enorm.pow_const _)) _
  have hroot := ENNReal.rpow_le_rpow hi (show 0 ≤ 1 / p.toReal by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one] at hroot
  rw [integrableMoment hp0 hptop (measurable_cubeAssembly hv).aestronglyMeasurable,
    integrableMoment hp0 hptop hf.aestronglyMeasurable]
  simpa only [mul_assoc] using hroot
theorem measurable_localizedData {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Measurable f) (k : Fin n → ℤ) : Measurable (localizedData f k) :=
  hf.indicator (measurableSet_translatedCube _ _ _)
theorem integrable_localizedData {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : MemLp f p volume) (k : Fin n → ℤ) :
    Integrable (localizedData f k) := by
  have hL : MemLp (localizedData f k) p volume :=
    hf.indicator (measurableSet_translatedCube n 5 k)
  have hvol : volume (translatedCube n 5 k) < ⊤ := by
    have he : volume (translatedCube n 5 k) = volume (coordinateCube n 5) := by
      exact (measurePreserving_sub_right volume (integerVector k)).measure_preimage
        (measurableSet_coordinateCube _ _).nullMeasurableSet
    rw [he, volume_coordinateCube]
    finiteness
  exact integrable_of_memLp_of_ae_support (measurableSet_translatedCube n 5 k) hvol hp hL
    (Filter.Eventually.of_forall fun X hX => Set.support_indicator_subset hX)
noncomputable def nearWave {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) : ℝ × EuclideanSpace ℝ (Fin n) → ℂ :=
  cubeAssembly fun k q => KakeyaTransfer.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 (localizedData f k) q.2
theorem nearWave_bound_of_periodic_bound {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ≥0∞), 1 ≤ p → p ≠ ⊤ →
      ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ B : ℝ≥0∞,
      (∀ g : UnitAddTorus (Fin n) → ℂ, Measurable g → MemLp g p volume →
        eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 g q.2)
          p (periodicSpacetimeMeasure n) ≤ B * eLpNorm g p volume) →
      ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, Measurable f → MemLp f p volume →
      eLpNorm (nearWave φ h f) p ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) ≤
        (B + ENNReal.ofReal (C * h ^ N)) * ((11 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) * eLpNorm f p volume := by
  obtain ⟨C, hC, hb⟩ := local_bound_of_periodic_bound hφ hs hzero N
  refine ⟨C, hC, ?_⟩
  intro p hp hptop h hh hh₁ B hper f hm hf
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hmeas (k : Fin n → ℤ) : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
      KakeyaTransfer.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 (localizedData f k) q.2) :=
    measurable_frequencyHalfWave_spacetime hφ.continuous hs hh
      (measurable_localizedData hm k) (integrable_localizedData hp hf k)
  apply eLpNorm_cubeAssembly_le hmeas hm hp0 hptop
  intro k
  have hmc : Measurable (centeredData f k) :=
    (hm.comp (by fun_prop)).indicator (measurableSet_coordinateCube n 5)
  have hpc : MemLp (centeredData f k) p volume := by
    refine ⟨hmc.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_centeredData hm hp0 hptop]
    exact (hf.mono_measure Measure.restrict_le_self).eLpNorm_lt_top
  have hc := hb p hp hptop h hh hh₁ B hper (centeredData f k) hmc hpc
    (Set.support_indicator_subset)
  rw [eLpNorm_centeredData hm hp0 hptop] at hc
  rw [← eLpNorm_spacetime_translate (hmeas k) hp0 hptop k]
  convert (preTransparency := .instances) hc using 1
  congr 1
  funext q
  have he : centeredData f k = fun X => localizedData f k (integerVector k + X) :=
    funext (centeredData_eq f k)
  rw [he]
  exact (frequencyHalfWave_translate hφ.continuous hs hh (integrable_localizedData hp hf k)
    (integerVector k) q.2 q.1).symm
end KakeyaTransfer.Analysis.Fourier.WavePackets
end
section
namespace KakeyaTransfer.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal ContDiff
noncomputable def spatialTailWeight {n : ℕ} (X : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 + ‖X‖) ^ (-(n + 1 : ℝ))
theorem spatialTailWeight_nonneg {n : ℕ} (X : EuclideanSpace ℝ (Fin n)) :
    0 ≤ spatialTailWeight X := by unfold spatialTailWeight; positivity
theorem integrable_spatialTailWeight (n : ℕ) :
    Integrable (@spatialTailWeight n) := by
  apply integrable_one_add_norm
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  linarith
theorem far_input_separation {n : ℕ} {k : Fin n → ℤ}
    {X Y : EuclideanSpace ℝ (Fin n)} (hX : X ∈ translatedCube n (1 / 2) k)
    (hY : Y ∉ translatedCube n 5 k) : 3 ≤ ‖X - Y‖ := by
  have hn : ¬ ∀ i, |Y i - (k i : ℝ)| ≤ 5 := hY
  push Not at hn
  obtain ⟨i, hi⟩ := hn
  have hx := hX i
  change |X i - (k i : ℝ)| ≤ 1 / 2 at hx
  have hd : |Y i - (k i : ℝ)| ≤ |X i - Y i| + |X i - (k i : ℝ)| := by
    have he : Y i - (k i : ℝ) = -(X i - Y i) + (X i - (k i : ℝ)) := by ring
    rw [he]
    simpa only [abs_neg] using abs_add_le (-(X i - Y i)) (X i - (k i : ℝ))
  have hcoord : |X i - Y i| ≤ ‖X - Y‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (X - Y) i
  linarith
noncomputable def farWave {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (q : ℝ × EuclideanSpace ℝ (Fin n)) : ℂ :=
  KakeyaTransfer.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2 - nearWave φ h f q
theorem measurable_nearWave {n : ℕ} {φ f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    (hm : Measurable f) (hf : Integrable f) : Measurable (nearWave φ h f) := by
  apply measurable_cubeAssembly
  intro k
  exact measurable_frequencyHalfWave_spacetime hφ hs hh (measurable_localizedData hm k)
    (hf.indicator (measurableSet_translatedCube _ _ _))
theorem measurable_farWave {n : ℕ} {φ f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    (hm : Measurable f) (hf : Integrable f) : Measurable (farWave φ h f) :=
  (measurable_frequencyHalfWave_spacetime hφ hs hh hm hf).sub
    (measurable_nearWave hφ hs hh hm hf)
theorem farWave_pointwise_majorant {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, Integrable f →
      ∀ h T : ℝ, 0 < h → h ≤ 1 → 0 ≤ T → T ≤ 2 → ∀ X,
      ‖farWave φ h f (T, X)‖ₑ ≤ ENNReal.ofReal (C * h ^ N) *
        ∫⁻ Z, ENNReal.ofReal (spatialTailWeight Z) * ‖f (X - Z)‖ₑ := by
  obtain ⟨C, hC, hb⟩ := waveTail_uniform_majorant (μ := volume) hφ hzero hs N
  let P : ℂ := (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹
  refine ⟨‖P‖ * C, mul_nonneg (norm_nonneg P) hC, ?_⟩
  intro f hf h T hh hh₁ hT₀ hT₁ X
  let k := nearestCube X
  have hfk : Integrable (localizedData f k) := hf.indicator (measurableSet_translatedCube _ _ _)
  have hK := (frequencyHalfWave_eq_integral_kernel hφ.continuous hs hh T hf X).1
  have hKk := (frequencyHalfWave_eq_integral_kernel hφ.continuous hs hh T hfk X).1
  have he : farWave φ h f (T, X) = P * ∫ Y,
      semiclassicalWaveKernel volume φ h T (X - Y) * (f Y - localizedData f k Y) := by
    change KakeyaTransfer.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h T f X - KakeyaTransfer.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h T (localizedData f k) X = _
    rw [(frequencyHalfWave_eq_integral_kernel hφ.continuous hs hh T hf X).2,
      (frequencyHalfWave_eq_integral_kernel hφ.continuous hs hh T hfk X).2]
    simp_rw [mul_sub]
    rw [integral_sub hK hKk]
    ring
  have hpoint (Y : EuclideanSpace ℝ (Fin n)) :
      ‖semiclassicalWaveKernel volume φ h T (X - Y) * (f Y - localizedData f k Y)‖ₑ ≤
        ENNReal.ofReal (C * h ^ N) * (ENNReal.ofReal (spatialTailWeight (X - Y)) * ‖f Y‖ₑ) := by
    by_cases hY : Y ∈ translatedCube n 5 k
    · simp [localizedData, Set.indicator_of_mem hY]
    · have hsep := far_input_separation (mem_nearestCube X) hY
      have hnorm := hb T h hT₀ hT₁ hh hh₁ (X - Y)
      rw [waveTail, Set.indicator_of_mem
        (show X - Y ∈ {Z : EuclideanSpace ℝ (Fin n) | 3 ≤ ‖Z‖} from hsep)] at hnorm
      simp only [finrank_euclideanSpace, Fintype.card_fin] at hnorm
      have hn := ENNReal.ofReal_le_ofReal hnorm
      rw [ENNReal.ofReal_mul (mul_nonneg hC (pow_nonneg hh.le N)), ofReal_norm] at hn
      simp only [localizedData, Set.indicator_of_notMem hY, sub_zero, enorm_mul]
      exact (mul_le_mul' hn (le_refl ‖f Y‖ₑ)).trans_eq (mul_assoc _ _ _)
  rw [he, enorm_mul]
  calc
    _ ≤ ‖P‖ₑ * ∫⁻ Y,
        ‖semiclassicalWaveKernel volume φ h T (X - Y) * (f Y - localizedData f k Y)‖ₑ := by
      gcongr
      exact enorm_integral_le_lintegral_enorm _
    _ ≤ ‖P‖ₑ * (ENNReal.ofReal (C * h ^ N) *
        ∫⁻ Y, ENNReal.ofReal (spatialTailWeight (X - Y)) * ‖f Y‖ₑ) := by
      gcongr
      calc
        _ ≤ ∫⁻ Y, ENNReal.ofReal (C * h ^ N) *
            (ENNReal.ofReal (spatialTailWeight (X - Y)) * ‖f Y‖ₑ) := lintegral_mono hpoint
        _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := by
      have hi := lintegral_sub_left_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (fun Z => ENNReal.ofReal (spatialTailWeight Z) * ‖f (X - Z)‖ₑ) X
      simp only [sub_sub_cancel] at hi
      rw [hi, ← mul_assoc, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg P)]
      congr 2
      ring
theorem eLpNorm_le_of_enorm_convolution_bound {n : ℕ}
    {g f : EuclideanSpace ℝ (Fin n) → ℂ} (hg : Measurable g) (hf : Measurable f)
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hw : Measurable w)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤) (A : ℝ≥0∞)
    (hb : ∀ X, ‖g X‖ₑ ≤ A * ∫⁻ Z, w Z * ‖f (X - Z)‖ₑ) :
    eLpNorm g p volume ≤ A * (∫⁻ Z, w Z) * eLpNorm f p volume := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hpr : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hptop).mpr hp
  have hpos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hpr
  have hi : (∫⁻ X, ‖g X‖ₑ ^ p.toReal) ≤
      A ^ p.toReal * ((∫⁻ Z, w Z) ^ p.toReal * ∫⁻ X, ‖f X‖ₑ ^ p.toReal) := by
    calc
      _ ≤ ∫⁻ X, (A * ∫⁻ Z, w Z * ‖f (X - Z)‖ₑ) ^ p.toReal :=
        lintegral_mono fun X => ENNReal.rpow_le_rpow (hb X) hpos.le
      _ = A ^ p.toReal * ∫⁻ X, (∫⁻ Z, w Z * ‖f (X - Z)‖ₑ) ^ p.toReal := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hpos.le]
        apply lintegral_const_mul''
        fun_prop
      _ ≤ _ := mul_le_mul_right (lintegral_convolution_rpow_le hw hf.enorm hpr) _
  have hr := ENNReal.rpow_le_rpow hi (show 0 ≤ 1 / p.toReal by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, mul_one_div_cancel hpos.ne', ENNReal.rpow_one, ENNReal.rpow_one] at hr
  rw [integrableMoment hp0 hptop hg.aestronglyMeasurable,
    integrableMoment hp0 hptop hf.aestronglyMeasurable]
  simpa only [mul_assoc] using hr
theorem farWave_spacetime_bound {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, Measurable f → Integrable f →
      ∀ (p : ℝ≥0∞), 1 ≤ p → p ≠ ⊤ → ∀ h : ℝ, 0 < h → h ≤ 1 →
      eLpNorm (farWave φ h f) p ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) ≤
        ENNReal.ofReal (C * h ^ N) * eLpNorm f p volume := by
  obtain ⟨C, hC, hb⟩ := farWave_pointwise_majorant hφ hs hzero N
  let D : ℝ := ∫ Z : EuclideanSpace ℝ (Fin n), spatialTailWeight Z
  have hD : 0 ≤ D := integral_nonneg spatialTailWeight_nonneg
  have hweight : Measurable (fun Z : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal (spatialTailWeight Z)) := by
    unfold spatialTailWeight
    fun_prop
  have hmass : (∫⁻ Z : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (spatialTailWeight Z)) =
      ENNReal.ofReal D := (ofReal_integral_eq_lintegral_ofReal (integrable_spatialTailWeight n)
        (Filter.Eventually.of_forall spatialTailWeight_nonneg)).symm
  refine ⟨C * D, mul_nonneg hC hD, ?_⟩
  intro f hm hf p hp hptop h hh hh₁
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hg := measurable_farWave hφ.continuous hs hh hm hf
  apply eLpNorm_prod_le_of_slice_bound (by norm_num [Real.volume_Icc]) hg.aestronglyMeasurable hp0 hptop
  filter_upwards [ae_restrict_mem measurableSet_Icc] with T hT
  have he := eLpNorm_le_of_enorm_convolution_bound
    (hg.comp (measurable_const.prodMk measurable_id)) hm hweight hp hptop
    (ENNReal.ofReal (C * h ^ N)) (hb f hf h T hh hh₁ (by linarith [hT.1]) hT.2)
  rw [hmass, ← ENNReal.ofReal_mul (mul_nonneg hC (pow_nonneg hh.le N))] at he
  have heq : C * h ^ N * D = C * D * h ^ N := by ring
  simpa only [heq, Function.comp_def, id_eq] using he
end KakeyaTransfer.Analysis.Fourier.WavePackets
end
section
namespace KakeyaTransfer.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal ContDiff
noncomputable local instance unitInst841_1 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance unitInst841_2 : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance unitInst841_3 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem euclidean_bound_of_periodic_bound {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ≥0∞), 1 ≤ p → p ≠ ⊤ →
      ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ B : ℝ≥0∞,
      (∀ g : UnitAddTorus (Fin n) → ℂ, Measurable g → MemLp g p volume →
        eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 g q.2)
          p (periodicSpacetimeMeasure n) ≤ B * eLpNorm g p volume) →
      ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, Measurable f → Integrable f → MemLp f p volume →
      eLpNorm (fun q : ℝ × EuclideanSpace ℝ (Fin n) => KakeyaTransfer.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2)
        p ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) ≤
        (B * ((11 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) + ENNReal.ofReal (C * h ^ N)) * eLpNorm f p volume := by
  obtain ⟨C₁, hC₁, hnear⟩ := nearWave_bound_of_periodic_bound hφ hs hzero N
  obtain ⟨C₂, hC₂, hfar⟩ := farWave_spacetime_bound hφ hs hzero N
  refine ⟨C₁ * 11 ^ n + C₂, add_nonneg (mul_nonneg hC₁ (by positivity)) hC₂, ?_⟩
  intro p hp hptop h hh hh₁ B hper f hm hfi hf
  have ha : ((11 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) ≤ (11 : ℝ≥0∞) ^ n := by
    calc
      _ ≤ ((11 : ℝ≥0∞) ^ n) ^ (1 : ℝ) := by
        apply ENNReal.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
        linarith [one_sub_inv_toReal_nonneg hp]
      _ = _ := ENNReal.rpow_one _
  have herr : ENNReal.ofReal (C₁ * h ^ N) * ((11 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) +
      ENNReal.ofReal (C₂ * h ^ N) ≤ ENNReal.ofReal ((C₁ * 11 ^ n + C₂) * h ^ N) := by
    calc
      _ ≤ ENNReal.ofReal (C₁ * h ^ N) * (11 : ℝ≥0∞) ^ n + ENNReal.ofReal (C₂ * h ^ N) := by gcongr
      _ = _ := by
        rw [show (11 : ℝ≥0∞) ^ n = ENNReal.ofReal ((11 : ℝ) ^ n) by
          rw [ENNReal.ofReal_pow (by norm_num)]; norm_num]
        rw [← ENNReal.ofReal_mul (mul_nonneg hC₁ (pow_nonneg hh.le N)),
          ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hC₁ (pow_nonneg hh.le N)) (by positivity))
            (mul_nonneg hC₂ (pow_nonneg hh.le N))]
        congr 1
        ring
  have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin n) => KakeyaTransfer.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2) =
      nearWave φ h f + farWave φ h f := by
    funext q
    simp [farWave]
  rw [heq]
  apply (eLpNorm_add_le (measurable_nearWave hφ.continuous hs hh hm hfi).aestronglyMeasurable
    (measurable_farWave hφ.continuous hs hh hm hfi).aestronglyMeasurable hp).trans
  apply (add_le_add (hnear p hp hptop h hh hh₁ B hper f hm hf)
    (hfar f hm hfi p hp hptop h hh hh₁)).trans
  calc
    _ = (B * ((11 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) +
        (ENNReal.ofReal (C₁ * h ^ N) * ((11 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) +
          ENNReal.ofReal (C₂ * h ^ N))) * eLpNorm f p volume := by ring
    _ ≤ _ := mul_le_mul' (add_le_add le_rfl herr) le_rfl
end KakeyaTransfer.Analysis.Fourier.WavePackets
end
section
open KakeyaTransfer.Analysis.Fourier.Wave
namespace KakeyaTransfer.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal ContDiff
noncomputable local instance unitInst842_1 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance unitInst842_2 : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance unitInst842_3 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
def PeriodicLogarithmicRefinement : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ φ : EuclideanSpace ℝ (Fin n) → ℂ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → 0 ∉ tsupport φ →
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ g : UnitAddTorus (Fin n) → ℂ, Measurable g →
      MemLp g (ENNReal.ofReal (KakeyaTransfer.Analysis.Fourier.LocalSmoothing.criticalExponent n)) volume →
      eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 g q.2)
        (ENNReal.ofReal (KakeyaTransfer.Analysis.Fourier.LocalSmoothing.criticalExponent n)) (periodicSpacetimeMeasure n) ≤
      ENNReal.ofReal (C * (1 + Real.log (1 / h)) ^ (2 * n + 5)) *
        eLpNorm g (ENNReal.ofReal (KakeyaTransfer.Analysis.Fourier.LocalSmoothing.criticalExponent n)) volume
theorem one_le_criticalExponent {n : ℕ} (hn : 2 ≤ n) : 1 ≤ KakeyaTransfer.Analysis.Fourier.LocalSmoothing.criticalExponent n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold KakeyaTransfer.Analysis.Fourier.LocalSmoothing.criticalExponent
  apply (le_div_iff₀ (by linarith)).mpr
  linarith
theorem logarithmicRefinement_of_periodic (hperiodic : PeriodicLogarithmicRefinement) :
    KakeyaTransfer.Analysis.Fourier.LocalSmoothing.LogarithmicRefinement := by
  intro n hn φ hφ hs hzero
  obtain ⟨C₀, hC₀, hb₀⟩ := hperiodic n hn φ hφ hs hzero
  obtain ⟨C₁, hC₁, hb₁⟩ := euclidean_bound_of_periodic_bound hφ hs hzero 0
  let C := C₀ * 11 ^ n + C₁ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro h hh hh₁ f
  let p := ENNReal.ofReal (KakeyaTransfer.Analysis.Fourier.LocalSmoothing.criticalExponent n)
  have hp : 1 ≤ p := by
    exact_mod_cast ENNReal.ofReal_le_ofReal (one_le_criticalExponent hn)
  have hptop : p ≠ ⊤ := ENNReal.ofReal_ne_top
  have he := hb₁ p hp hptop h hh hh₁
    (ENNReal.ofReal (C₀ * (1 + Real.log (1 / h)) ^ (2 * n + 5)))
    (hb₀ h hh hh₁) f f.continuous.measurable f.integrable (f.memLp p volume)
  simp only [pow_zero, mul_one] at he
  have ha : ((11 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) ≤ (11 : ℝ≥0∞) ^ n := by
    calc
      _ ≤ ((11 : ℝ≥0∞) ^ n) ^ (1 : ℝ) := by
        apply ENNReal.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
        linarith [one_sub_inv_toReal_nonneg hp]
      _ = _ := ENNReal.rpow_one _
  have hlog : 0 ≤ Real.log (1 / h) := Real.log_nonneg ((le_div_iff₀ hh).mpr (by simpa using hh₁))
  have hpow : 1 ≤ (1 + Real.log (1 / h)) ^ (2 * n + 5) := one_le_pow₀ (by linarith)
  have hcoef : ENNReal.ofReal (C₀ * (1 + Real.log (1 / h)) ^ (2 * n + 5)) *
      ((11 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) + ENNReal.ofReal C₁ ≤
      ENNReal.ofReal (C * (1 + Real.log (1 / h)) ^ (2 * n + 5)) := by
    calc
      _ ≤ ENNReal.ofReal (C₀ * (1 + Real.log (1 / h)) ^ (2 * n + 5)) *
          (11 : ℝ≥0∞) ^ n + ENNReal.ofReal C₁ := by gcongr
      _ = ENNReal.ofReal (C₀ * (1 + Real.log (1 / h)) ^ (2 * n + 5) * 11 ^ n + C₁) := by
        rw [show (11 : ℝ≥0∞) ^ n = ENNReal.ofReal ((11 : ℝ) ^ n) by
          rw [ENNReal.ofReal_pow (by norm_num)]; norm_num]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) hC₁]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        dsimp [C]
        nlinarith [mul_nonneg hC₁ (sub_nonneg.mpr hpow)]
  have hnorm : eLpNorm (fun z : Space n × ℝ => KakeyaTransfer.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1)
      p (KakeyaTransfer.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      ENNReal.ofReal (C * (1 + Real.log (1 / h)) ^ (2 * n + 5)) * eLpNorm f p volume := by
    have hm := measurable_frequencyHalfWave_spacetime hφ.continuous hs hh f.continuous.measurable f.integrable
    have hswap := eLpNorm_comp_measurePreserving (p := p) hm.aestronglyMeasurable
      (Measure.measurePreserving_swap (μ := (volume : Measure (Space n)))
        (ν := volume.restrict (Set.Icc (1 : ℝ) 2)))
    change eLpNorm ((fun q : ℝ × Space n => KakeyaTransfer.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2) ∘ Prod.swap)
      p (volume.prod (volume.restrict (Set.Icc (1 : ℝ) 2))) ≤ _
    rw [hswap]
    exact he.trans (mul_le_mul' hcoef le_rfl)
  refine ⟨?_, hnorm⟩
  refine ⟨?_, hnorm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp p volume).eLpNorm_lt_top)⟩
  exact ((measurable_frequencyHalfWave_spacetime hφ.continuous hs hh f.continuous.measurable
    f.integrable).comp measurable_swap).aestronglyMeasurable
end KakeyaTransfer.Analysis.Fourier.WavePackets
end

section
namespace KakeyaCritical.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable def euclideanWavePhase {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : E) (T : ℝ) (ξ : E) : ℝ :=
  ⟪X, ξ⟫ - T * ‖ξ‖
noncomputable def oscillation {E : Type*} (φ : E → ℝ) (h : ℝ) (x : E) : ℂ :=
  Complex.exp (((φ x / h : ℝ) : ℂ) * Complex.I)
theorem continuous_oscillation {E : Type*} [TopologicalSpace E]
    {φ : E → ℝ} (hφ : Continuous φ) (h : ℝ) : Continuous (oscillation φ h) := by
  unfold oscillation
  fun_prop
theorem norm_oscillation {E : Type*} (φ : E → ℝ) (h : ℝ) (x : E) :
    ‖oscillation φ h x‖ = 1 := by
  simp [oscillation, Complex.norm_exp]
theorem hasLineDerivAt_oscillation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} {d h : ℝ} {x v : E}
    (hφ : HasLineDerivAt ℝ φ d x v) :
    HasLineDerivAt ℝ (oscillation φ h)
      ((Complex.I / (h : ℂ)) * (d : ℂ) * oscillation φ h x) x v := by
  change HasDerivAt (fun t : ℝ => oscillation φ h (x + t • v)) _ 0
  change HasDerivAt (fun t : ℝ => φ (x + t • v)) d 0 at hφ
  convert (preTransparency := .instances) ((hφ.div_const h).ofReal_comp.mul_const Complex.I).cexp using 1
  · ext t
    rfl
  · simp [oscillation, Complex.ofReal_div]
    ring
theorem oscillatory_integration_by_parts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {φ d : E → ℝ} {b b' : E → ℂ} {h : ℝ} (hh : h ≠ 0) (v : E)
    (hφ : ∀ x ∈ tsupport b, HasLineDerivAt ℝ φ (d x) x v)
    (hb : ∀ x, HasLineDerivAt ℝ b (b' x) x v)
    (hint : Integrable (fun x => oscillation φ h x * ((d x : ℂ) * b x)) μ)
    (hint' : Integrable (fun x => oscillation φ h x * b' x) μ)
    (hintb : Integrable (fun x => oscillation φ h x * b x) μ) :
    (∫ x, oscillation φ h x * ((d x : ℂ) * b x) ∂μ) =
      Complex.I * (h : ℂ) * ∫ x, oscillation φ h x * b' x ∂μ := by
  have hleft : Integrable
      (fun x => ((Complex.I / (h : ℂ)) * (d x : ℂ) * oscillation φ h x) * b x) μ := by
    convert (preTransparency := .instances) hint.const_mul (Complex.I / (h : ℂ)) using 1
    ext x
    ring
  have hi := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℂ) hleft hint' hintb
    (fun x hx => hasLineDerivAt_oscillation (hφ x hx)) (fun x _ => hb x)
  change (∫ x, oscillation φ h x * b' x ∂μ) =
    -(∫ x, ((Complex.I / (h : ℂ)) * (d x : ℂ) * oscillation φ h x) * b x ∂μ) at hi
  have hi' : (∫ x, oscillation φ h x * b' x ∂μ) =
      -(Complex.I / (h : ℂ) * ∫ x, oscillation φ h x * ((d x : ℂ) * b x) ∂μ) := by
    rw [← integral_const_mul]
    convert (preTransparency := .instances) hi using 2
    congr 1
    ext x
    ring
  rw [hi']
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  field_simp
  simp [Complex.I_sq]
theorem iterated_oscillatory_integration_by_parts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {φ d : E → ℝ} {a b : ℕ → E → ℂ} {h : ℝ} (hh : h ≠ 0) (v : E) (N : ℕ)
    (hφ : ∀ k < N, ∀ x ∈ tsupport (b k), HasLineDerivAt ℝ φ (d x) x v)
    (hb : ∀ k < N, ∀ x, HasLineDerivAt ℝ (b k) (a (k + 1) x) x v)
    (ha : ∀ k < N, ∀ x, a k x = (d x : ℂ) * b k x)
    (hinta : ∀ k ≤ N, Integrable (fun x => oscillation φ h x * a k x) μ)
    (hintb : ∀ k < N, Integrable (fun x => oscillation φ h x * b k x) μ) :
    (∫ x, oscillation φ h x * a 0 x ∂μ) =
      (Complex.I * (h : ℂ)) ^ N * ∫ x, oscillation φ h x * a N x ∂μ := by
  have step (k : ℕ) (hk : k < N) :
      (∫ x, oscillation φ h x * a k x ∂μ) =
        Complex.I * (h : ℂ) * ∫ x, oscillation φ h x * a (k + 1) x ∂μ := by
    have hi := oscillatory_integration_by_parts hh v (hφ k hk) (hb k hk)
      (by simpa only [← ha k hk] using hinta k hk.le)
      (hinta (k + 1) hk) (hintb k hk)
    simpa only [← ha k hk] using hi
  have induction_step : ∀ k, k ≤ N →
      (∫ x, oscillation φ h x * a 0 x ∂μ) =
        (Complex.I * (h : ℂ)) ^ k * ∫ x, oscillation φ h x * a k x ∂μ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [ih (Nat.le_of_succ_le hk), step k hk, pow_succ]
      ring
  exact induction_step N le_rfl
theorem norm_integral_oscillation_mul_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {φ d : E → ℝ} {a b : ℕ → E → ℂ} {h : ℝ} (hh : 0 < h) (v : E) (N : ℕ)
    (hφ : ∀ k < N, ∀ x ∈ tsupport (b k), HasLineDerivAt ℝ φ (d x) x v)
    (hb : ∀ k < N, ∀ x, HasLineDerivAt ℝ (b k) (a (k + 1) x) x v)
    (ha : ∀ k < N, ∀ x, a k x = (d x : ℂ) * b k x)
    (hinta : ∀ k ≤ N, Integrable (fun x => oscillation φ h x * a k x) μ)
    (hintb : ∀ k < N, Integrable (fun x => oscillation φ h x * b k x) μ) :
    ‖∫ x, oscillation φ h x * a 0 x ∂μ‖ ≤ h ^ N * ∫ x, ‖a N x‖ ∂μ := by
  rw [iterated_oscillatory_integration_by_parts hh.ne' v N hφ hb ha hinta hintb]
  simp only [norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hh]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hh.le _)
  simpa only [norm_mul, norm_oscillation, one_mul] using
    norm_integral_le_integral_norm (fun x => oscillation φ h x * a N x)
noncomputable def quotientAmplitude {E : Type*} (d : E → ℂ) (a : E → ℂ) : E → ℂ :=
  fun ξ => a ξ / d ξ
theorem tsupport_quotientAmplitude_subset {E : Type*} [TopologicalSpace E]
    (d a : E → ℂ) : tsupport (quotientAmplitude d a) ⊆ tsupport a := by
  unfold quotientAmplitude
  simp_rw [div_eq_mul_inv]
  exact tsupport_mul_subset_left
end KakeyaCritical.Analysis.Fourier.WavePackets
end
section
namespace KakeyaCritical.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped RealInnerProductSpace ContDiff
section JointAmplitudes
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable def jointAmplitudeStep (d : P × E → ℂ) (v : P → E)
    (a : P × E → ℂ) (q : P × E) : ℂ :=
  fderiv ℝ (quotientAmplitude d a) q (0, v q.1)
theorem tsupport_jointAmplitudeStep_subset (d : P × E → ℂ) (v : P → E)
    (a : P × E → ℂ) : tsupport (jointAmplitudeStep d v a) ⊆ tsupport a := by
  apply (show tsupport (jointAmplitudeStep d v a) ⊆ tsupport (quotientAmplitude d a) from ?_).trans
    (tsupport_quotientAmplitude_subset d a)
  apply closure_minimal ?_ (isClosed_tsupport _)
  intro q hq
  by_contra h
  have hz := fderiv_of_notMem_tsupport ℝ h
  exact hq (by simp [jointAmplitudeStep, hz])
theorem joint_quotient_contDiffOn {U : Set P} (hU : IsOpen U)
    {S : Set E} {a d : P × E → ℂ}
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ Set.univ))
    (hs : tsupport a ⊆ Set.univ ×ˢ S)
    (hd : ∀ q ∈ U ×ˢ S, ContDiffAt ℝ ∞ d q)
    (hd₀ : ∀ q ∈ U ×ˢ S, d q ≠ 0) :
    ContDiffOn ℝ ∞ (quotientAmplitude d a) (U ×ˢ Set.univ) := by
  intro q hq
  apply ContDiffAt.contDiffWithinAt
  by_cases hqs : q.2 ∈ S
  · have haq : ContDiffAt ℝ ∞ a q := ha.contDiffAt ((hU.prod isOpen_univ).mem_nhds hq)
    unfold quotientAmplitude
    simp_rw [div_eq_mul_inv]
    exact haq.mul ((hd q ⟨hq.1, hqs⟩).inv (hd₀ q ⟨hq.1, hqs⟩))
  · have hqz : q ∉ tsupport (quotientAmplitude d a) := by
      intro h
      exact hqs (hs (tsupport_quotientAmplitude_subset d a h)).2
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hqz)
theorem jointAmplitudeStep_contDiffOn {U : Set P} (hU : IsOpen U)
    {S : Set E} {a d : P × E → ℂ} {v : P → E}
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ Set.univ)) (hv : ContDiff ℝ ∞ v)
    (hs : tsupport a ⊆ Set.univ ×ˢ S)
    (hd : ∀ q ∈ U ×ˢ S, ContDiffAt ℝ ∞ d q)
    (hd₀ : ∀ q ∈ U ×ˢ S, d q ≠ 0) :
    ContDiffOn ℝ ∞ (jointAmplitudeStep d v a) (U ×ˢ Set.univ) := by
  have hq := joint_quotient_contDiffOn hU ha hs hd hd₀
  apply (hq.fderiv_of_isOpen (hU.prod isOpen_univ) (by simp)).clm_apply
  exact (contDiff_const.prodMk (hv.comp contDiff_fst)).contDiffOn
noncomputable def jointAmplitude (d : P × E → ℂ) (v : P → E)
    (a : P × E → ℂ) : ℕ → P × E → ℂ
  | 0 => a
  | k + 1 => jointAmplitudeStep d v (jointAmplitude d v a k)
theorem jointAmplitude_regular {U : Set P} (hU : IsOpen U)
    {S : Set E} {a d : P × E → ℂ} {v : P → E}
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ Set.univ)) (hv : ContDiff ℝ ∞ v)
    (hs : tsupport a ⊆ Set.univ ×ˢ S)
    (hd : ∀ q ∈ U ×ˢ S, ContDiffAt ℝ ∞ d q)
    (hd₀ : ∀ q ∈ U ×ˢ S, d q ≠ 0) (k : ℕ) :
    ContDiffOn ℝ ∞ (jointAmplitude d v a k) (U ×ˢ Set.univ) ∧
      tsupport (jointAmplitude d v a k) ⊆ Set.univ ×ˢ S := by
  induction k with
  | zero => exact ⟨ha, hs⟩
  | succ k ih =>
    exact ⟨jointAmplitudeStep_contDiffOn hU ih.1 hv ih.2 hd hd₀,
      (tsupport_jointAmplitudeStep_subset d v _).trans ih.2⟩
theorem contDiff_slice {U : Set P} (hU : IsOpen U) {a : P × E → ℂ}
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ Set.univ)) {p : P} (hp : p ∈ U) :
    ContDiff ℝ ∞ (fun ξ => a (p, ξ)) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  exact (ha.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩)).comp ξ
    (contDiffAt_const.prodMk contDiffAt_id)
omit [NormedSpace ℝ P] [NormedSpace ℝ E] in
theorem tsupport_slice_subset {S : Set E} (hS : IsClosed S) {a : P × E → ℂ}
    (ha : tsupport a ⊆ Set.univ ×ˢ S) (p : P) :
    tsupport (fun ξ => a (p, ξ)) ⊆ S := by
  apply closure_minimal ?_ hS
  intro ξ hξ
  exact (ha (subset_tsupport _ hξ)).2
end JointAmplitudes
theorem integral_norm_le_of_compact_support_bound
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [T2Space E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {S : Set E} (hS : IsCompact S)
    {f : E → ℂ} (hf : Function.support f ⊆ S) {C : ℝ}
    (hC : ∀ ξ ∈ S, ‖f ξ‖ ≤ C) : (∫ ξ, ‖f ξ‖ ∂μ) ≤ C * μ.real S := by
  have heq : (∫ ξ, ‖f ξ‖ ∂μ) = ∫ ξ in S, ‖f ξ‖ ∂μ := by
    rw [← integral_indicator hS.measurableSet]
    congr 1
    ext ξ
    by_cases hξ : ξ ∈ S
    · simp [hξ]
    · have hz : f ξ = 0 := by
        by_contra hn
        exact hξ (hf hn)
      simp [hξ, hz]
  rw [heq]
  have hb := norm_setIntegral_le_of_norm_le_const_ae' (μ := μ) (s := S) (f := fun ξ => ‖f ξ‖)
    hS.measure_lt_top (Filter.Eventually.of_forall fun ξ hξ => by simpa using hC ξ hξ)
  have hn : 0 ≤ ∫ ξ in S, ‖f ξ‖ ∂μ := integral_nonneg (fun ξ => norm_nonneg (f ξ))
  simpa only [Real.norm_eq_abs, abs_of_nonneg hn] using hb
section WaveParameters
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable def semiclassicalWaveKernel [MeasurableSpace E]
    (μ : Measure E) (a : E → ℂ) (h T : ℝ) (X : E) : ℂ :=
  ((h : ℂ) ^ Module.finrank ℝ E)⁻¹ *
    ∫ ξ, oscillation (euclideanWavePhase X T) h ξ * a ξ ∂μ
end WaveParameters
end KakeyaCritical.Analysis.Fourier.WavePackets
end
section
open _root_.MeasureTheory FourierTransform
open scoped Real
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.Wave
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev WaveL2 (n : ℕ) := Lp (α := Space n) ℂ 2
def wavePhase {n : ℕ} (t : ℝ) (ξ : Space n) : ℂ :=
  Complex.exp (((-2 * Real.pi * t * ‖ξ‖ : ℝ) : ℂ) * Complex.I)
@[simp] theorem norm_wavePhase {n : ℕ} (t : ℝ) (ξ : Space n) :
    ‖wavePhase t ξ‖ = 1 := by
  simp [wavePhase, Complex.norm_exp]
theorem continuous_wavePhase {n : ℕ} (t : ℝ) :
    Continuous (wavePhase (n := n) t) := by
  unfold wavePhase
  fun_prop
private theorem memLp_wavePhase_mul {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    MemLp (fun ξ ↦ wavePhase t ξ * f ξ) 2 := by
  apply (Lp.memLp f).congr_norm
    ((continuous_wavePhase t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  exact Filter.Eventually.of_forall fun ξ ↦ by simp
def phaseMultiply {n : ℕ} (t : ℝ) (f : WaveL2 n) : WaveL2 n :=
  (memLp_wavePhase_mul t f).toLp _
theorem phaseMultiply_coe {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    (phaseMultiply t f : Space n → ℂ) =ᵐ[volume] fun ξ ↦ wavePhase t ξ * f ξ :=
  MemLp.coeFn_toLp _
@[simp] theorem norm_phaseMultiply {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    ‖phaseMultiply t f‖ = ‖f‖ := by
  rw [phaseMultiply, Lp.norm_toLp, Lp.norm_def]
  congr 1
  apply momentNormEq
    ((continuous_wavePhase t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Lp.aestronglyMeasurable f)
  exact Filter.Eventually.of_forall fun ξ ↦ by simp
def halfWaveL2 {n : ℕ} (t : ℝ) (f : WaveL2 n) : WaveL2 n :=
  (Lp.fourierTransformₗᵢ (Space n) ℂ).symm
    (phaseMultiply t ((Lp.fourierTransformₗᵢ (Space n) ℂ) f))
@[simp] theorem norm_halfWaveL2 {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    ‖halfWaveL2 t f‖ = ‖f‖ := by
  simp [halfWaveL2]
@[simp] theorem wavePhase_zero {n : ℕ} (ξ : Space n) : wavePhase 0 ξ = 1 := by
  simp [wavePhase]
theorem wavePhase_add {n : ℕ} (s t : ℝ) (ξ : Space n) :
    wavePhase (s + t) ξ = wavePhase s ξ * wavePhase t ξ := by
  simp only [wavePhase, mul_add, add_mul, Complex.ofReal_add, Complex.exp_add]
@[simp] theorem phaseMultiply_zero {n : ℕ} (f : WaveL2 n) :
    phaseMultiply 0 f = f := by
  apply Lp.ext
  filter_upwards [phaseMultiply_coe 0 f] with ξ hξ
  simpa using hξ
theorem phaseMultiply_add {n : ℕ} (s t : ℝ) (f : WaveL2 n) :
    phaseMultiply (s + t) f = phaseMultiply s (phaseMultiply t f) := by
  apply Lp.ext
  filter_upwards [phaseMultiply_coe (s + t) f,
    phaseMultiply_coe s (phaseMultiply t f), phaseMultiply_coe t f] with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃, wavePhase_add, mul_assoc]
theorem phaseMultiply_map_add {n : ℕ} (t : ℝ) (f g : WaveL2 n) :
    phaseMultiply t (f + g) = phaseMultiply t f + phaseMultiply t g := by
  apply Lp.ext
  filter_upwards [phaseMultiply_coe t (f + g), phaseMultiply_coe t f,
    phaseMultiply_coe t g, Lp.coeFn_add f g,
    Lp.coeFn_add (phaseMultiply t f) (phaseMultiply t g)] with ξ h h₁ h₂ h₃ h₄
  simp only [h, h₄, h₃, Pi.add_apply, h₁, h₂, mul_add]
theorem phaseMultiply_map_smul {n : ℕ} (t : ℝ) (c : ℂ) (f : WaveL2 n) :
    phaseMultiply t (c • f) = c • phaseMultiply t f := by
  apply Lp.ext
  filter_upwards [phaseMultiply_coe t (c • f), phaseMultiply_coe t f,
    Lp.coeFn_smul c f, Lp.coeFn_smul c (phaseMultiply t f)] with ξ h h₁ h₂ h₃
  simp only [h, h₃, h₂, Pi.smul_apply, h₁, smul_eq_mul]
  ring
def phaseMultiplyEquiv {n : ℕ} (t : ℝ) : WaveL2 n ≃ₗᵢ[ℂ] WaveL2 n where
  toFun := phaseMultiply t
  invFun := phaseMultiply (-t)
  left_inv f := by rw [← phaseMultiply_add]; simp
  right_inv f := by rw [← phaseMultiply_add]; simp
  map_add' := phaseMultiply_map_add t
  map_smul' := phaseMultiply_map_smul t
  norm_map' := norm_phaseMultiply t
def halfWaveEquiv {n : ℕ} (t : ℝ) : WaveL2 n ≃ₗᵢ[ℂ] WaveL2 n :=
  (Lp.fourierTransformₗᵢ (Space n) ℂ).trans
    ((phaseMultiplyEquiv t).trans (Lp.fourierTransformₗᵢ (Space n) ℂ).symm)
@[simp] theorem halfWaveEquiv_apply {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    halfWaveEquiv t f = halfWaveL2 t f := rfl
@[simp] theorem halfWaveL2_zero {n : ℕ} (f : WaveL2 n) : halfWaveL2 0 f = f := by
  simp [halfWaveL2]
end KakeyaCritical.Analysis.Fourier.Wave
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.LocalSmoothing
def criticalExponent (n : ℕ) : ℝ := 2 * n / (n - 1)
def smoothingOrder (n : ℕ) (p : ℝ) : ℝ := max 0 (((n : ℝ) - 1) / 2 - n / p)
def angularFourier {n : ℕ} (f : Space n → ℂ) (ξ : Space n) : ℂ :=
  ∫ x, Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * f x
def angularInverse {n : ℕ} (g : Space n → ℂ) (x : Space n) : ℂ :=
  (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
    ∫ ξ, Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * g ξ
def halfWaveIntegral {n : ℕ} (t : ℝ) (f : Space n → ℂ) : Space n → ℂ :=
  angularInverse (fun ξ ↦ Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) *
    angularFourier f ξ)
def besselPotential {n : ℕ} (s : ℝ) (f : Space n → ℂ) : Space n → ℂ :=
  angularInverse (fun ξ ↦ ((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) • angularFourier f ξ)
def frequencyHalfWave {n : ℕ} (φ : Space n → ℂ) (h t : ℝ)
    (f : Space n → ℂ) : Space n → ℂ :=
  angularInverse (fun ξ ↦ Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) *
    φ (h • ξ) * angularFourier f ξ)
def observationMeasure (n : ℕ) : Measure (Space n × ℝ) :=
  volume.prod (volume.restrict (Set.Icc 1 2))
def EuclideanLocalSmoothing : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ p ε : ℝ, 2 ≤ p → (0 < ε ∨ (p = 2 ∧ ε = 0)) →
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (besselPotential (smoothingOrder n p + ε) f) (ENNReal.ofReal p) ∧
      MemLp (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1)
        (ENNReal.ofReal p) (observationMeasure n) ∧
      eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1)
        (ENNReal.ofReal p) (observationMeasure n) ≤
      ENNReal.ofReal C *
        eLpNorm (besselPotential (smoothingOrder n p + ε) f) (ENNReal.ofReal p) volume
def LogarithmicRefinement : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ φ : Space n → ℂ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → 0 ∉ tsupport φ →
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (fun z : Space n × ℝ ↦ frequencyHalfWave φ h z.2 f z.1)
        (ENNReal.ofReal (criticalExponent n)) (observationMeasure n) ∧
      eLpNorm (fun z : Space n × ℝ ↦ frequencyHalfWave φ h z.2 f z.1)
        (ENNReal.ofReal (criticalExponent n)) (observationMeasure n) ≤
      ENNReal.ofReal (C * (1 + Real.log (1 / h)) ^ (2 * n + 5)) *
        eLpNorm f (ENNReal.ofReal (criticalExponent n)) volume
end KakeyaCritical.Analysis.Fourier.LocalSmoothing
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ContDiff
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.BochnerRiesz
open KakeyaCritical.Analysis.Fourier.WavePackets
theorem uniform_rapid_decay_joint_amplitude
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {U K : Set P} {S : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hS : IsCompact S) {φ : P → E → ℝ} {d : P × E → ℝ} {v : P → E} {a : P × E → ℂ}
    (hφc : ∀ p ∈ U, Continuous (φ p)) (hv : ContDiff ℝ ∞ v)
    (hφ : ∀ p ∈ U, ∀ ξ ∈ S, HasLineDerivAt ℝ (φ p) (d (p, ξ)) ξ (v p))
    (hd : ∀ q ∈ U ×ˢ S, ContDiffAt ℝ ∞ (fun q => (d q : ℂ)) q)
    (hd₀ : ∀ q ∈ U ×ˢ S, d q ≠ 0)
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ Set.univ)) (hs : tsupport a ⊆ Set.univ ×ˢ S) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ h : ℝ, 0 < h →
      ‖∫ ξ, KakeyaCritical.Analysis.Fourier.WavePackets.oscillation (φ p) h ξ * a (p, ξ) ∂μ‖ ≤ h ^ N * C := by
  let A := KakeyaCritical.Analysis.Fourier.WavePackets.jointAmplitude (fun q => (d q : ℂ)) v a
  let B := fun k => KakeyaCritical.Analysis.Fourier.WavePackets.quotientAmplitude (fun q => (d q : ℂ)) (A k)
  have hdn : ∀ q ∈ U ×ˢ S, (d q : ℂ) ≠ 0 := by
    intro q hq
    exact_mod_cast hd₀ q hq
  have hA (k : ℕ) : ContDiffOn ℝ ∞ (A k) (U ×ˢ Set.univ) ∧
      tsupport (A k) ⊆ Set.univ ×ˢ S := KakeyaCritical.Analysis.Fourier.WavePackets.jointAmplitude_regular hU ha hv hs hd hdn k
  have hB (k : ℕ) : ContDiffOn ℝ ∞ (B k) (U ×ˢ Set.univ) ∧
      tsupport (B k) ⊆ Set.univ ×ˢ S :=
    ⟨KakeyaCritical.Analysis.Fourier.WavePackets.joint_quotient_contDiffOn hU (hA k).1 (hA k).2 hd hdn,
      (KakeyaCritical.Analysis.Fourier.WavePackets.tsupport_quotientAmplitude_subset _ _).trans (hA k).2⟩
  have hcont : ContinuousOn (A N) (K ×ˢ S) :=
    (hA N).1.continuousOn.mono (fun q hq => ⟨hKU hq.1, trivial⟩)
  obtain ⟨C, hCp, hC⟩ := ((hK.prod hS).image_of_continuousOn hcont).isBounded.exists_pos_norm_le
  refine ⟨C * μ.real S, mul_nonneg hCp.le ENNReal.toReal_nonneg, ?_⟩
  intro p hp h hh
  have hpU := hKU hp
  have hslice (k : ℕ) : tsupport (fun ξ => A k (p, ξ)) ⊆ S :=
    KakeyaCritical.Analysis.Fourier.WavePackets.tsupport_slice_subset hS.isClosed (hA k).2 p
  have hbslice (k : ℕ) : tsupport (fun ξ => B k (p, ξ)) ⊆ S :=
    KakeyaCritical.Analysis.Fourier.WavePackets.tsupport_slice_subset hS.isClosed (hB k).2 p
  have hdecay : ‖∫ ξ, KakeyaCritical.Analysis.Fourier.WavePackets.oscillation (φ p) h ξ * a (p, ξ) ∂μ‖ ≤
      h ^ N * ∫ ξ, ‖A N (p, ξ)‖ ∂μ := by
    apply KakeyaCritical.Analysis.Fourier.WavePackets.norm_integral_oscillation_mul_le (a := fun k ξ => A k (p, ξ))
      (b := fun k ξ => B k (p, ξ)) (d := fun ξ => d (p, ξ)) hh (v p) N
    · intro k _ ξ hξ
      exact hφ p hpU ξ (hbslice k hξ)
    · intro k _ ξ
      have hdiff := ((hB k).1.contDiffAt
        ((hU.prod isOpen_univ).mem_nhds (show (p, ξ) ∈ U ×ˢ Set.univ from ⟨hpU, trivial⟩))).differentiableAt (by simp)
      simpa [HasLineDerivAt, A, KakeyaCritical.Analysis.Fourier.WavePackets.jointAmplitude, KakeyaCritical.Analysis.Fourier.WavePackets.jointAmplitudeStep] using
        hdiff.hasFDerivAt.hasLineDerivAt (0, v p)
    · intro k _ ξ
      dsimp [B, KakeyaCritical.Analysis.Fourier.WavePackets.quotientAmplitude]
      by_cases hξ : ξ ∈ S
      · field_simp [hdn (p, ξ) ⟨hpU, hξ⟩]
      · have hz : A k (p, ξ) = 0 := image_eq_zero_of_notMem_tsupport
          (fun hmem => hξ ((hA k).2 hmem).2)
        simp [hz]
    · intro k _
      have hsa : HasCompactSupport (fun ξ => A k (p, ξ)) :=
        hS.of_isClosed_subset (isClosed_tsupport _) (hslice k)
      exact ((KakeyaCritical.Analysis.Fourier.WavePackets.continuous_oscillation (hφc p hpU) h).mul
        (KakeyaCritical.Analysis.Fourier.WavePackets.contDiff_slice hU (hA k).1 hpU).continuous).integrable_of_hasCompactSupport hsa.mul_left
    · intro k _
      have hsb : HasCompactSupport (fun ξ => B k (p, ξ)) :=
        hS.of_isClosed_subset (isClosed_tsupport _) (hbslice k)
      exact ((KakeyaCritical.Analysis.Fourier.WavePackets.continuous_oscillation (hφc p hpU) h).mul
        (KakeyaCritical.Analysis.Fourier.WavePackets.contDiff_slice hU (hB k).1 hpU).continuous).integrable_of_hasCompactSupport hsb.mul_left
  apply hdecay.trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hh.le N)
  apply KakeyaCritical.Analysis.Fourier.WavePackets.integral_norm_le_of_compact_support_bound hS
    (subset_trans (subset_tsupport _) (hslice N))
  intro ξ hξ
  exact hC _ ⟨(p, ξ), ⟨hp, hξ⟩, rfl⟩
theorem uniform_fourier_integral_decay
    {Q E : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {K : Set Q} {S : Set E} (hK : IsCompact K) (hS : IsCompact S)
    {a : Q × E → ℂ} (ha : ContDiff ℝ ∞ a) (hs : tsupport a ⊆ Set.univ ×ˢ S) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ∀ x : E, x ≠ 0 →
      ‖∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * a (q, ξ) ∂μ‖ ≤
        (‖x‖⁻¹) ^ N * C := by
  let U : Set (E × Q) := {p | 0 < ‖p.1‖}
  let K' : Set (E × Q) := Metric.sphere (0 : E) 1 ×ˢ K
  let a' : (E × Q) × E → ℂ := fun z ↦ a (z.1.2, z.2)
  have hU : IsOpen U := isOpen_lt continuous_const continuous_fst.norm
  have hK' : IsCompact K' := (isCompact_sphere (0 : E) 1).prod hK
  have hKU : K' ⊆ U := by
    intro p hp
    have hu : ‖p.1‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hp.1
    change 0 < ‖p.1‖
    rw [hu]
    norm_num
  have ha' : ContDiff ℝ ∞ a' := ha.comp (contDiff_fst.snd.prodMk contDiff_snd)
  have hs' : tsupport a' ⊆ Set.univ ×ˢ S := by
    intro z hz
    refine ⟨trivial, ?_⟩
    exact (hs (tsupport_comp_subset_preimage a (continuous_fst.snd.prodMk continuous_snd) hz)).2
  obtain ⟨C, hC, hb⟩ := uniform_rapid_decay_joint_amplitude (μ := μ) hU hK' hKU hS
    (φ := fun p ξ ↦ inner ℝ p.1 ξ) (d := fun z ↦ inner ℝ z.1.1 z.1.1)
    (v := fun p ↦ p.1) (a := a')
    (fun _ _ ↦ continuous_const.inner continuous_id) contDiff_fst
    (fun p _ ξ _ ↦ (innerSL ℝ p.1).hasFDerivAt.hasLineDerivAt p.1)
    (by
      intro z _
      have hdreal : ContDiff ℝ ∞ (fun z : (E × Q) × E ↦ inner ℝ z.1.1 z.1.1) :=
        ContDiff.inner (𝕜 := ℝ) contDiff_fst.fst contDiff_fst.fst
      exact (Complex.ofRealCLM.contDiff.comp hdreal).contDiffAt)
    (by
      intro z hz
      rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero _ (ne_of_gt hz.1))
    ha'.contDiffOn hs' N
  refine ⟨C, hC, ?_⟩
  intro q hq x hx
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : E := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hnorm.ne']
  have hp : (u, q) ∈ K' := ⟨by simpa only [Metric.mem_sphere, dist_zero_right] using hu, hq⟩
  have hbound := hb (u, q) hp (‖x‖⁻¹) (inv_pos.mpr hnorm)
  have heq (ξ : E) : KakeyaCritical.Analysis.Fourier.WavePackets.oscillation (fun ξ ↦ inner ℝ u ξ) (‖x‖⁻¹) ξ =
      Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) := by
    have hreal : inner ℝ u ξ / ‖x‖⁻¹ = inner ℝ x ξ := by
      dsimp only [u]
      rw [real_inner_smul_left]
      field_simp
    unfold KakeyaCritical.Analysis.Fourier.WavePackets.oscillation
    rw [hreal]
    congr 1
    ring
  simpa only [heq, a'] using hbound
theorem bounded_and_power_decay {a F B D : ℝ} (ha : 0 ≤ a) (_ : 0 ≤ F)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (N : ℕ) (hsmall : F ≤ B)
    (hlarge : 0 < a → F ≤ (a⁻¹) ^ N * D) :
    F ≤ (2 ^ N * (B + D)) * (1 + a) ^ (-(N : ℝ)) := by
  have htwo : 0 ≤ (2 : ℝ) ^ N := by positivity
  have hmul : F * (1 + a) ^ N ≤ 2 ^ N * (B + D) := by
    by_cases haone : a ≤ 1
    · calc
        F * (1 + a) ^ N ≤ B * 2 ^ N :=
          mul_le_mul hsmall (pow_le_pow_left₀ (by linarith) (by linarith) N) (by positivity) hB
        _ ≤ 2 ^ N * (B + D) := by nlinarith
    · have hapos : 0 < a := by linarith
      calc
        F * (1 + a) ^ N ≤ ((a⁻¹) ^ N * D) * (2 * a) ^ N :=
          mul_le_mul (hlarge hapos) (pow_le_pow_left₀ (by linarith) (by linarith) N)
            (by positivity) (by positivity)
        _ = 2 ^ N * D := by rw [mul_pow, inv_pow]; field_simp
        _ ≤ 2 ^ N * (B + D) := by nlinarith
  rw [Real.rpow_neg (by linarith : 0 ≤ 1 + a), Real.rpow_natCast, ← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos (by linarith) N)).mpr hmul
theorem uniform_fourier_integral_bound
    {Q E : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {K : Set Q} {S : Set E} (hK : IsCompact K) (hS : IsCompact S)
    {a : Q × E → ℂ} (ha : Continuous a) (hs : tsupport a ⊆ Set.univ ×ˢ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ∀ x : E,
      ‖∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * a (q, ξ) ∂μ‖ ≤ C := by
  obtain ⟨B, hB, hb⟩ := ((hK.prod hS).image ha).isBounded.exists_pos_norm_le
  refine ⟨B * μ.real S, mul_nonneg hB.le ENNReal.toReal_nonneg, ?_⟩
  intro q hq x
  calc
    _ ≤ ∫ ξ, ‖Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * a (q, ξ)‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ = ∫ ξ, ‖a (q, ξ)‖ ∂μ := by
      congr 1
      ext ξ
      simp [Complex.norm_exp]
    _ ≤ B * μ.real S := by
      apply KakeyaCritical.Analysis.Fourier.WavePackets.integral_norm_le_of_compact_support_bound hS
        ((subset_tsupport _).trans (KakeyaCritical.Analysis.Fourier.WavePackets.tsupport_slice_subset hS.isClosed hs q))
      intro ξ hξ
      exact hb _ ⟨(q, ξ), ⟨hq, hξ⟩, rfl⟩
theorem uniform_fourier_integral_polynomial_decay
    {Q E : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {K : Set Q} {S : Set E} (hK : IsCompact K) (hS : IsCompact S)
    {a : Q × E → ℂ} (ha : ContDiff ℝ ∞ a) (hs : tsupport a ⊆ Set.univ ×ˢ S) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ∀ x : E,
      ‖∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * a (q, ξ) ∂μ‖ ≤
        C * (1 + ‖x‖) ^ (-(N : ℝ)) := by
  obtain ⟨B, hB, hb⟩ := uniform_fourier_integral_bound (μ := μ) hK hS ha.continuous hs
  obtain ⟨D, hD, hd⟩ := uniform_fourier_integral_decay (μ := μ) hK hS ha hs N
  refine ⟨2 ^ N * (B + D), by positivity, ?_⟩
  intro q hq x
  exact bounded_and_power_decay (norm_nonneg _) (norm_nonneg _) hB hD N (hb q hq x)
    (fun hx ↦ hd q hq x (norm_pos_iff.mp hx))
theorem continuous_positive_fourier_integral
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {g : E → ℂ}
    (hg : Integrable g μ) :
    Continuous (fun x : E ↦ ∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * g ξ ∂μ) := by
  have hnorm (x ξ : E) : ‖Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * g ξ‖ = ‖g ξ‖ := by
    simp [Complex.norm_exp]
  have hi (x : E) : Integrable (fun ξ ↦ Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * g ξ) μ := by
    have hc : Continuous (fun ξ : E ↦ Complex.exp (Complex.I * (inner ℝ x ξ : ℂ))) := by fun_prop
    exact hg.mono (hc.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ ↦ (hnorm x ξ).le)
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_integral_filter_of_dominated_convergence (fun ξ ↦ ‖g ξ‖)
  · exact Filter.Eventually.of_forall fun z ↦ (hi z).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun z ↦ Filter.Eventually.of_forall fun ξ ↦ (hnorm z ξ).le
  · exact hg.norm
  · exact Filter.Eventually.of_forall fun ξ ↦ Continuous.tendsto (by fun_prop) x
theorem uniform_fourier_integral_L1
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : ℕ}
    {K : Set Q} {S : Set (Space n)} (hK : IsCompact K) (hS : IsCompact S)
    {a : Q × Space n → ℂ} (ha : ContDiff ℝ ∞ a) (hs : tsupport a ⊆ Set.univ ×ˢ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K,
      Integrable (fun x : Space n ↦ ∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * a (q, ξ)) ∧
      (∫ x : Space n, ‖∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * a (q, ξ)‖) ≤ C := by
  obtain ⟨D, hD, hb⟩ := uniform_fourier_integral_polynomial_decay (μ := (volume : Measure (Space n)))
    hK hS ha hs (n + 1)
  let w : Space n → ℝ := fun x ↦ D * (1 + ‖x‖) ^ (-((n + 1 : ℕ) : ℝ))
  have hw : Integrable w := by
    apply Integrable.const_mul
    apply integrable_one_add_norm
    simp [Space]
  refine ⟨∫ x, w x, integral_nonneg (fun x ↦ mul_nonneg hD (Real.rpow_nonneg (by positivity) _)), ?_⟩
  intro q hq
  have hslice : HasCompactSupport (fun ξ ↦ a (q, ξ)) :=
    hS.of_isClosed_subset (isClosed_tsupport _) (KakeyaCritical.Analysis.Fourier.WavePackets.tsupport_slice_subset hS.isClosed hs q)
  have hqa : Integrable (fun ξ ↦ a (q, ξ)) :=
    (ha.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport hslice
  have hi : Integrable (fun x : Space n ↦ ∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * a (q, ξ)) :=
    hw.mono' (continuous_positive_fourier_integral hqa).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ hb q hq x)
  exact ⟨hi, integral_mono_ae hi.norm hw (Filter.Eventually.of_forall fun x ↦ hb q hq x)⟩
end KakeyaCritical.Analysis.Fourier.BochnerRiesz
end
end
section
open _root_.MeasureTheory FourierTransform
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.Wave
theorem angularFourier_scaled {n : ℕ} (f : Space n → ℂ) (ξ : Space n) :
    KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularFourier f ((2 * Real.pi) • ξ) = 𝓕 f ξ := by
  rw [KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularFourier, Real.fourier_eq']
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x ↦ by
    simp only [inner_smul_right, Complex.ofReal_mul, Complex.ofReal_neg, smul_eq_mul]
    congr 2
    push_cast
    ring
theorem angularInverse_eq_fourierInv_scaled {n : ℕ} (g : Space n → ℂ) (x : Space n) :
    KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse g x = 𝓕⁻ (fun ξ ↦ g ((2 * Real.pi) • ξ)) x := by
  have hπ : 0 ≤ 2 * Real.pi := by positivity
  have hchange := Measure.integral_comp_smul_of_nonneg (volume : Measure (Space n))
    (fun ξ ↦ Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * g ξ)
    (2 * Real.pi) (hR := hπ)
  calc
    KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse g x =
      ∫ ξ, Complex.exp (Complex.I * ((inner ℝ x ((2 * Real.pi) • ξ) : ℝ) : ℂ)) *
        g ((2 * Real.pi) • ξ) := by
      simpa [KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse, Space] using hchange.symm
    _ = 𝓕⁻ (fun ξ ↦ g ((2 * Real.pi) • ξ)) x := by
      rw [Real.fourierInv_eq']
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ξ ↦ by
        simp only [inner_smul_right, real_inner_comm x ξ, Complex.ofReal_mul, smul_eq_mul]
        congr 2
        push_cast
        ring
theorem halfWaveIntegral_eq_fourierInv {n : ℕ} (t : ℝ) (f : Space n → ℂ) :
    KakeyaCritical.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f = 𝓕⁻ (fun ξ ↦ wavePhase t ξ * 𝓕 f ξ) := by
  funext x
  rw [KakeyaCritical.Analysis.Fourier.LocalSmoothing.halfWaveIntegral, angularInverse_eq_fourierInv_scaled]
  rw [Real.fourierInv_eq', Real.fourierInv_eq']
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ξ ↦ by
    have hphase : Complex.exp (-Complex.I * (t * ‖(2 * Real.pi) • ξ‖ : ℝ)) =
        wavePhase t ξ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      unfold wavePhase
      congr 1
      push_cast
      ring
    dsimp only
    rw [hphase, angularFourier_scaled]
end KakeyaCritical.Analysis.Fourier.Wave
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.BochnerRiesz
theorem angularInverse_dilate {n : ℕ} (g : Space n → ℂ) {r : ℝ} (hr : 0 < r)
    (x : Space n) :
    KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ g (r • ξ)) x = (r ^ n)⁻¹ • KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse g (r⁻¹ • x) := by
  have hchange := Measure.integral_comp_smul_of_nonneg (volume : Measure (Space n))
    (fun ξ ↦ Complex.exp (Complex.I * ((inner ℝ (r⁻¹ • x) ξ : ℝ) : ℂ)) * g ξ)
    r (hR := hr.le)
  have hid (ξ : Space n) : inner ℝ (r⁻¹ • x) (r • ξ) = inner ℝ x ξ := by
    rw [real_inner_smul_left, inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  simp only [hid, Space, finrank_euclideanSpace_fin] at hchange
  simp only [KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse]
  rw [hchange]
  exact smul_comm _ _ _
theorem angularInverse_smul_real {n : ℕ} (c : ℝ) (g : Space n → ℂ) (x : Space n) :
    KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ c • g ξ) x = c • KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse g x := by
  simp only [KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse, mul_smul_comm, integral_smul]
  exact smul_comm _ _ _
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
@[simp] theorem schwartzDilate_apply {n : ℕ} (r : ℝ) (hr : r ≠ 0)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) : schwartzDilate r hr f x = f (r • x) := rfl
theorem eLpNorm_dilate {n : ℕ} (f : Space n → ℂ) (hf : Measurable f) (p : ℝ≥0∞)
    {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun x ↦ f (r • x)) p (volume : Measure (Space n)) =
      ENNReal.ofReal ((r ^ n)⁻¹) ^ (1 / p.toReal) * eLpNorm f p (volume : Measure (Space n)) := by
  have hcont : Continuous (fun x : Space n ↦ r • x) := by fun_prop
  have hm : AEMeasurable (fun x : Space n ↦ r • x) (volume : Measure (Space n)) :=
    hcont.measurable.aemeasurable
  have h := (eLpNorm_map_measure (p := p) (g := f) hf.aestronglyMeasurable hm).symm
  rw [Measure.map_addHaar_smul (volume : Measure (Space n)) hr.ne'] at h
  simp only [Space, finrank_euclideanSpace_fin,
    abs_of_pos (inv_pos.mpr (pow_pos hr n))] at h
  rw [eLpNorm_smul_measure_of_ne_zero (by positivity) _ _ _] at h
  simpa only [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_one, smul_eq_mul] using h
end KakeyaCritical.Analysis.Fourier.BochnerRiesz
end
end
section
namespace KakeyaCritical.Analysis.Fourier.WavePackets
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
theorem lintegral_weighted_rpow_le {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {k f : α → ℝ≥0∞} (hk : Measurable k) (hf : Measurable f)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, k x * f x ∂ν) ^ p ≤
      (∫⁻ x, k x ∂ν) ^ (p - 1) * ∫⁻ x, k x * f x ^ p ∂ν := by
  have hb := lintegral_rpow_le_mass_mul (ν := ν.withDensity k) hf hp
  simpa only [lintegral_withDensity_eq_lintegral_mul _ hk hf,
    lintegral_withDensity_eq_lintegral_mul _ hk (hf.pow_const p),
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Pi.mul_apply] using hb
section Convolution
variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]
  [MeasurableAdd₂ G] [MeasurableNeg G]
  {μ : Measure G} [SFinite μ] [μ.IsAddRightInvariant]
theorem lintegral_convolution_rpow_le {k f : G → ℝ≥0∞}
    (hk : Measurable k) (hf : Measurable f) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, (∫⁻ y, k y * f (x - y) ∂μ) ^ p ∂μ) ≤
      (∫⁻ y, k y ∂μ) ^ p * ∫⁻ x, f x ^ p ∂μ := by
  calc
    _ ≤ ∫⁻ x, (∫⁻ y, k y ∂μ) ^ (p - 1) *
        (∫⁻ y, k y * f (x - y) ^ p ∂μ) ∂μ := by
      apply lintegral_mono
      intro x
      exact lintegral_weighted_rpow_le hk (hf.comp (measurable_const.sub measurable_id)) hp
    _ = (∫⁻ y, k y ∂μ) ^ (p - 1) *
        (∫⁻ x, ∫⁻ y, k y * f (x - y) ^ p ∂μ ∂μ) := by
      apply lintegral_const_mul''
      fun_prop
    _ = (∫⁻ y, k y ∂μ) ^ (p - 1) *
        (∫⁻ y, ∫⁻ x, k y * f (x - y) ^ p ∂μ ∂μ) := by
      rw [lintegral_lintegral_swap (by fun_prop)]
    _ = (∫⁻ y, k y ∂μ) ^ (p - 1) *
        ((∫⁻ y, k y ∂μ) * ∫⁻ x, f x ^ p ∂μ) := by
      congr 1
      have hid (y : G) : (∫⁻ x, k y * f (x - y) ^ p ∂μ) =
          k y * ∫⁻ x, f x ^ p ∂μ := by
        have hm : AEMeasurable (fun x : G => f (x - y) ^ p) μ := by fun_prop
        rw [lintegral_const_mul'' (k y) hm,
          lintegral_sub_right_eq_self (fun x => f x ^ p) y]
      simp_rw [hid]
      exact lintegral_mul_const'' _ hk.aemeasurable
    _ = _ := by
      rw [← mul_assoc]
      congr 1
      calc
        _ = (∫⁻ y, k y ∂μ) ^ (p - 1) * (∫⁻ y, k y ∂μ) ^ (1 : ℝ) := by
          rw [ENNReal.rpow_one]
        _ = (∫⁻ y, k y ∂μ) ^ (p - 1 + 1) :=
          (ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hp) zero_le_one).symm
        _ = _ := by congr 1; ring
noncomputable def complexConvolution (k f : G → ℂ) (μ : Measure G) (x : G) : ℂ :=
  ∫ y, k y * f (x - y) ∂μ
theorem aestronglyMeasurable_complexConvolution {k f : G → ℂ}
    (hk : AEStronglyMeasurable k μ) (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (complexConvolution k f μ) μ := by
  exact (hk.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hf).integral_prod_right'
theorem complexConvolution_rpow_integral_le {k f : G → ℂ}
    (hk : Measurable k) (hf : Measurable f) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, ‖complexConvolution k f μ x‖ₑ ^ p ∂μ) ≤
      (∫⁻ y, ‖k y‖ₑ ∂μ) ^ p * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  apply le_trans ?_ (lintegral_convolution_rpow_le hk.enorm hf.enorm hp)
  apply lintegral_mono
  intro x
  apply ENNReal.rpow_le_rpow ?_ (by linarith)
  simpa only [complexConvolution, enorm_mul] using
    enorm_integral_le_lintegral_enorm (fun y => k y * f (x - y))
theorem eLpNorm_complexConvolution_le_of_measurable {k f : G → ℂ}
    (hk : Measurable k) (hf : Measurable f) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    eLpNorm (complexConvolution k f μ) p μ ≤ eLpNorm k 1 μ * eLpNorm f p μ := by
  have hp₀ : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hpr : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top).mpr hp
  have hpr₀ : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hpr
  rw [integrableMoment hp₀ hp_top
    (aestronglyMeasurable_complexConvolution hk.aestronglyMeasurable hf.aestronglyMeasurable),
    absoluteMoment hk.aestronglyMeasurable,
    integrableMoment hp₀ hp_top hf.aestronglyMeasurable]
  have hb := ENNReal.rpow_le_rpow (complexConvolution_rpow_integral_le (μ := μ) hk hf hpr)
    (show 0 ≤ 1 / p.toReal by positivity)
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (show 0 ≤ 1 / p.toReal by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hpr₀.ne', ENNReal.rpow_one] using hb
theorem eLpNorm_complexConvolution_le {k f : G → ℂ}
    (hk : AEStronglyMeasurable k μ) (hf : AEStronglyMeasurable f μ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    eLpNorm (complexConvolution k f μ) p μ ≤ eLpNorm k 1 μ * eLpNorm f p μ := by
  have heq : complexConvolution k f μ = complexConvolution (hk.mk k) (hf.mk f) μ :=
    convolution_congr (ContinuousLinearMap.mul ℂ ℂ) hk.ae_eq_mk hf.ae_eq_mk
  rw [heq, eLpNorm_congr_ae hk.ae_eq_mk, eLpNorm_congr_ae hf.ae_eq_mk]
  exact eLpNorm_complexConvolution_le_of_measurable hk.stronglyMeasurable_mk.measurable
    hf.stronglyMeasurable_mk.measurable hp hp_top
end Convolution
section WaveTail
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]
end WaveTail
end KakeyaCritical.Analysis.Fourier.WavePackets
end
section
namespace KakeyaCritical.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal
section WaveTail
open scoped ContDiff RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]
omit [FiniteDimensional ℝ E] in
theorem continuous_semiclassicalWaveKernel_spacetime {a : E → ℂ}
    (ha : Continuous a) (hs : HasCompactSupport a) (h : ℝ) :
    Continuous (fun q : ℝ × E => semiclassicalWaveKernel μ a h q.1 q.2) := by
  apply continuous_const.mul
  apply continuous_of_dominated (bound := fun ξ => ‖a ξ‖)
  · intro q
    apply Continuous.aestronglyMeasurable
    exact (continuous_oscillation (by unfold euclideanWavePhase; fun_prop) h).mul ha
  · intro q
    exact Filter.Eventually.of_forall fun ξ => by simp [norm_oscillation]
  · exact (ha.integrable_of_hasCompactSupport hs).norm
  · apply Filter.Eventually.of_forall
    intro ξ
    unfold oscillation euclideanWavePhase
    fun_prop
end WaveTail
end KakeyaCritical.Analysis.Fourier.WavePackets
end
section
namespace KakeyaCritical.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ContDiff RealInnerProductSpace FourierTransform
noncomputable def waveAmplitude {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  Complex.exp (-Complex.I * (((T / h) * ‖ξ‖ : ℝ) : ℂ)) * φ ξ
theorem hasCompactSupport_waveAmplitude {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hs : HasCompactSupport φ) (h T : ℝ) : HasCompactSupport (waveAmplitude φ h T) :=
  hs.mul_left
theorem contDiff_waveAmplitude {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    (h T : ℝ) : ContDiff ℝ ∞ (waveAmplitude φ h T) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hξ : ξ = 0
  · subst ξ
    have hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport (waveAmplitude φ h T) := by
      exact fun hz => hzero (tsupport_mul_subset_right hz)
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hz)
  · have hc := Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
      ((contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin n) => T / h) ξ).mul
        (contDiffAt_norm ℝ hξ))
    exact (((contDiffAt_const.mul hc).cexp).mul hφ.contDiffAt)
end KakeyaCritical.Analysis.Fourier.WavePackets
end
section
namespace KakeyaCritical.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ContDiff RealInnerProductSpace
theorem scaled_wave_integral {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (X : EuclideanSpace ℝ (Fin n)) :
    (∫ ξ, oscillation (euclideanWavePhase X T) 1 ξ * φ (h • ξ)) =
      semiclassicalWaveKernel volume φ h T X := by
  have hp (ξ : EuclideanSpace ℝ (Fin n)) :
      oscillation (euclideanWavePhase X T) 1 ξ =
        oscillation (euclideanWavePhase X T) h (h • ξ) := by
    unfold oscillation euclideanWavePhase
    congr 2
    rw [inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    field_simp
  simp_rw [hp]
  rw [Measure.integral_comp_smul_of_nonneg volume
    (fun ξ => oscillation (euclideanWavePhase X T) h ξ * φ ξ) h (hR := hh.le)]
  simp only [semiclassicalWaveKernel, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
theorem wave_phase_factorization {n : ℕ} (X Y ξ : EuclideanSpace ℝ (Fin n)) (T : ℝ) :
    Complex.exp (Complex.I * (⟪X, ξ⟫ : ℂ)) *
        (Complex.exp (-Complex.I * ((T * ‖ξ‖ : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (⟪Y, ξ⟫ : ℂ))) =
      oscillation (euclideanWavePhase (X - Y) T) 1 ξ := by
  rw [← Complex.exp_add, ← Complex.exp_add]
  unfold oscillation euclideanWavePhase
  congr 1
  simp only [inner_sub_left, div_one]
  push_cast
  ring
theorem frequencyHalfWave_eq_integral_kernel {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : Continuous φ) (hs : HasCompactSupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) (X : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun Y => semiclassicalWaveKernel volume φ h T (X - Y) * f Y) ∧
    KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h T f X =
      (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ *
        ∫ Y, semiclassicalWaveKernel volume φ h T (X - Y) * f Y := by
  let G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℂ := fun q =>
    oscillation (euclideanWavePhase (X - q.2) T) 1 q.1 * φ (h • q.1) * f q.2
  have hcut : Integrable (fun ξ => φ (h • ξ)) :=
    (hφ.comp (continuous_const.smul continuous_id)).integrable_of_hasCompactSupport
      (hs.comp_smul hh.ne')
  have hosc : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      oscillation (euclideanWavePhase (X - q.2) T) 1 q.1) := by
    unfold oscillation euclideanWavePhase
    fun_prop
  have hG : Integrable G (volume.prod volume) := by
    apply (hcut.norm.mul_prod hf.norm).mono
      ((hosc.aestronglyMeasurable.mul hcut.aestronglyMeasurable.comp_fst).mul
        hf.aestronglyMeasurable.comp_snd)
    filter_upwards [] with q
    simp [norm_mul, norm_oscillation]
  have hinner (Y : EuclideanSpace ℝ (Fin n)) :
      (∫ ξ, G (ξ, Y)) = semiclassicalWaveKernel volume φ h T (X - Y) * f Y := by
    dsimp [G]
    rw [integral_mul_const, scaled_wave_integral φ hh]
  refine ⟨?_, ?_⟩
  · simpa only [hinner] using hG.integral_prod_right
  · unfold KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularFourier
    simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
    congr 1
    trans ∫ ξ, ∫ Y, G (ξ, Y)
    · apply integral_congr_ae
      filter_upwards [] with ξ
      simp_rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with Y
      dsimp [G]
      rw [← wave_phase_factorization X Y ξ T]
      ring
    · rw [integral_integral_swap hG]
      apply integral_congr_ae
      filter_upwards [] with Y
      exact hinner Y
theorem frequencyHalfWave_eq_complexConvolution {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : Continuous φ) (hs : HasCompactSupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) (X : EuclideanSpace ℝ (Fin n)) :
    KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h T f X = (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ *
      complexConvolution (semiclassicalWaveKernel volume φ h T) f volume X := by
  rw [(frequencyHalfWave_eq_integral_kernel hφ hs hh T hf X).2]
  congr 1
  simpa only [complexConvolution, sub_sub_cancel] using
    (integral_sub_left_eq_self
      (fun Y => semiclassicalWaveKernel volume φ h T (X - Y) * f Y) volume X).symm
end KakeyaCritical.Analysis.Fourier.WavePackets
end
section
open KakeyaCritical.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.BochnerRiesz
theorem eLpNorm_normalized_dilate_one {n : ℕ} (K : Space n → ℂ) (hK : Measurable K)
    {h : ℝ} (hh : 0 < h) :
    eLpNorm (fun x ↦ (h ^ n)⁻¹ • K (h⁻¹ • x)) 1 volume = eLpNorm K 1 volume := by
  change eLpNorm ((h ^ n)⁻¹ • (fun x ↦ K (h⁻¹ • x))) 1 volume = _
  rw [eLpNorm_const_smul, eLpNorm_dilate K hK 1 (inv_pos.mpr hh)]
  simp only [ENNReal.toReal_one, div_one, ENNReal.rpow_one, inv_pow, inv_inv]
  rw [Real.enorm_eq_ofReal (inv_nonneg.mpr (pow_nonneg hh.le n)), ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hh.le n))]
  simp [hh.ne']
theorem continuous_angularInverse {n : ℕ} {g : Space n → ℂ} (hg : Integrable g) :
    Continuous (KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse g) := by
  change Continuous ((((2 * Real.pi) ^ n)⁻¹ : ℝ) •
    (fun x : Space n ↦ ∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * g ξ))
  exact (continuous_positive_fourier_integral hg).const_smul _
theorem angularInverse_scaled_eq_waveKernel {n : ℕ} (φ : Space n → ℂ)
    {h : ℝ} (hh : 0 < h) (x : Space n) :
    KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ φ (h • ξ)) x =
      (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ *
        KakeyaCritical.Analysis.Fourier.WavePackets.semiclassicalWaveKernel volume φ h 0 x := by
  rw [← KakeyaCritical.Analysis.Fourier.WavePackets.scaled_wave_integral φ hh 0 x]
  simp only [KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ξ
  simp only [KakeyaCritical.Analysis.Fourier.WavePackets.oscillation, KakeyaCritical.Analysis.Fourier.WavePackets.euclideanWavePhase, zero_mul, sub_zero, div_one]
  rw [mul_comm (inner ℝ x ξ : ℂ) Complex.I]
theorem frequencyHalfWave_zero_eq_convolution {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    {f : Space n → ℂ} (hf : Integrable f) (x : Space n) :
    KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h 0 f x = KakeyaCritical.Analysis.Fourier.WavePackets.complexConvolution
      (KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ φ (h • ξ))) f volume x := by
  rw [KakeyaCritical.Analysis.Fourier.WavePackets.frequencyHalfWave_eq_complexConvolution hφ hc hh 0 hf]
  simp only [KakeyaCritical.Analysis.Fourier.WavePackets.complexConvolution, angularInverse_scaled_eq_waveKernel φ hh,
    mul_assoc, integral_const_mul]
theorem eLpNorm_angularInverse_dilate_one {n : ℕ} {φ : Space n → ℂ}
    (hφ : Integrable φ) {h : ℝ} (hh : 0 < h) :
    eLpNorm (KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ φ (h • ξ))) 1 volume =
      eLpNorm (KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse φ) 1 volume := by
  have heq : KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ φ (h • ξ)) =
      fun x ↦ (h ^ n)⁻¹ • KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse φ (h⁻¹ • x) :=
    funext (angularInverse_dilate φ hh)
  rw [heq]
  exact eLpNorm_normalized_dilate_one _ (continuous_angularInverse hφ).measurable hh
theorem eLpNorm_frequencyHalfWave_zero_le {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    {f : Space n → ℂ} (hf : Integrable f) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) :
    eLpNorm (KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h 0 f) p volume ≤
      eLpNorm (KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse φ) 1 volume * eLpNorm f p volume := by
  have hφint : Integrable φ := hφ.integrable_of_hasCompactSupport hc
  have hscaled : Integrable (fun ξ ↦ φ (h • ξ)) :=
    (hφ.comp (continuous_const.smul continuous_id)).integrable_of_hasCompactSupport
      (hc.comp_smul hh.ne')
  have heq : KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h 0 f = KakeyaCritical.Analysis.Fourier.WavePackets.complexConvolution
      (KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ φ (h • ξ))) f volume := by
    funext x
    exact frequencyHalfWave_zero_eq_convolution hφ hc hh hf x
  rw [heq, ← eLpNorm_angularInverse_dilate_one hφint hh]
  exact KakeyaCritical.Analysis.Fourier.WavePackets.eLpNorm_complexConvolution_le
    (continuous_angularInverse hscaled).aestronglyMeasurable hf.aestronglyMeasurable hp hp_top
theorem uniform_angularInverse_L1 {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {n : ℕ} {K : Set Q} {S : Set (Space n)} (hK : IsCompact K) (hS : IsCompact S)
    {a : Q × Space n → ℂ} (ha : ContDiff ℝ ∞ a)
    (hs : tsupport a ⊆ Set.univ ×ˢ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K,
      Integrable (KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ a (q, ξ))) ∧
      eLpNorm (KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ a (q, ξ))) 1 volume ≤ ENNReal.ofReal C := by
  obtain ⟨B, hB, hb⟩ := uniform_fourier_integral_L1 hK hS ha hs
  let κ : ℝ := ((2 * Real.pi) ^ n)⁻¹
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  refine ⟨κ * B, mul_nonneg hκ hB, ?_⟩
  intro q hq
  obtain ⟨hi, hn⟩ := hb q hq
  refine ⟨hi.smul κ, ?_⟩
  change eLpNorm (κ • (fun x : Space n ↦ ∫ ξ,
    Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * a (q, ξ))) 1 volume ≤ _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hκ,
    absoluteMoment hi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm hi, ENNReal.ofReal_mul hκ]
  gcongr
theorem uniform_frequencyHalfWave_zero_bound {Q : Type*} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] {n : ℕ} {K : Set Q} {S : Set (Space n)}
    (hK : IsCompact K) (hS : IsCompact S) {a : Q × Space n → ℂ}
    (ha : ContDiff ℝ ∞ a) (hs : tsupport a ⊆ Set.univ ×ˢ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ∀ h : ℝ, 0 < h → ∀ f : Space n → ℂ,
      Integrable f → ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ →
      eLpNorm (KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave (fun ξ ↦ a (q, ξ)) h 0 f) p volume ≤
        ENNReal.ofReal C * eLpNorm f p volume := by
  obtain ⟨C, hC, hc⟩ := uniform_angularInverse_L1 hK hS ha hs
  refine ⟨C, hC, ?_⟩
  intro q hq h hh f hf p hp hptop
  have hcont : Continuous (fun ξ ↦ a (q, ξ)) :=
    ha.continuous.comp (continuous_const.prodMk continuous_id)
  have hcompact : HasCompactSupport (fun ξ ↦ a (q, ξ)) := by
    apply hS.of_isClosed_subset (isClosed_tsupport _)
    intro ξ hξ
    exact (hs (tsupport_comp_subset_preimage a
      (continuous_const.prodMk continuous_id) hξ)).2
  exact (eLpNorm_frequencyHalfWave_zero_le hcont hcompact hh hf hp hptop).trans
    (mul_le_mul' (hc q hq).2 le_rfl)
end KakeyaCritical.Analysis.Fourier.BochnerRiesz
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal ContDiff Topology
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.BochnerRiesz
def annularSobolevSymbol {n : ℕ} (χ : Space n → ℂ) (σ : ℝ) (z : ℝ × Space n) : ℂ :=
  ((z.1 ^ 2 + ‖z.2‖ ^ 2) ^ (σ / 2) : ℝ) * χ z.2
theorem tsupport_annularSobolevSymbol {n : ℕ} (χ : Space n → ℂ) (σ : ℝ) :
    tsupport (annularSobolevSymbol χ σ) ⊆ Set.univ ×ˢ tsupport χ := by
  intro z hz
  refine ⟨trivial, ?_⟩
  exact tsupport_comp_subset_preimage χ continuous_snd
    (tsupport_mul_subset_right (f := fun z : ℝ × Space n ↦
      (((z.1 ^ 2 + ‖z.2‖ ^ 2) ^ (σ / 2) : ℝ) : ℂ)) hz)
theorem contDiff_annularSobolevSymbol {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hzero : (0 : Space n) ∉ tsupport χ) (σ : ℝ) :
    ContDiff ℝ ∞ (annularSobolevSymbol χ σ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z.2 ∈ tsupport χ
  · have hx : z.2 ≠ 0 := by intro h; exact hzero (h ▸ hz)
    have hpos : 0 < z.1 ^ 2 + ‖z.2‖ ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hx))
    have hb : ContDiffAt ℝ ∞ (fun z : ℝ × Space n ↦ z.1 ^ 2 + ‖z.2‖ ^ 2) z :=
      (contDiffAt_fst.pow 2).add (ContDiffAt.norm_sq (𝕜 := ℝ) contDiffAt_snd)
    have hp := hb.rpow_const_of_ne (p := σ / 2) hpos.ne'
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z hp).mul (hχ.contDiffAt.comp z contDiffAt_snd)
  · have hnear := (notMem_tsupport_iff_eventuallyEq.mp hz).comp_tendsto (continuous_snd.tendsto z)
    have heq : annularSobolevSymbol χ σ =ᶠ[𝓝 z] (fun _ ↦ 0) := by
      filter_upwards [hnear] with q hq
      change χ q.2 = 0 at hq
      simp [annularSobolevSymbol, hq]
    exact contDiffAt_const.congr_of_eventuallyEq heq
theorem annularSobolevSymbol_scaling {n : ℕ} (χ : Space n → ℂ) (σ : ℝ)
    {h : ℝ} (hh : 0 < h) (ξ : Space n) :
    annularSobolevSymbol χ σ (h, h • ξ) =
      (h ^ σ : ℝ) * ((1 + ‖ξ‖ ^ 2) ^ (σ / 2) : ℝ) * χ (h • ξ) := by
  have hs : h ^ 2 + ‖h • ξ‖ ^ 2 = h ^ 2 * (1 + ‖ξ‖ ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    ring
  have hp : (h ^ 2 : ℝ) ^ (σ / 2) = h ^ σ := by
    rw [← Real.rpow_natCast_mul hh.le]
    congr 1
    ring
  simp only [annularSobolevSymbol, hs,
    Real.mul_rpow (sq_nonneg h) (show 0 ≤ 1 + ‖ξ‖ ^ 2 by positivity), hp,
    Complex.ofReal_mul]
end KakeyaCritical.Analysis.Fourier.BochnerRiesz
end
end
section
open _root_.MeasureTheory FourierTransform
open scoped ContDiff
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.Wave
theorem inverseFourier_integral_pairing {n : ℕ} (g : Space n → ℂ)
    (hg : Integrable g) (φ : SchwartzMap (Space n) ℂ) :
    (∫ ξ, (𝓕⁻ φ) ξ * g ξ) = ∫ x, φ x * (𝓕⁻ g) x := by
  have hL : (-(innerₗ (Space n))).flip = -(innerₗ (Space n)) := by
    ext x y
    simp [real_inner_comm]
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (e := Real.fourierChar) (L := -(innerₗ (Space n)))
    (μ := volume) (ν := volume)
    Real.continuous_fourierChar
    (by
      change Continuous (fun z : Space n × Space n ↦ -(inner ℝ z.1 z.2))
      exact continuous_inner.neg)
    φ.integrable hg
  rw [hL] at h
  have hφ (ξ : Space n) : (𝓕⁻ φ) ξ = (𝓕⁻ (φ : Space n → ℂ)) ξ :=
    congrFun (SchwartzMap.fourierInv_coe φ) ξ
  simp_rw [hφ]
  change (∫ ξ, VectorFourier.fourierIntegral Real.fourierChar volume
    (-(innerₗ (Space n))) φ ξ * g ξ) =
    ∫ x, φ x * VectorFourier.fourierIntegral Real.fourierChar volume
      (-(innerₗ (Space n))) g x
  simpa only [smul_eq_mul] using h
theorem inverseFourierL2_integral_pairing {n : ℕ} (g : WaveL2 n)
    (φ : SchwartzMap (Space n) ℂ) :
    (∫ x, φ x * ((Lp.fourierTransformₗᵢ (Space n) ℂ).symm g) x) =
      ∫ ξ, (𝓕⁻ φ) ξ * g ξ := by
  have h := congrArg (fun T : TemperedDistribution (Space n) ℂ ↦ T φ)
    (Lp.fourierInv_toTemperedDistribution_eq g)
  simp only [TemperedDistribution.fourierInv_apply,
    Lp.toTemperedDistribution_apply, smul_eq_mul] at h
  change (∫ ξ, (𝓕⁻ φ) ξ * g ξ) =
    ∫ x, φ x * ((Lp.fourierTransformₗᵢ (Space n) ℂ).symm g) x at h
  exact h.symm
theorem inverseFourierL2_coe {n : ℕ} (g : WaveL2 n)
    (hg : Integrable (g : Space n → ℂ)) :
    (fun x ↦ ((Lp.fourierTransformₗᵢ (Space n) ℂ).symm g) x) =ᵐ[volume]
      𝓕⁻ (g : Space n → ℂ) := by
  have hc : Continuous (𝓕⁻ (g : Space n → ℂ)) := by
    rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.mpr hg)]
    exact (Real.Lp.fourierTransformInv _).continuous
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp ((Lp.fourierTransformₗᵢ (Space n) ℂ).symm g)).locallyIntegrable (by norm_num))
    hc.locallyIntegrable
  intro ψ hψ hsψ
  have hsc : HasCompactSupport (Complex.ofRealCLM ∘ ψ) := hsψ.comp_left rfl
  have hdiff : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ψ) := by fun_prop
  let φ := hsc.toSchwartzMap hdiff
  have h := (inverseFourierL2_integral_pairing g φ).trans
    (inverseFourier_integral_pairing (g : Space n → ℂ) hg φ)
  simpa [φ, Complex.real_smul] using h
end KakeyaCritical.Analysis.Fourier.Wave
end
end
section
open _root_.MeasureTheory
open scoped Topology
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.Wave
theorem waveL2_norm_sq_integral {n : ℕ} (f : WaveL2 n) :
    ‖f‖ ^ 2 = ∫ ξ, ‖f ξ‖ ^ 2 := by
  calc
    ‖f‖ ^ 2 = inner ℝ f f := (real_inner_self_eq_norm_sq f).symm
    _ = ∫ ξ, inner ℝ (f ξ) (f ξ) := rfl
    _ = _ := by simp_rw [real_inner_self_eq_norm_sq]
end KakeyaCritical.Analysis.Fourier.Wave
end
end
section
open _root_.MeasureTheory FourierTransform
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.Wave
theorem integrable_wavePhase_mul {n : ℕ} (t : ℝ) (g : Space n → ℂ)
    (hg : Integrable g) : Integrable (fun ξ ↦ wavePhase t ξ * g ξ) := by
  have hm : AEStronglyMeasurable (fun ξ : Space n ↦ wavePhase t ξ * g ξ)
      (volume : Measure (Space n)) :=
    (continuous_wavePhase t).aestronglyMeasurable.mul hg.aestronglyMeasurable
  rw [← integrable_norm_iff hm]
  simpa only [norm_mul, norm_wavePhase, one_mul] using hg.norm
theorem halfWaveL2_schwartz_coe {n : ℕ} (t : ℝ) (f : SchwartzMap (Space n) ℂ) :
    (fun x ↦ halfWaveL2 t (f.toLp 2) x) =ᵐ[volume] KakeyaCritical.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f := by
  have hF : (Lp.fourierTransformₗᵢ (Space n) ℂ) (f.toLp 2) = (𝓕 f).toLp 2 := by
    change 𝓕 (f.toLp 2) = (𝓕 f).toLp 2
    exact SchwartzMap.toLp_fourier_eq f
  let g : WaveL2 n := phaseMultiply t ((𝓕 f).toLp 2)
  have hcoe : (g : Space n → ℂ) =ᵐ[volume]
      fun ξ ↦ wavePhase t ξ * (𝓕 f) ξ := by
    filter_upwards [phaseMultiply_coe t ((𝓕 f).toLp 2),
      (𝓕 f).coeFn_toLp 2 volume] with ξ h₁ h₂
    dsimp only [g]
    rw [h₁, h₂]
  have hg : Integrable (g : Space n → ℂ) :=
    (integrable_wavePhase_mul t (⇑(𝓕 f : SchwartzMap (Space n) ℂ))
      (𝓕 f).integrable).congr hcoe.symm
  have hInv := inverseFourierL2_coe g hg
  have heq : halfWaveL2 t (f.toLp 2) =
      (Lp.fourierTransformₗᵢ (Space n) ℂ).symm g := by
    simp only [halfWaveL2, hF, g]
  rw [heq, halfWaveIntegral_eq_fourierInv]
  filter_upwards [hInv] with x hx
  rw [hx, Real.fourierInv_congr_ae hcoe x]
  simp only [SchwartzMap.fourier_coe]
theorem memLp_halfWaveIntegral_two {n : ℕ} (t : ℝ) (f : SchwartzMap (Space n) ℂ) :
    MemLp (KakeyaCritical.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f) 2 := by
  let u : WaveL2 n := halfWaveL2 t (f.toLp 2 volume)
  have hcoe : (u : Space n → ℂ) =ᵐ[volume] KakeyaCritical.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f :=
    halfWaveL2_schwartz_coe t f
  exact (memLp_congr_ae (p := (2 : ENNReal)) hcoe).mp (Lp.memLp u)
theorem halfWaveIntegral_energy {n : ℕ} (t : ℝ) (f : SchwartzMap (Space n) ℂ) :
    (∫ x, ‖KakeyaCritical.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  let f₂ : WaveL2 n := f.toLp 2 volume
  let u₂ : WaveL2 n := halfWaveL2 t f₂
  have hcoe : (fun x : Space n ↦ u₂ x) =ᵐ[volume] KakeyaCritical.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f :=
    halfWaveL2_schwartz_coe t f
  calc
    (∫ x, ‖KakeyaCritical.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ ^ 2) =
        ∫ x, ‖u₂ x‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [hcoe] with x hx
      rw [hx]
    _ = ‖u₂‖ ^ 2 := (waveL2_norm_sq_integral u₂).symm
    _ = ‖f₂‖ ^ 2 := by simp only [u₂, norm_halfWaveL2]
    _ = ∫ x, ‖f₂ x‖ ^ 2 := waveL2_norm_sq_integral f₂
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [f.coeFn_toLp 2 volume] with x hx
      rw [hx]
end KakeyaCritical.Analysis.Fourier.Wave
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
open _root_.MeasureTheory FourierTransform
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.LocalSmoothing
@[simp] theorem smoothingOrder_two (n : ℕ) : smoothingOrder n 2 = 0 := by
  unfold smoothingOrder
  have h : ((n : ℝ) - 1) / 2 - n / 2 = -(1 / 2 : ℝ) := by ring
  rw [h]
  norm_num
@[simp] theorem besselPotential_zero {n : ℕ} (f : SchwartzMap (Space n) ℂ) :
    besselPotential 0 f = f := by
  have hF : Integrable (𝓕 (f : Space n → ℂ)) := by
    simpa only [← SchwartzMap.fourier_coe] using (𝓕 f).integrable
  funext x
  simp only [besselPotential, zero_div, Real.rpow_zero, one_smul]
  rw [KakeyaCritical.Analysis.Fourier.Wave.angularInverse_eq_fourierInv_scaled]
  simp_rw [KakeyaCritical.Analysis.Fourier.Wave.angularFourier_scaled]
  exact f.integrable.fourierInv_fourier_eq hF f.continuous.continuousAt
theorem continuous_halfWaveIntegral {n : ℕ} (f : SchwartzMap (Space n) ℂ) :
    Continuous (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) := by
  let F : (Space n × ℝ) → Space n → ℂ := fun z ξ ↦
    Complex.exp (((2 * Real.pi * inner ℝ ξ z.1 : ℝ) : ℂ) * Complex.I) *
      KakeyaCritical.Analysis.Fourier.Wave.wavePhase z.2 ξ * (𝓕 f) ξ
  have hrep : (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) =
      fun z ↦ ∫ ξ, F z ξ := by
    funext z
    rw [KakeyaCritical.Analysis.Fourier.Wave.halfWaveIntegral_eq_fourierInv, Real.fourierInv_eq']
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ξ ↦ by
      simp only [F, smul_eq_mul, mul_assoc, SchwartzMap.fourier_coe]
  rw [hrep]
  apply continuous_of_dominated (bound := fun ξ ↦ ‖(𝓕 f) ξ‖)
  · intro z
    have hleft : Continuous (fun ξ : Space n ↦
        Complex.exp (((2 * Real.pi * inner ℝ ξ z.1 : ℝ) : ℂ) * Complex.I) *
          KakeyaCritical.Analysis.Fourier.Wave.wavePhase z.2 ξ) := by
      unfold KakeyaCritical.Analysis.Fourier.Wave.wavePhase
      fun_prop
    exact (hleft.mul (𝓕 f).continuous).aestronglyMeasurable
  · intro z
    exact Filter.Eventually.of_forall fun ξ ↦ by
      simp [F, Complex.norm_exp]
  · exact (𝓕 f).integrable.norm
  · exact Filter.Eventually.of_forall fun ξ ↦ by
      unfold F KakeyaCritical.Analysis.Fourier.Wave.wavePhase
      fun_prop
theorem memLp_halfWaveIntegral_spacetime_two {n : ℕ} (f : SchwartzMap (Space n) ℂ) :
    MemLp (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) 2
      (observationMeasure n) := by
  have hm : AEStronglyMeasurable
      (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) (observationMeasure n) :=
    (continuous_halfWaveIntegral f).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  have hsq : AEStronglyMeasurable
      (fun z : Space n × ℝ ↦ ‖halfWaveIntegral z.2 f z.1‖ ^ 2) (observationMeasure n) :=
    ((continuous_halfWaveIntegral f).norm.pow 2).aestronglyMeasurable
  apply (integrable_prod_iff' hsq).mpr
  constructor
  · exact Filter.Eventually.of_forall fun t ↦
      (memLp_two_iff_integrable_sq_norm
        ((continuous_halfWaveIntegral f).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable).mp
        (KakeyaCritical.Analysis.Fourier.Wave.memLp_halfWaveIntegral_two t f)
  · simp only [norm_pow, norm_norm, KakeyaCritical.Analysis.Fourier.Wave.halfWaveIntegral_energy]
    exact integrable_const _
theorem halfWaveIntegral_spacetime_energy {n : ℕ} (f : SchwartzMap (Space n) ℂ) :
    (∫ z : Space n × ℝ, ‖halfWaveIntegral z.2 f z.1‖ ^ 2 ∂observationMeasure n) =
      ∫ x, ‖f x‖ ^ 2 := by
  have hsq := (memLp_two_iff_integrable_sq_norm
    ((continuous_halfWaveIntegral f).aestronglyMeasurable :
      AEStronglyMeasurable (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1)
        (observationMeasure n))).mp (memLp_halfWaveIntegral_spacetime_two f)
  rw [observationMeasure, integral_prod_symm _ hsq]
  simp only [KakeyaCritical.Analysis.Fourier.Wave.halfWaveIntegral_energy, integral_const]
  norm_num [Measure.real, Real.volume_Icc]
theorem halfWaveIntegral_spacetime_eLpNorm_two {n : ℕ} (f : SchwartzMap (Space n) ℂ) :
    eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) 2 (observationMeasure n) =
      eLpNorm f 2 volume := by
  rw [(memLp_halfWaveIntegral_spacetime_two f).eLpNorm_eq_integral_rpow_norm
      (by norm_num) (by norm_num),
    (f.memLp 2 volume).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [halfWaveIntegral_spacetime_energy]
theorem localSmoothing_two {n : ℕ} (f : SchwartzMap (Space n) ℂ) :
    MemLp (besselPotential (smoothingOrder n 2) f) 2 volume ∧
    MemLp (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) 2 (observationMeasure n) ∧
    eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) 2 (observationMeasure n) ≤
      eLpNorm (besselPotential (smoothingOrder n 2) f) 2 volume := by
  simp only [smoothingOrder_two, besselPotential_zero]
  exact ⟨f.memLp 2 volume, memLp_halfWaveIntegral_spacetime_two f,
    (halfWaveIntegral_spacetime_eLpNorm_two f).le⟩
end KakeyaCritical.Analysis.Fourier.LocalSmoothing
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
open _root_.MeasureTheory FourierTransform Set
open scoped ENNReal
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.SquareFunction
def spatialPhase {n : ℕ} (x ξ : Space n) : ℂ :=
  Complex.exp ((2 * Real.pi * inner ℝ ξ x : ℝ) * Complex.I)
@[simp] theorem norm_spatialPhase {n : ℕ} (x ξ : Space n) : ‖spatialPhase x ξ‖ = 1 := by
  simp [spatialPhase, Complex.norm_exp]
theorem continuous_spatialPhase {n : ℕ} (x : Space n) : Continuous (spatialPhase x) := by
  unfold spatialPhase
  fun_prop
end KakeyaCritical.Analysis.Fourier.SquareFunction
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
open _root_.MeasureTheory FourierTransform
open scoped ENNReal ContDiff
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.BochnerRiesz
def annularProject {n : ℕ} (χ : Space n → ℂ) (h : ℝ) (f : SchwartzMap (Space n) ℂ) :
    SchwartzMap (Space n) ℂ :=
  SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ χ (h • ((2 * Real.pi) • ξ))) f
theorem annularProject_symbol_temperate {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {h : ℝ} (hh : 0 < h) :
    Function.HasTemperateGrowth (fun ξ ↦ χ (h • ((2 * Real.pi) • ξ))) := by
  have hs : HasCompactSupport (fun ξ ↦ χ ((h * (2 * Real.pi)) • ξ)) :=
    hc.comp_smul (mul_ne_zero hh.ne' (by positivity))
  have hd : ContDiff ℝ ∞ (fun ξ ↦ χ ((h * (2 * Real.pi)) • ξ)) :=
    hχ.comp (by fun_prop)
  simpa only [smul_smul] using hs.hasTemperateGrowth hd
theorem fourier_annularProject {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {h : ℝ} (hh : 0 < h)
    (f : SchwartzMap (Space n) ℂ) (ξ : Space n) :
    (𝓕 (annularProject χ h f) : SchwartzMap (Space n) ℂ) ξ =
      χ (h • ((2 * Real.pi) • ξ)) * (𝓕 f : SchwartzMap (Space n) ℂ) ξ := by
  rw [annularProject, SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (annularProject_symbol_temperate hχ hc hh)]
  rfl
theorem angularFourier_annularProject {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {h : ℝ} (hh : 0 < h)
    (f : SchwartzMap (Space n) ℂ) (ξ : Space n) :
    KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularFourier (annularProject χ h f) ξ = χ (h • ξ) * KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularFourier f ξ := by
  have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have he : (2 * Real.pi) • ((2 * Real.pi)⁻¹ • ξ) = ξ := by
    rw [smul_smul, mul_inv_cancel₀ hp, one_smul]
  conv_lhs => rw [← he]
  rw [KakeyaCritical.Analysis.Fourier.Wave.angularFourier_scaled]
  change (𝓕 (annularProject χ h f) : SchwartzMap (Space n) ℂ) ((2 * Real.pi)⁻¹ • ξ) = _
  rw [fourier_annularProject hχ hc hh f, he]
  congr 1
  rw [SchwartzMap.fourier_coe, ← KakeyaCritical.Analysis.Fourier.Wave.angularFourier_scaled, he]
theorem annularProject_eq_frequencyHalfWave {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {h : ℝ} (hh : 0 < h)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    annularProject χ h f x = KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave χ h 0 f x := by
  rw [annularProject, SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.fourierInv_coe]
  rw [KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave, KakeyaCritical.Analysis.Fourier.Wave.angularInverse_eq_fourierInv_scaled]
  apply Real.fourierInv_congr_ae
  exact Filter.Eventually.of_forall fun ξ ↦ by
    rw [SchwartzMap.smulLeftCLM_apply_apply (annularProject_symbol_temperate hχ hc hh)]
    simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
      KakeyaCritical.Analysis.Fourier.Wave.angularFourier_scaled, smul_eq_mul, SchwartzMap.fourier_coe]
theorem eLpNorm_annularProject_le {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {h : ℝ} (hh : 0 < h)
    (f : SchwartzMap (Space n) ℂ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤) :
    eLpNorm (annularProject χ h f) p volume ≤
      eLpNorm (KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse χ) 1 volume * eLpNorm f p volume := by
  have he : (annularProject χ h f : Space n → ℂ) = KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave χ h 0 f :=
    funext (annularProject_eq_frequencyHalfWave hχ hc hh f)
  rw [he]
  exact eLpNorm_frequencyHalfWave_zero_le hχ.continuous hc hh f.integrable hp hptop
theorem integrable_angularInverse_cutoff {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) : Integrable (KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse χ) := by
  have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  let g : SchwartzMap (Space n) ℂ := schwartzDilate (2 * Real.pi) hp (hc.toSchwartzMap hχ)
  have he : KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse χ = (𝓕⁻ g : SchwartzMap (Space n) ℂ) := by
    funext x
    rw [KakeyaCritical.Analysis.Fourier.Wave.angularInverse_eq_fourierInv_scaled, SchwartzMap.fourierInv_coe]
    rfl
  rw [he]
  exact (𝓕⁻ g : SchwartzMap (Space n) ℂ).integrable
theorem annularProject_uniform_bound {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ A : ℝ, 0 < A ∧ ∀ h : ℝ, 0 < h → ∀ f : SchwartzMap (Space n) ℂ,
      ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ →
      eLpNorm (annularProject χ h f) p volume ≤ ENNReal.ofReal A * eLpNorm f p volume := by
  let D := eLpNorm (KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse χ) 1 volume
  have hD : D ≠ ⊤ := (memLp_one_iff_integrable.mpr (integrable_angularInverse_cutoff hχ hc)).eLpNorm_ne_top
  have hd : D ≤ ENNReal.ofReal (D.toReal + 1) := by
    calc
      D = ENNReal.ofReal D.toReal := (ENNReal.ofReal_toReal hD).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨D.toReal + 1, by positivity, ?_⟩
  intro h hh f p hp hptop
  exact (eLpNorm_annularProject_le hχ hc hh f hp hptop).trans (mul_le_mul' hd le_rfl)
end KakeyaCritical.Analysis.Fourier.BochnerRiesz
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
open Set Metric Filter _root_.MeasureTheory
open scoped ContDiff Topology
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.LocalSmoothing
def smoothingLowBump (n : ℕ) : ContDiffBump (0 : Space n) where
  rIn := 8
  rOut := 16
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num
def smoothingLowCutoff {n : ℕ} (ξ : Space n) : ℂ := smoothingLowBump n ξ
def smoothingAnnularCutoff {n : ℕ} (ξ : Space n) : ℂ :=
  smoothingLowCutoff ((1 / 2 : ℝ) • ξ) - smoothingLowCutoff ξ
def smoothingDyadicScale (j : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ j
theorem smoothingDyadicScale_pos (j : ℕ) : 0 < smoothingDyadicScale j := by
  unfold smoothingDyadicScale
  positivity
theorem smoothingDyadicScale_le_one (j : ℕ) : smoothingDyadicScale j ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)
theorem smoothingDyadicScale_succ (j : ℕ) :
    smoothingDyadicScale (j + 1) = (1 / 2 : ℝ) * smoothingDyadicScale j := by
  simp only [smoothingDyadicScale, pow_succ]
  ring
theorem contDiff_smoothingLowCutoff (n : ℕ) :
    ContDiff ℝ ∞ (@smoothingLowCutoff n) :=
  Complex.ofRealCLM.contDiff.comp (smoothingLowBump n).contDiff
theorem hasCompactSupport_smoothingLowCutoff (n : ℕ) :
    HasCompactSupport (@smoothingLowCutoff n) := by
  exact (smoothingLowBump n).hasCompactSupport.comp_left rfl
theorem smoothingLowCutoff_eq_one {n : ℕ} {ξ : Space n} (hξ : ‖ξ‖ ≤ 1) :
    smoothingLowCutoff ξ = 1 := by
  have hξ' : ‖ξ‖ ≤ 8 := hξ.trans (by norm_num)
  have h := (smoothingLowBump n).one_of_mem_closedBall (by
    simpa only [mem_closedBall, dist_zero_right, smoothingLowBump] using hξ')
  simp only [smoothingLowCutoff, h, Complex.ofReal_one]
theorem norm_smoothingLowCutoff_le_one {n : ℕ} (ξ : Space n) :
    ‖smoothingLowCutoff ξ‖ ≤ 1 := by
  simpa only [smoothingLowCutoff, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (smoothingLowBump n).nonneg] using
    (smoothingLowBump n).le_one (x := ξ)
theorem contDiff_smoothingAnnularCutoff (n : ℕ) :
    ContDiff ℝ ∞ (@smoothingAnnularCutoff n) := by
  have hd : ContDiff ℝ ∞ (fun ξ : Space n ↦ (1 / 2 : ℝ) • ξ) :=
    contDiff_id.const_smul _
  exact ((contDiff_smoothingLowCutoff n).comp hd).sub (contDiff_smoothingLowCutoff n)
theorem hasCompactSupport_smoothingAnnularCutoff (n : ℕ) :
    HasCompactSupport (@smoothingAnnularCutoff n) :=
  ((hasCompactSupport_smoothingLowCutoff n).comp_smul (by norm_num : (1 / 2 : ℝ) ≠ 0)).sub
    (hasCompactSupport_smoothingLowCutoff n)
theorem smoothingAnnularCutoff_eq_zero {n : ℕ} {ξ : Space n} (hξ : ‖ξ‖ ≤ 1) :
    smoothingAnnularCutoff ξ = 0 := by
  have hh : ‖(1 / 2 : ℝ) • ξ‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [norm_nonneg ξ]
  simp only [smoothingAnnularCutoff, smoothingLowCutoff_eq_one hh,
    smoothingLowCutoff_eq_one hξ, sub_self]
theorem zero_notMem_tsupport_smoothingAnnularCutoff (n : ℕ) :
    (0 : Space n) ∉ tsupport smoothingAnnularCutoff := by
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [Metric.ball_mem_nhds (0 : Space n) (by norm_num : (0 : ℝ) < 1)] with ξ hξ
  exact smoothingAnnularCutoff_eq_zero (le_of_lt (by
    simpa only [mem_ball, dist_zero_right] using hξ))
theorem eventually_smoothingLowCutoff_dyadic_eq_one {n : ℕ} (ξ : Space n) :
    ∀ᶠ N : ℕ in atTop, smoothingLowCutoff (smoothingDyadicScale N • ξ) = 1 := by
  have hscale : Tendsto smoothingDyadicScale atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hz : Tendsto (fun N ↦ smoothingDyadicScale N • ξ) atTop (𝓝 (0 : Space n)) := by
    simpa only [zero_smul] using hscale.smul_const ξ
  filter_upwards [hz.eventually (Metric.ball_mem_nhds (0 : Space n)
    (by norm_num : (0 : ℝ) < 1))] with N hN
  exact smoothingLowCutoff_eq_one (le_of_lt (by
    simpa only [mem_ball, dist_zero_right] using hN))
end KakeyaCritical.Analysis.Fourier.LocalSmoothing
end
end
section
namespace KakeyaCritical.Analysis.Fourier.SquareFunction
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
end KakeyaCritical.Analysis.Fourier.SquareFunction
end
section
namespace KakeyaCritical.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Set
open scoped ENNReal
def IsLaminar {X : Type*} (s : Finset (Set X)) : Prop :=
  ∀ A ∈ s, ∀ B ∈ s, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B
theorem IsLaminar.mono {X : Type*} {s t : Finset (Set X)}
    (hs : IsLaminar s) (ht : t ⊆ s) : IsLaminar t :=
  fun A hA B hB => hs A (ht hA) B (ht hB)
end KakeyaCritical.Analysis.Fourier.SquareFunction
end
section
open KakeyaCritical.Analysis.Fourier.Wave
namespace KakeyaCritical.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Set
open scoped ENNReal Convolution
noncomputable def convolveKernel {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (K : Space n → H) (f : Space n → ℂ) (x : Space n) : H :=
  ∫ y, f y • K (x - y)
theorem integrable_convolveKernel_integrand {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {K : Space n → H} {f : Space n → ℂ} (hf : Integrable f)
    (hK : Continuous K) (hB : BddAbove (range fun x => ‖K x‖)) (x : Space n) :
    Integrable (fun y => f y • K (x - y)) := by
  have hb : BddAbove ((fun i => ‖K i‖) '' ((fun t => x - t) ⁻¹' univ)) := by
    simpa only [preimage_univ, image_univ] using hB
  exact hb.convolutionExistsAt (L := ContinuousLinearMap.lsmul ℂ ℂ) MeasurableSet.univ
    (subset_univ _) hf.integrableOn hK.aestronglyMeasurable
theorem norm_convolveKernel_le {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {K : Space n → H} {f : Space n → ℂ} (hf : Integrable f)
    (hK : Continuous K) {B : ℝ} (hB : ∀ x, ‖K x‖ ≤ B) (x : Space n) :
    ‖convolveKernel K f x‖ ≤ (∫ y, ‖f y‖) * B := by
  have hbi : BddAbove (range fun x => ‖K x‖) := ⟨B, by rintro _ ⟨y, rfl⟩; exact hB y⟩
  calc
    _ ≤ ∫ y, ‖f y • K (x - y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ‖f y‖ * B := by
      apply integral_mono (integrable_convolveKernel_integrand hf hK hbi x).norm (hf.norm.mul_const B)
      intro y
      dsimp only
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
    _ = _ := integral_mul_const _ _
end KakeyaCritical.Analysis.Fourier.SquareFunction
end
section
open KakeyaCritical.Analysis.Fourier.Wave
namespace KakeyaCritical.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory FourierTransform
theorem integrable_spatialPhase_smul {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (x : Space n)
    {a : Space n → E} (ha : Integrable a) :
    Integrable (fun ξ => spatialPhase x ξ • a ξ) := by
  have hmeas : AEStronglyMeasurable (fun ξ => spatialPhase x ξ • a ξ) volume :=
    (continuous_spatialPhase x).aestronglyMeasurable.smul ha.aestronglyMeasurable
  have hn (ξ : Space n) : ‖spatialPhase x ξ • a ξ‖ ≤ ‖a ξ‖ := by
    rw [norm_smul, norm_spatialPhase, one_mul]
  exact ha.mono hmeas (Filter.Eventually.of_forall hn)
theorem fourierInv_eq_spatialPhase_smul {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (a : Space n → E) (x : Space n) :
    𝓕⁻ a x = ∫ ξ, spatialPhase x ξ • a ξ := by
  rw [Real.fourierInv_eq']
  rfl
end KakeyaCritical.Analysis.Fourier.SquareFunction
end
section
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.BochnerRiesz
theorem eLpNorm_rpow_eq_lintegral {X E : Type*} [MeasurableSpace X]
    [TopologicalSpace E] [ContinuousENorm E] {μ : Measure X} {f : X → E}
    {p : ℝ} (hp : 0 < p) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal p) μ ^ p = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  rw [integrableMoment (by positivity) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul]
  have h : (1 / p) * p = 1 := by field_simp
  rw [h, ENNReal.rpow_one]
end KakeyaCritical.Analysis.Fourier.BochnerRiesz
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
namespace KakeyaCritical.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory
open scoped ENNReal
theorem convolveKernel_commuted {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (K : Space n → H) (f : Space n → ℂ) (x : Space n) :
    convolveKernel K f x = ∫ y, f (x - y) • K y := by
  unfold convolveKernel
  simpa only [sub_sub_cancel] using
    (integral_sub_left_eq_self (fun y => f y • K (x - y)) volume x).symm
theorem eLpNorm_convolveKernel_le {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {K : Space n → H} {f : Space n → ℂ} (hK : Continuous K)
    (hf : Measurable f) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) :
    eLpNorm (convolveKernel K f) p volume ≤
      eLpNorm K 1 volume * eLpNorm f p volume := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hpr : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_le_toReal ENNReal.one_ne_top hpt).mpr hp
  have hpr0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hpr
  have hconv : AEStronglyMeasurable (convolveKernel K f) volume :=
    (hf.aestronglyMeasurable.convolution_integrand (ContinuousLinearMap.lsmul ℂ ℂ)
      hK.aestronglyMeasurable).integral_prod_right'
  have he : (∫⁻ x, ‖convolveKernel K f x‖ₑ ^ p.toReal) ≤
      (∫⁻ y, ‖K y‖ₑ) ^ p.toReal * ∫⁻ x, ‖f x‖ₑ ^ p.toReal := by
    apply le_trans ?_ (KakeyaCritical.Analysis.Fourier.WavePackets.lintegral_convolution_rpow_le
      hK.enorm.measurable hf.enorm hpr)
    apply lintegral_mono
    intro x
    apply ENNReal.rpow_le_rpow ?_ hpr0.le
    rw [convolveKernel_commuted]
    simpa only [enorm_smul, mul_comm] using
      enorm_integral_le_lintegral_enorm (fun y => f (x - y) • K y)
  rw [integrableMoment hp0 hpt hconv,
    absoluteMoment hK.aestronglyMeasurable,
    integrableMoment hp0 hpt hf.aestronglyMeasurable]
  have hb := ENNReal.rpow_le_rpow he (show 0 ≤ 1 / p.toReal by positivity)
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (show 0 ≤ 1 / p.toReal by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hpr0.ne', ENNReal.rpow_one] using hb
end KakeyaCritical.Analysis.Fourier.SquareFunction
end
section
open KakeyaCritical.Analysis.Fourier.Wave
namespace KakeyaCritical.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Set
open scoped ENNReal NNReal
theorem exists_schwartz_eLpNorm_sub_le {n : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) {f : Space n → ℂ} (hf : MemLp f p volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : SchwartzMap (Space n) ℂ,
      eLpNorm (f - (g : Space n → ℂ)) p volume ≤ ENNReal.ofReal ε := by
  obtain ⟨g, hc, hd, hbound⟩ := MemLp.exist_eLpNorm_sub_le hpt hp hf hε
  exact ⟨hc.toSchwartzMap hd, hbound⟩
theorem exists_pos_mul_ofReal_le {C : ℝ≥0∞} (hC : C ≠ ⊤)
    {ε : ℝ≥0} (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ C * ENNReal.ofReal η ≤ ε := by
  have he : 0 < (ε : ℝ) := hε
  refine ⟨(ε : ℝ) / (C.toReal + 1), by positivity, ?_⟩
  have hb : C.toReal * ((ε : ℝ) / (C.toReal + 1)) ≤ ε := by
    calc
      _ ≤ (C.toReal + 1) * ((ε : ℝ) / (C.toReal + 1)) := by
        gcongr
        linarith
      _ = ε := mul_div_cancel₀ _ (by positivity)
  rw [← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  simpa only [ENNReal.ofReal_coe_nnreal, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    using ENNReal.ofReal_le_ofReal hb
end KakeyaCritical.Analysis.Fourier.SquareFunction
end
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.Restriction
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
end KakeyaCritical.Analysis.Fourier.Restriction
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Filter FourierTransform
open scoped ENNReal BigOperators Topology RealInnerProductSpace
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.Restriction
theorem angularFourier_eq_scaled {n : ℕ} (f : Space n → ℂ) (ξ : Space n) :
    KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularFourier f ξ = 𝓕 f ((2 * Real.pi)⁻¹ • ξ) := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  simpa only [smul_smul, mul_inv_cancel₀ hπ, one_smul] using
    KakeyaCritical.Analysis.Fourier.Wave.angularFourier_scaled f ((2 * Real.pi)⁻¹ • ξ)
end KakeyaCritical.Analysis.Fourier.Restriction
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ContDiff
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.BochnerRiesz
theorem exists_annular_cutoff {n : ℕ} {a b c d : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    ∃ χ : Space n → ℂ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (0 : Space n) ∉ tsupport χ ∧
      (∀ ξ, b ≤ ‖ξ‖ → ‖ξ‖ ≤ c → χ ξ = 1) ∧
      (∀ ξ, χ ξ ≠ 0 → a < ‖ξ‖ ∧ ‖ξ‖ < d) := by
  let inner : ContDiffBump (0 : Space n) := ⟨a, b, ha, hab⟩
  let outer : ContDiffBump (0 : Space n) := ⟨c, d, lt_of_lt_of_le (ha.trans hab) hbc, hcd⟩
  let χ : Space n → ℂ := fun ξ ↦ ((1 - inner ξ) * outer ξ : ℝ)
  have hsm : ContDiff ℝ ∞ χ := by
    exact Complex.ofRealCLM.contDiff.comp ((contDiff_const.sub inner.contDiff).mul outer.contDiff)
  have hband (ξ : Space n) (hξ : χ ξ ≠ 0) : a < ‖ξ‖ ∧ ‖ξ‖ < d := by
    constructor
    · by_contra! hsmall
      have hi : inner ξ = 1 := inner.one_of_mem_closedBall (by
        simpa only [mem_closedBall, dist_zero_right] using hsmall)
      exact hξ (by simp [χ, hi])
    · have ho : outer ξ ≠ 0 := by
        intro hz
        exact hξ (by simp [χ, hz])
      have hm : ξ ∈ Function.support outer := ho
      rw [outer.support_eq] at hm
      simpa only [mem_ball, dist_zero_right] using hm
  have hs : tsupport χ ⊆ closedBall (0 : Space n) d := by
    apply closure_minimal _ isClosed_closedBall
    intro ξ hξ
    exact mem_closedBall.mpr (by simpa only [dist_zero_right] using (hband ξ hξ).2.le)
  have hlow : tsupport χ ⊆ {ξ : Space n | a ≤ ‖ξ‖} := by
    apply closure_minimal _ (isClosed_le continuous_const continuous_norm)
    intro ξ hξ
    exact (hband ξ hξ).1.le
  have hc : HasCompactSupport χ :=
    (isCompact_closedBall (0 : Space n) d).of_isClosed_subset isClosed_closure hs
  refine ⟨χ, hsm, hc, ?_, ?_, hband⟩
  · intro hz
    have h := hlow hz
    simp only [Set.mem_ofPred_eq, norm_zero, not_le.mpr ha] at h
  · intro ξ hb' hc'
    have hi : inner ξ = 0 := inner.zero_of_le_dist (by
      simpa only [dist_zero_right] using hb')
    have ho : outer ξ = 1 := outer.one_of_mem_closedBall (by
      simpa only [mem_closedBall, dist_zero_right] using hc')
    simp [χ, hi, ho]
end KakeyaCritical.Analysis.Fourier.BochnerRiesz
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
open _root_.MeasureTheory FourierTransform
open scoped ENNReal
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.BochnerRiesz
theorem fourierInv_finset_sum {n : ℕ} {I : Type*} (s : Finset I) (a : I → Space n → ℂ)
    (ha : ∀ i ∈ s, Integrable (a i)) :
    𝓕⁻ (fun ξ ↦ ∑ i ∈ s, a i ξ) = fun x ↦ ∑ i ∈ s, 𝓕⁻ (a i) x := by
  funext x
  simp only [KakeyaCritical.Analysis.Fourier.SquareFunction.fourierInv_eq_spatialPhase_smul, Finset.smul_sum]
  exact integral_finsetSum s (fun i hi ↦ KakeyaCritical.Analysis.Fourier.SquareFunction.integrable_spatialPhase_smul x (ha i hi))
end KakeyaCritical.Analysis.Fourier.BochnerRiesz
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
open _root_.MeasureTheory Set FourierTransform
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.Restriction
theorem integrable_angularFourier_schwartz {n : ℕ} (u : SchwartzMap (Space n) ℂ) :
    Integrable (KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularFourier u) := by
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hFu : Integrable (⇑(𝓕 u : SchwartzMap (Space n) ℂ)) volume := (𝓕 u).integrable
  have H := hFu.comp_smul (inv_ne_zero hπ)
  have he : KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularFourier u = fun ξ ↦ (𝓕 u : SchwartzMap (Space n) ℂ) ((2 * Real.pi)⁻¹ • ξ) := by
    funext ξ
    exact angularFourier_eq_scaled u ξ
  rwa [he]
end KakeyaCritical.Analysis.Fourier.Restriction
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
open _root_.MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.LocalSmoothing
theorem integrable_angularKernel_mul {n : ℕ} {g : Space n → ℂ}
    (hg : Integrable g) (x : Space n) :
    Integrable (fun ξ ↦ Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * g ξ) := by
  apply hg.norm.mono'
  · exact (by fun_prop : Continuous (fun ξ : Space n ↦
      Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)))).aestronglyMeasurable.mul
      hg.aestronglyMeasurable
  · filter_upwards [] with ξ
    simp [Complex.norm_exp]
theorem angularInverse_sub_of_integrable {n : ℕ} {g k : Space n → ℂ}
    (hg : Integrable g) (hk : Integrable k) (x : Space n) :
    angularInverse (fun ξ ↦ g ξ - k ξ) x = angularInverse g x - angularInverse k x := by
  simp only [angularInverse, mul_sub,
    integral_sub (integrable_angularKernel_mul hg x) (integrable_angularKernel_mul hk x), smul_sub]
theorem integrable_wave_cutoff_symbol {n : ℕ} {χ : Space n → ℂ}
    (hχ : Continuous χ) {C : ℝ} (hC : ∀ ξ, ‖χ ξ‖ ≤ C)
    (h t : ℝ) (f : SchwartzMap (Space n) ℂ) :
    Integrable (fun ξ ↦ Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) *
      χ (h • ξ) * angularFourier f ξ) := by
  have hF := KakeyaCritical.Analysis.Fourier.Restriction.integrable_angularFourier_schwartz f
  apply (hF.norm.const_mul C).mono'
  · exact (by fun_prop : Continuous (fun ξ : Space n ↦
      Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) * χ (h • ξ))).aestronglyMeasurable.mul
      hF.aestronglyMeasurable
  · filter_upwards [] with ξ
    simpa only [norm_mul, Complex.norm_exp, Complex.neg_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      zero_mul, sub_zero, neg_zero, Real.exp_zero, one_mul] using
      mul_le_mul_of_nonneg_right (hC (h • ξ)) (norm_nonneg (angularFourier f ξ))
theorem halfWaveIntegral_projected {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {h : ℝ} (hh : 0 < h)
    (f : SchwartzMap (Space n) ℂ) (t : ℝ) (x : Space n) :
    halfWaveIntegral t (KakeyaCritical.Analysis.Fourier.BochnerRiesz.annularProject χ h f) x =
      frequencyHalfWave χ h t f x := by
  simp only [halfWaveIntegral, frequencyHalfWave,
    KakeyaCritical.Analysis.Fourier.BochnerRiesz.angularFourier_annularProject hχ hc hh f, mul_assoc]
theorem continuous_frequencyHalfWave_schwartz {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {h : ℝ} (hh : 0 < h)
    (f : SchwartzMap (Space n) ℂ) :
    Continuous (fun z : Space n × ℝ ↦ frequencyHalfWave χ h z.2 f z.1) := by
  simpa only [halfWaveIntegral_projected hχ hc hh f] using
    continuous_halfWaveIntegral (KakeyaCritical.Analysis.Fourier.BochnerRiesz.annularProject χ h f)
theorem smoothing_annular_wave_eq_sub {n : ℕ} (j : ℕ) (t : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    frequencyHalfWave smoothingAnnularCutoff (smoothingDyadicScale j) t f x =
      frequencyHalfWave smoothingLowCutoff (smoothingDyadicScale (j + 1)) t f x -
      frequencyHalfWave smoothingLowCutoff (smoothingDyadicScale j) t f x := by
  have hI (h : ℝ) := integrable_wave_cutoff_symbol (contDiff_smoothingLowCutoff n).continuous
    norm_smoothingLowCutoff_le_one h t f
  unfold frequencyHalfWave
  rw [← angularInverse_sub_of_integrable (hI _) (hI _) x]
  congr 1
  funext ξ
  simp only [smoothingAnnularCutoff, smoothingDyadicScale_succ, smul_smul]
  ring
theorem smoothing_wave_dyadic_partition {n : ℕ} (N : ℕ) (t : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    frequencyHalfWave smoothingLowCutoff 1 t f x +
      ∑ j ∈ Finset.range N,
        frequencyHalfWave smoothingAnnularCutoff (smoothingDyadicScale j) t f x =
      frequencyHalfWave smoothingLowCutoff (smoothingDyadicScale N) t f x := by
  induction N with
  | zero => simp [smoothingDyadicScale]
  | succ N hN =>
    rw [Finset.sum_range_succ, ← add_assoc, hN, smoothing_annular_wave_eq_sub]
    ring
theorem tendsto_smoothing_low_wave {n : ℕ} (t : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    Tendsto (fun N : ℕ ↦
      frequencyHalfWave smoothingLowCutoff (smoothingDyadicScale N) t f x)
      atTop (𝓝 (halfWaveIntegral t f x)) := by
  unfold frequencyHalfWave halfWaveIntegral angularInverse
  apply Tendsto.const_smul
  apply tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖angularFourier f ξ‖)
  · intro N
    exact (integrable_angularKernel_mul
      (integrable_wave_cutoff_symbol (contDiff_smoothingLowCutoff n).continuous
        norm_smoothingLowCutoff_le_one _ t f) x).aestronglyMeasurable
  · exact (KakeyaCritical.Analysis.Fourier.Restriction.integrable_angularFourier_schwartz f).norm
  · intro N
    filter_upwards [] with ξ
    have H := mul_le_mul_of_nonneg_right
      (norm_smoothingLowCutoff_le_one (smoothingDyadicScale N • ξ))
      (norm_nonneg (angularFourier f ξ))
    simpa [norm_mul, Complex.norm_exp] using H
  · filter_upwards [] with ξ
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_smoothingLowCutoff_dyadic_eq_one ξ] with N hN
    simp only [hN, mul_one]
theorem tendsto_smoothing_wave_dyadic_partition {n : ℕ} (t : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    Tendsto (fun N : ℕ ↦ frequencyHalfWave smoothingLowCutoff 1 t f x +
      ∑ j ∈ Finset.range N,
        frequencyHalfWave smoothingAnnularCutoff (smoothingDyadicScale j) t f x)
      atTop (𝓝 (halfWaveIntegral t f x)) := by
  simpa only [smoothing_wave_dyadic_partition] using tendsto_smoothing_low_wave t f x
theorem eLpNorm_le_base_add_tsum_of_tendsto {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {u₀ v : X → E} {u : ℕ → X → E}
    (h₀ : AEStronglyMeasurable u₀ μ) (hu : ∀ j, AEStronglyMeasurable (u j) μ)
    (hv : AEStronglyMeasurable v μ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hlim : ∀ x, Tendsto (fun N ↦ u₀ x + ∑ j ∈ Finset.range N, u j x)
      atTop (𝓝 (v x))) :
    eLpNorm v p μ ≤ eLpNorm u₀ p μ + ∑' j, eLpNorm (u j) p μ := by
  apply Lp.eLpNorm_le_of_ae_tendsto
    (f := fun N x ↦ u₀ x + ∑ j ∈ Finset.range N, u j x)
    (Eventually.of_forall fun N ↦ ?_)
    (fun N ↦ h₀.add (Finset.aestronglyMeasurable_fun_sum _ (fun j _ ↦ hu j)))
    (Eventually.of_forall hlim)
  have he : (fun x ↦ u₀ x + ∑ j ∈ Finset.range N, u j x) =
      u₀ + ∑ j ∈ Finset.range N, u j := by
    funext x
    simp only [Pi.add_apply, Finset.sum_apply]
  rw [he]
  calc
    eLpNorm (u₀ + ∑ j ∈ Finset.range N, u j) p μ ≤
        eLpNorm u₀ p μ + eLpNorm (∑ j ∈ Finset.range N, u j) p μ :=
      eLpNorm_add_le (μ := μ) (p := p) (f := u₀)
        (g := ∑ j ∈ Finset.range N, u j) h₀ (Finset.aestronglyMeasurable_sum _ (fun j _ => hu j)) hp
    _ ≤ eLpNorm u₀ p μ + ∑ j ∈ Finset.range N, eLpNorm (u j) p μ :=
      add_le_add le_rfl (eLpNorm_sum_le (μ := μ) (p := p) (f := u)
        (s := Finset.range N) (fun j _ => hu j) hp)
    _ ≤ eLpNorm u₀ p μ + ∑' j, eLpNorm (u j) p μ :=
      add_le_add le_rfl (ENNReal.sum_le_tsum (s := Finset.range N)
        (f := fun j ↦ eLpNorm (u j) p μ))
theorem aestronglyMeasurable_smoothing_low {n : ℕ}
    (f : SchwartzMap (Space n) ℂ) {h : ℝ} (hh : 0 < h) :
    AEStronglyMeasurable (fun z : Space n × ℝ ↦
      frequencyHalfWave smoothingLowCutoff h z.2 f z.1) (observationMeasure n) :=
  (continuous_frequencyHalfWave_schwartz (n := n) (χ := @smoothingLowCutoff n)
    (h := h) (contDiff_smoothingLowCutoff n) (hasCompactSupport_smoothingLowCutoff n)
    hh f).aestronglyMeasurable
theorem aestronglyMeasurable_smoothing_annular {n : ℕ}
    (f : SchwartzMap (Space n) ℂ) (j : ℕ) :
    AEStronglyMeasurable (fun z : Space n × ℝ ↦
      frequencyHalfWave smoothingAnnularCutoff (smoothingDyadicScale j) z.2 f z.1)
      (observationMeasure n) :=
  (continuous_frequencyHalfWave_schwartz (n := n) (χ := @smoothingAnnularCutoff n)
    (h := smoothingDyadicScale j) (contDiff_smoothingAnnularCutoff n)
    (hasCompactSupport_smoothingAnnularCutoff n) (smoothingDyadicScale_pos j) f).aestronglyMeasurable
theorem eLpNorm_halfWave_le_dyadic {n : ℕ} (f : SchwartzMap (Space n) ℂ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) p (observationMeasure n) ≤
      eLpNorm (fun z : Space n × ℝ ↦ frequencyHalfWave smoothingLowCutoff 1 z.2 f z.1)
        p (observationMeasure n) +
      ∑' j, eLpNorm (fun z : Space n × ℝ ↦
        frequencyHalfWave smoothingAnnularCutoff (smoothingDyadicScale j) z.2 f z.1)
        p (observationMeasure n) := by
  exact eLpNorm_le_base_add_tsum_of_tendsto
    (aestronglyMeasurable_smoothing_low f (by norm_num))
    (aestronglyMeasurable_smoothing_annular f)
    (continuous_halfWaveIntegral f).aestronglyMeasurable hp
    (fun z ↦ tendsto_smoothing_wave_dyadic_partition z.2 f z.1)
end KakeyaCritical.Analysis.Fourier.LocalSmoothing
end
end
section
open Filter
open scoped Topology
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.LocalSmoothing
def smoothingDyadicLog (j : ℕ) : ℝ := 1 + Real.log (1 / smoothingDyadicScale j)
theorem smoothingDyadicLog_eq (j : ℕ) :
    smoothingDyadicLog j = 1 + (j : ℝ) * Real.log 2 := by
  simp [smoothingDyadicLog, smoothingDyadicScale, Real.log_pow]
theorem smoothingDyadicLog_pos (j : ℕ) : 0 < smoothingDyadicLog j := by
  rw [smoothingDyadicLog_eq]
  positivity
theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h ⊢
  exact h
theorem smoothingDyadicLog_le (j : ℕ) : smoothingDyadicLog j ≤ (j : ℝ) + 1 := by
  rw [smoothingDyadicLog_eq]
  nlinarith [log_two_le_one, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
theorem smoothingDyadicScale_rpow (j : ℕ) (ε : ℝ) :
    smoothingDyadicScale j ^ ε = ((2 : ℝ)⁻¹ ^ ε) ^ j := by
  rw [smoothingDyadicScale, ← Real.rpow_natCast_mul (by norm_num)]
  rw [mul_comm (j : ℝ) ε, Real.rpow_mul_natCast (by norm_num)]
theorem summable_shifted_pow_mul_geometric (A : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    Summable (fun j : ℕ ↦ ((j : ℝ) + 1) ^ A * r ^ j) := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one A
    (show ‖r‖ < 1 by rwa [Real.norm_eq_abs, abs_of_pos hr])
  have ht := ((summable_nat_add_iff 1).mpr hs).mul_left r⁻¹
  convert (preTransparency := .instances) ht using 1
  funext j
  simp only [Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp
theorem summable_smoothing_sobolev_weights (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Summable (fun j : ℕ ↦ smoothingDyadicScale j ^ ε * smoothingDyadicLog j ^ A) := by
  let r : ℝ := (2 : ℝ)⁻¹ ^ ε
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hε
  have hs := summable_shifted_pow_mul_geometric A hr hr1
  apply Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (Real.rpow_nonneg (smoothingDyadicScale_pos j).le ε)
      (pow_nonneg (smoothingDyadicLog_pos j).le A)) (fun j ↦ ?_) hs
  rw [smoothingDyadicScale_rpow]
  change r ^ j * smoothingDyadicLog j ^ A ≤ ((j : ℝ) + 1) ^ A * r ^ j
  rw [mul_comm (r ^ j)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (smoothingDyadicLog_pos j).le (smoothingDyadicLog_le j) A)
    (pow_nonneg hr.le j)
end KakeyaCritical.Analysis.Fourier.LocalSmoothing
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.LocalSmoothing
theorem smoothing_bound_of_dyadic_bounds {n : ℕ} (f : SchwartzMap (Space n) ℂ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {g : Space n → ℂ} (hg : MemLp g p volume)
    {w : ℕ → ℝ} (hw₀ : ∀ j, 0 ≤ w j) (hw : Summable w)
    {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hlow : eLpNorm (fun z : Space n × ℝ ↦
        frequencyHalfWave smoothingLowCutoff 1 z.2 f z.1) p (observationMeasure n) ≤
      ENNReal.ofReal C₀ * eLpNorm g p volume)
    (hann : ∀ j, eLpNorm (fun z : Space n × ℝ ↦
        frequencyHalfWave smoothingAnnularCutoff (smoothingDyadicScale j) z.2 f z.1)
        p (observationMeasure n) ≤
      ENNReal.ofReal (C₁ * w j) * eLpNorm g p volume) :
    MemLp (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) p (observationMeasure n) ∧
    eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) p (observationMeasure n) ≤
      ENNReal.ofReal (C₀ + C₁ * ∑' j, w j) * eLpNorm g p volume := by
  have hsum : (∑' j, ENNReal.ofReal (C₁ * w j) * eLpNorm g p volume) =
      ENNReal.ofReal (C₁ * ∑' j, w j) * eLpNorm g p volume := by
    simp_rw [ENNReal.ofReal_mul hC₁]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left,
      ← ENNReal.ofReal_tsum_of_nonneg hw₀ hw, ← ENNReal.ofReal_mul hC₁]
  have hb : eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1)
      p (observationMeasure n) ≤
      ENNReal.ofReal (C₀ + C₁ * ∑' j, w j) * eLpNorm g p volume := by
    calc
      _ ≤ eLpNorm (fun z : Space n × ℝ ↦
          frequencyHalfWave smoothingLowCutoff 1 z.2 f z.1) p (observationMeasure n) +
          ∑' j, eLpNorm (fun z : Space n × ℝ ↦
            frequencyHalfWave smoothingAnnularCutoff (smoothingDyadicScale j) z.2 f z.1)
            p (observationMeasure n) := eLpNorm_halfWave_le_dyadic f hp
      _ ≤ ENNReal.ofReal C₀ * eLpNorm g p volume +
          ∑' j, ENNReal.ofReal (C₁ * w j) * eLpNorm g p volume :=
        add_le_add hlow (ENNReal.tsum_le_tsum hann)
      _ = _ := by
        rw [hsum, ← add_mul, ← ENNReal.ofReal_add hC₀ (mul_nonneg hC₁ (tsum_nonneg hw₀))]
  refine ⟨?_, hb⟩
  exact ⟨(continuous_halfWaveIntegral f).aestronglyMeasurable, lt_of_le_of_lt hb (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top)⟩
end KakeyaCritical.Analysis.Fourier.LocalSmoothing
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
open Set Metric
open scoped ContDiff
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.LocalSmoothing
theorem smoothingLowCutoff_eq_one_of_norm_le_eight {n : ℕ} {ξ : Space n}
    (hξ : ‖ξ‖ ≤ 8) : smoothingLowCutoff ξ = 1 := by
  have h := (smoothingLowBump n).one_of_mem_closedBall (by
    simpa only [mem_closedBall, dist_zero_right, smoothingLowBump] using hξ)
  simp only [smoothingLowCutoff, h, Complex.ofReal_one]
theorem smoothingLowCutoff_eq_zero_of_sixteen_le_norm {n : ℕ} {ξ : Space n}
    (hξ : 16 ≤ ‖ξ‖) : smoothingLowCutoff ξ = 0 := by
  have h := (smoothingLowBump n).zero_of_le_dist (by
    simpa only [dist_zero_right, smoothingLowBump] using hξ)
  simp only [smoothingLowCutoff, h, Complex.ofReal_zero]
theorem smoothingAnnularCutoff_eq_zero_of_norm_le_eight {n : ℕ} {ξ : Space n}
    (hξ : ‖ξ‖ ≤ 8) : smoothingAnnularCutoff ξ = 0 := by
  have hh : ‖(1 / 2 : ℝ) • ξ‖ ≤ 8 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [norm_nonneg ξ]
  simp only [smoothingAnnularCutoff, smoothingLowCutoff_eq_one_of_norm_le_eight hh,
    smoothingLowCutoff_eq_one_of_norm_le_eight hξ, sub_self]
theorem smoothingAnnularCutoff_eq_zero_of_thirtyTwo_le_norm {n : ℕ} {ξ : Space n}
    (hξ : 32 ≤ ‖ξ‖) : smoothingAnnularCutoff ξ = 0 := by
  have hh : 16 ≤ ‖(1 / 2 : ℝ) • ξ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  simp only [smoothingAnnularCutoff, smoothingLowCutoff_eq_zero_of_sixteen_le_norm hh,
    smoothingLowCutoff_eq_zero_of_sixteen_le_norm (by linarith : 16 ≤ ‖ξ‖), sub_self]
theorem tsupport_smoothingAnnularCutoff_subset (n : ℕ) :
    tsupport (@smoothingAnnularCutoff n) ⊆ {ξ : Space n | 8 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 32} := by
  apply closure_minimal _
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
  intro ξ hξ
  change 8 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 32
  constructor
  · by_contra! hsmall
    exact hξ (smoothingAnnularCutoff_eq_zero_of_norm_le_eight hsmall.le)
  · by_contra! hlarge
    exact hξ (smoothingAnnularCutoff_eq_zero_of_thirtyTwo_le_norm hlarge.le)
theorem exists_smoothing_enlarged_cutoff (n : ℕ) :
    ∃ χ : Space n → ℂ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (0 : Space n) ∉ tsupport χ ∧
      (∀ ξ, smoothingAnnularCutoff ξ ≠ 0 → χ ξ = 1) ∧
      (∀ ξ, ‖ξ‖ ≤ 4 → χ ξ = 0) := by
  obtain ⟨χ, hχ, hc, hz, hone, hband⟩ := KakeyaCritical.Analysis.Fourier.BochnerRiesz.exists_annular_cutoff
    (n := n) (a := 4) (b := 8) (c := 32) (d := 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨χ, hχ, hc, hz, ?_, ?_⟩
  · intro ξ hξ
    have h := tsupport_smoothingAnnularCutoff_subset n (subset_closure hξ)
    exact hone ξ h.1 h.2
  · intro ξ hξ
    by_contra hn
    exact (not_lt_of_ge hξ) (hband ξ hn).1
end KakeyaCritical.Analysis.Fourier.LocalSmoothing
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
noncomputable section
open _root_.MeasureTheory FourierTransform
open scoped ContDiff ENNReal
namespace KakeyaCritical.Analysis.Fourier.BesselPotential
def angularSchwartzMultiplier {n : ℕ} (m : Space n → ℝ)
    (f : SchwartzMap (Space n) ℂ) : SchwartzMap (Space n) ℂ :=
  SchwartzMap.fourierMultiplierCLM ℂ (fun ξ => m ((2*Real.pi) • ξ)) f
theorem angularSchwartzMultiplier_temperate {n : ℕ} {m : Space n → ℝ}
    (hm : m.HasTemperateGrowth) :
    (fun ξ => m ((2*Real.pi) • ξ)).HasTemperateGrowth :=
  hm.comp (by fun_prop)
theorem angularSchwartzMultiplier_eq_integral {n : ℕ} {m : Space n → ℝ}
    (hm : m.HasTemperateGrowth) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    angularSchwartzMultiplier m f x =
      KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => m ξ • KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularFourier f ξ) x := by
  rw [angularSchwartzMultiplier,SchwartzMap.fourierMultiplierCLM_apply,
    SchwartzMap.fourierInv_coe,KakeyaCritical.Analysis.Fourier.Wave.angularInverse_eq_fourierInv_scaled]
  apply Real.fourierInv_congr_ae
  exact Filter.Eventually.of_forall fun ξ => by
    rw [SchwartzMap.smulLeftCLM_apply_apply (angularSchwartzMultiplier_temperate hm)]
    dsimp only
    rw [KakeyaCritical.Analysis.Fourier.Wave.angularFourier_scaled,SchwartzMap.fourier_coe]
theorem angularFourier_angularSchwartzMultiplier {n : ℕ} {m : Space n → ℝ}
    (hm : m.HasTemperateGrowth) (f : SchwartzMap (Space n) ℂ) (ξ : Space n) :
    KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularFourier (angularSchwartzMultiplier m f) ξ = m ξ • KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularFourier f ξ := by
  have hp : (2*Real.pi : ℝ) ≠ 0 := by positivity
  have he : (2*Real.pi) • ((2*Real.pi)⁻¹ • ξ) = ξ := by
    rw [smul_smul,mul_inv_cancel₀ hp,one_smul]
  conv_lhs => rw [← he]
  rw [KakeyaCritical.Analysis.Fourier.Wave.angularFourier_scaled]
  change (𝓕 (angularSchwartzMultiplier m f) : SchwartzMap (Space n) ℂ)
    ((2*Real.pi)⁻¹ • ξ) = _
  rw [angularSchwartzMultiplier,SchwartzMap.fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (angularSchwartzMultiplier_temperate hm),he]
  congr 1
  rw [SchwartzMap.fourier_coe,← KakeyaCritical.Analysis.Fourier.Wave.angularFourier_scaled,he]
def besselPotentialSchwartz {n : ℕ} (s : ℝ) (f : SchwartzMap (Space n) ℂ) :
    SchwartzMap (Space n) ℂ :=
  angularSchwartzMultiplier (fun ξ => (1+‖ξ‖^2)^(s/2)) f
theorem besselPotentialSchwartz_eq {n : ℕ} (s : ℝ)
    (f : SchwartzMap (Space n) ℂ) :
    (besselPotentialSchwartz s f : Space n → ℂ) = KakeyaCritical.Analysis.Fourier.LocalSmoothing.besselPotential s f := by
  funext x
  exact angularSchwartzMultiplier_eq_integral
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow (Space n) (s/2)) f x
theorem angularFourier_besselPotential {n : ℕ} (s : ℝ)
    (f : SchwartzMap (Space n) ℂ) (ξ : Space n) :
    KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularFourier (KakeyaCritical.Analysis.Fourier.LocalSmoothing.besselPotential s f) ξ =
      ((1+‖ξ‖^2)^(s/2) : ℝ) • KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularFourier f ξ := by
  rw [← besselPotentialSchwartz_eq]
  exact angularFourier_angularSchwartzMultiplier
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow (Space n) (s/2)) f ξ
theorem memLp_besselPotential {n : ℕ} (s : ℝ)
    (f : SchwartzMap (Space n) ℂ) (p : ℝ≥0∞) :
    MemLp (KakeyaCritical.Analysis.Fourier.LocalSmoothing.besselPotential s f) p volume := by
  rw [← besselPotentialSchwartz_eq]
  exact (besselPotentialSchwartz s f).memLp p
end KakeyaCritical.Analysis.Fourier.BesselPotential
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
noncomputable section
open _root_.MeasureTheory
open scoped ContDiff ENNReal
namespace KakeyaCritical.Analysis.Fourier.BesselPotential
theorem inverse_annular_bessel_symbol {n : ℕ} (χ : Space n → ℂ) (σ : ℝ)
    {h : ℝ} (hh : 0 < h) (ξ : Space n) :
    (h^σ : ℝ) • (KakeyaCritical.Analysis.Fourier.BochnerRiesz.annularSobolevSymbol χ (-σ) (h,h • ξ) *
      (((1+‖ξ‖^2)^(σ/2) : ℝ) • (1 : ℂ))) = χ (h • ξ) := by
  have hbase : 0 < 1+‖ξ‖^2 := by positivity
  have h₁ : (h^σ : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hh σ).ne'
  have h₂ : ((1+‖ξ‖^2)^(σ/2) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hbase _).ne'
  rw [KakeyaCritical.Analysis.Fourier.BochnerRiesz.annularSobolevSymbol_scaling χ (-σ) hh]
  rw [Real.rpow_neg hh.le,show -σ/2 = -(σ/2) by ring,Real.rpow_neg hbase.le]
  simp only [Complex.real_smul,Complex.ofReal_inv,mul_one]
  field_simp [Complex.ofReal_ne_zero.mpr h₁,Complex.ofReal_ne_zero.mpr h₂]
theorem frequencyHalfWave_eq_inverse_bessel {n : ℕ} (χ : Space n → ℂ) (σ : ℝ)
    {h : ℝ} (hh : 0 < h) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave χ h 0 f x = h^σ •
      KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave (fun ξ => KakeyaCritical.Analysis.Fourier.BochnerRiesz.annularSobolevSymbol χ (-σ) (h,ξ))
        h 0 (KakeyaCritical.Analysis.Fourier.LocalSmoothing.besselPotential σ f) x := by
  simp only [KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave,zero_mul,Complex.ofReal_zero,mul_zero,
    Complex.exp_zero,one_mul]
  rw [← KakeyaCritical.Analysis.Fourier.BochnerRiesz.angularInverse_smul_real]
  congr 1
  funext ξ
  rw [angularFourier_besselPotential]
  have hc := inverse_annular_bessel_symbol χ σ hh ξ
  simp only [Complex.real_smul,mul_one] at hc ⊢
  calc
    χ (h • ξ) * KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularFourier f ξ =
      ((h^σ : ℝ) : ℂ) * (KakeyaCritical.Analysis.Fourier.BochnerRiesz.annularSobolevSymbol χ (-σ) (h,h • ξ) *
        (((1+‖ξ‖^2)^(σ/2) : ℝ) : ℂ)) * KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularFourier f ξ := by rw [hc]
    _ = _ := by ring
theorem annularProject_inverse_bessel_bound {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hzero : (0 : Space n) ∉ tsupport χ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ, ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ →
      eLpNorm (KakeyaCritical.Analysis.Fourier.BochnerRiesz.annularProject χ h f) p volume ≤
        ENNReal.ofReal (C*h^σ) * eLpNorm (KakeyaCritical.Analysis.Fourier.LocalSmoothing.besselPotential σ f) p volume := by
  obtain ⟨C,hC,hbound⟩ := KakeyaCritical.Analysis.Fourier.BochnerRiesz.uniform_frequencyHalfWave_zero_bound isCompact_Icc hc
    (KakeyaCritical.Analysis.Fourier.BochnerRiesz.contDiff_annularSobolevSymbol hχ hzero (-σ))
    (KakeyaCritical.Analysis.Fourier.BochnerRiesz.tsupport_annularSobolevSymbol χ (-σ))
  refine ⟨C,hC,?_⟩
  intro h hh hone f p hp hptop
  have hint : Integrable (KakeyaCritical.Analysis.Fourier.LocalSmoothing.besselPotential σ f) := by
    rw [← besselPotentialSchwartz_eq]
    exact (besselPotentialSchwartz σ f).integrable
  have heq : (KakeyaCritical.Analysis.Fourier.BochnerRiesz.annularProject χ h f : Space n → ℂ) = h^σ •
      KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave (fun ξ => KakeyaCritical.Analysis.Fourier.BochnerRiesz.annularSobolevSymbol χ (-σ) (h,ξ))
        h 0 (KakeyaCritical.Analysis.Fourier.LocalSmoothing.besselPotential σ f) := by
    funext x
    rw [KakeyaCritical.Analysis.Fourier.BochnerRiesz.annularProject_eq_frequencyHalfWave hχ hc hh]
    exact frequencyHalfWave_eq_inverse_bessel χ σ hh f x
  rw [heq,eLpNorm_const_smul,Real.enorm_eq_ofReal (Real.rpow_nonneg hh.le _)]
  calc
    _ ≤ ENNReal.ofReal (h^σ) * (ENNReal.ofReal C *
        eLpNorm (KakeyaCritical.Analysis.Fourier.LocalSmoothing.besselPotential σ f) p volume) :=
      mul_le_mul' le_rfl (hbound h ⟨hh.le,hone⟩ h hh _ hint p hp hptop)
    _ = _ := by rw [ENNReal.ofReal_mul hC]; ac_rfl
end KakeyaCritical.Analysis.Fourier.BesselPotential
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal ContDiff
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.LocalSmoothing
theorem frequencyHalfWave_annularProject {n : ℕ} {φ χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (heq : ∀ ξ, φ ξ ≠ 0 → χ ξ = 1) {h : ℝ} (hh : 0 < h)
    (f : SchwartzMap (Space n) ℂ) (t : ℝ) (x : Space n) :
    frequencyHalfWave φ h t (KakeyaCritical.Analysis.Fourier.BochnerRiesz.annularProject χ h f) x =
      frequencyHalfWave φ h t f x := by
  unfold frequencyHalfWave
  congr 1
  funext ξ
  rw [KakeyaCritical.Analysis.Fourier.BochnerRiesz.angularFourier_annularProject hχ hc hh f]
  by_cases hz : φ (h • ξ) = 0
  · simp only [hz, mul_zero, zero_mul]
  · rw [heq (h • ξ) hz, one_mul]
theorem smoothing_dyadic_sobolev_estimate {n : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) (s : ℝ) (A : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hfreq : ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ ↦
        frequencyHalfWave smoothingAnnularCutoff h z.2 f z.1) p (observationMeasure n) ≤
      ENNReal.ofReal (C * h^(-s) * (1+Real.log (1/h))^A) * eLpNorm f p volume)
    (ε : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j : ℕ, ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ ↦
        frequencyHalfWave smoothingAnnularCutoff (smoothingDyadicScale j) z.2 f z.1)
        p (observationMeasure n) ≤
      ENNReal.ofReal (D * (smoothingDyadicScale j ^ ε * smoothingDyadicLog j ^ A)) *
        eLpNorm (besselPotential (s+ε) f) p volume := by
  obtain ⟨χ,hχ,hc,hzero,heq,hsmall⟩ := exists_smoothing_enlarged_cutoff n
  obtain ⟨B,hB,hb⟩ := KakeyaCritical.Analysis.Fourier.BesselPotential.annularProject_inverse_bessel_bound hχ hc hzero (s+ε)
  refine ⟨C*B, mul_nonneg hC hB, ?_⟩
  intro j f
  let h := smoothingDyadicScale j
  have hh : 0 < h := smoothingDyadicScale_pos j
  have hone : h ≤ 1 := smoothingDyadicScale_le_one j
  have hL : 0 < 1+Real.log (1/h) := smoothingDyadicLog_pos j
  have hF := hfreq h hh hone (KakeyaCritical.Analysis.Fourier.BochnerRiesz.annularProject χ h f)
  simp only [frequencyHalfWave_annularProject hχ hc heq hh f] at hF
  have hI := hb h hh hone f p hp hpt
  have hnon : 0 ≤ C * h^(-s) * (1+Real.log (1/h))^A := by positivity
  have hpow : h^(-s) * h^(s+ε) = h^ε := by
    rw [← Real.rpow_add hh]
    congr 1
    ring
  calc
    _ ≤ ENNReal.ofReal (C*h^(-s)*(1+Real.log (1/h))^A) * eLpNorm
        (KakeyaCritical.Analysis.Fourier.BochnerRiesz.annularProject χ h f) p volume := hF
    _ ≤ ENNReal.ofReal (C*h^(-s)*(1+Real.log (1/h))^A) *
        (ENNReal.ofReal (B*h^(s+ε)) * eLpNorm (besselPotential (s+ε) f) p volume) :=
      mul_le_mul' le_rfl hI
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hnon]
      congr 2
      change C*h^(-s)*(1+Real.log (1/h))^A*(B*h^(s+ε)) =
        C*B*(h^ε*(1+Real.log (1/h))^A)
      calc
        _ = C*B*(h^(-s)*h^(s+ε))*(1+Real.log (1/h))^A := by ring
        _ = _ := by rw [hpow]; ring
end KakeyaCritical.Analysis.Fourier.LocalSmoothing
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.LocalSmoothing
theorem localSmoothing_sobolev_of_frequency_bounds {n : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) (s : ℝ) (A : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hfreq : ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ ↦
        frequencyHalfWave smoothingAnnularCutoff h z.2 f z.1) p (observationMeasure n) ≤
      ENNReal.ofReal (C * h^(-s) * (1+Real.log (1/h))^A) * eLpNorm f p volume)
    {ε : ℝ} (hε : 0 < ε) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hlow : ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ ↦ frequencyHalfWave smoothingLowCutoff 1 z.2 f z.1)
        p (observationMeasure n) ≤ ENNReal.ofReal C₀ * eLpNorm (besselPotential (s+ε) f) p volume) :
    ∃ D : ℝ, 0 < D ∧ ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (besselPotential (s+ε) f) p volume ∧
      MemLp (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) p (observationMeasure n) ∧
      eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) p (observationMeasure n) ≤
        ENNReal.ofReal D * eLpNorm (besselPotential (s+ε) f) p volume := by
  obtain ⟨C₁,hC₁,hann⟩ := smoothing_dyadic_sobolev_estimate hp hpt s A hC hfreq ε
  let w : ℕ → ℝ := fun j ↦ smoothingDyadicScale j ^ ε * smoothingDyadicLog j ^ A
  have hw₀ (j : ℕ) : 0 ≤ w j := mul_nonneg
    (Real.rpow_nonneg (smoothingDyadicScale_pos j).le _)
    (pow_nonneg (smoothingDyadicLog_pos j).le _)
  have hw : Summable w := summable_smoothing_sobolev_weights A hε
  let D : ℝ := C₀ + C₁ * ∑' j, w j
  have hD : 0 ≤ D := add_nonneg hC₀ (mul_nonneg hC₁ (tsum_nonneg hw₀))
  refine ⟨D+1, by linarith, ?_⟩
  intro f
  have hmem := KakeyaCritical.Analysis.Fourier.BesselPotential.memLp_besselPotential (s+ε) f p
  obtain ⟨hsol,hbound⟩ := smoothing_bound_of_dyadic_bounds f hp hmem hw₀ hw hC₀ hC₁
    (hlow f) (fun j ↦ hann j f)
  refine ⟨hmem,hsol,hbound.trans ?_⟩
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (show D ≤ D+1 by linarith)) le_rfl
end KakeyaCritical.Analysis.Fourier.LocalSmoothing
end
end
section
namespace KakeyaCritical.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal ContDiff
noncomputable local instance unitInst255_1 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance unitInst255_2 : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance unitInst255_3 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem measurable_frequencyHalfWave_spacetime {n : ℕ}
    {φ f : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : Continuous φ)
    (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h) (hm : Measurable f) (hf : Integrable f) :
    Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin n) => KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2) := by
  have he : (fun q : ℝ × EuclideanSpace ℝ (Fin n) => KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2) =
      (fun q => (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ *
        ∫ Y, semiclassicalWaveKernel volume φ h q.1 (q.2 - Y) * f Y) := by
    funext q
    exact (frequencyHalfWave_eq_integral_kernel hφ hs hh q.1 hf q.2).2
  rw [he]
  apply measurable_const.mul
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right' (f := fun q :
    (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) =>
      semiclassicalWaveKernel volume φ h q.1.1 (q.1.2 - q.2) * f q.2)
  apply Measurable.stronglyMeasurable
  exact ((continuous_semiclassicalWaveKernel_spacetime hφ hs h).measurable.comp
    ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).sub measurable_snd))).mul
    (hm.comp measurable_snd)
end KakeyaCritical.Analysis.Fourier.WavePackets
end
section
open KakeyaCritical.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.LocalSmoothing.Interpolation
open KakeyaCritical.Analysis.Fourier.WavePackets
def waveKernel {n : ℕ} (φ : Space n → ℂ) (h t : ℝ) (x : Space n) : ℂ :=
  (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ * KakeyaCritical.Analysis.Fourier.WavePackets.semiclassicalWaveKernel volume φ h t x
theorem continuous_waveKernel {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) (h t : ℝ) :
    Continuous (waveKernel φ h t) := by
  have hc : Continuous (fun z : ℝ × Space n => KakeyaCritical.Analysis.Fourier.WavePackets.semiclassicalWaveKernel volume φ h z.1 z.2) :=
    KakeyaCritical.Analysis.Fourier.WavePackets.continuous_semiclassicalWaveKernel_spacetime (E := Space n) (μ := volume) hφ hs h
  have ht : Continuous (fun x : Space n => (t,x)) := continuous_const.prodMk continuous_id
  simpa only [waveKernel, Function.comp_def] using!
    (hc.comp ht).const_mul ((((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹)
theorem frequencyHalfWave_eq_convolveKernel {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    (t : ℝ) {f : Space n → ℂ} (hf : Integrable f) :
    KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h t f = KakeyaCritical.Analysis.Fourier.SquareFunction.convolveKernel (waveKernel φ h t) f := by
  funext x
  rw [(KakeyaCritical.Analysis.Fourier.WavePackets.frequencyHalfWave_eq_integral_kernel hφ hs hh t hf x).2]
  unfold KakeyaCritical.Analysis.Fourier.SquareFunction.convolveKernel waveKernel
  simp_rw [smul_eq_mul, ← mul_assoc, mul_comm (f _) (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹,
    mul_assoc, mul_comm (f _) (KakeyaCritical.Analysis.Fourier.WavePackets.semiclassicalWaveKernel _ _ _ _ _)]
  rw [integral_const_mul]
theorem frequencyHalfWave_add {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    (t : ℝ) {f g : Space n → ℂ} (hf : Integrable f) (hg : Integrable g) (x : Space n) :
    KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h t (fun y => f y + g y) x =
      KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h t f x + KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h t g x := by
  change KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h t (f + g) x = _
  rw [(KakeyaCritical.Analysis.Fourier.WavePackets.frequencyHalfWave_eq_integral_kernel hφ hs hh t (hf.add hg) x).2,
    (KakeyaCritical.Analysis.Fourier.WavePackets.frequencyHalfWave_eq_integral_kernel hφ hs hh t hf x).2,
    (KakeyaCritical.Analysis.Fourier.WavePackets.frequencyHalfWave_eq_integral_kernel hφ hs hh t hg x).2]
  simp_rw [Pi.add_apply, mul_add]
  rw [integral_add (KakeyaCritical.Analysis.Fourier.WavePackets.frequencyHalfWave_eq_integral_kernel hφ hs hh t hf x).1
    (KakeyaCritical.Analysis.Fourier.WavePackets.frequencyHalfWave_eq_integral_kernel hφ hs hh t hg x).1, mul_add]
theorem measurable_frequencyWave {n : ℕ} {φ f : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    (hf : Measurable f) (hi : Integrable f) :
    Measurable (fun z : Space n × ℝ => KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1) := by
  have H : Measurable (fun z : ℝ × Space n => KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.1 f z.2) :=
    KakeyaCritical.Analysis.Fourier.WavePackets.measurable_frequencyHalfWave_spacetime (n := n) hφ hs hh hf hi
  simpa only [Function.comp_def, Prod.swap] using
    H.comp (show Measurable (Prod.swap : Space n × ℝ → ℝ × Space n) from measurable_swap)
theorem halfWave_annularProject {n : ℕ} {φ : Space n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    (f : SchwartzMap (Space n) ℂ) (t : ℝ) :
    KakeyaCritical.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t (KakeyaCritical.Analysis.Fourier.BochnerRiesz.annularProject φ h f) = KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h t f := by
  unfold KakeyaCritical.Analysis.Fourier.LocalSmoothing.halfWaveIntegral KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave
  congr 1
  funext ξ
  rw [KakeyaCritical.Analysis.Fourier.BochnerRiesz.angularFourier_annularProject hφ hs hh]
  exact (mul_assoc _ _ _).symm
theorem frequencyWave_two {n : ℕ} {φ : Space n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    ∃ A : ℝ, 0 < A ∧ ∀ h : ℝ, 0 < h → ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (fun z : Space n × ℝ => KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1) 2
        (KakeyaCritical.Analysis.Fourier.LocalSmoothing.observationMeasure n) ∧
      eLpNorm (fun z : Space n × ℝ => KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1) 2
        (KakeyaCritical.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤ .ofReal A * eLpNorm f 2 volume := by
  obtain ⟨A,hA,hbound⟩ := KakeyaCritical.Analysis.Fourier.BochnerRiesz.annularProject_uniform_bound hφ hs
  refine ⟨A,hA,?_⟩
  intro h hh f
  have he : (fun z : Space n × ℝ => KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1) =
      fun z => KakeyaCritical.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 (KakeyaCritical.Analysis.Fourier.BochnerRiesz.annularProject φ h f) z.1 := by
    funext z
    exact congrFun (halfWave_annularProject hφ hs hh f z.2).symm z.1
  rw [he]
  refine ⟨KakeyaCritical.Analysis.Fourier.LocalSmoothing.memLp_halfWaveIntegral_spacetime_two _, ?_⟩
  rw [KakeyaCritical.Analysis.Fourier.LocalSmoothing.halfWaveIntegral_spacetime_eLpNorm_two]
  exact hbound h hh f 2 (by norm_num) (by norm_num)
theorem frequencyWave_slice_young {n : ℕ} {φ f : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    (hf : Measurable f) (hi : Integrable f) (t : ℝ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) :
    eLpNorm (KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h t f) p volume ≤
      eLpNorm (waveKernel φ h t) 1 volume * eLpNorm f p volume := by
  rw [frequencyHalfWave_eq_convolveKernel hφ hs hh t hi]
  exact KakeyaCritical.Analysis.Fourier.SquareFunction.eLpNorm_convolveKernel_le (continuous_waveKernel hφ hs h t) hf hp hpt
end KakeyaCritical.Analysis.Fourier.LocalSmoothing.Interpolation
end
end
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.Restriction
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
end KakeyaCritical.Analysis.Fourier.Restriction
end
end
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.Restriction
theorem measurable_tailMoment {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {f : X → ℝ} (hf : Measurable f) (a : ℝ) :
    Measurable (fun t : ℝ ↦ ∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ a ∂μ) := by
  let F : ℝ × X → ℝ≥0∞ := {z | z.1 < f z.2}.indicator
    (fun z ↦ ENNReal.ofReal (f z.2) ^ a)
  have hF : Measurable F := ((hf.comp measurable_snd).ennreal_ofReal.pow_const a).indicator
    (measurableSet_lt measurable_fst (hf.comp measurable_snd))
  have h := hF.lintegral_prod_right' (ν := μ)
  convert (preTransparency := .instances) h using 1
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
  convert (preTransparency := .instances) h using 1
  funext t
  change _ = ∫⁻ x, {x | f x ≤ t}.indicator (fun x ↦ ENNReal.ofReal (f x) ^ a) x ∂μ
  rw [lintegral_indicator (measurableSet_le hf measurable_const)]
end KakeyaCritical.Analysis.Fourier.Restriction
end
end
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.LocalSmoothing.Interpolation
theorem weighted_tail_power {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {f : X → ℝ} (hf : Measurable f)
    (hfn : ∀ x, 0 ≤ f x) {p q : ℝ} (hq : 0 < q) (hqp : q < p) :
    (∫⁻ t in Ioi (0 : ℝ),
      (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q ∂μ) *
        ENNReal.ofReal t ^ (p - q - 1)) =
      ENNReal.ofReal (1 / (p - q)) * ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ := by
  let F : X × ℝ → ℝ≥0∞ := {z | z.2 < f z.1}.indicator
    (fun z => ENNReal.ofReal (f z.1) ^ q * ENNReal.ofReal z.2 ^ (p - q - 1))
  have hF : Measurable F :=
    (((hf.comp measurable_fst).ennreal_ofReal.pow_const q).mul
      (measurable_snd.ennreal_ofReal.pow_const (p - q - 1))).indicator
      (measurableSet_lt measurable_snd (hf.comp measurable_fst))
  have hleft (t : ℝ) : (∫⁻ x, F (x,t) ∂μ) =
      (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q ∂μ) *
        ENNReal.ofReal t ^ (p - q - 1) := by
    change (∫⁻ x, {x | t < f x}.indicator
      (fun x => ENNReal.ofReal (f x) ^ q * ENNReal.ofReal t ^ (p - q - 1)) x ∂μ) = _
    rw [lintegral_indicator (measurableSet_lt measurable_const hf),
      lintegral_mul_const _ (hf.ennreal_ofReal.pow_const q)]
  have hright (x : X) : (∫⁻ t in Ioi (0 : ℝ), F (x,t)) =
      ENNReal.ofReal (1 / (p - q)) * ENNReal.ofReal (f x) ^ p := by
    change (∫⁻ t in Ioi (0 : ℝ), (Iio (f x)).indicator
      (fun t => ENNReal.ofReal (f x) ^ q * ENNReal.ofReal t ^ (p - q - 1)) t) = _
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      inter_comm (Iio (f x)), Ioi_inter_Iio,
      lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top),
      KakeyaCritical.Analysis.Fourier.SquareFunction.lintegral_power_Ioo (hfn x) (by linarith)]
    have hd : 0 < p - q := sub_pos.mpr hqp
    simp only [show p - q - 1 + 1 = p - q by ring]
    rw [ENNReal.ofReal_div_of_pos hd, ← ENNReal.ofReal_rpow_of_nonneg (hfn x) hd.le,
      ENNReal.ofReal_div_of_pos hd, ENNReal.ofReal_one]
    have he : ENNReal.ofReal (f x) ^ q * ENNReal.ofReal (f x) ^ (p - q) =
        ENNReal.ofReal (f x) ^ p := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ hq.le hd.le]
      congr 1
      ring
    simp only [div_eq_mul_inv,one_mul]
    rw [← mul_assoc,he,mul_comm]
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, F (x,t) ∂μ := by simp_rw [hleft]
    _ = ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), F (x,t)) ∂μ :=
      (lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Ioi (0 : ℝ)))
        (f := fun x t => F (x,t)) hF.aemeasurable).symm
    _ = _ := by
      simp_rw [hright]
      exact lintegral_const_mul _ (hf.ennreal_ofReal.pow_const p)
theorem weighted_head_power {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {f : X → ℝ} (hf : Measurable f)
    (hfn : ∀ x, 0 ≤ f x) {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    (∫⁻ t in Ioi (0 : ℝ),
      (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ q ∂μ) *
        ENNReal.ofReal t ^ (p - q - 1)) =
      ENNReal.ofReal (1 / (q - p)) * ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ := by
  let F : X × ℝ → ℝ≥0∞ := {z | f z.1 ≤ z.2}.indicator
    (fun z => ENNReal.ofReal (f z.1) ^ q * ENNReal.ofReal z.2 ^ (p - q - 1))
  have hq : 0 < q := hp.trans hpq
  have hF : Measurable F :=
    (((hf.comp measurable_fst).ennreal_ofReal.pow_const q).mul
      (measurable_snd.ennreal_ofReal.pow_const (p - q - 1))).indicator
      (measurableSet_le (hf.comp measurable_fst) measurable_snd)
  have hleft (t : ℝ) : (∫⁻ x, F (x,t) ∂μ) =
      (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ q ∂μ) *
        ENNReal.ofReal t ^ (p - q - 1) := by
    change (∫⁻ x, {x | f x ≤ t}.indicator
      (fun x => ENNReal.ofReal (f x) ^ q * ENNReal.ofReal t ^ (p - q - 1)) x ∂μ) = _
    rw [lintegral_indicator (measurableSet_le hf measurable_const),
      lintegral_mul_const _ (hf.ennreal_ofReal.pow_const q)]
  have hright (x : X) : (∫⁻ t in Ioi (0 : ℝ), F (x,t)) =
      ENNReal.ofReal (1 / (q - p)) * ENNReal.ofReal (f x) ^ p := by
    by_cases hx0 : f x = 0
    · simp [F,Set.indicator_apply,hx0,hp,hq]
    have hx : 0 < f x := lt_of_le_of_ne (hfn x) (Ne.symm hx0)
    change (∫⁻ t in Ioi (0 : ℝ), (Ici (f x)).indicator
      (fun t => ENNReal.ofReal (f x) ^ q * ENNReal.ofReal t ^ (p - q - 1)) t) = _
    rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      inter_eq_left.mpr (by intro t ht; exact hx.trans_le ht),
      lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top),
      KakeyaCritical.Analysis.Fourier.Restriction.lintegral_power_Ici hx (by linarith)]
    have hd : 0 < q - p := sub_pos.mpr hpq
    simp only [show p - q - 1 + 1 = p - q by ring,
      show -(p - q - 1) - 1 = q - p by ring]
    rw [ENNReal.ofReal_div_of_pos hd, ← ENNReal.ofReal_rpow_of_pos hx,
      ENNReal.ofReal_div_of_pos hd, ENNReal.ofReal_one]
    have he : ENNReal.ofReal (f x) ^ q * ENNReal.ofReal (f x) ^ (p - q) =
        ENNReal.ofReal (f x) ^ p := by
      rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_ne_zero_iff.mpr hx) ENNReal.ofReal_ne_top]
      congr 1
      ring
    simp only [div_eq_mul_inv,one_mul]
    rw [← mul_assoc,he,mul_comm]
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, F (x,t) ∂μ := by simp_rw [hleft]
    _ = ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), F (x,t)) ∂μ :=
      (lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Ioi (0 : ℝ)))
        (f := fun x t => F (x,t)) hF.aemeasurable).symm
    _ = _ := by
      simp_rw [hright]
      exact lintegral_const_mul _ (hf.ennreal_ofReal.pow_const p)
end KakeyaCritical.Analysis.Fourier.LocalSmoothing.Interpolation
end
end
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.LocalSmoothing.Interpolation
theorem power_moment_le_of_tail
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y)
    {f : X → ℝ} {u : Y → ℝ} (hf : Measurable f) (hu : Measurable u)
    (hfn : ∀ x, 0 ≤ f x) (hun : ∀ y, 0 ≤ u y)
    {p q : ℝ} (hq : 0 < q) (hqp : q < p) {A : ℝ≥0∞}
    (hweak : ∀ t > 0, ν {y | t < u y} ≤
      A / ENNReal.ofReal t ^ q * ∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q ∂μ) :
    (∫⁻ y, ENNReal.ofReal (u y) ^ p ∂ν) ≤
      (A * ENNReal.ofReal (p / (p - q))) * ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ := by
  have hp : 0 < p := hq.trans hqp
  have ht : Measurable (fun t : ℝ =>
      (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q ∂μ) *
        ENNReal.ofReal t ^ (p - q - 1)) :=
    (KakeyaCritical.Analysis.Fourier.Restriction.measurable_tailMoment μ hf q).mul
      (measurable_id.ennreal_ofReal.pow_const (p - q - 1))
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ν {y | t < u y} * ENNReal.ofReal p *
        ENNReal.ofReal t ^ (p - 1) := KakeyaCritical.Analysis.Fourier.SquareFunction.lintegral_power_layercake ν hu hun hp
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), (A * ENNReal.ofReal p) *
        ((∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q ∂μ) *
          ENNReal.ofReal t ^ (p - q - 1)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht0
      have he : ENNReal.ofReal t ^ (p - q - 1) =
          ENNReal.ofReal t ^ (p - 1) / ENNReal.ofReal t ^ q := by
        simpa only [show p - 1 - q = p - q - 1 by ring] using
          ENNReal.rpow_sub (p - 1) q (ENNReal.ofReal_ne_zero_iff.mpr ht0) ENNReal.ofReal_ne_top
      calc
        _ ≤ (A / ENNReal.ofReal t ^ q * ∫⁻ x in {x | t < f x},
            ENNReal.ofReal (f x) ^ q ∂μ) * ENNReal.ofReal p * ENNReal.ofReal t ^ (p - 1) := by
              gcongr; exact hweak t ht0
        _ = _ := by rw [he]; simp only [div_eq_mul_inv]; ring
    _ = _ := by
      rw [lintegral_const_mul _ ht,weighted_tail_power μ hf hfn hq hqp]
      have he : ENNReal.ofReal p * ENNReal.ofReal (1 / (p - q)) =
          ENNReal.ofReal (p / (p - q)) := by
        rw [← ENNReal.ofReal_mul hp.le]
        congr 1
        ring
      rw [← mul_assoc, mul_assoc A,he]
theorem power_moment_le_of_two_tails
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y)
    {f : X → ℝ} {u : Y → ℝ} (hf : Measurable f) (hu : Measurable u)
    (hfn : ∀ x, 0 ≤ f x) (hun : ∀ y, 0 ≤ u y)
    {p q₀ q₁ : ℝ} (hq₀ : 0 < q₀) (h₀p : q₀ < p) (hp₁ : p < q₁)
    {A B : ℝ≥0∞}
    (hweak : ∀ t > 0, ν {y | t < u y} ≤
      A / ENNReal.ofReal t ^ q₀ * (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q₀ ∂μ) +
      B / ENNReal.ofReal t ^ q₁ * (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ q₁ ∂μ)) :
    (∫⁻ y, ENNReal.ofReal (u y) ^ p ∂ν) ≤
      (A * ENNReal.ofReal (p / (p - q₀)) + B * ENNReal.ofReal (p / (q₁ - p))) *
        ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ := by
  have hp : 0 < p := hq₀.trans h₀p
  have ht : Measurable (fun t : ℝ =>
      (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q₀ ∂μ) *
        ENNReal.ofReal t ^ (p - q₀ - 1)) :=
    (KakeyaCritical.Analysis.Fourier.Restriction.measurable_tailMoment μ hf q₀).mul
      (measurable_id.ennreal_ofReal.pow_const _)
  have hh : Measurable (fun t : ℝ =>
      (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ q₁ ∂μ) *
        ENNReal.ofReal t ^ (p - q₁ - 1)) :=
    (KakeyaCritical.Analysis.Fourier.Restriction.measurable_headMoment μ hf q₁).mul
      (measurable_id.ennreal_ofReal.pow_const _)
  have hAt : Measurable (fun t : ℝ => (A * ENNReal.ofReal p) *
      ((∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q₀ ∂μ) *
        ENNReal.ofReal t ^ (p - q₀ - 1))) := measurable_const.mul ht
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ν {y | t < u y} * ENNReal.ofReal p *
        ENNReal.ofReal t ^ (p - 1) := KakeyaCritical.Analysis.Fourier.SquareFunction.lintegral_power_layercake ν hu hun hp
    _ ≤ ∫⁻ t in Ioi (0 : ℝ),
        (A * ENNReal.ofReal p) * ((∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q₀ ∂μ) *
          ENNReal.ofReal t ^ (p - q₀ - 1)) +
        (B * ENNReal.ofReal p) * ((∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ q₁ ∂μ) *
          ENNReal.ofReal t ^ (p - q₁ - 1)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht0
      have he (q : ℝ) : ENNReal.ofReal t ^ (p - q - 1) =
          ENNReal.ofReal t ^ (p - 1) / ENNReal.ofReal t ^ q := by
        simpa only [show p - 1 - q = p - q - 1 by ring] using
          ENNReal.rpow_sub (p - 1) q (ENNReal.ofReal_ne_zero_iff.mpr ht0) ENNReal.ofReal_ne_top
      calc
        _ ≤ (A / ENNReal.ofReal t ^ q₀ * (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q₀ ∂μ) +
            B / ENNReal.ofReal t ^ q₁ * (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ q₁ ∂μ)) *
              ENNReal.ofReal p * ENNReal.ofReal t ^ (p - 1) := by
          gcongr; exact hweak t ht0
        _ = _ := by rw [he q₀,he q₁]; simp only [div_eq_mul_inv]; ring
    _ = _ := by
      rw [lintegral_add_left hAt,lintegral_const_mul _ ht,lintegral_const_mul _ hh,
        weighted_tail_power μ hf hfn hq₀ h₀p,weighted_head_power μ hf hfn hp hp₁]
      have he (q : ℝ) : ENNReal.ofReal p * ENNReal.ofReal (1 / q) =
          ENNReal.ofReal (p / q) := by
        rw [← ENNReal.ofReal_mul hp.le]
        congr 1
        ring
      simp only [← mul_assoc,add_mul]
      rw [mul_assoc A (ENNReal.ofReal p),he,mul_assoc B (ENNReal.ofReal p),he]
end KakeyaCritical.Analysis.Fourier.LocalSmoothing.Interpolation
end
end
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.Restriction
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
end KakeyaCritical.Analysis.Fourier.Restriction
end
end
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.Restriction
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
    rw [KakeyaCritical.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hp hu.aestronglyMeasurable,
      KakeyaCritical.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hp hf]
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
end KakeyaCritical.Analysis.Fourier.Restriction
end
end
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.LocalSmoothing.Interpolation
theorem moment_amplitudeHigh {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℂ} (hf : Measurable f) (t : ℝ) {q : ℝ} (hq : 0 < q) :
    (∫⁻ x, ‖KakeyaCritical.Analysis.Fourier.Restriction.amplitudeHigh f t x‖ₑ ^ q ∂μ) =
      ∫⁻ x in {x | t < ‖f x‖}, ‖f x‖ₑ ^ q ∂μ := by
  rw [← lintegral_indicator (measurableSet_lt measurable_const hf.norm)]
  congr 1
  funext x
  by_cases hx : t < ‖f x‖ <;> simp [KakeyaCritical.Analysis.Fourier.Restriction.amplitudeHigh,hx,hq]
theorem moment_amplitudeLow {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℂ} (hf : Measurable f) (t : ℝ) {q : ℝ} (hq : 0 < q) :
    (∫⁻ x, ‖KakeyaCritical.Analysis.Fourier.Restriction.amplitudeLow f t x‖ₑ ^ q ∂μ) =
      ∫⁻ x in {x | ‖f x‖ ≤ t}, ‖f x‖ₑ ^ q ∂μ := by
  rw [← lintegral_indicator (measurableSet_le hf.norm measurable_const)]
  congr 1
  funext x
  by_cases hx : ‖f x‖ ≤ t <;> simp [KakeyaCritical.Analysis.Fourier.Restriction.amplitudeLow,hx,hq]
theorem operator_two_moment_bound
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y)
    (T : (X → ℂ) → Y → ℂ)
    (hTm : ∀ g, Measurable g → Integrable g μ → Measurable (T g))
    (hadd : ∀ g h, Integrable g μ → Integrable h μ → ∀ y,
      T (fun x => g x + h x) y = T g y + T h y)
    {p q₀ q₁ : ℝ} (hq₀ : 0 < q₀) (h₀p : q₀ < p) (hp₁ : p < q₁)
    {A B : ℝ≥0∞}
    (h0 : ∀ g, Measurable g → Integrable g μ → MemLp g (.ofReal q₀) μ → MemLp g (.ofReal q₁) μ →
      (∫⁻ y, ‖T g y‖ₑ ^ q₀ ∂ν) ≤ A * ∫⁻ x, ‖g x‖ₑ ^ q₀ ∂μ)
    (h1 : ∀ g, Measurable g → Integrable g μ → MemLp g (.ofReal q₀) μ → MemLp g (.ofReal q₁) μ →
      (∫⁻ y, ‖T g y‖ₑ ^ q₁ ∂ν) ≤ B * ∫⁻ x, ‖g x‖ₑ ^ q₁ ∂μ)
    {f : X → ℂ} (hf : Measurable f) (hfi : Integrable f μ)
    (hf0 : MemLp f (.ofReal q₀) μ) (hf1 : MemLp f (.ofReal q₁) μ) :
    eLpNorm (T f) (.ofReal p) ν ≤
      2 * (A * .ofReal (p / (p - q₀)) + B * .ofReal (p / (q₁ - p))) ^ (1 / p) *
        eLpNorm f (.ofReal p) μ := by
  have hp : 0 < p := hq₀.trans h₀p
  have hq₁ : 0 < q₁ := hp.trans hp₁
  apply KakeyaCritical.Analysis.Fourier.Restriction.eLpNorm_le_of_half_moment μ ν hf.aestronglyMeasurable (hTm f hf hfi) hp
  have H := power_moment_le_of_two_tails μ ν hf.norm ((hTm f hf hfi).norm.div_const 2)
    (fun x => norm_nonneg _) (fun y => by positivity) hq₀ h₀p hp₁ (A := A) (B := B)
  simp only [ofReal_norm] at H
  apply H
  intro t ht
  have hsH : MeasurableSet {x | t < ‖f x‖} := measurableSet_lt measurable_const hf.norm
  have hsL : MeasurableSet {x | ‖f x‖ ≤ t} := measurableSet_le hf.norm measurable_const
  have hmH : Measurable (KakeyaCritical.Analysis.Fourier.Restriction.amplitudeHigh f t) := hf.indicator hsH
  have hmL : Measurable (KakeyaCritical.Analysis.Fourier.Restriction.amplitudeLow f t) := hf.indicator hsL
  have hiH := KakeyaCritical.Analysis.Fourier.Restriction.integrable_amplitudeHigh hf hfi t
  have hiL := KakeyaCritical.Analysis.Fourier.Restriction.integrable_amplitudeLow hf hfi t
  have hH := h0 _ hmH hiH (hf0.indicator hsH) (hf1.indicator hsH)
  have hL := h1 _ hmL hiL (hf0.indicator hsL) (hf1.indicator hsL)
  have high : ν {y | t < ‖T (KakeyaCritical.Analysis.Fourier.Restriction.amplitudeHigh f t) y‖} ≤
      A / .ofReal t ^ q₀ * ∫⁻ x in {x | t < ‖f x‖}, ‖f x‖ₑ ^ q₀ ∂μ := by
    calc
      _ ≤ (∫⁻ y, ‖T (KakeyaCritical.Analysis.Fourier.Restriction.amplitudeHigh f t) y‖ₑ ^ q₀ ∂ν) / .ofReal t ^ q₀ :=
        KakeyaCritical.Analysis.Fourier.Restriction.measure_norm_gt_le_moment ν (hTm _ hmH hiH) hq₀ ht
      _ ≤ (A * ∫⁻ x, ‖KakeyaCritical.Analysis.Fourier.Restriction.amplitudeHigh f t x‖ₑ ^ q₀ ∂μ) / .ofReal t ^ q₀ := by gcongr
      _ = _ := by rw [moment_amplitudeHigh μ hf t hq₀]; simp only [div_eq_mul_inv]; ring
  have low : ν {y | t < ‖T (KakeyaCritical.Analysis.Fourier.Restriction.amplitudeLow f t) y‖} ≤
      B / .ofReal t ^ q₁ * ∫⁻ x in {x | ‖f x‖ ≤ t}, ‖f x‖ₑ ^ q₁ ∂μ := by
    calc
      _ ≤ (∫⁻ y, ‖T (KakeyaCritical.Analysis.Fourier.Restriction.amplitudeLow f t) y‖ₑ ^ q₁ ∂ν) / .ofReal t ^ q₁ :=
        KakeyaCritical.Analysis.Fourier.Restriction.measure_norm_gt_le_moment ν (hTm _ hmL hiL) hq₁ ht
      _ ≤ (B * ∫⁻ x, ‖KakeyaCritical.Analysis.Fourier.Restriction.amplitudeLow f t x‖ₑ ^ q₁ ∂μ) / .ofReal t ^ q₁ := by gcongr
      _ = _ := by rw [moment_amplitudeLow μ hf t hq₁]; simp only [div_eq_mul_inv]; ring
  calc
    _ ≤ ν ({y | t < ‖T (KakeyaCritical.Analysis.Fourier.Restriction.amplitudeHigh f t) y‖} ∪ {y | t < ‖T (KakeyaCritical.Analysis.Fourier.Restriction.amplitudeLow f t) y‖}) := by
      apply measure_mono
      intro y hy
      have he := hadd (KakeyaCritical.Analysis.Fourier.Restriction.amplitudeHigh f t) (KakeyaCritical.Analysis.Fourier.Restriction.amplitudeLow f t) hiH hiL y
      rw [KakeyaCritical.Analysis.Fourier.Restriction.amplitudeHigh_add_low] at he
      have hn := norm_add_le (T (KakeyaCritical.Analysis.Fourier.Restriction.amplitudeHigh f t) y) (T (KakeyaCritical.Analysis.Fourier.Restriction.amplitudeLow f t) y)
      rw [← he] at hn
      by_contra hc
      have hc' := not_or.mp hc
      have hh : ‖T (KakeyaCritical.Analysis.Fourier.Restriction.amplitudeHigh f t) y‖ ≤ t := le_of_not_gt hc'.1
      have hl : ‖T (KakeyaCritical.Analysis.Fourier.Restriction.amplitudeLow f t) y‖ ≤ t := le_of_not_gt hc'.2
      change t < ‖T f y‖ / 2 at hy
      linarith
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add high low)
end KakeyaCritical.Analysis.Fourier.LocalSmoothing.Interpolation
end
end
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.LocalSmoothing.Interpolation
theorem operator_infinity_moment_bound
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y)
    (T : (X → ℂ) → Y → ℂ)
    (hTm : ∀ g, Measurable g → Integrable g μ → Measurable (T g))
    (hadd : ∀ g h, Integrable g μ → Integrable h μ → ∀ y,
      T (fun x => g x + h x) y = T g y + T h y)
    {p q : ℝ} (hq : 0 < q) (hqp : q < p) {A : ℝ≥0∞}
    (hqbound : ∀ g, Measurable g → Integrable g μ → MemLp g (.ofReal q) μ →
      (∫⁻ y, ‖T g y‖ₑ ^ q ∂ν) ≤ A * ∫⁻ x, ‖g x‖ₑ ^ q ∂μ)
    (hinf : ∀ g, Measurable g → Integrable g μ → ∀ t : ℝ, 0 < t →
      (∀ x, ‖g x‖ ≤ t) → ∀ᵐ y ∂ν, ‖T g y‖ ≤ t)
    {f : X → ℂ} (hf : Measurable f) (hfi : Integrable f μ) (hfq : MemLp f (.ofReal q) μ) :
    eLpNorm (T f) (.ofReal p) ν ≤
      2 * (A * .ofReal (p / (p - q))) ^ (1 / p) * eLpNorm f (.ofReal p) μ := by
  have hp : 0 < p := hq.trans hqp
  apply KakeyaCritical.Analysis.Fourier.Restriction.eLpNorm_le_of_half_moment μ ν hf.aestronglyMeasurable (hTm f hf hfi) hp
  have H := power_moment_le_of_tail μ ν hf.norm ((hTm f hf hfi).norm.div_const 2)
    (fun x => norm_nonneg _) (fun y => by positivity) hq hqp (A := A)
  simp only [ofReal_norm] at H
  apply H
  intro t ht
  have hsH : MeasurableSet {x | t < ‖f x‖} := measurableSet_lt measurable_const hf.norm
  have hsL : MeasurableSet {x | ‖f x‖ ≤ t} := measurableSet_le hf.norm measurable_const
  have hmH : Measurable (KakeyaCritical.Analysis.Fourier.Restriction.amplitudeHigh f t) := hf.indicator hsH
  have hmL : Measurable (KakeyaCritical.Analysis.Fourier.Restriction.amplitudeLow f t) := hf.indicator hsL
  have hiH := KakeyaCritical.Analysis.Fourier.Restriction.integrable_amplitudeHigh hf hfi t
  have hiL := KakeyaCritical.Analysis.Fourier.Restriction.integrable_amplitudeLow hf hfi t
  have hH := hqbound _ hmH hiH (hfq.indicator hsH)
  have hL := hinf _ hmL hiL t ht (fun x => by
    by_cases hx : ‖f x‖ ≤ t
    · simp [KakeyaCritical.Analysis.Fourier.Restriction.amplitudeLow, hx]
    · simpa [KakeyaCritical.Analysis.Fourier.Restriction.amplitudeLow, hx] using ht.le)
  calc
    _ ≤ ν {y | t < ‖T (KakeyaCritical.Analysis.Fourier.Restriction.amplitudeHigh f t) y‖} := by
      apply measure_mono_ae
      filter_upwards [hL] with y hlow
      intro hy
      have he := hadd (KakeyaCritical.Analysis.Fourier.Restriction.amplitudeHigh f t) (KakeyaCritical.Analysis.Fourier.Restriction.amplitudeLow f t) hiH hiL y
      rw [KakeyaCritical.Analysis.Fourier.Restriction.amplitudeHigh_add_low] at he
      have hn := norm_add_le (T (KakeyaCritical.Analysis.Fourier.Restriction.amplitudeHigh f t) y) (T (KakeyaCritical.Analysis.Fourier.Restriction.amplitudeLow f t) y)
      rw [← he] at hn
      change t < ‖T f y‖ / 2 at hy
      change t < ‖T (KakeyaCritical.Analysis.Fourier.Restriction.amplitudeHigh f t) y‖
      linarith
    _ ≤ (∫⁻ y, ‖T (KakeyaCritical.Analysis.Fourier.Restriction.amplitudeHigh f t) y‖ₑ ^ q ∂ν) / .ofReal t ^ q :=
      KakeyaCritical.Analysis.Fourier.Restriction.measure_norm_gt_le_moment ν (hTm _ hmH hiH) hq ht
    _ ≤ (A * ∫⁻ x, ‖KakeyaCritical.Analysis.Fourier.Restriction.amplitudeHigh f t x‖ₑ ^ q ∂μ) / .ofReal t ^ q := by gcongr
    _ = _ := by rw [moment_amplitudeHigh μ hf t hq]; simp only [div_eq_mul_inv]; ring
end KakeyaCritical.Analysis.Fourier.LocalSmoothing.Interpolation
end
end
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.LocalSmoothing.Interpolation
theorem moment_le_of_norm_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) {f : X → ℂ} {g : Y → ℂ}
    (hf : Measurable f) (hg : Measurable g) {q : ℝ} (hq : 0 < q) {A : ℝ≥0∞}
    (hb : eLpNorm g (.ofReal q) ν ≤ A * eLpNorm f (.ofReal q) μ) :
    (∫⁻ y, ‖g y‖ₑ ^ q ∂ν) ≤ A ^ q * ∫⁻ x, ‖f x‖ₑ ^ q ∂μ := by
  have H := ENNReal.rpow_le_rpow hb hq.le
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ hq.le,
    KakeyaCritical.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hq hf.aestronglyMeasurable,
    KakeyaCritical.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hq hg.aestronglyMeasurable] using H
theorem norm_real_normalized_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℂ) (p : ℝ≥0∞) {M : ℝ} (hM : 0 < M)
    {A N : ℝ≥0∞} (hf : eLpNorm f p μ ≤ A * N) :
    eLpNorm (M⁻¹ • f) p μ ≤ (.ofReal M)⁻¹ * A * N := by
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (inv_nonneg.mpr hM.le),
    ENNReal.ofReal_inv_of_pos hM]
  exact (mul_le_mul' le_rfl hf).trans_eq (mul_assoc _ _ _).symm
theorem norm_restore_real_scale {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℂ) (p : ℝ≥0∞) {M : ℝ} (hM : 0 < M) :
    eLpNorm f p μ = .ofReal M * eLpNorm (M⁻¹ • f) p μ := by
  have he : f = M • (M⁻¹ • f) := by simp [smul_smul, hM.ne']
  conv_lhs => rw [he]
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hM.le]
def finiteInterpolationConstant (q₀ p q₁ : ℝ) : ℝ≥0∞ :=
  2 * (.ofReal (p / (p - q₀)) + .ofReal (p / (q₁ - p))) ^ (1 / p)
theorem finiteInterpolationConstant_ne_top {q₀ p q₁ : ℝ} (hp : 0 < p) :
    finiteInterpolationConstant q₀ p q₁ ≠ ⊤ := by
  exact ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg
    (by positivity) (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩))
theorem operator_common_endpoint_bound
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y)
    (T : (X → ℂ) → Y → ℂ)
    (hTm : ∀ g, Measurable g → Integrable g μ → Measurable (T g))
    (hadd : ∀ g h, Integrable g μ → Integrable h μ → ∀ y,
      T (fun x => g x + h x) y = T g y + T h y)
    {q₀ p q₁ M : ℝ} (hq₀ : 0 < q₀) (h0p : q₀ < p) (hp1 : p < q₁) (hM : 0 < M)
    (hbound₀ : ∀ g, Measurable g → Integrable g μ → MemLp g (.ofReal q₀) μ →
      MemLp g (.ofReal q₁) μ → eLpNorm (T g) (.ofReal q₀) ν ≤ .ofReal M * eLpNorm g (.ofReal q₀) μ)
    (hbound₁ : ∀ g, Measurable g → Integrable g μ → MemLp g (.ofReal q₀) μ →
      MemLp g (.ofReal q₁) μ → eLpNorm (T g) (.ofReal q₁) ν ≤ .ofReal M * eLpNorm g (.ofReal q₁) μ)
    {f : X → ℂ} (hf : Measurable f) (hfi : Integrable f μ)
    (hf₀ : MemLp f (.ofReal q₀) μ) (hf₁ : MemLp f (.ofReal q₁) μ) :
    eLpNorm (T f) (.ofReal p) ν ≤
      finiteInterpolationConstant q₀ p q₁ * .ofReal M * eLpNorm f (.ofReal p) μ := by
  let S : (X → ℂ) → Y → ℂ := fun g => M⁻¹ • T g
  have hSm : ∀ g, Measurable g → Integrable g μ → Measurable (S g) :=
    fun g hg hi => (hTm g hg hi).const_smul _
  have hSa : ∀ g h, Integrable g μ → Integrable h μ → ∀ y,
      S (fun x => g x + h x) y = S g y + S h y := by
    intro g h hg hh y
    change M⁻¹ • T (fun x => g x + h x) y = M⁻¹ • T g y + M⁻¹ • T h y
    rw [hadd g h hg hh, smul_add]
  have hn {q : ℝ} {g : X → ℂ}
      (hb : eLpNorm (T g) (.ofReal q) ν ≤ .ofReal M * eLpNorm g (.ofReal q) μ) :
      eLpNorm (S g) (.ofReal q) ν ≤ 1 * eLpNorm g (.ofReal q) μ := by
    exact (norm_real_normalized_le ν (T g) (.ofReal q) hM hb).trans_eq (by
      rw [ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top])
  have H := operator_two_moment_bound μ ν S hSm hSa hq₀ h0p hp1
    (A := 1) (B := 1)
    (fun g hg hi h0 h1 => by
      simpa only [ENNReal.one_rpow] using (moment_le_of_norm_le μ ν hg (hSm g hg hi)
        hq₀ (hn (hbound₀ g hg hi h0 h1))))
    (fun g hg hi h0 h1 => by
      simpa only [ENNReal.one_rpow] using (moment_le_of_norm_le μ ν hg (hSm g hg hi)
        (hq₀.trans (h0p.trans hp1)) (hn (hbound₁ g hg hi h0 h1))))
    hf hfi hf₀ hf₁
  rw [norm_restore_real_scale ν (T f) (.ofReal p) hM]
  have H' := mul_le_mul' (le_refl (.ofReal M)) H
  simpa only [S, one_mul, finiteInterpolationConstant] using H'.trans_eq (by ring_nf)
end KakeyaCritical.Analysis.Fourier.LocalSmoothing.Interpolation
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.LocalSmoothing.Interpolation
theorem observation_norm_le_of_slices {n : ℕ} {u : Space n × ℝ → ℂ}
    (hu : Measurable u) {p : ℝ} (hp : 0 < p) {A : ℝ≥0∞}
    (hbound : ∀ t ∈ Icc (1 : ℝ) 2, eLpNorm (fun x => u (x,t)) (.ofReal p) volume ≤ A) :
    eLpNorm u (.ofReal p) (KakeyaCritical.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤ A := by
  have H : (∫⁻ z, ‖u z‖ₑ ^ p ∂KakeyaCritical.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤ A ^ p := by
    rw [KakeyaCritical.Analysis.Fourier.LocalSmoothing.observationMeasure, lintegral_prod_symm' _ (hu.enorm.pow_const p)]
    calc
      _ ≤ ∫⁻ t in Icc (1 : ℝ) 2, A ^ p := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have h := ENNReal.rpow_le_rpow (hbound t ht) hp.le
        have hm : Measurable (fun x : Space n => u (x,t)) :=
          hu.comp (measurable_id.prodMk measurable_const)
        rwa [KakeyaCritical.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hp hm.aestronglyMeasurable] at h
      _ = _ := by norm_num [Real.volume_Icc]
  have H' := ENNReal.rpow_le_rpow H (show 0 ≤ 1 / p by positivity)
  simpa only [← KakeyaCritical.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hp hu.aestronglyMeasurable,
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] using H'
theorem observation_ae_time {n : ℕ} :
    ∀ᵐ z : Space n × ℝ ∂KakeyaCritical.Analysis.Fourier.LocalSmoothing.observationMeasure n, z.2 ∈ Icc (1 : ℝ) 2 := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_snd)).mpr
  exact Filter.Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Icc
end KakeyaCritical.Analysis.Fourier.LocalSmoothing.Interpolation
end
end
section
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.WavePackets
open Set
open scoped ContDiff
def angularGridBump (x : ℝ) : ℝ :=
  Real.smoothTransition (x + 1) - Real.smoothTransition x
theorem contDiff_angularGridBump : ContDiff ℝ ∞ angularGridBump :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
    Real.smoothTransition.contDiff
theorem angularGridBump_eq_zero {x : ℝ} (hx : x ≤ -1 ∨ 1 ≤ x) :
    angularGridBump x = 0 := by
  rcases hx with hx | hx
  · simp only [angularGridBump,
      Real.smoothTransition.zero_of_nonpos (show x + 1 ≤ 0 by linarith),
      Real.smoothTransition.zero_of_nonpos (show x ≤ 0 by linarith), sub_self]
  · simp only [angularGridBump,
      Real.smoothTransition.one_of_one_le (show 1 ≤ x + 1 by linarith),
      Real.smoothTransition.one_of_one_le hx, sub_self]
theorem angularGridBump_ne_zero {x : ℝ} (hx : angularGridBump x ≠ 0) :
    |x| < 1 := by
  by_contra hn
  have hn := le_of_not_gt hn
  exact hx (angularGridBump_eq_zero (by
    rcases le_abs.mp hn with h | h
    · exact Or.inr h
    · exact Or.inl (by linarith)))
theorem sum_angularGridBump_range (N : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range N, angularGridBump (x - j) =
      Real.smoothTransition (x + 1) - Real.smoothTransition (x - N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, angularGridBump]
    have he : x - (↑(N + 1) : ℝ) + 1 = x - N := by push_cast; ring
    rw [he]
    ring
theorem sum_angularGridBump_fin (M : ℕ) {x : ℝ} (hx : |x| ≤ M) :
    ∑ j : Fin (2 * M + 1), angularGridBump (x - ((j : ℕ) - (M : ℝ))) = 1 := by
  have he (j : ℕ) : x - (j - (M : ℝ)) = (x + M) - j := by ring
  simp_rw [he]
  rw [← Finset.sum_range (fun j : ℕ => angularGridBump (x + M - j)),
    sum_angularGridBump_range]
  have hlo : 1 ≤ x + M + 1 := by have := (abs_le.mp hx).1; linarith
  have hhi : x + M - (↑(2 * M + 1) : ℝ) + 1 ≤ 0 := by
    have := (abs_le.mp hx).2
    push_cast
    linarith
  rw [Real.smoothTransition.one_of_one_le hlo, Real.smoothTransition.zero_of_nonpos hhi]
  norm_num
def angularGridProduct {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∏ i, angularGridBump (x i)
theorem contDiff_angularGridProduct (d : ℕ) :
    ContDiff ℝ ∞ (angularGridProduct (d := d)) := by
  apply contDiff_prod
  intro i _
  exact contDiff_angularGridBump.comp (contDiff_apply ℝ ℝ i)
theorem angularGridProduct_ne_zero {d : ℕ} {x : Fin d → ℝ}
    (hx : angularGridProduct x ≠ 0) (i : Fin d) : |x i| < 1 := by
  apply angularGridBump_ne_zero
  intro hz
  exact hx (Finset.prod_eq_zero (Finset.mem_univ i) hz)
theorem sum_angularGridProduct (d M : ℕ) {x : Fin d → ℝ}
    (hx : ∀ i, |x i| ≤ M) :
    ∑ k : Fin d → Fin (2 * M + 1),
      angularGridProduct (fun i => x i - ((k i : ℕ) - (M : ℝ))) = 1 := by
  unfold angularGridProduct
  dsimp only
  rw [← Fintype.prod_sum (fun i (j : Fin (2 * M + 1)) =>
    angularGridBump (x i - ((j : ℕ) - (M : ℝ))))]
  simp_rw [sum_angularGridBump_fin M (hx _)]
  simp
def angularGridSize (R γ : ℝ) : ℕ := ⌈R / γ⌉₊
def angularGridCenter {d : ℕ} (R γ : ℝ)
    (k : Fin d → Fin (2 * angularGridSize R γ + 1)) (i : Fin d) : ℝ :=
  γ * ((k i : ℕ) - (angularGridSize R γ : ℝ))
theorem angularGrid_card_bound (d : ℕ) {R γ : ℝ} (hR : 0 ≤ R)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    (Fintype.card (Fin d → Fin (2 * angularGridSize R γ + 1)) : ℝ) ≤
      ((2 * R + 3) / γ) ^ d := by
  have hM := (Nat.ceil_lt_add_one (div_nonneg hR hγ.le)).le
  change (angularGridSize R γ : ℝ) ≤ R / γ + 1 at hM
  have hb : (2 * angularGridSize R γ + 1 : ℝ) ≤ (2 * R + 3) / γ := by
    apply (le_div_iff₀ hγ).mpr
    have hm := (mul_le_mul_of_nonneg_right hM hγ.le)
    rw [add_mul, div_mul_cancel₀ _ hγ.ne'] at hm
    nlinarith
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one]
  exact pow_le_pow_left₀ (by positivity) hb d
theorem angularGridCenter_bound {d : ℕ} {R γ : ℝ} (hR : 0 ≤ R)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (k : Fin d → Fin (2 * angularGridSize R γ + 1)) (i : Fin d) :
    |angularGridCenter R γ k i| ≤ R + 1 := by
  have hk : (k i : ℕ) ≤ 2 * angularGridSize R γ := Nat.le_of_lt_succ (k i).isLt
  have hk' : ((k i : ℕ) : ℝ) ≤ 2 * (angularGridSize R γ : ℝ) := by exact_mod_cast hk
  have hk0 : 0 ≤ ((k i : ℕ) : ℝ) := by positivity
  have hd : |((k i : ℕ) : ℝ) - angularGridSize R γ| ≤ angularGridSize R γ :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hM := (Nat.ceil_lt_add_one (div_nonneg hR hγ.le)).le
  change (angularGridSize R γ : ℝ) ≤ R / γ + 1 at hM
  have hm := mul_le_mul_of_nonneg_left hM hγ.le
  rw [mul_add, mul_div_cancel₀ _ hγ.ne', mul_one] at hm
  dsimp [angularGridCenter]
  rw [abs_mul, abs_of_pos hγ]
  exact (mul_le_mul_of_nonneg_left hd hγ.le).trans (by linarith)
theorem sum_scaled_angularGridProduct {d : ℕ} {R γ : ℝ} (hγ : 0 < γ)
    {x : Fin d → ℝ} (hx : ∀ i, |x i| ≤ R) :
    ∑ k : Fin d → Fin (2 * angularGridSize R γ + 1),
      angularGridProduct (fun i => (x i - angularGridCenter R γ k i) / γ) = 1 := by
  have he (k : Fin d → Fin (2 * angularGridSize R γ + 1)) (i : Fin d) :
      (x i - angularGridCenter R γ k i) / γ =
        x i / γ - ((k i : ℕ) - (angularGridSize R γ : ℝ)) := by
    dsimp [angularGridCenter]
    field_simp
  simp_rw [he]
  apply sum_angularGridProduct
  intro i
  rw [abs_div, abs_of_pos hγ]
  exact (div_le_div_of_nonneg_right (hx i) hγ.le).trans (Nat.le_ceil _)
end KakeyaCritical.Analysis.Fourier.WavePackets
end
end
section
namespace KakeyaCritical.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal FourierTransform RealInnerProductSpace
theorem det_adjoint_real {n : ℕ} (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin n)) : LinearMap.det A.adjoint = LinearMap.det A := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis, LinearMap.toMatrix_adjoint b b,
    Matrix.det_conjTranspose, LinearMap.det_toMatrix]
  simp
theorem fourierInv_comp_linearEquiv {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    𝓕⁻ (φ ∘ A) x = |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹| •
      𝓕⁻ φ (A.symm.toLinearEquiv.toLinearMap.adjoint x) := by
  rw [Real.fourierInv_eq, Real.fourierInv_eq]
  let g := fun ξ : EuclideanSpace ℝ (Fin n) =>
    Real.fourierChar ⟪A.symm ξ, x⟫ • φ ξ
  have hchange := A.toHomeomorph.measurableEmbedding.integral_map (μ := volume) g
  change (∫ ξ, g ξ ∂Measure.map A volume) = ∫ ξ, g (A ξ) at hchange
  have hd : LinearMap.det A.toLinearEquiv.toLinearMap ≠ 0 :=
    A.toLinearEquiv.isUnit_det'.ne_zero
  have hmap : Measure.map A volume =
      ENNReal.ofReal |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)] at hchange
  calc
    _ = ∫ ξ, g (A ξ) := by simp [g]
    _ = |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹| • ∫ ξ, g ξ := hchange.symm
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with ξ
      dsimp [g]
      rw [LinearMap.adjoint_inner_right]
      rfl
theorem eLpNorm_normalized_linear_kernel {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {K : EuclideanSpace ℝ (Fin n) → ℂ} (hK : Measurable K) :
    eLpNorm (fun x => |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹| •
      K (A.symm.toLinearEquiv.toLinearMap.adjoint x)) 1 volume = eLpNorm K 1 volume := by
  let B := A.symm.toLinearEquiv.toLinearMap.adjoint
  let d := LinearMap.det A.toLinearEquiv.toLinearMap
  have hd : d ≠ 0 := A.toLinearEquiv.isUnit_det'.ne_zero
  have hB : LinearMap.det B = d⁻¹ := by
    rw [det_adjoint_real]
    exact A.toLinearEquiv.det_coe_symm
  have hBm : Measurable B := B.continuous_of_finiteDimensional.measurable
  have hmap : Measure.map B volume = ENNReal.ofReal |d| • volume := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hB]; exact inv_ne_zero hd), hB, inv_inv]
  have hKB : Measurable (fun x => K (B x)) := hK.comp hBm
  change eLpNorm (|d⁻¹| • (fun x => K (B x))) 1 volume = _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (abs_nonneg _),
    absoluteMoment hKB.aestronglyMeasurable,
    absoluteMoment hK.aestronglyMeasurable]
  rw [← lintegral_map hK.enorm hBm, hmap, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  simp [hd]
theorem eLpNorm_fourierInv_comp_linearEquiv {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (hφ : Measurable (𝓕⁻ φ)) :
    eLpNorm (𝓕⁻ (φ ∘ A)) 1 volume = eLpNorm (𝓕⁻ φ) 1 volume := by
  have he := funext (fourierInv_comp_linearEquiv A φ)
  rw [he]
  exact eLpNorm_normalized_linear_kernel A hφ
end KakeyaCritical.Analysis.Fourier.WavePackets
end
section
open KakeyaCritical.Analysis.Fourier.Wave
namespace KakeyaCritical.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal FourierTransform ContDiff RealInnerProductSpace
theorem fourierInv_eq_normalized_angularInverse {n : ℕ} (φ : Space n → ℂ) (x : Space n) :
    𝓕⁻ φ x = ((2 * Real.pi) ^ n) • KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse φ ((2 * Real.pi) • x) := by
  rw [KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse, smul_smul, mul_inv_cancel₀ (pow_ne_zero n (by positivity)), one_smul,
    Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards [] with ξ
  simp only [inner_smul_left, starRingEnd_apply, star_trivial, smul_eq_mul, Complex.ofReal_mul]
  rw [real_inner_comm ξ x]
  congr 2
  ring
theorem eLpNorm_fourierInv_eq_angularInverse {n : ℕ} {φ : Space n → ℂ}
    (hφ : Integrable φ) : eLpNorm (𝓕⁻ φ) 1 volume = eLpNorm (KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse φ) 1 volume := by
  let h : ℝ := (2 * Real.pi)⁻¹
  have hh : 0 < h := by dsimp [h]; positivity
  have he : 𝓕⁻ φ = fun x => (h ^ n)⁻¹ • KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse φ (h⁻¹ • x) := by
    funext x
    rw [fourierInv_eq_normalized_angularInverse]
    simp only [h, inv_pow, inv_inv]
  rw [he]
  exact KakeyaCritical.Analysis.Fourier.BochnerRiesz.eLpNorm_normalized_dilate_one _
    (KakeyaCritical.Analysis.Fourier.BochnerRiesz.continuous_angularInverse hφ).measurable hh
theorem uniform_linearly_rescaled_inverse_kernel_bound {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : ℕ}
    {K : Set Q} {S : Set (Space n)} (hK : IsCompact K) (hS : IsCompact S)
    {a : Q × Space n → ℂ} (ha : ContDiff ℝ ∞ a) (hs : tsupport a ⊆ Set.univ ×ˢ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ∀ A : Space n ≃L[ℝ] Space n,
      eLpNorm (𝓕⁻ (fun ξ => a (q, A ξ))) 1 volume ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, hc⟩ := KakeyaCritical.Analysis.Fourier.BochnerRiesz.uniform_angularInverse_L1 hK hS ha hs
  refine ⟨C, hC, ?_⟩
  intro q hq A
  let φ : Space n → ℂ := fun ξ => a (q, ξ)
  have hcont : ContDiff ℝ ∞ φ := ha.comp (contDiff_const.prodMk contDiff_id)
  have hcompact : HasCompactSupport φ := by
    apply hS.of_isClosed_subset (isClosed_tsupport _)
    intro ξ hξ
    exact (hs (tsupport_comp_subset_preimage a (continuous_const.prodMk continuous_id) hξ)).2
  have hφint : Integrable φ := hcont.continuous.integrable_of_hasCompactSupport hcompact
  have hmeas : Measurable (𝓕⁻ φ) := by
    have he : ((𝓕⁻ (hcompact.toSchwartzMap hcont) : SchwartzMap (Space n) ℂ) : Space n → ℂ) =
        𝓕⁻ φ := by rw [SchwartzMap.fourierInv_coe]; rfl
    rw [← he]
    exact (𝓕⁻ (hcompact.toSchwartzMap hcont)).continuous.measurable
  change eLpNorm (𝓕⁻ (φ ∘ A)) 1 volume ≤ ENNReal.ofReal C
  rw [eLpNorm_fourierInv_comp_linearEquiv A φ hmeas, eLpNorm_fourierInv_eq_angularInverse hφint]
  exact (hc q hq).2
section Periodic
noncomputable local instance uniformSectorCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance uniformSectorCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance uniformSectorCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
end Periodic
end KakeyaCritical.Analysis.Fourier.WavePackets
end
section
open KakeyaCritical.Analysis.Fourier.Wave
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.WavePackets
open Set Filter
open scoped ContDiff Topology ENNReal FourierTransform
def angularChartRescale {d : ℕ} (γ : ℝ) (c : Fin d → ℝ)
    (ξ : Space (d + 1)) : Space (d + 1) :=
  WithLp.toLp 2 (Fin.cases (ξ 0) (fun i => γ * ξ i.succ + c i * ξ 0))
@[simp] theorem angularChartRescale_zero {d : ℕ} (γ : ℝ) (c : Fin d → ℝ)
    (ξ : Space (d + 1)) : angularChartRescale γ c ξ 0 = ξ 0 := rfl
@[simp] theorem angularChartRescale_succ {d : ℕ} (γ : ℝ) (c : Fin d → ℝ)
    (ξ : Space (d + 1)) (i : Fin d) :
    angularChartRescale γ c ξ i.succ = γ * ξ i.succ + c i * ξ 0 := by
  simp [angularChartRescale]
theorem contDiff_angularChartRescale (d : ℕ) :
    ContDiff ℝ ∞ (fun q : (ℝ × (Fin d → ℝ)) × Space (d + 1) =>
      angularChartRescale q.1.1 q.1.2 q.2) := by
  have heval (j : Fin (d + 1)) : ContDiff ℝ ∞ (fun ξ : Space (d + 1) => ξ j) := by
    fun_prop
  apply (contDiff_piLp 2).mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [angularChartRescale_zero, Function.comp_def] using
      ((heval 0).comp contDiff_snd :
        ContDiff ℝ ∞ (fun q : (ℝ × (Fin d → ℝ)) × Space (d + 1) => q.2 0))
  · simp only [angularChartRescale_succ]
    exact (contDiff_fst.fst.mul ((heval j.succ).comp contDiff_snd)).add
      (((contDiff_apply ℝ ℝ j).comp contDiff_fst.snd).mul
        ((heval 0).comp contDiff_snd))
def angularChartLinearEquiv {d : ℕ} (γ : ℝ) (hγ : γ ≠ 0) (c : Fin d → ℝ) :
    Space (d + 1) ≃L[ℝ] Space (d + 1) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := angularChartRescale γ c
    invFun := angularChartRescale γ⁻¹ (fun i => -γ⁻¹ * c i)
    map_add' := by
      intro x y
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp only [angularChartRescale_succ, PiLp.add_apply]
        ring
    map_smul' := by
      intro r x
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp only [angularChartRescale_succ, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring
    left_inv := by
      intro x
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp only [angularChartRescale_succ, angularChartRescale_zero]
        field_simp
        ring
    right_inv := by
      intro x
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp only [angularChartRescale_succ, angularChartRescale_zero]
        field_simp
        ring }
def angularChartFamily {d : ℕ} (b : Space (d + 1) → ℂ)
    (q : (ℝ × (Fin d → ℝ)) × Space (d + 1)) : ℂ :=
  b (angularChartRescale q.1.1 q.1.2 q.2) *
    (angularGridProduct (fun i => q.2 i.succ / q.2 0) : ℂ)
def angularChartSymbol {d : ℕ} (b : Space (d + 1) → ℂ)
    (γ : ℝ) (c : Fin d → ℝ) (ξ : Space (d + 1)) : ℂ :=
  b ξ * (angularGridProduct (fun i => (ξ i.succ / ξ 0 - c i) / γ) : ℂ)
theorem contDiff_angularChartFamily {d : ℕ} {b : Space (d + 1) → ℂ}
    (hb : ContDiff ℝ ∞ b) {a : ℝ} (ha : 0 < a)
    (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0) :
    ContDiff ℝ ∞ (angularChartFamily b) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hq : q.2 0 = 0
  · have hnot : angularChartRescale q.1.1 q.1.2 q.2 ∉ tsupport b := by
      intro hm
      have := hs _ hm
      simp only [angularChartRescale_zero, hq] at this
      linarith
    apply (contDiffAt_const : ContDiffAt ℝ ∞
      (fun _ : (ℝ × (Fin d → ℝ)) × Space (d + 1) => (0 : ℂ)) q).congr_of_eventuallyEq
    filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hnot).comp_tendsto
      (contDiff_angularChartRescale d).continuous.continuousAt] with p hp
    change b (angularChartRescale p.1.1 p.1.2 p.2) = 0 at hp
    simp only [angularChartFamily, hp, zero_mul]
  · apply (hb.comp (contDiff_angularChartRescale d)).contDiffAt.mul
    apply Complex.ofRealCLM.contDiff.contDiffAt.comp
    apply (contDiff_angularGridProduct d).contDiffAt.comp
    apply contDiffAt_pi.mpr
    intro i
    have hi : ContDiffAt ℝ ∞ (fun p : (ℝ × (Fin d → ℝ)) × Space (d + 1) =>
        p.2 i.succ) q := by fun_prop
    have h0 : ContDiffAt ℝ ∞ (fun p : (ℝ × (Fin d → ℝ)) × Space (d + 1) =>
        p.2 0) q := by fun_prop
    exact hi.div h0 hq
theorem angularChartFamily_common_support {d : ℕ} {b : Space (d + 1) → ℂ}
    {B : ℝ} (hs : ∀ ξ ∈ tsupport b, ξ 0 ≠ 0 ∧ |ξ 0| ≤ B) :
    tsupport (angularChartFamily b) ⊆ Set.univ ×ˢ
      (WithLp.toLp 2 '' Set.Icc (fun _ : Fin (d + 1) => -B) (fun _ => B)) := by
  have hc : IsClosed (WithLp.toLp 2 ''
      Set.Icc (fun _ : Fin (d + 1) => -B) (fun _ => B)) :=
    (isCompact_Icc.image (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) => ℝ))).isClosed
  apply closure_minimal _ (isClosed_univ.prod hc)
  rintro ⟨q, ξ⟩ hξ
  have hb : b (angularChartRescale q.1 q.2 ξ) ≠ 0 := by
    intro hz
    exact hξ (by simp [angularChartFamily, hz])
  have hg : angularGridProduct (fun i => ξ i.succ / ξ 0) ≠ 0 := by
    intro hz
    exact hξ (by simp [angularChartFamily, hz])
  have hslab : ξ 0 ≠ 0 ∧ |ξ 0| ≤ B := by simpa using hs _ (subset_tsupport b hb)
  have h0 : |ξ 0| ≤ B := hslab.2
  refine ⟨Set.mem_univ _, ξ.ofLp, ?_, by simp⟩
  have hall (i : Fin (d + 1)) : |ξ i| ≤ B := by
    refine Fin.cases h0 (fun j => ?_) i
    have hratio := (angularGridProduct_ne_zero hg j).le
    rw [abs_div] at hratio
    have habs : 0 < |ξ 0| := abs_pos.mpr hslab.1
    exact ((div_le_iff₀ habs).mp hratio).trans (by simpa using h0)
  exact ⟨fun i => (abs_le.mp (hall i)).1, fun i => (abs_le.mp (hall i)).2⟩
theorem angularChartSymbol_eq_rescaled {d : ℕ} {b : Space (d + 1) → ℂ}
    (hb0 : ∀ ξ, ξ 0 = 0 → b ξ = 0) {γ : ℝ} (hγ : γ ≠ 0) (c : Fin d → ℝ) :
    angularChartSymbol b γ c = fun ξ =>
      angularChartFamily b ((γ, c), (angularChartLinearEquiv γ hγ c).symm ξ) := by
  funext ξ
  let A := angularChartLinearEquiv γ hγ c
  have hA : angularChartRescale γ c (A.symm ξ) = ξ := A.apply_symm_apply ξ
  change b ξ * _ = b (angularChartRescale γ c (A.symm ξ)) * _
  rw [hA]
  by_cases hξ : ξ 0 = 0
  · simp [hb0 ξ hξ]
  · congr 2
    congr 1
    funext i
    change (ξ i.succ / ξ 0 - c i) / γ =
      (γ⁻¹ * ξ i.succ + (-γ⁻¹ * c i) * ξ 0) / ξ 0
    field_simp
    ring
theorem uniform_angularChartSymbol_kernel {d : ℕ} {b : Space (d + 1) → ℂ}
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) {a : ℝ} (ha : 0 < a)
    (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
      ∀ c : Fin d → ℝ, (∀ i, |c i| ≤ R) →
      MeasureTheory.eLpNorm (𝓕⁻ (angularChartSymbol b γ c)) 1 MeasureTheory.volume ≤
        ENNReal.ofReal C := by
  obtain ⟨B, hB, hbound⟩ := hc.isBounded.exists_pos_norm_le
  have hslab : ∀ ξ ∈ tsupport b, ξ 0 ≠ 0 ∧ |ξ 0| ≤ B := by
    intro ξ hξ
    refine ⟨ne_of_gt (ha.trans_le (hs ξ hξ)), ?_⟩
    have hcoord : |ξ 0| ≤ ‖ξ‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ 0
    exact hcoord.trans (hbound ξ hξ)
  let K : Set (ℝ × (Fin d → ℝ)) := Icc 0 1 ×ˢ Icc (fun _ => -R) (fun _ => R)
  let S : Set (Space (d + 1)) :=
    WithLp.toLp 2 '' Icc (fun _ : Fin (d + 1) => -B) (fun _ => B)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hS : IsCompact S := isCompact_Icc.image (PiLp.continuous_toLp 2 _)
  obtain ⟨C, hC, hkernel⟩ := uniform_linearly_rescaled_inverse_kernel_bound hK hS
    (contDiff_angularChartFamily hb ha hs) (angularChartFamily_common_support hslab)
  refine ⟨C, hC, ?_⟩
  intro γ hγ hγ1 c hcR
  have hb0 : ∀ ξ, ξ 0 = 0 → b ξ = 0 := by
    intro ξ hξ
    by_contra hn
    have hh := hs ξ (subset_tsupport b hn)
    rw [hξ] at hh
    linarith
  rw [angularChartSymbol_eq_rescaled hb0 hγ.ne' c]
  apply hkernel (γ, c)
  exact ⟨⟨hγ.le, hγ1⟩, ⟨fun i => (abs_le.mp (hcR i)).1, fun i => (abs_le.mp (hcR i)).2⟩⟩
end KakeyaCritical.Analysis.Fourier.WavePackets
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.WavePackets
open Set Filter
open scoped ContDiff Topology RealInnerProductSpace
def capAxis {d : ℕ} (c : Fin d → ℝ) : Space (d+1) :=
  WithLp.toLp 2 (Fin.cases 1 c)
def capTransverse {d : ℕ} (ξ : Space (d+1)) : Space (d+1) :=
  WithLp.toLp 2 (Fin.cases 0 (fun i => ξ i.succ))
@[simp] theorem capAxis_zero {d : ℕ} (c : Fin d → ℝ) : capAxis c 0 = 1 := rfl
@[simp] theorem capAxis_succ {d : ℕ} (c : Fin d → ℝ) (i : Fin d) : capAxis c i.succ = c i := by
  simp [capAxis]
@[simp] theorem capTransverse_zero {d : ℕ} (ξ : Space (d+1)) : capTransverse ξ 0 = 0 := rfl
@[simp] theorem capTransverse_succ {d : ℕ} (ξ : Space (d+1)) (i : Fin d) :
    capTransverse ξ i.succ = ξ i.succ := by simp [capTransverse]
theorem capAxis_ne_zero {d : ℕ} (c : Fin d → ℝ) : capAxis c ≠ 0 := by
  intro h
  have := congrArg (fun z : Space (d+1) => z 0) h
  simp at this
theorem angularChartRescale_eq_axis {d : ℕ} (γ : ℝ) (c : Fin d → ℝ) (ξ : Space (d+1)) :
    angularChartRescale γ c ξ = (ξ 0) • capAxis c + γ • capTransverse ξ := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp only [angularChartRescale_succ,PiLp.add_apply,PiLp.smul_apply,
      capAxis_succ,capTransverse_succ,smul_eq_mul]
    ring
def capLinearPhase {d : ℕ} (γ : ℝ) (c : Fin d → ℝ) (ξ : Space (d+1)) : ℝ :=
  (ξ 0)*‖capAxis c‖ + γ*(inner ℝ (capAxis c) (capTransverse ξ)/‖capAxis c‖)
def capPhaseRemainder {d : ℕ} (γ : ℝ) (c : Fin d → ℝ) (ξ : Space (d+1)) : ℝ :=
  let r := (ξ 0)*‖capAxis c‖
  let q := inner ℝ (capAxis c) (capTransverse ξ)/‖capAxis c‖
  let D := ‖angularChartRescale γ c ξ‖+r
  ‖capTransverse ξ‖^2/D-q*(2*r*q+γ*‖capTransverse ξ‖^2)/D^2
private theorem quadratic_remainder_identity (N r q b γ : ℝ)
    (hD : N+r ≠ 0) (hsq : N^2 = r^2+2*γ*r*q+γ^2*b) :
    N-r-γ*q = γ^2*(b/(N+r)-q*(2*r*q+γ*b)/(N+r)^2) := by
  field_simp
  linear_combination (N+r-γ*q)*hsq
theorem norm_angularChartRescale_expansion {d : ℕ} (γ : ℝ) (c : Fin d → ℝ)
    (ξ : Space (d+1)) :
    ‖angularChartRescale γ c ξ‖^2 = ((ξ 0)*‖capAxis c‖)^2 +
      2*γ*((ξ 0)*‖capAxis c‖)*(inner ℝ (capAxis c) (capTransverse ξ)/‖capAxis c‖) +
      γ^2*‖capTransverse ξ‖^2 := by
  rw [angularChartRescale_eq_axis, norm_add_sq_real]
  simp only [norm_smul,Real.norm_eq_abs,real_inner_smul_left,real_inner_smul_right,
    mul_pow,sq_abs]
  have hc : ‖capAxis c‖ ≠ 0 := norm_ne_zero_iff.mpr (capAxis_ne_zero c)
  field_simp
theorem capPhaseRemainder_identity {d : ℕ} (γ : ℝ) (c : Fin d → ℝ)
    (ξ : Space (d+1)) (hξ : 0 < ξ 0) :
    ‖angularChartRescale γ c ξ‖-capLinearPhase γ c ξ = γ^2*capPhaseRemainder γ c ξ := by
  have hr : 0 < (ξ 0)*‖capAxis c‖ := mul_pos hξ (norm_pos_iff.mpr (capAxis_ne_zero c))
  have hD : ‖angularChartRescale γ c ξ‖+(ξ 0)*‖capAxis c‖ ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (norm_nonneg _) hr)
  simpa only [capLinearPhase,capPhaseRemainder,sub_add_eq_sub_sub] using
    quadratic_remainder_identity _ _ _ _ γ hD (norm_angularChartRescale_expansion γ c ξ)
theorem contDiff_capAxis (d : ℕ) : ContDiff ℝ ∞ (@capAxis d) := by
  apply (contDiff_piLp 2).mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : Fin d → ℝ => (1 : ℝ)))
  · simpa using (contDiff_apply ℝ ℝ j : ContDiff ℝ ∞ (fun c : Fin d → ℝ => c j))
theorem contDiff_capTransverse (d : ℕ) : ContDiff ℝ ∞ (@capTransverse d) := by
  apply (contDiff_piLp 2).mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : Space (d+1) => (0 : ℝ)))
  · simpa using (show ContDiff ℝ ∞ (fun ξ : Space (d+1) => ξ j.succ) by fun_prop)
end KakeyaCritical.Analysis.Fourier.WavePackets
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.WavePackets
open Set Filter
open scoped ContDiff Topology
theorem contDiffAt_capPhaseRemainder {d : ℕ}
    (p : (ℝ × (Fin d → ℝ)) × Space (d+1)) (hp : 0 < p.2 0) :
    ContDiffAt ℝ ∞ (fun q : (ℝ × (Fin d → ℝ)) × Space (d+1) =>
      capPhaseRemainder q.1.1 q.1.2 q.2) p := by
  have haxis : ContDiff ℝ ∞ (fun q : (ℝ × (Fin d → ℝ)) × Space (d+1) => capAxis q.1.2) :=
    (contDiff_capAxis d).comp contDiff_fst.snd
  have haxisnorm := haxis.contDiffAt.norm ℝ (capAxis_ne_zero p.1.2)
  have hzero : ContDiff ℝ ∞ (fun q : (ℝ × (Fin d → ℝ)) × Space (d+1) => q.2 0) := by
    fun_prop
  have htrans := (contDiff_capTransverse d).comp
    (contDiff_snd : ContDiff ℝ ∞ (fun q : (ℝ × (Fin d → ℝ)) × Space (d+1) => q.2))
  have htranssq := htrans.norm_sq ℝ
  have hq := (haxis.contDiffAt.inner ℝ htrans.contDiffAt).div haxisnorm
    (norm_ne_zero_iff.mpr (capAxis_ne_zero p.1.2))
  have hneq : angularChartRescale p.1.1 p.1.2 p.2 ≠ 0 := by
    intro he
    have := congrArg (fun z : Space (d+1) => z 0) he
    simpa only [angularChartRescale_zero,PiLp.zero_apply] using hp.ne' this
  have hN := (contDiff_angularChartRescale d).contDiffAt.norm ℝ hneq
  have hr := hzero.contDiffAt.mul haxisnorm
  have hD := hN.add hr
  have hD0 : ‖angularChartRescale p.1.1 p.1.2 p.2‖+p.2 0*‖capAxis p.1.2‖ ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (norm_nonneg _)
      (mul_pos hp (norm_pos_iff.mpr (capAxis_ne_zero p.1.2))))
  unfold capPhaseRemainder
  exact (htranssq.contDiffAt.div hD hD0).sub
    ((hq.mul (((contDiffAt_const.mul hr).mul hq).add
      (contDiffAt_fst.fst.mul htranssq.contDiffAt))).div (hD.pow 2) (pow_ne_zero 2 hD0))
def capWaveFamily {d : ℕ} (b : Space (d+1) → ℂ)
    (p : (ℝ × (ℝ × (Fin d → ℝ))) × Space (d+1)) : ℂ :=
  angularChartFamily b (p.1.2,p.2) *
    Complex.exp (-Complex.I * (p.1.1*capPhaseRemainder p.1.2.1 p.1.2.2 p.2 : ℝ))
theorem contDiff_capWaveFamily {d : ℕ} {b : Space (d+1) → ℂ}
    (hb : ContDiff ℝ ∞ b) {a : ℝ} (ha : 0 < a)
    (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0) : ContDiff ℝ ∞ (capWaveFamily b) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  have harg : ContDiff ℝ ∞ (fun q : (ℝ × (ℝ × (Fin d → ℝ))) × Space (d+1) =>
      (q.1.2,q.2)) := contDiff_fst.snd.prodMk contDiff_snd
  by_cases hp : 0 < p.2 0
  · have hphase := (contDiffAt_capPhaseRemainder (p.1.2,p.2) hp).comp p harg.contDiffAt
    apply ((contDiff_angularChartFamily hb ha hs).comp harg).contDiffAt.mul
    exact (contDiffAt_const.mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp p (contDiffAt_fst.fst.mul hphase))).cexp
  · have hnot : angularChartRescale p.1.2.1 p.1.2.2 p.2 ∉ tsupport b := by
      intro hx
      have := hs _ hx
      rw [angularChartRescale_zero] at this
      exact hp (ha.trans_le this)
    have he := (notMem_tsupport_iff_eventuallyEq.mp hnot).comp_tendsto
      ((contDiff_angularChartRescale d).comp harg).continuous.continuousAt
    apply (contDiffAt_const : ContDiffAt ℝ ∞
      (fun _ : (ℝ × (ℝ × (Fin d → ℝ))) × Space (d+1) => (0 : ℂ)) p).congr_of_eventuallyEq
    filter_upwards [he] with q hq
    change b (angularChartRescale q.1.2.1 q.1.2.2 q.2) = 0 at hq
    simp only [capWaveFamily,angularChartFamily,hq,zero_mul]
end KakeyaCritical.Analysis.Fourier.WavePackets
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.WavePackets
open Set Filter _root_.MeasureTheory InnerProductSpace
open scoped Topology ContDiff FourierTransform RealInnerProductSpace
theorem angularInverse_modulate {n : ℕ} (φ : Space n → ℂ) (v x : Space n) :
    KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => Complex.exp (-Complex.I*(inner ℝ v ξ : ℝ))*φ ξ) x =
      KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse φ (x-v) := by
  unfold KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ξ
  rw [← mul_assoc,← Complex.exp_add]
  congr 2
  simp only [inner_sub_left,Complex.ofReal_sub]
  ring
theorem eLpNorm_angularInverse_modulate {n : ℕ} {φ : Space n → ℂ}
    (hφ : Integrable φ) (v : Space n) :
    eLpNorm (KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => Complex.exp (-Complex.I*(inner ℝ v ξ : ℝ))*φ ξ))
      1 volume = eLpNorm (KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse φ) 1 volume := by
  have he : KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => Complex.exp (-Complex.I*(inner ℝ v ξ : ℝ))*φ ξ) =
      fun x => KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse φ (x-v) := funext (angularInverse_modulate φ v)
  rw [he]
  exact eLpNorm_comp_measurePreserving
    (KakeyaCritical.Analysis.Fourier.BochnerRiesz.continuous_angularInverse hφ).aestronglyMeasurable
    (measurePreserving_sub_right volume v)
theorem eLpNorm_fourierInv_modulate {n : ℕ} {φ : Space n → ℂ}
    (hφ : Integrable φ) (v : Space n) :
    eLpNorm (𝓕⁻ (fun ξ => Complex.exp (-Complex.I*(inner ℝ v ξ : ℝ))*φ ξ))
      1 volume = eLpNorm (𝓕⁻ φ) 1 volume := by
  have hm : Integrable (fun ξ => Complex.exp (-Complex.I*(inner ℝ v ξ : ℝ))*φ ξ) := by
    apply hφ.norm.mono'
      (((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).mul hφ.aestronglyMeasurable)
    filter_upwards [] with ξ
    simp [Complex.norm_exp]
  rw [eLpNorm_fourierInv_eq_angularInverse hm,eLpNorm_fourierInv_eq_angularInverse hφ]
  exact eLpNorm_angularInverse_modulate hφ v
theorem capTransverse_add {d : ℕ} (x y : Space (d+1)) :
    capTransverse (x+y) = capTransverse x+capTransverse y := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp
theorem capTransverse_smul {d : ℕ} (c : ℝ) (x : Space (d+1)) :
    capTransverse (c • x) = c • capTransverse x := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp
def capLinearPhaseLinear {d : ℕ} (γ : ℝ) (c : Fin d → ℝ) : Space (d+1) →ₗ[ℝ] ℝ where
  toFun := capLinearPhase γ c
  map_add' x y := by
    simp only [capLinearPhase,PiLp.add_apply,capTransverse_add,inner_add_right,add_div]
    ring
  map_smul' a x := by
    simp only [capLinearPhase,PiLp.smul_apply,capTransverse_smul,real_inner_smul_right,
      smul_eq_mul,RingHom.id_apply]
    ring
def capLinearPhaseCLM {d : ℕ} (γ : ℝ) (c : Fin d → ℝ) : Space (d+1) →L[ℝ] ℝ :=
  (capLinearPhaseLinear γ c).toContinuousLinearMap
theorem eLpNorm_fourierInv_cap_modulate {d : ℕ} {φ : Space (d+1) → ℂ}
    (hφ : Integrable φ) (t γ : ℝ) (c : Fin d → ℝ) :
    eLpNorm (𝓕⁻ (fun ξ => Complex.exp (-Complex.I*(t*capLinearPhase γ c ξ : ℝ))*φ ξ))
      1 volume = eLpNorm (𝓕⁻ φ) 1 volume := by
  let v := (toDual ℝ (Space (d+1))).symm (t • capLinearPhaseCLM γ c)
  have hv (ξ : Space (d+1)) : inner ℝ v ξ = t*capLinearPhase γ c ξ := toDual_symm_apply
  simpa only [hv] using eLpNorm_fourierInv_modulate hφ v
end KakeyaCritical.Analysis.Fourier.WavePackets
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.WavePackets
open Set Filter
open scoped ContDiff Topology ENNReal FourierTransform
theorem tsupport_angularChartSymbol_subset {d : ℕ}
    (b : Space (d + 1) → ℂ) (γ : ℝ) (c : Fin d → ℝ) :
    tsupport (angularChartSymbol b γ c) ⊆ tsupport b := by
  apply closure_minimal _ (isClosed_tsupport b)
  intro ξ hξ
  apply subset_tsupport b
  intro hz
  exact hξ (by simp [angularChartSymbol, hz])
theorem contDiff_angularChartSymbol {d : ℕ} {b : Space (d + 1) → ℂ}
    (hb : ContDiff ℝ ∞ b) {a : ℝ} (ha : 0 < a)
    (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0) {γ : ℝ} (hγ : γ ≠ 0) (c : Fin d → ℝ) :
    ContDiff ℝ ∞ (angularChartSymbol b γ c) := by
  have hb0 : ∀ ξ, ξ 0 = 0 → b ξ = 0 := by
    intro ξ hξ
    by_contra hn
    have h := hs ξ (subset_tsupport b hn)
    rw [hξ] at h
    linarith
  rw [angularChartSymbol_eq_rescaled hb0 hγ c]
  exact (contDiff_angularChartFamily hb ha hs).comp
    (contDiff_const.prodMk (angularChartLinearEquiv γ hγ c).symm.contDiff)
theorem angularChartSymbol_narrow {d : ℕ} {b : Space (d + 1) → ℂ}
    {a : ℝ} (ha : 0 < a) (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0)
    {γ : ℝ} (hγ : 0 < γ) (c : Fin d → ℝ) {ξ : Space (d + 1)}
    (hξ : ξ ∈ tsupport (angularChartSymbol b γ c)) (i : Fin d) :
    |ξ i.succ - c i * ξ 0| ≤ γ * ξ 0 := by
  have hclosed : IsClosed {η : Space (d + 1) | |η i.succ - c i * η 0| ≤ γ * η 0} := by
    apply isClosed_le <;> fun_prop
  apply closure_minimal ?_ hclosed hξ
  intro η hη
  have hb : b η ≠ 0 := by intro hz; exact hη (by simp [angularChartSymbol, hz])
  have h0 : 0 < η 0 := ha.trans_le (hs η (subset_tsupport b hb))
  have hg : angularGridProduct (fun j => (η j.succ / η 0 - c j) / γ) ≠ 0 := by
    intro hz
    exact hη (by simp [angularChartSymbol, hz])
  have hi := (angularGridProduct_ne_zero hg i).le
  rw [abs_div, abs_of_pos hγ] at hi
  have hi' : |η i.succ / η 0 - c i| ≤ γ := by
    simpa only [one_mul] using (div_le_iff₀ hγ).mp hi
  have he : η i.succ - c i * η 0 = (η i.succ / η 0 - c i) * η 0 := by
    field_simp
  change |η i.succ - c i * η 0| ≤ γ * η 0
  rw [he, abs_mul, abs_of_pos h0]
  exact mul_le_mul_of_nonneg_right hi' h0.le
theorem sum_angularChartSymbol {d : ℕ} {b : Space (d + 1) → ℂ}
    {R γ : ℝ} (hγ : 0 < γ)
    (hR : ∀ ξ ∈ tsupport b, ∀ i : Fin d, |ξ i.succ / ξ 0| ≤ R) :
    (fun ξ => ∑ k : Fin d → Fin (2 * angularGridSize R γ + 1),
      angularChartSymbol b γ (angularGridCenter R γ k) ξ) = b := by
  funext ξ
  by_cases hb : b ξ = 0
  · simp [angularChartSymbol, hb]
  · have hp := sum_scaled_angularGridProduct hγ (hR ξ (subset_tsupport b hb))
    simp only [angularChartSymbol, ← Finset.mul_sum, ← Complex.ofReal_sum]
    rw [hp]
    simp
theorem angular_chart_partition {d : ℕ} {b : Space (d + 1) → ℂ}
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) {a : ℝ} (ha : 0 < a)
    (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0) :
    ∃ R C : ℝ, 0 ≤ R ∧ 0 ≤ C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
      let I := Fin d → Fin (2 * angularGridSize R γ + 1)
      let φ := fun k : I => angularChartSymbol b γ (angularGridCenter R γ k)
      (Fintype.card I : ℝ) ≤ ((2 * R + 3) / γ) ^ d ∧
      (fun ξ => ∑ k : I, φ k ξ) = b ∧
      ∀ k : I, ContDiff ℝ ∞ (φ k) ∧ HasCompactSupport (φ k) ∧
        tsupport (φ k) ⊆ tsupport b ∧
        MeasureTheory.eLpNorm (𝓕⁻ (φ k)) 1 MeasureTheory.volume ≤ ENNReal.ofReal C ∧
        ∀ ξ ∈ tsupport (φ k), ∀ i : Fin d,
          |ξ i.succ - angularGridCenter R γ k i * ξ 0| ≤ γ * ξ 0 := by
  obtain ⟨B, hB, hbound⟩ := hc.isBounded.exists_pos_norm_le
  let R := B / a
  have hR : 0 ≤ R := div_nonneg hB.le ha.le
  have hratio : ∀ ξ ∈ tsupport b, ∀ i : Fin d, |ξ i.succ / ξ 0| ≤ R := by
    intro ξ hξ i
    have h0 : 0 < ξ 0 := ha.trans_le (hs ξ hξ)
    have hi : |ξ i.succ| ≤ B := by
      have hh : |ξ i.succ| ≤ ‖ξ‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i.succ
      exact hh.trans (hbound ξ hξ)
    rw [abs_div, abs_of_pos h0]
    exact div_le_div₀ hB.le hi ha (hs ξ hξ)
  obtain ⟨C, hC, hk⟩ := uniform_angularChartSymbol_kernel hb hc ha hs (R + 1)
  refine ⟨R, C, hR, hC, ?_⟩
  intro γ hγ hγ1
  dsimp only
  refine ⟨angularGrid_card_bound d hR hγ hγ1, sum_angularChartSymbol hγ hratio, ?_⟩
  intro k
  refine ⟨contDiff_angularChartSymbol hb ha hs hγ.ne' _, ?_,
    tsupport_angularChartSymbol_subset _ _ _, ?_, ?_⟩
  · exact hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_angularChartSymbol_subset _ _ _)
  · exact hk γ hγ hγ1 _ (angularGridCenter_bound hR hγ hγ1 k)
  · exact fun ξ hξ i => angularChartSymbol_narrow ha hs hγ _ hξ i
end KakeyaCritical.Analysis.Fourier.WavePackets
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.WavePackets
open Set
open scoped ContDiff Manifold
theorem exists_positive_axis_rotation {d : ℕ} {ξ : Space (d + 1)} (hξ : ξ ≠ 0) :
    ∃ R : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1), 0 < R ξ 0 := by
  let e : Space (d + 1) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hn : ‖ξ‖ = ‖‖ξ‖ • e‖ := by simp [norm_smul, he]
  let R : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1) :=
    Submodule.reflection (ℝ ∙ (ξ - ‖ξ‖ • e))ᗮ
  have hR : R ξ = ‖ξ‖ • e := Submodule.reflection_sub hn
  refine ⟨R, ?_⟩
  rw [hR]
  simpa [e] using norm_pos_iff.mpr hξ
theorem compact_positive_axis_lower_bound {d : ℕ} {b : Space (d + 1) → ℂ}
    (hc : HasCompactSupport b) (hp : ∀ ξ ∈ tsupport b, 0 < ξ 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ ξ ∈ tsupport b, a ≤ ξ 0 := by
  by_cases hne : (tsupport b).Nonempty
  · have he : ContinuousOn (fun ξ : Space (d + 1) => ξ 0) (tsupport b) := by
      fun_prop
    obtain ⟨ξ, hξ, hmin⟩ := hc.exists_isMinOn hne he
    exact ⟨ξ 0, hp ξ hξ, hmin⟩
  · exact ⟨1, by norm_num, fun ξ hξ => False.elim (hne ⟨ξ, hξ⟩)⟩
theorem finite_angular_atlas {d : ℕ} {φ : Space (d + 1) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ s : Finset (Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1)),
      ∃ b : s → Space (d + 1) → ℂ, ∃ a : s → ℝ,
      (∀ i, ContDiff ℝ ∞ (b i) ∧ HasCompactSupport (b i) ∧
        0 < a i ∧ (∀ ξ ∈ tsupport (b i), a i ≤ ξ 0) ∧
        tsupport (fun ξ => b i (i.val ξ)) ⊆ tsupport φ) ∧
      (fun ξ => ∑ i : s, b i (i.val ξ)) = φ := by
  classical
  let U := fun R : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1) =>
    {ξ : Space (d + 1) | 0 < R ξ 0}
  have hU : ∀ R, IsOpen (U R) := by
    intro R
    apply isOpen_lt continuous_const
    fun_prop
  have hcover : tsupport φ ⊆ ⋃ R, U R := by
    intro ξ hξ
    have hξ0 : ξ ≠ 0 := by intro he; subst ξ; exact hz hξ
    obtain ⟨R, hR⟩ := exists_positive_axis_rotation hξ0
    exact mem_iUnion.mpr ⟨R, hR⟩
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover U hU hcover
  have hcover' : tsupport φ ⊆ ⋃ i : s, U i.val := by
    intro ξ hξ
    obtain ⟨R, hR⟩ := mem_iUnion.mp (hs hξ)
    obtain ⟨hRs, hξR⟩ := mem_iUnion.mp hR
    exact mem_iUnion.mpr ⟨⟨R, hRs⟩, hξR⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ, Space (d + 1))) (isClosed_tsupport φ) (fun i : s => U i.val)
      (fun i => hU i.val) hcover'
  let g : s → Space (d + 1) → ℂ := fun i ξ => (ρ i ξ : ℂ) * φ ξ
  have hg (i : s) : ContDiff ℝ ∞ (g i) := by
    have hr : ContDiff ℝ ∞ (ρ i) := contMDiff_iff_contDiff.mp (ρ i).contMDiff
    exact (Complex.ofRealCLM.contDiff.comp hr).mul hφ
  have hgc (i : s) : HasCompactSupport (g i) := hc.mul_left
  have hgφ (i : s) : tsupport (g i) ⊆ tsupport φ := tsupport_mul_subset_right
  have hgU (i : s) : tsupport (g i) ⊆ U i.val := by
    apply Set.Subset.trans ?_ (hρ i)
    apply closure_minimal _ (isClosed_tsupport (ρ i))
    intro ξ hξ
    apply subset_tsupport (ρ i)
    intro he
    exact hξ (by simp [g, he])
  let b : s → Space (d + 1) → ℂ := fun i ξ => g i (i.val.symm ξ)
  have hbc (i : s) : HasCompactSupport (b i) :=
    (hgc i).comp_homeomorph i.val.symm.toHomeomorph
  have hbp (i : s) : ∀ ξ ∈ tsupport (b i), 0 < ξ 0 := by
    intro ξ hξ
    have hgξ : i.val.symm ξ ∈ tsupport (g i) :=
      tsupport_comp_subset_preimage (g i) i.val.symm.continuous hξ
    have ht := hgU i hgξ
    change 0 < i.val (i.val.symm ξ) 0 at ht
    simpa using ht
  choose a ha hamin using fun i => compact_positive_axis_lower_bound (hbc i) (hbp i)
  refine ⟨s, b, a, ?_, ?_⟩
  · intro i
    refine ⟨(hg i).comp i.val.symm.contDiff, hbc i, ha i, hamin i, ?_⟩
    have he : (fun ξ => b i (i.val ξ)) = g i := by
      funext ξ
      simp [b]
    rw [he]
    exact hgφ i
  · funext ξ
    change (∑ i : s, (ρ i (i.val.symm (i.val ξ)) : ℂ) *
      φ (i.val.symm (i.val ξ))) = φ ξ
    simp only [LinearIsometryEquiv.symm_apply_apply, ← Finset.sum_mul, ← Complex.ofReal_sum]
    by_cases hξ : φ ξ = 0
    · simp [hξ]
    · have hsum := ρ.sum_eq_one (subset_tsupport φ hξ)
      rw [finsum_eq_sum_of_fintype] at hsum
      rw [hsum]
      simp
end KakeyaCritical.Analysis.Fourier.WavePackets
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.WavePackets
open Set _root_.MeasureTheory
open scoped ContDiff ENNReal FourierTransform
theorem eLpNorm_fourierInv_comp_smooth {n : ℕ} {φ : Space n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (R : Space n ≃L[ℝ] Space n) :
    eLpNorm (𝓕⁻ (φ ∘ R)) 1 volume = eLpNorm (𝓕⁻ φ) 1 volume := by
  apply eLpNorm_fourierInv_comp_linearEquiv R φ
  have he : ((𝓕⁻ (hc.toSchwartzMap hφ) : SchwartzMap (Space n) ℂ) : Space n → ℂ) =
      𝓕⁻ φ := by rw [SchwartzMap.fourierInv_coe]; rfl
  rw [← he]
  exact (𝓕⁻ (hc.toSchwartzMap hφ)).continuous.measurable
end KakeyaCritical.Analysis.Fourier.WavePackets
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.WavePackets
open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal
theorem capWaveFamily_common_support {d : ℕ} {b : Space (d+1) → ℂ}
    {B : ℝ} (hs : ∀ ξ ∈ tsupport b, ξ 0 ≠ 0 ∧ |ξ 0| ≤ B) :
    tsupport (capWaveFamily b) ⊆ Set.univ ×ˢ
      (WithLp.toLp 2 '' Set.Icc (fun _ : Fin (d+1) => -B) (fun _ => B)) := by
  intro p hp
  have hx : p ∈ tsupport (fun q : (ℝ × (ℝ × (Fin d → ℝ))) × Space (d+1) =>
      angularChartFamily b (q.1.2,q.2)) := tsupport_mul_subset_left hp
  have hpre := tsupport_comp_subset_preimage (angularChartFamily b)
    (continuous_fst.snd.prodMk continuous_snd) hx
  exact ⟨trivial,(angularChartFamily_common_support hs hpre).2⟩
theorem waveAmplitude_chart_rescale {d : ℕ} {b : Space (d+1) → ℂ}
    {a : ℝ} (ha : 0 < a) (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0)
    {γ : ℝ} (hγ : γ ≠ 0) (c : Fin d → ℝ) (T : ℝ) :
    (waveAmplitude (angularChartSymbol b γ c) (γ^2) T ∘ angularChartLinearEquiv γ hγ c) =
      fun ξ => Complex.exp (-Complex.I*((T/γ^2)*capLinearPhase γ c ξ : ℝ))*
        capWaveFamily b ((T,γ,c),ξ) := by
  have hb0 : ∀ ξ, ξ 0 = 0 → b ξ = 0 := by
    intro ξ hξ
    by_contra hh
    have := hs ξ (subset_tsupport b hh)
    rw [hξ] at this
    linarith
  funext ξ
  have hsym : angularChartSymbol b γ c (angularChartLinearEquiv γ hγ c ξ) =
      angularChartFamily b ((γ,c),ξ) := by
    rw [angularChartSymbol_eq_rescaled hb0 hγ]
    simp only [ContinuousLinearEquiv.symm_apply_apply]
  simp only [Function.comp_apply,waveAmplitude,hsym,capWaveFamily]
  by_cases hbξ : b (angularChartRescale γ c ξ) = 0
  · simp [angularChartFamily,hbξ]
  · have hξ : 0 < ξ 0 := by
      have hx := hs (angularChartRescale γ c ξ) (subset_tsupport b hbξ)
      simpa only [angularChartRescale_zero] using ha.trans_le hx
    have hphase : (T/γ^2)*‖angularChartRescale γ c ξ‖ =
        (T/γ^2)*capLinearPhase γ c ξ + T*capPhaseRemainder γ c ξ := by
      have he := capPhaseRemainder_identity γ c ξ hξ
      field_simp
      linear_combination T*he
    change Complex.exp (-Complex.I*((T/γ^2)*‖angularChartRescale γ c ξ‖ : ℝ))*_ = _
    rw [hphase,Complex.ofReal_add,mul_add,Complex.exp_add]
    ring
theorem uniform_wave_angularChart_kernel {d : ℕ} {b : Space (d+1) → ℂ}
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) {a : ℝ} (ha : 0 < a)
    (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
      ∀ c : Fin d → ℝ, (∀ i, |c i| ≤ R) → ∀ T ∈ Icc (1 : ℝ) 2,
      eLpNorm (𝓕⁻ (waveAmplitude (angularChartSymbol b γ c) (γ^2) T)) 1 volume ≤
        ENNReal.ofReal C := by
  obtain ⟨B,hB,hbound⟩ := hc.isBounded.exists_pos_norm_le
  have hslab : ∀ ξ ∈ tsupport b, ξ 0 ≠ 0 ∧ |ξ 0| ≤ B := by
    intro ξ hξ
    exact ⟨ne_of_gt (ha.trans_le (hs ξ hξ)),
      (show |ξ 0| ≤ ‖ξ‖ from PiLp.norm_apply_le ξ 0).trans (hbound ξ hξ)⟩
  let K : Set (ℝ × (ℝ × (Fin d → ℝ))) := Icc 1 2 ×ˢ (Icc 0 1 ×ˢ Icc (fun _ => -R) (fun _ => R))
  let S : Set (Space (d+1)) := WithLp.toLp 2 '' Icc (fun _ : Fin (d+1) => -B) (fun _ => B)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hS : IsCompact S := isCompact_Icc.image (PiLp.continuous_toLp 2 _)
  have hsupp := capWaveFamily_common_support hslab
  have hfamily := contDiff_capWaveFamily hb ha hs
  obtain ⟨C,hC,hkernel⟩ := uniform_linearly_rescaled_inverse_kernel_bound hK hS hfamily hsupp
  refine ⟨C,hC,?_⟩
  intro γ hγ hγ1 c hcR T hT
  let A := angularChartLinearEquiv γ hγ.ne' c
  let f : Space (d+1) → ℂ := fun ξ => capWaveFamily b ((T,γ,c),ξ)
  have hf : ContDiff ℝ ∞ f := hfamily.comp (contDiff_const.prodMk contDiff_id)
  have hfc : HasCompactSupport f := by
    apply hS.of_isClosed_subset (isClosed_tsupport _)
    intro ξ hξ
    exact (hsupp (tsupport_comp_subset_preimage (capWaveFamily b)
      (continuous_const.prodMk continuous_id) hξ)).2
  have hfi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hfc
  have hbγ := contDiff_angularChartSymbol hb ha hs hγ.ne' c
  have hcγ := hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_angularChartSymbol_subset b γ c)
  have hzγ : (0 : Space (d+1)) ∉ tsupport (angularChartSymbol b γ c) := by
    intro h
    have := hs 0 (tsupport_angularChartSymbol_subset b γ c h)
    simp only [PiLp.zero_apply] at this
    linarith
  rw [← eLpNorm_fourierInv_comp_smooth (contDiff_waveAmplitude hbγ hzγ (γ^2) T)
    (hasCompactSupport_waveAmplitude hcγ (γ^2) T) A,
    waveAmplitude_chart_rescale ha hs hγ.ne' c T,
    eLpNorm_fourierInv_cap_modulate hfi]
  simpa only [ContinuousLinearEquiv.refl_apply] using hkernel (T,γ,c)
    ⟨hT,⟨hγ.le,hγ1⟩,⟨fun i => (abs_le.mp (hcR i)).1,fun i => (abs_le.mp (hcR i)).2⟩⟩
    (ContinuousLinearEquiv.refl ℝ (Space (d+1)))
end KakeyaCritical.Analysis.Fourier.WavePackets
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.WavePackets
open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal
theorem fourierInv_sum_eLpNorm_le {n : ℕ} {I : Type*} [Fintype I]
    (f : I → Space n → ℂ) (hf : ∀ i, Integrable (f i)) :
    eLpNorm (𝓕⁻ (fun ξ => ∑ i, f i ξ)) 1 volume ≤
      ∑ i, eLpNorm (𝓕⁻ (f i)) 1 volume := by
  classical
  have he := KakeyaCritical.Analysis.Fourier.BochnerRiesz.fourierInv_finset_sum Finset.univ f (fun i _ => hf i)
  rw [he]
  simpa only [Finset.sum_apply, Finset.sum_fn] using
    (eLpNorm_sum_le (p := (1 : ℝ≥0∞)) (μ := volume) (f := fun i => 𝓕⁻ (f i))
      (s := Finset.univ) (fun i _ => by
        have hc : Continuous (𝓕 (f i)) :=
          VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
            (innerSL ℝ).continuous₂ (hf i)
        have he : 𝓕⁻ (f i) = fun x => 𝓕 (f i) (-x) := funext (Real.fourierInv_eq_fourier_neg _)
        rw [he]
        exact (hc.comp continuous_neg).aestronglyMeasurable) le_rfl)
theorem waveAmplitude_integrable {n : ℕ} {b : Space n → ℂ}
    (hb : Continuous b) (hc : HasCompactSupport b) (h T : ℝ) :
    Integrable (waveAmplitude b h T) := by
  apply Continuous.integrable_of_hasCompactSupport _ (hasCompactSupport_waveAmplitude hc h T)
  unfold waveAmplitude
  fun_prop
theorem uniform_wave_positive_chart_kernel {d : ℕ} {b : Space (d+1) → ℂ}
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) {a : ℝ} (ha : 0 < a)
    (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ T ∈ Icc (1 : ℝ) 2,
      eLpNorm (𝓕⁻ (waveAmplitude b (γ^2) T)) 1 volume ≤ ENNReal.ofReal (C*(γ⁻¹)^d) := by
  classical
  obtain ⟨R,C₀,hR,hC₀,hpart⟩ := angular_chart_partition hb hc ha hs
  obtain ⟨C,hC,hkernel⟩ := uniform_wave_angularChart_kernel hb hc ha hs (R+1)
  refine ⟨(2*R+3)^d*C,mul_nonneg (pow_nonneg (by linarith) d) hC,?_⟩
  intro γ hγ hγ1 T hT
  let I := Fin d → Fin (2*angularGridSize R γ+1)
  let f : I → Space (d+1) → ℂ := fun k =>
    waveAmplitude (angularChartSymbol b γ (angularGridCenter R γ k)) (γ^2) T
  have hd := hpart γ hγ hγ1
  have hfi : ∀ k, Integrable (f k) := fun k =>
    waveAmplitude_integrable (hd.2.2 k).1.continuous (hd.2.2 k).2.1 (γ^2) T
  have he : waveAmplitude b (γ^2) T = fun ξ => ∑ k, f k ξ := by
    funext ξ
    simp only [f,waveAmplitude,← Finset.mul_sum]
    rw [congrFun hd.2.1 ξ]
  rw [he]
  calc
    _ ≤ ∑ k : I, eLpNorm (𝓕⁻ (f k)) 1 volume := fourierInv_sum_eLpNorm_le f hfi
    _ ≤ ∑ _k : I, ENNReal.ofReal C := Finset.sum_le_sum (fun k _ =>
      hkernel γ hγ hγ1 _ (angularGridCenter_bound hR hγ hγ1 k) T hT)
    _ = ENNReal.ofReal ((Fintype.card I : ℝ)*C) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      simp
    _ ≤ ENNReal.ofReal (((2*R+3)/γ)^d*C) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hd.1 hC)
    _ = ENNReal.ofReal (((2*R+3)^d*C)*(γ⁻¹)^d) := by
      congr 1
      rw [div_eq_mul_inv,mul_pow]
      ring
end KakeyaCritical.Analysis.Fourier.WavePackets
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.WavePackets
open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal
theorem uniform_wave_annular_kernel_sqrt {d : ℕ} {φ : Space (d+1) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ T ∈ Icc (1 : ℝ) 2,
      eLpNorm (𝓕⁻ (waveAmplitude φ (γ^2) T)) 1 volume ≤ ENNReal.ofReal (C*(γ⁻¹)^d) := by
  classical
  obtain ⟨s,b,a,hb,hsum⟩ := finite_angular_atlas hφ hc hz
  choose C hC hkernel using fun i : s =>
    uniform_wave_positive_chart_kernel (hb i).1 (hb i).2.1 (hb i).2.2.1 (hb i).2.2.2.1
  have hCsum : 0 ≤ ∑ i, C i := Finset.sum_nonneg (fun i _ => hC i)
  refine ⟨1+∑ i,C i,by linarith,?_⟩
  intro γ hγ hγ1 T hT
  let f : s → Space (d+1) → ℂ := fun i ξ => waveAmplitude (b i) (γ^2) T (i.val ξ)
  have hfi (i : s) : Integrable (f i) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (contDiff_waveAmplitude (hb i).1 (by
        intro h
        have := (hb i).2.2.2.1 0 h
        simp only [PiLp.zero_apply] at this
        linarith [(hb i).2.2.1]) (γ^2) T).continuous.comp i.val.continuous
    · exact (hasCompactSupport_waveAmplitude (hb i).2.1 (γ^2) T).comp_homeomorph i.val.toHomeomorph
  have he : waveAmplitude φ (γ^2) T = fun ξ => ∑ i, f i ξ := by
    funext ξ
    simp only [f,waveAmplitude,LinearIsometryEquiv.norm_map,← Finset.mul_sum]
    rw [congrFun hsum ξ]
  have hbound (i : s) : eLpNorm (𝓕⁻ (f i)) 1 volume ≤ ENNReal.ofReal (C i*(γ⁻¹)^d) := by
    have hzi : (0 : Space (d+1)) ∉ tsupport (b i) := by
      intro h
      have := (hb i).2.2.2.1 0 h
      simp only [PiLp.zero_apply] at this
      linarith [(hb i).2.2.1]
    change eLpNorm (𝓕⁻ (waveAmplitude (b i) (γ^2) T ∘ i.val)) 1 volume ≤ _
    have hcomp := eLpNorm_fourierInv_comp_smooth
      (contDiff_waveAmplitude (hb i).1 hzi (γ^2) T)
      (hasCompactSupport_waveAmplitude (hb i).2.1 (γ^2) T) i.val.toContinuousLinearEquiv
    simpa only using! hcomp.trans_le (hkernel i γ hγ hγ1 T hT)
  rw [he]
  calc
    _ ≤ ∑ i, eLpNorm (𝓕⁻ (f i)) 1 volume := fourierInv_sum_eLpNorm_le f hfi
    _ ≤ ∑ i, ENNReal.ofReal (C i*(γ⁻¹)^d) := Finset.sum_le_sum (fun i _ => hbound i)
    _ = ENNReal.ofReal ((∑ i,C i)*(γ⁻¹)^d) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hC i) (by positivity)),
        Finset.sum_mul]
    _ ≤ ENNReal.ofReal ((1+∑ i,C i)*(γ⁻¹)^d) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
theorem inv_sqrt_pow_eq_rpow {h : ℝ} (hh : 0 < h) (d : ℕ) :
    ((Real.sqrt h)⁻¹)^d = h^(-(d : ℝ)/2) := by
  rw [← Real.rpow_natCast,Real.inv_rpow (Real.sqrt_nonneg h),Real.sqrt_eq_rpow,
    ← Real.rpow_mul hh.le,← Real.rpow_neg hh.le]
  congr 1
  ring
theorem uniform_wave_annular_kernel {d : ℕ} {φ : Space (d+1) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ T ∈ Icc (1 : ℝ) 2,
      eLpNorm (𝓕⁻ (waveAmplitude φ h T)) 1 volume ≤ ENNReal.ofReal (C*h^(-(d : ℝ)/2)) := by
  obtain ⟨C,hC,hkernel⟩ := uniform_wave_annular_kernel_sqrt hφ hc hz
  refine ⟨C,hC,?_⟩
  intro h hh hh1 T hT
  have hsq1 : Real.sqrt h ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hh1
  have H := hkernel (Real.sqrt h) (Real.sqrt_pos.2 hh) hsq1 T hT
  simpa only [Real.sq_sqrt hh.le,inv_sqrt_pow_eq_rpow hh d] using H
end KakeyaCritical.Analysis.Fourier.WavePackets
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.WavePackets
open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal RealInnerProductSpace
theorem normalized_semiclassicalWaveKernel_eq_angularInverse {n : ℕ}
    (φ : Space n → ℂ) {h : ℝ} (hh : 0 < h) (T : ℝ) (x : Space n) :
    (((2*Real.pi : ℝ) : ℂ)^n)⁻¹*semiclassicalWaveKernel volume φ h T x =
      KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => waveAmplitude φ h T (h • ξ)) x := by
  rw [← scaled_wave_integral φ hh T x]
  simp only [KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ξ
  have hphase : (T/h)*(h*‖ξ‖) = T*‖ξ‖ := by field_simp
  simp only [waveAmplitude,norm_smul,Real.norm_eq_abs,abs_of_pos hh,hphase]
  rw [← mul_assoc,← Complex.exp_add]
  unfold oscillation euclideanWavePhase
  congr 2
  push_cast
  ring
theorem eLpNorm_normalized_semiclassicalWaveKernel {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) {h : ℝ} (hh : 0 < h) (T : ℝ) :
    eLpNorm (fun x => (((2*Real.pi : ℝ) : ℂ)^n)⁻¹*semiclassicalWaveKernel volume φ h T x)
      1 volume = eLpNorm (𝓕⁻ (waveAmplitude φ h T)) 1 volume := by
  have he := funext (normalized_semiclassicalWaveKernel_eq_angularInverse φ hh T)
  rw [he,KakeyaCritical.Analysis.Fourier.BochnerRiesz.eLpNorm_angularInverse_dilate_one (waveAmplitude_integrable hφ hc h T) hh,
    eLpNorm_fourierInv_eq_angularInverse (waveAmplitude_integrable hφ hc h T)]
theorem uniform_semiclassicalWaveKernel_L1 {d : ℕ} {φ : Space (d+1) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ T ∈ Icc (1 : ℝ) 2,
      eLpNorm (fun x => (((2*Real.pi : ℝ) : ℂ)^(d+1))⁻¹*
        semiclassicalWaveKernel volume φ h T x) 1 volume ≤ ENNReal.ofReal (C*h^(-(d : ℝ)/2)) := by
  obtain ⟨C,hC,hbound⟩ := uniform_wave_annular_kernel hφ hc hz
  exact ⟨C,hC,fun h hh hh1 T hT =>
    (eLpNorm_normalized_semiclassicalWaveKernel hφ.continuous hc hh T).trans_le
      (hbound h hh hh1 T hT)⟩
end KakeyaCritical.Analysis.Fourier.WavePackets
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.LocalSmoothing.Interpolation
theorem norm_convolveKernel_le {n : ℕ} {K f : Space n → ℂ}
    (hK : Continuous K) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hKN : eLpNorm K 1 volume ≤ .ofReal B) (hf : ∀ x, ‖f x‖ ≤ M) (x : Space n) :
    ‖KakeyaCritical.Analysis.Fourier.SquareFunction.convolveKernel K f x‖ ≤ B * M := by
  have H : ‖KakeyaCritical.Analysis.Fourier.SquareFunction.convolveKernel K f x‖ₑ ≤ .ofReal (B * M) := by
    rw [KakeyaCritical.Analysis.Fourier.SquareFunction.convolveKernel_commuted]
    calc
      _ ≤ ∫⁻ y, ‖f (x-y) • K y‖ₑ := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ y, .ofReal M * ‖K y‖ₑ := by
        apply lintegral_mono
        intro y
        dsimp only
        rw [enorm_smul]
        exact mul_le_mul' (by simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal (hf (x-y))) le_rfl
      _ = .ofReal M * eLpNorm K 1 volume := by
        rw [lintegral_const_mul _ hK.enorm.measurable,
          absoluteMoment hK.aestronglyMeasurable]
      _ ≤ .ofReal M * .ofReal B := mul_le_mul' le_rfl hKN
      _ = _ := by rw [← ENNReal.ofReal_mul hM, mul_comm]
  rw [← ofReal_norm] at H
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB hM)).mp H
theorem frequencyWave_spacetime_young {n : ℕ} {φ f : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    (hf : Measurable f) (hi : Integrable f) {p : ℝ} (hp : 1 ≤ p) {A : ℝ≥0∞}
    (hK : ∀ t ∈ Icc (1 : ℝ) 2, eLpNorm (waveKernel φ h t) 1 volume ≤ A) :
    eLpNorm (fun z : Space n × ℝ => KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1)
      (.ofReal p) (KakeyaCritical.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤ A * eLpNorm f (.ofReal p) volume := by
  apply observation_norm_le_of_slices (measurable_frequencyWave hφ hs hh hf hi) (by linarith)
  intro t ht
  exact (frequencyWave_slice_young hφ hs hh hf hi t (by
    simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)
    ENNReal.ofReal_ne_top).trans (mul_le_mul' (hK t ht) le_rfl)
theorem frequencyWave_ae_bounded {n : ℕ} {φ f : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    (hi : Integrable f) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hK : ∀ t ∈ Icc (1 : ℝ) 2, eLpNorm (waveKernel φ h t) 1 volume ≤ .ofReal B)
    (hf : ∀ x, ‖f x‖ ≤ M) :
    ∀ᵐ z : Space n × ℝ ∂KakeyaCritical.Analysis.Fourier.LocalSmoothing.observationMeasure n, ‖KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1‖ ≤ B * M := by
  filter_upwards [observation_ae_time (n := n)] with z hz
  rw [frequencyHalfWave_eq_convolveKernel hφ hs hh z.2 hi]
  exact norm_convolveKernel_le (continuous_waveKernel hφ hs h z.2) hM hB (hK z.2 hz) hf z.1
theorem uniform_waveKernel_L1 {n : ℕ} (hn : 0 < n) {φ : Space n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ t ∈ Icc (1 : ℝ) 2,
      eLpNorm (waveKernel φ h t) 1 volume ≤ .ofReal (C * h ^ (-((n:ℝ)-1)/2)) := by
  cases n with
  | zero => omega
  | succ d =>
    obtain ⟨C,hC,hb⟩ := KakeyaCritical.Analysis.Fourier.WavePackets.uniform_semiclassicalWaveKernel_L1 hφ hs hz
    refine ⟨C,hC,?_⟩
    intro h hh h1 t ht
    simpa only [waveKernel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using! hb h hh h1 t ht
end KakeyaCritical.Analysis.Fourier.LocalSmoothing.Interpolation
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.LocalSmoothing.Interpolation
theorem bound_of_schwartz_dense {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (T : (Space n → ℂ) → Y → ℂ)
    (hTm : ∀ u, Measurable u → Integrable u → AEStronglyMeasurable (T u) ν)
    (hadd : ∀ g h, Integrable g → Integrable h → ∀ y,
      T (fun x => g x + h x) y = T g y + T h y)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) {A B : ℝ≥0∞}
    (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (hsharp : ∀ g : SchwartzMap (Space n) ℂ,
      eLpNorm (T g) p ν ≤ A * eLpNorm g p volume)
    (hrough : ∀ g, Measurable g → Integrable g → MemLp g p volume →
      eLpNorm (T g) p ν ≤ B * eLpNorm g p volume)
    {f : Space n → ℂ} (hfm : Measurable f) (hfi : Integrable f) (hfp : MemLp f p volume) :
    eLpNorm (T f) p ν ≤ A * eLpNorm f p volume := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨η,hη,herror⟩ := KakeyaCritical.Analysis.Fourier.SquareFunction.exists_pos_mul_ofReal_le
    (C := A + B) (ENNReal.add_ne_top.mpr ⟨hA,hB⟩) hε
  obtain ⟨g,hg⟩ := KakeyaCritical.Analysis.Fourier.SquareFunction.exists_schwartz_eLpNorm_sub_le hp hpt hfp hη
  have hnormg : eLpNorm g p volume ≤ eLpNorm f p volume + ENNReal.ofReal η := by
    have hid : (g : Space n → ℂ) = f - (f - (g : Space n → ℂ)) := by ext x; simp
    rw [hid]
    exact (eLpNorm_sub_le hfi.aestronglyMeasurable (hfi.sub g.integrable).aestronglyMeasurable hp).trans (add_le_add le_rfl hg)
  have hid : (fun x => g x + (f - (g : Space n → ℂ)) x) = f := by ext x; simp
  have hsum : T f = fun y => T g y + T (f - (g : Space n → ℂ)) y := by
    funext y
    simpa only [hid] using hadd g (f - (g : Space n → ℂ)) g.integrable (hfi.sub g.integrable) y
  rw [hsum]
  calc
    _ ≤ eLpNorm (T g) p ν + eLpNorm (T (f - (g : Space n → ℂ))) p ν := eLpNorm_add_le (hTm g g.continuous.measurable g.integrable) (hTm _ (hfm.sub g.continuous.measurable) (hfi.sub g.integrable)) hp
    _ ≤ A * eLpNorm g p volume + B * eLpNorm (f - (g : Space n → ℂ)) p volume :=
      add_le_add (hsharp g) (hrough _ (hfm.sub g.continuous.measurable)
        (hfi.sub g.integrable) (hfp.sub (g.memLp p volume)))
    _ ≤ A * (eLpNorm f p volume + ENNReal.ofReal η) + B * ENNReal.ofReal η := by gcongr
    _ = A * eLpNorm f p volume + (A + B) * ENNReal.ofReal η := by ring
    _ ≤ _ := add_le_add le_rfl herror
end KakeyaCritical.Analysis.Fourier.LocalSmoothing.Interpolation
end
end
section
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.LocalSmoothing.Interpolation
theorem criticalExponent_gt_two {n : ℕ} (hn : 2 ≤ n) : 2 < KakeyaCritical.Analysis.Fourier.LocalSmoothing.criticalExponent n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  unfold KakeyaCritical.Analysis.Fourier.LocalSmoothing.criticalExponent
  apply (lt_div_iff₀ (by linarith : 0 < (n:ℝ)-1)).mpr
  nlinarith
theorem smoothingOrder_of_le_critical {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hp : 0 < p) (hpq : p ≤ KakeyaCritical.Analysis.Fourier.LocalSmoothing.criticalExponent n) : KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingOrder n p = 0 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hmul := (le_div_iff₀ (by linarith : 0 < (n:ℝ)-1)).mp hpq
  have hdiv : ((n:ℝ)-1)/2 ≤ n/p := (le_div_iff₀ hp).mpr (by nlinarith)
  exact max_eq_left (sub_nonpos.mpr hdiv)
theorem smoothingOrder_of_ge_critical {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hqp : KakeyaCritical.Analysis.Fourier.LocalSmoothing.criticalExponent n ≤ p) : KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingOrder n p = ((n:ℝ)-1)/2-n/p := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < p := lt_trans (by norm_num) ((criticalExponent_gt_two hn).trans_le hqp)
  have hmul := (div_le_iff₀ (by linarith : 0 < (n:ℝ)-1)).mp hqp
  have hdiv : (n:ℝ)/p ≤ (n-1)/2 := (div_le_iff₀ hp).mpr (by nlinarith)
  exact max_eq_right (sub_nonneg.mpr hdiv)
theorem high_frequency_exponent {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hqp : KakeyaCritical.Analysis.Fourier.LocalSmoothing.criticalExponent n ≤ p) :
    (-((n:ℝ)-1)/2) * (1-KakeyaCritical.Analysis.Fourier.LocalSmoothing.criticalExponent n/p) = -KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingOrder n p := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < p := lt_trans (by norm_num) ((criticalExponent_gt_two hn).trans_le hqp)
  rw [smoothingOrder_of_ge_critical hn hqp]
  unfold KakeyaCritical.Analysis.Fourier.LocalSmoothing.criticalExponent
  have hn0 : (n:ℝ)-1 ≠ 0 := by linarith
  field_simp [hn0, hp.ne']
theorem interpolation_factor_le {C D L h a θ : ℝ} {k : ℕ}
    (hC : 0 < C) (hD : 0 < D) (hL : 1 ≤ L) (hh : 0 < h)
    (_ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (C * L ^ k) ^ θ * (D * h ^ a) ^ (1-θ) ≤
      (C ^ θ * D ^ (1-θ)) * h ^ (a*(1-θ)) * L ^ k := by
  have hL0 : 0 ≤ L := le_trans zero_le_one hL
  rw [Real.mul_rpow hC.le (pow_nonneg hL0 _),
    Real.mul_rpow hD.le (Real.rpow_nonneg hh.le _),
    ← Real.rpow_natCast L k, ← Real.rpow_mul hL0, ← Real.rpow_mul hh.le]
  have hb : L ^ ((k:ℝ)*θ) ≤ L ^ (k:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL (mul_le_of_le_one_right (Nat.cast_nonneg k) hθ1)
  calc
    _ = (C^θ * D^(1-θ)) * h^(a*(1-θ)) * L^((k:ℝ)*θ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
theorem logarithm_weight_one_le {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) :
    1 ≤ 1 + Real.log (1/h) := by
  have hi : 1 ≤ 1/h := (le_div_iff₀ hh).mpr (by simpa using h1)
  linarith [Real.log_nonneg hi]
end KakeyaCritical.Analysis.Fourier.LocalSmoothing.Interpolation
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.LocalSmoothing.Interpolation
theorem frequencyWave_schwartz_bound_extends {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    {p : ℝ} (hp : 1 ≤ p) {A K : ℝ≥0∞} (hA : A ≠ ⊤) (hK : K ≠ ⊤)
    (hkernel : ∀ t ∈ Icc (1 : ℝ) 2, eLpNorm (waveKernel φ h t) 1 volume ≤ K)
    (hsharp : ∀ g : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ => KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 g z.1)
        (.ofReal p) (KakeyaCritical.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤ A * eLpNorm g (.ofReal p) volume)
    {f : Space n → ℂ} (hf : Measurable f) (hi : Integrable f) (hfp : MemLp f (.ofReal p) volume) :
    eLpNorm (fun z : Space n × ℝ => KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1)
      (.ofReal p) (KakeyaCritical.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤ A * eLpNorm f (.ofReal p) volume := by
  apply bound_of_schwartz_dense (KakeyaCritical.Analysis.Fourier.LocalSmoothing.observationMeasure n)
    (fun g z => KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 g z.1)
    (fun g hg hi => (measurable_frequencyWave hφ hs hh hg hi).aestronglyMeasurable)
    (fun g k hg hk z => frequencyHalfWave_add hφ hs hh z.2 hg hk z.1)
    (by simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)
    ENNReal.ofReal_ne_top hA hK hsharp
    (fun g hg hi _ => frequencyWave_spacetime_young hφ hs hh hg hi hp hkernel) hf hi hfp
structure FrequencyEndpoints (n : ℕ) (φ : Space n → ℂ) where
  twoConstant : ℝ
  criticalConstant : ℝ
  infinityConstant : ℝ
  two_pos : 0 < twoConstant
  critical_pos : 0 < criticalConstant
  infinity_pos : 0 < infinityConstant
  two : ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : Space n → ℂ,
    Measurable f → Integrable f → MemLp f 2 volume →
    eLpNorm (fun z : Space n × ℝ => KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1) 2 (KakeyaCritical.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      .ofReal twoConstant * eLpNorm f 2 volume
  critical : ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : Space n → ℂ,
    Measurable f → Integrable f → MemLp f (.ofReal (KakeyaCritical.Analysis.Fourier.LocalSmoothing.criticalExponent n)) volume →
    eLpNorm (fun z : Space n × ℝ => KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1)
      (.ofReal (KakeyaCritical.Analysis.Fourier.LocalSmoothing.criticalExponent n)) (KakeyaCritical.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      .ofReal (criticalConstant * (1 + Real.log (1/h)) ^ (2*n+5)) *
        eLpNorm f (.ofReal (KakeyaCritical.Analysis.Fourier.LocalSmoothing.criticalExponent n)) volume
  infinity : ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : Space n → ℂ,
    Measurable f → Integrable f → ∀ M : ℝ, 0 < M → (∀ x, ‖f x‖ ≤ M) →
    ∀ᵐ z : Space n × ℝ ∂KakeyaCritical.Analysis.Fourier.LocalSmoothing.observationMeasure n, ‖KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1‖ ≤
      (infinityConstant * h ^ (-((n:ℝ)-1)/2)) * M
theorem frequency_endpoints_of_logarithmicRefinement (hlog : KakeyaCritical.Analysis.Fourier.LocalSmoothing.LogarithmicRefinement)
    {n : ℕ} (hn : 2 ≤ n) {φ : Space n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    Nonempty (FrequencyEndpoints n φ) := by
  obtain ⟨A,hA,h2⟩ := frequencyWave_two hφ hs
  obtain ⟨B,hB,hc⟩ := hlog n hn φ hφ hs hz
  obtain ⟨K,hK,hk⟩ := uniform_waveKernel_L1 (by omega : 0 < n) hφ hs hz
  refine ⟨⟨A,B,K,hA,hB,hK,?_,?_,?_⟩⟩
  · intro h hh h1 f hf hi hp
    have H := frequencyWave_schwartz_bound_extends hφ.continuous hs hh
      (p := 2) (by norm_num) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      (hk h hh h1) (fun g => by simpa using (h2 h hh g).2) hf hi (by simpa using hp)
    simpa using H
  · intro h hh h1 f hf hi hp
    exact frequencyWave_schwartz_bound_extends hφ.continuous hs hh
      (by linarith [criticalExponent_gt_two hn]) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      (hk h hh h1) (fun g => (hc h hh h1 g).2) hf hi hp
  · intro h hh h1 f hf hi M hM hb
    exact frequencyWave_ae_bounded hφ.continuous hs hh hi hM.le
      (mul_nonneg hK.le (Real.rpow_nonneg hh.le _)) (hk h hh h1) hb
end KakeyaCritical.Analysis.Fourier.LocalSmoothing.Interpolation
end
end
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.LocalSmoothing.Interpolation
def infinityInterpolationConstant (q p : ℝ) : ℝ≥0∞ :=
  2 * (.ofReal (p / (p - q))) ^ (1 / p)
theorem infinityInterpolationConstant_ne_top {q p : ℝ} (hp : 0 < p) :
    infinityInterpolationConstant q p ≠ ⊤ := by
  exact ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg
    (by positivity) ENNReal.ofReal_ne_top)
theorem operator_finite_infinity_bound
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y)
    (T : (X → ℂ) → Y → ℂ)
    (hTm : ∀ g, Measurable g → Integrable g μ → Measurable (T g))
    (hadd : ∀ g h, Integrable g μ → Integrable h μ → ∀ y,
      T (fun x => g x + h x) y = T g y + T h y)
    {q p A B : ℝ} (hq : 0 < q) (hqp : q < p) (hA : 0 < A) (hB : 0 < B)
    (hbound : ∀ g, Measurable g → Integrable g μ → MemLp g (.ofReal q) μ →
      eLpNorm (T g) (.ofReal q) ν ≤ .ofReal A * eLpNorm g (.ofReal q) μ)
    (hinf : ∀ g, Measurable g → Integrable g μ → ∀ t : ℝ, 0 < t →
      (∀ x, ‖g x‖ ≤ t) → ∀ᵐ y ∂ν, ‖T g y‖ ≤ B * t)
    {f : X → ℂ} (hf : Measurable f) (hfi : Integrable f μ) (hfq : MemLp f (.ofReal q) μ) :
    eLpNorm (T f) (.ofReal p) ν ≤ infinityInterpolationConstant q p *
      .ofReal (A ^ (q / p) * B ^ (1 - q / p)) * eLpNorm f (.ofReal p) μ := by
  let S : (X → ℂ) → Y → ℂ := fun g => B⁻¹ • T g
  have hSm : ∀ g, Measurable g → Integrable g μ → Measurable (S g) :=
    fun g hg hi => (hTm g hg hi).const_smul _
  have hSa : ∀ g h, Integrable g μ → Integrable h μ → ∀ y,
      S (fun x => g x + h x) y = S g y + S h y := by
    intro g h hg hh y
    change B⁻¹ • T (fun x => g x + h x) y = B⁻¹ • T g y + B⁻¹ • T h y
    rw [hadd g h hg hh, smul_add]
  have hSb : ∀ g, Measurable g → Integrable g μ → MemLp g (.ofReal q) μ →
      (∫⁻ y, ‖S g y‖ₑ ^ q ∂ν) ≤ (.ofReal (B⁻¹ * A)) ^ q * ∫⁻ x, ‖g x‖ₑ ^ q ∂μ := by
    intro g hg hi hqg
    apply moment_le_of_norm_le μ ν hg (hSm g hg hi) hq
    have H := norm_real_normalized_le ν (T g) (.ofReal q) hB (hbound g hg hi hqg)
    simpa only [S, ENNReal.ofReal_mul (inv_nonneg.mpr hB.le),
      ENNReal.ofReal_inv_of_pos hB] using H
  have hSi : ∀ g, Measurable g → Integrable g μ → ∀ t : ℝ, 0 < t →
      (∀ x, ‖g x‖ ≤ t) → ∀ᵐ y ∂ν, ‖S g y‖ ≤ t := by
    intro g hg hi t ht hb
    filter_upwards [hinf g hg hi t ht hb] with y hy
    change ‖B⁻¹ • T g y‖ ≤ t
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hB)]
    calc
      _ ≤ B⁻¹ * (B * t) := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hB.le)
      _ = t := by field_simp
  have H := operator_infinity_moment_bound μ ν S hSm hSa hq hqp hSb hSi hf hfi hfq
  rw [norm_restore_real_scale ν (T f) (.ofReal p) hB]
  refine (mul_le_mul' (le_refl (.ofReal B)) H).trans_eq ?_
  have hp : 0 < p := hq.trans hqp
  have hc : B * (B⁻¹ * A) ^ (q / p) = A ^ (q / p) * B ^ (1 - q / p) := by
    rw [Real.mul_rpow (inv_nonneg.mpr hB.le) hA.le, Real.inv_rpow hB.le,
      Real.rpow_sub hB]
    simp only [Real.rpow_one]
    ring
  rw [ENNReal.mul_rpow_of_nonneg _ _ (show 0 ≤ 1 / p by positivity),
    ← ENNReal.rpow_mul]
  rw [show q * (1 / p) = q / p by ring]
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (inv_nonneg.mpr hB.le) hA.le)
    (div_nonneg hq.le hp.le)]
  unfold infinityInterpolationConstant
  rw [show .ofReal B * (2 * (.ofReal ((B⁻¹ * A) ^ (q / p)) *
      (.ofReal (p / (p - q))) ^ (1 / p)) * eLpNorm f (.ofReal p) μ) =
      (2 * (.ofReal (p / (p - q))) ^ (1 / p)) *
        (.ofReal B * .ofReal ((B⁻¹ * A) ^ (q / p))) * eLpNorm f (.ofReal p) μ by ring]
  rw [← ENNReal.ofReal_mul hB.le, hc]
end KakeyaCritical.Analysis.Fourier.LocalSmoothing.Interpolation
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.LocalSmoothing.Interpolation
theorem finite_constant_majorant {A : ℝ≥0∞} (hA : A ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ A ≤ .ofReal C := by
  refine ⟨A.toReal+1,by positivity,?_⟩
  calc
    A = .ofReal A.toReal := (ENNReal.ofReal_toReal hA).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
theorem frequency_bound_below_critical {n : ℕ} (hn : 2 ≤ n) {φ : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) (E : FrequencyEndpoints n φ)
    {p : ℝ} (hp : 2 < p) (hpq : p < KakeyaCritical.Analysis.Fourier.LocalSmoothing.criticalExponent n) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ => KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1)
        (.ofReal p) (KakeyaCritical.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      .ofReal (C * h ^ (-KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingOrder n p) * (1+Real.log (1/h)) ^ (2*n+5)) *
        eLpNorm f (.ofReal p) volume := by
  obtain ⟨D,hD,hKD⟩ := finite_constant_majorant
    (finiteInterpolationConstant_ne_top (q₀ := 2) (q₁ := KakeyaCritical.Analysis.Fourier.LocalSmoothing.criticalExponent n) (by linarith : 0 < p))
  refine ⟨D*(E.twoConstant+E.criticalConstant),mul_pos hD (add_pos E.two_pos E.critical_pos),?_⟩
  intro h hh h1 f
  let L := 1+Real.log (1/h)
  have hL : 1 ≤ L := logarithm_weight_one_le hh h1
  have hpow : 1 ≤ L ^ (2*n+5) := one_le_pow₀ hL
  have hpw : 0 < L ^ (2*n+5) := lt_of_lt_of_le zero_lt_one hpow
  let M := (E.twoConstant+E.criticalConstant)*L^(2*n+5)
  have hM : 0 < M := mul_pos (add_pos E.two_pos E.critical_pos) hpw
  have h2M : E.twoConstant ≤ M := by
    calc
      _ ≤ E.twoConstant+E.criticalConstant := le_add_of_nonneg_right E.critical_pos.le
      _ ≤ M := le_mul_of_one_le_right (add_pos E.two_pos E.critical_pos).le hpow
  have hcM : E.criticalConstant*L^(2*n+5) ≤ M :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left E.two_pos.le) hpw.le
  have H := operator_common_endpoint_bound volume (KakeyaCritical.Analysis.Fourier.LocalSmoothing.observationMeasure n)
    (fun g z => KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 g z.1)
    (fun g hg hi => measurable_frequencyWave hφ hs hh hg hi)
    (fun g k hg hk z => frequencyHalfWave_add hφ hs hh z.2 hg hk z.1)
    (by norm_num : (0:ℝ)<2) hp hpq hM
    (fun g hg hi h2 _ => by
      have H2 := E.two h hh h1 g hg hi (by simpa using h2)
      exact (by simpa using H2 : eLpNorm (fun z : Space n × ℝ => frequencyHalfWave φ h z.2 g z.1)
        (.ofReal 2) (observationMeasure n) ≤ .ofReal E.twoConstant * eLpNorm g (.ofReal 2) volume).trans
          (mul_le_mul' (ENNReal.ofReal_le_ofReal h2M) le_rfl))
    (fun g hg hi _ hq => (E.critical h hh h1 g hg hi hq).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hcM) le_rfl))
    f.continuous.measurable f.integrable (f.memLp _ volume) (f.memLp _ volume)
  have hcoef : finiteInterpolationConstant 2 p (KakeyaCritical.Analysis.Fourier.LocalSmoothing.criticalExponent n) * .ofReal M ≤
      .ofReal (D*(E.twoConstant+E.criticalConstant)*L^(2*n+5)) := by
    calc
      _ ≤ ENNReal.ofReal D * ENNReal.ofReal M := mul_le_mul' hKD le_rfl
      _ = _ := by rw [← ENNReal.ofReal_mul hD.le]; congr 1; dsimp [M]; ring
  have H' := H.trans (mul_le_mul' hcoef le_rfl)
  simpa only [smoothingOrder_of_le_critical hn (by linarith) hpq.le,
    neg_zero, Real.rpow_zero, mul_one, L] using H'
theorem frequency_bound_above_critical {n : ℕ} (hn : 2 ≤ n) {φ : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) (E : FrequencyEndpoints n φ)
    {p : ℝ} (hqp : KakeyaCritical.Analysis.Fourier.LocalSmoothing.criticalExponent n < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ => KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1)
        (.ofReal p) (KakeyaCritical.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      .ofReal (C * h ^ (-KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingOrder n p) * (1+Real.log (1/h)) ^ (2*n+5)) *
        eLpNorm f (.ofReal p) volume := by
  have hq : 0 < KakeyaCritical.Analysis.Fourier.LocalSmoothing.criticalExponent n := lt_trans (by norm_num) (criticalExponent_gt_two hn)
  have hp : 0 < p := hq.trans hqp
  let θ := KakeyaCritical.Analysis.Fourier.LocalSmoothing.criticalExponent n/p
  have ht : 0 ≤ θ := div_nonneg hq.le hp.le
  have ht1 : θ ≤ 1 := (div_le_one hp).mpr hqp.le
  obtain ⟨D,hD,hKD⟩ := finite_constant_majorant (infinityInterpolationConstant_ne_top (q := KakeyaCritical.Analysis.Fourier.LocalSmoothing.criticalExponent n) hp)
  let C := D * (E.criticalConstant^θ * E.infinityConstant^(1-θ))
  have hC : 0 < C := mul_pos hD (mul_pos (Real.rpow_pos_of_pos E.critical_pos _)
    (Real.rpow_pos_of_pos E.infinity_pos _))
  refine ⟨C,hC,?_⟩
  intro h hh h1 f
  let L := 1+Real.log (1/h)
  have hL : 1 ≤ L := logarithm_weight_one_le hh h1
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have H := operator_finite_infinity_bound volume (KakeyaCritical.Analysis.Fourier.LocalSmoothing.observationMeasure n)
    (fun g z => KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 g z.1)
    (fun g hg hi => measurable_frequencyWave hφ hs hh hg hi)
    (fun g k hg hk z => frequencyHalfWave_add hφ hs hh z.2 hg hk z.1)
    hq hqp (mul_pos E.critical_pos (pow_pos hLp _))
    (mul_pos E.infinity_pos (Real.rpow_pos_of_pos hh _))
    (fun g hg hi hqg => E.critical h hh h1 g hg hi hqg)
    (fun g hg hi M hM hb => E.infinity h hh h1 g hg hi M hM hb)
    f.continuous.measurable f.integrable (f.memLp _ volume)
  have hb := interpolation_factor_le (a := -((n:ℝ)-1)/2) (k := 2*n+5)
    E.critical_pos E.infinity_pos hL hh ht ht1
  rw [high_frequency_exponent hn hqp.le] at hb
  have hc : infinityInterpolationConstant (KakeyaCritical.Analysis.Fourier.LocalSmoothing.criticalExponent n) p *
      .ofReal ((E.criticalConstant*L^(2*n+5))^θ *
        (E.infinityConstant*h^(-((n:ℝ)-1)/2))^(1-θ)) ≤
      .ofReal (C*h^(-KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingOrder n p)*L^(2*n+5)) := by
    calc
      _ ≤ .ofReal D * .ofReal ((E.criticalConstant^θ*E.infinityConstant^(1-θ))*
          h^(-KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingOrder n p)*L^(2*n+5)) := mul_le_mul' hKD (ENNReal.ofReal_le_ofReal hb)
      _ = _ := by rw [← ENNReal.ofReal_mul hD.le]; congr 1; dsimp [C]; ring
  exact H.trans (mul_le_mul' hc le_rfl)
end KakeyaCritical.Analysis.Fourier.LocalSmoothing.Interpolation
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.LocalSmoothing.Interpolation
theorem frequency_bound_of_logarithmicRefinement (hlog : KakeyaCritical.Analysis.Fourier.LocalSmoothing.LogarithmicRefinement)
    {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 2 ≤ p) {φ : Space n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (fun z : Space n × ℝ => KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1)
        (.ofReal p) (KakeyaCritical.Analysis.Fourier.LocalSmoothing.observationMeasure n) ∧
      eLpNorm (fun z : Space n × ℝ => KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1)
        (.ofReal p) (KakeyaCritical.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      .ofReal (C * h ^ (-KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingOrder n p) * (1+Real.log (1/h)) ^ (2*n+5)) *
        eLpNorm f (.ofReal p) volume := by
  obtain ⟨E⟩ := frequency_endpoints_of_logarithmicRefinement hlog hn hφ hs hz
  have Hb : ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ => KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1)
        (.ofReal p) (KakeyaCritical.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      .ofReal (C * h ^ (-KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingOrder n p) * (1+Real.log (1/h)) ^ (2*n+5)) *
        eLpNorm f (.ofReal p) volume := by
    rcases eq_or_lt_of_le hp with rfl | hp
    · refine ⟨E.twoConstant,E.two_pos,?_⟩
      intro h hh h1 f
      have H := E.two h hh h1 f f.continuous.measurable f.integrable (f.memLp _ volume)
      have hweight : 1 ≤ (1+Real.log (1/h))^(2*n+5) := one_le_pow₀ (logarithm_weight_one_le hh h1)
      have hc : E.twoConstant ≤ E.twoConstant*(1+Real.log (1/h))^(2*n+5) :=
        le_mul_of_one_le_right E.two_pos.le hweight
      simpa only [ENNReal.ofReal_ofNat,KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingOrder_two,neg_zero,Real.rpow_zero,mul_one] using
        H.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hc) le_rfl)
    · rcases lt_trichotomy p (KakeyaCritical.Analysis.Fourier.LocalSmoothing.criticalExponent n) with hpq | rfl | hqp
      · exact frequency_bound_below_critical hn hφ.continuous hs E hp hpq
      · refine ⟨E.criticalConstant,E.critical_pos,?_⟩
        intro h hh h1 f
        simpa only [smoothingOrder_of_le_critical hn (by linarith [criticalExponent_gt_two hn]) le_rfl,
          neg_zero,Real.rpow_zero,mul_one] using
          E.critical h hh h1 f f.continuous.measurable f.integrable (f.memLp _ volume)
      · exact frequency_bound_above_critical hn hφ.continuous hs E hqp
  obtain ⟨C,hC,hb⟩ := Hb
  refine ⟨C,hC,?_⟩
  intro h hh h1 f
  have H := hb h hh h1 f
  refine ⟨⟨(measurable_frequencyWave hφ.continuous hs hh f.continuous.measurable f.integrable).aestronglyMeasurable,H.trans_lt ?_⟩,H⟩
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp _ volume).eLpNorm_lt_top
end KakeyaCritical.Analysis.Fourier.LocalSmoothing.Interpolation
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.LocalSmoothing.Interpolation
def unweightedCutoff {n : ℕ} (χ : Space n → ℂ) (m : Space n → ℝ) (ξ : Space n) : ℂ :=
  (m ξ)⁻¹ • χ ξ
theorem contDiff_unweightedCutoff {n : ℕ} {χ : Space n → ℂ} {m : Space n → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hm : m.HasTemperateGrowth) (hne : ∀ ξ, m ξ ≠ 0) :
    ContDiff ℝ ∞ (unweightedCutoff χ m) := by
  exact (hm.1.inv hne).smul hχ
theorem hasCompactSupport_unweightedCutoff {n : ℕ} {χ : Space n → ℂ} (m : Space n → ℝ)
    (hχ : HasCompactSupport χ) : HasCompactSupport (unweightedCutoff χ m) := by
  simpa only [unweightedCutoff, Pi.smul_apply] using!
    (hχ.smul_left (f := fun ξ : Space n => (m ξ)⁻¹))
theorem frequencyHalfWave_unweight {n : ℕ} (χ : Space n → ℂ) {m : Space n → ℝ}
    (hm : m.HasTemperateGrowth) (hne : ∀ ξ, m ξ ≠ 0)
    (f : SchwartzMap (Space n) ℂ) (t : ℝ) :
    KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave (unweightedCutoff χ m) 1 t (KakeyaCritical.Analysis.Fourier.BesselPotential.angularSchwartzMultiplier m f) =
      KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave χ 1 t f := by
  unfold KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave
  congr 1
  funext ξ
  rw [KakeyaCritical.Analysis.Fourier.BesselPotential.angularFourier_angularSchwartzMultiplier hm]
  simp only [one_smul, unweightedCutoff, Complex.real_smul, Complex.ofReal_inv]
  have hc : (m ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hne ξ)
  field_simp
end KakeyaCritical.Analysis.Fourier.LocalSmoothing.Interpolation
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.LocalSmoothing.Interpolation
theorem fixedFrequency_weighted_bound_of_kernel {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {m : Space n → ℝ} (hm : m.HasTemperateGrowth) (hne : ∀ ξ, m ξ ≠ 0)
    (hkernel : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (1 : ℝ) 2,
      eLpNorm (waveKernel (unweightedCutoff χ m) 1 t) 1 volume ≤ .ofReal C) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ => KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave χ 1 z.2 f z.1)
        (.ofReal p) (KakeyaCritical.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤ .ofReal C *
          eLpNorm (KakeyaCritical.Analysis.Fourier.BesselPotential.angularSchwartzMultiplier m f) (.ofReal p) volume := by
  have hd := contDiff_unweightedCutoff hχ hm hne
  have hs := hasCompactSupport_unweightedCutoff m hc
  obtain ⟨C,hC,hkernel⟩ := hkernel
  refine ⟨C,hC,?_⟩
  intro f
  have H := frequencyWave_spacetime_young hd.continuous hs (by norm_num : (0:ℝ)<1)
    (KakeyaCritical.Analysis.Fourier.BesselPotential.angularSchwartzMultiplier m f).continuous.measurable
    (KakeyaCritical.Analysis.Fourier.BesselPotential.angularSchwartzMultiplier m f).integrable hp hkernel
  simpa only [frequencyHalfWave_unweight χ hm hne f] using H
theorem lowFrequency_bessel_bound_of_kernel {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (σ : ℝ)
    (hkernel : ∀ χ : Space n → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (1 : ℝ) 2,
        eLpNorm (waveKernel χ 1 t) 1 volume ≤ .ofReal C) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ => KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff 1 z.2 f z.1)
        (.ofReal p) (KakeyaCritical.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      .ofReal C * eLpNorm (KakeyaCritical.Analysis.Fourier.LocalSmoothing.besselPotential σ f) (.ofReal p) volume := by
  have hm := Function.hasTemperateGrowth_one_add_norm_sq_rpow (Space n) (σ/2)
  have hne (ξ : Space n) : (1+‖ξ‖^2)^(σ/2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hχ := KakeyaCritical.Analysis.Fourier.LocalSmoothing.contDiff_smoothingLowCutoff n
  have hc := KakeyaCritical.Analysis.Fourier.LocalSmoothing.hasCompactSupport_smoothingLowCutoff n
  obtain ⟨C,hC,hb⟩ := fixedFrequency_weighted_bound_of_kernel hp hχ hc hm hne
    (hkernel _ (contDiff_unweightedCutoff hχ hm hne) (hasCompactSupport_unweightedCutoff _ hc))
  refine ⟨C,hC,?_⟩
  intro f
  have H := hb f
  change _ ≤ .ofReal C * eLpNorm (KakeyaCritical.Analysis.Fourier.BesselPotential.besselPotentialSchwartz σ f) (.ofReal p) volume at H
  simpa only [KakeyaCritical.Analysis.Fourier.BesselPotential.besselPotentialSchwartz_eq] using H
end KakeyaCritical.Analysis.Fourier.LocalSmoothing.Interpolation
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.WavePackets
open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal
theorem contDiff_exp_dslope : ContDiff ℝ ∞ (dslope Complex.exp 0) := by
  have H : ContDiff ℂ ∞ (dslope Complex.exp 0) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z = 0
    · subst z
      obtain ⟨p,hp⟩ := (analyticAt_cexp : AnalyticAt ℂ Complex.exp 0)
      exact hp.has_fpower_series_dslope_fslope.analyticAt.contDiffAt
    · apply ContDiffAt.congr_of_eventuallyEq _ (dslope_eventuallyEq_slope_of_ne Complex.exp hz)
      change ContDiffAt ℂ ∞ (fun x : ℂ => (x-0)⁻¹ • (Complex.exp x-Complex.exp 0)) z
      simpa only [sub_zero, smul_eq_mul] using!
        (contDiffAt_id.inv hz).smul
          (Complex.contDiff_exp.contDiffAt.sub (contDiffAt_const (c := Complex.exp 0)))
  exact H.restrict_scalars ℝ
def lowWaveFamily {n : ℕ} (b χ : Space n → ℂ)
    (p : (ℝ × ℝ) × Space n) : ℂ :=
  b p.2 * χ (p.1.2 • p.2) * (-Complex.I * (p.1.1 * ‖p.2‖ : ℝ)) *
    dslope Complex.exp 0 (-Complex.I * (p.1.1 * p.1.2 * ‖p.2‖ : ℝ))
theorem lowWaveFamily_identity {n : ℕ} (b χ : Space n → ℂ)
    (T r : ℝ) (ξ : Space n) :
    (r : ℂ) * lowWaveFamily b χ ((T,r),ξ) =
      b ξ * χ (r • ξ) * (Complex.exp (-Complex.I * (T*r*‖ξ‖ : ℝ)) - 1) := by
  have h := sub_smul_dslope Complex.exp (0 : ℂ) (-Complex.I * (T*r*‖ξ‖ : ℝ))
  simp only [sub_zero, smul_eq_mul, Complex.exp_zero] at h
  unfold lowWaveFamily
  rw [← h]
  push_cast
  ring
theorem contDiff_lowWaveFamily {n : ℕ} {b χ : Space n → ℂ}
    (hb : ContDiff ℝ ∞ b) (hχ : ContDiff ℝ ∞ χ) (hz : 0 ∉ tsupport b) :
    ContDiff ℝ ∞ (lowWaveFamily b χ) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p.2 = 0
  · have he := (notMem_tsupport_iff_eventuallyEq.mp (hp ▸ hz)).comp_tendsto
      (continuous_snd.continuousAt : ContinuousAt (fun q : (ℝ × ℝ) × Space n => q.2) p)
    apply (contDiffAt_const : ContDiffAt ℝ ∞
      (fun _ : (ℝ × ℝ) × Space n => (0 : ℂ)) p).congr_of_eventuallyEq
    filter_upwards [he] with q hq
    change b q.2 = 0 at hq
    simp only [lowWaveFamily,hq,zero_mul]
  · have hnorm := (contDiffAt_snd : ContDiffAt ℝ ∞
        (fun q : (ℝ × ℝ) × Space n => q.2) p).norm ℝ hp
    have hsmall : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × Space n =>
        -Complex.I * (q.1.1*q.1.2*‖q.2‖ : ℝ)) p :=
      contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp p
        ((contDiffAt_fst.fst.mul contDiffAt_fst.snd).mul hnorm))
    have hlarge : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × Space n =>
        -Complex.I * (q.1.1*‖q.2‖ : ℝ)) p :=
      contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp p
        (contDiffAt_fst.fst.mul hnorm))
    exact (((hb.comp contDiff_snd).contDiffAt.mul
      (hχ.comp (contDiff_fst.snd.smul contDiff_snd)).contDiffAt).mul hlarge).mul
      (contDiff_exp_dslope.contDiffAt.comp p hsmall)
theorem lowWaveFamily_support {n : ℕ} (b χ : Space n → ℂ) :
    tsupport (lowWaveFamily b χ) ⊆ univ ×ˢ tsupport b := by
  intro p hp
  have hsub : tsupport (lowWaveFamily b χ) ⊆ tsupport (fun q : (ℝ × ℝ) × Space n => b q.2) := by
    unfold lowWaveFamily
    exact tsupport_mul_subset_left.trans (tsupport_mul_subset_left.trans tsupport_mul_subset_left)
  exact ⟨mem_univ _,tsupport_comp_subset_preimage b continuous_snd (hsub hp)⟩
end KakeyaCritical.Analysis.Fourier.WavePackets
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.WavePackets
open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal
def lowWaveAnnulus {n : ℕ} (b χ : Space n → ℂ) (r T : ℝ) (ξ : Space n) : ℂ :=
  b (r⁻¹ • ξ) * χ ξ * (Complex.exp (-Complex.I * (T*‖ξ‖ : ℝ)) - 1)
theorem lowWaveAnnulus_eq_dilate {n : ℕ} (b χ : Space n → ℂ)
    {r : ℝ} (hr : 0 < r) (T : ℝ) :
    lowWaveAnnulus b χ r T = fun ξ => r • lowWaveFamily b χ ((T,r),r⁻¹ • ξ) := by
  funext ξ
  rw [Complex.real_smul,lowWaveFamily_identity]
  simp only [smul_inv_smul₀ hr.ne',norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr),lowWaveAnnulus]
  congr 3
  field_simp
theorem uniform_lowWaveAnnulus_kernel {n : ℕ} {b χ : Space n → ℂ}
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) (hz : 0 ∉ tsupport b)
    (hχ : ContDiff ℝ ∞ χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ T ∈ Icc (1 : ℝ) 2,
      eLpNorm (KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse (lowWaveAnnulus b χ r T)) 1 volume ≤ ENNReal.ofReal (r*C) := by
  obtain ⟨C,hC,hbound⟩ := KakeyaCritical.Analysis.Fourier.BochnerRiesz.uniform_angularInverse_L1
    (isCompact_Icc.prod isCompact_Icc) hc (contDiff_lowWaveFamily hb hχ hz)
    (lowWaveFamily_support b χ)
  refine ⟨C,hC,?_⟩
  intro r hr hr1 T hT
  have hi : Integrable (fun ξ => lowWaveFamily b χ ((T,r),ξ)) := by
    apply ((contDiff_lowWaveFamily hb hχ hz).continuous.comp
      (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    apply hc.of_isClosed_subset (isClosed_tsupport _)
    intro ξ hξ
    exact ((lowWaveFamily_support b χ) (tsupport_comp_subset_preimage _
      (continuous_const.prodMk continuous_id) hξ)).2
  have he : KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse (lowWaveAnnulus b χ r T) = fun x =>
      r • KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => lowWaveFamily b χ ((T,r),r⁻¹ • ξ)) x := by
    rw [lowWaveAnnulus_eq_dilate b χ hr T]
    exact funext (KakeyaCritical.Analysis.Fourier.BochnerRiesz.angularInverse_smul_real r _)
  rw [he]
  change eLpNorm (r • (KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => lowWaveFamily b χ ((T,r),r⁻¹ • ξ))))
    1 volume ≤ _
  rw [eLpNorm_const_smul,Real.enorm_eq_ofReal hr.le,
    KakeyaCritical.Analysis.Fourier.BochnerRiesz.eLpNorm_angularInverse_dilate_one hi (inv_pos.mpr hr),
    ENNReal.ofReal_mul hr.le]
  exact mul_le_mul' le_rfl (hbound (T,r) ⟨hT,hr.le,hr1⟩).2
end KakeyaCritical.Analysis.Fourier.WavePackets
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.WavePackets
open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal
def inwardAnnulus {n : ℕ} (ξ : Space n) : ℂ := KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingAnnularCutoff ((2:ℝ) • ξ)
theorem inwardAnnulus_eq {n : ℕ} (ξ : Space n) :
    inwardAnnulus ξ = KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ξ-KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ((2:ℝ) • ξ) := by
  simp [inwardAnnulus,KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingAnnularCutoff,smul_smul]
theorem contDiff_inwardAnnulus (n : ℕ) : ContDiff ℝ ∞ (@inwardAnnulus n) :=
  (KakeyaCritical.Analysis.Fourier.LocalSmoothing.contDiff_smoothingAnnularCutoff n).comp (contDiff_id.const_smul _)
theorem hasCompactSupport_inwardAnnulus (n : ℕ) : HasCompactSupport (@inwardAnnulus n) :=
  (KakeyaCritical.Analysis.Fourier.LocalSmoothing.hasCompactSupport_smoothingAnnularCutoff n).comp_smul (by norm_num)
theorem zero_notMem_tsupport_inwardAnnulus (n : ℕ) :
    (0 : Space n) ∉ tsupport inwardAnnulus := by
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [Metric.ball_mem_nhds (0 : Space n) (by norm_num : (0:ℝ)<1/2)] with ξ hξ
  have hn : ‖ξ‖ < 1/2 := by simpa only [Metric.mem_ball,dist_zero_right] using hξ
  change KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingAnnularCutoff ((2:ℝ) • ξ) = 0
  apply KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingAnnularCutoff_eq_zero
  rw [norm_smul]
  norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith
def lowRemainder {n : ℕ} (χ : Space n → ℂ) (T : ℝ) (ξ : Space n) : ℂ :=
  χ ξ * (Complex.exp (-Complex.I * (T*‖ξ‖ : ℝ))-1) * KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ξ
theorem lowWaveAnnulus_sum {n : ℕ} (χ : Space n → ℂ) (T : ℝ) (N : ℕ) (ξ : Space n) :
    ∑ k ∈ Finset.range N, lowWaveAnnulus inwardAnnulus χ (KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale k) T ξ =
      χ ξ * (Complex.exp (-Complex.I * (T*‖ξ‖ : ℝ))-1) *
        (KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ξ-KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ((2:ℝ)^N • ξ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ,ih]
      simp only [lowWaveAnnulus,inwardAnnulus_eq,KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale,inv_pow,inv_inv,
        smul_smul,pow_succ]
      ring_nf
theorem eventually_smoothingLowCutoff_inward_zero {n : ℕ} {ξ : Space n} (hξ : ξ ≠ 0) :
    ∀ᶠ N : ℕ in atTop, KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ((2:ℝ)^N • ξ) = 0 := by
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hg : Tendsto (fun N : ℕ => (2:ℝ)^N*‖ξ‖) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const hn
  filter_upwards [hg.eventually (eventually_ge_atTop (16:ℝ))] with N hN
  unfold KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff
  rw [(KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingLowBump n).zero_of_le_dist]
  · simp
  · simpa only [KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingLowBump,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤2) N)] using hN
theorem tendsto_lowWaveAnnulus_sum {n : ℕ} (χ : Space n → ℂ) (T : ℝ) (ξ : Space n) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N,
      lowWaveAnnulus inwardAnnulus χ (KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale k) T ξ)
      atTop (𝓝 (lowRemainder χ T ξ)) := by
  simp only [lowWaveAnnulus_sum]
  by_cases hξ : ξ = 0
  · subst ξ
    simp [lowRemainder]
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_smoothingLowCutoff_inward_zero hξ] with N hN
    simp only [lowRemainder,hN,sub_zero]
theorem norm_lowWaveAnnulus_sum_le {n : ℕ} (χ : Space n → ℂ) (T : ℝ) (N : ℕ) (ξ : Space n) :
    ‖∑ k ∈ Finset.range N,lowWaveAnnulus inwardAnnulus χ (KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale k) T ξ‖ ≤
      4*‖χ ξ‖ := by
  rw [lowWaveAnnulus_sum,norm_mul,norm_mul]
  have he : ‖Complex.exp (-Complex.I * (T*‖ξ‖ : ℝ))-1‖ ≤ 2 := by
    have H := norm_sub_le (Complex.exp (-Complex.I * (T*‖ξ‖ : ℝ))) (1:ℂ)
    norm_num [Complex.norm_exp] at H
    simpa only [Complex.ofReal_mul,neg_mul] using H
  have hl : ‖KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ξ-KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ((2:ℝ)^N • ξ)‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [KakeyaCritical.Analysis.Fourier.LocalSmoothing.norm_smoothingLowCutoff_le_one ξ,
      KakeyaCritical.Analysis.Fourier.LocalSmoothing.norm_smoothingLowCutoff_le_one ((2:ℝ)^N • ξ)])
  calc
    _ ≤ (‖χ ξ‖*2)*2 := mul_le_mul
      (mul_le_mul_of_nonneg_left he (norm_nonneg _)) hl (norm_nonneg _) (by positivity)
    _ = _ := by ring
end KakeyaCritical.Analysis.Fourier.WavePackets
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.WavePackets
open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal
theorem continuous_lowWaveAnnulus {n : ℕ} {b χ : Space n → ℂ}
    (hb : Continuous b) (hχ : Continuous χ) (r T : ℝ) :
    Continuous (lowWaveAnnulus b χ r T) := by
  unfold lowWaveAnnulus
  fun_prop
theorem integrable_lowWaveAnnulus {n : ℕ} {b χ : Space n → ℂ}
    (hb : Continuous b) (hχ : Continuous χ) (hc : HasCompactSupport χ) (r T : ℝ) :
    Integrable (lowWaveAnnulus b χ r T) := by
  apply (continuous_lowWaveAnnulus hb hχ r T).integrable_of_hasCompactSupport
  exact (hc.mul_left).mul_right
theorem angularInverse_finset_sum {n : ℕ} {I : Type*} (s : Finset I)
    (f : I → Space n → ℂ) (hf : ∀ i ∈ s, Integrable (f i)) :
    KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => ∑ i ∈ s,f i ξ) = fun x => ∑ i ∈ s, KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse (f i) x := by
  funext x
  simp only [KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse,Finset.mul_sum,integral_finsetSum s
    (fun i hi => KakeyaCritical.Analysis.Fourier.LocalSmoothing.integrable_angularKernel_mul (hf i hi) x),Finset.smul_sum]
theorem integrable_lowRemainder {n : ℕ} {χ : Space n → ℂ}
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (T : ℝ) :
    Integrable (lowRemainder χ T) := by
  apply Continuous.integrable_of_hasCompactSupport
  · unfold lowRemainder
    have := (KakeyaCritical.Analysis.Fourier.LocalSmoothing.contDiff_smoothingLowCutoff n).continuous
    fun_prop
  · exact hc.mul_right.mul_right
theorem tendsto_angularInverse_low_sum {n : ℕ} {χ : Space n → ℂ}
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (T : ℝ) (x : Space n) :
    Tendsto (fun N : ℕ => KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => ∑ k ∈ Finset.range N,
      lowWaveAnnulus inwardAnnulus χ (KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale k) T ξ) x)
      atTop (𝓝 (KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse (lowRemainder χ T) x)) := by
  unfold KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse
  apply Tendsto.const_smul
  apply tendsto_integral_of_dominated_convergence (fun ξ => 4*‖χ ξ‖)
  · intro N
    apply (KakeyaCritical.Analysis.Fourier.LocalSmoothing.integrable_angularKernel_mul _ x).aestronglyMeasurable
    exact integrable_finsetSum _ (fun k _ => integrable_lowWaveAnnulus
      (contDiff_inwardAnnulus n).continuous hχ hc _ T)
  · exact (hχ.integrable_of_hasCompactSupport hc).norm.const_mul 4
  · intro N
    filter_upwards [] with ξ
    simpa [norm_mul,Complex.norm_exp] using norm_lowWaveAnnulus_sum_le χ T N ξ
  · filter_upwards [] with ξ
    exact tendsto_const_nhds.mul (tendsto_lowWaveAnnulus_sum χ T ξ)
theorem uniform_lowRemainder_kernel {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ Icc (1:ℝ) 2,
      eLpNorm (KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse (lowRemainder χ T)) 1 volume ≤ ENNReal.ofReal C := by
  obtain ⟨C,hC,hbound⟩ := uniform_lowWaveAnnulus_kernel
    (contDiff_inwardAnnulus n) (hasCompactSupport_inwardAnnulus n)
    (zero_notMem_tsupport_inwardAnnulus n) hχ
  refine ⟨2*C,mul_nonneg (by norm_num) hC,?_⟩
  intro T hT
  let f : ℕ → Space n → ℂ := fun k => lowWaveAnnulus inwardAnnulus χ (KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale k) T
  have hi (k : ℕ) : Integrable (f k) := integrable_lowWaveAnnulus
    (contDiff_inwardAnnulus n).continuous hχ.continuous hc _ T
  have hsum (N : ℕ) : (∑ k ∈ Finset.range N,KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale k) ≤ 2 := by
    have ht : (∑ k ∈ Finset.range N,KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale k) = 2*(1-KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale N) := by
      induction N with
      | zero => simp [KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale]
      | succ N ih => rw [Finset.sum_range_succ,ih,KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale_succ]; ring
    rw [ht]
    linarith [KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale_pos N]
  have hpartial (N : ℕ) :
      eLpNorm (KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => ∑ k ∈ Finset.range N,f k ξ)) 1 volume ≤
        ENNReal.ofReal (2*C) := by
    rw [angularInverse_finset_sum _ f (fun k _ => hi k)]
    calc
      _ ≤ ∑ k ∈ Finset.range N,eLpNorm (KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse (f k)) 1 volume := by
        simpa only [Finset.sum_fn] using
          (eLpNorm_sum_le (s := Finset.range N) (f := fun k => KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse (f k)) (fun k _ => (KakeyaCritical.Analysis.Fourier.BochnerRiesz.continuous_angularInverse (hi k)).aestronglyMeasurable) le_rfl)
      _ ≤ ∑ k ∈ Finset.range N,ENNReal.ofReal (KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale k*C) :=
        Finset.sum_le_sum (fun k _ => hbound _ (KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale_pos k)
          (KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale_le_one k) T hT)
      _ = ENNReal.ofReal ((∑ k ∈ Finset.range N,KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale k)*C) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ =>
          mul_nonneg (KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale_pos k).le hC),Finset.sum_mul]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hsum N) hC)
  apply Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (Eventually.of_forall hpartial)
  · intro N
    exact (KakeyaCritical.Analysis.Fourier.BochnerRiesz.continuous_angularInverse
      (integrable_finsetSum _ (fun k _ => hi k))).aestronglyMeasurable
  · exact Eventually.of_forall (tendsto_angularInverse_low_sum hχ.continuous hc T)
end KakeyaCritical.Analysis.Fourier.WavePackets
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.WavePackets
open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal
theorem angularInverse_add_integrable {n : ℕ} {f g : Space n → ℂ}
    (hf : Integrable f) (hg : Integrable g) :
    KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse (f+g) = KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse f+KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse g := by
  funext x
  simp only [KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse,mul_add,integral_add (KakeyaCritical.Analysis.Fourier.LocalSmoothing.integrable_angularKernel_mul hf x)
    (KakeyaCritical.Analysis.Fourier.LocalSmoothing.integrable_angularKernel_mul hg x),smul_add,Pi.add_apply]
def lowCore {n : ℕ} (χ : Space n → ℂ) (ξ : Space n) := χ ξ*KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ξ
def highCore {n : ℕ} (χ : Space n → ℂ) (ξ : Space n) := χ ξ*(1-KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ξ)
theorem lowCore_smooth {n : ℕ} {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (lowCore χ) := hχ.mul (KakeyaCritical.Analysis.Fourier.LocalSmoothing.contDiff_smoothingLowCutoff _)
theorem highCore_smooth {n : ℕ} {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (highCore χ) := hχ.mul (contDiff_const.sub (KakeyaCritical.Analysis.Fourier.LocalSmoothing.contDiff_smoothingLowCutoff _))
theorem lowCore_compact {n : ℕ} {χ : Space n → ℂ} (hc : HasCompactSupport χ) :
    HasCompactSupport (lowCore χ) := hc.mul_right
theorem highCore_compact {n : ℕ} {χ : Space n → ℂ} (hc : HasCompactSupport χ) :
    HasCompactSupport (highCore χ) := hc.mul_right
theorem highCore_away {n : ℕ} (χ : Space n → ℂ) : (0 : Space n) ∉ tsupport (highCore χ) := by
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [Metric.ball_mem_nhds (0 : Space n) (by norm_num : (0:ℝ)<1)] with ξ hξ
  have hnorm : ‖ξ‖ ≤ 1 := (by simpa only [Metric.mem_ball,dist_zero_right] using hξ : ‖ξ‖<1).le
  simp only [highCore,KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff_eq_one hnorm,sub_self,mul_zero,Pi.zero_apply]
theorem waveAmplitude_low_decomposition {n : ℕ} (χ : Space n → ℂ) (T : ℝ) :
    waveAmplitude χ 1 T = (lowCore χ+lowRemainder χ T)+waveAmplitude (highCore χ) 1 T := by
  funext ξ
  simp only [lowCore,highCore,lowRemainder,waveAmplitude,div_one,Pi.add_apply]
  ring
theorem inverse_kernel_triple_bound {n : ℕ} {f g h : Space n → ℂ}
    (hf : Integrable f) (hg : Integrable g) (hh : Integrable h) {A B D : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hfa : eLpNorm (KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse f) 1 volume ≤ .ofReal A)
    (hgb : eLpNorm (KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse g) 1 volume ≤ .ofReal B)
    (hhd : eLpNorm (KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse h) 1 volume ≤ .ofReal D) :
    eLpNorm (KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse ((f+g)+h)) 1 volume ≤ .ofReal (A+B+D) := by
  rw [angularInverse_add_integrable (hf.add hg) hh,angularInverse_add_integrable hf hg]
  have a := (KakeyaCritical.Analysis.Fourier.BochnerRiesz.continuous_angularInverse hf).aestronglyMeasurable (μ := volume)
  have b := (KakeyaCritical.Analysis.Fourier.BochnerRiesz.continuous_angularInverse hg).aestronglyMeasurable (μ := volume)
  have c := (KakeyaCritical.Analysis.Fourier.BochnerRiesz.continuous_angularInverse hh).aestronglyMeasurable (μ := volume)
  exact ((eLpNorm_add_le (a.add b) c le_rfl).trans (add_le_add (eLpNorm_add_le a b le_rfl) le_rfl)).trans
    ((add_le_add (add_le_add hfa hgb) hhd).trans_eq (by
      rw [ENNReal.ofReal_add (add_nonneg hA hB) hD,ENNReal.ofReal_add hA hB]))
theorem fixed_smooth_kernel_bound {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ A : ℝ, 0 ≤ A ∧ eLpNorm (KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse χ) 1 volume ≤ .ofReal A := by
  have ht := (memLp_one_iff_integrable.mpr
    (KakeyaCritical.Analysis.Fourier.BochnerRiesz.integrable_angularInverse_cutoff hχ hc)).eLpNorm_ne_top
  exact ⟨_,ENNReal.toReal_nonneg,le_of_eq (ENNReal.ofReal_toReal ht).symm⟩
theorem uniform_fixed_frequency_kernel {d : ℕ} {χ : Space (d+1) → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T ∈ Icc (1:ℝ) 2,
      eLpNorm (KakeyaCritical.Analysis.Fourier.LocalSmoothing.angularInverse (waveAmplitude χ 1 T)) 1 volume ≤ ENNReal.ofReal C := by
  obtain ⟨A,hA,ha⟩ := fixed_smooth_kernel_bound (lowCore_smooth hχ) (lowCore_compact hc)
  obtain ⟨B,hB,hb⟩ := uniform_lowRemainder_kernel hχ hc
  obtain ⟨D,hD,hd⟩ := uniform_wave_annular_kernel
    (highCore_smooth hχ) (highCore_compact hc) (highCore_away χ)
  refine ⟨A+B+D,by positivity,?_⟩
  intro T hT
  have hai : Integrable (lowCore χ) volume :=
    (lowCore_smooth hχ).continuous.integrable_of_hasCompactSupport (lowCore_compact hc)
  have hdi := waveAmplitude_integrable (highCore_smooth hχ).continuous (highCore_compact hc) 1 T
  rw [waveAmplitude_low_decomposition]
  apply inverse_kernel_triple_bound hai (integrable_lowRemainder hχ.continuous hc T) hdi hA hB hD.le ha (hb T hT)
  rw [← eLpNorm_fourierInv_eq_angularInverse hdi]
  simpa only [Real.one_rpow,mul_one] using hd 1 (by norm_num) le_rfl T hT
theorem uniform_fixed_semiclassicalWaveKernel_L1 {d : ℕ} {χ : Space (d+1) → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T ∈ Icc (1:ℝ) 2,
      eLpNorm (fun x => (((2*Real.pi:ℝ):ℂ)^(d+1))⁻¹*
        semiclassicalWaveKernel volume χ 1 T x) 1 volume ≤ ENNReal.ofReal C := by
  obtain ⟨C,hC,hbound⟩ := uniform_fixed_frequency_kernel hχ hc
  refine ⟨C,hC,?_⟩
  intro T hT
  have he := funext (normalized_semiclassicalWaveKernel_eq_angularInverse χ
    (by norm_num : (0:ℝ)<1) T)
  rw [he]
  simpa only [one_smul] using hbound T hT
end KakeyaCritical.Analysis.Fourier.WavePackets
end
end
section
open KakeyaCritical.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.LocalSmoothing.Interpolation
theorem uniform_fixed_waveKernel_L1 {n : ℕ} (hn : 0 < n) {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (1 : ℝ) 2,
      eLpNorm (waveKernel χ 1 t) 1 volume ≤ .ofReal C := by
  cases n with
  | zero => omega
  | succ d =>
    obtain ⟨C,hC,hb⟩ := KakeyaCritical.Analysis.Fourier.WavePackets.uniform_fixed_semiclassicalWaveKernel_L1 hχ hc
    refine ⟨C,hC,?_⟩
    intro t ht
    simpa only [waveKernel] using! hb t ht
theorem lowFrequency_bessel_bound {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 ≤ p) (σ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ => KakeyaCritical.Analysis.Fourier.LocalSmoothing.frequencyHalfWave KakeyaCritical.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff 1 z.2 f z.1)
        (.ofReal p) (KakeyaCritical.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      .ofReal C * eLpNorm (KakeyaCritical.Analysis.Fourier.LocalSmoothing.besselPotential σ f) (.ofReal p) volume := by
  exact lowFrequency_bessel_bound_of_kernel hp σ
    (fun _ hχ hc => uniform_fixed_waveKernel_L1 hn hχ hc)
end KakeyaCritical.Analysis.Fourier.LocalSmoothing.Interpolation
end
end
section
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace KakeyaCritical.Analysis.Fourier.LocalSmoothing
theorem euclideanLocalSmoothing_of_logarithmicRefinement
    (hlog : LogarithmicRefinement) : EuclideanLocalSmoothing := by
  intro n hn p ε hp hε
  rcases hε with hε | ⟨rfl, rfl⟩
  · obtain ⟨C,hC,hfreq⟩ := KakeyaCritical.Analysis.Fourier.LocalSmoothing.Interpolation.frequency_bound_of_logarithmicRefinement
      hlog hn hp (contDiff_smoothingAnnularCutoff n)
      (hasCompactSupport_smoothingAnnularCutoff n) (zero_notMem_tsupport_smoothingAnnularCutoff n)
    obtain ⟨C₀,hC₀,hlow⟩ := KakeyaCritical.Analysis.Fourier.LocalSmoothing.Interpolation.lowFrequency_bessel_bound
      (show 0 < n by omega) (show 1 ≤ p by linarith) (smoothingOrder n p + ε)
    have hpp : 1 ≤ ENNReal.ofReal p := by
      simpa only [← ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)
    exact localSmoothing_sobolev_of_frequency_bounds hpp ENNReal.ofReal_ne_top
      (smoothingOrder n p) (2*n+5) hC.le
      (fun h hh h1 f ↦ (hfreq h hh h1 f).2) hε hC₀.le hlow
  · refine ⟨1, by norm_num, ?_⟩
    intro f
    simpa only [add_zero, ENNReal.ofReal_ofNat, ENNReal.ofReal_one, one_mul] using
      localSmoothing_two f
end KakeyaCritical.Analysis.Fourier.LocalSmoothing
end
end


open OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1
open scoped ENNReal

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1.H2 := by
  intro hs
  have sector (n : ℕ) : KakeyaSector.Analysis.Fourier.WavePackets.SectorEstimate n := by
    intro K hK hk hv A ha
    obtain ⟨C,_,D,t,hCt⟩ := ((sectorConstant n K A).exists.choose_spec ⊤).mp
      (hs n hK hk hv ha)
    exact ⟨C,D,t,hCt⟩
  refine KakeyaCritical.Analysis.Fourier.LocalSmoothing.euclideanLocalSmoothing_of_logarithmicRefinement
    (KakeyaTransfer.Analysis.Fourier.WavePackets.logarithmicRefinement_of_periodic ?_)
  intro N hN
  obtain ⟨n,rfl⟩ : ∃ n, N = n+2 := ⟨N-2, by omega⟩
  intro φ hφ hc hz
  simpa only [one_div] using!
    KakeyaSector.Analysis.Fourier.WavePackets.periodic_critical_of_packet_solvability
      (n := n) (sector n) hφ hc hz
