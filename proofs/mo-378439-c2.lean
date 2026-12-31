import OMAStatements.S_mo_378439_c2
import Mathlib

namespace OMA.P378

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal FourierTransform ComplexConjugate

noncomputable section

/-! ### Fourier part -/

theorem sq_eLpNorm {E : Type*} [NormedAddCommGroup E] (g : ℝ → E) :
    eLpNorm g 2 ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top, ← ENNReal.rpow_two,
    ← ENNReal.rpow_mul]
  simp

theorem fourierInv_ae {G : ℝ → ℂ} (h1 : Integrable G) (h2 : MemLp G 2) :
    ((𝓕⁻ (h2.toLp G) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ G := by
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp _).locallyIntegrable (by norm_num)
  · have : Continuous (𝓕⁻ G) := by
      rw [show 𝓕⁻ G = fun w => 𝓕 G (-w) from funext fun w => Real.fourierInv_eq_fourier_neg G w]
      exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (L := innerₗ ℝ) continuous_inner h1).comp continuous_neg
    exact this.locallyIntegrable
  · intro g gs gc
    have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := gc.comp_left rfl
    have hg₂ : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞)) (Complex.ofRealCLM ∘ g) :=
      Complex.ofRealCLM.contDiff.comp gs
    set φ := hg₁.toSchwartzMap hg₂ with hφ
    have e1 : ∫ x, g x • ((𝓕⁻ (h2.toLp G) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x
        = ((𝓕⁻ (h2.toLp G) : Lp ℂ 2 (volume : Measure ℝ)) : TemperedDistribution ℝ ℂ) φ := by
      rw [Lp.toTemperedDistribution_apply]; simp [φ]
    rw [e1, ← Lp.fourierInv_toTemperedDistribution_eq, TemperedDistribution.fourierInv_apply,
      Lp.toTemperedDistribution_apply]
    have e2 : ∫ x, (𝓕⁻ φ) x • ((h2.toLp G : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x
        = ∫ x, (𝓕⁻ φ) x • G x := by
      apply integral_congr_ae
      filter_upwards [h2.coeFn_toLp] with x hx
      rw [hx]
    rw [e2]
    have := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ ℝ) (μ := volume)
      (ν := volume) Real.continuous_fourierChar (by simp only [LinearMap.neg_apply, innerₗ_apply_apply]; fun_prop)
      (φ.integrable (μ := volume)) h1
    have a1 : ∀ x, (𝓕⁻ φ) x
        = VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ ℝ) φ x := by
      intro x
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, VectorFourier.fourierIntegral]
      simp
    have a2 : ∀ x, (𝓕⁻ G) x
        = VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ ℝ).flip G x := by
      intro x
      rw [Real.fourierInv_eq, VectorFourier.fourierIntegral]
      simp [mul_comm]
    simp_rw [a1, a2]
    rw [this]
    simp [φ]

theorem ae_sq {g h : ℝ → ℂ} (e : g =ᵐ[volume] h) :
    ∫⁻ x, ‖g x‖ₑ ^ 2 = ∫⁻ x, ‖h x‖ₑ ^ 2 :=
  lintegral_congr_ae (by filter_upwards [e] with x hx; rw [hx])

theorem plancherel_lp (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫⁻ x, ‖(𝓕⁻ g : Lp ℂ 2 (volume : Measure ℝ)) x‖ₑ ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 := by
  have h : ‖(𝓕⁻ g : Lp ℂ 2 (volume : Measure ℝ))‖ = ‖g‖ :=
    (Lp.fourierTransformₗᵢ ℝ ℂ).symm.norm_map g
  rw [← sq_eLpNorm, ← sq_eLpNorm]
  rw [Lp.norm_def, Lp.norm_def, ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _)
    (Lp.eLpNorm_ne_top _)] at h
  rw [h]

theorem plancherel {G : ℝ → ℂ} (h1 : Integrable G) (h2 : MemLp G 2) :
    ∫⁻ x, ‖(𝓕⁻ G) x‖ₑ ^ 2 = ∫⁻ x, ‖G x‖ₑ ^ 2 := by
  have := plancherel_lp (h2.toLp G)
  rw [ae_sq (fourierInv_ae h1 h2),
    ae_sq h2.coeFn_toLp] at this
  exact this

/-- the exponent of the multiplier: `e^{2π i x ξ - 2π y |ξ|}` -/
def mul (x y ξ : ℝ) : ℂ := Complex.exp (2 * Real.pi * (x * ξ) * Complex.I - 2 * Real.pi * y * |ξ|)

theorem norm_mul (x y ξ : ℝ) : ‖mul x y ξ‖ = Real.exp (-(2 * Real.pi * y * |ξ|)) := by
  rw [mul, Complex.norm_exp]; simp

theorem cont_mul : Continuous (fun p : ℝ × ℝ × ℝ => mul p.1 p.2.1 p.2.2) := by
  unfold mul; fun_prop

theorem cont_mul' (x y : ℝ) : Continuous (mul x y) := by
  unfold mul; fun_prop

theorem norm_mul_le {y : ℝ} (hy : 0 ≤ y) (x ξ : ℝ) : ‖mul x y ξ‖ ≤ 1 := by
  rw [norm_mul, Real.exp_le_one_iff]
  have := Real.pi_pos
  have := abs_nonneg ξ
  have : 0 ≤ 2 * Real.pi * y * |ξ| := by positivity
  linarith

theorem mul_hasInt {y : ℝ} (hy : 0 < y) (x : ℝ) : Integrable (mul x y) ∧
    ∫ ξ, mul x y ξ = ((1 / Real.pi * (y / (x ^ 2 + y ^ 2)) : ℝ) : ℂ) := by
  have hp := Real.pi_pos
  set a : ℂ := 2 * Real.pi * x * Complex.I - 2 * Real.pi * y with ha
  set b : ℂ := 2 * Real.pi * x * Complex.I + 2 * Real.pi * y with hb
  have ha' : a.re < 0 := by simp [a]; positivity
  have hb' : 0 < b.re := by simp [b]; positivity
  have e1 : ∀ ξ ∈ Ioi (0:ℝ), Complex.exp (a * ξ) = mul x y ξ := by
    intro ξ hξ; rw [mul, abs_of_pos hξ]; congr 1; simp only [a]; ring
  have e2 : ∀ ξ ∈ Iic (0:ℝ), Complex.exp (b * ξ) = mul x y ξ := by
    intro ξ hξ; rw [mul, abs_of_nonpos hξ]; congr 1; simp only [b]; push_cast; ring
  have i1 : IntegrableOn (mul x y) (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi ha' 0).congr_fun e1 measurableSet_Ioi
  have i2 : IntegrableOn (mul x y) (Iic 0) :=
    (integrableOn_exp_mul_complex_Iic hb' 0).congr_fun e2 measurableSet_Iic
  refine ⟨by rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ))]; exact i2.union i1, ?_⟩
  rw [← intervalIntegral.integral_Iic_add_Ioi i2 i1, ← setIntegral_congr_fun measurableSet_Ioi e1,
    ← setIntegral_congr_fun measurableSet_Iic e2, integral_exp_mul_complex_Ioi ha',
    integral_exp_mul_complex_Iic hb']
  have a0 : a ≠ 0 := by intro h; rw [h] at ha'; simp at ha'
  have b0 : b ≠ 0 := by intro h; rw [h] at hb'; simp at hb'
  have hxy : (x:ℂ) ^ 2 + (y:ℂ) ^ 2 ≠ 0 := by
    have : x ^ 2 + y ^ 2 ≠ 0 := by positivity
    exact_mod_cast this
  have hpc : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hab : a * b = -(4 * Real.pi ^ 2 * (x ^ 2 + y ^ 2)) := by
    simp only [a, b]; ring_nf; rw [Complex.I_sq]; ring
  have hab0 : (4 * (Real.pi:ℂ) ^ 2 * (x ^ 2 + y ^ 2)) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hpc)) hxy
  have hd : a - b = -(4 * Real.pi * y) := by simp only [a, b]; ring
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have : (1:ℂ) / b + -1 / a = (a - b) / (a * b) := by field_simp; ring
  rw [this, hab, hd]
  push_cast
  field_simp

theorem mul_memLp {y : ℝ} (hy : 0 < y) (x : ℝ) : MemLp (mul x y) 2 := by
  have h := (mul_hasInt (y := 2 * y) (by positivity) x).1
  rw [memLp_two_iff_integrable_sq_norm (cont_mul' x y).aestronglyMeasurable]
  refine h.norm.congr (Eventually.of_forall fun ξ => ?_)
  simp only [norm_mul, ← Real.exp_nat_mul]
  congr 1; push_cast; ring

/-- the complex Poisson integral -/
def pc (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, (((1 / Real.pi) * (z.im / ((z.re - t) ^ 2 + z.im ^ 2)) : ℝ) : ℂ) * f t

theorem fI_mul {y : ℝ} (hy : 0 < y) (x t : ℝ) :
    (𝓕⁻ (mul (-x) y)) t = ((1 / Real.pi * (y / ((x - t) ^ 2 + y ^ 2)) : ℝ) : ℂ) := by
  have := (mul_hasInt hy (t - x)).2
  rw [Real.fourierInv_eq', show (x - t) ^ 2 = (t - x) ^ 2 by ring, ← this]
  apply integral_congr_ae
  refine Eventually.of_forall fun ξ => ?_
  simp only [mul, smul_eq_mul, ← Complex.exp_add]
  congr 1
  simp
  ring

/-- multiplier times an `L²` function is integrable and in `L²` -/
theorem mulG {G : ℝ → ℂ} (hG : MemLp G 2) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    Integrable (fun ξ => mul x y ξ * G ξ) ∧ MemLp (fun ξ => mul x y ξ * G ξ) 2 := by
  refine ⟨(mul_memLp hy x).integrable_mul hG, ?_⟩
  refine hG.of_le ((cont_mul' x y).aestronglyMeasurable.mul hG.1) (Eventually.of_forall fun ξ => ?_)
  rw [_root_.norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_mul_le hy.le x ξ)

theorem pc_eq {f : ℝ → ℂ} (hf : MemLp f 2) {G : ℝ → ℂ}
    (hG : G =ᵐ[volume] (𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure ℝ))) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    pc f ⟨x, y⟩ = ∫ ξ, mul x y ξ * G ξ := by
  have k2 := mul_memLp hy (-x)
  have k1 := (mul_hasInt hy (-x)).1
  have h := (Lp.fourierTransformₗᵢ ℝ ℂ).symm.inner_map_map (k2.toLp _) (𝓕 (hf.toLp f))
  have h0 : (Lp.fourierTransformₗᵢ ℝ ℂ).symm (𝓕 (hf.toLp f)) = hf.toLp f :=
    (Lp.fourierTransformₗᵢ ℝ ℂ).symm_apply_apply _
  rw [h0, L2.inner_def, L2.inner_def] at h
  have l : ∫ a, inner ℂ ((((Lp.fourierTransformₗᵢ ℝ ℂ).symm (k2.toLp _)) :
      Lp ℂ 2 (volume : Measure ℝ)) a) ((hf.toLp f) a) = pc f ⟨x, y⟩ := by
    apply integral_congr_ae
    filter_upwards [fourierInv_ae k1 k2, hf.coeFn_toLp] with t h1 h2
    rw [h2]
    have h1' : (((Lp.fourierTransformₗᵢ ℝ ℂ).symm (k2.toLp _)) :
      Lp ℂ 2 (volume : Measure ℝ)) t = _ := h1
    rw [h1', fI_mul hy, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
  rw [l] at h
  rw [h]
  apply integral_congr_ae
  filter_upwards [k2.coeFn_toLp, hG] with ξ h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]
  congr 1
  rw [mul, mul, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofNat]

theorem exists_G {f : ℝ → ℂ} (hf : MemLp f 2) : ∃ G : ℝ → ℂ, Measurable G ∧ MemLp G 2 ∧
    G =ᵐ[volume] (𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) := by
  have h := Lp.aestronglyMeasurable (𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure ℝ))
  exact ⟨h.mk _, h.stronglyMeasurable_mk.measurable,
    (Lp.memLp (𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure ℝ))).ae_eq h.ae_eq_mk, h.ae_eq_mk.symm⟩

theorem norm_G {f : ℝ → ℂ} (hf : MemLp f 2) {G : ℝ → ℂ}
    (hG : G =ᵐ[volume] (𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure ℝ))) :
    ∫⁻ ξ, ‖G ξ‖ₑ ^ 2 = eLpNorm f 2 ^ 2 := by
  have h := plancherel_lp (𝓕 (hf.toLp f))
  have h0 : (𝓕⁻ (𝓕 (hf.toLp f)) : Lp ℂ 2 (volume : Measure ℝ)) = hf.toLp f :=
    (Lp.fourierTransformₗᵢ ℝ ℂ).symm_apply_apply _
  rw [h0, ae_sq hf.coeFn_toLp,
    ← ae_sq hG] at h
  rw [← h, sq_eLpNorm]

theorem shift_norm {f : ℝ → ℂ} (hf : MemLp f 2) {G : ℝ → ℂ} (hG2 : MemLp G 2)
    (hG : G =ᵐ[volume] (𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure ℝ))) {y y' : ℝ} (hy : 0 < y)
    (hy' : 0 < y') (h : ℝ) :
    ∫⁻ x, ‖pc f ⟨h + x, y'⟩ - pc f ⟨x, y⟩‖ₑ ^ 2
      = ∫⁻ ξ, ‖mul h y' ξ - mul 0 y ξ‖ₑ ^ 2 * ‖G ξ‖ₑ ^ 2 := by
  have a := mulG hG2 hy 0
  have b := mulG hG2 hy' h
  have p := plancherel (b.1.sub a.1) (b.2.sub a.2)
  have e : ∀ x, pc f ⟨h + x, y'⟩ - pc f ⟨x, y⟩
      = (𝓕⁻ ((fun ξ => mul h y' ξ * G ξ) - fun ξ => mul 0 y ξ * G ξ)) x := by
    intro x
    rw [pc_eq hf hG hy, pc_eq hf hG hy', ← integral_sub (mulG hG2 hy' _).1 (mulG hG2 hy _).1,
      Real.fourierInv_eq']
    apply integral_congr_ae
    refine Eventually.of_forall fun ξ => ?_
    simp only [mul, smul_eq_mul, Pi.sub_apply, mul_sub, ← mul_assoc, ← Complex.exp_add]
    congr 3 <;> · simp; ring
  simp_rw [e, p]
  refine lintegral_congr fun ξ => ?_
  rw [Pi.sub_apply, ← sub_mul, enorm_mul, mul_pow]

theorem line_norm {f : ℝ → ℂ} (hf : MemLp f 2) {G : ℝ → ℂ} (hG2 : MemLp G 2)
    (hG : G =ᵐ[volume] (𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure ℝ))) {y : ℝ} (hy : 0 < y) :
    ∫⁻ x, ‖pc f ⟨x, y⟩‖ₑ ^ 2 = ∫⁻ ξ, ‖mul 0 y ξ‖ₑ ^ 2 * ‖G ξ‖ₑ ^ 2 := by
  have a := mulG hG2 hy 0
  have p := plancherel a.1 a.2
  have e : ∀ x, pc f ⟨x, y⟩ = (𝓕⁻ (fun ξ => mul 0 y ξ * G ξ)) x := by
    intro x
    rw [pc_eq hf hG hy, Real.fourierInv_eq']
    apply integral_congr_ae
    refine Eventually.of_forall fun ξ => ?_
    simp only [mul, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2; simp; ring
  simp_rw [e, p, enorm_mul, mul_pow]

end

end OMA.P378

namespace OMA.P378

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal FourierTransform ComplexConjugate

noncomputable section

/-! ### The seminorm on the Fourier side -/

def reg (Y : Set ℝ) : Set ℂ := {z | z.im ∈ Y}

theorem meas_reg {Y : Set ℝ} (hY : MeasurableSet Y) : MeasurableSet (reg Y) :=
  Complex.measurable_im hY

theorem meas_mk : Measurable (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) :=
  Complex.measurableEquivRealProd.symm.measurable

theorem lint_reg {Y : Set ℝ} {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z in reg Y, F z = ∫⁻ y in Y, ∫⁻ x, F ⟨x, y⟩ := by
  have h := Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_preimage_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding F (reg Y)
  rw [← h]
  have e : (Complex.measurableEquivRealProd.symm ⁻¹' (reg Y)) = (univ : Set ℝ) ×ˢ Y := by
    ext p; simp [reg, Complex.measurableEquivRealProd]
  rw [e, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod_symm' (fun p : ℝ × ℝ => F (Complex.measurableEquivRealProd.symm p))
      (hF.comp Complex.measurableEquivRealProd.symm.measurable)]
  rfl

def Ec (s : ℝ) (Ω : Set ℂ) (u : ℂ → ℂ) : ℝ≥0∞ :=
  ∫⁻ z in Ω, ∫⁻ w in Ω, ‖u z - u w‖ₑ ^ 2 / ‖z - w‖ₑ ^ (2 + 2 * s)

def ker (s h k : ℝ) : ℝ≥0∞ := (‖(⟨h, k⟩ : ℂ)‖ₑ ^ (2 + 2 * s))⁻¹

theorem meas_ker (s : ℝ) : Measurable (fun p : ℝ × ℝ => ker s p.1 p.2) := by
  unfold ker
  exact ((meas_mk.enorm).pow_const _).inv

def Phi (s : ℝ) (Y : Set ℝ) (ξ : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in Y, ∫⁻ y' in Y, ∫⁻ h, ‖mul h y' ξ - mul 0 y ξ‖ₑ ^ 2 * ker s h (y' - y)

theorem pc_meas {f : ℝ → ℂ} (hf : Measurable f) : Measurable (pc f) := by
  unfold pc
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right (f := fun z : ℂ => fun t : ℝ =>
    (((1 / Real.pi) * (z.im / ((z.re - t) ^ 2 + z.im ^ 2)) : ℝ) : ℂ) * f t)
  apply Measurable.stronglyMeasurable
  apply Measurable.mul
  · apply Complex.measurable_ofReal.comp
    have a : Measurable (fun p : ℂ × ℝ => p.1.im) := Complex.measurable_im.comp measurable_fst
    have b : Measurable (fun p : ℂ × ℝ => p.1.re) := Complex.measurable_re.comp measurable_fst
    exact measurable_const.mul (a.div (((b.sub measurable_snd).pow_const 2).add (a.pow_const 2)))
  · exact hf.comp measurable_snd

theorem pc_congr {f g : ℝ → ℂ} (h : f =ᵐ[volume] g) : pc f = pc g := by
  funext z
  apply integral_congr_ae
  filter_upwards [h] with t ht
  rw [ht]

theorem meas_M : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
    ‖mul p.1.1 p.1.2 p.2.2 - mul 0 p.2.1 p.2.2‖ₑ ^ 2) := by
  have a : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => mul p.1.1 p.1.2 p.2.2) := by
    unfold mul; fun_prop
  have b : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => mul 0 p.2.1 p.2.2) := by
    unfold mul; fun_prop
  exact ((a.sub b).measurable.enorm).pow_const 2

theorem swap3 {A : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞} {K : ℝ × ℝ → ℝ≥0∞} (hA : Measurable A)
    (hK : Measurable K) (Y : Set ℝ) (y : ℝ) :
    ∫⁻ x, ∫⁻ y' in Y, ∫⁻ h, A ((h + x, y'), (x, y)) * K (h, y' - y)
      = ∫⁻ y' in Y, ∫⁻ h, (∫⁻ x, A ((h + x, y'), (x, y))) * K (h, y' - y) := by
  have m1 : Measurable (fun p : (ℝ × ℝ) × ℝ =>
      A ((p.2 + p.1.1, p.1.2), (p.1.1, y)) * K (p.2, p.1.2 - y)) :=
    (hA.comp (((measurable_snd.add measurable_fst.fst).prodMk measurable_fst.snd).prodMk
      (measurable_fst.fst.prodMk measurable_const))).mul
      (hK.comp (measurable_snd.prodMk (measurable_fst.snd.sub measurable_const)))
  rw [lintegral_lintegral_swap (f := fun x y' => ∫⁻ h,
    A ((h + x, y'), (x, y)) * K (h, y' - y)) m1.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun y' => ?_
  have m2 : Measurable (fun p : ℝ × ℝ =>
      A ((p.2 + p.1, y'), (p.1, y)) * K (p.2, y' - y)) :=
    m1.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  rw [lintegral_lintegral_swap (f := fun x h =>
    A ((h + x, y'), (x, y)) * K (h, y' - y)) m2.aemeasurable]
  refine lintegral_congr fun h => ?_
  rw [lintegral_mul_const]
  exact hA.comp (((measurable_const.add measurable_id).prodMk measurable_const).prodMk
    (measurable_id.prodMk measurable_const))

theorem meas_AK {A : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞} {K : ℝ × ℝ → ℝ≥0∞} (hA : Measurable A)
    (hK : Measurable K) : Measurable (fun p : ((ℝ × ℝ) × ℝ) × ℝ =>
      A ((p.2, p.1.2), (p.1.1.2, p.1.1.1)) * K (p.2, p.1.2 - p.1.1.2)) :=
  (hA.comp ((measurable_snd.prodMk measurable_fst.snd).prodMk
      (measurable_fst.fst.snd.prodMk measurable_fst.fst.fst))).mul
      (hK.comp (measurable_snd.prodMk (measurable_fst.snd.sub measurable_fst.fst.snd)))

theorem Ec_step {u : ℂ → ℂ} (um : Measurable u) (s : ℝ) {Y : Set ℝ} :
    Ec s (reg Y) u = ∫⁻ y in Y, ∫⁻ y' in Y, ∫⁻ h,
      (∫⁻ x, ‖u ⟨h + x, y'⟩ - u ⟨x, y⟩‖ₑ ^ 2) * ker s h (y' - y) := by
  have km := meas_ker s
  have m0 : Measurable (fun p : ℂ × ℂ => ‖u p.1 - u p.2‖ₑ ^ 2 / ‖p.1 - p.2‖ₑ ^ (2 + 2 * s)) := by
    exact (((um.comp measurable_fst).sub (um.comp measurable_snd)).enorm.pow_const 2).div
      ((measurable_fst.sub measurable_snd).enorm.pow_const _)
  unfold Ec
  rw [lint_reg (F := fun z => ∫⁻ w in reg Y, ‖u z - u w‖ₑ ^ 2 / ‖z - w‖ₑ ^ (2 + 2 * s))
    m0.lintegral_prod_right']
  refine lintegral_congr fun y => ?_
  have d1 : ∀ x : ℝ, ∫⁻ w in reg Y,
      ‖u ⟨x, y⟩ - u w‖ₑ ^ 2 / ‖(⟨x, y⟩ : ℂ) - w‖ₑ ^ (2 + 2 * s)
      = ∫⁻ y' in Y, ∫⁻ h, ‖u ⟨h + x, y'⟩ - u ⟨x, y⟩‖ₑ ^ 2 * ker s h (y' - y) := by
    intro x
    rw [lint_reg (F := fun w => ‖u ⟨x, y⟩ - u w‖ₑ ^ 2 / ‖(⟨x, y⟩ : ℂ) - w‖ₑ ^ (2 + 2 * s))
      (m0.comp (measurable_const.prodMk measurable_id))]
    refine lintegral_congr fun y' => ?_
    rw [← lintegral_add_right_eq_self _ x]
    refine lintegral_congr fun h => ?_
    have e : (⟨h, y' - y⟩ : ℂ) = ⟨h + x, y'⟩ - ⟨x, y⟩ := by apply Complex.ext <;> simp
    rw [ker, e, ENNReal.div_eq_inv_mul, mul_comm, enorm_sub_rev, enorm_sub_rev (⟨x, y⟩ : ℂ)]
  simp_rw [d1]
  exact swap3 (A := fun p => ‖u ⟨p.1.1, p.1.2⟩ - u ⟨p.2.1, p.2.2⟩‖ₑ ^ 2)
    (K := fun p => ker s p.1 p.2)
    (Measurable.pow_const (Measurable.enorm ((um.comp (meas_mk.comp measurable_fst)).sub
      (um.comp (meas_mk.comp measurable_snd)))) 2) km Y y

/-- moving the frequency variable to the outside -/
theorem swap4 {W : ((ℝ × ℝ) × ℝ) × ℝ → ℝ≥0∞} (q0 : Measurable W) {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    (Y : Set ℝ) :
    ∫⁻ y in Y, ∫⁻ y' in Y, ∫⁻ h, ∫⁻ ξ, W (((ξ, y), y'), h) * g ξ
      = ∫⁻ ξ, (∫⁻ y in Y, ∫⁻ y' in Y, ∫⁻ h, W (((ξ, y), y'), h)) * g ξ := by
  have q1 := q0.lintegral_prod_right' (ν := (volume : Measure ℝ))
  have q2 := q1.lintegral_prod_right' (ν := (volume : Measure ℝ).restrict Y)
  have t1 : ∀ y y' : ℝ, ∫⁻ h, ∫⁻ ξ, W (((ξ, y), y'), h) * g ξ
      = ∫⁻ ξ, (∫⁻ h, W (((ξ, y), y'), h)) * g ξ := by
    intro y y'
    rw [lintegral_lintegral_swap (f := fun h ξ => W (((ξ, y), y'), h) * g ξ)]
    · refine lintegral_congr fun ξ => ?_
      rw [lintegral_mul_const]
      exact q0.comp (measurable_const.prodMk measurable_id)
    · apply Measurable.aemeasurable
      exact (q0.comp (((measurable_snd.prodMk measurable_const).prodMk measurable_const).prodMk
        measurable_fst)).mul (hg.comp measurable_snd)
  simp_rw [t1]
  have t2 : ∀ y : ℝ, ∫⁻ y' in Y, ∫⁻ ξ, (∫⁻ h, W (((ξ, y), y'), h)) * g ξ
      = ∫⁻ ξ, (∫⁻ y' in Y, ∫⁻ h, W (((ξ, y), y'), h)) * g ξ := by
    intro y
    rw [lintegral_lintegral_swap (f := fun y' ξ => (∫⁻ h, W (((ξ, y), y'), h)) * g ξ)]
    · refine lintegral_congr fun ξ => ?_
      rw [lintegral_mul_const]
      exact q1.comp (measurable_const.prodMk measurable_id)
    · apply Measurable.aemeasurable
      exact (q1.comp ((measurable_snd.prodMk measurable_const).prodMk
        measurable_fst)).mul (hg.comp measurable_snd)
  simp_rw [t2]
  rw [lintegral_lintegral_swap (f := fun y ξ => (∫⁻ y' in Y, ∫⁻ h, W (((ξ, y), y'), h)) * g ξ)]
  · refine lintegral_congr fun ξ => ?_
    rw [lintegral_mul_const]
    exact q2.comp (measurable_const.prodMk measurable_id)
  · apply Measurable.aemeasurable
    exact (q2.comp (measurable_snd.prodMk measurable_fst)).mul (hg.comp measurable_snd)

theorem meas_W (s : ℝ) : Measurable (fun p : ((ℝ × ℝ) × ℝ) × ℝ =>
      ‖mul p.2 p.1.2 p.1.1.1 - mul 0 p.1.1.2 p.1.1.1‖ₑ ^ 2 * ker s p.2 (p.1.2 - p.1.1.2)) :=
  meas_AK meas_M (meas_ker s)

theorem Ec_eq {f : ℝ → ℂ} (hf : MemLp f 2) {G : ℝ → ℂ} (hGm : Measurable G) (hG2 : MemLp G 2)
    (hG : G =ᵐ[volume] (𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure ℝ))) (s : ℝ) {Y : Set ℝ}
    (hY : MeasurableSet Y) (hY0 : Y ⊆ Ioi 0) :
    Ec s (reg Y) (pc f) = ∫⁻ ξ, Phi s Y ξ * ‖G ξ‖ₑ ^ 2 := by
  have um : Measurable (pc f) := by
    rw [pc_congr hf.1.ae_eq_mk]; exact pc_meas hf.1.stronglyMeasurable_mk.measurable
  rw [Ec_step um]
  have key := swap4 (meas_W s) (hGm.enorm.pow_const 2) Y
  unfold Phi
  rw [← key]
  refine setLIntegral_congr_fun hY fun y hy => setLIntegral_congr_fun hY fun y' hy' =>
    lintegral_congr fun h => ?_
  rw [shift_norm hf hG2 hG (hY0 hy) (hY0 hy') h, ← lintegral_mul_const]
  · refine lintegral_congr fun ξ => ?_
    simp only
    ring
  · exact (meas_M.comp ((measurable_const (a := (h, y'))).prodMk
        ((measurable_const (a := y)).prodMk measurable_id))).mul (hGm.enorm.pow_const 2)

/-! ### Scaling -/

theorem lint_scale {a : ℝ} (ha : 0 < a) (F : ℝ → ℝ≥0∞) :
    ∫⁻ x, F (a * x) = ENNReal.ofReal a⁻¹ * ∫⁻ x, F x := by
  have e : MeasurableEmbedding (fun x : ℝ => a * x) :=
    (Homeomorph.mulLeft₀ a ha.ne').measurableEmbedding
  rw [← e.lintegral_map, Real.map_volume_mul_left ha.ne', lintegral_smul_measure,
    abs_of_pos (inv_pos.2 ha), smul_eq_mul]

theorem lint_scale_set {a : ℝ} (ha : 0 < a) {Y Z : Set ℝ} (hY : MeasurableSet Y)
    (hZ : MeasurableSet Z) (h : ∀ x, x ∈ Y ↔ a * x ∈ Z) (F : ℝ → ℝ≥0∞) :
    ∫⁻ x in Y, F (a * x) = ENNReal.ofReal a⁻¹ * ∫⁻ x in Z, F x := by
  rw [← lintegral_indicator hY, ← lintegral_indicator hZ, ← lint_scale ha]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ Y
  · rw [indicator_of_mem hx, indicator_of_mem ((h x).1 hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem (fun k => hx ((h x).2 k))]

theorem ker_scale {a : ℝ} (ha : 0 < a) (s h k : ℝ) (hs : 0 < s) :
    ker s h k = ENNReal.ofReal (a ^ (2 + 2 * s)) * ker s (a * h) (a * k) := by
  have e : (⟨a * h, a * k⟩ : ℂ) = (a : ℂ) * ⟨h, k⟩ := by apply Complex.ext <;> simp
  have e2 : ‖(a : ℂ)‖ₑ = ENNReal.ofReal a := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hp : 0 ≤ 2 + 2 * s := by linarith
  have h1 : ENNReal.ofReal (a ^ (2 + 2 * s)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  rw [ker, ker, e, enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp, e2,
    ENNReal.ofReal_rpow_of_pos ha, ENNReal.mul_inv (Or.inl h1) (Or.inl ENNReal.ofReal_ne_top),
    ← mul_assoc, ENNReal.mul_inv_cancel h1 ENNReal.ofReal_ne_top, one_mul]

theorem Phi_neg (s : ℝ) (Y : Set ℝ) (ξ : ℝ) : Phi s Y (-ξ) = Phi s Y ξ := by
  unfold Phi
  refine lintegral_congr fun y => lintegral_congr fun y' => lintegral_congr fun h => ?_
  congr 2
  have : mul h y' (-ξ) - mul 0 y (-ξ) = conj (mul h y' ξ - mul 0 y ξ) := by
    rw [map_sub, mul, mul, mul, mul, ← Complex.exp_conj, ← Complex.exp_conj]
    congr 2 <;> simp [Complex.conj_ofNat]
  rw [this, RCLike.enorm_conj]

theorem Phi_scale {ξ : ℝ} (hξ : 0 < ξ) {s : ℝ} (hs : 0 < s) {Y Z : Set ℝ} (hY : MeasurableSet Y)
    (hZ : MeasurableSet Z) (h : ∀ x, x ∈ Y ↔ ξ * x ∈ Z) :
    Phi s Y ξ = ENNReal.ofReal (ξ ^ (2 * s - 1)) * Phi s Z 1 := by
  have c := ENNReal.ofReal_ne_top (r := ξ⁻¹)
  have m : ∀ a b : ℝ, mul a b ξ = mul (ξ * a) (ξ * b) 1 := by
    intro a b; rw [mul, mul, abs_of_pos hξ, abs_one]; congr 1; push_cast; ring
  have e1 : ∀ y y' : ℝ, ∫⁻ h, ‖mul h y' ξ - mul 0 y ξ‖ₑ ^ 2 * ker s h (y' - y)
      = ENNReal.ofReal (ξ ^ (2 + 2 * s)) * (ENNReal.ofReal ξ⁻¹ *
        ∫⁻ h, ‖mul h (ξ * y') 1 - mul 0 (ξ * y) 1‖ₑ ^ 2 * ker s h (ξ * y' - ξ * y)) := by
    intro y y'
    rw [← lint_scale hξ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun h => ?_
    rw [m, m 0, mul_zero, ker_scale hξ s h _ hs, mul_sub]
    ring
  unfold Phi
  simp_rw [e1]
  have k := ENNReal.ofReal_ne_top (r := ξ ^ (2 + 2 * s))
  simp_rw [lintegral_const_mul' _ _ k, lintegral_const_mul' _ _ c]
  have e2 : ∀ y : ℝ, ∫⁻ y' in Y, ∫⁻ h, ‖mul h (ξ * y') 1 - mul 0 (ξ * y) 1‖ₑ ^ 2 *
      ker s h (ξ * y' - ξ * y) = ENNReal.ofReal ξ⁻¹ * ∫⁻ y' in Z, ∫⁻ h,
      ‖mul h y' 1 - mul 0 (ξ * y) 1‖ₑ ^ 2 * ker s h (y' - ξ * y) := fun y =>
    lint_scale_set hξ hY hZ h (fun y' => ∫⁻ h, ‖mul h y' 1 - mul 0 (ξ * y) 1‖ₑ ^ 2 *
      ker s h (y' - ξ * y))
  simp_rw [e2]
  simp_rw [lintegral_const_mul' _ _ c]
  rw [lint_scale_set hξ hY hZ h (fun y => ∫⁻ y' in Z, ∫⁻ h, ‖mul h y' 1 - mul 0 y 1‖ₑ ^ 2 *
    ker s h (y' - y))]
  simp only [← mul_assoc]
  congr 1
  have p : 0 ≤ ξ⁻¹ := (inv_pos.2 hξ).le
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← Real.rpow_neg_one, ← Real.rpow_add hξ, ← Real.rpow_add hξ, ← Real.rpow_add hξ]
  congr 1; ring

theorem Phi_mono {s : ℝ} {Y Z : Set ℝ} (h : Y ⊆ Z) (ξ : ℝ) : Phi s Y ξ ≤ Phi s Z ξ := by
  unfold Phi
  exact (lintegral_mono fun y => lintegral_mono_set h).trans (lintegral_mono_set h)

theorem pos3 {W : (ℝ × ℝ) × ℝ → ℝ≥0∞} (q0 : Measurable W)
    (hW : ∀ y y' h, y' ≠ y → W ((y, y'), h) ≠ 0) {T : ℝ} (hT : 0 < T) :
    ∫⁻ y in Ioo 0 T, ∫⁻ y' in Ioo 0 T, ∫⁻ h, W ((y, y'), h) ≠ 0 := by
  intro h0
  have q1 := q0.lintegral_prod_right' (ν := (volume : Measure ℝ))
  have q2 := q1.lintegral_prod_right' (ν := (volume : Measure ℝ).restrict (Ioo 0 T))
  rw [lintegral_eq_zero_iff q2] at h0
  have ne : NeBot (ae ((volume : Measure ℝ).restrict (Ioo 0 T))) := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero]
    linarith
  obtain ⟨y, hy⟩ := h0.exists
  have hy2 : ∫⁻ y' in Ioo 0 T, ∫⁻ h, W ((y, y'), h) = 0 := hy
  have r1 : Measurable (fun y' : ℝ => ∫⁻ h, W ((y, y'), h)) :=
    q1.comp ((measurable_const (a := y)).prodMk measurable_id)
  rw [lintegral_eq_zero_iff r1] at hy2
  have hne : ∀ᵐ y' ∂((volume : Measure ℝ).restrict (Ioo 0 T)), y' ≠ y :=
    ae_restrict_of_ae (Measure.ae_ne volume y)
  obtain ⟨y', h1, h2⟩ := (hy2.and hne).exists
  have h3 : ∫⁻ h, W ((y, y'), h) = 0 := h1
  have r2 : Measurable (fun h : ℝ => W ((y, y'), h)) :=
    q0.comp ((measurable_const (a := (y, y'))).prodMk measurable_id)
  rw [lintegral_eq_zero_iff r2] at h3
  obtain ⟨h, h4⟩ := h3.exists
  exact hW y y' h h2 h4

theorem meas_slice {W : ((ℝ × ℝ) × ℝ) × ℝ → ℝ≥0∞} (hW : Measurable W) (c : ℝ) :
    Measurable (fun p : (ℝ × ℝ) × ℝ => W (((c, p.1.1), p.1.2), p.2)) :=
  hW.comp (((measurable_const.prodMk measurable_fst.fst).prodMk
      measurable_fst.snd).prodMk measurable_snd)

theorem Phi_pos {s : ℝ} (hs : 0 < s) {T : ℝ} (hT : 0 < T) : Phi s (Ioo 0 T) 1 ≠ 0 := by
  have q0 := meas_slice (meas_W s) 1
  refine pos3 q0 (fun y y' h h2 h5 => ?_) hT
  rcases mul_eq_zero.1 h5 with h6 | h6
  · have h7 : mul h y' 1 = mul 0 y 1 := by simpa [sub_eq_zero] using h6
    have h8 := congrArg norm h7
    rw [norm_mul, norm_mul, Real.exp_eq_exp] at h8
    apply h2
    have := Real.pi_pos
    simp at h8
    exact h8
  · rw [ker, ENNReal.inv_eq_zero] at h6
    exact ENNReal.rpow_ne_top_of_nonneg (by linarith) enorm_ne_top h6

end

end OMA.P378

namespace OMA.P378

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal FourierTransform ComplexConjugate

noncomputable section

/-! ### Finiteness of the constant -/

def pp (t : ℝ) : ℝ := if |t| ≤ 1 then (√|t|)⁻¹ else ((√|t|) ^ 3)⁻¹

theorem pp_nonneg (t : ℝ) : 0 ≤ pp t := by unfold pp; split_ifs <;> positivity

theorem pp_meas : Measurable pp := by
  unfold pp
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) (by fun_prop)

theorem pp_one {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) : t ^ (-(1/2) : ℝ) = pp t := by
  rw [pp, abs_of_pos h0, if_pos h1, Real.rpow_neg h0.le, Real.sqrt_eq_rpow]

theorem pp_two {t : ℝ} (h1 : 1 < t) : t ^ (-(3/2) : ℝ) = pp t := by
  have ht0 : (0:ℝ) < t := lt_trans one_pos h1
  have e : √t ^ 3 = t ^ ((3:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    norm_num
  rw [pp, abs_of_pos ht0, if_neg (not_le.2 h1), Real.rpow_neg ht0.le, e]

theorem pp_neg (t : ℝ) : pp (-t) = pp t := by rw [pp, pp, abs_neg]

theorem pp_int : Integrable pp := by
  have h1 : IntegrableOn pp (Ioc 0 1) := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(1/2)) (by norm_num))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
    exact h.congr_fun (fun t ht => pp_one ht.1 ht.2) measurableSet_Ioc
  have h2 : IntegrableOn pp (Ioi 1) := by
    have h := integrableOn_Ioi_rpow_of_lt (a := -(3/2)) (c := 1) (by norm_num) one_pos
    exact h.congr_fun (fun t ht => pp_two ht) measurableSet_Ioi
  have h3 : IntegrableOn pp (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]; exact h1.union h2
  have h4 : IntegrableOn pp (Iio 0) := by
    have h3' : IntegrableOn pp (Ioi (-0)) := by rwa [neg_zero]
    exact h3'.comp_neg_Iio.congr_fun (fun t _ => pp_neg t) measurableSet_Iio
  have h5 : IntegrableOn pp (Iic 0) := (integrableOn_Iic_iff_integrableOn_Iio (by simp)).2 h4
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ))]
  exact h5.union h3

theorem pp_bound {h k r : ℝ} (hh : h ≠ 0) (hk : k ≠ 0) (hr : 0 < r) (hr2 : r ^ 2 = h ^ 2 + k ^ 2) :
    min 1 (r ^ 2) * (r ^ 3)⁻¹ ≤ pp h * pp k := by
  have hH : 0 < |h| := abs_pos.2 hh
  have hK : 0 < |k| := abs_pos.2 hk
  have eH : √|h| ^ 2 = |h| := Real.sq_sqrt hH.le
  have eK : √|k| ^ 2 = |k| := Real.sq_sqrt hK.le
  have sH : 0 < √|h| := Real.sqrt_pos.2 hH
  have sK : 0 < √|k| := Real.sqrt_pos.2 hK
  have rH : |h| ≤ r := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg k]) hr.le
  have rK : |k| ≤ r := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg h]) hr.le
  have rst : √|h| * √|k| ≤ r := by
    refine le_of_sq_le_sq ?_ hr.le |> fun x => x
    rw [mul_pow, eH, eK]
    nlinarith
  have a1 : min 1 (r ^ 2) * (r ^ 3)⁻¹ ≤ r⁻¹ := by
    calc _ ≤ r ^ 2 * (r ^ 3)⁻¹ := by gcongr; exact min_le_right _ _
      _ = r⁻¹ := by field_simp
  have a2 : min 1 (r ^ 2) * (r ^ 3)⁻¹ ≤ (r ^ 3)⁻¹ := by
    calc _ ≤ 1 * (r ^ 3)⁻¹ := by gcongr; exact min_le_left _ _
      _ = _ := one_mul _
  unfold pp
  split_ifs with c1 c2 c2
  · rw [← mul_inv]
    exact a1.trans (by gcongr)
  · rw [← mul_inv]
    refine a2.trans ?_
    have : √|h| ≤ 1 := Real.sqrt_le_one.2 c1
    have h3 : √|k| ^ 3 ≤ r ^ 3 := by
      have : 1 ≤ √|k| := Real.one_le_sqrt.2 (not_le.1 c2).le
      gcongr
      nlinarith
    gcongr
    calc _ ≤ 1 * √|k| ^ 3 := by gcongr
      _ ≤ _ := by rw [one_mul]; exact h3
  · rw [← mul_inv]
    refine a2.trans ?_
    have : √|k| ≤ 1 := Real.sqrt_le_one.2 c2
    have h3 : √|h| ^ 3 ≤ r ^ 3 := by
      have : 1 ≤ √|h| := Real.one_le_sqrt.2 (not_le.1 c1).le
      gcongr
      nlinarith
    gcongr
    calc _ ≤ √|h| ^ 3 * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; exact h3
  · rw [← mul_inv, ← mul_pow]
    exact a2.trans (by gcongr)

theorem exp_diff {x y : ℝ} : (Real.exp x - Real.exp y) ^ 2
    ≤ (Real.exp x ^ 2 + Real.exp y ^ 2) * (x - y) ^ 2 := by
  wlog h : x ≤ y generalizing x y
  · have := this (le_of_not_ge h)
    nlinarith
  have e : Real.exp x = Real.exp y * Real.exp (x - y) := by rw [← Real.exp_add]; ring_nf
  have b1 : Real.exp (x - y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have b2 := Real.add_one_le_exp (x - y)
  have b3 : (1 - Real.exp (x - y)) ^ 2 ≤ (x - y) ^ 2 := by nlinarith
  calc (Real.exp x - Real.exp y) ^ 2 = Real.exp y ^ 2 * (1 - Real.exp (x - y)) ^ 2 := by rw [e]; ring
    _ ≤ Real.exp y ^ 2 * (x - y) ^ 2 := by gcongr
    _ ≤ _ := by gcongr; nlinarith [sq_nonneg (Real.exp x)]

theorem M_bound (h y y' : ℝ) : ‖mul h y' 1 - mul 0 y 1‖ ^ 2 ≤ 4 * Real.pi ^ 2 *
    (Real.exp (-(4 * Real.pi * y')) + Real.exp (-(4 * Real.pi * y))) *
      min 1 (h ^ 2 + (y' - y) ^ 2) := by
  set r := Real.exp (-(2 * Real.pi * y')) with hr
  set q := Real.exp (-(2 * Real.pi * y)) with hq
  have r0 : 0 < r := Real.exp_pos _
  have q0 : 0 < q := Real.exp_pos _
  have r2 : Real.exp (-(4 * Real.pi * y')) = r ^ 2 := by
    rw [hr, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have q2 : Real.exp (-(4 * Real.pi * y)) = q ^ 2 := by
    rw [hq, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have m1 : mul h y' 1 - mul 0 y 1 = ⟨r * Real.cos (2 * Real.pi * h) - q, r * Real.sin (2 * Real.pi * h)⟩ := by
    apply Complex.ext
    · simp [mul, Complex.exp_re, hr, hq]
    · simp [mul, Complex.exp_im, hr]
  have e : ‖mul h y' 1 - mul 0 y 1‖ ^ 2 = (r - q) ^ 2 + 2 * (r * q) * (1 - Real.cos (2 * Real.pi * h)) := by
    rw [m1, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * h)]
  have c1 := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * h)
  have c2 := Real.neg_one_le_cos (2 * Real.pi * h)
  have d := exp_diff (x := -(2 * Real.pi * y')) (y := -(2 * Real.pi * y))
  rw [← hr, ← hq] at d
  have rq : 0 < r * q := by positivity
  have s2 := sq_nonneg (r - q)
  have p3 := Real.pi_gt_three
  rw [e, r2, q2]
  rcases min_choice 1 (h ^ 2 + (y' - y) ^ 2) with m | m <;> rw [m]
  · have : 2 * (r * q) * (1 - Real.cos (2 * Real.pi * h)) ≤ 2 * (r * q) * 2 := by gcongr; linarith
    have : 4 * 9 * (r ^ 2 + q ^ 2) ≤ 4 * Real.pi ^ 2 * (r ^ 2 + q ^ 2) := by gcongr; nlinarith
    nlinarith [sq_nonneg (r + q)]
  · have : 2 * (r * q) * (1 - Real.cos (2 * Real.pi * h)) ≤ 2 * (r * q) * ((2 * Real.pi * h) ^ 2 / 2) := by
      gcongr; linarith
    have : 2 * (r * q) * ((2 * Real.pi * h) ^ 2 / 2) ≤ (r ^ 2 + q ^ 2) * (2 * Real.pi * h) ^ 2 := by
      have : 0 ≤ (r - q) ^ 2 * (2 * Real.pi * h) ^ 2 := by positivity
      nlinarith [mul_nonneg (add_nonneg (sq_nonneg r) (sq_nonneg q)) (sq_nonneg (2 * Real.pi * h))]
    nlinarith

theorem integrand_bound {h y y' : ℝ} (hh : h ≠ 0) (hk : y' - y ≠ 0) :
    ‖mul h y' 1 - mul 0 y 1‖ₑ ^ 2 * ker (1 / 2) h (y' - y) ≤
      ENNReal.ofReal (4 * Real.pi ^ 2) *
      ((ENNReal.ofReal (Real.exp (-(4 * Real.pi * y'))) + ENNReal.ofReal (Real.exp (-(4 * Real.pi * y)))) *
      (ENNReal.ofReal (pp h) * ENNReal.ofReal (pp (y' - y)))) := by
  set r := ‖(⟨h, y' - y⟩ : ℂ)‖ with hr
  have r2 : r ^ 2 = h ^ 2 + (y' - y) ^ 2 := by
    rw [hr, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]; ring
  have r0 : 0 < r := by
    rw [hr, norm_pos_iff]; intro h0; exact hh (congrArg Complex.re h0)
  have k : ker (1 / 2) h (y' - y) = ENNReal.ofReal ((r ^ 3)⁻¹) := by
    rw [ker, ← ofReal_norm, ← hr, show (2 + 2 * (1 / 2) : ℝ) = (3 : ℕ) by norm_num,
      ENNReal.rpow_natCast, ← ENNReal.ofReal_pow r0.le, ENNReal.ofReal_inv_of_pos (by positivity)]
  rw [k, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (pp_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have b := M_bound h y y'
  rw [← r2] at b
  calc _ ≤ _ := mul_le_mul_of_nonneg_right b (by positivity)
    _ = 4 * Real.pi ^ 2 * ((Real.exp (-(4 * Real.pi * y')) + Real.exp (-(4 * Real.pi * y))) *
      (min 1 (r ^ 2) * (r ^ 3)⁻¹)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pp_bound hh hk r0 r2)
        (by positivity)) (by positivity)

theorem Phi_fin : Phi (1 / 2) (Ioi 0) 1 ≠ ∞ := by
  set E : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (-(4 * Real.pi * y))) with hE
  set q : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (pp t) with hq
  have qm : Measurable q := pp_meas.ennreal_ofReal
  have Em : Measurable E := by unfold E; fun_prop
  have Q : ∫⁻ t, q t ≠ ∞ := pp_int.lintegral_lt_top.ne
  have EI : ∫⁻ y in Ioi 0, E y ≠ ∞ := by
    have h := integrableOn_exp_mul_Ioi (a := -(4 * Real.pi)) (by have := Real.pi_pos; linarith) 0
    have := h.lintegral_lt_top.ne
    simpa [E, neg_mul] using this
  set c := ENNReal.ofReal (4 * Real.pi ^ 2) with hc
  have c0 : c ≠ ∞ := ENNReal.ofReal_ne_top
  have b1 : ∀ y y' : ℝ, y' ≠ y → ∫⁻ h, ‖mul h y' 1 - mul 0 y 1‖ₑ ^ 2 * ker (1 / 2) h (y' - y)
      ≤ c * (∫⁻ t, q t) * (E y' * q (y' - y) + E y * q (y' - y)) := by
    intro y y' hy
    calc _ ≤ ∫⁻ h, (c * (E y' + E y) * q (y' - y)) * q h := by
          apply lintegral_mono_ae
          filter_upwards [Measure.ae_ne volume (0:ℝ)] with h hh
          refine (integrand_bound hh (sub_ne_zero.2 hy)).trans (le_of_eq ?_)
          simp only [E, q, c]; ring
      _ = _ := by rw [lintegral_const_mul _ qm]; ring
  have m2 : Measurable (fun p : ℝ × ℝ => E p.2 * q (p.2 - p.1)) :=
    (Em.comp measurable_snd).mul (qm.comp (measurable_snd.sub measurable_fst))
  have m3 : Measurable (fun p : ℝ × ℝ => E p.1 * q (p.2 - p.1)) :=
    (Em.comp measurable_fst).mul (qm.comp (measurable_snd.sub measurable_fst))
  have m2' : ∀ y, Measurable (fun y' => E y' * q (y' - y)) := fun y =>
    Em.mul (qm.comp (measurable_id.sub measurable_const))
  have m3' : ∀ y, Measurable (fun y' => E y * q (y' - y)) := fun y =>
    (qm.comp (measurable_id.sub measurable_const)).const_mul _
  have i1 : ∫⁻ y in Ioi (0:ℝ), ∫⁻ y' in Ioi (0:ℝ), E y' * q (y' - y)
      ≤ (∫⁻ y in Ioi 0, E y) * ∫⁻ t, q t := by
    rw [lintegral_lintegral_swap (f := fun y y' => E y' * q (y' - y)) m2.aemeasurable,
      ← lintegral_mul_const _ Em]
    refine lintegral_mono fun y' => ?_
    rw [lintegral_const_mul _ (show Measurable (fun x => q (y' - x)) from
      qm.comp (measurable_const.sub measurable_id))]
    exact mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans
      (lintegral_sub_left_eq_self (μ := volume) q y').le) _
  have i2 : ∫⁻ y in Ioi (0:ℝ), ∫⁻ y' in Ioi (0:ℝ), E y * q (y' - y)
      ≤ (∫⁻ y in Ioi 0, E y) * ∫⁻ t, q t := by
    rw [← lintegral_mul_const _ Em]
    refine lintegral_mono fun y => ?_
    rw [lintegral_const_mul _ (show Measurable (fun x => q (x - y)) from
      qm.comp (measurable_id.sub measurable_const))]
    exact mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans
      (lintegral_sub_right_eq_self (μ := volume) q y).le) _
  refine ne_top_of_le_ne_top (b := c * (∫⁻ t, q t) * ((∫⁻ y in Ioi 0, E y) * (∫⁻ t, q t)
    + (∫⁻ y in Ioi 0, E y) * ∫⁻ t, q t)) ?_ ?_
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top c0 Q)
      (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top EI Q, ENNReal.mul_ne_top EI Q⟩)
  · have cQ := ENNReal.mul_ne_top c0 Q
    unfold Phi
    calc _ ≤ ∫⁻ y in Ioi (0:ℝ), ∫⁻ y' in Ioi (0:ℝ),
          c * (∫⁻ t, q t) * (E y' * q (y' - y) + E y * q (y' - y)) := by
          refine lintegral_mono fun y => lintegral_mono_ae ?_
          filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume y)] with y' hy'
          exact b1 y y' hy'
      _ = c * (∫⁻ t, q t) * (∫⁻ y in Ioi (0:ℝ), ∫⁻ y' in Ioi (0:ℝ),
          (E y' * q (y' - y) + E y * q (y' - y))) := by
          simp_rw [lintegral_const_mul' _ _ cQ]
      _ ≤ _ := by
          gcongr
          have : ∀ y, ∫⁻ y' in Ioi (0:ℝ), (E y' * q (y' - y) + E y * q (y' - y))
              = (∫⁻ y' in Ioi (0:ℝ), E y' * q (y' - y)) + ∫⁻ y' in Ioi (0:ℝ), E y * q (y' - y) :=
            fun y => lintegral_add_left (m2' y) _
          simp_rw [this]
          rw [lintegral_add_left m2.lintegral_prod_right']
          exact add_le_add i1 i2

/-! ### Harmonicity -/

theorem int_ker (x : ℝ) {y : ℝ} (hy : 0 < y) : Integrable (fun t : ℝ => ((x - t) ^ 2 + y ^ 2)⁻¹) := by
  have h := ((integrable_inv_one_add_sq.comp_div hy.ne').comp_sub_left x).const_mul (y ^ 2)⁻¹
  refine h.congr (Eventually.of_forall fun t => ?_)
  simp only
  rw [← mul_inv]
  congr 1
  field_simp
  ring

theorem ne_line {z : ℂ} (hz : 0 < z.im) (t : ℝ) : (t : ℂ) - z ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp at this; exact hz.ne' this

theorem nsq (z : ℂ) (t : ℝ) : ‖(t : ℂ) - z‖ ^ 2 = (z.re - t) ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring

theorem cauchy_memLp {z : ℂ} (hz : 0 < z.im) : MemLp (fun t : ℝ => ((t : ℂ) - z)⁻¹) 2 := by
  have c : Continuous (fun t : ℝ => ((t : ℂ) - z)⁻¹) :=
    (Complex.continuous_ofReal.sub continuous_const).inv₀ (ne_line hz)
  rw [memLp_two_iff_integrable_sq_norm c.aestronglyMeasurable]
  refine (int_ker z.re hz).congr (Eventually.of_forall fun t => ?_)
  simp only
  rw [norm_inv, inv_pow, nsq]

theorem cauchy_int {f : ℝ → ℂ} (hf : MemLp f 2) {z : ℂ} (hz : 0 < z.im) :
    Integrable (fun t : ℝ => ((t : ℂ) - z)⁻¹ * f t) := (cauchy_memLp hz).integrable_mul hf

theorem cauchy_deriv {f : ℝ → ℂ} (hf : MemLp f 2) {z₀ : ℂ} (hz : 0 < z₀.im) :
    HasDerivAt (fun z : ℂ => ∫ t : ℝ, ((t : ℂ) - z)⁻¹ * f t)
      (∫ t : ℝ, (((t : ℂ) - z₀) ^ 2)⁻¹ * f t) z₀ := by
  set r := z₀.im / 2 with hr
  have r0 : 0 < r := by positivity
  have im_pos : ∀ z ∈ Metric.ball z₀ r, r ≤ z.im := by
    intro z hzb
    have h1 : |(z - z₀).im| ≤ ‖z - z₀‖ := Complex.abs_im_le_norm _
    have h2 : ‖z - z₀‖ < r := by simpa [dist_eq_norm] using hzb
    rw [Complex.sub_im] at h1
    have := (abs_le.1 (h1.trans h2.le)).1
    linarith
  have hi := (cauchy_int hf hz)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball z₀ r)
    (F' := fun (z : ℂ) (t : ℝ) => (((t : ℂ) - z) ^ 2)⁻¹ * f t)
    (bound := fun t : ℝ => 2 * r⁻¹ * ‖((t : ℂ) - z₀)⁻¹ * f t‖)
    (Metric.ball_mem_nhds _ r0) ?_ hi ?_ ?_ (hi.norm.const_mul _) ?_).2
  · filter_upwards [Metric.ball_mem_nhds z₀ r0] with z hzb
    exact (cauchy_int hf (r0.trans_le (im_pos z hzb))).1
  · have c : Continuous (fun t : ℝ => (((t : ℂ) - z₀) ^ 2)⁻¹) :=
      ((Complex.continuous_ofReal.sub continuous_const).pow 2).inv₀
        (fun t => pow_ne_zero 2 (ne_line hz t))
    exact c.aestronglyMeasurable.mul hf.1
  · refine Eventually.of_forall fun t z hzb => ?_
    have zi := r0.trans_le (im_pos z hzb)
    have n1 : 0 < ‖(t : ℂ) - z‖ := norm_pos_iff.2 (ne_line zi t)
    have n0 : 0 < ‖(t : ℂ) - z₀‖ := norm_pos_iff.2 (ne_line hz t)
    have h1 : r ≤ ‖(t : ℂ) - z‖ := by
      have := Complex.abs_im_le_norm ((t : ℂ) - z)
      have e : |((t : ℂ) - z).im| = z.im := by simp [abs_of_pos zi]
      rw [e] at this
      exact (im_pos z hzb).trans this
    have h2 : ‖(t : ℂ) - z₀‖ ≤ 2 * ‖(t : ℂ) - z‖ := by
      have h3 : ‖z - z₀‖ < r := by simpa [dist_eq_norm] using hzb
      have h4 : ‖(t : ℂ) - z₀‖ ≤ ‖(t : ℂ) - z‖ + ‖z - z₀‖ := by
        simpa using norm_add_le ((t : ℂ) - z) (z - z₀)
      linarith
    rw [_root_.norm_mul, _root_.norm_mul, ← mul_assoc, norm_inv, norm_inv, norm_pow]
    gcongr
    calc (‖(t : ℂ) - z‖ ^ 2)⁻¹ ≤ (r * (‖(t : ℂ) - z₀‖ / 2))⁻¹ := by
          rw [pow_two]; gcongr; linarith
      _ = _ := by field_simp
  · refine Eventually.of_forall fun t z hzb => ?_
    have zi := r0.trans_le (im_pos z hzb)
    have h := ((hasDerivAt_id z).const_sub (t : ℂ)).inv (ne_line zi t)
    have h' := h.mul_const (f t)
    convert! h' using 1
    simp [div_eq_mul_inv]

theorem poisson_im {f : ℝ → ℝ} (hf : MemLp f 2) {z : ℂ} (hz : 0 < z.im) :
    OMA.S_mo_378439_c2.poisson f z
      = (((1 / Real.pi : ℝ) : ℂ) * ∫ t : ℝ, (((t : ℝ) : ℂ) - z)⁻¹ * ((f t : ℝ) : ℂ)).im := by
  have hi := cauchy_int hf.ofReal hz
  rw [Complex.im_ofReal_mul]
  have e := integral_im hi
  have e' : ∫ t : ℝ, ((((t : ℝ) : ℂ) - z)⁻¹ * ((f t : ℝ) : ℂ)).im =
      (∫ t : ℝ, (((t : ℝ) : ℂ) - z)⁻¹ * ((f t : ℝ) : ℂ)).im := e
  rw [← e', ← integral_const_mul, OMA.S_mo_378439_c2.poisson]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  rw [Complex.im_mul_ofReal, Complex.inv_im, Complex.normSq_eq_norm_sq, nsq]
  simp
  ring

theorem harmonic {f : ℝ → ℝ} (hf : MemLp f 2) :
    InnerProductSpace.HarmonicOnNhd (OMA.S_mo_378439_c2.poisson f) OMA.S_mo_378439_c2.upperHalf := by
  intro z hz
  have ho : IsOpen OMA.S_mo_378439_c2.upperHalf := isOpen_lt continuous_const Complex.continuous_im
  have hd : DifferentiableOn ℂ (fun z : ℂ => ((1 / Real.pi : ℝ) : ℂ) *
      ∫ t : ℝ, (((t : ℝ) : ℂ) - z)⁻¹ * ((f t : ℝ) : ℂ)) OMA.S_mo_378439_c2.upperHalf := fun w hw =>
    ((cauchy_deriv hf.ofReal hw).const_mul _).differentiableAt.differentiableWithinAt
  have ha := (hd.analyticAt (ho.mem_nhds hz)).harmonicAt_im
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 ha
  filter_upwards [ho.mem_nhds hz] with w hw
  exact poisson_im hf hw

end

end OMA.P378

namespace OMA.P378

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal FourierTransform ComplexConjugate
open OMA.S_mo_378439_c2

noncomputable section

/-! ### Assembly -/

theorem Phi_half {ξ : ℝ} (h : ξ ≠ 0) : Phi (1 / 2) (Ioi 0) ξ = Phi (1 / 2) (Ioi 0) 1 := by
  have key : ∀ x : ℝ, 0 < x → Phi (1 / 2) (Ioi 0) x = Phi (1 / 2) (Ioi 0) 1 := by
    intro x hx
    rw [Phi_scale hx (by norm_num) measurableSet_Ioi measurableSet_Ioi
      (fun t => by simp only [mem_Ioi]; exact (mul_pos_iff_of_pos_left hx).symm)]
    norm_num
  rcases lt_or_gt_of_ne h with h1 | h1
  · rw [← Phi_neg]; exact key _ (neg_pos.2 h1)
  · exact key _ h1

theorem hof {f : ℝ → ℝ} (hf : MemLp f 2) : MemLp (fun t => (f t : ℂ)) 2 := hf.ofReal

theorem pc_real (f : ℝ → ℝ) (z : ℂ) : pc (fun t => (f t : ℂ)) z = (poisson f z : ℂ) := by
  rw [pc, poisson, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  rw [← Complex.ofReal_mul]

theorem eLp_real (f : ℝ → ℝ) : eLpNorm (fun t => (f t : ℂ)) 2 = eLpNorm f 2 :=
  eLpNorm_congr_norm_ae (Eventually.of_forall fun t => by simp)

theorem semi_real (s : ℝ) (Ω : Set ℂ) (f : ℝ → ℝ) :
    seminormSq s Ω (poisson f) = Ec s Ω (pc (fun t => (f t : ℂ))) := by
  unfold seminormSq Ec
  simp_rw [pc_real, ← Complex.ofReal_sub]
  refine lintegral_congr fun z => lintegral_congr fun w => ?_
  rw [← ofReal_norm (((_ : ℝ) : ℂ)), Complex.norm_real, ofReal_norm]

theorem semi_half {f : ℝ → ℝ} (hf : MemLp f 2) :
    seminormSq (1 / 2) upperHalf (poisson f) = Phi (1 / 2) (Ioi 0) 1 * eLpNorm f 2 ^ 2 := by
  obtain ⟨G, Gm, G2, hG⟩ := exists_G (hof hf)
  rw [semi_real, show upperHalf = reg (Ioi 0) from rfl,
    Ec_eq (hof hf) Gm G2 hG _ measurableSet_Ioi subset_rfl, ← eLp_real, ← norm_G (hof hf) hG,
    ← lintegral_const_mul _ (Gm.enorm.pow_const 2)]
  apply lintegral_congr_ae
  filter_upwards [Measure.ae_ne volume (0:ℝ)] with ξ hξ
  rw [Phi_half hξ]

theorem reg_sq {f : ℝ → ℂ} (hf : MemLp f 2) {G : ℝ → ℂ} (hG2 : MemLp G 2)
    (hG : G =ᵐ[volume] (𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure ℝ))) {Y : Set ℝ}
    (hY : MeasurableSet Y) (hY0 : Y ⊆ Ioi 0) :
    ∫⁻ z in reg Y, ‖pc f z‖ₑ ^ 2 = ∫⁻ y in Y, ∫⁻ ξ, ‖mul 0 y ξ‖ₑ ^ 2 * ‖G ξ‖ₑ ^ 2 := by
  have um : Measurable (pc f) := by
    rw [pc_congr hf.1.ae_eq_mk]; exact pc_meas hf.1.stronglyMeasurable_mk.measurable
  rw [lint_reg (F := fun z => ‖pc f z‖ₑ ^ 2) (um.enorm.pow_const 2)]
  exact setLIntegral_congr_fun hY fun y hy => line_norm hf hG2 hG (hY0 hy)

theorem enorm_real (f : ℝ → ℝ) (z : ℂ) : ‖poisson f z‖ₑ = ‖pc (fun t => (f t : ℂ)) z‖ₑ := by
  rw [pc_real, ← ofReal_norm, ← ofReal_norm, Complex.norm_real]

theorem strip_sq {f : ℝ → ℝ} (hf : MemLp f 2) (T : ℝ) :
    ∫⁻ z in strip T, ‖poisson f z‖ₑ ^ 2 ≤ ENNReal.ofReal T * eLpNorm f 2 ^ 2 := by
  obtain ⟨G, Gm, G2, hG⟩ := exists_G (hof hf)
  simp_rw [enorm_real]
  rw [show strip T = reg (Ioo 0 T) from rfl, reg_sq (hof hf) G2 hG measurableSet_Ioo
    (fun x hx => hx.1), ← eLp_real, ← norm_G (hof hf) hG]
  calc _ ≤ ∫⁻ y in Ioo 0 T, ∫⁻ ξ, ‖G ξ‖ₑ ^ 2 := by
        refine setLIntegral_mono' measurableSet_Ioo fun y hy => lintegral_mono fun ξ => ?_
        have : ‖mul 0 y ξ‖ₑ ≤ 1 := by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.2 (norm_mul_le hy.1.le 0 ξ)
        calc _ ≤ 1 ^ 2 * ‖G ξ‖ₑ ^ 2 := by gcongr
          _ = _ := by rw [one_pow, one_mul]
    _ = _ := by rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]

/-! ### The examples -/

/-- every `L²` function is the Fourier transform of an `L²` function -/
theorem exists_g {G : ℝ → ℂ} (hG : MemLp G 2) : ∃ (g : ℝ → ℂ) (hg : MemLp g 2),
    G =ᵐ[volume] (𝓕 (hg.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) := by
  refine ⟨(𝓕⁻ (hG.toLp G) : Lp ℂ 2 (volume : Measure ℝ)), Lp.memLp _, ?_⟩
  rw [Lp.toLp_coeFn]
  have : (𝓕 (𝓕⁻ (hG.toLp G)) : Lp ℂ 2 (volume : Measure ℝ)) = hG.toLp G :=
    (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply _
  rw [this]
  exact hG.coeFn_toLp.symm

theorem ker_memLp {z : ℂ} (hz : 0 < z.im) :
    MemLp (fun t : ℝ => (((1 / Real.pi) * (z.im / ((z.re - t) ^ 2 + z.im ^ 2)) : ℝ) : ℂ)) 2 := by
  have h := ((cauchy_memLp hz).im.const_mul (1 / Real.pi)).ofReal (K := ℂ)
  refine h.ae_eq (Eventually.of_forall fun t => ?_)
  have e : ((((t : ℂ) - z)⁻¹).im) = z.im / ((z.re - t) ^ 2 + z.im ^ 2) := by
    rw [Complex.inv_im, Complex.normSq_eq_norm_sq, nsq]; simp
  show (((1 / Real.pi) * (((t : ℂ) - z)⁻¹).im : ℝ) : ℂ) = _
  rw [e]

theorem pc_split {g : ℝ → ℂ} (hg : MemLp g 2) {z : ℂ} (hz : 0 < z.im) :
    pc g z = (poisson (fun t => (g t).re) z : ℂ) + (poisson (fun t => (g t).im) z : ℂ) * Complex.I := by
  have hi := (ker_memLp hz).integrable_mul hg
  have a := integral_re hi
  have b := integral_im hi
  apply Complex.ext
  · have a' : ∫ t : ℝ, ((((1 / Real.pi) * (z.im / ((z.re - t) ^ 2 + z.im ^ 2)) : ℝ) : ℂ) * g t).re
      = (pc g z).re := a
    rw [← a']
    simp only [Complex.re_ofReal_mul]
    simp [poisson]
  · have b' : ∫ t : ℝ, ((((1 / Real.pi) * (z.im / ((z.re - t) ^ 2 + z.im ^ 2)) : ℝ) : ℂ) * g t).im
      = (pc g z).im := b
    rw [← b']
    simp only [Complex.im_ofReal_mul]
    simp [poisson]

theorem enorm_split (a b : ℝ) : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ₑ ^ 2 = ‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2 := by
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← Complex.normSq_eq_norm_sq,
    Complex.normSq_add_mul_I, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

theorem poisson_meas {f : ℝ → ℝ} (hf : MemLp f 2) : Measurable (poisson f) := by
  have um : Measurable (pc (fun t => (f t : ℂ))) := by
    rw [pc_congr (hof hf).1.ae_eq_mk]; exact pc_meas (hof hf).1.stronglyMeasurable_mk.measurable
  have : poisson f = fun z => (pc (fun t => (f t : ℂ)) z).re := by
    funext z; rw [pc_real, Complex.ofReal_re]
  rw [this]
  exact Complex.measurable_re.comp um

theorem add_ds {a b : ℂ → ℝ} (ha : Measurable a) {Ω : Set ℂ} {p : ℝ} :
    (∫⁻ z in Ω, ∫⁻ w in Ω, ‖a z - a w‖ₑ ^ 2 / ‖z - w‖ₑ ^ p)
      + (∫⁻ z in Ω, ∫⁻ w in Ω, ‖b z - b w‖ₑ ^ 2 / ‖z - w‖ₑ ^ p)
      = ∫⁻ z in Ω, ∫⁻ w in Ω, (‖a z - a w‖ₑ ^ 2 / ‖z - w‖ₑ ^ p + ‖b z - b w‖ₑ ^ 2 / ‖z - w‖ₑ ^ p) := by
  have m : Measurable (fun q : ℂ × ℂ => ‖a q.1 - a q.2‖ₑ ^ 2 / ‖q.1 - q.2‖ₑ ^ p) :=
    (((ha.comp measurable_fst).sub (ha.comp measurable_snd)).enorm.pow_const 2).div
      ((measurable_fst.sub measurable_snd).enorm.pow_const _)
  rw [← lintegral_add_left m.lintegral_prod_right']
  refine lintegral_congr fun z => ?_
  have m' : Measurable (fun w : ℂ => ‖a z - a w‖ₑ ^ 2 / ‖z - w‖ₑ ^ p) :=
    ((measurable_const.sub ha).enorm.pow_const 2).div
      ((measurable_const.sub measurable_id).enorm.pow_const _)
  rw [← lintegral_add_left m']

theorem exists_real {Y : Set ℝ} (hY : MeasurableSet Y) (hY0 : Y ⊆ Ioi 0) (s : ℝ) {g : ℝ → ℂ}
    (hg : MemLp g 2) (h : Ec s (reg Y) (pc g) = ∞) :
    ∃ f : ℝ → ℝ, MemLp f 2 ∧ seminormSq s (reg Y) (poisson f) = ∞ := by
  have h1 : MemLp (fun t => (g t).re) 2 := hg.re
  have h2 : MemLp (fun t => (g t).im) 2 := hg.im
  by_contra hc
  push Not at hc
  have a := hc _ h1
  have b := hc _ h2
  apply ENNReal.add_ne_top.2 ⟨a, b⟩
  rw [← h]
  rw [seminormSq, seminormSq, add_ds (poisson_meas h1), Ec]
  refine setLIntegral_congr_fun (meas_reg hY) fun z hz =>
    setLIntegral_congr_fun (meas_reg hY) fun w hw => ?_
  have e : pc g z - pc g w
      = ((poisson (fun t => (g t).re) z - poisson (fun t => (g t).re) w : ℝ) : ℂ)
        + ((poisson (fun t => (g t).im) z - poisson (fun t => (g t).im) w : ℝ) : ℂ) * Complex.I := by
    rw [pc_split hg (hY0 hz), pc_split hg (hY0 hw)]; push_cast; ring
  rw [e, enorm_split, ENNReal.add_div]

theorem inv_top {S : Set ℝ} (hS : MeasurableSet S) (hS0 : S ⊆ Ioi 0)
    (h : ¬ IntegrableOn (fun x : ℝ => x⁻¹) S) : ∫⁻ x in S, ENNReal.ofReal x⁻¹ = ∞ := by
  by_contra hc
  apply h
  refine ⟨measurable_inv.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal]
  · exact lt_top_iff_ne_top.2 hc
  · filter_upwards [ae_restrict_mem hS] with x hx
    exact (inv_pos.2 (hS0 hx)).le

theorem not_int_one : ¬ IntegrableOn (fun x : ℝ => x⁻¹) (Ioc 0 1) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  intro h
  rcases intervalIntegrable_inv_iff.1 h with h | h
  · norm_num at h
  · exact h left_mem_uIcc

/-- the function `ξ ^ (-s)` cut off to `S` -/
def cut (s : ℝ) (S : Set ℝ) : ℝ → ℂ := S.indicator fun ξ => ((ξ ^ (-s) : ℝ) : ℂ)

theorem cut_meas (s : ℝ) {S : Set ℝ} (hS : MeasurableSet S) : Measurable (cut s S) :=
  Measurable.indicator (by fun_prop) hS

theorem cut_sq {s ξ : ℝ} {S : Set ℝ} (hS0 : S ⊆ Ioi 0) (hξ : ξ ∈ S) :
    ‖cut s S ξ‖ₑ ^ 2 = ENNReal.ofReal (ξ ^ (-(2 * s))) := by
  have h0 : (0:ℝ) < ξ := hS0 hξ
  rw [cut, indicator_of_mem hξ, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_mul_natCast h0.le]
  congr 2; push_cast; ring

theorem cut_memLp {s : ℝ} {S : Set ℝ} (hS : MeasurableSet S) (hS0 : S ⊆ Ioi 0)
    (h : IntegrableOn (fun x : ℝ => x ^ (-(2 * s))) S) : MemLp (cut s S) 2 := by
  refine ⟨(cut_meas s hS).aestronglyMeasurable, ?_⟩
  have h2 : eLpNorm (cut s S) 2 ^ 2 ≠ ∞ := by
    rw [sq_eLpNorm]
    have e : ∀ ξ, ‖cut s S ξ‖ₑ ^ 2 = S.indicator (fun ξ => ENNReal.ofReal (ξ ^ (-(2 * s)))) ξ := by
      intro ξ
      by_cases hξ : ξ ∈ S
      · rw [cut_sq hS0 hξ, indicator_of_mem hξ]
      · rw [cut, indicator_of_notMem hξ, indicator_of_notMem hξ]; simp
    simp_rw [e]
    rw [lintegral_indicator hS]
    exact h.lintegral_lt_top.ne
  exact lt_top_iff_ne_top.2 fun h3 => h2 (by rw [h3]; rfl)

theorem Ec_cut {s : ℝ} {S Y : Set ℝ} (hS : MeasurableSet S) (hS0 : S ⊆ Ioi 0)
    (hY : MeasurableSet Y) (hY0 : Y ⊆ Ioi 0)
    (h : IntegrableOn (fun x : ℝ => x ^ (-(2 * s))) S)
    (h' : ¬ IntegrableOn (fun x : ℝ => x⁻¹) S) {c : ℝ≥0∞} (hc : c ≠ 0)
    (hP : ∀ ξ ∈ S, ENNReal.ofReal (ξ ^ (2 * s - 1)) * c ≤ Phi s Y ξ) :
    ∃ f : ℝ → ℝ, MemLp f 2 ∧ seminormSq s (reg Y) (poisson f) = ∞ := by
  obtain ⟨g, hg, hG⟩ := exists_g (cut_memLp hS hS0 h)
  refine exists_real hY hY0 s hg ?_
  rw [Ec_eq hg (cut_meas s hS) (cut_memLp hS hS0 h) hG s hY hY0, eq_top_iff]
  calc ∞ = c * ∫⁻ x in S, ENNReal.ofReal x⁻¹ := by rw [inv_top hS hS0 h', ENNReal.mul_top hc]
    _ = ∫⁻ x in S, c * ENNReal.ofReal x⁻¹ :=
      (lintegral_const_mul _ measurable_inv.ennreal_ofReal).symm
    _ ≤ ∫⁻ ξ in S, Phi s Y ξ * ‖cut s S ξ‖ₑ ^ 2 := by
      refine setLIntegral_mono' hS fun ξ hξ => ?_
      have h0 : (0:ℝ) < ξ := hS0 hξ
      rw [cut_sq hS0 hξ]
      refine le_trans (le_of_eq ?_) (mul_le_mul_left (hP ξ hξ) _)
      rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add h0, mul_comm,
        ← Real.rpow_neg_one]
      congr 3; ring
    _ ≤ _ := setLIntegral_le_lintegral _ _

theorem ex_high {s : ℝ} (hs : 1 / 2 < s) {T : ℝ} (hT : 0 < T) :
    ∃ f : ℝ → ℝ, MemLp f 2 ∧ seminormSq s (strip T) (poisson f) = ∞ := by
  have s0 : 0 < s := by linarith
  refine Ec_cut (S := Ioi 1) (Y := Ioo 0 T) measurableSet_Ioi (fun x hx => lt_trans (one_pos (α := ℝ)) hx)
    measurableSet_Ioo (fun x hx => hx.1) (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos)
    not_integrableOn_Ioi_inv (Phi_pos s0 hT) ?_
  intro ξ hξ
  have h1 : (1:ℝ) < ξ := hξ
  have h0 : (0:ℝ) < ξ := lt_trans one_pos h1
  rw [Phi_scale h0 s0 measurableSet_Ioo (Z := Ioo 0 (ξ * T)) measurableSet_Ioo
    (fun x => by
      simp only [mem_Ioo, mul_pos_iff_of_pos_left h0, mul_lt_mul_iff_right₀ h0])]
  exact mul_le_mul_right (Phi_mono (Ioo_subset_Ioo_right (by nlinarith)) 1) _

theorem ex_low {s : ℝ} (s0 : 0 < s) (hs : s < 1 / 2) :
    ∃ f : ℝ → ℝ, MemLp f 2 ∧ seminormSq s upperHalf (poisson f) = ∞ := by
  have hi : IntegrableOn (fun x : ℝ => x ^ (-(2 * s))) (Ioc 0 1) := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(2 * s))
      (by linarith))
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
  refine Ec_cut (S := Ioc 0 1) (Y := Ioi 0) measurableSet_Ioc (fun x hx => hx.1)
    measurableSet_Ioi subset_rfl hi not_int_one (Phi_pos s0 one_pos) ?_
  intro ξ hξ
  have h0 : (0:ℝ) < ξ := hξ.1
  rw [Phi_scale h0 s0 measurableSet_Ioi (Z := Ioi 0) measurableSet_Ioi
    (fun x => by simp only [mem_Ioi]; exact (mul_pos_iff_of_pos_left h0).symm)]
  exact mul_le_mul_right (Phi_mono (fun x hx => hx.1) 1) _

theorem ex_L2 : ∃ f : ℝ → ℝ, MemLp f 2 ∧ ∫⁻ z in upperHalf, ‖poisson f z‖ₑ ^ 2 = ∞ := by
  have h : IntegrableOn (fun x : ℝ => x ^ (-(2 * (0:ℝ)))) (Ioc 0 1) := by simp
  have hS0 : Ioc (0:ℝ) 1 ⊆ Ioi 0 := fun x hx => hx.1
  have hGm := cut_meas 0 (measurableSet_Ioc (a := (0:ℝ)) (b := 1))
  have hG2 := cut_memLp measurableSet_Ioc hS0 h
  obtain ⟨g, hg, hG⟩ := exists_g hG2
  have top : ∫⁻ z in reg (Ioi 0), ‖pc g z‖ₑ ^ 2 = ∞ := by
    rw [reg_sq hg hG2 hG measurableSet_Ioi subset_rfl]
    have m : Measurable (fun p : ℝ × ℝ => ‖mul 0 p.1 p.2‖ₑ ^ 2 * ‖cut 0 (Ioc 0 1) p.2‖ₑ ^ 2) := by
      refine Measurable.mul (Measurable.pow_const (Measurable.enorm ?_) 2)
        ((hGm.comp measurable_snd).enorm.pow_const 2)
      have : Continuous (fun p : ℝ × ℝ => mul 0 p.1 p.2) := by unfold mul; fun_prop
      exact this.measurable
    rw [lintegral_lintegral_swap (f := fun y ξ => ‖mul 0 y ξ‖ₑ ^ 2 * ‖cut 0 (Ioc 0 1) ξ‖ₑ ^ 2)
      m.aemeasurable, eq_top_iff]
    set c := ENNReal.ofReal (Real.exp (-(4 * Real.pi))) with hc
    have c0 : c ≠ 0 := by rw [hc, Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
    calc ∞ = c * ∫⁻ x in Ioc 0 1, ENNReal.ofReal x⁻¹ := by
          rw [inv_top measurableSet_Ioc hS0 not_int_one, ENNReal.mul_top c0]
      _ = ∫⁻ x in Ioc 0 1, c * ENNReal.ofReal x⁻¹ :=
        (lintegral_const_mul _ measurable_inv.ennreal_ofReal).symm
      _ ≤ ∫⁻ ξ in Ioc 0 1, ∫⁻ y in Ioi 0, ‖mul 0 y ξ‖ₑ ^ 2 * ‖cut 0 (Ioc 0 1) ξ‖ₑ ^ 2 := by
        refine setLIntegral_mono' measurableSet_Ioc fun ξ hξ => ?_
        have h0 : (0:ℝ) < ξ := hξ.1
        rw [cut_sq hS0 hξ]
        calc c * ENNReal.ofReal ξ⁻¹ = ∫⁻ y in Ioo 0 ξ⁻¹, c := by
              rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
          _ ≤ ∫⁻ y in Ioo 0 ξ⁻¹, ‖mul 0 y ξ‖ₑ ^ 2 * ENNReal.ofReal (ξ ^ (-(2 * (0:ℝ)))) := by
              refine setLIntegral_mono' measurableSet_Ioo fun y hy => ?_
              have hy1 : y * ξ ≤ 1 := by
                have := mul_le_mul_of_nonneg_right hy.2.le h0.le
                rwa [inv_mul_cancel₀ h0.ne'] at this
              rw [mul_zero, neg_zero, Real.rpow_zero, ENNReal.ofReal_one, mul_one, ← ofReal_norm,
                ← ENNReal.ofReal_pow (norm_nonneg _), norm_mul, abs_of_pos h0, ← Real.exp_nat_mul]
              refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
              have := Real.pi_pos
              push_cast
              nlinarith
          _ ≤ _ := lintegral_mono_set (fun y hy => hy.1)
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have h1 : MemLp (fun t => (g t).re) 2 := hg.re
  have h2 : MemLp (fun t => (g t).im) 2 := hg.im
  by_contra hcon
  push Not at hcon
  apply ENNReal.add_ne_top.2 ⟨hcon _ h1, hcon _ h2⟩
  rw [← top, ← lintegral_add_left ((poisson_meas h1).enorm.pow_const 2)]
  refine setLIntegral_congr_fun (meas_reg measurableSet_Ioi) fun z hz => ?_
  rw [pc_split hg hz, enorm_split]

end

end OMA.P378

theorem OMA.solution : type_of% @OMA.S_mo_378439_c2.main := by
  have fin := OMA.P378.Phi_fin
  have pos : OMA.P378.Phi (1 / 2) (Set.Ioi 0) 1 ≠ 0 := fun h =>
    OMA.P378.Phi_pos (s := 1 / 2) (by norm_num) one_pos
      (le_antisymm ((OMA.P378.Phi_mono (fun _ hx => hx.1) 1).trans h.le) zero_le)
  refine ⟨fun f hf => OMA.P378.harmonic hf,
    ⟨(OMA.P378.Phi (1 / 2) (Set.Ioi 0) 1).toNNReal, ENNReal.toNNReal_pos pos fin, fun f hf => ?_⟩,
    fun f hf T _ => OMA.P378.strip_sq hf T, OMA.P378.ex_L2,
    fun s hs _ T hT => OMA.P378.ex_high hs hT, fun s h0 hs => OMA.P378.ex_low h0 hs⟩
  rw [ENNReal.coe_toNNReal fin]
  exact OMA.P378.semi_half hf
