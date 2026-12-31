import OMAStatements.S_arxiv_2606_29993_c2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2606_29993_c2_Base

open MeasureTheory Set OMA.S_arxiv_2606_29993_c2
open scoped ENNReal NNReal FourierTransform Real SchwartzMap BigOperators

noncomputable def projection {d : ℕ} (k : Fin d → ℤ) (v : Space d) : ℝ :=
  ∑ j, (k j : ℝ) * v j

noncomputable def character {d : ℕ} (k : Fin d → ℤ) (x : Space d) : ℂ :=
  Complex.exp ((2 * Real.pi : ℝ) * Complex.I * (projection k x : ℝ))

def velShell (d : ℕ) (n : ℤ) : Set (Space d) :=
  {v : Space d | (2 : ℝ) ^ n ≤ Real.sqrt (∑ m, v m ^ 2) ∧ Real.sqrt (∑ m, v m ^ 2) < (2 : ℝ) ^ (n + 1 : ℤ)}

noncomputable def shellMeasure (d : ℕ) (n : ℤ) : Measure (Space d) :=
  ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℤ) * n)) • (volume : Measure (Space d)).restrict (velShell d n)

/-- Step 2: Localized single-shell, single-dyadic-block mixed-norm interpolation estimate
`L^r_{t,x} → L^{a'}(ν_n; L^r_x)` with gain `2^{-(n+j)(1 - 1/r)}`. -/
def H2 : Prop :=
  ∀ (d : ℕ) (r a' : ℝ), 2 ≤ d → 1 < r → r < 2 → 1 < a' → a' < r / (r - 1) →
    ∃ C : ℝ, 0 < C ∧
      ∀ (n i : ℤ) (j : ℕ) (s : Finset (Fin d → ℤ)) (g : (Fin d → ℤ) → 𝓢(ℝ, ℂ)),
        (∀ k ∈ s, (∀ m : Fin d, |(k m : ℝ)| ≤ (2 : ℝ) ^ ((j : ℤ) + 1)) ∧
          (∃ m : Fin d, (2 : ℝ) ^ ((j : ℤ) - 1) < |(k m : ℝ)|)) →
        (∀ k ∈ s, ∀ τ : ℝ, (|τ| < (2 : ℝ) ^ (i - 1 : ℤ) ∨ (2 : ℝ) ^ (i + 1 : ℤ) < |τ|) →
          𝓕 (g k) τ = 0) →
        positiveLp a' (fun v : Space d =>
          positiveLp r (fun x : Space d =>
            ENNReal.ofReal ‖∑ k ∈ s, 𝓕 (g k) (-projection k v) * character k x‖)
            (torusMeasure d)) (shellMeasure d n) ≤
          ENNReal.ofReal (C * (2 : ℝ) ^ (-((n : ℝ) + (j : ℝ)) * (1 - 1 / r))) *
            positiveLp r (fun z : ℝ × Space d =>
              ENNReal.ofReal ‖∑ k ∈ s, g k z.1 * character k z.2‖)
              ((volume : Measure ℝ).prod (torusMeasure d))

/-- Step 3: Dyadic summation, spatial Bernstein real interpolation, and Marcinkiewicz
summation deriving the dual weighted X-ray estimate on finite Fourier Schwartz polynomials
from `H2`. -/
def H3 : Prop :=
  H2 →
    ∀ (d : ℕ) (p a : ℝ), 2 ≤ d → 2 < p → p / (p - 1) < a → a ≤ p →
      let q : ℝ := p / (p - 1)
      let a' : ℝ := a / (a - 1)
      let b : ℝ := (d : ℝ) * p / ((d : ℝ) + 1)
      let b' : ℝ := b / (b - 1)
      let γ : ℝ := (d : ℝ) * (1 - 1 / a) - 1 / p
      ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset (Fin d → ℤ)) (g : (Fin d → ℤ) → 𝓢(ℝ, ℂ)),
        (0 : Fin d → ℤ) ∉ s →
        positiveLp a' (fun v : Space d =>
          let r := Real.sqrt (∑ i, v i ^ 2)
          positiveLp b' (fun x => ENNReal.ofReal (r ^ (-γ) *
            ‖∑ k ∈ s, 𝓕 (g k) (-projection k v) * character k x‖)) (torusMeasure d)) volume
        ≤ ENNReal.ofReal C *
          positiveLp q (fun z : ℝ × Space d =>
            ENNReal.ofReal ‖∑ k ∈ s, g k z.1 * character k z.2‖)
            ((volume : Measure ℝ).prod (torusMeasure d))


end OMA.P_arxiv_2606_29993_c2_Base


-- Credit: @bigdegenenergy

open MeasureTheory Set Function
open scoped ENNReal FourierTransform Real SchwartzMap BigOperators

namespace OMA.P_arxiv_2606_29993_c2_Dyadic

/-- Smooth compactly supported 1D bump: `1` on `[-1/2, 1/2]`, `0` outside `(-1, 1)`. -/
noncomputable def baseBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

noncomputable def baseBumpSchwartz : 𝓢(ℝ, ℂ) :=
  (baseBump.hasCompactSupport.comp_left (Complex.ofReal_zero)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp baseBump.contDiff)

theorem baseBumpSchwartz_apply (ξ : ℝ) : baseBumpSchwartz ξ = (baseBump ξ : ℂ) := rfl

theorem baseBump_eq_one {ξ : ℝ} (h : |ξ| ≤ 1 / 2) : baseBumpSchwartz ξ = 1 := by
  rw [baseBumpSchwartz_apply]
  have hmem : ξ ∈ Metric.closedBall (0 : ℝ) baseBump.rIn := by
    simpa [Metric.mem_closedBall, Real.dist_eq, baseBump] using h
  rw [baseBump.one_of_mem_closedBall hmem, Complex.ofReal_one]

theorem baseBump_eq_zero {ξ : ℝ} (h : 1 ≤ |ξ|) : baseBumpSchwartz ξ = 0 := by
  rw [baseBumpSchwartz_apply]
  have hle : baseBump.rOut ≤ dist ξ 0 := by
    simpa [Real.dist_eq, baseBump] using h
  rw [baseBump.zero_of_le_dist hle, Complex.ofReal_zero]

theorem norm_baseBump_le_one (ξ : ℝ) : ‖baseBumpSchwartz ξ‖ ≤ 1 := by
  rw [baseBumpSchwartz_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg baseBump.nonneg]
  exact baseBump.le_one

/-- The base Schwartz kernel `h₀ = 𝓕⁻(baseBumpSchwartz)`. -/
noncomputable def baseKernel : 𝓢(ℝ, ℂ) := 𝓕⁻ baseBumpSchwartz

theorem fourier_baseKernel : 𝓕 baseKernel = baseBumpSchwartz :=
  FourierTransform.fourier_fourierInv_eq baseBumpSchwartz

/-- Dilated Schwartz kernel `h_L(t) = L * baseKernel (L * t)` for `L > 0`. -/
noncomputable def dilatedKernel (L : ℝ) (hL : 0 < L) : 𝓢(ℝ, ℂ) :=
  (L : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    ({ toFun := fun t => L * t
       invFun := fun t => L⁻¹ * t
       map_add' := fun x y => mul_add L x y
       map_smul' := fun c x => by simp only [smul_eq_mul, RingHom.id_apply]; ring
       left_inv := fun t => by simp [hL.ne']
       right_inv := fun t => by simp [hL.ne']
       continuous_toFun := by fun_prop
       continuous_invFun := by fun_prop } : ℝ ≃L[ℝ] ℝ) baseKernel

theorem dilatedKernel_apply (L : ℝ) (hL : 0 < L) (t : ℝ) :
    dilatedKernel L hL t = (L : ℂ) * baseKernel (L * t) := by
  simp [dilatedKernel, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]

theorem fourier_dilatedKernel (L : ℝ) (hL : 0 < L) (ξ : ℝ) :
    𝓕 (dilatedKernel L hL) ξ = baseBumpSchwartz (ξ / L) := by
  have h1 : 𝓕 (dilatedKernel L hL) ξ = 𝓕 (dilatedKernel L hL : ℝ → ℂ) ξ := rfl
  rw [h1, Real.fourier_real_eq_integral_exp_smul]
  simp_rw [dilatedKernel_apply, smul_eq_mul]
  have hchange :
      ∫ t : ℝ, Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) * ((L : ℂ) * baseKernel (L * t)) =
      ∫ y : ℝ, Complex.exp (↑(-2 * Real.pi * y * (ξ / L)) * Complex.I) * baseKernel y := by
    have hmul := Measure.integral_comp_mul_left
      (fun y : ℝ => Complex.exp (↑(-2 * Real.pi * y * (ξ / L)) * Complex.I) * baseKernel y) L
    have hL_abs : |L⁻¹| = L⁻¹ := abs_of_pos (inv_pos.mpr hL)
    rw [hL_abs] at hmul
    have hpull :
        (∫ t : ℝ, Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) * ((L : ℂ) * baseKernel (L * t))) =
        (L : ℂ) * ∫ t : ℝ, Complex.exp (↑(-2 * Real.pi * (L * t) * (ξ / L)) * Complex.I) * baseKernel (L * t) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only
      have harg : -2 * Real.pi * (L * t) * (ξ / L) = -2 * Real.pi * t * ξ := by field_simp [hL.ne']
      rw [harg]; ring
    rw [hpull, hmul, Complex.real_smul]
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hL.ne'), one_mul]
  have hbase := congrArg (fun f : 𝓢(ℝ, ℂ) => f (ξ / L)) fourier_baseKernel
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul] at hbase
  simp_rw [smul_eq_mul] at hbase
  exact hchange.trans hbase

/-- Exact `L^σ` scaling of `dilatedKernel`. -/
theorem dilatedKernel_Lp_norm (L σ : ℝ) (hL : 0 < L) (hσ : 1 ≤ σ) :
    (∫⁻ t : ℝ, ENNReal.ofReal ‖dilatedKernel L hL t‖ ^ σ) ^ (1 / σ) =
      ENNReal.ofReal (L ^ (1 - 1 / σ)) * (∫⁻ y : ℝ, ENNReal.ofReal ‖baseKernel y‖ ^ σ) ^ (1 / σ) := by
  have hσ0 : 0 < σ := lt_of_lt_of_le zero_lt_one hσ
  have hnorm (t : ℝ) : ENNReal.ofReal ‖dilatedKernel L hL t‖ ^ σ =
      ENNReal.ofReal (L ^ σ) * ENNReal.ofReal ‖baseKernel (L * t)‖ ^ σ := by
    rw [dilatedKernel_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL,
      ENNReal.ofReal_mul hL.le, ENNReal.mul_rpow_of_nonneg _ _ hσ0.le,
      ENNReal.ofReal_rpow_of_nonneg hL.le hσ0.le]
  simp_rw [hnorm]
  have hscale : (∫⁻ t : ℝ, ENNReal.ofReal ‖baseKernel (L * t)‖ ^ σ) =
      ENNReal.ofReal |L⁻¹| * ∫⁻ y : ℝ, ENNReal.ofReal ‖baseKernel y‖ ^ σ := by
    have hF : Measurable (fun y : ℝ => ENNReal.ofReal ‖baseKernel y‖ ^ σ) := by fun_prop
    calc (∫⁻ t : ℝ, ENNReal.ofReal ‖baseKernel (L * t)‖ ^ σ)
        = ∫⁻ y : ℝ, ENNReal.ofReal ‖baseKernel y‖ ^ σ ∂(Measure.map (L • ·) volume) := by
          simpa [smul_eq_mul] using (lintegral_map hF (measurable_const_smul L)).symm
      _ = ENNReal.ofReal |L⁻¹| * ∫⁻ y : ℝ, ENNReal.ofReal ‖baseKernel y‖ ^ σ := by
          rw [Measure.map_addHaar_smul volume hL.ne']
          simp [Module.finrank_self, lintegral_smul_measure]
  rw [lintegral_const_mul _ (by fun_prop), hscale,
    abs_of_pos (inv_pos.mpr hL), ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hL.le _)]
  have h1 : L ^ σ * L⁻¹ = L ^ (σ - 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hL, sub_eq_add_neg]
  rw [h1, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hL.le _) (by positivity),
    ← Real.rpow_mul hL.le]
  congr 3
  field_simp [hσ0.ne']

theorem baseKernel_Lp_ne_top (σ : ℝ) (hσ : 1 ≤ σ) :
    (∫⁻ y : ℝ, ENNReal.ofReal ‖baseKernel y‖ ^ σ) ^ (1 / σ) ≠ ⊤ := by
  have hσ0 : 0 < σ := lt_of_lt_of_le zero_lt_one hσ
  have hmem : MemLp baseKernel (ENNReal.ofReal σ) volume := baseKernel.memLp (ENNReal.ofReal σ)
  have hlt := hmem.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hσ0]) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hσ0.le] at hlt
  simpa only [ofReal_norm] using hlt.ne

/-! ### Temporal dyadic blocks -/

noncomputable def timeMult (i : ℤ) (τ : ℝ) : ℂ :=
  baseBumpSchwartz ((2 : ℝ) ^ (-(i + 1) : ℤ) * τ) -
    baseBumpSchwartz ((2 : ℝ) ^ (-i : ℤ) * τ)

noncomputable def timeMultWide (i : ℤ) (τ : ℝ) : ℂ :=
  baseBumpSchwartz ((2 : ℝ) ^ (-(i + 2) : ℤ) * τ) -
    baseBumpSchwartz ((2 : ℝ) ^ (-(i - 1) : ℤ) * τ)

noncomputable def timeKernel (i : ℤ) : 𝓢(ℝ, ℂ) :=
  dilatedKernel ((2 : ℝ) ^ (i + 1 : ℤ)) (zpow_pos zero_lt_two _) -
    dilatedKernel ((2 : ℝ) ^ i) (zpow_pos zero_lt_two _)

noncomputable def timeKernelWide (i : ℤ) : 𝓢(ℝ, ℂ) :=
  dilatedKernel ((2 : ℝ) ^ (i + 2 : ℤ)) (zpow_pos zero_lt_two _) -
    dilatedKernel ((2 : ℝ) ^ (i - 1 : ℤ)) (zpow_pos zero_lt_two _)

theorem fourier_timeKernel (i : ℤ) (τ : ℝ) :
    𝓕 (timeKernel i) τ = timeMult i τ := by
  dsimp [timeKernel, timeMult]
  have hsub : 𝓕 (dilatedKernel ((2 : ℝ) ^ (i + 1 : ℤ)) (zpow_pos zero_lt_two _) -
      dilatedKernel ((2 : ℝ) ^ i) (zpow_pos zero_lt_two _)) =
      𝓕 (dilatedKernel ((2 : ℝ) ^ (i + 1 : ℤ)) (zpow_pos zero_lt_two _)) -
      𝓕 (dilatedKernel ((2 : ℝ) ^ i) (zpow_pos zero_lt_two _)) :=
    map_sub (SchwartzMap.fourierTransformCLM ℂ) _ _
  rw [hsub, SchwartzMap.sub_apply, fourier_dilatedKernel, fourier_dilatedKernel]
  congr 2 <;> rw [div_eq_inv_mul, ← zpow_neg]

theorem fourier_timeKernelWide (i : ℤ) (τ : ℝ) :
    𝓕 (timeKernelWide i) τ = timeMultWide i τ := by
  dsimp [timeKernelWide, timeMultWide]
  have hsub : 𝓕 (dilatedKernel ((2 : ℝ) ^ (i + 2 : ℤ)) (zpow_pos zero_lt_two _) -
      dilatedKernel ((2 : ℝ) ^ (i - 1 : ℤ)) (zpow_pos zero_lt_two _)) =
      𝓕 (dilatedKernel ((2 : ℝ) ^ (i + 2 : ℤ)) (zpow_pos zero_lt_two _)) -
      𝓕 (dilatedKernel ((2 : ℝ) ^ (i - 1 : ℤ)) (zpow_pos zero_lt_two _)) :=
    map_sub (SchwartzMap.fourierTransformCLM ℂ) _ _
  rw [hsub, SchwartzMap.sub_apply, fourier_dilatedKernel, fourier_dilatedKernel]
  congr 2 <;> rw [div_eq_inv_mul, ← zpow_neg]

theorem timeMult_support (i : ℤ) (τ : ℝ) (h : timeMult i τ ≠ 0) :
    (2 : ℝ) ^ (i - 1 : ℤ) ≤ |τ| ∧ |τ| ≤ (2 : ℝ) ^ (i + 1 : ℤ) := by
  constructor
  · by_contra hlt; push_neg at hlt
    have h1 : |(2 : ℝ) ^ (-i : ℤ) * τ| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (zpow_pos zero_lt_two _)]
      refine (mul_le_mul_of_nonneg_left hlt.le (zpow_nonneg zero_le_two _)).trans_eq ?_
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show -i + (i - 1) = -1 by ring]; norm_num
    have h2 : |(2 : ℝ) ^ (-(i + 1) : ℤ) * τ| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (zpow_pos zero_lt_two _)]
      refine (mul_le_mul_of_nonneg_left hlt.le (zpow_nonneg zero_le_two _)).trans ?_
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show -(i + 1) + (i - 1) = -2 by ring]; norm_num
    exact h (by rw [timeMult, baseBump_eq_one h2, baseBump_eq_one h1, sub_self])
  · by_contra hgt; push_neg at hgt
    have h1 : 1 ≤ |(2 : ℝ) ^ (-(i + 1) : ℤ) * τ| := by
      rw [abs_mul, abs_of_pos (zpow_pos zero_lt_two _)]
      have hstep := mul_le_mul_of_nonneg_left hgt.le (zpow_nonneg zero_le_two (-(i + 1)))
      rwa [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero] at hstep
    have h2 : 1 ≤ |(2 : ℝ) ^ (-i : ℤ) * τ| := by
      rw [abs_mul, abs_of_pos (zpow_pos zero_lt_two _)]
      have hstep := mul_le_mul_of_nonneg_left hgt.le (zpow_nonneg zero_le_two (-i))
      refine le_trans (by norm_num : (1 : ℝ) ≤ 2) ?_
      rwa [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show -i + (i + 1) = 1 by ring, zpow_one] at hstep
    exact h (by rw [timeMult, baseBump_eq_zero h1, baseBump_eq_zero h2, sub_self])

theorem timeMultWide_mul_timeMult (i : ℤ) (τ : ℝ) :
    timeMultWide i τ * timeMult i τ = timeMult i τ := by
  by_cases h : timeMult i τ = 0
  · simp [h]
  obtain ⟨hlo, hhi⟩ := timeMult_support i τ h
  have h1 : |(2 : ℝ) ^ (-(i + 2) : ℤ) * τ| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (zpow_pos zero_lt_two _)]
    refine (mul_le_mul_of_nonneg_left hhi (zpow_nonneg zero_le_two _)).trans_eq ?_
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show -(i + 2) + (i + 1) = -1 by ring]; norm_num
  have h2 : 1 ≤ |(2 : ℝ) ^ (-(i - 1) : ℤ) * τ| := by
    rw [abs_mul, abs_of_pos (zpow_pos zero_lt_two _)]
    have := mul_le_mul_of_nonneg_left hlo (zpow_nonneg zero_le_two (-(i - 1)))
    rwa [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero] at this
  rw [timeMultWide, baseBump_eq_one h1, baseBump_eq_zero h2, sub_zero, one_mul]

theorem timeMultWide_support (i : ℤ) (τ : ℝ) (h : timeMultWide i τ ≠ 0) :
    (2 : ℝ) ^ (i - 2 : ℤ) ≤ |τ| ∧ |τ| ≤ (2 : ℝ) ^ (i + 2 : ℤ) := by
  constructor
  · by_contra hlt; push_neg at hlt
    have h1 : |(2 : ℝ) ^ (-(i - 1) : ℤ) * τ| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (zpow_pos zero_lt_two _)]
      refine (mul_le_mul_of_nonneg_left hlt.le (zpow_nonneg zero_le_two _)).trans_eq ?_
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show -(i - 1) + (i - 2) = -1 by ring]; norm_num
    have h2 : |(2 : ℝ) ^ (-(i + 2) : ℤ) * τ| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (zpow_pos zero_lt_two _)]
      refine (mul_le_mul_of_nonneg_left hlt.le (zpow_nonneg zero_le_two _)).trans ?_
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show -(i + 2) + (i - 2) = -4 by ring]; norm_num
    exact h (by rw [timeMultWide, baseBump_eq_one h2, baseBump_eq_one h1, sub_self])
  · by_contra hgt; push_neg at hgt
    have h1 : 1 ≤ |(2 : ℝ) ^ (-(i + 2) : ℤ) * τ| := by
      rw [abs_mul, abs_of_pos (zpow_pos zero_lt_two _)]
      have := mul_le_mul_of_nonneg_left hgt.le (zpow_nonneg zero_le_two (-(i + 2)))
      rwa [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero] at this
    have h2 : 1 ≤ |(2 : ℝ) ^ (-(i - 1) : ℤ) * τ| := by
      rw [abs_mul, abs_of_pos (zpow_pos zero_lt_two _)]
      have hmul := mul_le_mul_of_nonneg_left hgt.le (zpow_nonneg zero_le_two (-(i - 1)))
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show -(i - 1) + (i + 2) = (3 : ℤ) by ring] at hmul
      exact le_trans (by norm_num) hmul
    exact h (by rw [timeMultWide, baseBump_eq_zero h1, baseBump_eq_zero h2, sub_self])

theorem sum_timeMult_eq_one (τ : ℝ) (hτ : τ ≠ 0) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∑ i ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), timeMult i τ = 1 := by
  have hpos : 0 < |τ| := abs_pos.mpr hτ
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt (Real.log (2 * |τ|) / Real.log 2)
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (Real.log (1 / |τ|) / Real.log 2)
  refine ⟨max M₁ M₂, fun M hM => ?_⟩
  have htele : ∑ i ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), timeMult i τ =
      baseBumpSchwartz ((2 : ℝ) ^ (-(M : ℤ)) * τ) -
      baseBumpSchwartz ((2 : ℝ) ^ (M : ℤ) * τ) := by
    have hgen : ∀ (a b : ℤ) (f : ℤ → ℂ), a ≤ b →
        ∑ i ∈ Finset.Ico a b, (f (i + 1) - f i) = f b - f a := by
      intro a b f hab
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep : a + (n + 1 : ℕ) = (a + n) + 1 := by omega
        have hIco : Finset.Ico a ((a + n) + 1) = insert (a + n) (Finset.Ico a (a + n)) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hstep, hIco, Finset.sum_insert (by simp), ih (by omega)]
        ring
    have hsum := hgen (-(M : ℤ)) (M : ℤ) (fun k : ℤ => baseBumpSchwartz ((2 : ℝ) ^ (-k) * τ)) (by omega)
    have hterm : ∀ i : ℤ, timeMult i τ =
        baseBumpSchwartz ((2 : ℝ) ^ (-(i + 1)) * τ) - baseBumpSchwartz ((2 : ℝ) ^ (-i) * τ) := by
      intro i; rfl
    simp_rw [hterm]
    simpa only [neg_neg] using hsum
  rw [htele]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hM_ge1 : (M₁ : ℝ) ≤ M := by exact_mod_cast (le_trans (le_max_left _ _) hM)
  have hM_ge2 : (M₂ : ℝ) ≤ M := by exact_mod_cast (le_trans (le_max_right _ _) hM)
  have h1 : |(2 : ℝ) ^ (-(M : ℤ)) * τ| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (zpow_pos zero_lt_two _), zpow_neg, zpow_natCast]
    have hlt : Real.log (2 * |τ|) < (M : ℝ) * Real.log 2 := by
      have := (div_lt_iff₀ hlog2).mp (lt_of_lt_of_le hM₁ hM_ge1); linarith
    have hexp : 2 * |τ| < (2 : ℝ) ^ M := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two,
        ← Real.exp_log (show (0 : ℝ) < 2 * |τ| by positivity)]
      exact Real.exp_lt_exp.mpr (by linarith)
    rw [inv_mul_le_iff₀ (pow_pos zero_lt_two M)]
    linarith
  have h2 : 1 ≤ |(2 : ℝ) ^ (M : ℤ) * τ| := by
    rw [abs_mul, abs_of_pos (zpow_pos zero_lt_two _), zpow_natCast]
    have hlt : Real.log (1 / |τ|) < (M : ℝ) * Real.log 2 := by
      have := (div_lt_iff₀ hlog2).mp (lt_of_lt_of_le hM₂ hM_ge2); linarith
    have hexp : 1 / |τ| < (2 : ℝ) ^ M := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two,
        ← Real.exp_log (show (0 : ℝ) < 1 / |τ| by positivity)]
      exact Real.exp_lt_exp.mpr (by linarith)
    have := (div_lt_iff₀ hpos).mp hexp
    linarith
  rw [baseBump_eq_one h1, baseBump_eq_zero h2, sub_zero]

theorem timeKernel_Lp_le (i : ℤ) {σ : ℝ} (hσ : 1 ≤ σ) :
    (∫⁻ t : ℝ, ENNReal.ofReal ‖timeKernel i t‖ ^ σ) ^ (1 / σ) ≤
      ENNReal.ofReal ((3 : ℝ) * (2 : ℝ) ^ ((i : ℝ) * (1 - 1 / σ))) *
        (∫⁻ y : ℝ, ENNReal.ofReal ‖baseKernel y‖ ^ σ) ^ (1 / σ) := by
  have hσ0 : 0 < σ := lt_of_lt_of_le zero_lt_one hσ
  have htri : (∫⁻ t : ℝ, ENNReal.ofReal ‖timeKernel i t‖ ^ σ) ^ (1 / σ) ≤
      (∫⁻ t : ℝ, ENNReal.ofReal ‖dilatedKernel ((2 : ℝ) ^ (i + 1 : ℤ)) (zpow_pos zero_lt_two _) t‖ ^ σ) ^ (1 / σ) +
      (∫⁻ t : ℝ, ENNReal.ofReal ‖dilatedKernel ((2 : ℝ) ^ i) (zpow_pos zero_lt_two _) t‖ ^ σ) ^ (1 / σ) := by
    have hpt (t : ℝ) : ENNReal.ofReal ‖timeKernel i t‖ ≤
        ENNReal.ofReal ‖dilatedKernel ((2 : ℝ) ^ (i + 1 : ℤ)) (zpow_pos zero_lt_two _) t‖ +
        ENNReal.ofReal ‖dilatedKernel ((2 : ℝ) ^ i) (zpow_pos zero_lt_two _) t‖ := by
      rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_sub_le _ _)
    calc _ ≤ (∫⁻ t : ℝ, (ENNReal.ofReal ‖dilatedKernel ((2 : ℝ) ^ (i + 1 : ℤ)) (zpow_pos zero_lt_two _) t‖ +
                ENNReal.ofReal ‖dilatedKernel ((2 : ℝ) ^ i) (zpow_pos zero_lt_two _) t‖) ^ σ) ^ (1 / σ) :=
          ENNReal.rpow_le_rpow (lintegral_mono fun t => ENNReal.rpow_le_rpow (hpt t) hσ0.le) (by positivity)
      _ ≤ _ := ENNReal.lintegral_Lp_add_le (by fun_prop) (by fun_prop) hσ
  refine htri.trans ?_
  rw [dilatedKernel_Lp_norm _ σ _ hσ, dilatedKernel_Lp_norm _ σ _ hσ, ← add_mul,
    ← ENNReal.ofReal_add (Real.rpow_nonneg (zpow_nonneg zero_le_two _) _)
      (Real.rpow_nonneg (zpow_nonneg zero_le_two _) _)]
  gcongr
  rw [← Real.rpow_intCast, ← Real.rpow_intCast]
  simp_rw [← Real.rpow_mul zero_le_two]
  have hexp : ((i + 1 : ℤ) : ℝ) * (1 - 1 / σ) = (i : ℝ) * (1 - 1 / σ) + (1 - 1 / σ) := by push_cast; ring
  rw [hexp, Real.rpow_add zero_lt_two]
  have hle2 : (2 : ℝ) ^ (1 - 1 / σ) ≤ 2 := by
    conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
    have h1σ : 0 < 1 / σ := by positivity
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have hpos : 0 ≤ (2 : ℝ) ^ ((i : ℝ) * (1 - 1 / σ)) := Real.rpow_nonneg zero_le_two _
  nlinarith

theorem timeKernelWide_L1_le (i : ℤ) :
    ∫⁻ t : ℝ, ENNReal.ofReal ‖timeKernelWide i t‖ ≤
      2 * ∫⁻ y : ℝ, ENNReal.ofReal ‖baseKernel y‖ := by
  have h1 := dilatedKernel_Lp_norm ((2 : ℝ) ^ (i + 2 : ℤ)) 1 (zpow_pos zero_lt_two _) le_rfl
  have h2 := dilatedKernel_Lp_norm ((2 : ℝ) ^ (i - 1 : ℤ)) 1 (zpow_pos zero_lt_two _) le_rfl
  simp only [div_one, sub_self, Real.rpow_zero, ENNReal.ofReal_one, one_mul, ENNReal.rpow_one] at h1 h2
  calc ∫⁻ t : ℝ, ENNReal.ofReal ‖timeKernelWide i t‖
      ≤ ∫⁻ t : ℝ, (ENNReal.ofReal ‖dilatedKernel ((2 : ℝ) ^ (i + 2 : ℤ)) (zpow_pos zero_lt_two _) t‖ +
          ENNReal.ofReal ‖dilatedKernel ((2 : ℝ) ^ (i - 1 : ℤ)) (zpow_pos zero_lt_two _) t‖) := by
        refine lintegral_mono fun t => ?_
        rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (norm_sub_le _ _)
    _ = (∫⁻ t : ℝ, ENNReal.ofReal ‖dilatedKernel ((2 : ℝ) ^ (i + 2 : ℤ)) (zpow_pos zero_lt_two _) t‖) +
        (∫⁻ t : ℝ, ENNReal.ofReal ‖dilatedKernel ((2 : ℝ) ^ (i - 1 : ℤ)) (zpow_pos zero_lt_two _) t‖) :=
        lintegral_add_left (by fun_prop) _
    _ = 2 * ∫⁻ y : ℝ, ENNReal.ofReal ‖baseKernel y‖ := by rw [h1, h2, two_mul]

/-- Temporal dyadic projection on Schwartz functions. -/
noncomputable def timeProj (i : ℤ) (h : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.convolution (.mul ℂ ℂ) (timeKernel i) h

theorem fourier_timeProj (i : ℤ) (h : 𝓢(ℝ, ℂ)) (τ : ℝ) :
    𝓕 (timeProj i h) τ = timeMult i τ * 𝓕 h τ := by
  dsimp [timeProj]
  rw [SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply]
  simp [fourier_timeKernel]

theorem timeProj_apply (i : ℤ) (h : 𝓢(ℝ, ℂ)) (t : ℝ) :
    timeProj i h t = ∫ s : ℝ, timeKernel i (t - s) * h s := by
  dsimp [timeProj]
  rw [SchwartzMap.convolution_apply]
  change (∫ y : ℝ, timeKernel i y * h (t - y)) = ∫ s : ℝ, timeKernel i (t - s) * h s
  have hsub := MeasureTheory.integral_sub_left_eq_self
    (fun s : ℝ => timeKernel i (t - s) * h s) volume t
  simpa [sub_sub_cancel] using hsub

/-! ### Spatial dyadic blocks on `UnitAddTorus (Fin d)` -/

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- 1D periodized dyadic kernel at scale `2^l` (`l : ℤ`, `-1 ≤ l`), as a finite trigonometric sum. -/
noncomputable def perKernel1D (l : ℤ) (x : UnitAddCircle) : ℂ :=
  ∑ n ∈ Finset.Icc (-(2 ^ (l + 1).toNat : ℤ)) (2 ^ (l + 1).toNat : ℤ),
    baseBumpSchwartz ((2 : ℝ) ^ (-l) * (n : ℝ)) * fourier n x

theorem perKernel1D_continuous (l : ℤ) : Continuous (perKernel1D l) := by
  unfold perKernel1D
  fun_prop

theorem perKernel1D_eq_tsum (l : ℤ) (hl : -1 ≤ l) (x : ℝ) :
    perKernel1D l (x : UnitAddCircle) =
      ∑' n : ℤ, dilatedKernel ((2 : ℝ) ^ l) (zpow_pos zero_lt_two l) (x + (n : ℝ)) := by
  have hpois := SchwartzMap.tsum_eq_tsum_fourier
    (dilatedKernel ((2 : ℝ) ^ l) (zpow_pos zero_lt_two l)) x
  rw [hpois]
  have hterm (n : ℤ) :
      𝓕 (dilatedKernel ((2 : ℝ) ^ l) (zpow_pos zero_lt_two l)) (n : ℝ) * fourier n (x : UnitAddCircle) =
      baseBumpSchwartz ((2 : ℝ) ^ (-l) * (n : ℝ)) * fourier n (x : UnitAddCircle) := by
    rw [fourier_dilatedKernel, div_eq_inv_mul, ← zpow_neg]
  simp_rw [hterm]
  dsimp [perKernel1D]
  symm
  refine tsum_eq_sum fun n hn => ?_
  simp only [Finset.mem_Icc, not_and, not_le] at hn
  have hge : 1 ≤ |(2 : ℝ) ^ (-l) * (n : ℝ)| := by
    rw [abs_mul, abs_of_pos (zpow_pos zero_lt_two _)]
    have hpow_ge : (2 : ℝ) ^ l ≤ |(n : ℝ)| := by
      have hN : ((2 ^ (l + 1).toNat : ℤ) : ℝ) < |(n : ℝ)| := by
        rcases lt_or_ge n (-(2 ^ (l + 1).toNat : ℤ)) with hlt | hge'
        · have hlt' : (n : ℝ) < -((2 ^ (l + 1).toNat : ℤ) : ℝ) := by exact_mod_cast hlt
          have hNpos : (0 : ℝ) < ((2 ^ (l + 1).toNat : ℤ) : ℝ) := by positivity
          rw [abs_of_neg (by linarith)]; linarith
        · have hgt' : ((2 ^ (l + 1).toNat : ℤ) : ℝ) < (n : ℝ) := by exact_mod_cast (hn hge')
          have hNpos : (0 : ℝ) < ((2 ^ (l + 1).toNat : ℤ) : ℝ) := by positivity
          rw [abs_of_pos (by linarith)]; exact hgt'
      have h2le : (2 : ℝ) ^ l ≤ ((2 ^ (l + 1).toNat : ℤ) : ℝ) := by
        have hl1 : 0 ≤ l + 1 := by omega
        have hcast : ((2 ^ (l + 1).toNat : ℤ) : ℝ) = (2 : ℝ) ^ (l + 1 : ℤ) := by
          push_cast
          rw [← zpow_natCast, Int.toNat_of_nonneg hl1]
        rw [hcast]
        exact zpow_le_zpow_right₀ one_le_two (by omega)
      exact le_of_lt (lt_of_le_of_lt h2le hN)
    have := mul_le_mul_of_nonneg_left hpow_ge (zpow_nonneg zero_le_two (-l))
    rwa [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero] at this
  rw [baseBump_eq_zero hge, zero_mul]

theorem perKernel1D_L1_le (l : ℤ) (hl : -1 ≤ l) :
    ∫⁻ x : UnitAddCircle, ENNReal.ofReal ‖perKernel1D l x‖ ≤
      ∫⁻ y : ℝ, ENNReal.ofReal ‖baseKernel y‖ := by
  -- Use AddCircle.lintegral_preimage / interval [0, 1)
  have h1 : ∫⁻ x : UnitAddCircle, ENNReal.ofReal ‖perKernel1D l x‖ =
      ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal ‖perKernel1D l (x : UnitAddCircle)‖ := by
    have hmp := AddCircle.measurePreserving_mk (1 : ℝ) (0 : ℝ)
    rw [zero_add] at hmp
    have hvol1 : @volume (AddCircle (1 : ℝ)) (AddCircle.measureSpace 1) = AddCircle.haarAddCircle := by
      simpa using AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
    have hm : Measurable (fun x : UnitAddCircle => ENNReal.ofReal ‖perKernel1D l x‖) :=
      ENNReal.continuous_ofReal.measurable.comp (perKernel1D_continuous l).norm.measurable
    have h := hmp.lintegral_comp hm
    change ∫⁻ x : UnitAddCircle, ENNReal.ofReal ‖perKernel1D l x‖ ∂AddCircle.haarAddCircle = _
    rw [← hvol1]
    exact h.symm
  rw [h1]
  have hpt (x : ℝ) : ENNReal.ofReal ‖perKernel1D l (x : UnitAddCircle)‖ ≤
      ∑' n : ℤ, ENNReal.ofReal ‖dilatedKernel ((2 : ℝ) ^ l) (zpow_pos zero_lt_two l) (x + (n : ℝ))‖ := by
    rw [perKernel1D_eq_tsum l hl x]
    have hsum : Summable (fun n : ℤ => ‖dilatedKernel ((2 : ℝ) ^ l) (zpow_pos zero_lt_two l) (x + (n : ℝ))‖) := by
      let f := dilatedKernel ((2 : ℝ) ^ l) (zpow_pos zero_lt_two l)
      have hC : ∃ C : ℝ, ∀ y : ℝ, |y| ^ 2 * ‖f y‖ ≤ C :=
        ⟨SchwartzMap.seminorm ℝ 2 0 f, fun y => by
          simpa [Real.norm_eq_abs] using SchwartzMap.le_seminorm ℝ 2 0 f y⟩
      obtain ⟨C, hC⟩ := hC
      have hbigO : (fun n : ℤ => ‖f (x + (n : ℝ))‖) =O[Filter.cofinite] (fun n : ℤ => |(n : ℝ)| ^ (-2 : ℝ)) := by
        rw [Asymptotics.isBigO_iff]
        refine ⟨4 * max C 0, ?_⟩
        have hfin : Set.Finite {n : ℤ | |(n : ℝ)| < 2 * |x| + 1} := by
          obtain ⟨M, hM⟩ := exists_nat_gt (2 * |x| + 1)
          refine (Set.finite_Icc (-(M : ℤ)) (M : ℤ)).subset fun n hn => ?_
          simp only [mem_setOf_eq] at hn
          have hlt : |(n : ℝ)| < (M : ℝ) := lt_trans hn hM
          rw [abs_lt] at hlt
          exact ⟨by exact_mod_cast hlt.1.le, by exact_mod_cast hlt.2.le⟩
        refine Filter.mem_cofinite.mpr (hfin.subset fun n hn => ?_)
        simp only [mem_compl_iff, mem_setOf_eq, not_le] at hn
        by_contra hnot
        simp only [mem_setOf_eq, not_lt] at hnot
        have hn_pos : 0 < |(n : ℝ)| := by linarith [abs_nonneg x]
        have hhalf : |(n : ℝ)| / 2 ≤ |x + (n : ℝ)| := by
          have h1 : |(n : ℝ)| - |x| ≤ |x + (n : ℝ)| := by
            have := abs_sub_abs_le_abs_sub (n : ℝ) (-x)
            simpa [sub_neg_eq_add, add_comm] using this
          linarith
        have hhalf_pos : 0 < |(n : ℝ)| / 2 := by positivity
        have hsq : (|(n : ℝ)| / 2) ^ 2 * ‖f (x + (n : ℝ))‖ ≤ max C 0 := by
          calc (|(n : ℝ)| / 2) ^ 2 * ‖f (x + (n : ℝ))‖
              ≤ |x + (n : ℝ)| ^ 2 * ‖f (x + (n : ℝ))‖ :=
                mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hhalf) (norm_nonneg _)
            _ ≤ C := hC (x + (n : ℝ))
            _ ≤ max C 0 := le_max_left _ _
        have hbd : ‖f (x + (n : ℝ))‖ ≤ (4 * max C 0) * |(n : ℝ)| ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hn_pos.le, Real.rpow_two, ← div_eq_mul_inv]
          have hsq_pos : 0 < |(n : ℝ)| ^ 2 := sq_pos_of_pos hn_pos
          rw [le_div_iff₀ hsq_pos]
          have : (|(n : ℝ)| / 2) ^ 2 = |(n : ℝ)| ^ 2 / 4 := by ring
          linarith
        have hnorm : ‖‖f (x + (n : ℝ))‖‖ ≤ (4 * max C 0) * ‖|(n : ℝ)| ^ (-2 : ℝ)‖ := by
          rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          exact hbd
        exact not_lt_of_ge hnorm hn
      exact summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two) hbigO
    refine (ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hsum)).trans_eq ?_
    exact ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsum
  calc ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal ‖perKernel1D l (x : UnitAddCircle)‖
      ≤ ∫⁻ x in Ioc (0 : ℝ) 1,
          ∑' n : ℤ, ENNReal.ofReal ‖dilatedKernel ((2 : ℝ) ^ l) (zpow_pos zero_lt_two l) (x + (n : ℝ))‖ :=
        lintegral_mono hpt
    _ = ∑' n : ℤ, ∫⁻ x in Ioc (0 : ℝ) 1,
          ENNReal.ofReal ‖dilatedKernel ((2 : ℝ) ^ l) (zpow_pos zero_lt_two l) (x + (n : ℝ))‖ :=
        lintegral_tsum fun n => (by fun_prop)
    _ = ∫⁻ y : ℝ, ENNReal.ofReal ‖dilatedKernel ((2 : ℝ) ^ l) (zpow_pos zero_lt_two l) y‖ := by
        have hshift (n : ℤ) :
            (∫⁻ x in Ioc (0 : ℝ) 1,
              ENNReal.ofReal ‖dilatedKernel ((2 : ℝ) ^ l) (zpow_pos zero_lt_two l) (x + (n : ℝ))‖) =
            ∫⁻ y in Ioc (n : ℝ) ((n : ℝ) + 1),
              ENNReal.ofReal ‖dilatedKernel ((2 : ℝ) ^ l) (zpow_pos zero_lt_two l) y‖ := by
          have hmp := measurePreserving_add_right (volume : Measure ℝ) (n : ℝ)
          have hpre : (fun x : ℝ => x + (n : ℝ)) ⁻¹' Ioc (n : ℝ) ((n : ℝ) + 1) = Ioc 0 1 := by
            ext x; simp [mem_Ioc]
          rw [← hpre]
          exact hmp.setLIntegral_comp_preimage (f := fun y : ℝ =>
            ENNReal.ofReal ‖dilatedKernel ((2 : ℝ) ^ l) (zpow_pos zero_lt_two l) y‖)
            measurableSet_Ioc (by fun_prop)
        simp_rw [hshift]
        have hmeas : ∀ n : ℤ, MeasurableSet (Ioc (n : ℝ) ((n : ℝ) + 1)) := fun _ => measurableSet_Ioc
        have hdisj : Pairwise (Disjoint on fun n : ℤ => Ioc (n : ℝ) ((n : ℝ) + 1)) := by
          intro m n hne
          rw [Function.onFun, Set.disjoint_left]
          intro y hm hn
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
            linarith [hm.2, hn.1]
          · have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
            linarith [hm.1, hn.2]
        rw [← lintegral_iUnion hmeas hdisj]
        have hunion : (⋃ n : ℤ, Ioc (n : ℝ) ((n : ℝ) + 1)) = univ := by
          ext y; simp only [mem_iUnion, mem_Ioc, mem_univ, iff_true]
          refine ⟨⌈y⌉ - 1, ?_, ?_⟩
          · push_cast; linarith [Int.ceil_lt_add_one y]
          · push_cast; linarith [Int.le_ceil y]
        rw [hunion, Measure.restrict_univ]
    _ = ∫⁻ y : ℝ, ENNReal.ofReal ‖baseKernel y‖ := by
        have h1 := dilatedKernel_Lp_norm ((2 : ℝ) ^ l) 1 (zpow_pos zero_lt_two l) le_rfl
        simpa using h1

theorem norm_perKernel1D_le (l : ℤ) (hl : -1 ≤ l) (x : UnitAddCircle) :
    ‖perKernel1D l x‖ ≤ 6 * (2 : ℝ) ^ l := by
  dsimp only [perKernel1D]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ Finset.Icc (-(2 ^ (l + 1).toNat : ℤ)) (2 ^ (l + 1).toNat : ℤ),
        ‖baseBumpSchwartz ((2 : ℝ) ^ (-l) * (n : ℝ)) * fourier n x‖
      ≤ ∑ _n ∈ Finset.Icc (-(2 ^ (l + 1).toNat : ℤ)) (2 ^ (l + 1).toNat : ℤ), (1 : ℝ) := by
        refine Finset.sum_le_sum fun n _ => ?_
        have hnf : ‖fourier n x‖ = 1 := by
          induction x using QuotientAddGroup.induction_on with | H r =>
          simp [fourier_coe_apply, Complex.norm_exp]
        rw [norm_mul, hnf, mul_one]
        exact norm_baseBump_le_one _
    _ = ((Finset.Icc (-(2 ^ (l + 1).toNat : ℤ)) (2 ^ (l + 1).toNat : ℤ)).card : ℝ) := by simp
    _ ≤ 6 * (2 : ℝ) ^ l := by
        rw [Int.card_Icc]
        have hl1 : 0 ≤ l + 1 := by omega
        have hN : (2 ^ (l + 1).toNat : ℝ) = (2 : ℝ) ^ (l + 1 : ℤ) := by
          rw [← zpow_natCast, Int.toNat_of_nonneg hl1]
        have h2l : (2 : ℝ) ^ (l + 1 : ℤ) = 2 * (2 : ℝ) ^ l := by
          rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
        have h1le : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ l := by
          have : (2 : ℝ) ^ (-1 : ℤ) ≤ (2 : ℝ) ^ l := zpow_le_zpow_right₀ one_le_two hl
          norm_num at this; linarith
        have hcard : ((2 ^ (l + 1).toNat + 1 - -(2 ^ (l + 1).toNat : ℤ)).toNat : ℝ) =
            2 * (2 ^ (l + 1).toNat : ℝ) + 1 := by
          have hnn : (0 : ℤ) ≤ (2 ^ (l + 1).toNat : ℤ) + 1 - -(2 ^ (l + 1).toNat : ℤ) := by
            have : (0 : ℤ) ≤ (2 ^ (l + 1).toNat : ℤ) := by positivity
            omega
          have h1 : ((2 ^ (l + 1).toNat + 1 - -(2 ^ (l + 1).toNat : ℤ)).toNat : ℤ) =
              2 * (2 ^ (l + 1).toNat : ℤ) + 1 := by
            rw [Int.toNat_of_nonneg hnn]; ring
          exact_mod_cast h1
        rw [hcard, hN, h2l]
        linarith

theorem perKernel1D_Lp_le (l : ℤ) (hl : -1 ≤ l) {σ : ℝ} (hσ : 1 ≤ σ) :
    (∫⁻ x : UnitAddCircle, ENNReal.ofReal ‖perKernel1D l x‖ ^ σ) ^ (1 / σ) ≤
      ENNReal.ofReal ((6 : ℝ) ^ (1 - 1 / σ) * (2 : ℝ) ^ ((l : ℝ) * (1 - 1 / σ))) *
        (∫⁻ y : ℝ, ENNReal.ofReal ‖baseKernel y‖) ^ (1 / σ) := by
  have hσ0 : 0 < σ := lt_of_lt_of_le zero_lt_one hσ
  have hpt (x : UnitAddCircle) :
      ENNReal.ofReal ‖perKernel1D l x‖ ^ σ ≤
        ENNReal.ofReal ((6 * (2 : ℝ) ^ l) ^ (σ - 1)) * ENNReal.ofReal ‖perKernel1D l x‖ := by
    have hsplit : ENNReal.ofReal ‖perKernel1D l x‖ ^ σ =
        ENNReal.ofReal ‖perKernel1D l x‖ ^ (σ - 1) * ENNReal.ofReal ‖perKernel1D l x‖ := by
      conv_rhs => arg 2; rw [← ENNReal.rpow_one (ENNReal.ofReal ‖perKernel1D l x‖)]
      rw [← ENNReal.rpow_add_of_nonneg (σ - 1) 1 (sub_nonneg.mpr hσ) zero_le_one, sub_add_cancel]
    rw [hsplit]
    refine mul_le_mul' ?_ le_rfl
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (sub_nonneg.mpr hσ)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (norm_perKernel1D_le l hl x) (sub_nonneg.mpr hσ))
  have hlint : ∫⁻ x : UnitAddCircle, ENNReal.ofReal ‖perKernel1D l x‖ ^ σ ≤
      ENNReal.ofReal ((6 * (2 : ℝ) ^ l) ^ (σ - 1)) * ∫⁻ y : ℝ, ENNReal.ofReal ‖baseKernel y‖ := by
    calc _ ≤ ∫⁻ x : UnitAddCircle,
            ENNReal.ofReal ((6 * (2 : ℝ) ^ l) ^ (σ - 1)) * ENNReal.ofReal ‖perKernel1D l x‖ :=
          lintegral_mono hpt
      _ = ENNReal.ofReal ((6 * (2 : ℝ) ^ l) ^ (σ - 1)) *
            ∫⁻ x : UnitAddCircle, ENNReal.ofReal ‖perKernel1D l x‖ :=
          lintegral_const_mul _ (ENNReal.continuous_ofReal.measurable.comp (perKernel1D_continuous l).norm.measurable)
      _ ≤ _ := mul_le_mul' le_rfl (perKernel1D_L1_le l hl)
  refine (ENNReal.rpow_le_rpow hlint (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity),
    ← Real.rpow_mul (by positivity),
    show (σ - 1) * (1 / σ) = 1 - 1 / σ by field_simp [hσ0.ne'],
    Real.mul_rpow (by norm_num) (zpow_nonneg zero_le_two _),
    ← Real.rpow_intCast, ← Real.rpow_mul zero_le_two]

/-! ### `d`-dimensional spatial kernels on `UnitAddTorus (Fin d)` -/

noncomputable def spaceBump (d : ℕ) (ξ : Fin d → ℝ) : ℂ :=
  ∏ m : Fin d, baseBumpSchwartz (ξ m)

noncomputable def spaceMult {d : ℕ} (j : ℕ) (k : Fin d → ℤ) : ℂ :=
  spaceBump d (fun m => (2 : ℝ) ^ (-((j : ℤ) + 1)) * (k m : ℝ)) -
    spaceBump d (fun m => (2 : ℝ) ^ (-(j : ℤ)) * (k m : ℝ))

noncomputable def spaceMultWide {d : ℕ} (j : ℕ) (k : Fin d → ℤ) : ℂ :=
  spaceBump d (fun m => (2 : ℝ) ^ (-((j : ℤ) + 2)) * (k m : ℝ)) -
    spaceBump d (fun m => (2 : ℝ) ^ (-((j : ℤ) - 1)) * (k m : ℝ))

noncomputable def perKernel {d : ℕ} (l : ℤ) (x : UnitAddTorus (Fin d)) : ℂ :=
  ∏ m : Fin d, perKernel1D l (x m)

noncomputable def spaceKernel {d : ℕ} (j : ℕ) (x : UnitAddTorus (Fin d)) : ℂ :=
  perKernel ((j : ℤ) + 1) x - perKernel (j : ℤ) x

noncomputable def spaceKernelWide {d : ℕ} (j : ℕ) (x : UnitAddTorus (Fin d)) : ℂ :=
  perKernel ((j : ℤ) + 2) x - perKernel ((j : ℤ) - 1) x

theorem perKernel_continuous {d : ℕ} (l : ℤ) : Continuous (perKernel (d := d) l) := by
  unfold perKernel
  exact continuous_finset_prod _ fun m _ => (perKernel1D_continuous l).comp (continuous_apply m)

theorem spaceKernel_continuous {d : ℕ} (j : ℕ) : Continuous (spaceKernel (d := d) j) :=
  (perKernel_continuous _).sub (perKernel_continuous _)

theorem spaceKernelWide_continuous {d : ℕ} (j : ℕ) : Continuous (spaceKernelWide (d := d) j) :=
  (perKernel_continuous _).sub (perKernel_continuous _)

theorem perKernel1D_conv_fourier (l : ℤ) (hl : -1 ≤ l) (k : ℤ) (x : UnitAddCircle) :
    (∫ y : UnitAddCircle, perKernel1D l (x - y) * fourier k y) =
      baseBumpSchwartz ((2 : ℝ) ^ (-l) * (k : ℝ)) * fourier k x := by
  dsimp only [perKernel1D]
  have hterm (n : ℤ) (y : UnitAddCircle) :
      baseBumpSchwartz ((2 : ℝ) ^ (-l) * (n : ℝ)) * fourier n (x - y) * fourier k y =
        (baseBumpSchwartz ((2 : ℝ) ^ (-l) * (n : ℝ)) * fourier n x) * fourier (k - n) y := by
    have h12 : fourier n (x - y) * fourier k y = fourier n x * fourier (k - n) y := by
      induction x using QuotientAddGroup.induction_on with | H rx =>
      induction y using QuotientAddGroup.induction_on with | H ry =>
      simp only [← QuotientAddGroup.mk_sub, fourier_coe_apply]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    calc _ = baseBumpSchwartz ((2 : ℝ) ^ (-l) * (n : ℝ)) * (fourier n (x - y) * fourier k y) := by ring
      _ = baseBumpSchwartz ((2 : ℝ) ^ (-l) * (n : ℝ)) * (fourier n x * fourier (k - n) y) := by rw [h12]
      _ = _ := by ring
  simp_rw [Finset.sum_mul, hterm]
  have hint_n (n : ℤ) : Integrable (fun y : UnitAddCircle =>
      baseBumpSchwartz ((2 : ℝ) ^ (-l) * (n : ℝ)) * fourier n x * fourier (k - n) y) volume :=
    (continuous_const.mul (fourier (k - n)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finset_sum _ fun n _ => hint_n n]
  simp_rw [integral_const_mul]
  have horth (m : ℤ) : (∫ y : UnitAddCircle, fourier m y) = if m = 0 then 1 else 0 := by
    by_cases hm : m = 0
    · subst hm; simp [fourier_zero]
    · simp only [hm, ↓reduceIte]
      have h : inner ℂ (fourierLp (T := (1 : ℝ)) 2 0) (fourierLp (T := (1 : ℝ)) 2 m) = 0 :=
        (orthonormal_fourier (T := (1 : ℝ))).2 (Ne.symm hm)
      change inner ℂ ((fourier (T := (1 : ℝ)) 0).toLp 2 volume ℂ) ((fourier (T := (1 : ℝ)) m).toLp 2 volume ℂ) = 0 at h
      rw [ContinuousMap.inner_toLp] at h
      simpa only [fourier_zero, ContinuousMap.coe_one, Pi.one_apply, Complex.inner, map_one, mul_one] using h
  simp_rw [horth]
  by_cases hk : k ∈ Finset.Icc (-(2 ^ (l + 1).toNat : ℤ)) (2 ^ (l + 1).toNat : ℤ)
  · rw [Finset.sum_eq_single k]
    · simp
    · intro n _ hne
      have : k - n ≠ 0 := sub_ne_zero.mpr hne.symm
      simp [this]
    · intro hnot; exact absurd hk hnot
  · have hzero : baseBumpSchwartz ((2 : ℝ) ^ (-l) * (k : ℝ)) = 0 := by
      simp only [Finset.mem_Icc, not_and, not_le] at hk
      apply baseBump_eq_zero
      rw [abs_mul, abs_of_pos (zpow_pos zero_lt_two _)]
      have hN : ((2 ^ (l + 1).toNat : ℤ) : ℝ) < |(k : ℝ)| := by
        rcases lt_or_ge k (-(2 ^ (l + 1).toNat : ℤ)) with hlt | hge'
        · have hlt' : (k : ℝ) < -((2 ^ (l + 1).toNat : ℤ) : ℝ) := by exact_mod_cast hlt
          have hNpos : (0 : ℝ) < ((2 ^ (l + 1).toNat : ℤ) : ℝ) := by positivity
          rw [abs_of_neg (by linarith)]; linarith
        · have hgt' : ((2 ^ (l + 1).toNat : ℤ) : ℝ) < (k : ℝ) := by exact_mod_cast (hk hge')
          have hNpos : (0 : ℝ) < ((2 ^ (l + 1).toNat : ℤ) : ℝ) := by positivity
          rw [abs_of_pos (by linarith)]; exact hgt'
      have h2le : (2 : ℝ) ^ l ≤ ((2 ^ (l + 1).toNat : ℤ) : ℝ) := by
        have hl1 : 0 ≤ l + 1 := by omega
        have hcast : ((2 ^ (l + 1).toNat : ℤ) : ℝ) = (2 : ℝ) ^ (l + 1 : ℤ) := by
          push_cast; rw [← zpow_natCast, Int.toNat_of_nonneg hl1]
        rw [hcast]; exact zpow_le_zpow_right₀ one_le_two (by omega)
      have := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_le_of_lt h2le hN)) (zpow_nonneg zero_le_two (-l))
      rwa [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero] at this
    rw [hzero, zero_mul]
    refine Finset.sum_eq_zero fun n hn => ?_
    have hne : k - n ≠ 0 := sub_ne_zero.mpr fun heq => hk (heq ▸ hn)
    simp [hne]

theorem perKernel_conv_mFourier {d : ℕ} (l : ℤ) (hl : -1 ≤ l)
    (k : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    (∫ y : UnitAddTorus (Fin d), perKernel l (x - y) * UnitAddTorus.mFourier k y) =
      spaceBump d (fun m => (2 : ℝ) ^ (-l) * (k m : ℝ)) * UnitAddTorus.mFourier k x := by
  have hprod (y : UnitAddTorus (Fin d)) :
      perKernel l (x - y) * UnitAddTorus.mFourier k y =
        ∏ m : Fin d, (perKernel1D l (x m - y m) * fourier (k m) (y m)) := by
    simp only [perKernel, UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.sub_apply,
      Finset.prod_mul_distrib]
  simp_rw [hprod]
  change (∫ y : Fin d → UnitAddCircle, ∏ m : Fin d, (perKernel1D l (x m - y m) * fourier (k m) (y m)) ∂Measure.pi (fun _ => volume)) = _
  rw [MeasureTheory.integral_fintype_prod_eq_prod (f := fun m (u : UnitAddCircle) => perKernel1D l (x m - u) * fourier (k m) u)]
  simp_rw [perKernel1D_conv_fourier l hl]
  simp only [spaceBump, UnitAddTorus.mFourier, ContinuousMap.coe_mk, Finset.prod_mul_distrib]

theorem spaceKernel_conv_mFourier {d : ℕ} (j : ℕ)
    (k : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    (∫ y : UnitAddTorus (Fin d), spaceKernel j (x - y) * UnitAddTorus.mFourier k y) =
      spaceMult j k * UnitAddTorus.mFourier k x := by
  have hsub (y : UnitAddTorus (Fin d)) :
      spaceKernel j (x - y) * UnitAddTorus.mFourier k y =
        perKernel ((j : ℤ) + 1) (x - y) * UnitAddTorus.mFourier k y -
        perKernel (j : ℤ) (x - y) * UnitAddTorus.mFourier k y := by
    dsimp [spaceKernel]; ring
  simp_rw [hsub]
  have hint (l : ℤ) : Integrable (fun y : UnitAddTorus (Fin d) => perKernel l (x - y) * UnitAddTorus.mFourier k y) volume :=
    (((perKernel_continuous l).comp (continuous_const.sub continuous_id)).mul (UnitAddTorus.mFourier k).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_sub (hint ((j : ℤ) + 1)) (hint (j : ℤ)),
    perKernel_conv_mFourier ((j : ℤ) + 1) (by omega), perKernel_conv_mFourier (j : ℤ) (by omega)]
  dsimp [spaceMult]; ring

theorem spaceKernelWide_conv_mFourier {d : ℕ} (j : ℕ)
    (k : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    (∫ y : UnitAddTorus (Fin d), spaceKernelWide j (x - y) * UnitAddTorus.mFourier k y) =
      spaceMultWide j k * UnitAddTorus.mFourier k x := by
  have hsub (y : UnitAddTorus (Fin d)) :
      spaceKernelWide j (x - y) * UnitAddTorus.mFourier k y =
        perKernel ((j : ℤ) + 2) (x - y) * UnitAddTorus.mFourier k y -
        perKernel ((j : ℤ) - 1) (x - y) * UnitAddTorus.mFourier k y := by
    dsimp [spaceKernelWide]; ring
  simp_rw [hsub]
  have hint (l : ℤ) : Integrable (fun y : UnitAddTorus (Fin d) => perKernel l (x - y) * UnitAddTorus.mFourier k y) volume :=
    (((perKernel_continuous l).comp (continuous_const.sub continuous_id)).mul (UnitAddTorus.mFourier k).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_sub (hint ((j : ℤ) + 2)) (hint ((j : ℤ) - 1)),
    perKernel_conv_mFourier ((j : ℤ) + 2) (by omega), perKernel_conv_mFourier ((j : ℤ) - 1) (by omega)]
  dsimp [spaceMultWide]; ring

theorem perKernel_Lp_le {d : ℕ} (l : ℤ) (hl : -1 ≤ l) {σ : ℝ} (hσ : 1 ≤ σ) :
    (∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖perKernel l x‖ ^ σ) ^ (1 / σ) ≤
      (ENNReal.ofReal ((6 : ℝ) ^ (1 - 1 / σ) * (2 : ℝ) ^ ((l : ℝ) * (1 - 1 / σ))) *
        (∫⁻ y : ℝ, ENNReal.ofReal ‖baseKernel y‖) ^ (1 / σ)) ^ d := by
  have hσ0 : 0 < σ := lt_of_lt_of_le zero_lt_one hσ
  have hprod (x : UnitAddTorus (Fin d)) :
      ENNReal.ofReal ‖perKernel l x‖ ^ σ =
        ∏ m : Fin d, ENNReal.ofReal ‖perKernel1D l (x m)‖ ^ σ := by
    dsimp [perKernel]
    rw [norm_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _),
      ENNReal.prod_rpow_of_nonneg hσ0.le]
  simp_rw [hprod]
  have hlint_prod : ∀ {n : ℕ} (g : UnitAddCircle → ℝ≥0∞), Measurable g →
      (∫⁻ x : Fin n → UnitAddCircle, ∏ m : Fin n, g (x m) ∂Measure.pi (fun _ => (volume : Measure UnitAddCircle))) =
        (∫⁻ u : UnitAddCircle, g u) ^ n := by
    intro n g hg
    induction n with
    | zero => simp
    | succ n ih =>
      have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure UnitAddCircle)) 0).symm
      rw [← hmp.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurableEmbedding]
      have hpt (p : UnitAddCircle × (Fin n → UnitAddCircle)) :
          (∏ m : Fin (n + 1), g ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => UnitAddCircle) 0).symm p m)) =
            g p.1 * ∏ i : Fin n, g (p.2 i) := by
        rw [Fin.prod_univ_succ]
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
      simp_rw [hpt]
      have hprod_meas : Measurable (fun y : Fin n → UnitAddCircle => ∏ i : Fin n, g (y i)) :=
        Finset.measurable_prod _ fun i _ => hg.comp (measurable_pi_apply i)
      rw [MeasureTheory.lintegral_prod_mul hg.aemeasurable hprod_meas.aemeasurable, ih, pow_succ']
  change (∫⁻ x : Fin d → UnitAddCircle, ∏ m : Fin d, ENNReal.ofReal ‖perKernel1D l (x m)‖ ^ σ ∂Measure.pi (fun _ => volume)) ^ (1 / σ) ≤ _
  rw [hlint_prod (g := fun u => ENNReal.ofReal ‖perKernel1D l u‖ ^ σ)
      ((ENNReal.continuous_ofReal.measurable.comp (perKernel1D_continuous l).norm.measurable).pow_const σ),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm (d : ℝ), ENNReal.rpow_mul,
    ENNReal.rpow_natCast]
  exact pow_le_pow_left' (perKernel1D_Lp_le l hl hσ) d

theorem spaceKernel_Lp_le {d : ℕ} (j : ℕ) {σ : ℝ} (hσ : 1 ≤ σ) :
    (∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖spaceKernel j x‖ ^ σ) ^ (1 / σ) ≤
      ENNReal.ofReal (((2 : ℝ) ^ d + 1) * (6 : ℝ) ^ (d * (1 - 1 / σ)) *
        (2 : ℝ) ^ ((d : ℝ) * (j : ℝ) * (1 - 1 / σ))) *
        ((∫⁻ y : ℝ, ENNReal.ofReal ‖baseKernel y‖) ^ (1 / σ)) ^ d := by
  have hσ0 : 0 < σ := lt_of_lt_of_le zero_lt_one hσ
  have htri : (∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖spaceKernel j x‖ ^ σ) ^ (1 / σ) ≤
      (∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖perKernel ((j : ℤ) + 1) x‖ ^ σ) ^ (1 / σ) +
      (∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖perKernel (j : ℤ) x‖ ^ σ) ^ (1 / σ) := by
    have hpt (x : UnitAddTorus (Fin d)) : ENNReal.ofReal ‖spaceKernel j x‖ ≤
        ENNReal.ofReal ‖perKernel ((j : ℤ) + 1) x‖ + ENNReal.ofReal ‖perKernel (j : ℤ) x‖ := by
      rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_sub_le _ _)
    calc _ ≤ (∫⁻ x : UnitAddTorus (Fin d),
              (ENNReal.ofReal ‖perKernel ((j : ℤ) + 1) x‖ + ENNReal.ofReal ‖perKernel (j : ℤ) x‖) ^ σ) ^ (1 / σ) :=
          ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow (hpt x) hσ0.le) (by positivity)
      _ ≤ _ := ENNReal.lintegral_Lp_add_le
          (ENNReal.continuous_ofReal.measurable.comp (perKernel_continuous _).norm.measurable).aemeasurable
          (ENNReal.continuous_ofReal.measurable.comp (perKernel_continuous _).norm.measurable).aemeasurable hσ
  refine htri.trans ?_
  refine (add_le_add (perKernel_Lp_le ((j : ℤ) + 1) (by omega) hσ) (perKernel_Lp_le (j : ℤ) (by omega) hσ)).trans ?_
  rw [mul_pow, mul_pow, ← add_mul]
  gcongr
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : 0 ≤ 1 - 1 / σ := sub_nonneg.mpr ((div_le_one hσ0).mpr hσ)
  rw [mul_pow, mul_pow]
  simp_rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6), ← Real.rpow_mul zero_le_two]
  have he1 : (((j : ℤ) + 1 : ℤ) : ℝ) * (1 - 1 / σ) * (d : ℝ) =
      (d : ℝ) * (j : ℝ) * (1 - 1 / σ) + (d : ℝ) * (1 - 1 / σ) := by push_cast; ring
  have he2 : ((j : ℤ) : ℝ) * (1 - 1 / σ) * (d : ℝ) = (d : ℝ) * (j : ℝ) * (1 - 1 / σ) := by push_cast; ring
  have he6 : (1 - 1 / σ) * (d : ℝ) = (d : ℝ) * (1 - 1 / σ) := by ring
  rw [he1, he2, he6, Real.rpow_add zero_lt_two]
  have h2d : (2 : ℝ) ^ ((d : ℝ) * (1 - 1 / σ)) ≤ (2 : ℝ) ^ (d : ℝ) := by
    have h1σ : 0 < 1 / σ := by positivity
    exact Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_of_le_one_right (Nat.cast_nonneg d) (by linarith))
  have hpos : 0 ≤ (6 : ℝ) ^ ((d : ℝ) * (1 - 1 / σ)) * (2 : ℝ) ^ ((d : ℝ) * (j : ℝ) * (1 - 1 / σ)) := by positivity
  have hmul : (6 : ℝ) ^ ((d : ℝ) * (1 - 1 / σ)) * ((2 : ℝ) ^ ((d : ℝ) * (j : ℝ) * (1 - 1 / σ)) *
      (2 : ℝ) ^ ((d : ℝ) * (1 - 1 / σ))) ≤
      (2 : ℝ) ^ (d : ℝ) * (6 : ℝ) ^ ((d : ℝ) * (1 - 1 / σ)) * (2 : ℝ) ^ ((d : ℝ) * (j : ℝ) * (1 - 1 / σ)) := by
    have := mul_le_mul_of_nonneg_left h2d hpos; linarith
  linarith

theorem spaceKernelWide_Lp_le {d : ℕ} (j : ℕ) {σ : ℝ} (hσ : 1 ≤ σ) :
    (∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖spaceKernelWide j x‖ ^ σ) ^ (1 / σ) ≤
      ENNReal.ofReal (((4 : ℝ) ^ d + 1) * (6 : ℝ) ^ (d * (1 - 1 / σ)) *
        (2 : ℝ) ^ ((d : ℝ) * (j : ℝ) * (1 - 1 / σ))) *
        ((∫⁻ y : ℝ, ENNReal.ofReal ‖baseKernel y‖) ^ (1 / σ)) ^ d := by
  have hσ0 : 0 < σ := lt_of_lt_of_le zero_lt_one hσ
  have htri : (∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖spaceKernelWide j x‖ ^ σ) ^ (1 / σ) ≤
      (∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖perKernel ((j : ℤ) + 2) x‖ ^ σ) ^ (1 / σ) +
      (∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖perKernel ((j : ℤ) - 1) x‖ ^ σ) ^ (1 / σ) := by
    have hpt (x : UnitAddTorus (Fin d)) : ENNReal.ofReal ‖spaceKernelWide j x‖ ≤
        ENNReal.ofReal ‖perKernel ((j : ℤ) + 2) x‖ + ENNReal.ofReal ‖perKernel ((j : ℤ) - 1) x‖ := by
      rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_sub_le _ _)
    calc _ ≤ (∫⁻ x : UnitAddTorus (Fin d),
              (ENNReal.ofReal ‖perKernel ((j : ℤ) + 2) x‖ + ENNReal.ofReal ‖perKernel ((j : ℤ) - 1) x‖) ^ σ) ^ (1 / σ) :=
          ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow (hpt x) hσ0.le) (by positivity)
      _ ≤ _ := ENNReal.lintegral_Lp_add_le
          (ENNReal.continuous_ofReal.measurable.comp (perKernel_continuous _).norm.measurable).aemeasurable
          (ENNReal.continuous_ofReal.measurable.comp (perKernel_continuous _).norm.measurable).aemeasurable hσ
  refine htri.trans ?_
  refine (add_le_add (perKernel_Lp_le ((j : ℤ) + 2) (by omega) hσ) (perKernel_Lp_le ((j : ℤ) - 1) (by omega) hσ)).trans ?_
  rw [mul_pow, mul_pow, ← add_mul]
  gcongr
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : 0 ≤ 1 - 1 / σ := sub_nonneg.mpr ((div_le_one hσ0).mpr hσ)
  rw [mul_pow, mul_pow]
  simp_rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6), ← Real.rpow_mul zero_le_two]
  have he1 : (((j : ℤ) + 2 : ℤ) : ℝ) * (1 - 1 / σ) * (d : ℝ) =
      (d : ℝ) * (j : ℝ) * (1 - 1 / σ) + (2 * (d : ℝ)) * (1 - 1 / σ) := by push_cast; ring
  have he2 : (((j : ℤ) - 1 : ℤ) : ℝ) * (1 - 1 / σ) * (d : ℝ) ≤
      (d : ℝ) * (j : ℝ) * (1 - 1 / σ) := by
    have : (((j : ℤ) - 1 : ℤ) : ℝ) ≤ (j : ℝ) := by push_cast; linarith
    have : (((j : ℤ) - 1 : ℤ) : ℝ) * (1 - 1 / σ) ≤ (j : ℝ) * (1 - 1 / σ) :=
      mul_le_mul_of_nonneg_right this h1
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have he6 : (1 - 1 / σ) * (d : ℝ) = (d : ℝ) * (1 - 1 / σ) := by ring
  rw [he1, he6, Real.rpow_add zero_lt_two]
  have h4d : (2 : ℝ) ^ ((2 * (d : ℝ)) * (1 - 1 / σ)) ≤ (4 : ℝ) ^ (d : ℝ) := by
    have h4eq : (4 : ℝ) ^ (d : ℝ) = (2 : ℝ) ^ (2 * (d : ℝ)) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
    rw [h4eq]
    have h1σ : 0 < 1 / σ := by positivity
    exact Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_of_le_one_right (by positivity) (by linarith))
  have hle_j : (2 : ℝ) ^ ((((j : ℤ) - 1 : ℤ) : ℝ) * (1 - 1 / σ) * (d : ℝ)) ≤
      (2 : ℝ) ^ ((d : ℝ) * (j : ℝ) * (1 - 1 / σ)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two he2
  have hpos6 : 0 ≤ (6 : ℝ) ^ ((d : ℝ) * (1 - 1 / σ)) := by positivity
  have hpos2 : 0 ≤ (2 : ℝ) ^ ((d : ℝ) * (j : ℝ) * (1 - 1 / σ)) := by positivity
  have hterm1 : (6 : ℝ) ^ ((d : ℝ) * (1 - 1 / σ)) * ((2 : ℝ) ^ ((d : ℝ) * (j : ℝ) * (1 - 1 / σ)) *
      (2 : ℝ) ^ ((2 * (d : ℝ)) * (1 - 1 / σ))) ≤
      (4 : ℝ) ^ (d : ℝ) * (6 : ℝ) ^ ((d : ℝ) * (1 - 1 / σ)) * (2 : ℝ) ^ ((d : ℝ) * (j : ℝ) * (1 - 1 / σ)) := by
    have := mul_le_mul_of_nonneg_left h4d (mul_nonneg hpos6 hpos2); linarith
  have hterm2 : (6 : ℝ) ^ ((d : ℝ) * (1 - 1 / σ)) *
      (2 : ℝ) ^ ((((j : ℤ) - 1 : ℤ) : ℝ) * (1 - 1 / σ) * (d : ℝ)) ≤
      (6 : ℝ) ^ ((d : ℝ) * (1 - 1 / σ)) * (2 : ℝ) ^ ((d : ℝ) * (j : ℝ) * (1 - 1 / σ)) :=
    mul_le_mul_of_nonneg_left hle_j hpos6
  linarith

theorem spaceBump_eq_zero_of_ne_zero {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) :
    spaceBump d (fun m => (k m : ℝ)) = 0 := by
  have hex : ∃ m : Fin d, k m ≠ 0 := by
    by_contra hall; push_neg at hall; exact hk (funext hall)
  obtain ⟨m, hm⟩ := hex
  have hge : 1 ≤ |(k m : ℝ)| := by
    have : (1 : ℤ) ≤ |k m| := Int.one_le_abs hm
    exact_mod_cast this
  exact Finset.prod_eq_zero (Finset.mem_univ m) (baseBump_eq_zero hge)

theorem sum_spaceMult_eq_one {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) (J : ℕ)
    (hJ : ∀ m : Fin d, |(k m : ℝ)| ≤ (2 : ℝ) ^ ((J : ℤ) - 1)) :
    ∑ j ∈ Finset.range J, spaceMult j k = 1 := by
  have htele : ∑ j ∈ Finset.range J, spaceMult j k =
      spaceBump d (fun m => (2 : ℝ) ^ (-(J : ℤ)) * (k m : ℝ)) -
      spaceBump d (fun m => (k m : ℝ)) := by
    have hfun (j : ℕ) : spaceMult j k =
        spaceBump d (fun m => (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) * (k m : ℝ)) -
        spaceBump d (fun m => (2 : ℝ) ^ (-(j : ℤ)) * (k m : ℝ)) := by
      simp [spaceMult]
    simp_rw [hfun]
    have h := Finset.sum_range_sub (fun j : ℕ => spaceBump d (fun m => (2 : ℝ) ^ (-(j : ℤ)) * (k m : ℝ))) J
    simpa using h
  rw [htele, spaceBump_eq_zero_of_ne_zero hk, sub_zero]
  dsimp [spaceBump]
  refine Finset.prod_eq_one fun m _ => baseBump_eq_one ?_
  rw [abs_mul, abs_of_pos (zpow_pos zero_lt_two _)]
  refine (mul_le_mul_of_nonneg_left (hJ m) (zpow_nonneg zero_le_two _)).trans_eq ?_
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show -(J : ℤ) + ((J : ℤ) - 1) = -1 by ring]
  norm_num

theorem spaceMult_support {d : ℕ} (j : ℕ) (k : Fin d → ℤ) (h : spaceMult j k ≠ 0) :
    (∀ m : Fin d, |(k m : ℝ)| ≤ (2 : ℝ) ^ ((j : ℤ) + 1)) ∧
    (∃ m : Fin d, (2 : ℝ) ^ ((j : ℤ) - 1) < |(k m : ℝ)|) := by
  constructor
  · intro m
    by_contra hgt; push_neg at hgt
    have h1 : 1 ≤ |(2 : ℝ) ^ (-((j : ℤ) + 1)) * (k m : ℝ)| := by
      rw [abs_mul, abs_of_pos (zpow_pos zero_lt_two _)]
      have := mul_le_mul_of_nonneg_left hgt.le (zpow_nonneg zero_le_two (-((j : ℤ) + 1)))
      rwa [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero] at this
    have h2 : 1 ≤ |(2 : ℝ) ^ (-(j : ℤ)) * (k m : ℝ)| := by
      rw [abs_mul, abs_of_pos (zpow_pos zero_lt_two _)]
      have := mul_le_mul_of_nonneg_left hgt.le (zpow_nonneg zero_le_two (-(j : ℤ)))
      refine le_trans (by norm_num : (1 : ℝ) ≤ 2) ?_
      rwa [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show -(j : ℤ) + ((j : ℤ) + 1) = 1 by ring, zpow_one] at this
    have hp1 : spaceBump d (fun m => (2 : ℝ) ^ (-((j : ℤ) + 1)) * (k m : ℝ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ m) (baseBump_eq_zero h1)
    have hp2 : spaceBump d (fun m => (2 : ℝ) ^ (-(j : ℤ)) * (k m : ℝ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ m) (baseBump_eq_zero h2)
    exact h (by rw [spaceMult, hp1, hp2, sub_self])
  · by_contra hall; push_neg at hall
    have hp1 : spaceBump d (fun m => (2 : ℝ) ^ (-((j : ℤ) + 1)) * (k m : ℝ)) = 1 :=
      Finset.prod_eq_one fun m _ => baseBump_eq_one (by
        rw [abs_mul, abs_of_pos (zpow_pos zero_lt_two _)]
        refine (mul_le_mul_of_nonneg_left (hall m) (zpow_nonneg zero_le_two _)).trans ?_
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show -((j : ℤ) + 1) + ((j : ℤ) - 1) = -2 by ring]
        norm_num)
    have hp2 : spaceBump d (fun m => (2 : ℝ) ^ (-(j : ℤ)) * (k m : ℝ)) = 1 :=
      Finset.prod_eq_one fun m _ => baseBump_eq_one (by
        rw [abs_mul, abs_of_pos (zpow_pos zero_lt_two _)]
        refine (mul_le_mul_of_nonneg_left (hall m) (zpow_nonneg zero_le_two _)).trans_eq ?_
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show -(j : ℤ) + ((j : ℤ) - 1) = -1 by ring]
        norm_num)
    exact h (by rw [spaceMult, hp1, hp2, sub_self])

theorem spaceMultWide_mul_spaceMult {d : ℕ} (j : ℕ) (k : Fin d → ℤ) :
    spaceMultWide j k * spaceMult j k = spaceMult j k := by
  by_cases h : spaceMult j k = 0
  · simp [h]
  obtain ⟨hhi, ⟨m₀, hlo⟩⟩ := spaceMult_support j k h
  have hp1 : spaceBump d (fun m => (2 : ℝ) ^ (-((j : ℤ) + 2)) * (k m : ℝ)) = 1 :=
    Finset.prod_eq_one fun m _ => baseBump_eq_one (by
      rw [abs_mul, abs_of_pos (zpow_pos zero_lt_two _)]
      refine (mul_le_mul_of_nonneg_left (hhi m) (zpow_nonneg zero_le_two _)).trans_eq ?_
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show -((j : ℤ) + 2) + ((j : ℤ) + 1) = -1 by ring]
      norm_num)
  have hp2 : spaceBump d (fun m => (2 : ℝ) ^ (-((j : ℤ) - 1)) * (k m : ℝ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ m₀) (baseBump_eq_zero (by
      rw [abs_mul, abs_of_pos (zpow_pos zero_lt_two _)]
      have := mul_le_mul_of_nonneg_left hlo.le (zpow_nonneg zero_le_two (-((j : ℤ) - 1)))
      rwa [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero] at this))
  rw [spaceMultWide, hp1, hp2, sub_zero, one_mul]

theorem spaceMultWide_support {d : ℕ} (j : ℕ) (k : Fin d → ℤ) (h : spaceMultWide j k ≠ 0) :
    (∀ m : Fin d, |(k m : ℝ)| ≤ (2 : ℝ) ^ ((j : ℤ) + 2)) ∧
    (∃ m : Fin d, (2 : ℝ) ^ ((j : ℤ) - 2) ≤ |(k m : ℝ)|) := by
  constructor
  · intro m
    by_contra hgt; push_neg at hgt
    have h1 : 1 ≤ |(2 : ℝ) ^ (-((j : ℤ) + 2)) * (k m : ℝ)| := by
      rw [abs_mul, abs_of_pos (zpow_pos zero_lt_two _)]
      have := mul_le_mul_of_nonneg_left hgt.le (zpow_nonneg zero_le_two (-((j : ℤ) + 2)))
      rwa [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero] at this
    have h2 : 1 ≤ |(2 : ℝ) ^ (-((j : ℤ) - 1)) * (k m : ℝ)| := by
      rw [abs_mul, abs_of_pos (zpow_pos zero_lt_two _)]
      have hmul := mul_le_mul_of_nonneg_left hgt.le (zpow_nonneg zero_le_two (-((j : ℤ) - 1)))
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show -((j : ℤ) - 1) + ((j : ℤ) + 2) = (3 : ℤ) by ring] at hmul
      exact le_trans (by norm_num) hmul
    have hp1 : spaceBump d (fun m => (2 : ℝ) ^ (-((j : ℤ) + 2)) * (k m : ℝ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ m) (baseBump_eq_zero h1)
    have hp2 : spaceBump d (fun m => (2 : ℝ) ^ (-((j : ℤ) - 1)) * (k m : ℝ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ m) (baseBump_eq_zero h2)
    exact h (by rw [spaceMultWide, hp1, hp2, sub_self])
  · by_contra hall; push_neg at hall
    have hp1 : spaceBump d (fun m => (2 : ℝ) ^ (-((j : ℤ) + 2)) * (k m : ℝ)) = 1 :=
      Finset.prod_eq_one fun m _ => baseBump_eq_one (by
        rw [abs_mul, abs_of_pos (zpow_pos zero_lt_two _)]
        refine (mul_le_mul_of_nonneg_left (hall m).le (zpow_nonneg zero_le_two _)).trans ?_
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show -((j : ℤ) + 2) + ((j : ℤ) - 2) = -4 by ring]
        norm_num)
    have hp2 : spaceBump d (fun m => (2 : ℝ) ^ (-((j : ℤ) - 1)) * (k m : ℝ)) = 1 :=
      Finset.prod_eq_one fun m _ => baseBump_eq_one (by
        rw [abs_mul, abs_of_pos (zpow_pos zero_lt_two _)]
        refine (mul_le_mul_of_nonneg_left (hall m).le (zpow_nonneg zero_le_two _)).trans_eq ?_
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show -((j : ℤ) - 1) + ((j : ℤ) - 2) = -1 by ring]
        norm_num)
    exact h (by rw [spaceMultWide, hp1, hp2, sub_self])

end OMA.P_arxiv_2606_29993_c2_Dyadic

-- Credit: @bigdegenenergy

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace OMA.P_arxiv_2606_29993_c2_Analytic

theorem tsum_int_ge (f : ℤ → ℝ≥0∞) (l₀ : ℤ) :
    (∑' l : ℤ, if l₀ ≤ l then f l else 0) = ∑' n : ℕ, f ((n : ℤ) + l₀) := by
  have hinj : Function.Injective (fun n : ℕ => (n : ℤ) + l₀) := fun a b h => by simpa using h
  rw [← hinj.tsum_eq (f := fun l : ℤ => if l₀ ≤ l then f l else 0)]
  · refine tsum_congr fun n => ?_
    simp
  · intro l hl
    have h : l₀ ≤ l := by
      by_contra h
      simp [h] at hl
    exact ⟨(l - l₀).toNat, by dsimp only; omega⟩

theorem aux_cancel (a D N : ℝ) (hD : D ≠ 0) (hN : N ≠ 0) :
    a * D * (1 / N * (N / D)) = a := by
  field_simp

theorem aux_exp (r σ : ℝ) (hr : r ≠ 0) (hN : 1 - 1 / r ≠ 0) (hD : 1 / σ - 1 / r ≠ 0) :
    1 / ((1 - 1 / r) / (1 / σ - 1 / r)) * (r - 1) = r / σ - 1 := by
  have h1 : r - 1 = r * (1 - 1 / r) := by rw [mul_sub, mul_one_div, div_self hr, mul_one]
  have h2 : r / σ - 1 = r * (1 / σ - 1 / r) := by
    rw [mul_sub, mul_one_div, mul_one_div, div_self hr]
  rw [h2, h1]
  generalize 1 - 1 / r = N at hN ⊢
  generalize 1 / σ - 1 / r = D at hD ⊢
  field_simp

/-- Minkowski's integral inequality in `ℝ≥0∞` for `r ≥ 1` on `σ`-finite measure spaces. -/
theorem minkowski_integral_ennreal {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SFinite ν]
    {r : ℝ} (hr : 1 ≤ r) (F : α → β → ℝ≥0∞) (hF : Measurable (Function.uncurry F)) :
    (∫⁻ x, (∫⁻ y, F x y ∂ν) ^ r ∂μ) ^ (1 / r) ≤
      ∫⁻ y, (∫⁻ x, F x y ^ r ∂μ) ^ (1 / r) ∂ν := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  rcases eq_or_lt_of_le hr with rfl | hr1
  · simp only [ENNReal.rpow_one, div_one]
    rw [lintegral_lintegral_swap hF.aemeasurable]
  let G : α → ℝ≥0∞ := fun x => ∫⁻ y, F x y ∂ν
  have hG_meas : Measurable G := hF.lintegral_prod_right'
  have hpq : r.HolderConjugate (r / (r - 1)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨hr1, ?_⟩
    have hr1' : r - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne'
    field_simp [hr0.ne', hr1']
    ring
  have hH_le (H : α → ℝ≥0∞) (hH_meas : Measurable H) (hHG : ∀ x, H x ≤ G x)
      (hH_fin : ∫⁻ x, H x ^ r ∂μ ≠ ⊤) :
      (∫⁻ x, H x ^ r ∂μ) ^ (1 / r) ≤ ∫⁻ y, (∫⁻ x, F x y ^ r ∂μ) ^ (1 / r) ∂ν := by
    set I := ∫⁻ x, H x ^ r ∂μ
    by_cases hI0 : I = 0
    · rw [hI0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hr0)]; exact zero_le
    have hI_le : I ≤ (∫⁻ y, (∫⁻ x, F x y ^ r ∂μ) ^ (1 / r) ∂ν) * I ^ (1 / (r / (r - 1))) := by
      have h1 : I ≤ ∫⁻ x, G x * H x ^ (r - 1) ∂μ := by
        refine lintegral_mono fun x => ?_
        have hx : H x ^ r = H x * H x ^ (r - 1) := by
          by_cases hx0 : H x = 0
          · simp [hx0, ENNReal.zero_rpow_of_pos hr0]
          by_cases hxt : H x = ⊤
          · simp [hxt, ENNReal.top_rpow_of_pos hr0, ENNReal.top_rpow_of_pos (sub_pos.mpr hr1)]
          conv_lhs => rw [show r = 1 + (r - 1) by ring,
            ENNReal.rpow_add 1 (r - 1) hx0 hxt, ENNReal.rpow_one]
        rw [hx]
        exact mul_le_mul' (hHG x) le_rfl
      have h2 : (∫⁻ x, G x * H x ^ (r - 1) ∂μ) =
          ∫⁻ y, ∫⁻ x, F x y * H x ^ (r - 1) ∂μ ∂ν := by
        have hmul_eq : ∀ x, G x * H x ^ (r - 1) = ∫⁻ y, F x y * H x ^ (r - 1) ∂ν := fun x =>
          (lintegral_mul_const _ (hF.comp (measurable_const.prodMk measurable_id))).symm
        simp_rw [hmul_eq]
        have hm : Measurable (Function.uncurry fun x y => F x y * H x ^ (r - 1)) :=
          hF.mul ((hH_meas.comp measurable_fst).pow_const (r - 1))
        exact lintegral_lintegral_swap hm.aemeasurable
      have h3 (y : β) : (∫⁻ x, F x y * H x ^ (r - 1) ∂μ) ≤
          (∫⁻ x, F x y ^ r ∂μ) ^ (1 / r) * I ^ (1 / (r / (r - 1))) := by
        have hFy : Measurable (fun x => F x y) := hF.comp (measurable_id.prodMk measurable_const)
        have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hFy.aemeasurable
          (hH_meas.pow_const (r - 1)).aemeasurable
        have hpow : ∀ x, (H x ^ (r - 1)) ^ (r / (r - 1)) = H x ^ r := fun x => by
          rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ (sub_ne_zero.mpr hr1.ne')]
        simpa only [Pi.mul_apply, hpow] using hhold
      calc I ≤ ∫⁻ y, ∫⁻ x, F x y * H x ^ (r - 1) ∂μ ∂ν := h1.trans_eq h2
        _ ≤ ∫⁻ y, (∫⁻ x, F x y ^ r ∂μ) ^ (1 / r) * I ^ (1 / (r / (r - 1))) ∂ν :=
            lintegral_mono h3
        _ = (∫⁻ y, (∫⁻ x, F x y ^ r ∂μ) ^ (1 / r) ∂ν) * I ^ (1 / (r / (r - 1))) :=
            lintegral_mul_const _ ((hF.pow_const r).lintegral_prod_left'.pow_const (1 / r))
    have hsplit : I = I ^ (1 / r) * I ^ (1 / (r / (r - 1))) := by
      have hexp : 1 / r + 1 / (r / (r - 1)) = 1 := by
        field_simp [hr0.ne', (sub_pos.mpr hr1).ne']; ring
      rw [← ENNReal.rpow_add _ _ hI0 hH_fin, hexp, ENNReal.rpow_one]
    have hq_pos : 0 < 1 / (r / (r - 1)) := by positivity
    have hIq0 : I ^ (1 / (r / (r - 1))) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hI0) hH_fin).ne'
    have hIqt : I ^ (1 / (r / (r - 1))) ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg hq_pos.le hH_fin).ne
    have hI_le2 : I ^ (1 / r) * I ^ (1 / (r / (r - 1))) ≤
        (∫⁻ y, (∫⁻ x, F x y ^ r ∂μ) ^ (1 / r) ∂ν) * I ^ (1 / (r / (r - 1))) :=
      hsplit.symm.le.trans hI_le
    have hmul := mul_le_mul' hI_le2 (le_refl (I ^ (1 / (r / (r - 1))))⁻¹)
    rwa [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hIq0 hIqt, mul_one, mul_one] at hmul
  -- Exhaust μ by finite-measure sets and truncate G
  let s : ℕ → Set α := spanningSets μ
  let H : ℕ → α → ℝ≥0∞ := fun n x => (s n).indicator (fun x => min (G x) (n : ℝ≥0∞)) x
  have hH_meas (n : ℕ) : Measurable (H n) :=
    (hG_meas.min measurable_const).indicator (measurableSet_spanningSets μ n)
  have hH_mono : Monotone (fun n x => H n x ^ r) := by
    intro m n hmn x
    refine ENNReal.rpow_le_rpow ?_ hr0.le
    by_cases hxm : x ∈ s m
    · have hxn : x ∈ s n := monotone_spanningSets μ hmn hxm
      simp only [H, Set.indicator_of_mem hxm, Set.indicator_of_mem hxn]
      exact min_le_min_left _ (Nat.cast_le.mpr hmn)
    · simp only [H, Set.indicator_of_notMem hxm]
      exact zero_le
  have hiSup_rpow : ∀ (f : ℕ → ℝ≥0∞) {t : ℝ}, 0 < t → (⨆ n, f n) ^ t = ⨆ n, f n ^ t := by
    intro f t ht
    refine le_antisymm ?_ (iSup_le fun n => ENNReal.rpow_le_rpow (le_iSup f n) ht.le)
    have h1 : (⨆ n, f n) ≤ (⨆ n, f n ^ t) ^ (1 / t) := iSup_le fun n => by
      have hn := ENNReal.rpow_le_rpow (le_iSup (fun k => f k ^ t) n) (one_div_pos.mpr ht).le
      rwa [← ENNReal.rpow_mul, mul_one_div_cancel ht.ne', ENNReal.rpow_one] at hn
    have h2 := ENNReal.rpow_le_rpow h1 ht.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel ht.ne', ENNReal.rpow_one] at h2
  have hH_sup (x : α) : (⨆ n : ℕ, H n x ^ r) = G x ^ r := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun n => ENNReal.rpow_le_rpow ?_ hr0.le
      by_cases hxn : x ∈ s n
      · simp [H, Set.indicator_of_mem hxn]
      · simp [H, Set.indicator_of_notMem hxn]
    · obtain ⟨N, hN⟩ := mem_iUnion.mp (by rw [iUnion_spanningSets μ]; exact mem_univ x)
      have hsup_min : (⨆ n : ℕ, min (G x) (n : ℝ≥0∞)) = G x := by
        refine le_antisymm (iSup_le fun n => min_le_left _ _) ?_
        by_cases hGx : G x = ⊤
        · rw [hGx, top_le_iff]
          exact eq_top_iff.mpr (le_of_forall_lt fun b hb => by
            obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hb.ne
            exact lt_of_lt_of_le hn (le_iSup_of_le n (by simp)))
        · obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hGx
          exact le_iSup_of_le n (by rw [min_eq_left hn.le])
      rw [← hsup_min, hiSup_rpow _ hr0]
      refine iSup_le fun m => ?_
      refine le_iSup_of_le (max m N) ?_
      have hx_mem : x ∈ s (max m N) := monotone_spanningSets μ (le_max_right m N) hN
      refine ENNReal.rpow_le_rpow ?_ hr0.le
      simp only [H, Set.indicator_of_mem hx_mem]
      exact min_le_min_left _ (Nat.cast_le.mpr (le_max_left m N))
  have hsup_eq : (∫⁻ x, G x ^ r ∂μ) = ⨆ n : ℕ, ∫⁻ x, H n x ^ r ∂μ := by
    rw [← lintegral_iSup (fun n => (hH_meas n).pow_const r) hH_mono]
    exact lintegral_congr fun x => (hH_sup x).symm
  rw [hsup_eq, hiSup_rpow _ (one_div_pos.mpr hr0)]
  refine iSup_le fun n => hH_le (H n) (hH_meas n) (fun x => ?_) ?_
  · by_cases hx : x ∈ s n
    · simp [H, Set.indicator_of_mem hx]
    · simp [H, Set.indicator_of_notMem hx]
  · have hle : ∫⁻ x, H n x ^ r ∂μ ≤ ∫⁻ x in s n, (n : ℝ≥0∞) ^ r ∂μ := by
      rw [← lintegral_indicator (measurableSet_spanningSets μ n)]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ s n
      · simp only [H, Set.indicator_of_mem hx]
        rw [Set.indicator_of_mem (show x ∈ spanningSets μ n from hx)]
        exact ENNReal.rpow_le_rpow (min_le_right _ _) hr0.le
      · simp [H, Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hr0]
    rw [setLIntegral_const] at hle
    exact (hle.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hr0.le (ENNReal.natCast_ne_top n))
      (measure_spanningSets_lt_top μ n))).ne

/-- Young's convolution inequality in `ℝ≥0∞` for any additive group with a `σ`-finite
translation- and negation-invariant measure. -/
theorem young_convolution_ennreal {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableNeg G] (μ : Measure G) [SigmaFinite μ]
    (hadd : ∀ a : G, MeasurePreserving (fun x => x + a) μ μ)
    (hneg : MeasurePreserving (fun x => -x) μ μ)
    {r s σ : ℝ} (hs : 1 ≤ s) (hσ : 1 ≤ σ) (hr : 1 ≤ r)
    (hrel : 1 / s + 1 / σ = 1 + 1 / r)
    (K u : G → ℝ≥0∞) (hK : Measurable K) (hu : Measurable u) :
    (∫⁻ x, (∫⁻ y, K (x - y) * u y ∂μ) ^ r ∂μ) ^ (1 / r) ≤
      (∫⁻ x, K x ^ σ ∂μ) ^ (1 / σ) * (∫⁻ x, u x ^ s ∂μ) ^ (1 / s) := by
  have hs0 : 0 < s := by linarith
  have hσ0 : 0 < σ := by linarith
  have hr0 : 0 < r := by linarith
  have hsr : s ≤ r := by
    have : 1 / r ≤ 1 / s := by
      have : 1 / σ ≤ 1 := by rw [div_le_one hσ0]; exact hσ
      linarith
    exact (one_div_le_one_div hr0 hs0).mp this
  have hσr : σ ≤ r := by
    have : 1 / r ≤ 1 / σ := by
      have : 1 / s ≤ 1 := by rw [div_le_one hs0]; exact hs
      linarith
    exact (one_div_le_one_div hr0 hσ0).mp this
  -- Handle boundary cases s = 1 or σ = 1 by Minkowski
  rcases eq_or_lt_of_le hσ with rfl | hσ1
  · have hsr_eq : s = r := by
      have : 1 / s = 1 / r := by linarith
      exact inv_inj.mp (by simpa only [one_div] using this)
    subst hsr_eq
    have hchange (x : G) : (∫⁻ y, K (x - y) * u y ∂μ) = ∫⁻ z, K z * u (x - z) ∂μ := by
      have hsub : MeasurePreserving (fun y => x - y) μ μ := by
        convert (hadd x).comp hneg using 1
        ext y; simp [sub_eq_add_neg, add_comm]
      have hinv : ∀ y, x - (x - y) = y := fun y => sub_sub_cancel x y
      calc ∫⁻ y, K (x - y) * u y ∂μ
          = ∫⁻ y, K (x - y) * u (x - (x - y)) ∂μ := by simp_rw [hinv]
        _ = ∫⁻ z, K z * u (x - z) ∂μ := by
            have hm : Measurable (fun z => K z * u (x - z)) :=
              hK.mul (hu.comp (measurable_const.sub measurable_id))
            exact hsub.lintegral_comp hm
    simp_rw [hchange]
    have hF : Measurable (Function.uncurry fun x z => K z * u (x - z)) :=
      (hK.comp measurable_snd).mul (hu.comp (measurable_fst.sub measurable_snd))
    refine (minkowski_integral_ennreal μ μ hs _ hF).trans_eq ?_
    simp only [ENNReal.rpow_one, div_one]
    have hshift (z : G) : (∫⁻ x, (K z * u (x - z)) ^ s ∂μ) ^ (1 / s) =
        K z * (∫⁻ x, u x ^ s ∂μ) ^ (1 / s) := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, lintegral_const_mul _ (show Measurable (fun x => u (x - z) ^ s) from (hu.comp (measurable_sub_const z)).pow_const s)]
      have hsub : (∫⁻ x, u (x - z) ^ s ∂μ) = ∫⁻ x, u x ^ s ∂μ := by
        simpa [sub_eq_add_neg] using (hadd (-z)).lintegral_comp (hu.pow_const s)
      rw [hsub, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hs0.ne', ENNReal.rpow_one]
    simp_rw [hshift]
    rw [lintegral_mul_const _ hK]
  rcases eq_or_lt_of_le hs with rfl | hs1
  · have hσr_eq : σ = r := by
      have : 1 / σ = 1 / r := by linarith
      exact inv_inj.mp (by simpa only [one_div] using this)
    subst hσr_eq
    have hF : Measurable (Function.uncurry fun x y => K (x - y) * u y) :=
      (hK.comp (measurable_fst.sub measurable_snd)).mul (hu.comp measurable_snd)
    refine (minkowski_integral_ennreal μ μ hσ _ hF).trans_eq ?_
    simp only [ENNReal.rpow_one, div_one]
    have hshift (y : G) : (∫⁻ x, (K (x - y) * u y) ^ σ ∂μ) ^ (1 / σ) =
        (∫⁻ x, K x ^ σ ∂μ) ^ (1 / σ) * u y := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hσ0.le, lintegral_mul_const _ (show Measurable (fun x => K (x - y) ^ σ) from (hK.comp (measurable_sub_const y)).pow_const σ)]
      have hsub : (∫⁻ x, K (x - y) ^ σ ∂μ) = ∫⁻ x, K x ^ σ ∂μ := by
        simpa [sub_eq_add_neg] using (hadd (-y)).lintegral_comp (hK.pow_const σ)
      rw [hsub, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hσ0.ne', ENNReal.rpow_one]
    simp_rw [hshift]
    rw [lintegral_const_mul _ hu]
  -- General case: s > 1, σ > 1, so r > s > 1 and r > σ > 1
  have hr_gt_s : s < r := by
    have : 1 / r < 1 / s := by
      have : 1 / σ < 1 := (div_lt_one hσ0).mpr hσ1
      linarith
    exact (one_div_lt_one_div hr0 hs0).mp this
  have hr_gt_σ : σ < r := by
    have : 1 / r < 1 / σ := by
      have : 1 / s < 1 := (div_lt_one hs0).mpr hs1
      linarith
    exact (one_div_lt_one_div hr0 hσ0).mp this
  have hσ'_pos : 0 < 1 - σ / r := by
    rw [sub_pos, div_lt_one hr0]; exact hr_gt_σ
  have hs'_pos : 0 < 1 - s / r := by
    rw [sub_pos, div_lt_one hr0]; exact hr_gt_s
  -- Exponents for two-step Holder: p1 = 1 / (1 - 1/σ) > 1, q1 = σ / (σ - 1) etc.
  -- Split K(x-y) u(y) = [K(x-y)^(σ/r) u(y)^(s/r)] * [K(x-y)^(1 - σ/r) * u(y)^(1 - s/r)]
  -- Step 1: Holder with (r, r') where 1/r' = 1 - 1/r = (1/σ - 1/r) + (1/s - 1/r)
  have hr1 : 1 < r := lt_trans hs1 hr_gt_s
  let r' := r / (r - 1)
  have hrr' : r.HolderConjugate r' := by
    rw [Real.holderConjugate_iff]
    exact ⟨hr1, by dsimp [r']; field_simp [hr0.ne', (sub_pos.mpr hr1).ne']; ring⟩
  -- Step 2: on the second factor, Holder with p2 = (1 - 1/r) / (1/σ - 1/r) and q2 = (1 - 1/r) / (1/s - 1/r)
  let p2 := (1 - 1 / r) / (1 / σ - 1 / r)
  let q2 := (1 - 1 / r) / (1 / s - 1 / r)
  have hdσ : 0 < 1 / σ - 1 / r := sub_pos.mpr ((one_div_lt_one_div hr0 hσ0).mpr hr_gt_σ)
  have hds : 0 < 1 / s - 1 / r := sub_pos.mpr ((one_div_lt_one_div hr0 hs0).mpr hr_gt_s)
  have hsum_d : (1 / σ - 1 / r) + (1 / s - 1 / r) = 1 - 1 / r := by linarith
  have hp2q2 : p2.HolderConjugate q2 := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hdσ).mpr (by linarith), ?_⟩
    have h1r : 0 < 1 - 1 / r := by linarith
    dsimp [p2, q2]
    rw [inv_div, inv_div, ← add_div, hsum_d, div_self h1r.ne']
  have hpt (x : G) :
      (∫⁻ y, K (x - y) * u y ∂μ) ^ r ≤
        (∫⁻ y, K (x - y) ^ σ * u y ^ s ∂μ) *
          (∫⁻ y, K y ^ σ ∂μ) ^ (r / σ - 1) *
          (∫⁻ y, u y ^ s ∂μ) ^ (r / s - 1) := by
    have hfac (y : G) :
        K (x - y) * u y =
          (K (x - y) ^ (σ / r) * u y ^ (s / r)) *
          (K (x - y) ^ (1 - σ / r) * u y ^ (1 - s / r)) := by
      have hK_eq : K (x - y) = K (x - y) ^ (σ / r) * K (x - y) ^ (1 - σ / r) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) hσ'_pos.le, add_sub_cancel, ENNReal.rpow_one]
      have hu_eq : u y = u y ^ (s / r) * u y ^ (1 - s / r) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) hs'_pos.le, add_sub_cancel, ENNReal.rpow_one]
      conv_lhs => rw [hK_eq, hu_eq]
      ring
    simp_rw [hfac]
    have hKm : Measurable (fun y => K (x - y)) := hK.comp (measurable_const.sub measurable_id)
    have hhold1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hrr'
      ((hKm.pow_const (σ / r)).mul (hu.pow_const (s / r))).aemeasurable
      ((hKm.pow_const (1 - σ / r)).mul (hu.pow_const (1 - s / r))).aemeasurable
    have hpow1 (y : G) : (K (x - y) ^ (σ / r) * u y ^ (s / r)) ^ r = K (x - y) ^ σ * u y ^ s := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        div_mul_cancel₀ _ hr0.ne', div_mul_cancel₀ _ hr0.ne']
    have hhold2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hp2q2
      ((hKm.pow_const (1 - σ / r)).pow_const r').aemeasurable
      ((hu.pow_const (1 - s / r)).pow_const r').aemeasurable
    have h1r_ne : 1 - 1 / r ≠ 0 := (by linarith : (0 : ℝ) < 1 - 1 / r).ne'
    have hr'_eq : r' = 1 / (1 - 1 / r) := by
      dsimp [r']; field_simp [hr0.ne', (sub_pos.mpr hr1).ne']
    have hexpK : (1 - σ / r) * (r' * p2) = σ := by
      rw [hr'_eq]; dsimp [p2]
      have h1 : 1 - σ / r = σ * (1 / σ - 1 / r) := by field_simp [hr0.ne', hσ0.ne']
      rw [h1]; exact aux_cancel _ _ _ hdσ.ne' h1r_ne
    have hexpu : (1 - s / r) * (r' * q2) = s := by
      rw [hr'_eq]; dsimp [q2]
      have h1 : 1 - s / r = s * (1 / s - 1 / r) := by field_simp [hr0.ne', hs0.ne']
      rw [h1]; exact aux_cancel _ _ _ hds.ne' h1r_ne
    have hpowK (y : G) : ((K (x - y) ^ (1 - σ / r)) ^ r') ^ p2 = K (x - y) ^ σ := by
      rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, hexpK]
    have hpowu (y : G) : ((u y ^ (1 - s / r)) ^ r') ^ q2 = u y ^ s := by
      rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, hexpu]
    have hKshift : (∫⁻ y, K (x - y) ^ σ ∂μ) = ∫⁻ y, K y ^ σ ∂μ := by
      have hsub : MeasurePreserving (fun y => x - y) μ μ := by
        convert (hadd x).comp hneg using 1
        ext y; simp [sub_eq_add_neg, add_comm]
      exact hsub.lintegral_comp (hK.pow_const σ)
    have hsec : (∫⁻ y, (K (x - y) ^ (1 - σ / r) * u y ^ (1 - s / r)) ^ r' ∂μ) ≤
        (∫⁻ y, K y ^ σ ∂μ) ^ (1 / p2) * (∫⁻ y, u y ^ s ∂μ) ^ (1 / q2) := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hrr'.symm.pos.le]
      refine hhold2.trans_eq ?_
      simp only [hpowK, hpowu, hKshift]
    have hstep := ENNReal.rpow_le_rpow hhold1 hr0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne',
      ENNReal.rpow_one, ← ENNReal.rpow_mul] at hstep
    simp_rw [Pi.mul_apply, hpow1] at hstep
    refine hstep.trans ?_
    have hr_div_r' : 1 / r' * r = r - 1 := by
      dsimp [r']; field_simp [hr0.ne', (sub_pos.mpr hr1).ne']
    rw [hr_div_r']
    calc (∫⁻ y, K (x - y) ^ σ * u y ^ s ∂μ) *
          (∫⁻ y, (K (x - y) ^ (1 - σ / r) * u y ^ (1 - s / r)) ^ r' ∂μ) ^ (r - 1)
        ≤ (∫⁻ y, K (x - y) ^ σ * u y ^ s ∂μ) *
          ((∫⁻ y, K y ^ σ ∂μ) ^ (1 / p2) * (∫⁻ y, u y ^ s ∂μ) ^ (1 / q2)) ^ (r - 1) := by
          gcongr
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr hr1.le), ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul, mul_assoc]
          have he1 : 1 / p2 * (r - 1) = r / σ - 1 := by
            exact aux_exp r σ hr0.ne' h1r_ne hdσ.ne'
          have he2 : 1 / q2 * (r - 1) = r / s - 1 := by
            exact aux_exp r s hr0.ne' h1r_ne hds.ne'
          rw [he1, he2]
  have hint : (∫⁻ x, (∫⁻ y, K (x - y) * u y ∂μ) ^ r ∂μ) ≤
      (∫⁻ x, K x ^ σ ∂μ) ^ (r / σ) * (∫⁻ x, u x ^ s ∂μ) ^ (r / s) := by
    calc ∫⁻ x, (∫⁻ y, K (x - y) * u y ∂μ) ^ r ∂μ
        ≤ ∫⁻ x, (∫⁻ y, K (x - y) ^ σ * u y ^ s ∂μ) *
            ((∫⁻ y, K y ^ σ ∂μ) ^ (r / σ - 1) * (∫⁻ y, u y ^ s ∂μ) ^ (r / s - 1)) ∂μ := by
          refine lintegral_mono fun x => ?_
          simpa [mul_assoc] using hpt x
      _ = (∫⁻ x, ∫⁻ y, K (x - y) ^ σ * u y ^ s ∂μ ∂μ) *
            ((∫⁻ y, K y ^ σ ∂μ) ^ (r / σ - 1) * (∫⁻ y, u y ^ s ∂μ) ^ (r / s - 1)) := by
          have hm : Measurable (fun x => ∫⁻ y, K (x - y) ^ σ * u y ^ s ∂μ) :=
            (((hK.comp (measurable_fst.sub measurable_snd)).pow_const σ).mul
              ((hu.comp measurable_snd).pow_const s)).lintegral_prod_right'
          exact lintegral_mul_const _ hm
      _ = (∫⁻ x, K x ^ σ ∂μ) * (∫⁻ x, u x ^ s ∂μ) *
            ((∫⁻ y, K y ^ σ ∂μ) ^ (r / σ - 1) * (∫⁻ y, u y ^ s ∂μ) ^ (r / s - 1)) := by
          congr 1
          have hm : Measurable (Function.uncurry fun x y => K (x - y) ^ σ * u y ^ s) :=
            ((hK.comp (measurable_fst.sub measurable_snd)).pow_const σ).mul
              ((hu.comp measurable_snd).pow_const s)
          rw [lintegral_lintegral_swap hm.aemeasurable]
          have hinner (y : G) : (∫⁻ x, K (x - y) ^ σ * u y ^ s ∂μ) =
              (∫⁻ x, K x ^ σ ∂μ) * u y ^ s := by
            rw [lintegral_mul_const _ (show Measurable (fun x => K (x - y) ^ σ) from (hK.comp (measurable_sub_const y)).pow_const σ)]
            congr 1
            simpa [sub_eq_add_neg] using (hadd (-y)).lintegral_comp (hK.pow_const σ)
          simp_rw [hinner]
          rw [lintegral_const_mul _ (hu.pow_const s)]
      _ = (∫⁻ x, K x ^ σ ∂μ) ^ (r / σ) * (∫⁻ x, u x ^ s ∂μ) ^ (r / s) := by
          have hK_p : (∫⁻ x, K x ^ σ ∂μ) * (∫⁻ x, K x ^ σ ∂μ) ^ (r / σ - 1) =
              (∫⁻ x, K x ^ σ ∂μ) ^ (r / σ) := by
            conv_lhs => arg 1; rw [← ENNReal.rpow_one (∫⁻ x, K x ^ σ ∂μ)]
            rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (sub_nonneg.mpr ((one_le_div hσ0).mpr hσr)),
              add_sub_cancel]
          have hu_p : (∫⁻ x, u x ^ s ∂μ) * (∫⁻ x, u x ^ s ∂μ) ^ (r / s - 1) =
              (∫⁻ x, u x ^ s ∂μ) ^ (r / s) := by
            conv_lhs => arg 1; rw [← ENNReal.rpow_one (∫⁻ x, u x ^ s ∂μ)]
            rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (sub_nonneg.mpr ((one_le_div hs0).mpr hsr)),
              add_sub_cancel]
          calc _ = ((∫⁻ x, K x ^ σ ∂μ) * (∫⁻ x, K x ^ σ ∂μ) ^ (r / σ - 1)) *
                    ((∫⁻ x, u x ^ s ∂μ) * (∫⁻ x, u x ^ s ∂μ) ^ (r / s - 1)) := by ring
            _ = _ := by rw [hK_p, hu_p]
  refine (ENNReal.rpow_le_rpow hint (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show r / σ * (1 / r) = 1 / σ by field_simp [hr0.ne', hσ0.ne'],
    show r / s * (1 / r) = 1 / s by field_simp [hr0.ne', hs0.ne']]

/-- Embedding `ℓ^q ↪ ℓ^a'` in `ℝ≥0∞` for `0 < q ≤ a'`. -/
theorem tsum_rpow_le_rpow_tsum {ι : Type*} (f : ι → ℝ≥0∞) {q a' : ℝ}
    (hq : 0 < q) (hqa : q ≤ a') :
    (∑' i, f i ^ a') ^ (1 / a') ≤ (∑' i, f i ^ q) ^ (1 / q) := by
  have ha' : 0 < a' := lt_of_lt_of_le hq hqa
  set S := (∑' i, f i ^ q) ^ (1 / q)
  by_cases hS0 : S = 0
  · have hfq0 : ∑' i, f i ^ q = 0 := by
      by_contra hne
      have hpos : 0 < (∑' i, f i ^ q) ^ (1 / q) := by
        by_cases ht : ∑' i, f i ^ q = ⊤
        · rw [ht, ENNReal.top_rpow_of_pos (one_div_pos.mpr hq)]; exact ENNReal.zero_lt_top
        · exact ENNReal.rpow_pos (pos_iff_ne_zero.mpr hne) ht
      exact hpos.ne' hS0
    have hfi : ∀ i, f i = 0 := fun i => by
      have := le_antisymm ((ENNReal.le_tsum i).trans_eq hfq0) zero_le
      by_contra hi
      exact (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hi) hq.le).ne' (by simpa [hi] using this)
    have hz : (∑' i, f i ^ a') = 0 := by simp [hfi, ENNReal.zero_rpow_of_pos ha']
    rw [hz, ENNReal.zero_rpow_of_pos (one_div_pos.mpr ha')]
    exact zero_le
  by_cases hSt : S = ⊤
  · rw [hSt]; exact le_top
  have hle (i : ι) : f i ≤ S := by
    have h1 : f i ^ q ≤ ∑' j, f j ^ q := ENNReal.le_tsum i
    have h2 := ENNReal.rpow_le_rpow h1 (one_div_pos.mpr hq).le
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one] at h2
  have hsum : ∑' i, f i ^ a' ≤ S ^ a' := by
    have hterm (i : ι) : f i ^ a' ≤ S ^ (a' - q) * f i ^ q := by
      have hsplit : f i ^ a' = f i ^ (a' - q) * f i ^ q := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hqa) hq.le, sub_add_cancel]
      rw [hsplit]
      exact mul_le_mul' (ENNReal.rpow_le_rpow (hle i) (sub_nonneg.mpr hqa)) le_rfl
    calc ∑' i, f i ^ a' ≤ ∑' i, S ^ (a' - q) * f i ^ q := ENNReal.tsum_le_tsum hterm
      _ = S ^ (a' - q) * ∑' i, f i ^ q := ENNReal.tsum_mul_left
      _ = S ^ (a' - q) * S ^ q := by
          congr 1
          dsimp [S]
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]
      _ = S ^ a' := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hqa) hq.le, sub_add_cancel]
  refine (ENNReal.rpow_le_rpow hsum (one_div_pos.mpr ha').le).trans_eq ?_
  rw [← ENNReal.rpow_mul, mul_one_div_cancel ha'.ne', ENNReal.rpow_one]

/-- Layer-cake formula for `p`-th power of an `ℝ≥0∞`-valued measurable function. -/
theorem lintegral_rpow_eq_layercake {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {p : ℝ} (hp : 0 < p) {f : α → ℝ≥0∞} (hf : Measurable f) (hf_fin : ∀ᵐ x ∂μ, f x ≠ ⊤) :
    ∫⁻ x, f x ^ p ∂μ =
      ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < f x} * ENNReal.ofReal (p * t ^ (p - 1)) := by
  let g : α → ℝ := fun x => (f x).toReal
  have hg_nn : 0 ≤ᵐ[μ] g := Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg
  have hg_meas : AEMeasurable g μ := hf.ennreal_toReal.aemeasurable
  have hint : ∀ t > 0, IntervalIntegrable (fun s : ℝ => p * s ^ (p - 1)) volume 0 t := fun t ht => by
    have h1 : IntervalIntegrable (fun s : ℝ => s ^ (p - 1)) volume 0 t :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    exact h1.const_mul p
  have hgnn : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ p * t ^ (p - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg hp.le (Real.rpow_nonneg (le_of_lt ht) _)
  have hlc := lintegral_comp_eq_lintegral_meas_lt_mul μ hg_nn hg_meas hint hgnn
  have hlhs : ∫⁻ x, f x ^ p ∂μ = ∫⁻ x, ENNReal.ofReal (∫ t in 0..g x, p * t ^ (p - 1)) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hf_fin] with x hx
    have hgx : 0 ≤ g x := ENNReal.toReal_nonneg
    have hInt : (∫ t in (0 : ℝ)..g x, p * t ^ (p - 1)) = (g x) ^ p := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
      simp only [sub_add_cancel, Real.zero_rpow hp.ne', sub_zero]
      field_simp [hp.ne']
    rw [hInt, ← ENNReal.ofReal_rpow_of_nonneg hgx hp.le, ENNReal.ofReal_toReal hx]
  rw [hlhs, hlc]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  congr 1
  refine measure_congr ?_
  filter_upwards [hf_fin] with x hx
  simp only [Set.mem_setOf_eq, eq_iff_iff, g]
  exact (ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt ht) hx).symm

/-- Elementary real-interpolation bound for `L^{b'}` from explicit decompositions `h = a_k + b_k`
in `L^{b_-} + L^{b_+}` at dyadic scales `u_k = ρ^{-k}`. -/
theorem spatial_real_interp {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {b_minus b' b_plus ρ : ℝ}
    (hb1 : 1 ≤ b_minus) (hbm : b_minus < b') (hbp : b' < b_plus) (hρ : 1 < ρ)
    (h : α → ℝ≥0∞) (hh : Measurable h) (hh_fin : ∀ᵐ x ∂μ, h x ≠ ⊤)
    (a b : ℤ → α → ℝ≥0∞)
    (ha : ∀ k, Measurable (a k)) (hb : ∀ k, Measurable (b k))
    (hsplit : ∀ k x, h x ≤ a k x + b k x) :
    let θ₀ : ℝ := 1 / b_minus - 1 / b_plus
    let η : ℝ := (1 / b_minus - 1 / b') / θ₀
    let R : ℝ := ρ ^ (1 / θ₀)
    ∫⁻ x, h x ^ b' ∂μ ≤
      ENNReal.ofReal (R ^ (b' / b_minus)) *
        ∑' k : ℤ,
          (ENNReal.ofReal ((ρ ^ (-k : ℝ)) ^ (-η)) *
            ((∫⁻ x, a k x ^ b_minus ∂μ) ^ (1 / b_minus) +
              ENNReal.ofReal (ρ ^ (-k : ℝ)) * (∫⁻ x, b k x ^ b_plus ∂μ) ^ (1 / b_plus))) ^ b' := by
  intro θ₀ η R
  have hbm0 : 0 < b_minus := lt_of_lt_of_le zero_lt_one hb1
  have hb'0 : 0 < b' := lt_trans hbm0 hbm
  have hbp0 : 0 < b_plus := lt_trans hb'0 hbp
  have hρ0 : 0 < ρ := lt_trans zero_lt_one hρ
  have hθ₀ : 0 < θ₀ := sub_pos.mpr ((one_div_lt_one_div hbp0 hbm0).mpr (lt_trans hbm hbp))
  have hR1 : 1 < R := Real.one_lt_rpow hρ (one_div_pos.mpr hθ₀)
  have hR0 : 0 < R := lt_trans zero_lt_one hR1
  -- Define τ_k = (ρ^(-k))^(1/θ₀) = R^(-k)
  let τ : ℤ → ℝ := fun k => R ^ (-k : ℝ)
  have hτ_pos (k : ℤ) : 0 < τ k := Real.rpow_pos_of_pos hR0 _
  have hτ_step (k : ℤ) : τ k = R * τ (k + 1) := by
    dsimp [τ]
    rw [show (-(k + 1 : ℤ) : ℝ) = (-k : ℝ) - 1 by push_cast; ring,
      Real.rpow_sub hR0, Real.rpow_one, mul_div_cancel₀ _ hR0.ne']
  have hτ_pow (k : ℤ) : (τ k) ^ θ₀ = ρ ^ (-k : ℝ) := by
    dsimp [τ, R]
    rw [← Real.rpow_mul hρ0.le, ← Real.rpow_mul hρ0.le]
    congr 1
    field_simp [hθ₀.ne']
  -- Partition {t > 0 | 0 < μ {h > t} < ⊤} by k with τ(k+1) < μ{h > t} ≤ τ(k)
  let tmeas : ℝ → ℝ≥0∞ := fun t => μ {x | ENNReal.ofReal t < h x}
  let I : ℤ → Set ℝ := fun k =>
    {t ∈ Ioi (0 : ℝ) | ENNReal.ofReal (τ (k + 1)) < tmeas t ∧ tmeas t ≤ ENNReal.ofReal (τ k)}
  -- Note: if any term on the RHS is ⊤, inequality is trivial
  by_cases hRHS_top :
      (∑' k : ℤ,
        (ENNReal.ofReal ((ρ ^ (-k : ℝ)) ^ (-η)) *
          ((∫⁻ x, a k x ^ b_minus ∂μ) ^ (1 / b_minus) +
            ENNReal.ofReal (ρ ^ (-k : ℝ)) * (∫⁻ x, b k x ^ b_plus ∂μ) ^ (1 / b_plus))) ^ b') = ⊤
  · rw [hRHS_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hR0 _)).ne']
    exact le_top
  -- For each k, bound Φ_k := ‖a_k‖_{b_-} + ρ^{-k} ‖b_k‖_{b_+}
  let Φ : ℤ → ℝ≥0∞ := fun k =>
    (∫⁻ x, a k x ^ b_minus ∂μ) ^ (1 / b_minus) +
      ENNReal.ofReal (ρ ^ (-k : ℝ)) * (∫⁻ x, b k x ^ b_plus ∂μ) ^ (1 / b_plus)
  -- Key estimate: for t > 0, if m = tmeas t satisfies 0 < m ≤ τ(k), then
  -- t * m^(1/b_minus) ≤ Φ(k)
  have hkey (k : ℤ) (t : ℝ) (ht : 0 < t) (hm_le : tmeas t ≤ ENNReal.ofReal (τ k)) :
      ENNReal.ofReal t * (tmeas t) ^ (1 / b_minus) ≤ Φ k := by
    set E := {x | ENNReal.ofReal t < h x}
    have hE_meas : MeasurableSet E := measurableSet_lt measurable_const hh
    set m := μ E
    change ENNReal.ofReal t * m ^ (1 / b_minus) ≤ Φ k
    by_cases hm0 : m = 0
    · rw [hm0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hbm0), mul_zero]; exact zero_le
    have hmt : m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hm_le
    -- Holder on E for a k and b k
    have h1 : ENNReal.ofReal t * m ≤ ∫⁻ x in E, h x ∂μ := by
      rw [← setLIntegral_const]
      exact setLIntegral_mono_ae hh.aemeasurable
        (Filter.Eventually.of_forall fun x hx => le_of_lt hx)
    have h2 : ∫⁻ x in E, h x ∂μ ≤ (∫⁻ x in E, a k x ∂μ) + (∫⁻ x in E, b k x ∂μ) := by
      calc ∫⁻ x in E, h x ∂μ ≤ ∫⁻ x in E, (a k x + b k x) ∂μ :=
            lintegral_mono fun x => hsplit k x
        _ = (∫⁻ x in E, a k x ∂μ) + (∫⁻ x in E, b k x ∂μ) :=
            lintegral_add_left (ha k) _
    have hhold_gen (s : ℝ) (hs1 : 1 ≤ s) (f : α → ℝ≥0∞) (hf : Measurable f) :
        ∫⁻ x in E, f x ∂μ ≤ m ^ (1 - 1 / s) * (∫⁻ x, f x ^ s ∂μ) ^ (1 / s) := by
      rcases eq_or_lt_of_le hs1 with rfl | hs_gt
      · simp only [div_one, sub_self, ENNReal.rpow_zero, one_mul, ENNReal.rpow_one]
        exact setLIntegral_le_lintegral E f
      have hconj : (s / (s - 1)).HolderConjugate s := by
        rw [Real.holderConjugate_iff]
        refine ⟨(one_lt_div (sub_pos.mpr hs_gt)).mpr (by linarith), ?_⟩
        field_simp [(lt_trans zero_lt_one hs_gt).ne', (sub_pos.mpr hs_gt).ne']; ring
      have hh' := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict E) hconj
        (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable hf.aemeasurable
      simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ] at hh'
      refine hh'.trans ?_
      have hexp : 1 / (s / (s - 1)) = 1 - 1 / s := by
        field_simp [(lt_trans zero_lt_one hs_gt).ne', (sub_pos.mpr hs_gt).ne']
      rw [hexp]
      exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral E _) (by positivity))
    have ha_bd := hhold_gen b_minus hb1 (a k) (ha k)
    have hb_bd := hhold_gen b_plus (le_of_lt (lt_trans (lt_of_le_of_lt hb1 hbm) hbp)) (b k) (hb k)
    have hmul_le : ENNReal.ofReal t * m ≤
        m ^ (1 - 1 / b_minus) * (∫⁻ x, a k x ^ b_minus ∂μ) ^ (1 / b_minus) +
        m ^ (1 - 1 / b_plus) * (∫⁻ x, b k x ^ b_plus ∂μ) ^ (1 / b_plus) :=
      h1.trans (h2.trans (add_le_add ha_bd hb_bd))
    have hm_split1 : m = m ^ (1 - 1 / b_minus) * m ^ (1 / b_minus) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr ((div_le_one hbm0).mpr hb1)) (by positivity),
        sub_add_cancel, ENNReal.rpow_one]
    have hm_split2 : m ^ (1 - 1 / b_plus) = m ^ (1 - 1 / b_minus) * m ^ θ₀ := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr ((div_le_one hbm0).mpr hb1)) hθ₀.le]
      congr 1; dsimp [θ₀]; ring
    have hm_pow_le : m ^ θ₀ ≤ ENNReal.ofReal (ρ ^ (-k : ℝ)) := by
      calc m ^ θ₀ ≤ (ENNReal.ofReal (τ k)) ^ θ₀ := ENNReal.rpow_le_rpow hm_le hθ₀.le
        _ = ENNReal.ofReal ((τ k) ^ θ₀) := ENNReal.ofReal_rpow_of_nonneg (hτ_pos k).le hθ₀.le
        _ = ENNReal.ofReal (ρ ^ (-k : ℝ)) := by rw [hτ_pow k]
    have hmul_le' : m ^ (1 - 1 / b_minus) * (ENNReal.ofReal t * m ^ (1 / b_minus)) ≤
        m ^ (1 - 1 / b_minus) * Φ k := by
      calc m ^ (1 - 1 / b_minus) * (ENNReal.ofReal t * m ^ (1 / b_minus))
          = ENNReal.ofReal t * (m ^ (1 - 1 / b_minus) * m ^ (1 / b_minus)) := by ring
        _ = ENNReal.ofReal t * m := by rw [← hm_split1]
        _ ≤ m ^ (1 - 1 / b_minus) * (∫⁻ x, a k x ^ b_minus ∂μ) ^ (1 / b_minus) +
            m ^ (1 - 1 / b_plus) * (∫⁻ x, b k x ^ b_plus ∂μ) ^ (1 / b_plus) := hmul_le
        _ = m ^ (1 - 1 / b_minus) * (∫⁻ x, a k x ^ b_minus ∂μ) ^ (1 / b_minus) +
            m ^ (1 - 1 / b_minus) * m ^ θ₀ * (∫⁻ x, b k x ^ b_plus ∂μ) ^ (1 / b_plus) := by rw [hm_split2]
        _ ≤ m ^ (1 - 1 / b_minus) * (∫⁻ x, a k x ^ b_minus ∂μ) ^ (1 / b_minus) +
            m ^ (1 - 1 / b_minus) * (ENNReal.ofReal (ρ ^ (-k : ℝ)) * (∫⁻ x, b k x ^ b_plus ∂μ) ^ (1 / b_plus)) := by
            rw [mul_assoc]; gcongr
        _ = m ^ (1 - 1 / b_minus) * Φ k := by rw [← mul_add]
    have hfac0 : m ^ (1 - 1 / b_minus) ≠ 0 :=
      (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hm0) (sub_nonneg.mpr ((div_le_one hbm0).mpr hb1))).ne'
    have hfact : m ^ (1 - 1 / b_minus) ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr ((div_le_one hbm0).mpr hb1)) hmt).ne
    exact (ENNReal.mul_le_mul_iff_right hfac0 hfact).mp hmul_le'
  -- Notice tmeas t < ⊤ for all t > 0 (since Φ 0 < ⊤ implies a 0 ∈ L^{b_-} and b 0 ∈ L^{b_+})
  have hΦ_ne_top (k : ℤ) : Φ k ≠ ⊤ := by
    intro htop
    have hterm : (ENNReal.ofReal ((ρ ^ (-k : ℝ)) ^ (-η)) * Φ k) ^ b' = ⊤ := by
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hρ0 _) _)).ne',
        ENNReal.top_rpow_of_pos hb'0]
    exact hRHS_top (top_unique (hterm ▸ ENNReal.le_tsum k))
  have htmeas_lt_top (t : ℝ) (ht : 0 < t) : tmeas t < ⊤ := by
    have hE_sub : {x | ENNReal.ofReal t < h x} ⊆
        {x | ENNReal.ofReal (t / 2) < a 0 x} ∪ {x | ENNReal.ofReal (t / 2) < b 0 x} := by
      intro x hx
      by_contra hnot
      simp only [mem_union, mem_setOf_eq, not_or, not_lt] at hnot
      have hle : h x ≤ ENNReal.ofReal t := by
        calc h x ≤ a 0 x + b 0 x := hsplit 0 x
          _ ≤ ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) := add_le_add hnot.1 hnot.2
          _ = ENNReal.ofReal t := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
      exact not_lt_of_ge hle hx
    have hΦ0 := hΦ_ne_top 0
    have ha0_fin : ∫⁻ x, a 0 x ^ b_minus ∂μ ≠ ⊤ := by
      intro htop
      have : (∫⁻ x, a 0 x ^ b_minus ∂μ) ^ (1 / b_minus) = ⊤ := by
        rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hbm0)]
      exact hΦ0 (by dsimp [Φ]; rw [this]; simp)
    have hb0_fin : ∫⁻ x, b 0 x ^ b_plus ∂μ ≠ ⊤ := by
      intro htop
      have : (∫⁻ x, b 0 x ^ b_plus ∂μ) ^ (1 / b_plus) = ⊤ := by
        rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hbp0)]
      have h1 : ENNReal.ofReal (ρ ^ (-(0 : ℤ) : ℝ)) ≠ 0 := by simp
      exact hΦ0 (by dsimp [Φ]; rw [this, ENNReal.mul_top h1]; simp)
    have hcheb (s : ℝ) (hs0 : 0 < s) (f : α → ℝ≥0∞) (hf : Measurable f)
        (hf_fin : ∫⁻ x, f x ^ s ∂μ ≠ ⊤) :
        μ {x | ENNReal.ofReal (t / 2) < f x} < ⊤ := by
      have hc : ENNReal.ofReal (t / 2) ^ s * μ {x | ENNReal.ofReal (t / 2) < f x} ≤
          ∫⁻ x, f x ^ s ∂μ := by
        calc _ ≤ ∫⁻ x in {x | ENNReal.ofReal (t / 2) < f x}, f x ^ s ∂μ := by
              rw [← setLIntegral_const]
              exact setLIntegral_mono' (measurableSet_lt measurable_const hf)
                fun x hx => ENNReal.rpow_le_rpow (le_of_lt hx) hs0.le
          _ ≤ ∫⁻ x, f x ^ s ∂μ := setLIntegral_le_lintegral _ _
      have hpos : ENNReal.ofReal (t / 2) ^ s ≠ 0 :=
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top).ne'
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top hpos] at hc
      exact hf_fin (top_unique hc)
    have h1 := hcheb b_minus hbm0 (a 0) (ha 0) ha0_fin
    have h2 := hcheb b_plus hbp0 (b 0) (hb 0) hb0_fin
    exact (measure_mono hE_sub).trans_lt ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨h1, h2⟩))
  -- Antitonicity and measurability of tmeas
  have htmeas_anti : Antitone tmeas := fun t₁ t₂ hle =>
    measure_mono fun x hx => lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hle) hx
  have htmeas_meas : Measurable tmeas := htmeas_anti.measurable
  have hI_meas (k : ℤ) : MeasurableSet (I k) :=
    measurableSet_Ioi.inter ((measurableSet_lt measurable_const htmeas_meas).inter
      (measurableSet_le htmeas_meas measurable_const))
  have hI_disj : Pairwise (Function.onFun Disjoint I) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro t ht₁ ht₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk : k₁ + 1 ≤ k₂ := Int.add_one_le_iff.mpr hlt
      have hτ_le : τ k₂ ≤ τ (k₁ + 1) := by
        dsimp [τ]
        refine Real.rpow_le_rpow_of_exponent_le hR1.le ?_
        exact neg_le_neg (by exact_mod_cast hk)
      exact not_lt_of_ge (ht₂.2.2.trans (ENNReal.ofReal_le_ofReal hτ_le)) ht₁.2.1
    · have hk : k₂ + 1 ≤ k₁ := Int.add_one_le_iff.mpr hgt
      have hτ_le : τ k₁ ≤ τ (k₂ + 1) := by
        dsimp [τ]
        refine Real.rpow_le_rpow_of_exponent_le hR1.le ?_
        exact neg_le_neg (by exact_mod_cast hk)
      exact not_lt_of_ge (ht₁.2.2.trans (ENNReal.ofReal_le_ofReal hτ_le)) ht₂.2.1
  -- Layer-cake decomposition
  rw [lintegral_rpow_eq_layercake μ hb'0 hh hh_fin]
  have hsplit_Ioi :
      ∫⁻ t in Ioi (0 : ℝ), tmeas t * ENNReal.ofReal (b' * t ^ (b' - 1)) =
        ∫⁻ t in ⋃ k : ℤ, I k, tmeas t * ENNReal.ofReal (b' * t ^ (b' - 1)) := by
    have hsub : (⋃ k : ℤ, I k) ⊆ Ioi (0 : ℝ) := iUnion_subset fun k t ht => ht.1
    have hcompl : ∀ t ∈ Ioi (0 : ℝ) \ ⋃ k : ℤ, I k, tmeas t = 0 := by
      intro t ⟨ht0, htnot⟩
      by_contra hne
      have hfin := htmeas_lt_top t ht0
      set m := (tmeas t).toReal
      have hm_pos : 0 < m := ENNReal.toReal_pos hne hfin.ne
      let k : ℤ := ⌊-Real.log m / Real.log R⌋
      have hlogR : 0 < Real.log R := Real.log_pos hR1
      have hk1 : (k : ℝ) ≤ -Real.log m / Real.log R := Int.floor_le _
      have hk2 : -Real.log m / Real.log R < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have hm_le : m ≤ τ k := by
        dsimp [τ]
        rw [Real.rpow_def_of_pos hR0, ← Real.exp_log hm_pos]
        apply Real.exp_le_exp.mpr
        have := (le_div_iff₀ hlogR).mp hk1
        linarith
      have hm_gt : τ (k + 1) < m := by
        dsimp [τ]
        rw [Real.rpow_def_of_pos hR0, ← Real.exp_log hm_pos]
        apply Real.exp_lt_exp.mpr
        have := (div_lt_iff₀ hlogR).mp hk2
        push_cast; linarith
      have ht_mem : t ∈ I k := by
        refine ⟨ht0, ?_, ?_⟩
        · rw [← ENNReal.ofReal_toReal hfin.ne]
          exact ENNReal.ofReal_lt_ofReal_iff hm_pos |>.mpr hm_gt
        · rw [← ENNReal.ofReal_toReal hfin.ne]
          exact ENNReal.ofReal_le_ofReal hm_le
      exact htnot (mem_iUnion.mpr ⟨k, ht_mem⟩)
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator (MeasurableSet.iUnion hI_meas)]
    refine lintegral_congr fun t => ?_
    by_cases htU : t ∈ ⋃ k : ℤ, I k
    · rw [Set.indicator_of_mem (hsub htU), Set.indicator_of_mem htU]
    · rw [Set.indicator_of_notMem htU]
      by_cases ht0 : t ∈ Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem ht0, hcompl t ⟨ht0, htU⟩, zero_mul]
      · rw [Set.indicator_of_notMem ht0]
  rw [hsplit_Ioi, lintegral_iUnion hI_meas hI_disj, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  -- Bound integral on I k
  let Lk : ℝ := (Φ k).toReal * (τ (k + 1)) ^ (-(1 / b_minus))
  have hLk_nn : 0 ≤ Lk := mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (hτ_pos _).le _)
  have hIk_sub : I k ⊆ Ioc (0 : ℝ) Lk := by
    intro t ⟨ht0, hgt, hle⟩
    refine ⟨ht0, ?_⟩
    have h1 := hkey k t ht0 hle
    have h2 : ENNReal.ofReal (t * (τ (k + 1)) ^ (1 / b_minus)) ≤ Φ k := by
      rw [ENNReal.ofReal_mul ht0.le, ← ENNReal.ofReal_rpow_of_nonneg (hτ_pos _).le (by positivity)]
      exact (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hgt.le (by positivity))).trans h1
    have h3 : t * (τ (k + 1)) ^ (1 / b_minus) ≤ (Φ k).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal (hΦ_ne_top k)).mp h2
    have hpow_pos : 0 < (τ (k + 1)) ^ (1 / b_minus) := Real.rpow_pos_of_pos (hτ_pos _) _
    have h4 : t ≤ (Φ k).toReal / (τ (k + 1)) ^ (1 / b_minus) := (le_div_iff₀ hpow_pos).mpr h3
    rwa [div_eq_mul_inv, ← Real.rpow_neg (hτ_pos _).le] at h4
  calc ∫⁻ t in I k, tmeas t * ENNReal.ofReal (b' * t ^ (b' - 1))
      ≤ ∫⁻ t in I k, ENNReal.ofReal (τ k) * ENNReal.ofReal (b' * t ^ (b' - 1)) := by
        exact setLIntegral_mono' (hI_meas k) fun t ht => mul_le_mul' ht.2.2 le_rfl
    _ ≤ ∫⁻ t in Ioc (0 : ℝ) Lk, ENNReal.ofReal (τ k) * ENNReal.ofReal (b' * t ^ (b' - 1)) :=
        lintegral_mono_set hIk_sub
    _ = ENNReal.ofReal (τ k) * ∫⁻ t in Ioc (0 : ℝ) Lk, ENNReal.ofReal (b' * t ^ (b' - 1)) :=
        lintegral_const_mul _ (by fun_prop)
    _ = ENNReal.ofReal (τ k) * ENNReal.ofReal (Lk ^ b') := by
        congr 1
        have hint : IntervalIntegrable (fun t : ℝ => b' * t ^ (b' - 1)) volume 0 Lk :=
          (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul b'
        have hnn : ∀ᵐ t ∂volume.restrict (Ioc 0 Lk), 0 ≤ b' * t ^ (b' - 1) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact mul_nonneg hb'0.le (Real.rpow_nonneg ht.1.le _)
        rw [← ofReal_integral_eq_lintegral_ofReal (intervalIntegrable_iff_integrableOn_Ioc_of_le hLk_nn |>.mp hint) hnn,
          ← intervalIntegral.integral_of_le hLk_nn, intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by linarith))]
        simp only [sub_add_cancel, Real.zero_rpow hb'0.ne', sub_zero]
        congr 1; field_simp [hb'0.ne']
    _ = ENNReal.ofReal (R ^ (b' / b_minus)) *
          (ENNReal.ofReal ((ρ ^ (-k : ℝ)) ^ (-η)) * Φ k) ^ b' := by
        rw [← ENNReal.ofReal_mul (hτ_pos k).le]
        rw [← ENNReal.ofReal_toReal (hΦ_ne_top k), ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_pos_of_pos hρ0 _).le _),
          ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg (Real.rpow_pos_of_pos hρ0 _).le _) ENNReal.toReal_nonneg) hb'0.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hR0.le _)]
        congr 1
        dsimp [Lk]
        rw [Real.mul_rpow ENNReal.toReal_nonneg (Real.rpow_nonneg (hτ_pos _).le _),
          Real.mul_rpow (Real.rpow_nonneg (Real.rpow_pos_of_pos hρ0 _).le _) ENNReal.toReal_nonneg]
        have hcoeff : τ k * ((τ (k + 1)) ^ (-(1 / b_minus))) ^ b' =
            R ^ (b' / b_minus) * ((ρ ^ (-k : ℝ)) ^ (-η)) ^ b' := by
          have htk1 : τ (k + 1) = τ k / R := by rw [hτ_step k, mul_div_cancel_left₀ _ hR0.ne']
          have hee : ((τ (k + 1)) ^ (-(1 / b_minus))) ^ b' = (τ (k + 1)) ^ (-(b' / b_minus)) := by
            rw [← Real.rpow_mul (hτ_pos (k + 1)).le]; congr 1; ring
          rw [hee, htk1, ← Real.rpow_mul (Real.rpow_pos_of_pos hρ0 _).le, Real.div_rpow (hτ_pos k).le hR0.le,
            Real.rpow_neg hR0.le, div_inv_eq_mul,
            show τ k * ((τ k) ^ (-(b' / b_minus)) * R ^ (b' / b_minus)) =
              R ^ (b' / b_minus) * (τ k * (τ k) ^ (-(b' / b_minus))) by ring]
          congr 1
          have hone : τ k * (τ k) ^ (-(b' / b_minus)) = (τ k) ^ (1 + -(b' / b_minus)) := by
            rw [Real.rpow_add (hτ_pos k), Real.rpow_one]
          rw [hone]
          rw [← hτ_pow k, ← Real.rpow_mul (hτ_pos k).le]
          congr 1
          dsimp [η]
          field_simp [hθ₀.ne', hbm0.ne', hb'0.ne']
          ring
        calc τ k * ((Φ k).toReal ^ b' * ((τ (k + 1)) ^ (-(1 / b_minus))) ^ b')
            = (τ k * ((τ (k + 1)) ^ (-(1 / b_minus))) ^ b') * (Φ k).toReal ^ b' := by ring
          _ = (R ^ (b' / b_minus) * ((ρ ^ (-k : ℝ)) ^ (-η)) ^ b') * (Φ k).toReal ^ b' := by rw [hcoeff]
          _ = _ := by ring

/-- One-variable Marcinkiewicz dyadic summation inequality (Equation 4). -/
theorem marcinkiewicz_dyadic_sum {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {m : ℕ} (hm : 1 ≤ m) {s₀ q s₁ r C₀ C₁ : ℝ}
    (hs₀1 : 1 < s₀) (hs₀q : s₀ < q) (hqs₁ : q < s₁) (hs₁r : s₁ < r)
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (T : ℤ → (X → ℝ≥0∞) → ℝ≥0∞)
    (hsub : ∀ l u v, Measurable u → Measurable v → T l (u + v) ≤ T l u + T l v)
    (hbd0 : ∀ l u, Measurable u →
      T l u ≤ ENNReal.ofReal (C₀ * (2 : ℝ) ^ ((m : ℝ) * (l : ℝ) * (1 / s₀ - 1 / r))) *
        (∫⁻ x, u x ^ s₀ ∂μ) ^ (1 / s₀))
    (hbd1 : ∀ l u, Measurable u →
      T l u ≤ ENNReal.ofReal (C₁ * (2 : ℝ) ^ ((m : ℝ) * (l : ℝ) * (1 / s₁ - 1 / r))) *
        (∫⁻ x, u x ^ s₁ ∂μ) ^ (1 / s₁))
    (u : X → ℝ≥0∞) (hu : Measurable u) :
    let δ : ℝ := 1 / q - 1 / r
    ∑' l : ℤ, (ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ) * δ * (l : ℝ))) * T l u) ^ q ≤
      ENNReal.ofReal (q * (2 : ℝ) ^ q / (1 - (2 : ℝ) ^ (-(m : ℝ))) *
        (C₀ ^ s₀ / (q - s₀) + C₁ ^ s₁ / (s₁ - q))) * ∫⁻ x, u x ^ q ∂μ := by
  intro δ
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hm)
  have hs₀0 : 0 < s₀ := lt_trans zero_lt_one hs₀1
  have hq0 : 0 < q := lt_trans hs₀0 hs₀q
  have hs₁0 : 0 < s₁ := lt_trans hq0 hqs₁
  have hr0 : 0 < r := lt_trans hs₁0 hs₁r
  have h2m_lt1 : (2 : ℝ) ^ (-(m : ℝ)) < 1 := by
    rw [Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hm0)
  have h1m_pos : 0 < 1 - (2 : ℝ) ^ (-(m : ℝ)) := sub_pos.mpr h2m_lt1
  have hconst_pos : 0 < q * (2 : ℝ) ^ q / (1 - (2 : ℝ) ^ (-(m : ℝ))) *
      (C₀ ^ s₀ / (q - s₀) + C₁ ^ s₁ / (s₁ - q)) := by
    have hq_s₀ : 0 < q - s₀ := sub_pos.mpr hs₀q
    have hs₁_q : 0 < s₁ - q := sub_pos.mpr hqs₁
    positivity
  by_cases hu_top : ∫⁻ x, u x ^ q ∂μ = ⊤
  · rw [hu_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hconst_pos).ne']
    exact le_top
  -- Splitting u at any positive threshold λ
  let u0 (lam : ℝ) (x : X) : ℝ≥0∞ := if ENNReal.ofReal lam < u x then u x else 0
  let u1 (lam : ℝ) (x : X) : ℝ≥0∞ := if u x ≤ ENNReal.ofReal lam then u x else 0
  have hu0_meas (lam : ℝ) : Measurable (u0 lam) :=
    Measurable.ite (measurableSet_lt measurable_const hu) hu measurable_const
  have hu1_meas (lam : ℝ) : Measurable (u1 lam) :=
    Measurable.ite (measurableSet_le hu measurable_const) hu measurable_const
  have hu_eq (lam : ℝ) : u = u0 lam + u1 lam := by
    funext x; simp only [Pi.add_apply, u0, u1]
    by_cases h : ENNReal.ofReal lam < u x
    · simp [h, not_le_of_gt h]
    · simp [h, le_of_not_gt h]
  have hu0_fin (lam : ℝ) (hlam : 0 < lam) : ∫⁻ x, u0 lam x ^ s₀ ∂μ ≠ ⊤ := by
    have hle : ∫⁻ x, u0 lam x ^ s₀ ∂μ ≤ ENNReal.ofReal (lam ^ (s₀ - q)) * ∫⁻ x, u x ^ q ∂μ := by
      rw [← lintegral_const_mul _ (hu.pow_const q)]
      refine lintegral_mono fun x => ?_
      dsimp [u0]
      split_ifs with hx
      · have h1 : ENNReal.ofReal lam ^ (q - s₀) ≤ u x ^ (q - s₀) :=
          ENNReal.rpow_le_rpow hx.le (sub_nonneg.mpr hs₀q.le)
        have h2 : ENNReal.ofReal lam ^ (q - s₀) * u x ^ s₀ ≤ u x ^ q := by
          calc _ ≤ u x ^ (q - s₀) * u x ^ s₀ := mul_le_mul' h1 le_rfl
            _ = u x ^ q := by rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hs₀q.le) hs₀0.le, sub_add_cancel]
        have h3 : ENNReal.ofReal (lam ^ (s₀ - q)) * ENNReal.ofReal lam ^ (q - s₀) = 1 := by
          rw [ENNReal.ofReal_rpow_of_nonneg hlam.le (sub_nonneg.mpr hs₀q.le),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _),
            ← Real.rpow_add hlam, show s₀ - q + (q - s₀) = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
        calc u x ^ s₀ = 1 * u x ^ s₀ := (one_mul _).symm
          _ = ENNReal.ofReal (lam ^ (s₀ - q)) * (ENNReal.ofReal lam ^ (q - s₀) * u x ^ s₀) := by rw [← mul_assoc, h3]
          _ ≤ ENNReal.ofReal (lam ^ (s₀ - q)) * u x ^ q := mul_le_mul' le_rfl h2
      · simp [ENNReal.zero_rpow_of_pos hs₀0]
    exact (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hu_top))).ne
  have hu1_fin (lam : ℝ) (hlam : 0 < lam) : ∫⁻ x, u1 lam x ^ s₁ ∂μ ≠ ⊤ := by
    have hle : ∫⁻ x, u1 lam x ^ s₁ ∂μ ≤ ENNReal.ofReal (lam ^ (s₁ - q)) * ∫⁻ x, u x ^ q ∂μ := by
      rw [← lintegral_const_mul _ (hu.pow_const q)]
      refine lintegral_mono fun x => ?_
      dsimp [u1]
      split_ifs with hx
      · have hs1e : u x ^ s₁ = u x ^ (s₁ - q) * u x ^ q := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hqs₁.le) hq0.le, sub_add_cancel]
        rw [hs1e]
        calc u x ^ (s₁ - q) * u x ^ q
            ≤ ENNReal.ofReal lam ^ (s₁ - q) * u x ^ q :=
              mul_le_mul' (ENNReal.rpow_le_rpow hx (sub_nonneg.mpr hqs₁.le)) le_rfl
          _ = ENNReal.ofReal (lam ^ (s₁ - q)) * u x ^ q := by
              rw [ENNReal.ofReal_rpow_of_nonneg hlam.le (sub_nonneg.mpr hqs₁.le)]
      · simp [ENNReal.zero_rpow_of_pos hs₁0]
    exact (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hu_top))).ne
  -- Define discrete measure ν on ℤ with weight 2^(-m * l)
  let ν : Measure ℤ := Measure.sum fun l : ℤ =>
    ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ) * (l : ℝ))) • Measure.dirac l
  have hν_lintegral (F : ℤ → ℝ≥0∞) :
      ∫⁻ l, F l ∂ν = ∑' l : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ) * (l : ℝ))) * F l := by
    simp [ν, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac]
  have hν_apply (S : Set ℤ) :
      ν S = ∑' l : ℤ, @ite _ (l ∈ S) (Classical.propDecidable _)
        (ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ) * (l : ℝ)))) 0 := by
    rw [Measure.sum_apply _ (MeasurableSet.of_discrete)]
    refine tsum_congr fun l => ?_
    by_cases h : l ∈ S <;> simp [h, Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  -- Define S v l = 2^(m * l / r) * T l v
  let S (v : X → ℝ≥0∞) (l : ℤ) : ℝ≥0∞ :=
    ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * (l : ℝ) / r)) * T l v
  -- Finite values of S u l
  have hSu_fin (l : ℤ) : S u l ≠ ⊤ := by
    have hTle : T l u ≤ T l (u0 1) + T l (u1 1) := by
      rw [hu_eq 1]; exact hsub l (u0 1) (u1 1) (hu0_meas 1) (hu1_meas 1)
    have h0 : T l (u0 1) ≠ ⊤ :=
      ((hbd0 l (u0 1) (hu0_meas 1)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) (hu0_fin 1 zero_lt_one)))).ne
    have h1 : T l (u1 1) ≠ ⊤ :=
      ((hbd1 l (u1 1) (hu1_meas 1)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) (hu1_fin 1 zero_lt_one)))).ne
    have hTu : T l u ≠ ⊤ := (lt_of_le_of_lt hTle (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr h0, lt_top_iff_ne_top.mpr h1⟩)).ne
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hTu
  -- Weak-type tail bound for any s > 0
  have hweak (s C : ℝ) (hs : 0 < s) (hC : 0 < C) (v : X → ℝ≥0∞)
      (hbd : ∀ l : ℤ, S v l ≤ ENNReal.ofReal (C * (2 : ℝ) ^ ((m : ℝ) * (l : ℝ) / s)) *
        (∫⁻ x, v x ^ s ∂μ) ^ (1 / s))
      (hv_fin : ∫⁻ x, v x ^ s ∂μ ≠ ⊤) (lam : ℝ) (hlam : 0 < lam) :
      ν {l : ℤ | ENNReal.ofReal lam < S v l} ≤
        ENNReal.ofReal (C ^ s / (1 - (2 : ℝ) ^ (-(m : ℝ))) * lam ^ (-s)) * ∫⁻ x, v x ^ s ∂μ := by
    set I := ∫⁻ x, v x ^ s ∂μ
    by_cases hI0 : I = 0
    · have hempty : {l : ℤ | ENNReal.ofReal lam < S v l} = ∅ := by
        ext l; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
        refine (hbd l).trans ?_
        rw [hI0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hs), mul_zero]
        exact zero_le
      rw [hempty, measure_empty]
      exact zero_le
    set A : ℝ := (lam / (C * I.toReal ^ (1 / s))) ^ s
    have hI_pos : 0 < I.toReal := ENNReal.toReal_pos hI0 hv_fin
    have hA_pos : 0 < A := Real.rpow_pos_of_pos (div_pos hlam (mul_pos hC (Real.rpow_pos_of_pos hI_pos _))) s
    have hsub_set : {l : ℤ | ENNReal.ofReal lam < S v l} ⊆
        {l : ℤ | A < (2 : ℝ) ^ ((m : ℝ) * (l : ℝ))} := by
      intro l hl
      have h1 : ENNReal.ofReal lam <
          ENNReal.ofReal (C * (2 : ℝ) ^ ((m : ℝ) * (l : ℝ) / s) * I.toReal ^ (1 / s)) := by
        refine lt_of_lt_of_le hl ((hbd l).trans_eq ?_)
        conv_lhs => rw [← ENNReal.ofReal_toReal hv_fin]
        rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
      have h2 : lam < C * (2 : ℝ) ^ ((m : ℝ) * (l : ℝ) / s) * I.toReal ^ (1 / s) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp h1
      have h3 : lam / (C * I.toReal ^ (1 / s)) < (2 : ℝ) ^ ((m : ℝ) * (l : ℝ) / s) := by
        rw [div_lt_iff₀ (mul_pos hC (Real.rpow_pos_of_pos hI_pos _))]
        linarith
      have h4 := Real.rpow_lt_rpow (by positivity) h3 hs
      rwa [← Real.rpow_mul zero_le_two, div_mul_cancel₀ _ hs.ne'] at h4
    -- Geometric sum bound over {l : ℤ | A < 2^(m * l)}
    let l₀ : ℤ := ⌊Real.log A / ((m : ℝ) * Real.log 2)⌋ + 1
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hden : 0 < (m : ℝ) * Real.log 2 := mul_pos hm0 hlog2
    have hge_l₀ : ∀ l : ℤ, A < (2 : ℝ) ^ ((m : ℝ) * (l : ℝ)) → l₀ ≤ l := by
      intro l hl
      have hlog : Real.log A < (m : ℝ) * (l : ℝ) * Real.log 2 := by
        have := Real.log_lt_log hA_pos hl
        rw [Real.log_rpow zero_lt_two] at this
        linarith
      have hdiv : Real.log A / ((m : ℝ) * Real.log 2) < (l : ℝ) := by
        rw [div_lt_iff₀ hden]; linarith
      have : ⌊Real.log A / ((m : ℝ) * Real.log 2)⌋ < l := Int.floor_lt.mpr hdiv
      exact Int.add_one_le_iff.mpr this
    have hA_lt_l₀ : A < (2 : ℝ) ^ ((m : ℝ) * (l₀ : ℝ)) := by
      have hlt : Real.log A / ((m : ℝ) * Real.log 2) < (l₀ : ℝ) := by
        dsimp [l₀]; push_cast; exact Int.lt_floor_add_one _
      have hmul : Real.log A < (m : ℝ) * (l₀ : ℝ) * Real.log 2 := by
        have := (div_lt_iff₀ hden).mp hlt; linarith
      rw [Real.rpow_def_of_pos zero_lt_two, ← Real.exp_log hA_pos]
      exact Real.exp_lt_exp.mpr (by linarith)
    have hgeom : ν {l : ℤ | l₀ ≤ l} =
        ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ) * (l₀ : ℝ)) / (1 - (2 : ℝ) ^ (-(m : ℝ)))) := by
      rw [hν_apply]
      have hcongr : (∑' l : ℤ, @ite _ (l ∈ {l : ℤ | l₀ ≤ l}) (Classical.propDecidable _)
            (ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ) * (l : ℝ)))) 0) =
            ∑' l : ℤ, if l₀ ≤ l then ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ) * (l : ℝ))) else 0 :=
          tsum_congr fun l => by by_cases h : l₀ ≤ l <;> simp [h]
      rw [hcongr]
      refine (tsum_int_ge (fun l : ℤ => ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ) * (l : ℝ)))) l₀).trans ?_
      have hterm : ∀ n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ) * (((n : ℤ) + l₀ : ℤ) : ℝ))) =
          ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ) * (l₀ : ℝ))) * ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ))) ^ n := by
        intro n
        rw [← ENNReal.ofReal_pow (Real.rpow_nonneg zero_le_two _),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
          ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
        congr 2; push_cast; ring
      rw [tsum_congr hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (Real.rpow_nonneg zero_le_two _),
        ← ENNReal.ofReal_inv_of_pos h1m_pos, ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
        div_eq_mul_inv]
    calc ν {l : ℤ | ENNReal.ofReal lam < S v l}
        ≤ ν {l : ℤ | l₀ ≤ l} := measure_mono fun l hl => hge_l₀ l (hsub_set hl)
      _ = ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ) * (l₀ : ℝ)) / (1 - (2 : ℝ) ^ (-(m : ℝ)))) := hgeom
      _ ≤ ENNReal.ofReal (A⁻¹ / (1 - (2 : ℝ) ^ (-(m : ℝ)))) := by
          refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ h1m_pos.le)
          rw [show -(m : ℝ) * (l₀ : ℝ) = -((m : ℝ) * (l₀ : ℝ)) by ring, Real.rpow_neg zero_le_two]
          exact inv_anti₀ hA_pos hA_lt_l₀.le
      _ = ENNReal.ofReal (C ^ s / (1 - (2 : ℝ) ^ (-(m : ℝ))) * lam ^ (-s)) * I := by
          rw [← ENNReal.ofReal_toReal hv_fin, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          dsimp [A]
          rw [Real.div_rpow hlam.le (by positivity), inv_div,
            Real.mul_rpow hC.le (Real.rpow_nonneg hI_pos.le _),
            ← Real.rpow_mul hI_pos.le, one_div_mul_cancel hs.ne', Real.rpow_one,
            Real.rpow_neg hlam.le]
          ring
  -- Express LHS as layer-cake integral of S u on ν
  have hLHS : ∑' l : ℤ, (ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ) * δ * (l : ℝ))) * T l u) ^ q =
      ∫⁻ l, (S u l) ^ q ∂ν := by
    rw [hν_lintegral]
    refine tsum_congr fun l => ?_
    dsimp [S]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
      ← mul_assoc]
    congr 1
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg zero_le_two _) hq0.le,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg zero_le_two _) hq0.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
    congr 2
    dsimp [δ]
    field_simp [hq0.ne', hr0.ne']
    ring
  rw [hLHS, lintegral_rpow_eq_layercake ν hq0 Measurable.of_discrete (Filter.Eventually.of_forall hSu_fin)]
  -- Change of variable t = 2 * lam
  have hcov : ∫⁻ t in Ioi (0 : ℝ), ν {l | ENNReal.ofReal t < S u l} * ENNReal.ofReal (q * t ^ (q - 1)) =
      ENNReal.ofReal (q * (2 : ℝ) ^ q) *
        ∫⁻ lam in Ioi (0 : ℝ), ν {l | ENNReal.ofReal (2 * lam) < S u l} * ENNReal.ofReal (lam ^ (q - 1)) := by
    have hmp : ∫⁻ t in Ioi (0 : ℝ),
        ν {l | ENNReal.ofReal t < S u l} * ENNReal.ofReal (q * t ^ (q - 1)) =
        ENNReal.ofReal 2 * ∫⁻ lam in Ioi (0 : ℝ),
          ν {l | ENNReal.ofReal (2 * lam) < S u l} * ENNReal.ofReal (q * (2 * lam) ^ (q - 1)) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      let g_ind : ℝ → ℝ≥0∞ := (Ioi (0 : ℝ)).indicator
        (fun t => ν {l | ENNReal.ofReal t < S u l} * ENNReal.ofReal (q * t ^ (q - 1)))
      have hg_meas : Measurable g_ind := by
        refine Measurable.indicator ?_ measurableSet_Ioi
        have hA : Antitone (fun t : ℝ => ν {l | ENNReal.ofReal t < S u l}) :=
          fun t₁ t₂ hle => measure_mono fun l hl =>
            lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hle) hl
        have hB : Measurable (fun t : ℝ => ENNReal.ofReal (q * t ^ (q - 1))) := by fun_prop
        exact hA.measurable.mul hB
      have hmap : Measure.map (fun lam : ℝ => (2 : ℝ) • lam) (volume : Measure ℝ) =
          ENNReal.ofReal |(2 : ℝ)⁻¹| • (volume : Measure ℝ) := by
        have h := Measure.map_addHaar_smul (volume : Measure ℝ) (by norm_num : (2 : ℝ) ≠ 0)
        simpa using h
      have hlin := lintegral_map (μ := (volume : Measure ℝ)) hg_meas
        (show Measurable (fun lam : ℝ => (2 : ℝ) • lam) from measurable_const_smul 2)
      rw [hmap, lintegral_smul_measure] at hlin
      simp only [smul_eq_mul] at hlin
      have h1 : (∫⁻ lam, g_ind (2 * lam)) =
          ∫⁻ lam, (Ioi (0 : ℝ)).indicator
            (fun lam => ν {l | ENNReal.ofReal (2 * lam) < S u l} * ENNReal.ofReal (q * (2 * lam) ^ (q - 1))) lam := by
        refine lintegral_congr fun lam => ?_
        dsimp [g_ind]
        by_cases h : 0 < lam
        · have h2 : 0 < 2 * lam := by linarith
          simp [Set.indicator_of_mem (mem_Ioi.mpr h), Set.indicator_of_mem (mem_Ioi.mpr h2)]
        · have h2 : ¬ 0 < 2 * lam := by linarith
          simp [Set.indicator_of_notMem (show lam ∉ Ioi (0 : ℝ) from h),
            Set.indicator_of_notMem (show 2 * lam ∉ Ioi (0 : ℝ) from h2)]
      rw [← h1, ← hlin, ← mul_assoc]
      have h2inv : ENNReal.ofReal 2 * ENNReal.ofReal |(2 : ℝ)⁻¹| = 1 := by
        rw [abs_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num), mul_inv_cancel₀ (by norm_num), ENNReal.ofReal_one]
      rw [h2inv, one_mul]
    rw [hmp, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun lam hlam => ?_
    have hlam0 : 0 < lam := hlam
    rw [Real.mul_rpow zero_le_two hlam0.le]
    have hpow : q * (2 : ℝ) ^ q = 2 * (q * (2 : ℝ) ^ (q - 1)) := by
      conv_lhs => rw [show q = 1 + (q - 1) by ring, Real.rpow_add zero_lt_two, Real.rpow_one]
      ring
    rw [show q * ((2 : ℝ) ^ (q - 1) * lam ^ (q - 1)) = (q * (2 : ℝ) ^ (q - 1)) * lam ^ (q - 1) by ring,
      ENNReal.ofReal_mul (p := q * (2 : ℝ) ^ (q - 1)) (by positivity), hpow,
      ENNReal.ofReal_mul (p := 2) (q := q * (2 : ℝ) ^ (q - 1)) zero_le_two]
    ring
  rw [hcov]
  -- Split ν {S u > 2*lam} ≤ ν {S (u0 lam) > lam} + ν {S (u1 lam) > lam}
  have hS_bd0 (lam : ℝ) (l : ℤ) :
      S (u0 lam) l ≤ ENNReal.ofReal (C₀ * (2 : ℝ) ^ ((m : ℝ) * (l : ℝ) / s₀)) *
        (∫⁻ x, u0 lam x ^ s₀ ∂μ) ^ (1 / s₀) := by
    dsimp [S]
    refine (mul_le_mul' le_rfl (hbd0 l (u0 lam) (hu0_meas lam))).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]
    congr 2
    rw [show (2 : ℝ) ^ ((m : ℝ) * (l : ℝ) / r) * (C₀ * (2 : ℝ) ^ ((m : ℝ) * (l : ℝ) * (1 / s₀ - 1 / r))) =
        C₀ * ((2 : ℝ) ^ ((m : ℝ) * (l : ℝ) / r) * (2 : ℝ) ^ ((m : ℝ) * (l : ℝ) * (1 / s₀ - 1 / r))) by ring,
      ← Real.rpow_add zero_lt_two]
    congr 2; ring
  have hS_bd1 (lam : ℝ) (l : ℤ) :
      S (u1 lam) l ≤ ENNReal.ofReal (C₁ * (2 : ℝ) ^ ((m : ℝ) * (l : ℝ) / s₁)) *
        (∫⁻ x, u1 lam x ^ s₁ ∂μ) ^ (1 / s₁) := by
    dsimp [S]
    refine (mul_le_mul' le_rfl (hbd1 l (u1 lam) (hu1_meas lam))).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]
    congr 2
    rw [show (2 : ℝ) ^ ((m : ℝ) * (l : ℝ) / r) * (C₁ * (2 : ℝ) ^ ((m : ℝ) * (l : ℝ) * (1 / s₁ - 1 / r))) =
        C₁ * ((2 : ℝ) ^ ((m : ℝ) * (l : ℝ) / r) * (2 : ℝ) ^ ((m : ℝ) * (l : ℝ) * (1 / s₁ - 1 / r))) by ring,
      ← Real.rpow_add zero_lt_two]
    congr 2; ring
  have hsplit_meas (lam : ℝ) (hlam : 0 < lam) :
      ν {l | ENNReal.ofReal (2 * lam) < S u l} ≤
        ENNReal.ofReal (C₀ ^ s₀ / (1 - (2 : ℝ) ^ (-(m : ℝ))) * lam ^ (-s₀)) * ∫⁻ x, u0 lam x ^ s₀ ∂μ +
        ENNReal.ofReal (C₁ ^ s₁ / (1 - (2 : ℝ) ^ (-(m : ℝ))) * lam ^ (-s₁)) * ∫⁻ x, u1 lam x ^ s₁ ∂μ := by
    have hsub_union : {l | ENNReal.ofReal (2 * lam) < S u l} ⊆
        {l | ENNReal.ofReal lam < S (u0 lam) l} ∪ {l | ENNReal.ofReal lam < S (u1 lam) l} := by
      intro l hl
      by_contra hnot
      simp only [mem_union, mem_setOf_eq, not_or, not_lt] at hnot
      have hSsub : S u l ≤ S (u0 lam) l + S (u1 lam) l := by
        dsimp [S]; rw [← mul_add]; gcongr
        rw [hu_eq lam]; exact hsub l (u0 lam) (u1 lam) (hu0_meas lam) (hu1_meas lam)
      have hle : S u l ≤ ENNReal.ofReal (2 * lam) := by
        calc S u l ≤ S (u0 lam) l + S (u1 lam) l := hSsub
          _ ≤ ENNReal.ofReal lam + ENNReal.ofReal lam := add_le_add hnot.1 hnot.2
          _ = ENNReal.ofReal (2 * lam) := by rw [← ENNReal.ofReal_add hlam.le hlam.le, two_mul]
      exact not_lt_of_ge hle hl
    exact (measure_mono hsub_union).trans ((measure_union_le _ _).trans
      (add_le_add (hweak s₀ C₀ hs₀0 hC₀ (u0 lam) (hS_bd0 lam) (hu0_fin lam hlam) lam hlam)
        (hweak s₁ C₁ hs₁0 hC₁ (u1 lam) (hS_bd1 lam) (hu1_fin lam hlam) lam hlam)))
  -- Bound the integral over lam > 0 by Tonelli
  have htail_bound :
      ∫⁻ lam in Ioi (0 : ℝ), ν {l | ENNReal.ofReal (2 * lam) < S u l} * ENNReal.ofReal (lam ^ (q - 1)) ≤
        ENNReal.ofReal (1 / (1 - (2 : ℝ) ^ (-(m : ℝ))) * (C₀ ^ s₀ / (q - s₀) + C₁ ^ s₁ / (s₁ - q))) *
          ∫⁻ x, u x ^ q ∂μ := by
    have hstep1 :
        ∫⁻ lam in Ioi (0 : ℝ), ν {l | ENNReal.ofReal (2 * lam) < S u l} * ENNReal.ofReal (lam ^ (q - 1)) ≤
          (∫⁻ lam in Ioi (0 : ℝ),
            ENNReal.ofReal (C₀ ^ s₀ / (1 - (2 : ℝ) ^ (-(m : ℝ)))) *
              (∫⁻ x, (if ENNReal.ofReal lam < u x then u x ^ s₀ * ENNReal.ofReal (lam ^ (q - s₀ - 1)) else 0) ∂μ)) +
          (∫⁻ lam in Ioi (0 : ℝ),
            ENNReal.ofReal (C₁ ^ s₁ / (1 - (2 : ℝ) ^ (-(m : ℝ)))) *
              (∫⁻ x, (if u x ≤ ENNReal.ofReal lam then u x ^ s₁ * ENNReal.ofReal (lam ^ (q - s₁ - 1)) else 0) ∂μ)) := by
      have hm0 : Measurable (fun lam : ℝ =>
          ENNReal.ofReal (C₀ ^ s₀ / (1 - (2 : ℝ) ^ (-(m : ℝ)))) *
            ∫⁻ x, (if ENNReal.ofReal lam < u x then u x ^ s₀ * ENNReal.ofReal (lam ^ (q - s₀ - 1)) else 0) ∂μ) := by
        refine measurable_const.mul ?_
        have hjoint : Measurable (Function.uncurry fun (lam : ℝ) (x : X) =>
            if ENNReal.ofReal lam < u x then u x ^ s₀ * ENNReal.ofReal (lam ^ (q - s₀ - 1)) else 0) :=
          Measurable.ite (measurableSet_lt (ENNReal.continuous_ofReal.measurable.comp measurable_fst) (hu.comp measurable_snd))
            (((hu.comp measurable_snd).pow_const s₀).mul (ENNReal.continuous_ofReal.measurable.comp (measurable_fst.pow_const _)))
            measurable_const
        exact hjoint.lintegral_prod_right'
      rw [← lintegral_add_left hm0]
      refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun lam hlam => ?_)
      have hlam0 : 0 < lam := hlam
      refine (mul_le_mul' (hsplit_meas lam hlam0) le_rfl).trans_eq ?_
      rw [add_mul]
      congr 1
      · have hc : 0 ≤ C₀ ^ s₀ / (1 - (2 : ℝ) ^ (-(m : ℝ))) := div_nonneg (by positivity) h1m_pos.le
        have hr4 : ∀ a b c e : ℝ≥0∞, a * b * c * e = a * (c * (b * e)) := fun a b c e => by ring
        rw [ENNReal.ofReal_mul hc, hr4, ← ENNReal.ofReal_mul (Real.rpow_nonneg hlam0.le _),
          ← Real.rpow_add hlam0, show -s₀ + (q - 1) = q - s₀ - 1 by ring,
          ← lintegral_mul_const _ ((hu0_meas lam).pow_const s₀)]
        congr 1
        refine lintegral_congr fun x => ?_
        dsimp [u0]
        split_ifs with hx
        · rfl
        · simp [ENNReal.zero_rpow_of_pos hs₀0]
      · have hc : 0 ≤ C₁ ^ s₁ / (1 - (2 : ℝ) ^ (-(m : ℝ))) := div_nonneg (by positivity) h1m_pos.le
        have hr4 : ∀ a b c e : ℝ≥0∞, a * b * c * e = a * (c * (b * e)) := fun a b c e => by ring
        rw [ENNReal.ofReal_mul hc, hr4, ← ENNReal.ofReal_mul (Real.rpow_nonneg hlam0.le _),
          ← Real.rpow_add hlam0, show -s₁ + (q - 1) = q - s₁ - 1 by ring,
          ← lintegral_mul_const _ ((hu1_meas lam).pow_const s₁)]
        congr 1
        refine lintegral_congr fun x => ?_
        dsimp [u1]
        split_ifs with hx
        · rfl
        · simp [ENNReal.zero_rpow_of_pos hs₁0]
    -- Evaluate each Tonelli integral!
    have hfin_ae : ∀ᵐ x ∂μ, u x ≠ ⊤ := by
      have : ∀ᵐ x ∂μ, u x ^ q ≠ ⊤ := ae_lt_top (hu.pow_const q) hu_top |>.mono fun x hx => hx.ne
      filter_upwards [this] with x hx htop
      rw [htop, ENNReal.top_rpow_of_pos hq0] at hx
      exact hx rfl
    have hterm0 :
        ∫⁻ lam in Ioi (0 : ℝ),
          ENNReal.ofReal (C₀ ^ s₀ / (1 - (2 : ℝ) ^ (-(m : ℝ)))) *
            (∫⁻ x, (if ENNReal.ofReal lam < u x then u x ^ s₀ * ENNReal.ofReal (lam ^ (q - s₀ - 1)) else 0) ∂μ) =
        ENNReal.ofReal (C₀ ^ s₀ / (1 - (2 : ℝ) ^ (-(m : ℝ))) / (q - s₀)) * ∫⁻ x, u x ^ q ∂μ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hjoint : Measurable (Function.uncurry fun (lam : ℝ) (x : X) =>
          if ENNReal.ofReal lam < u x then u x ^ s₀ * ENNReal.ofReal (lam ^ (q - s₀ - 1)) else 0) :=
        Measurable.ite (measurableSet_lt (ENNReal.continuous_ofReal.measurable.comp measurable_fst) (hu.comp measurable_snd))
          (((hu.comp measurable_snd).pow_const s₀).mul (ENNReal.continuous_ofReal.measurable.comp (measurable_fst.pow_const _)))
          measurable_const
      rw [lintegral_lintegral_swap hjoint.aemeasurable]
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr_ae ?_
      filter_upwards [hfin_ae] with x hx
      set y := (u x).toReal
      have hy0 : 0 ≤ y := ENNReal.toReal_nonneg
      have hinner :
          ∫⁻ lam in Ioi (0 : ℝ), (if ENNReal.ofReal lam < u x then u x ^ s₀ * ENNReal.ofReal (lam ^ (q - s₀ - 1)) else 0) =
            ENNReal.ofReal (1 / (q - s₀)) * u x ^ q := by
        have hset : ∫⁻ lam in Ioi (0 : ℝ),
            (if ENNReal.ofReal lam < u x then u x ^ s₀ * ENNReal.ofReal (lam ^ (q - s₀ - 1)) else 0) =
            u x ^ s₀ * ∫⁻ lam in Ioo (0 : ℝ) y, ENNReal.ofReal (lam ^ (q - s₀ - 1)) := by
          rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_indicator measurableSet_Ioi,
            ← lintegral_indicator measurableSet_Ioo]
          refine lintegral_congr fun lam => ?_
          by_cases h1 : 0 < lam
          · by_cases h2 : lam < y
            · have hlt : ENNReal.ofReal lam < u x := (ENNReal.ofReal_lt_iff_lt_toReal h1.le hx).mpr h2
              simp [Set.indicator_of_mem (mem_Ioi.mpr h1), Set.indicator_of_mem (show lam ∈ Ioo 0 y from ⟨h1, h2⟩), hlt]
            · have hge : ¬ ENNReal.ofReal lam < u x := by
                rw [ENNReal.ofReal_lt_iff_lt_toReal h1.le hx]; exact h2
              simp [Set.indicator_of_mem (mem_Ioi.mpr h1),
                Set.indicator_of_notMem (show lam ∉ Ioo 0 y from fun h => h2 h.2), hge]
          · simp [Set.indicator_of_notMem (show lam ∉ Ioi (0 : ℝ) from h1),
              Set.indicator_of_notMem (show lam ∉ Ioo 0 y from fun h => h1 h.1)]
        rw [hset]
        have hint : IntervalIntegrable (fun lam : ℝ => lam ^ (q - s₀ - 1)) volume 0 y :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        have hnn : ∀ᵐ lam ∂volume.restrict (Ioc 0 y), 0 ≤ lam ^ (q - s₀ - 1) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with lam hlam
          exact Real.rpow_nonneg hlam.1.le _
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
          ← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy0).mp hint) hnn,
          ← intervalIntegral.integral_of_le hy0, integral_rpow (Or.inl (by linarith))]
        have hsub_pos : 0 < q - s₀ := sub_pos.mpr hs₀q
        simp only [show q - s₀ - 1 + 1 = q - s₀ by ring, Real.zero_rpow hsub_pos.ne', sub_zero]
        rw [div_eq_mul_inv, ← one_div, mul_comm, ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg hy0 hsub_pos.le, ENNReal.ofReal_toReal hx]
        rw [mul_assoc, mul_left_comm, ← ENNReal.rpow_add_of_nonneg _ _ hsub_pos.le hs₀0.le, sub_add_cancel]
      rw [hinner, ← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg (by positivity) h1m_pos.le), mul_one_div]
    have hterm1 :
        ∫⁻ lam in Ioi (0 : ℝ),
          ENNReal.ofReal (C₁ ^ s₁ / (1 - (2 : ℝ) ^ (-(m : ℝ)))) *
            (∫⁻ x, (if u x ≤ ENNReal.ofReal lam then u x ^ s₁ * ENNReal.ofReal (lam ^ (q - s₁ - 1)) else 0) ∂μ) =
        ENNReal.ofReal (C₁ ^ s₁ / (1 - (2 : ℝ) ^ (-(m : ℝ))) / (s₁ - q)) * ∫⁻ x, u x ^ q ∂μ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hjoint : Measurable (Function.uncurry fun (lam : ℝ) (x : X) =>
          if u x ≤ ENNReal.ofReal lam then u x ^ s₁ * ENNReal.ofReal (lam ^ (q - s₁ - 1)) else 0) :=
        Measurable.ite (measurableSet_le (hu.comp measurable_snd) (ENNReal.continuous_ofReal.measurable.comp measurable_fst))
          (((hu.comp measurable_snd).pow_const s₁).mul (ENNReal.continuous_ofReal.measurable.comp (measurable_fst.pow_const _)))
          measurable_const
      rw [lintegral_lintegral_swap hjoint.aemeasurable]
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr_ae ?_
      filter_upwards [hfin_ae] with x hx
      by_cases hux0 : u x = 0
      · simp [hux0, ENNReal.zero_rpow_of_pos hs₁0, ENNReal.zero_rpow_of_pos hq0]
      set y := (u x).toReal
      have hy_pos : 0 < y := ENNReal.toReal_pos hux0 hx
      have hsub_pos : 0 < s₁ - q := sub_pos.mpr hqs₁
      have hinner :
          ∫⁻ lam in Ioi (0 : ℝ), (if u x ≤ ENNReal.ofReal lam then u x ^ s₁ * ENNReal.ofReal (lam ^ (q - s₁ - 1)) else 0) =
            ENNReal.ofReal (1 / (s₁ - q)) * u x ^ q := by
        have hset : ∫⁻ lam in Ioi (0 : ℝ),
            (if u x ≤ ENNReal.ofReal lam then u x ^ s₁ * ENNReal.ofReal (lam ^ (q - s₁ - 1)) else 0) =
            u x ^ s₁ * ∫⁻ lam in Ioi y, ENNReal.ofReal (lam ^ (q - s₁ - 1)) := by
          rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_indicator measurableSet_Ioi,
            ← lintegral_indicator measurableSet_Ioi]
          have hae_eq : ∀ᵐ lam : ℝ,
              (Ioi (0 : ℝ)).indicator (fun lam => if u x ≤ ENNReal.ofReal lam then u x ^ s₁ * ENNReal.ofReal (lam ^ (q - s₁ - 1)) else 0) lam =
              (Ioi y).indicator (fun lam => u x ^ s₁ * ENNReal.ofReal (lam ^ (q - s₁ - 1))) lam := by
            have hne : ∀ᵐ lam : ℝ, lam ≠ y := by
              rw [ae_iff]; simp
            filter_upwards [hne] with lam hlam_ne
            by_cases h1 : 0 < lam
            · by_cases h2 : y < lam
              · have hle : u x ≤ ENNReal.ofReal lam := (ENNReal.le_ofReal_iff_toReal_le hx h1.le).mpr h2.le
                simp [Set.indicator_of_mem (mem_Ioi.mpr h1), Set.indicator_of_mem (mem_Ioi.mpr h2), hle]
              · have hlt : lam < y := lt_of_le_of_ne (le_of_not_gt h2) hlam_ne
                have hnle : ¬ u x ≤ ENNReal.ofReal lam := by
                  rw [ENNReal.le_ofReal_iff_toReal_le hx h1.le]; linarith
                simp [Set.indicator_of_mem (mem_Ioi.mpr h1), Set.indicator_of_notMem (show lam ∉ Ioi y from h2), hnle]
            · have h2 : ¬ y < lam := by linarith
              simp [Set.indicator_of_notMem (show lam ∉ Ioi (0 : ℝ) from h1),
                Set.indicator_of_notMem (show lam ∉ Ioi y from h2)]
          exact lintegral_congr_ae hae_eq
        rw [hset]
        have hint : IntegrableOn (fun lam : ℝ => lam ^ (q - s₁ - 1)) (Ioi y) volume :=
          integrableOn_Ioi_rpow_of_lt (by linarith) hy_pos
        have hnn : ∀ᵐ lam ∂volume.restrict (Ioi y), 0 ≤ lam ^ (q - s₁ - 1) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
          exact Real.rpow_nonneg (lt_trans hy_pos hlam).le _
        rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
          integral_Ioi_rpow_of_lt (by linarith) hy_pos]
        have hval : -y ^ (q - s₁ - 1 + 1) / (q - s₁ - 1 + 1) = (1 / (s₁ - q)) * y ^ (q - s₁) := by
          have : q - s₁ - 1 + 1 = -(s₁ - q) := by ring
          rw [this, show q - s₁ = -(s₁ - q) by ring]
          field_simp [hsub_pos.ne']
        rw [hval, ENNReal.ofReal_mul (by positivity)]
        rw [← ENNReal.ofReal_toReal hx, ENNReal.ofReal_rpow_of_nonneg hy_pos.le hs₁0.le,
          ENNReal.ofReal_rpow_of_nonneg hy_pos.le hq0.le,
          mul_left_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hy_pos.le _),
          ← Real.rpow_add hy_pos, add_sub_cancel]
      rw [hinner, ← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg (by positivity) h1m_pos.le), mul_one_div]
    refine hstep1.trans_eq ?_
    rw [hterm0, hterm1, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 2; ring
  refine (mul_le_mul' le_rfl htail_bound).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2; ring

/-- Infinite-half-line sequence Young inequality for a geometric weight `2^(-δ * m)` on `m ≥ -C`. -/
theorem halfline_geom_young {ι : Type*} (D : ℤ → ι → ℝ≥0∞)
    {q δ : ℝ} (hq : 1 ≤ q) (hδ : 0 < δ) (C₀ : ℤ) (shift : ι → ℤ) :
    let W : ℝ := (2 : ℝ) ^ (δ * (C₀ : ℝ)) / (1 - (2 : ℝ) ^ (-δ))
    ∑' n : ℤ, ∑' j : ι,
      (∑' m : ℤ, if -C₀ ≤ m then
        ENNReal.ofReal ((2 : ℝ) ^ (-δ * (m : ℝ))) * D (n - m + shift j) j else 0) ^ q ≤
      ENNReal.ofReal (W ^ q) * ∑' j : ι, ∑' i : ℤ, D i j ^ q := by
  intro W
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have h2d_lt1 : (2 : ℝ) ^ (-δ) < 1 := by
    rw [Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hδ)
  have h1d_pos : 0 < 1 - (2 : ℝ) ^ (-δ) := sub_pos.mpr h2d_lt1
  have hW_pos : 0 < W := div_pos (Real.rpow_pos_of_pos zero_lt_two _) h1d_pos
  -- Compute ∑'_{m ≥ -C₀} 2^(-δ * m) = W
  have hW_sum : (∑' m : ℤ, if -C₀ ≤ m then ENNReal.ofReal ((2 : ℝ) ^ (-δ * (m : ℝ))) else 0) =
      ENNReal.ofReal W := by
    refine (tsum_int_ge (fun m : ℤ => ENNReal.ofReal ((2 : ℝ) ^ (-δ * (m : ℝ)))) (-C₀)).trans ?_
    have hterm : ∀ n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-δ * (((n : ℤ) + -C₀ : ℤ) : ℝ))) =
        ENNReal.ofReal ((2 : ℝ) ^ (δ * (C₀ : ℝ))) * ENNReal.ofReal ((2 : ℝ) ^ (-δ)) ^ n := by
      intro n
      rw [← ENNReal.ofReal_pow (Real.rpow_nonneg zero_le_two _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
        ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
      congr 2; push_cast; ring
    rw [tsum_congr hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (Real.rpow_nonneg zero_le_two _),
      ← ENNReal.ofReal_inv_of_pos h1d_pos, ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
      ← div_eq_mul_inv]
  -- Pointwise Jensen on the discrete probability measure w_m / W
  let w : ℤ → ℝ≥0∞ := fun m => if -C₀ ≤ m then ENNReal.ofReal ((2 : ℝ) ^ (-δ * (m : ℝ))) else 0
  have hpoint (n : ℤ) (j : ι) :
      (∑' m : ℤ, w m * D (n - m + shift j) j) ^ q ≤
        ENNReal.ofReal (W ^ (q - 1)) * ∑' m : ℤ, w m * D (n - m + shift j) j ^ q := by
    rcases eq_or_lt_of_le hq with rfl | hq1
    · simp only [sub_self, Real.rpow_zero, ENNReal.ofReal_one, one_mul, ENNReal.rpow_one, le_refl]
    -- Holder on counting measure with weight w
    let μw : Measure ℤ := Measure.sum fun m : ℤ => w m • Measure.dirac m
    have hμw_lint (F : ℤ → ℝ≥0∞) : ∫⁻ m, F m ∂μw = ∑' m : ℤ, w m * F m := by
      simp [μw, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac]
    have hconj : (q / (q - 1)).HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      refine ⟨(one_lt_div (sub_pos.mpr hq1)).mpr (by linarith), ?_⟩
      field_simp [hq0.ne', (sub_pos.mpr hq1).ne']; ring
    have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq μw hconj
      (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
      Measurable.of_discrete.aemeasurable (g := fun m : ℤ => D (n - m + shift j) j)
    simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, hμw_lint, mul_one] at hh
    have hpow := ENNReal.rpow_le_rpow hh hq0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq0.ne', ENNReal.rpow_one, hW_sum] at hpow
    refine hpow.trans_eq ?_
    congr 1
    rw [← ENNReal.ofReal_rpow_of_nonneg hW_pos.le (by positivity)]
    congr 2
    field_simp [hq0.ne', (sub_pos.mpr hq1).ne']
  -- Combine and swap sums
  calc ∑' n : ℤ, ∑' j : ι,
        (∑' m : ℤ, if -C₀ ≤ m then ENNReal.ofReal ((2 : ℝ) ^ (-δ * (m : ℝ))) * D (n - m + shift j) j else 0) ^ q
      = ∑' n : ℤ, ∑' j : ι, (∑' m : ℤ, w m * D (n - m + shift j) j) ^ q := by
        refine tsum_congr fun n => tsum_congr fun j => ?_
        congr 1; refine tsum_congr fun m => ?_
        dsimp [w]; split_ifs <;> simp
    _ ≤ ∑' n : ℤ, ∑' j : ι, (ENNReal.ofReal (W ^ (q - 1)) * ∑' m : ℤ, w m * D (n - m + shift j) j ^ q) :=
        ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun j => hpoint n j
    _ = ENNReal.ofReal (W ^ (q - 1)) * ∑' j : ι, ∑' m : ℤ, w m * ∑' n : ℤ, D (n - m + shift j) j ^ q := by
        simp_rw [ENNReal.tsum_mul_left]
        congr 1
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun j => ?_
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun m => ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (W ^ (q - 1)) * ∑' j : ι, (∑' m : ℤ, w m) * ∑' i : ℤ, D i j ^ q := by
        congr 1
        refine tsum_congr fun j => ?_
        have hsh (m : ℤ) : ∑' n : ℤ, D (n - m + shift j) j ^ q = ∑' i : ℤ, D i j ^ q := by
          simpa [sub_eq_add_neg, add_assoc] using
            (Equiv.addRight (-m + shift j)).tsum_eq (fun i : ℤ => D i j ^ q)
        simp_rw [hsh, ENNReal.tsum_mul_right]
    _ = ENNReal.ofReal (W ^ q) * ∑' j : ι, ∑' i : ℤ, D i j ^ q := by
        rw [hW_sum, ENNReal.tsum_mul_left, ← mul_assoc,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hW_pos.le _)]
        congr 2
        conv_rhs => rw [show q = (q - 1) + 1 by ring, Real.rpow_add hW_pos, Real.rpow_one]

end OMA.P_arxiv_2606_29993_c2_Analytic
namespace OMA.P_arxiv_2606_29993_c2_Interp

open MeasureTheory Set Function
open scoped ENNReal

theorem rpow_tsum_le_tsum_rpow {ι : Type*} (f : ι → ℝ≥0∞) {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) :
    (∑' i, f i) ^ e ≤ ∑' i, f i ^ e := by
  have h := OMA.P_arxiv_2606_29993_c2_Analytic.tsum_rpow_le_rpow_tsum f he he1
  simp only [ENNReal.rpow_one, div_one] at h
  have h2 := ENNReal.rpow_le_rpow h he.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel he.ne', ENNReal.rpow_one] at h2

theorem Lp_log_convex {X : Type*} [MeasurableSpace X] (μ : Measure X) {u : ℝ} (hu : 1 / 2 < u)
    (hu1 : u < 1) (f : X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ^ (1 / u) ∂μ) ^ u ≤
      (∫⁻ x, f x ∂μ) ^ (2 * u - 1) * (∫⁻ x, f x ^ (2 : ℝ) ∂μ) ^ (1 - u) := by
  have hu0 : 0 < u := by linarith
  have hp : 0 ≤ (2 * u - 1) / u := div_nonneg (by linarith) hu0.le
  have hq : 0 ≤ (1 - u) / u := div_nonneg (by linarith) hu0.le
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := μ) hf.aemeasurable (hf.pow_const (2 : ℝ)).aemeasurable
    hp hq (by field_simp; ring)
  have he (x : X) : f x ^ ((2 * u - 1) / u) * (f x ^ (2 : ℝ)) ^ ((1 - u) / u) = f x ^ (1 / u) := by
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_add_of_nonneg _ _ hp (by positivity)]
    congr 1; field_simp; ring
  simp only [he] at h
  have h2 := ENNReal.rpow_le_rpow h hu0.le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ hu0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    div_mul_cancel₀ _ hu0.ne', div_mul_cancel₀ _ hu0.ne'] at h2

theorem lintegral_rpow_le_of_le_one {V : Type*} [MeasurableSpace V] (ν : Measure V) {e : ℝ}
    (he : 0 ≤ e) (he1 : e ≤ 1) (g : V → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ v, g v ^ e ∂ν ≤ (ν univ) ^ (1 - e) * (∫⁻ v, g v ∂ν) ^ e := by
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := ν) (f := fun _ => (1 : ℝ≥0∞))
    measurable_const.aemeasurable hg.aemeasurable (sub_nonneg.mpr he1) he (by ring)
  simpa only [ENNReal.one_rpow, one_mul, lintegral_const] using h

theorem piece_bound {X V : Type*} [MeasurableSpace X] [MeasurableSpace V] (μ : Measure X) [SFinite μ]
    (ν : Measure V) {u a : ℝ} (hu : 1 / 2 < u) (hu1 : u < 1) (ha : 0 < a) (hua : (1 - u) * a ≤ 1)
    (t m : ℝ≥0∞) (F : V → X → ℝ≥0∞) (hF : Measurable (uncurry F))
    (h1 : ∀ v, ∫⁻ x, F v x ∂μ ≤ t * m)
    (h2 : ∫⁻ v, ∫⁻ x, F v x ^ (2 : ℝ) ∂μ ∂ν ≤ t ^ (2 : ℝ) * m) :
    (∫⁻ v, ((∫⁻ x, F v x ^ (1 / u) ∂μ) ^ u) ^ a ∂ν) ^ (1 / a) ≤
      (ν univ) ^ (1 / a - (1 - u)) * (t * m ^ u) := by
  have hc1 : 0 ≤ 2 * u - 1 := by linarith
  have hc2 : 0 ≤ 1 - u := by linarith
  have hFv (v : V) : Measurable (F v) := hF.comp (measurable_const.prodMk measurable_id)
  have hG : Measurable (fun v => ∫⁻ x, F v x ^ (2 : ℝ) ∂μ) :=
    Measurable.lintegral_prod_right' (f := fun p : V × X => F p.1 p.2 ^ (2 : ℝ)) (hF.pow_const _)
  have hint : ∫⁻ v, ((∫⁻ x, F v x ^ (1 / u) ∂μ) ^ u) ^ a ∂ν ≤
      ((t * m) ^ (2 * u - 1)) ^ a *
        ((ν univ) ^ (1 - (1 - u) * a) * (t ^ (2 : ℝ) * m) ^ ((1 - u) * a)) := by
    calc ∫⁻ v, ((∫⁻ x, F v x ^ (1 / u) ∂μ) ^ u) ^ a ∂ν
        ≤ ∫⁻ v, ((t * m) ^ (2 * u - 1)) ^ a * (∫⁻ x, F v x ^ (2 : ℝ) ∂μ) ^ ((1 - u) * a) ∂ν := by
          refine lintegral_mono fun v => ?_
          have h3 := (Lp_log_convex μ hu hu1 (F v) (hFv v)).trans
            (mul_le_mul' (ENNReal.rpow_le_rpow (h1 v) hc1) le_rfl)
          refine (ENNReal.rpow_le_rpow h3 ha.le).trans_eq ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le, ← ENNReal.rpow_mul (∫⁻ x, F v x ^ (2 : ℝ) ∂μ)]
      _ = ((t * m) ^ (2 * u - 1)) ^ a * ∫⁻ v, (∫⁻ x, F v x ^ (2 : ℝ) ∂μ) ^ ((1 - u) * a) ∂ν :=
          lintegral_const_mul _ (hG.pow_const _)
      _ ≤ _ := by
          refine mul_le_mul' le_rfl ?_
          exact (lintegral_rpow_le_of_le_one ν (by positivity) hua _ hG).trans
            (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow h2 (by positivity)))
  have ha1 : 0 ≤ 1 / a := by positivity
  refine (ENNReal.rpow_le_rpow hint ha1).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ ha1, ENNReal.mul_rpow_of_nonneg _ _ ha1, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul (ν univ), ← ENNReal.rpow_mul (t ^ (2 : ℝ) * m), mul_one_div_cancel ha.ne', ENNReal.rpow_one,
    show (1 - (1 - u) * a) * (1 / a) = 1 / a - (1 - u) by field_simp,
    show (1 - u) * a * (1 / a) = 1 - u by field_simp,
    ENNReal.mul_rpow_of_nonneg _ _ hc1, ENNReal.mul_rpow_of_nonneg _ _ hc2, ← ENNReal.rpow_mul]
  have ht : t = t ^ (2 * u - 1) * t ^ (2 * (1 - u)) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ hc1 (by positivity),
      show 2 * u - 1 + 2 * (1 - u) = 1 by ring, ENNReal.rpow_one]
  have hm : m ^ u = m ^ (2 * u - 1) * m ^ (1 - u) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ hc1 hc2, show 2 * u - 1 + (1 - u) = u by ring]
  rw [hm]
  conv_rhs => rw [ht]
  ring

theorem pair_bound {X V : Type*} [MeasurableSpace X] [MeasurableSpace V] (μ : Measure X) [SFinite μ]
    (ν : Measure V) {r a u w : ℝ} (hr : 1 < r) (hra : r ≤ a) (hu : 0 < u) (hw : 0 < w)
    (huw : u + (r - 1) * w = 1) (F G : V → X → ℝ≥0∞) (hF : Measurable (uncurry F))
    (hG : Measurable (uncurry G)) :
    (∫⁻ v, (∫⁻ x, F v x * G v x ^ (r - 1) ∂μ) ^ (a / r) ∂ν) ^ (r / a) ≤
      (∫⁻ v, ((∫⁻ x, F v x ^ (1 / u) ∂μ) ^ u) ^ a ∂ν) ^ (1 / a) *
        ((∫⁻ v, ((∫⁻ x, G v x ^ (1 / w) ∂μ) ^ w) ^ a ∂ν) ^ (1 / a)) ^ (r - 1) := by
  have hr0 : 0 < r := by linarith
  have ha0 : 0 < a := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hFv (v : V) : Measurable (F v) := hF.comp (measurable_const.prodMk measurable_id)
  have hGv (v : V) : Measurable (G v) := hG.comp (measurable_const.prodMk measurable_id)
  have hφ : Measurable (fun v => (∫⁻ x, F v x ^ (1 / u) ∂μ) ^ u) :=
    (Measurable.lintegral_prod_right' (f := fun p : V × X => F p.1 p.2 ^ (1 / u)) (hF.pow_const _)).pow_const _
  have hψ : Measurable (fun v => (∫⁻ x, G v x ^ (1 / w) ∂μ) ^ w) :=
    (Measurable.lintegral_prod_right' (f := fun p : V × X => G p.1 p.2 ^ (1 / w)) (hG.pow_const _)).pow_const _
  have hx (v : V) : ∫⁻ x, F v x * G v x ^ (r - 1) ∂μ ≤
      (∫⁻ x, F v x ^ (1 / u) ∂μ) ^ u * ((∫⁻ x, G v x ^ (1 / w) ∂μ) ^ w) ^ (r - 1) := by
    have h := ENNReal.lintegral_mul_norm_pow_le (μ := μ) ((hFv v).pow_const (1 / u)).aemeasurable
      ((hGv v).pow_const (1 / w)).aemeasurable hu.le (by positivity : 0 ≤ (r - 1) * w) huw
    have he (x : X) : (F v x ^ (1 / u)) ^ u * (G v x ^ (1 / w)) ^ ((r - 1) * w) = F v x * G v x ^ (r - 1) := by
      rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hu.ne', ENNReal.rpow_one,
        show 1 / w * ((r - 1) * w) = r - 1 by field_simp]
    simp only [he] at h
    rwa [mul_comm (r - 1) w, ENNReal.rpow_mul (∫⁻ x, G v x ^ (1 / w) ∂μ)] at h
  have hv := ENNReal.lintegral_mul_norm_pow_le (μ := ν) (hφ.pow_const a).aemeasurable
    (hψ.pow_const a).aemeasurable (by positivity : 0 ≤ 1 / r) (by positivity : 0 ≤ (r - 1) / r)
    (by field_simp; ring)
  have hle : ∫⁻ v, (∫⁻ x, F v x * G v x ^ (r - 1) ∂μ) ^ (a / r) ∂ν ≤
      (∫⁻ v, ((∫⁻ x, F v x ^ (1 / u) ∂μ) ^ u) ^ a ∂ν) ^ (1 / r) *
        (∫⁻ v, ((∫⁻ x, G v x ^ (1 / w) ∂μ) ^ w) ^ a ∂ν) ^ ((r - 1) / r) := by
    refine le_trans (lintegral_mono fun v => ?_) hv
    refine (ENNReal.rpow_le_rpow (hx v) (by positivity)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul _ (r - 1), ← ENNReal.rpow_mul _ a (1 / r),
      ← ENNReal.rpow_mul _ a ((r - 1) / r), show a * (1 / r) = a / r by ring,
      show a * ((r - 1) / r) = (r - 1) * (a / r) by ring]
  refine (ENNReal.rpow_le_rpow hle (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show 1 / r * (r / a) = 1 / a by field_simp, show (r - 1) / r * (r / a) = 1 / a * (r - 1) by field_simp]

theorem num_pair {r e u w Tl Tk : ℝ} (hr : 1 < r) (hu : 0 < u) (hw : 0 < w) (hue : u = 1 / r + e)
    (huw : u + (r - 1) * w = 1) (hl : 0 < Tl) (hk : 0 < Tk) (ml mk : ℝ≥0∞) :
    ENNReal.ofReal Tl * ml ^ u * (ENNReal.ofReal Tk * mk ^ w) ^ (r - 1) ≤
      ENNReal.ofReal ((Tk / Tl) ^ (r * e)) *
        (ENNReal.ofReal Tl ^ r * ml + ENNReal.ofReal Tk ^ r * mk) := by
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hw' : 0 ≤ (r - 1) * w := by positivity
  set X := ENNReal.ofReal Tl ^ r * ml with hX
  set Y := ENNReal.ofReal Tk ^ r * mk with hY
  have hxy : X ^ u * Y ^ ((r - 1) * w) ≤ X + Y := by
    calc X ^ u * Y ^ ((r - 1) * w) ≤ (X + Y) ^ u * (X + Y) ^ ((r - 1) * w) :=
          mul_le_mul' (ENNReal.rpow_le_rpow le_self_add hu.le) (ENNReal.rpow_le_rpow le_add_self hw')
      _ = X + Y := by rw [← ENNReal.rpow_add_of_nonneg _ _ hu.le hw', huw, ENNReal.rpow_one]
  refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl hxy)
  have hreal : Tl * Tk ^ (r - 1) = (Tk / Tl) ^ (r * e) * (Tl ^ (r * u) * Tk ^ (r * ((r - 1) * w))) := by
    rw [Real.div_rpow hk.le hl.le]
    have h1 : Tl ^ (r * u) = Tl * Tl ^ (r * e) := by
      rw [show r * u = 1 + r * e by rw [hue]; field_simp, Real.rpow_add hl, Real.rpow_one]
    have h2 : Tk ^ (r - 1) = Tk ^ (r * e) * Tk ^ (r * ((r - 1) * w)) := by
      rw [← Real.rpow_add hk]; congr 1
      have h3 : (r - 1) * w = 1 - u := by linarith
      rw [h3, hue]; field_simp; ring
    have h4 : Tl ^ (r * e) ≠ 0 := (Real.rpow_pos_of_pos hl _).ne'
    rw [h1, h2]; field_simp
  rw [hX, hY, ENNReal.mul_rpow_of_nonneg _ _ hu.le, ENNReal.mul_rpow_of_nonneg _ _ hw',
    ENNReal.mul_rpow_of_nonneg _ _ hr1.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    ENNReal.ofReal_rpow_of_pos hl, ENNReal.ofReal_rpow_of_pos hk, ENNReal.ofReal_rpow_of_pos hk, mul_comm w (r - 1)]
  calc ENNReal.ofReal Tl * ml ^ u * (ENNReal.ofReal (Tk ^ (r - 1)) * mk ^ ((r - 1) * w))
      = ENNReal.ofReal Tl * ENNReal.ofReal (Tk ^ (r - 1)) * (ml ^ u * mk ^ ((r - 1) * w)) := by ring
    _ = ENNReal.ofReal ((Tk / Tl) ^ (r * e)) * (ENNReal.ofReal (Tl ^ (r * u)) *
          ENNReal.ofReal (Tk ^ (r * ((r - 1) * w)))) * (ml ^ u * mk ^ ((r - 1) * w)) := by
        rw [← ENNReal.ofReal_mul hl.le, hreal, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    _ = _ := by ring

theorem geom_tsum_finite {δ : ℝ} (hδ : 0 < δ) :
    ∑' n : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (-δ * |(n : ℝ)|)) ≠ ⊤ := by
  have hlt : (2 : ℝ) ^ (-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hs : Summable (fun n : ℕ => (2 : ℝ) ^ (-δ * (n : ℝ))) := by
    refine (summable_geometric_of_lt_one (by positivity) hlt).congr fun n => ?_
    rw [Real.rpow_mul zero_le_two, Real.rpow_natCast]
  have hz : Summable (fun n : ℤ => (2 : ℝ) ^ (-δ * |(n : ℝ)|)) := by
    refine Summable.of_nat_of_neg ?_ ?_
    · simpa using hs
    · simpa using hs
  exact hz.tsum_ofReal_ne_top

theorem double_sum (δ : ℝ) (x : ℤ → ℝ≥0∞) :
    ∑' p : ℤ × ℤ, ENNReal.ofReal ((2 : ℝ) ^ (-δ * |((p.1 - p.2 : ℤ) : ℝ)|)) * (x p.1 + x p.2) =
      2 * (∑' n : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (-δ * |(n : ℝ)|))) * ∑' l, x l := by
  set W := ∑' n : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (-δ * |(n : ℝ)|)) with hW
  have h1 (l : ℤ) : ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (-δ * |((l - k : ℤ) : ℝ)|)) = W :=
    (Equiv.subLeft l).tsum_eq (fun n : ℤ => ENNReal.ofReal ((2 : ℝ) ^ (-δ * |(n : ℝ)|)))
  have h2 (k : ℤ) : ∑' l : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (-δ * |((l - k : ℤ) : ℝ)|)) = W :=
    (Equiv.subRight k).tsum_eq (fun n : ℤ => ENNReal.ofReal ((2 : ℝ) ^ (-δ * |(n : ℝ)|)))
  simp only [mul_add]
  rw [ENNReal.tsum_add, ENNReal.tsum_prod', ENNReal.tsum_prod',
    ENNReal.tsum_comm (f := fun a b : ℤ => ENNReal.ofReal ((2 : ℝ) ^ (-δ * |(((a, b).1 - (a, b).2 : ℤ) : ℝ)|)) * x (a, b).2)]
  simp only [ENNReal.tsum_mul_right, h1, h2, ENNReal.tsum_mul_left]
  ring

/-- Interpolation of dyadic level pieces between `L¹` and `L²` type bounds, mixed norm form. -/
theorem interp_sum {X V : Type*} [MeasurableSpace X] [MeasurableSpace V] (μ : Measure X) [SFinite μ]
    {r a A V0 : ℝ} (hr : 1 < r) (hr2 : r < 2) (hra : r ≤ a) (har : a < r / (r - 1))
    (hA : 0 < A) (hV0 : 1 ≤ V0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : Measure V) [IsFiniteMeasure ν], ν univ ≤ ENNReal.ofReal V0 →
      ∀ (F : ℤ → V → X → ℝ≥0∞) (m : ℤ → ℝ≥0∞) (Φ : V → X → ℝ≥0∞),
        (∀ l, Measurable (uncurry (F l))) →
        (∀ l v, ∫⁻ x, F l v x ∂μ ≤ ENNReal.ofReal (A * (2 : ℝ) ^ l) * m l) →
        (∀ l, ∫⁻ v, ∫⁻ x, F l v x ^ (2 : ℝ) ∂μ ∂ν ≤ ENNReal.ofReal (A * (2 : ℝ) ^ l) ^ (2 : ℝ) * m l) →
        (∀ v x, Φ v x ≤ ∑' l, F l v x) →
        (∫⁻ v, ((∫⁻ x, Φ v x ^ r ∂μ) ^ (1 / r)) ^ a ∂ν) ^ (1 / a) ≤
          ENNReal.ofReal C * (∑' l, ENNReal.ofReal (A * (2 : ℝ) ^ l) ^ r * m l) ^ (1 / r) := by
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have ha0 : 0 < a := by linarith
  have hI1 : 1 / 2 < 1 / r := one_div_lt_one_div_of_lt hr0 hr2
  have hI2 : 1 / r < 1 := (div_lt_one hr0).mpr hr
  have hI3 : 1 - 1 / a < 1 / r := by
    have h1 : 1 / (r / (r - 1)) < 1 / a := one_div_lt_one_div_of_lt ha0 har
    rw [one_div_div, sub_div, div_self hr0.ne'] at h1
    linarith
  obtain ⟨κ, hκ, hκ1, hκ2, hκ3⟩ : ∃ κ : ℝ, 0 < κ ∧ 1 / 2 < 1 / r - κ ∧ 1 / r + κ < 1 ∧ 1 - 1 / a < 1 / r - κ := by
    refine ⟨min (1 / r - 1 / 2) (min (1 - 1 / r) (1 / r - (1 - 1 / a))) / 2, ?_, ?_, ?_, ?_⟩
    · exact half_pos (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
    all_goals
      have m1 := min_le_left (1 / r - 1 / 2) (min (1 - 1 / r) (1 / r - (1 - 1 / a)))
      have m2 := (min_le_right (1 / r - 1 / 2) (min (1 - 1 / r) (1 / r - (1 - 1 / a)))).trans (min_le_left _ _)
      have m3 := (min_le_right (1 / r - 1 / 2) (min (1 - 1 / r) (1 / r - (1 - 1 / a)))).trans (min_le_right _ _)
      linarith
  let ε : ℝ := κ * (r - 1)
  have hε : 0 < ε := mul_pos hκ hr1
  have hεκ : ε ≤ κ := by dsimp only [ε]; nlinarith
  let D : ℝ≥0∞ := ENNReal.ofReal V0
  let W : ℝ≥0∞ := ∑' n : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (-(r * ε) * |(n : ℝ)|))
  have hW : W ≠ ⊤ := geom_tsum_finite (mul_pos hr0 hε)
  let C0 : ℝ≥0∞ := (D * D ^ (r - 1) * (2 * W)) ^ (1 / r)
  have hC0 : C0 ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hr1.le ENNReal.ofReal_ne_top)) (ENNReal.mul_ne_top (by simp) hW)
  refine ⟨C0.toReal + 1, by positivity, ?_⟩
  intro ν _ hν F m Φ hF h1 h2 hΦ
  have hFv (l : ℤ) (v : V) : Measurable (F l v) := (hF l).comp (measurable_const.prodMk measurable_id)
  have hT (l : ℤ) : 0 < A * (2 : ℝ) ^ l := by positivity
  -- one piece
  have hpiece (l : ℤ) (u : ℝ) (hu : 1 / r - κ ≤ u) (hu' : u ≤ 1 / r + κ) :
      (∫⁻ v, ((∫⁻ x, F l v x ^ (1 / u) ∂μ) ^ u) ^ a ∂ν) ^ (1 / a) ≤
        D * (ENNReal.ofReal (A * (2 : ℝ) ^ l) * m l ^ u) := by
    have hua : (1 - u) * a ≤ 1 := by
      have h3 : 1 - u ≤ 1 / a := by linarith
      calc (1 - u) * a ≤ 1 / a * a := mul_le_mul_of_nonneg_right h3 ha0.le
        _ = 1 := one_div_mul_cancel ha0.ne'
    have hb := piece_bound μ ν (by linarith) (by linarith) ha0 hua _ (m l) (F l) (hF l) (h1 l) (h2 l)
    refine hb.trans (mul_le_mul' ?_ le_rfl)
    have he0 : 0 ≤ 1 / a - (1 - u) := by linarith
    have he1 : 1 / a - (1 - u) ≤ 1 := by
      have : 1 / a ≤ 1 := (div_le_one ha0).mpr (by linarith)
      linarith
    calc (ν univ) ^ (1 / a - (1 - u)) ≤ D ^ (1 / a - (1 - u)) := ENNReal.rpow_le_rpow hν he0
      _ ≤ D ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.mpr hV0) he1
      _ = D := ENNReal.rpow_one _
  -- pairs
  let P : ℤ × ℤ → V → ℝ≥0∞ := fun p v => ∫⁻ x, F p.1 v x * F p.2 v x ^ (r - 1) ∂μ
  have hPm (p : ℤ × ℤ) : Measurable (P p) :=
    Measurable.lintegral_prod_right' (f := fun q : V × X => F p.1 q.1 q.2 * F p.2 q.1 q.2 ^ (r - 1))
      ((hF p.1).mul ((hF p.2).pow_const _))
  let xx : ℤ → ℝ≥0∞ := fun l => ENNReal.ofReal (A * (2 : ℝ) ^ l) ^ r * m l
  have hpair (p : ℤ × ℤ) : (∫⁻ v, P p v ^ (a / r) ∂ν) ^ (r / a) ≤
      D * D ^ (r - 1) * (ENNReal.ofReal ((2 : ℝ) ^ (-(r * ε) * |((p.1 - p.2 : ℤ) : ℝ)|)) * (xx p.1 + xx p.2)) := by
    obtain ⟨l, k⟩ := p
    obtain ⟨e, he, hel⟩ : ∃ e : ℝ, (e = ε ∨ e = -ε) ∧ ((k : ℝ) - l) * (r * e) = -(r * ε) * |((l - k : ℤ) : ℝ)| := by
      rcases le_total k l with h | h
      · refine ⟨ε, Or.inl rfl, ?_⟩
        have : (0 : ℝ) ≤ ((l - k : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr h
        rw [abs_of_nonneg this]; push_cast; ring
      · refine ⟨-ε, Or.inr rfl, ?_⟩
        have : ((l - k : ℤ) : ℝ) ≤ 0 := by exact_mod_cast sub_nonpos.mpr h
        rw [abs_of_nonpos this]; push_cast; ring
    let u : ℝ := 1 / r + e
    let w : ℝ := 1 / r - e / (r - 1)
    have hed : e / (r - 1) = κ ∨ e / (r - 1) = -κ := by
      rcases he with h | h
      · left; rw [h]; dsimp only [ε]; field_simp
      · right; rw [h]; dsimp only [ε]; field_simp
    have hu1 : 1 / r - κ ≤ u ∧ u ≤ 1 / r + κ := by
      dsimp only [u]; rcases he with h | h <;> rw [h] <;> constructor <;> linarith
    have hw1 : 1 / r - κ ≤ w ∧ w ≤ 1 / r + κ := by
      dsimp only [w]; rcases hed with h | h <;> rw [h] <;> constructor <;> linarith
    have huw : u + (r - 1) * w = 1 := by dsimp only [u, w]; field_simp; ring
    have hu0 : 0 < u := by linarith [hu1.1]
    have hw0 : 0 < w := by linarith [hw1.1]
    have hb := pair_bound μ ν hr hra hu0 hw0 huw (F l) (F k) (hF l) (hF k)
    have hn := num_pair hr hu0 hw0 rfl huw (hT l) (hT k) (m l) (m k)
    have hratio : (A * (2 : ℝ) ^ k / (A * (2 : ℝ) ^ l)) ^ (r * e) =
        (2 : ℝ) ^ (-(r * ε) * |((l - k : ℤ) : ℝ)|) := by
      rw [mul_div_mul_left _ _ hA.ne', ← Real.rpow_intCast, ← Real.rpow_intCast,
        ← Real.rpow_sub zero_lt_two, ← Real.rpow_mul zero_le_two, hel]
    rw [hratio] at hn
    calc (∫⁻ v, P (l, k) v ^ (a / r) ∂ν) ^ (r / a)
        ≤ (D * (ENNReal.ofReal (A * (2 : ℝ) ^ l) * m l ^ u)) *
            (D * (ENNReal.ofReal (A * (2 : ℝ) ^ k) * m k ^ w)) ^ (r - 1) :=
          hb.trans (mul_le_mul' (hpiece l u hu1.1 hu1.2) (ENNReal.rpow_le_rpow (hpiece k w hw1.1 hw1.2) hr1.le))
      _ = D * D ^ (r - 1) * (ENNReal.ofReal (A * (2 : ℝ) ^ l) * m l ^ u *
            (ENNReal.ofReal (A * (2 : ℝ) ^ k) * m k ^ w) ^ (r - 1)) := by
          rw [ENNReal.mul_rpow_of_nonneg D _ hr1.le]; ring
      _ ≤ _ := mul_le_mul' le_rfl hn
  -- pointwise in v
  have hv (v : V) : ∫⁻ x, Φ v x ^ r ∂μ ≤ ∑' p : ℤ × ℤ, P p v := by
    have hpt (x : X) : Φ v x ^ r ≤ ∑' p : ℤ × ℤ, F p.1 v x * F p.2 v x ^ (r - 1) := by
      calc Φ v x ^ r ≤ (∑' l, F l v x) ^ r := ENNReal.rpow_le_rpow (hΦ v x) hr0.le
        _ = (∑' l, F l v x) * (∑' l, F l v x) ^ (r - 1) := by
            conv_lhs => rw [show r = 1 + (r - 1) by ring, ENNReal.rpow_add_of_nonneg _ _ zero_le_one hr1.le,
              ENNReal.rpow_one]
        _ ≤ (∑' l, F l v x) * ∑' k, F k v x ^ (r - 1) :=
            mul_le_mul' le_rfl (rpow_tsum_le_tsum_rpow _ hr1 (by linarith))
        _ = _ := by
            rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_right]
            exact tsum_congr fun l => ENNReal.tsum_mul_left.symm
    calc ∫⁻ x, Φ v x ^ r ∂μ ≤ ∫⁻ x, ∑' p : ℤ × ℤ, F p.1 v x * F p.2 v x ^ (r - 1) ∂μ := lintegral_mono hpt
      _ = _ := lintegral_tsum fun p => ((hFv p.1 v).mul ((hFv p.2 v).pow_const _)).aemeasurable
  -- Minkowski in v with exponent a / r
  have hmink : (∫⁻ v, (∑' p : ℤ × ℤ, P p v) ^ (a / r) ∂ν) ^ (r / a) ≤
      ∑' p : ℤ × ℤ, (∫⁻ v, P p v ^ (a / r) ∂ν) ^ (r / a) := by
    have hmeas : Measurable (uncurry fun (v : V) (p : ℤ × ℤ) => P p v) :=
      measurable_from_prod_countable_left fun p => hPm p
    have h := OMA.P_arxiv_2606_29993_c2_Analytic.minkowski_integral_ennreal ν
      (Measure.count : Measure (ℤ × ℤ)) ((one_le_div hr0).mpr hra) (fun v p => P p v) hmeas
    simpa only [lintegral_count, one_div_div] using h
  have hmain : (∫⁻ v, (∑' p : ℤ × ℤ, P p v) ^ (a / r) ∂ν) ^ (r / a) ≤
      D * D ^ (r - 1) * (2 * W) * ∑' l, xx l := by
    refine hmink.trans ((ENNReal.tsum_le_tsum hpair).trans_eq ?_)
    rw [ENNReal.tsum_mul_left, double_sum (r * ε) xx]
    ring
  calc (∫⁻ v, ((∫⁻ x, Φ v x ^ r ∂μ) ^ (1 / r)) ^ a ∂ν) ^ (1 / a)
      ≤ (∫⁻ v, (∑' p : ℤ × ℤ, P p v) ^ (a / r) ∂ν) ^ (1 / a) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono fun v => ?_) (by positivity)
        rw [← ENNReal.rpow_mul, show 1 / r * a = a / r by ring]
        exact ENNReal.rpow_le_rpow (hv v) (by positivity)
    _ = ((∫⁻ v, (∑' p : ℤ × ℤ, P p v) ^ (a / r) ∂ν) ^ (r / a)) ^ (1 / r) := by
        rw [← ENNReal.rpow_mul, show r / a * (1 / r) = 1 / a by field_simp]
    _ ≤ (D * D ^ (r - 1) * (2 * W) * ∑' l, xx l) ^ (1 / r) := ENNReal.rpow_le_rpow hmain (by positivity)
    _ = C0 * (∑' l, xx l) ^ (1 / r) := ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ ≤ _ := by
        refine mul_le_mul' ?_ le_rfl
        rw [← ENNReal.ofReal_toReal hC0]
        exact ENNReal.ofReal_le_ofReal (by rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]; linarith)

end OMA.P_arxiv_2606_29993_c2_Interp
namespace OMA.P_arxiv_2606_29993_c2_Top

open MeasureTheory Set Function OMA.S_arxiv_2606_29993_c2 OMA.P_arxiv_2606_29993_c2_Base
open scoped ENNReal FourierTransform Real SchwartzMap BigOperators

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs (AddCircle.haarAddCircle : Measure UnitAddCircle).IsAddHaarMeasure
local instance (d : ℕ) : (volume : Measure (UnitAddTorus (Fin d))).IsAddLeftInvariant :=
  inferInstanceAs (Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle))).IsAddLeftInvariant
local instance (d : ℕ) : (volume : Measure (UnitAddTorus (Fin d))).IsAddRightInvariant :=
  inferInstance

theorem CFI {f : ℝ → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) hf

theorem sq_e (z : ℂ) : ENNReal.ofReal (‖z‖ ^ 2) = ‖z‖ₑ ^ (2 : ℝ) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_natCast]; norm_num

theorem integrable_of_L2_supp {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : MemLp f 2 μ) {K : Set α} (hK : MeasurableSet K) (hμK : μ K ≠ ⊤)
    (h0 : ∀ z, z ∉ K → f z = 0) : Integrable f μ := by
  haveI : IsFiniteMeasure (μ.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hμK⟩
  have h2 : IntegrableOn f K μ := (hf.restrict K).integrable one_le_two
  exact (integrableOn_iff_integrable_of_support_subset
    (fun z hz => by_contra fun h => hz (h0 z h))).mp h2

theorem schwartz_plancherel (g : 𝓢(ℝ, ℂ)) :
    eLpNorm (𝓕 (g : ℝ → ℂ)) 2 volume = eLpNorm g 2 volume := by
  have h := SchwartzMap.norm_fourier_toL2_eq g
  rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp] at h
  have h1 := (ENNReal.toReal_eq_toReal_iff' ((𝓕 g).memLp 2 volume).eLpNorm_ne_top (g.memLp 2 volume).eLpNorm_ne_top).mp h
  rwa [SchwartzMap.fourier_coe] at h1

theorem fourier_sub_le {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (τ : ℝ) :
    ‖𝓕 g τ - 𝓕 f τ‖ₑ ≤ eLpNorm (f - g) 1 volume := by
  have h : 𝓕 g τ - 𝓕 f τ = 𝓕 (g - f) τ := by
    have hg' : Integrable (fun t : ℝ => Complex.exp (((-2 * Real.pi * t * τ : ℝ) : ℂ) * Complex.I) * g t) :=
      hg.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
        (Filter.Eventually.of_forall fun t => (Complex.norm_exp_ofReal_mul_I _).le)
    have hf' : Integrable (fun t : ℝ => Complex.exp (((-2 * Real.pi * t * τ : ℝ) : ℂ) * Complex.I) * f t) :=
      hf.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
        (Filter.Eventually.of_forall fun t => (Complex.norm_exp_ofReal_mul_I _).le)
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
      Real.fourier_real_eq_integral_exp_smul]
    simp only [smul_eq_mul]
    rw [← integral_sub hg' hf']
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [Pi.sub_apply, mul_sub]
  rw [h, Real.fourier_real_eq_integral_exp_smul, eLpNorm_one_eq_lintegral_enorm]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun t => ?_))
  rw [enorm_smul, ← ofReal_norm (Complex.exp _), Complex.norm_exp_ofReal_mul_I, ENNReal.ofReal_one, one_mul,
    Pi.sub_apply, Pi.sub_apply, ← ofReal_norm, ← ofReal_norm, norm_sub_rev]

theorem exists_schwartz_approx {f : ℝ → ℂ} (hf2 : MemLp f 2 volume) {R : ℝ} (hR : 0 < R)
    (h0 : ∀ t, R ≤ |t| → f t = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : 𝓢(ℝ, ℂ), eLpNorm (f - (g : ℝ → ℂ)) 2 volume ≤ ENNReal.ofReal ε ∧
      ∀ t, t ∉ Metric.closedBall (0 : ℝ) (R + 1) → g t = 0 := by
  obtain ⟨g0, hcs, hsm, hle⟩ := MemLp.exist_eLpNorm_sub_le (by simp : (2 : ℝ≥0∞) ≠ ⊤) (by norm_num) hf2 hε
  let χ : ContDiffBump (0 : ℝ) := ⟨R, R + 1, hR, by linarith⟩
  have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ => ((χ t : ℝ) : ℂ) * g0 t) :=
    (Complex.ofRealCLM.contDiff.comp χ.contDiff).mul hsm
  have hs : HasCompactSupport (fun t : ℝ => ((χ t : ℝ) : ℂ) * g0 t) := hcs.mul_left
  refine ⟨hs.toSchwartzMap hcd, ?_, ?_⟩
  · refine le_trans (eLpNorm_mono fun t => ?_) hle
    change ‖f t - ((χ t : ℝ) : ℂ) * g0 t‖ ≤ ‖f t - g0 t‖
    by_cases ht : |t| ≤ R
    · have h1 : χ t = 1 := χ.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq, χ] using ht)
      rw [h1, Complex.ofReal_one, one_mul]
    · rw [h0 t (not_le.mp ht).le, zero_sub, zero_sub, norm_neg, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
  · intro t ht
    change ((χ t : ℝ) : ℂ) * g0 t = 0
    have h1 : χ t = 0 := χ.zero_of_le_dist (by
      rw [Metric.mem_closedBall, not_le] at ht; exact ht.le)
    rw [h1, Complex.ofReal_zero, zero_mul]

theorem plancherel_le {f : ℝ → ℂ} (hf2 : MemLp f 2 volume) {R : ℝ} (hR : 0 < R)
    (h0 : ∀ t, R ≤ |t| → f t = 0) : eLpNorm (𝓕 f) 2 volume ≤ eLpNorm f 2 volume := by
  let K : Set ℝ := Metric.closedBall (0 : ℝ) (R + 1)
  have hKv : volume K ≠ ⊤ := measure_closedBall_lt_top.ne
  have hfK : ∀ t, t ∉ K → f t = 0 := fun t ht => h0 t (by
    have := not_le.mp (fun h => ht (Metric.mem_closedBall.mpr h))
    rw [Real.dist_eq, sub_zero] at this; linarith)
  have hf1 : Integrable f := integrable_of_L2_supp hf2 measurableSet_closedBall hKv hfK
  have hε (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  choose g hg1 hg2 using fun n : ℕ => exists_schwartz_approx hf2 hR h0 (hε n)
  have hlim0 : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) Filter.atTop (nhds 0) := by
    have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rwa [ENNReal.ofReal_zero] at this
  let c : ℝ≥0∞ := volume K ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
  have hc : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hKv
  have hL1 (n : ℕ) : eLpNorm (f - (g n : ℝ → ℂ)) 1 volume ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) * c := by
    have hsupp : support (f - (g n : ℝ → ℂ)) ⊆ K := fun t ht => by_contra fun h => ht (by
      rw [Pi.sub_apply, hfK t h, hg2 n t h, sub_zero])
    have hm : AEStronglyMeasurable (f - (g n : ℝ → ℂ)) volume :=
      hf2.1.sub (g n).continuous.aestronglyMeasurable
    rw [← eLpNorm_restrict_eq_of_support_subset hsupp]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two hm.restrict).trans ?_
    rw [Measure.restrict_apply_univ]
    exact mul_le_mul' ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hg1 n)) le_rfl
  have hpt (τ : ℝ) : Filter.Tendsto (fun n => 𝓕 (g n : ℝ → ℂ) τ) Filter.atTop (nhds (𝓕 f τ)) := by
    rw [tendsto_iff_edist_tendsto_0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1)) * c) ?_ (fun _ => zero_le) fun n => ?_
    · have := ENNReal.Tendsto.mul_const (b := c) hlim0 (Or.inr hc)
      rwa [zero_mul] at this
    · rw [edist_eq_enorm_sub]
      exact (fourier_sub_le hf1 (g n).integrable τ).trans (hL1 n)
  have hF := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2) (μ := (volume : Measure ℝ))
    (f := fun n => 𝓕 (g n : ℝ → ℂ)) (fun n => by
      rw [← SchwartzMap.fourier_coe]; exact (𝓕 (g n)).continuous.aestronglyMeasurable) (𝓕 f)
    (Filter.Eventually.of_forall hpt)
  refine hF.trans ?_
  have hb (n : ℕ) : eLpNorm (𝓕 (g n : ℝ → ℂ)) 2 volume ≤ eLpNorm f 2 volume + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    rw [schwartz_plancherel]
    have h1 : (g n : ℝ → ℂ) = f - (f - (g n : ℝ → ℂ)) := by abel
    conv_lhs => rw [h1]
    exact (eLpNorm_sub_le hf2.1 (hf2.1.sub (g n).continuous.aestronglyMeasurable) one_le_two).trans
      (add_le_add le_rfl (hg1 n))
  have ht : Filter.Tendsto (fun n : ℕ => eLpNorm f 2 volume + ENNReal.ofReal (1 / ((n : ℝ) + 1))) Filter.atTop
      (nhds (eLpNorm f 2 volume)) := by
    have := hlim0.const_add (eLpNorm f 2 volume)
    rwa [add_zero] at this
  exact (Filter.liminf_le_liminf (Filter.Eventually.of_forall hb)).trans ht.liminf_eq.le

theorem fourier_cutoff_L2_le {ψ : ℝ → ℂ} {B_ψ : ℝ} (hψ_bd : ∀ τ, ‖ψ τ‖ ≤ B_ψ)
    (f : ℝ → ℂ) (hf_L2 : MemLp f 2 volume) (R_f : ℝ) (hRf : 0 < R_f)
    (hf_supp : ∀ t, R_f ≤ |t| → f t = 0) :
    ∫⁻ τ : ℝ, ENNReal.ofReal (‖ψ τ * 𝓕 f τ‖ ^ 2) ≤
      ENNReal.ofReal (B_ψ ^ 2) * ∫⁻ t : ℝ, ENNReal.ofReal (‖f t‖ ^ 2) := by
  have h := plancherel_le hf_L2 hRf hf_supp
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at h
  simp only [ENNReal.toReal_ofNat] at h
  have h2 := (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp h
  simp only [← sq_e] at h2
  calc ∫⁻ τ : ℝ, ENNReal.ofReal (‖ψ τ * 𝓕 f τ‖ ^ 2)
      ≤ ∫⁻ τ : ℝ, ENNReal.ofReal (B_ψ ^ 2) * ENNReal.ofReal (‖𝓕 f τ‖ ^ 2) := by
        refine lintegral_mono fun τ => ?_
        rw [← ENNReal.ofReal_mul (sq_nonneg _), norm_mul, mul_pow]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hψ_bd τ) 2) (sq_nonneg _))
    _ = ENNReal.ofReal (B_ψ ^ 2) * ∫⁻ τ : ℝ, ENNReal.ofReal (‖𝓕 f τ‖ ^ 2) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul' le_rfl h2

theorem finite_mode_parseval {d : ℕ} (s : Finset (Fin d → ℤ)) (A : (Fin d → ℤ) → ℂ) :
    (∫ x : UnitAddTorus (Fin d), ‖∑ k ∈ s, A k * UnitAddTorus.mFourier k x‖ ^ 2) =
      ∑ k ∈ s, ‖A k‖ ^ 2 := by
  let H : C(UnitAddTorus (Fin d), ℂ) := ∑ k ∈ s, A k • UnitAddTorus.mFourier k
  have HH (x : UnitAddTorus (Fin d)) : H x = ∑ k ∈ s, A k * UnitAddTorus.mFourier k x := by
    simp [H, ContinuousMap.sum_apply, smul_eq_mul]
  have h := (UnitAddTorus.orthonormal_mFourier (d := Fin d)).inner_sum A A s
  have hLp : ContinuousMap.toLp (E := ℂ) 2 volume ℂ H =
      ∑ k ∈ s, A k • UnitAddTorus.mFourierLp 2 k := by
    simp [H, UnitAddTorus.mFourierLp]
  rw [← hLp, ContinuousMap.inner_toLp] at h
  apply Complex.ofReal_injective
  simp_rw [Complex.mul_conj, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq] at h
  change Complex.ofRealLI (∫ x : UnitAddTorus (Fin d),
    ‖∑ k ∈ s, A k * UnitAddTorus.mFourier k x‖ ^ 2) = _
  rw [← Complex.ofRealLI.integral_comp_comm]
  simpa [HH] using h

theorem finite_mode_bessel {d : ℕ} (s : Finset (Fin d → ℤ))
    (f : UnitAddTorus (Fin d) → ℂ) (hf : MemLp f 2 volume) :
    ∑ k ∈ s, ‖∫ y : UnitAddTorus (Fin d), f y * star (UnitAddTorus.mFourier k y)‖ ^ 2 ≤
      ∫ y : UnitAddTorus (Fin d), ‖f y‖ ^ 2 := by
  let c : (Fin d → ℤ) → ℂ := fun k => ∫ y : UnitAddTorus (Fin d), f y * star (UnitAddTorus.mFourier k y)
  let F : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) := hf.toLp f
  have hc_inner (k : Fin d → ℤ) : inner ℂ (UnitAddTorus.mFourierLp 2 k) F = c k := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
      (volume : Measure (UnitAddTorus (Fin d))) (UnitAddTorus.mFourier k)] with y hy hy2
    have e1 : (F : UnitAddTorus (Fin d) → ℂ) y = f y := hy
    have e2 : (UnitAddTorus.mFourierLp 2 k : UnitAddTorus (Fin d) → ℂ) y = UnitAddTorus.mFourier k y := hy2
    rw [e1, e2]
    exact RCLike.inner_apply _ _
  have hnorm_F : ∫ y : UnitAddTorus (Fin d), ‖f y‖ ^ 2 = ‖F‖ ^ 2 := by
    have h1 : ‖F‖ ^ 2 = RCLike.re (inner ℂ F F) := (inner_self_eq_norm_sq (𝕜 := ℂ) F).symm
    rw [h1, L2.inner_def, ← integral_re (L2.integrable_inner F F)]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with y hy
    have e1 : (F : UnitAddTorus (Fin d) → ℂ) y = f y := hy
    rw [e1]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) (f y)).symm
  rw [hnorm_F]
  have hb := (UnitAddTorus.orthonormal_mFourier (d := Fin d)).sum_inner_products_le (s := s) F
  simpa only [hc_inner] using hb

theorem affine_slice {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (c : ℝ) (hc : c ≠ 0) (b : α → ℝ) (hb : Measurable b)
    (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z : ℝ × α, F (c * z.1 + b z.2) ∂((volume : Measure ℝ).prod μ)) =
      μ univ * (ENNReal.ofReal |c⁻¹| * ∫⁻ x : ℝ, F x) := by
  have hs (y : α) :
      (∫⁻ x : ℝ, F (c * x + b y)) =
        ENNReal.ofReal |c⁻¹| * ∫⁻ x : ℝ, F x := by
    calc _ = ∫⁻ x : ℝ, F (x + b y) ∂(Measure.map (c • ·) volume) := by
          simpa [smul_eq_mul] using
            (lintegral_map (hF.comp (measurable_id.add measurable_const))
              (measurable_const_smul c)).symm
      _ = _ := by
          rw [Measure.map_addHaar_smul volume hc]
          simp only [Module.finrank_self, pow_one, lintegral_smul_measure, smul_eq_mul]
          rw [lintegral_add_right_eq_self F (b y)]
  have heat : Measurable (fun z : ℝ × α => F (c * z.1 + b z.2)) := hF.comp
    ((measurable_const.mul measurable_fst).add (hb.comp measurable_snd))
  rw [lintegral_prod_symm' _ heat]
  simp_rw [hs, lintegral_const, mul_comm]

theorem cube_slice (d : ℕ) (i : Fin (d + 1)) (c : Fin (d + 1) → ℝ)
    (hc : c i ≠ 0) (R : ℝ) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ v : Fin (d + 1) → ℝ in Icc (fun _ => -R) (fun _ => R),
        F (∑ j, c j * v j)) ≤
      ENNReal.ofReal (2 * R) ^ d * (ENNReal.ofReal |(c i)⁻¹| * ∫⁻ x : ℝ, F x) := by
  let e : (ℝ × (Fin d → ℝ)) ≃ᵐ (Fin (d + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have he : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) i).symm _
  have heBox : e ⁻¹' Icc (fun _ => -R) (fun _ => R) =
      (Icc (-R) R) ×ˢ (Icc (fun _ : Fin d => -R) (fun _ => R)) :=
    ((Fin.insertNthOrderIso (fun _ => ℝ) i).preimage_Icc _ _).trans (Icc_prod_eq _ _)
  have hf : Measurable (fun v : Fin (d + 1) → ℝ => F (∑ j, c j * v j)) := by fun_prop
  have hsum (z : ℝ × (Fin d → ℝ)) :
      ∑ j, c j * e z j = c i * z.1 + ∑ j, c (i.succAbove j) * z.2 j := by
    rw [Fin.sum_univ_succAbove _ i]
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  let g (z : ℝ × (Fin d → ℝ)) :=
    F (c i * z.1 + ∑ j, c (i.succAbove j) * z.2 j)
  rw [← he.setLIntegral_comp_preimage measurableSet_Icc hf, heBox]
  simp_rw [hsum]
  calc _ ≤ ∫⁻ z in univ ×ˢ (Icc (fun _ : Fin d => -R) (fun _ => R)), g z :=
        lintegral_mono_set (Set.prod_mono (Set.subset_univ _) Subset.rfl)
    _ = _ := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
        have hb : Measurable fun y : Fin d → ℝ => ∑ j, c (i.succAbove j) * y j := by fun_prop
        rw [affine_slice _ (c i) hc _ hb F hF, Measure.restrict_apply_univ, Real.volume_Icc_pi]
        simp [show R - -R = 2 * R by ring]

theorem velShell_measurable (d : ℕ) (n : ℤ) : MeasurableSet (velShell d n) := by
  have hcont : Continuous (fun v : Fin d → ℝ => Real.sqrt (∑ m, v m ^ 2)) := by fun_prop
  exact (measurableSet_le measurable_const hcont.measurable).inter
    (measurableSet_lt hcont.measurable measurable_const)

theorem velShell_subset_cube (d : ℕ) (n : ℤ) :
    velShell d n ⊆ Icc (fun _ => -(2 : ℝ) ^ (n + 1 : ℤ)) (fun _ => (2 : ℝ) ^ (n + 1 : ℤ)) := by
  intro v hv
  have hlt : Real.sqrt (∑ m, v m ^ 2) < (2 : ℝ) ^ (n + 1 : ℤ) := hv.2
  have hcoord (m : Fin d) : |v m| ≤ (2 : ℝ) ^ (n + 1 : ℤ) := by
    have h1 : v m ^ 2 ≤ ∑ k : Fin d, v k ^ 2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg (v k)) (Finset.mem_univ m)
    have h2 : |v m| = Real.sqrt (v m ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    rw [h2]
    exact (Real.sqrt_le_sqrt h1).trans hlt.le
  exact ⟨fun m => (abs_le.mp (hcoord m)).1, fun m => (abs_le.mp (hcoord m)).2⟩

theorem shellMeasure_univ_le (d : ℕ) (n : ℤ) :
    shellMeasure d n univ ≤ ENNReal.ofReal ((4 : ℝ) ^ d) := by
  simp only [shellMeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  calc ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℤ) * n)) * volume (velShell d n)
      ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℤ) * n)) *
          volume (Icc (fun _ : Fin d => -(2 : ℝ) ^ (n + 1 : ℤ)) (fun _ => (2 : ℝ) ^ (n + 1 : ℤ))) :=
        mul_le_mul' le_rfl (measure_mono (velShell_subset_cube d n))
    _ = ENNReal.ofReal ((4 : ℝ) ^ d) := by
        rw [Real.volume_Icc_pi]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [show (2 : ℝ) ^ (n + 1 : ℤ) - -(2 : ℝ) ^ (n + 1 : ℤ) = 4 * (2 : ℝ) ^ n by
          rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring]
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (zpow_nonneg zero_le_two _)]
        congr 1
        rw [mul_pow, ← zpow_natCast ((2 : ℝ) ^ n) d, ← zpow_mul]
        rw [show (2 : ℝ) ^ (-(d : ℤ) * n) * ((4 : ℝ) ^ d * (2 : ℝ) ^ (n * (d : ℤ))) =
          (4 : ℝ) ^ d * ((2 : ℝ) ^ (-(d : ℤ) * n) * (2 : ℝ) ^ (n * (d : ℤ))) by ring,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show -(d : ℤ) * n + n * (d : ℤ) = 0 by ring,
          zpow_zero, mul_one]

noncomputable def T_op {d : ℕ} (S : Finset (Fin d → ℤ))
    (w_x : (Fin d → ℤ) → ℂ) (w_t : ℝ → ℂ)
    (h : ℝ × UnitAddTorus (Fin d) → ℂ) (v : Fin d → ℝ) (x : UnitAddTorus (Fin d)) : ℂ :=
  ∑ k ∈ S, w_x k * w_t (-projection k v) *
    (𝓕 (fun t : ℝ => ∫ y : UnitAddTorus (Fin d), h (t, y) * star (UnitAddTorus.mFourier k y))
      (-projection k v)) *
    UnitAddTorus.mFourier k x

theorem norm_mFourier {d : ℕ} (k : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    ‖UnitAddTorus.mFourier k x‖ = 1 := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, norm_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  induction x i using QuotientAddGroup.induction_on with
  | H r => simp [fourier_coe_apply, Complex.norm_exp]

theorem T_op_continuous {d : ℕ} (S : Finset (Fin d → ℤ))
    (w_x : (Fin d → ℤ) → ℂ) (w_t : ℝ → ℂ) (hwt : Continuous w_t)
    (h : ℝ × UnitAddTorus (Fin d) → ℂ) (hh : Integrable h volume) :
    Continuous (Function.uncurry (T_op S w_x w_t h)) := by
  have hmode (k : Fin d → ℤ) :
      Integrable (fun t : ℝ => ∫ y : UnitAddTorus (Fin d), h (t, y) * star (UnitAddTorus.mFourier k y)) volume := by
    have hprod : Integrable (fun z : ℝ × UnitAddTorus (Fin d) => h z * star (UnitAddTorus.mFourier k z.2)) volume :=
      hh.norm.mono' (hh.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)))
        (Filter.Eventually.of_forall fun z => by rw [norm_mul, norm_star, norm_mFourier, mul_one])
    exact hprod.integral_prod_left
  unfold Function.uncurry T_op
  refine continuous_finset_sum S fun k _ => ?_
  have hproj : Continuous (fun p : (Fin d → ℝ) × UnitAddTorus (Fin d) => -projection k p.1) := by
    unfold projection; fun_prop
  have hF : Continuous (𝓕 (fun t : ℝ => ∫ y : UnitAddTorus (Fin d), h (t, y) * star (UnitAddTorus.mFourier k y))) :=
    CFI (hmode k)
  exact (((continuous_const.mul (hwt.comp hproj)).mul (hF.comp hproj)).mul
    ((UnitAddTorus.mFourier k).continuous.comp continuous_snd))

theorem mF_exp {d : ℕ} (k : Fin d → ℤ) (X : Fin d → ℝ) :
    UnitAddTorus.mFourier k (fun i => (X i : UnitAddCircle)) =
      Complex.exp (2 * Real.pi * Complex.I * (projection k X : ℝ)) := by
  unfold projection
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, UnitAddCircle,
    fourier_coe_apply, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  push_cast
  ring_nf

theorem torus_lift {d : ℕ} (x : UnitAddTorus (Fin d)) :
    ∃ X : Fin d → ℝ, (fun i => (X i : UnitAddCircle)) = x := by
  choose X hX using fun i => QuotientAddGroup.mk_surjective (x i)
  exact ⟨X, funext hX⟩

/-- Kernel of `T_op`. -/
noncomputable def Qk {d : ℕ} (S : Finset (Fin d → ℤ)) (w_x : (Fin d → ℤ) → ℂ) (w_t : ℝ → ℂ)
    (v : Fin d → ℝ) (x : UnitAddTorus (Fin d)) (z : ℝ × UnitAddTorus (Fin d)) : ℂ :=
  ∑ k ∈ S, w_x k * w_t (-projection k v) *
    (Complex.exp (2 * Real.pi * Complex.I * ((z.1 * projection k v : ℝ) : ℂ)) * star (UnitAddTorus.mFourier k z.2)) *
    UnitAddTorus.mFourier k x

theorem Qk_continuous {d : ℕ} (S : Finset (Fin d → ℤ)) (w_x : (Fin d → ℤ) → ℂ) (w_t : ℝ → ℂ)
    (v : Fin d → ℝ) : Continuous (fun q : UnitAddTorus (Fin d) × (ℝ × UnitAddTorus (Fin d)) => Qk S w_x w_t v q.1 q.2) := by
  unfold Qk
  refine continuous_finset_sum S fun k _ => ?_
  have h1 : Continuous (fun q : UnitAddTorus (Fin d) × (ℝ × UnitAddTorus (Fin d)) =>
      Complex.exp (2 * Real.pi * Complex.I * ((q.2.1 * projection k v : ℝ) : ℂ))) := by fun_prop
  have h2 : Continuous (fun q : UnitAddTorus (Fin d) × (ℝ × UnitAddTorus (Fin d)) => star (UnitAddTorus.mFourier k q.2.2)) :=
    continuous_star.comp ((UnitAddTorus.mFourier k).continuous.comp (continuous_snd.comp continuous_snd))
  exact (continuous_const.mul (h1.mul h2)).mul ((UnitAddTorus.mFourier k).continuous.comp continuous_fst)

theorem norm_phase {d : ℕ} (k : Fin d → ℤ) (t : ℝ) (y : UnitAddTorus (Fin d)) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ)) * star (UnitAddTorus.mFourier k y)‖ = 1 := by
  rw [norm_mul, norm_star, norm_mFourier, mul_one,
    show 2 * (Real.pi : ℂ) * Complex.I * ((t : ℝ) : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

theorem phase_integrable {d : ℕ} (k : Fin d → ℤ) (v : Fin d → ℝ)
    (h : ℝ × UnitAddTorus (Fin d) → ℂ) (hh : Integrable h volume) :
    Integrable (fun z : ℝ × UnitAddTorus (Fin d) =>
      (Complex.exp (2 * Real.pi * Complex.I * ((z.1 * projection k v : ℝ) : ℂ)) * star (UnitAddTorus.mFourier k z.2)) * h z) volume := by
  refine hh.bdd_mul (c := 1) (Continuous.aestronglyMeasurable ?_)
    (Filter.Eventually.of_forall fun z => (norm_phase k _ _).le)
  exact (by fun_prop : Continuous fun z : ℝ × UnitAddTorus (Fin d) =>
      Complex.exp (2 * Real.pi * Complex.I * ((z.1 * projection k v : ℝ) : ℂ))).mul
    (continuous_star.comp ((UnitAddTorus.mFourier k).continuous.comp continuous_snd))

theorem T_op_kernel {d : ℕ} (S : Finset (Fin d → ℤ)) (w_x : (Fin d → ℤ) → ℂ) (w_t : ℝ → ℂ)
    (h : ℝ × UnitAddTorus (Fin d) → ℂ) (hh : Integrable h volume)
    (v : Fin d → ℝ) (x : UnitAddTorus (Fin d)) :
    T_op S w_x w_t h v x = ∫ z : ℝ × UnitAddTorus (Fin d), Qk S w_x w_t v x z * h z := by
  have hk (k : Fin d → ℤ) :
      𝓕 (fun t : ℝ => ∫ y : UnitAddTorus (Fin d), h (t, y) * star (UnitAddTorus.mFourier k y)) (-projection k v) =
      ∫ z : ℝ × UnitAddTorus (Fin d),
        (Complex.exp (2 * Real.pi * Complex.I * ((z.1 * projection k v : ℝ) : ℂ)) * star (UnitAddTorus.mFourier k z.2)) * h z := by
    have hi := phase_integrable k v h hh
    rw [Measure.volume_eq_prod] at hi ⊢
    rw [Real.fourier_real_eq_integral_exp_smul, integral_prod _ hi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [show ((-2 * Real.pi * t * -projection k v : ℝ) : ℂ) * Complex.I =
      2 * Real.pi * Complex.I * ((t * projection k v : ℝ) : ℂ) by push_cast; ring]
    ring
  unfold T_op
  simp only [hk]
  have hQ (z : ℝ × UnitAddTorus (Fin d)) : Qk S w_x w_t v x z * h z =
      ∑ k ∈ S, (w_x k * w_t (-projection k v) * UnitAddTorus.mFourier k x) *
        ((Complex.exp (2 * Real.pi * Complex.I * ((z.1 * projection k v : ℝ) : ℂ)) * star (UnitAddTorus.mFourier k z.2)) * h z) := by
    unfold Qk; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
  simp only [hQ]
  rw [integral_finset_sum S (fun k _ => (phase_integrable k v h hh).const_mul _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul]; ring

theorem Qk_eq_integral {d : ℕ} (S : Finset (Fin d → ℤ))
    (w_x : (Fin d → ℤ) → ℂ) (w_t : ℝ → ℂ)
    (K_t : 𝓢(ℝ, ℂ)) (hKt : ∀ τ, 𝓕 K_t τ = w_t τ)
    (K_x : UnitAddTorus (Fin d) → ℂ)
    (hKx_eq : ∀ z, K_x z = ∑ k ∈ S, w_x k * UnitAddTorus.mFourier k z)
    (v : Fin d → ℝ) (x : UnitAddTorus (Fin d)) (z : ℝ × UnitAddTorus (Fin d)) :
    Qk S w_x w_t v x z =
      ∫ u : ℝ, K_t u * K_x (x + (fun i => (((u + z.1) * v i : ℝ) : UnitAddCircle)) - z.2) := by
  obtain ⟨X, rfl⟩ := torus_lift x
  obtain ⟨t, y⟩ := z
  obtain ⟨Y, rfl⟩ := torus_lift y
  have hpr (k : Fin d → ℤ) (u : ℝ) : projection k (fun i => X i + (u + t) * v i - Y i) =
      projection k X + (u + t) * projection k v - projection k Y := by
    unfold projection
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hstar (k : Fin d → ℤ) : star (UnitAddTorus.mFourier k (fun i => (Y i : UnitAddCircle))) =
      Complex.exp (-(2 * Real.pi * Complex.I * (projection k Y : ℝ))) := by
    rw [mF_exp]
    change (starRingEnd ℂ) _ = _
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    ring
  have hmode (k : Fin d → ℤ) (u : ℝ) :
      UnitAddTorus.mFourier k ((fun i => (X i : UnitAddCircle)) + (fun i => (((u + t) * v i : ℝ) : UnitAddCircle)) -
        (fun i => (Y i : UnitAddCircle))) =
      Complex.exp (((-2 * Real.pi * u * -projection k v : ℝ) : ℂ) * Complex.I) *
        ((Complex.exp (2 * Real.pi * Complex.I * ((t * projection k v : ℝ) : ℂ)) *
          star (UnitAddTorus.mFourier k (fun i => (Y i : UnitAddCircle)))) *
          UnitAddTorus.mFourier k (fun i => (X i : UnitAddCircle))) := by
    have he : ((fun i => (X i : UnitAddCircle)) + (fun i => (((u + t) * v i : ℝ) : UnitAddCircle)) -
        (fun i => (Y i : UnitAddCircle)) : UnitAddTorus (Fin d)) =
        fun i => ((X i + (u + t) * v i - Y i : ℝ) : UnitAddCircle) := by
      funext i; simp only [Pi.add_apply, Pi.sub_apply, UnitAddCircle, AddCircle.coe_add, AddCircle.coe_sub]
    rw [he, hstar, mF_exp, mF_exp, hpr, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast; ring
  have hint (k : Fin d → ℤ) : Integrable (fun u : ℝ =>
      Complex.exp (((-2 * Real.pi * u * -projection k v : ℝ) : ℂ) * Complex.I) * K_t u) volume :=
    K_t.integrable.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun u => (Complex.norm_exp_ofReal_mul_I _).le)
  have hR (u : ℝ) : K_t u * K_x ((fun i => (X i : UnitAddCircle)) + (fun i => (((u + t) * v i : ℝ) : UnitAddCircle)) -
        (fun i => (Y i : UnitAddCircle))) =
      ∑ k ∈ S, (w_x k * ((Complex.exp (2 * Real.pi * Complex.I * ((t * projection k v : ℝ) : ℂ)) *
          star (UnitAddTorus.mFourier k (fun i => (Y i : UnitAddCircle)))) *
          UnitAddTorus.mFourier k (fun i => (X i : UnitAddCircle)))) *
        (Complex.exp (((-2 * Real.pi * u * -projection k v : ℝ) : ℂ) * Complex.I) * K_t u) := by
    rw [hKx_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hmode]; ring
  simp only [hR]
  rw [integral_finset_sum S (fun k _ => (hint k).const_mul _)]
  unfold Qk
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, ← hKt, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  ring

theorem Qk_L1 {d : ℕ} (S : Finset (Fin d → ℤ))
    (w_x : (Fin d → ℤ) → ℂ) (w_t : ℝ → ℂ)
    (K_t : 𝓢(ℝ, ℂ)) (hKt : ∀ τ, 𝓕 K_t τ = w_t τ)
    (K_x : UnitAddTorus (Fin d) → ℂ) (hKx_cont : Continuous K_x)
    (hKx_eq : ∀ z, K_x z = ∑ k ∈ S, w_x k * UnitAddTorus.mFourier k z)
    (v : Fin d → ℝ) (z : ℝ × UnitAddTorus (Fin d)) :
    ∫⁻ x : UnitAddTorus (Fin d), ‖Qk S w_x w_t v x z‖ₑ ≤
      (∫⁻ x : UnitAddTorus (Fin d), ‖K_x x‖ₑ) * ∫⁻ u : ℝ, ‖K_t u‖ₑ := by
  have hsh : Continuous (fun u : ℝ => ((fun i => (((u + z.1) * v i : ℝ) : UnitAddCircle)) : UnitAddTorus (Fin d))) :=
    continuous_pi fun i => (AddCircle.continuous_mk' _).comp ((continuous_id.add continuous_const).mul continuous_const)
  have hm : Measurable (fun q : UnitAddTorus (Fin d) × ℝ =>
      ‖K_t q.2‖ₑ * ‖K_x (q.1 + (fun i => (((q.2 + z.1) * v i : ℝ) : UnitAddCircle)) - z.2)‖ₑ) :=
    ((K_t.continuous.comp continuous_snd).enorm.measurable).mul
      ((hKx_cont.comp ((continuous_fst.add (hsh.comp continuous_snd)).sub continuous_const)).enorm.measurable)
  calc ∫⁻ x : UnitAddTorus (Fin d), ‖Qk S w_x w_t v x z‖ₑ
      ≤ ∫⁻ x : UnitAddTorus (Fin d), ∫⁻ u : ℝ,
          ‖K_t u‖ₑ * ‖K_x (x + (fun i => (((u + z.1) * v i : ℝ) : UnitAddCircle)) - z.2)‖ₑ := by
        refine lintegral_mono fun x => ?_
        rw [Qk_eq_integral S w_x w_t K_t hKt K_x hKx_eq v x z]
        refine (enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun u => ?_)
        rw [enorm_mul]
    _ = ∫⁻ u : ℝ, ∫⁻ x : UnitAddTorus (Fin d),
          ‖K_t u‖ₑ * ‖K_x (x + (fun i => (((u + z.1) * v i : ℝ) : UnitAddCircle)) - z.2)‖ₑ :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ u : ℝ, ‖K_t u‖ₑ * ∫⁻ x : UnitAddTorus (Fin d), ‖K_x x‖ₑ := by
        refine lintegral_congr fun u => ?_
        rw [lintegral_const_mul' _ _ enorm_ne_top]
        congr 1
        have h1 := lintegral_add_right_eq_self (μ := (volume : Measure (UnitAddTorus (Fin d)))) (fun x => ‖K_x x‖ₑ)
          ((fun i => (((u + z.1) * v i : ℝ) : UnitAddCircle)) - z.2)
        simpa only [add_sub_assoc] using h1
    _ = _ := by
        rw [lintegral_mul_const _ K_t.continuous.enorm.measurable, mul_comm]

/-- `L¹ → L^∞(v; L¹_x)` endpoint bound for `T_op`. -/
theorem T_op_L1_endpoint {d : ℕ} (S : Finset (Fin d → ℤ))
    (w_x : (Fin d → ℤ) → ℂ) (w_t : ℝ → ℂ)
    (K_t : 𝓢(ℝ, ℂ)) (hKt : ∀ τ, 𝓕 K_t τ = w_t τ)
    (K_x : UnitAddTorus (Fin d) → ℂ) (hKx_cont : Continuous K_x)
    (hKx_eq : ∀ z, K_x z = ∑ k ∈ S, w_x k * UnitAddTorus.mFourier k z)
    (h : ℝ × UnitAddTorus (Fin d) → ℂ) (hh : Integrable h volume)
    (v : Fin d → ℝ) :
    ∫⁻ x : UnitAddTorus (Fin d), ‖T_op S w_x w_t h v x‖ₑ ≤
      ((∫⁻ x : UnitAddTorus (Fin d), ‖K_x x‖ₑ) * ∫⁻ u : ℝ, ‖K_t u‖ₑ) *
        ∫⁻ z : ℝ × UnitAddTorus (Fin d), ‖h z‖ₑ := by
  have hm : AEMeasurable (fun q : UnitAddTorus (Fin d) × (ℝ × UnitAddTorus (Fin d)) =>
      ‖Qk S w_x w_t v q.1 q.2‖ₑ * ‖h q.2‖ₑ) (volume.prod volume) :=
    (Qk_continuous S w_x w_t v).enorm.measurable.aemeasurable.mul hh.aestronglyMeasurable.enorm.comp_snd
  calc ∫⁻ x : UnitAddTorus (Fin d), ‖T_op S w_x w_t h v x‖ₑ
      ≤ ∫⁻ x : UnitAddTorus (Fin d), ∫⁻ z : ℝ × UnitAddTorus (Fin d), ‖Qk S w_x w_t v x z‖ₑ * ‖h z‖ₑ := by
        refine lintegral_mono fun x => ?_
        rw [T_op_kernel S w_x w_t h hh v x]
        refine (enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun z => ?_)
        rw [enorm_mul]
    _ = ∫⁻ z : ℝ × UnitAddTorus (Fin d), ∫⁻ x : UnitAddTorus (Fin d), ‖Qk S w_x w_t v x z‖ₑ * ‖h z‖ₑ :=
        lintegral_lintegral_swap hm
    _ ≤ ∫⁻ z : ℝ × UnitAddTorus (Fin d),
          ((∫⁻ x : UnitAddTorus (Fin d), ‖K_x x‖ₑ) * ∫⁻ u : ℝ, ‖K_t u‖ₑ) * ‖h z‖ₑ := by
        refine lintegral_mono fun z => ?_
        rw [lintegral_mul_const' _ _ enorm_ne_top]
        exact mul_le_mul' (Qk_L1 S w_x w_t K_t hKt K_x hKx_cont hKx_eq v z) le_rfl
    _ = _ := lintegral_const_mul'' _ hh.aestronglyMeasurable.enorm

theorem Qk_bound {d : ℕ} (S : Finset (Fin d → ℤ)) (w_x : (Fin d → ℤ) → ℂ) (w_t : ℝ → ℂ)
    (v : Fin d → ℝ) (x : UnitAddTorus (Fin d)) (z : ℝ × UnitAddTorus (Fin d)) :
    ‖Qk S w_x w_t v x z‖ ≤ ∑ k ∈ S, ‖w_x k * w_t (-projection k v)‖ := by
  unfold Qk
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_mFourier, mul_one, norm_mul, norm_phase, mul_one]

theorem QkG_integrable {d : ℕ} (S : Finset (Fin d → ℤ)) (w_x : (Fin d → ℤ) → ℂ) (w_t : ℝ → ℂ)
    (G : ℝ × UnitAddTorus (Fin d) → ℂ) (hG : Integrable G volume)
    (v : Fin d → ℝ) (x : UnitAddTorus (Fin d)) :
    Integrable (fun z => Qk S w_x w_t v x z * G z) volume := by
  have hc : Continuous (fun z : ℝ × UnitAddTorus (Fin d) => Qk S w_x w_t v x z) := by
    unfold Qk
    refine continuous_finset_sum S fun k _ => ?_
    have h1 : Continuous (fun z : ℝ × UnitAddTorus (Fin d) =>
        Complex.exp (2 * Real.pi * Complex.I * ((z.1 * projection k v : ℝ) : ℂ))) := by fun_prop
    have h2 : Continuous (fun z : ℝ × UnitAddTorus (Fin d) => star (UnitAddTorus.mFourier k z.2)) :=
      continuous_star.comp ((UnitAddTorus.mFourier k).continuous.comp continuous_snd)
    exact (continuous_const.mul (h1.mul h2)).mul continuous_const
  exact hG.bdd_mul hc.aestronglyMeasurable (Filter.Eventually.of_forall fun z => Qk_bound S w_x w_t v x z)

set_option maxHeartbeats 1000000 in
/-- Pointwise countable decomposition over disjoint level sets. -/
theorem T_op_le_tsum {d : ℕ} (S : Finset (Fin d → ℤ)) (w_x : (Fin d → ℤ) → ℂ) (w_t : ℝ → ℂ)
    (G : ℝ × UnitAddTorus (Fin d) → ℂ) (hG : Integrable G volume)
    (E : ℤ → Set (ℝ × UnitAddTorus (Fin d))) (hE : ∀ l, MeasurableSet (E l))
    (hdisj : Pairwise (Function.onFun Disjoint E)) (hcov : ∀ z, G z ≠ 0 → ∃ l, z ∈ E l)
    (v : Fin d → ℝ) (x : UnitAddTorus (Fin d)) :
    ‖T_op S w_x w_t G v x‖ₑ ≤ ∑' l, ‖T_op S w_x w_t ((E l).indicator G) v x‖ₑ := by
  let H : ℝ × UnitAddTorus (Fin d) → ℂ := fun z => Qk S w_x w_t v x z * G z
  have hH : Integrable H volume := QkG_integrable S w_x w_t G hG v x
  have hs := hasSum_integral_iUnion hE hdisj hH.integrableOn
  have h1 : (∫ z in ⋃ l, E l, H z) = T_op S w_x w_t G v x := by
    rw [T_op_kernel S w_x w_t G hG v x]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    have : G z = 0 := by_contra fun h => hz (mem_iUnion.mpr (hcov z h))
    dsimp only [H]; rw [this, mul_zero]
  have h2 (l : ℤ) : (∫ z in E l, H z) = T_op S w_x w_t ((E l).indicator G) v x := by
    rw [T_op_kernel S w_x w_t _ (hG.indicator (hE l)) v x, ← integral_indicator (hE l)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ E l
    · simp only [Set.indicator_of_mem hz, H]
    · simp only [Set.indicator_of_notMem hz, mul_zero]
  simp only [h1, h2] at hs
  rw [← hs.tsum_eq]
  exact enorm_tsum_le_tsum_enorm

theorem mode_L1 {d : ℕ} (k : Fin d → ℤ) (h : ℝ × UnitAddTorus (Fin d) → ℂ) (hh : Integrable h volume) :
    Integrable (fun t : ℝ => ∫ y : UnitAddTorus (Fin d), h (t, y) * star (UnitAddTorus.mFourier k y)) volume := by
  have hprod : Integrable (fun z : ℝ × UnitAddTorus (Fin d) => h z * star (UnitAddTorus.mFourier k z.2)) volume :=
    hh.norm.mono' (hh.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)))
      (Filter.Eventually.of_forall fun z => by rw [norm_mul, norm_star, norm_mFourier, mul_one])
  exact hprod.integral_prod_left

theorem mode_L2 {d' : ℕ} (k : Fin (d' + 1) → ℤ) (h : ℝ × UnitAddTorus (Fin (d' + 1)) → ℂ)
    (hh_L1 : Integrable h volume) (hh_meas : StronglyMeasurable h) (hh_L2 : MemLp h 2 volume) :
    MemLp (fun t : ℝ => ∫ y : UnitAddTorus (Fin (d' + 1)), h (t, y) * star (UnitAddTorus.mFourier k y)) 2 volume := by
    refine ⟨(mode_L1 k h hh_L1).aestronglyMeasurable, ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hpt (t : ℝ) : ‖∫ y : UnitAddTorus (Fin (d' + 1)), h (t, y) * star (UnitAddTorus.mFourier k y)‖ₑ ^ (2 : ℝ) ≤ ∫⁻ y : UnitAddTorus (Fin (d' + 1)), ‖h (t, y)‖ₑ ^ (2 : ℝ) := by
      have h1 : ‖∫ y : UnitAddTorus (Fin (d' + 1)), h (t, y) * star (UnitAddTorus.mFourier k y)‖ₑ ≤ ∫⁻ y : UnitAddTorus (Fin (d' + 1)), ‖h (t, y)‖ₑ := by
        calc ‖∫ y : UnitAddTorus (Fin (d' + 1)), h (t, y) * star (UnitAddTorus.mFourier k y)‖ₑ ≤ ∫⁻ y, ‖h (t, y) * star (UnitAddTorus.mFourier k y)‖ₑ :=
              enorm_integral_le_lintegral_enorm _
          _ = ∫⁻ y, ‖h (t, y)‖ₑ := by
              refine lintegral_congr fun y => ?_
              have hone : ‖star (UnitAddTorus.mFourier k y)‖ₑ = 1 := by
                rw [← ofReal_norm, norm_star, norm_mFourier, ENNReal.ofReal_one]
              rw [enorm_mul, hone, mul_one]
      have hmy : StronglyMeasurable (fun y : UnitAddTorus (Fin (d' + 1)) => h (t, y)) :=
        hh_meas.comp_measurable (measurable_const.prodMk measurable_id)
      have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure (UnitAddTorus (Fin (d' + 1))))
        (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩ : (2 : ℝ).HolderConjugate 2)
        (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable hmy.enorm.aemeasurable
      simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, measure_univ] at h2
      have h3 := ENNReal.rpow_le_rpow (h1.trans h2) (by norm_num : (0 : ℝ) ≤ 2)
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at h3
    calc ∫⁻ t : ℝ, ‖∫ y : UnitAddTorus (Fin (d' + 1)), h (t, y) * star (UnitAddTorus.mFourier k y)‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ t : ℝ, ∫⁻ y : UnitAddTorus (Fin (d' + 1)), ‖h (t, y)‖ₑ ^ (2 : ℝ) := lintegral_mono hpt
      _ = ∫⁻ z : ℝ × UnitAddTorus (Fin (d' + 1)), ‖h z‖ₑ ^ (2 : ℝ) :=
          (lintegral_prod _ (hh_meas.enorm.pow_const (2 : ℝ)).aemeasurable).symm
      _ < ⊤ := by
          have := hh_L2.eLpNorm_lt_top
          rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)] at this
          simpa only [ENNReal.toReal_ofNat] using this

set_option maxHeartbeats 1000000 in
theorem mode_slice {d' : ℕ} (n : ℤ) (j : ℕ) (S : Finset (Fin (d' + 1) → ℤ))
    (w_x : (Fin (d' + 1) → ℤ) → ℂ) (w_t : ℝ → ℂ) (hwx_bd : ∀ k ∈ S, ‖w_x k‖ ≤ 2)
    (hwx_supp : ∀ k ∈ S, w_x k ≠ 0 → ∃ m : Fin (d' + 1), (2 : ℝ) ^ ((j : ℤ) - 2) ≤ |(k m : ℝ)|)
    (hwt_cont : Continuous w_t) (hwt_bd : ∀ τ, ‖w_t τ‖ ≤ 2)
    (hmode : (Fin (d' + 1) → ℤ) → ℝ → ℂ) (hmode_L1 : ∀ k, Integrable (hmode k) volume)
    (hmode_L2 : ∀ k, MemLp (hmode k) 2 volume) (R_h : ℝ) (hRh : 0 < R_h)
    (hmode_supp : ∀ k t, R_h ≤ |t| → hmode k t = 0) (k : Fin (d' + 1) → ℤ) (hkS : k ∈ S) :
      ∫⁻ v : Fin (d' + 1) → ℝ,
        ENNReal.ofReal (‖w_x k * w_t (-projection k v) * 𝓕 (hmode k) (-projection k v)‖ ^ 2)
        ∂(shellMeasure (d' + 1) n) ≤
      ENNReal.ofReal (64 * (4 : ℝ) ^ d' * (2 : ℝ) ^ (-(n + (j : ℤ)))) *
        ∫⁻ t : ℝ, ENNReal.ofReal (‖hmode k t‖ ^ 2) := by
    by_cases hwx0 : w_x k = 0
    · simp [hwx0]
    obtain ⟨m, hm⟩ := hwx_supp k hkS hwx0
    have hkm0 : k m ≠ 0 := by
      intro hz; rw [hz, Int.cast_zero, abs_zero] at hm
      exact not_lt_of_ge hm (zpow_pos zero_lt_two _)
    have hwx_le : ‖w_x k‖ ^ 2 ≤ 4 := by
      have := hwx_bd k hkS; nlinarith [norm_nonneg (w_x k)]
    have hpt_v (v : Fin (d' + 1) → ℝ) :
        ENNReal.ofReal (‖w_x k * w_t (-projection k v) * 𝓕 (hmode k) (-projection k v)‖ ^ 2) ≤
          ENNReal.ofReal 4 * ENNReal.ofReal (‖w_t (-projection k v) * 𝓕 (hmode k) (-projection k v)‖ ^ 2) := by
      rw [← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_assoc, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right hwx_le (sq_nonneg _)
    have hF_meas : Measurable (fun τ : ℝ => ENNReal.ofReal (‖w_t τ * 𝓕 (hmode k) τ‖ ^ 2)) :=
      ENNReal.continuous_ofReal.measurable.comp
        (((hwt_cont.mul (CFI (hmode_L1 k))).norm.pow 2).measurable)
    have hproj_eq (v : Fin (d' + 1) → ℝ) : -projection k v = ∑ r : Fin (d' + 1), -(k r : ℝ) * v r := by
      simp [projection, neg_mul, Finset.sum_neg_distrib]
    have hslice := cube_slice d' m (fun r => -(k r : ℝ))
      (neg_ne_zero.mpr (by exact_mod_cast hkm0)) ((2 : ℝ) ^ (n + 1 : ℤ))
      (fun τ : ℝ => ENNReal.ofReal (‖w_t τ * 𝓕 (hmode k) τ‖ ^ 2)) hF_meas
    have hcut := fourier_cutoff_L2_le hwt_bd (hmode k) (hmode_L2 k) R_h hRh (hmode_supp k)
    calc ∫⁻ v : Fin (d' + 1) → ℝ,
            ENNReal.ofReal (‖w_x k * w_t (-projection k v) * 𝓕 (hmode k) (-projection k v)‖ ^ 2)
            ∂(shellMeasure (d' + 1) n)
        ≤ ENNReal.ofReal ((2 : ℝ) ^ (-((d' + 1 : ℕ) : ℤ) * n)) *
            (ENNReal.ofReal 4 *
              ∫⁻ v in Icc (fun _ => -(2 : ℝ) ^ (n + 1 : ℤ)) (fun _ => (2 : ℝ) ^ (n + 1 : ℤ)),
                ENNReal.ofReal (‖w_t (-projection k v) * 𝓕 (hmode k) (-projection k v)‖ ^ 2)) := by
          dsimp [shellMeasure]
          rw [lintegral_smul_measure, smul_eq_mul]
          refine mul_le_mul' le_rfl ?_
          calc ∫⁻ v in velShell (d' + 1) n,
                  ENNReal.ofReal (‖w_x k * w_t (-projection k v) * 𝓕 (hmode k) (-projection k v)‖ ^ 2)
              ≤ ∫⁻ v in velShell (d' + 1) n,
                  ENNReal.ofReal 4 * ENNReal.ofReal (‖w_t (-projection k v) * 𝓕 (hmode k) (-projection k v)‖ ^ 2) :=
                lintegral_mono hpt_v
            _ = ENNReal.ofReal 4 * ∫⁻ v in velShell (d' + 1) n,
                  ENNReal.ofReal (‖w_t (-projection k v) * 𝓕 (hmode k) (-projection k v)‖ ^ 2) :=
                lintegral_const_mul _ (hF_meas.comp (by unfold projection; fun_prop))
            _ ≤ ENNReal.ofReal 4 *
                  ∫⁻ v in Icc (fun _ => -(2 : ℝ) ^ (n + 1 : ℤ)) (fun _ => (2 : ℝ) ^ (n + 1 : ℤ)),
                    ENNReal.ofReal (‖w_t (-projection k v) * 𝓕 (hmode k) (-projection k v)‖ ^ 2) :=
                mul_le_mul' le_rfl (lintegral_mono_set (velShell_subset_cube (d' + 1) n))
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-((d' + 1 : ℕ) : ℤ) * n)) *
            (ENNReal.ofReal 4 *
              (ENNReal.ofReal (2 * (2 : ℝ) ^ (n + 1 : ℤ)) ^ d' *
                (ENNReal.ofReal |(-(k m : ℝ))⁻¹| *
                  (ENNReal.ofReal (2 ^ 2) * ∫⁻ t : ℝ, ENNReal.ofReal (‖hmode k t‖ ^ 2))))) := by
          simp_rw [hproj_eq]
          refine mul_le_mul' le_rfl (mul_le_mul' le_rfl (hslice.trans ?_))
          exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hcut)
      _ ≤ ENNReal.ofReal (64 * (4 : ℝ) ^ d' * (2 : ℝ) ^ (-(n + (j : ℤ)))) *
            ∫⁻ t : ℝ, ENNReal.ofReal (‖hmode k t‖ ^ 2) := by
          have hkm_inv : |(-(k m : ℝ))⁻¹| ≤ (2 : ℝ) ^ (-((j : ℤ) - 2)) := by
            rw [inv_neg, abs_neg, abs_inv, zpow_neg]
            exact inv_anti₀ (zpow_pos zero_lt_two _) hm
          have h2R : 2 * (2 : ℝ) ^ (n + 1 : ℤ) = 4 * (2 : ℝ) ^ n := by
            rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
          rw [h2R, ← ENNReal.ofReal_pow (by positivity)]
          have hmul_all :
              ENNReal.ofReal ((2 : ℝ) ^ (-((d' + 1 : ℕ) : ℤ) * n)) *
              (ENNReal.ofReal 4 * (ENNReal.ofReal ((4 * (2 : ℝ) ^ n) ^ d') *
                (ENNReal.ofReal |(-(k m : ℝ))⁻¹| * (ENNReal.ofReal (2 ^ 2) * ∫⁻ t : ℝ, ENNReal.ofReal (‖hmode k t‖ ^ 2))))) =
              ENNReal.ofReal ((2 : ℝ) ^ (-((d' + 1 : ℕ) : ℤ) * n) * 4 * (4 * (2 : ℝ) ^ n) ^ d' * |(-(k m : ℝ))⁻¹| * 4) *
                ∫⁻ t : ℝ, ENNReal.ofReal (‖hmode k t‖ ^ 2) := by
            rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
            simp_rw [← mul_assoc]
            congr 1
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          rw [hmul_all]
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
          have hbound_real :
              (2 : ℝ) ^ (-((d' + 1 : ℕ) : ℤ) * n) * 4 * (4 * (2 : ℝ) ^ n) ^ d' * |(-(k m : ℝ))⁻¹| * 4 ≤
              (2 : ℝ) ^ (-((d' + 1 : ℕ) : ℤ) * n) * 4 * (4 * (2 : ℝ) ^ n) ^ d' * (2 : ℝ) ^ (-((j : ℤ) - 2)) * 4 := by
            gcongr
          refine hbound_real.trans_eq ?_
          rw [mul_pow, ← zpow_natCast ((2 : ℝ) ^ n) d', ← zpow_mul]
          have hpow_comb :
              (2 : ℝ) ^ (-((d' + 1 : ℕ) : ℤ) * n) * (2 : ℝ) ^ (n * (d' : ℤ)) * (2 : ℝ) ^ (-((j : ℤ) - 2)) =
              4 * (2 : ℝ) ^ (-(n + (j : ℤ))) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            have hexp : -((d' + 1 : ℕ) : ℤ) * n + n * (d' : ℤ) + -((j : ℤ) - 2) = 2 + -(n + (j : ℤ)) := by
              push_cast; ring
            rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
          calc (2 : ℝ) ^ (-((d' + 1 : ℕ) : ℤ) * n) * 4 * ((4 : ℝ) ^ d' * (2 : ℝ) ^ (n * (d' : ℤ))) *
                (2 : ℝ) ^ (-((j : ℤ) - 2)) * 4
              = 16 * (4 : ℝ) ^ d' * ((2 : ℝ) ^ (-((d' + 1 : ℕ) : ℤ) * n) *
                (2 : ℝ) ^ (n * (d' : ℤ)) * (2 : ℝ) ^ (-((j : ℤ) - 2))) := by ring
            _ = 16 * (4 : ℝ) ^ d' * (4 * (2 : ℝ) ^ (-(n + (j : ℤ)))) := by rw [hpow_comb]
            _ = 64 * (4 : ℝ) ^ d' * (2 : ℝ) ^ (-(n + (j : ℤ))) := by ring

set_option maxHeartbeats 2000000 in
theorem T_op_L2_endpoint {d' : ℕ} (n : ℤ) (j : ℕ)
    (S : Finset (Fin (d' + 1) → ℤ))
    (w_x : (Fin (d' + 1) → ℤ) → ℂ) (w_t : ℝ → ℂ)
    (hwx_bd : ∀ k ∈ S, ‖w_x k‖ ≤ 2)
    (hwx_supp : ∀ k ∈ S, w_x k ≠ 0 → ∃ m : Fin (d' + 1), (2 : ℝ) ^ ((j : ℤ) - 2) ≤ |(k m : ℝ)|)
    (hwt_cont : Continuous w_t) (hwt_bd : ∀ τ, ‖w_t τ‖ ≤ 2)
    (h : ℝ × UnitAddTorus (Fin (d' + 1)) → ℂ)
    (hh_meas : StronglyMeasurable h)
    (hh_L2 : MemLp h 2 volume) (R_h : ℝ) (hRh : 0 < R_h)
    (hh_supp : ∀ t y, R_h ≤ |t| → h (t, y) = 0) :
    ∫⁻ v : Fin (d' + 1) → ℝ, (∫⁻ x : UnitAddTorus (Fin (d' + 1)),
        ENNReal.ofReal (‖T_op S w_x w_t h v x‖ ^ 2)) ∂(shellMeasure (d' + 1) n) ≤
      ENNReal.ofReal (64 * (4 : ℝ) ^ d' * (2 : ℝ) ^ (-(n + (j : ℤ)))) *
        ∫⁻ z : ℝ × UnitAddTorus (Fin (d' + 1)), ENNReal.ofReal (‖h z‖ ^ 2) := by
  let hmode (k : Fin (d' + 1) → ℤ) (t : ℝ) : ℂ :=
    ∫ y : UnitAddTorus (Fin (d' + 1)), h (t, y) * star (UnitAddTorus.mFourier k y)
  -- Step 1: Parseval in x for every fixed v
  have hparseval (v : Fin (d' + 1) → ℝ) :
      ∫⁻ x : UnitAddTorus (Fin (d' + 1)), ENNReal.ofReal (‖T_op S w_x w_t h v x‖ ^ 2) =
        ∑ k ∈ S, ENNReal.ofReal (‖w_x k * w_t (-projection k v) * 𝓕 (hmode k) (-projection k v)‖ ^ 2) := by
    have hc : Continuous (fun x : UnitAddTorus (Fin (d' + 1)) => ‖T_op S w_x w_t h v x‖ ^ 2) := by
      unfold T_op; fun_prop
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Filter.Eventually.of_forall fun _ => sq_nonneg _),
      show (∫ x, ‖T_op S w_x w_t h v x‖ ^ 2) =
        ∑ k ∈ S, ‖w_x k * w_t (-projection k v) * 𝓕 (hmode k) (-projection k v)‖ ^ 2 from
        finite_mode_parseval S (fun k => w_x k * w_t (-projection k v) * 𝓕 (hmode k) (-projection k v)),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  simp_rw [hparseval]
  -- Integrability of h (from L² + compact time support)
  have hh_L1 : Integrable h volume := by
    refine integrable_of_L2_supp hh_L2 (K := Icc (-R_h) R_h ×ˢ univ) (measurableSet_Icc.prod MeasurableSet.univ) ?_ ?_
    · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    · intro z hz
      refine hh_supp z.1 z.2 ?_
      by_contra hlt
      exact hz ⟨abs_le.mp (not_le.mp hlt).le, mem_univ _⟩
  have hmode_L1 (k : Fin (d' + 1) → ℤ) : Integrable (hmode k) volume := mode_L1 k h hh_L1
  have hmode_supp (k : Fin (d' + 1) → ℤ) (t : ℝ) (ht : R_h ≤ |t|) : hmode k t = 0 := by
    dsimp [hmode]
    simp_rw [hh_supp t _ ht, zero_mul, integral_zero]
  have hmode_L2 (k : Fin (d' + 1) → ℤ) : MemLp (hmode k) 2 volume := mode_L2 k h hh_L1 hh_meas hh_L2
  -- Step 2: Pull sum over k ∈ S outside shellMeasure integral
  rw [lintegral_finset_sum S fun k _ => by
    have hp : Continuous (fun v : Fin (d' + 1) → ℝ => -projection k v) := by unfold projection; fun_prop
    exact ENNReal.continuous_ofReal.measurable.comp
      ((((continuous_const.mul (hwt_cont.comp hp)).mul
        ((CFI (hmode_L1 k)).comp hp)).norm.pow 2).measurable)]
  -- Step 3: For each k ∈ S, apply cube_slice + fourier_cutoff_L2_le
  have hk_bound (k : Fin (d' + 1) → ℤ) (hkS : k ∈ S) :
      ∫⁻ v : Fin (d' + 1) → ℝ,
        ENNReal.ofReal (‖w_x k * w_t (-projection k v) * 𝓕 (hmode k) (-projection k v)‖ ^ 2)
        ∂(shellMeasure (d' + 1) n) ≤
      ENNReal.ofReal (64 * (4 : ℝ) ^ d' * (2 : ℝ) ^ (-(n + (j : ℤ)))) *
        ∫⁻ t : ℝ, ENNReal.ofReal (‖hmode k t‖ ^ 2) :=
    mode_slice n j S w_x w_t hwx_bd hwx_supp hwt_cont hwt_bd hmode hmode_L1 hmode_L2 R_h hRh hmode_supp k hkS
  -- Step 4: Sum over k ∈ S and apply Bessel's inequality for each t
  calc ∑ k ∈ S, ∫⁻ v : Fin (d' + 1) → ℝ,
          ENNReal.ofReal (‖w_x k * w_t (-projection k v) * 𝓕 (hmode k) (-projection k v)‖ ^ 2)
          ∂(shellMeasure (d' + 1) n)
      ≤ ∑ k ∈ S, ENNReal.ofReal (64 * (4 : ℝ) ^ d' * (2 : ℝ) ^ (-(n + (j : ℤ)))) *
          ∫⁻ t : ℝ, ENNReal.ofReal (‖hmode k t‖ ^ 2) := Finset.sum_le_sum hk_bound
    _ = ENNReal.ofReal (64 * (4 : ℝ) ^ d' * (2 : ℝ) ^ (-(n + (j : ℤ)))) *
          ∫⁻ t : ℝ, ∑ k ∈ S, ENNReal.ofReal (‖hmode k t‖ ^ 2) := by
        rw [← Finset.mul_sum]
        congr 1
        refine (lintegral_finset_sum' S fun k _ => ?_).symm
        exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable
            ((hmode_L1 k).aestronglyMeasurable.norm.aemeasurable.pow_const 2)
    _ ≤ ENNReal.ofReal (64 * (4 : ℝ) ^ d' * (2 : ℝ) ^ (-(n + (j : ℤ)))) *
          ∫⁻ z : ℝ × UnitAddTorus (Fin (d' + 1)), ENNReal.ofReal (‖h z‖ ^ 2) := by
        refine mul_le_mul' le_rfl ?_
        have hsm : Measurable (fun z : ℝ × UnitAddTorus (Fin (d' + 1)) => ENNReal.ofReal (‖h z‖ ^ 2)) :=
          ENNReal.continuous_ofReal.measurable.comp (hh_meas.norm.measurable.pow_const 2)
        refine le_of_le_of_eq ?_ (lintegral_prod _ hsm.aemeasurable).symm
        -- For a.e. t, h(t, ·) ∈ L²(UnitAddTorus) so Bessel applies
        have hae_L2 : ∀ᵐ t : ℝ, MemLp (fun y : UnitAddTorus (Fin (d' + 1)) => h (t, y)) 2 volume := by
          have hfin : ∀ᵐ t : ℝ, ∫⁻ y : UnitAddTorus (Fin (d' + 1)), ‖h (t, y)‖ₑ ^ (2 : ℝ) ≠ ⊤ := by
            have hint2 : ∫⁻ t : ℝ, ∫⁻ y : UnitAddTorus (Fin (d' + 1)), ‖h (t, y)‖ₑ ^ (2 : ℝ) < ⊤ := by
              rw [← lintegral_prod _ (hh_meas.enorm.pow_const (2 : ℝ)).aemeasurable]
              have := hh_L2.eLpNorm_lt_top
              rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)] at this
              simp only [ENNReal.toReal_ofNat] at this
              exact this
            exact (ae_lt_top ((hh_meas.enorm.pow_const (2 : ℝ)).lintegral_prod_right') hint2.ne).mono
              fun t ht => ht.ne
          filter_upwards [hfin] with t ht
          refine ⟨(hh_meas.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
          rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
          simpa only [ENNReal.toReal_ofNat] using lt_top_iff_ne_top.mpr ht
        refine lintegral_mono_ae ?_
        filter_upwards [hae_L2] with t ht
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
          ← ofReal_integral_eq_lintegral_ofReal (ht.integrable_norm_pow (by decide))
            (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (finite_mode_bessel S (fun y => h (t, y)) ht)

theorem shell_Lp_mono {d : ℕ} (n : ℤ) {a' r' : ℝ} (ha' : 0 < a') (har : a' < r')
    (F : (Fin d → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ v, F v ^ a' ∂(shellMeasure d n)) ^ (1 / a') ≤
      ENNReal.ofReal (((4 : ℝ) ^ d) ^ (1 / a' - 1 / r')) *
        (∫⁻ v, F v ^ r' ∂(shellMeasure d n)) ^ (1 / r') := by
  have hr' : 0 < r' := lt_trans ha' har
  let p := r' / a'
  let q := p / (p - 1)
  have hp1 : 1 < p := (one_lt_div ha').mpr har
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    exact ⟨hp1, by dsimp [q]; field_simp [(lt_trans zero_lt_one hp1).ne', (sub_pos.mpr hp1).ne']; ring⟩
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (shellMeasure d n) hpq
    (hF.pow_const a').aemeasurable (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const] at hhold
  have hpow_eq (v : Fin d → ℝ) : (F v ^ a') ^ p = F v ^ r' := by
    rw [← ENNReal.rpow_mul]; dsimp [p]; rw [mul_div_cancel₀ _ ha'.ne']
  simp_rw [hpow_eq] at hhold
  have h1 := ENNReal.rpow_le_rpow hhold (one_div_pos.mpr ha').le
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    mul_comm] at h1
  have he1 : 1 / p * (1 / a') = 1 / r' := by dsimp [p]; field_simp [ha'.ne', hr'.ne']
  have he2 : 1 / q * (1 / a') = 1 / a' - 1 / r' := by
    have hp0 : 0 < p := lt_trans zero_lt_one hp1
    have hp1' : 0 < p - 1 := sub_pos.mpr hp1
    have hq_inv : 1 / q = 1 - 1 / p := by dsimp [q]; field_simp [hp0.ne', hp1'.ne']
    rw [hq_inv, sub_mul, one_mul, he1]
  rw [he1, he2, one_mul] at h1
  refine h1.trans (mul_le_mul' ?_ le_rfl)
  have hsub_nn : 0 ≤ 1 / a' - 1 / r' := sub_nonneg.mpr ((one_div_le_one_div hr' ha').mpr har.le)
  calc (shellMeasure d n univ) ^ (1 / a' - 1 / r')
      ≤ (ENNReal.ofReal ((4 : ℝ) ^ d)) ^ (1 / a' - 1 / r') :=
        ENNReal.rpow_le_rpow (shellMeasure_univ_le d n) hsub_nn
    _ = ENNReal.ofReal (((4 : ℝ) ^ d) ^ (1 / a' - 1 / r')) :=
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hsub_nn

end OMA.P_arxiv_2606_29993_c2_Top

open OMA.P_arxiv_2606_29993_c2_Dyadic OMA.P_arxiv_2606_29993_c2_Analytic
/-!
### Assembly of H3 (`weighted_xray_from_blocks`)

This section assumes `dyadic_kernels.lean` and `analytic_steps.lean` are in scope
along with `OMA.P_arxiv_2606_29993_c2_Base`.
-/

section H3Assembly

open MeasureTheory Set Function OMA.S_arxiv_2606_29993_c2 OMA.P_arxiv_2606_29993_c2_Base
open scoped ENNReal FourierTransform Real SchwartzMap BigOperators

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs (AddCircle.haarAddCircle : Measure UnitAddCircle).IsAddHaarMeasure
local instance : (volume : Measure UnitAddCircle).IsNegInvariant :=
  inferInstanceAs (Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts UnitAddCircle)).IsNegInvariant
local instance (d : ℕ) : (volume : Measure (UnitAddTorus (Fin d))).IsAddLeftInvariant :=
  inferInstanceAs (Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle))).IsAddLeftInvariant
local instance (d : ℕ) : (volume : Measure (UnitAddTorus (Fin d))).IsAddRightInvariant :=
  inferInstance
local instance (d : ℕ) : (volume : Measure (UnitAddTorus (Fin d))).IsNegInvariant :=
  inferInstanceAs (Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle))).IsNegInvariant
local instance (d : ℕ) : SigmaFinite (torusMeasure d) := by
  unfold torusMeasure; infer_instance

private theorem velShell_abs_le {d : ℕ} {n : ℤ} {v : Space d} (hv : v ∈ velShell d n) (i : Fin d) :
    |v i| ≤ (2 : ℝ) ^ (n + 1 : ℤ) := by
  refine le_trans ?_ hv.2.le
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => v i ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ i))

local instance shellMeasure_finite (d : ℕ) (n : ℤ) : IsFiniteMeasure (shellMeasure d n) := by
  refine ⟨?_⟩
  rw [shellMeasure, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have hsub : velShell d n ⊆ Metric.closedBall (0 : Space d) ((2 : ℝ) ^ (n + 1 : ℤ)) := by
    intro v hv
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (zpow_pos two_pos _).le]
    exact fun i => velShell_abs_le hv i
  exact (measure_mono hsub).trans_lt measure_closedBall_lt_top

private theorem character_eq_mFourier {d : ℕ} (k : Fin d → ℤ) (x : Space d) :
    character k x = UnitAddTorus.mFourier k (fun i => (x i : UnitAddCircle)) := by
  unfold character projection
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, UnitAddCircle,
    fourier_coe_apply, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  push_cast
  ring_nf

private theorem torusBox_ae_eq_Ioc (d : ℕ) :
    {x : Space d | ∀ i, 0 ≤ x i ∧ x i < 1} =ᵐ[volume] {x : Space d | ∀ i, x i ∈ Ioc (0 : ℝ) 1} := by
  have h1 : {x : Space d | ∀ i, 0 ≤ x i ∧ x i < 1} = univ.pi (fun _ => Ico (0 : ℝ) 1) := by
    ext x; simp [mem_pi]
  have h2 : {x : Space d | ∀ i, x i ∈ Ioc (0 : ℝ) 1} = univ.pi (fun _ => Ioc (0 : ℝ) 1) := by
    ext x; simp [mem_pi]
  rw [h1, h2, volume_pi]
  exact Measure.univ_pi_Ico_ae_eq_Icc.trans Measure.univ_pi_Ioc_ae_eq_Icc.symm

private theorem torusMeasure_lintegral_eq (d : ℕ) (g : UnitAddTorus (Fin d) → ℝ≥0∞) :
    (∫⁻ x : Space d, g (fun i => (x i : UnitAddCircle)) ∂torusMeasure d) =
      ∫⁻ x : UnitAddTorus (Fin d), g x := by
  rw [torusMeasure, setLIntegral_congr (torusBox_ae_eq_Ioc d)]
  simpa using (UnitAddTorus.lintegral_preimage g 0).symm

private theorem torusMeasure_prod_lintegral_eq (d : ℕ) (g : ℝ × UnitAddTorus (Fin d) → ℝ≥0∞)
    (hg : Measurable g) :
    (∫⁻ z : ℝ × Space d, g (z.1, fun i => (z.2 i : UnitAddCircle))
        ∂((volume : Measure ℝ).prod (torusMeasure d))) =
      ∫⁻ z : ℝ × UnitAddTorus (Fin d), g z := by
  have hm : Measurable (fun z : ℝ × Space d => g (z.1, fun i => (z.2 i : UnitAddCircle))) :=
    hg.comp (measurable_fst.prodMk (measurable_pi_lambda _ fun i =>
      (AddCircle.continuous_mk' (1 : ℝ)).measurable.comp ((measurable_pi_apply i).comp measurable_snd)))
  rw [lintegral_prod _ hm.aemeasurable, Measure.volume_eq_prod, lintegral_prod _ hg.aemeasurable]
  refine lintegral_congr fun t => ?_
  exact torusMeasure_lintegral_eq d (fun x => g (t, x))

private theorem interpolation_exponent (d p a : ℝ) (hd : 2 ≤ d) (hp : 2 < p)
    (ha : p / (p - 1) < a) :
    ∃ r : ℝ, p / (p - 1) < r ∧ r < 2 ∧ r < a ∧
      1 - (d + 1) / (d * p) < 1 / r := by
  have hd0 : 0 < d := by linarith
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hq0 : 0 < p / (p - 1) := div_pos hp0 hp1
  have hq2 : p / (p - 1) < 2 := (div_lt_iff₀ hp1).2 (by linarith)
  have hstep : 1 - (d + 1) / (d * p) < 1 / (p / (p - 1)) := by
    rw [one_div_div]
    have hshift : (d + 1) / (d * p) = 1 / p + 1 / (d * p) := by field_simp [hd0.ne', hp0.ne']
    rw [hshift]
    have hcanon : (p - 1) / p = 1 - 1 / p := by field_simp [hp0.ne']
    rw [hcanon]
    linarith [one_div_pos.mpr (mul_pos hd0 hp0)]
  have hc : ContinuousAt (fun x : ℝ => 1 / x) (p / (p - 1)) :=
    continuousAt_const.div continuousAt_id hq0.ne'
  have hev : ∀ᶠ r in nhds (p / (p - 1)), 1 - (d + 1) / (d * p) < 1 / r :=
    continuousAt_const.eventually_lt hc hstep
  have hsmall : ∀ᶠ r in nhds (p / (p - 1)), r < 2 ∧ r < a :=
    (continuousAt_id.eventually_lt continuousAt_const hq2).and
      (continuousAt_id.eventually_lt continuousAt_const ha)
  have hside : ∀ᶠ r in nhdsWithin (p / (p - 1)) (Set.Ioi (p / (p - 1))), p / (p - 1) < r := self_mem_nhdsWithin
  have hnear : ∀ᶠ r in nhdsWithin (p / (p - 1)) (Set.Ioi (p / (p - 1))),
      (p / (p - 1) < r) ∧ (1 - (d + 1) / (d * p) < 1 / r) ∧ r < 2 ∧ r < a :=
    hside.and (eventually_nhdsWithin_of_eventually_nhds (hev.and hsmall))
  obtain ⟨r, hgt, hrec, htwo, ha'⟩ := hnear.exists
  exact ⟨r, hgt, htwo, ha', hrec⟩

private theorem shell_exponents (d p r b' i j n : ℝ) (hd : 0 < d) (hp : p ≠ 0)
    (hb : 1 / b' = 1 - (d + 1) / (d * p)) :
    let delta := 1 - 1 / p - 1 / r
    n / p - (n + j) * (1 - 1 / r) + j * d * (1 / r - 1 / b') =
      -delta * (n - i + j) - delta * i - d * delta * j := by
  have hmul : d * (1 / b') = d - (d + 1) / p := by rw [hb]; field_simp [hd.ne', hp]
  dsimp
  calc _ = n / p - (n + j) * (1 - 1 / r) + j * (d * (1 / r) - d * (1 / b')) := by ring
    _ = _ := by rw [hmul]; ring

private theorem ae_projection_ne_zero {d : ℕ} (s : Finset (Fin d → ℤ))
    (hs0 : (0 : Fin d → ℤ) ∉ s) :
    ∀ᵐ v : Space d, ∀ k ∈ s, projection k v ≠ 0 := by
  have hsingle (k : Fin d → ℤ) (hk : k ≠ 0) : ∀ᵐ v : Space d, projection k v ≠ 0 := by
    let f : Space d →ₗ[ℝ] ℝ :=
      { toFun := projection k
        map_add' := fun u v => by simp [projection, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c u => by
          simp [projection, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring }
    have hne : LinearMap.ker f ≠ ⊤ := by
      intro htop
      have hex : ∃ m : Fin d, k m ≠ 0 := by
        by_contra hall; push_neg at hall; exact hk (funext hall)
      obtain ⟨m, hm⟩ := hex
      let e : Space d := fun i => if i = m then 1 else 0
      have hmem : e ∈ LinearMap.ker f := htop.symm ▸ Submodule.mem_top
      have hval : projection k e = (k m : ℝ) := by
        dsimp [projection, e]
        rw [Finset.sum_eq_single m]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ m) h
      have hzero : (k m : ℝ) = 0 := hval.symm.trans hmem
      exact hm (by exact_mod_cast hzero)
    have hmeas0 : volume (LinearMap.ker f : Set (Space d)) = 0 :=
      Measure.addHaar_submodule volume (LinearMap.ker f) hne
    rw [ae_iff]
    have hset : {v : Space d | ¬ projection k v ≠ 0} = (LinearMap.ker f : Set (Space d)) := by
      ext v
      exact ⟨fun h => not_not.mp h, fun h => not_not.mpr h⟩
    rw [hset]; exact hmeas0
  have hfin : ∀ᵐ v : Space d, ∀ k ∈ s, projection k v ≠ 0 := by
    refine (Filter.eventually_all_finset s).mpr fun k hk => ?_
    exact hsingle k (fun h0 => hs0 (h0 ▸ hk))
  exact hfin

private theorem velShell_pairwise_disjoint (d : ℕ) : Pairwise (Disjoint on velShell d) := by
  intro m n hne
  rw [Function.onFun, Set.disjoint_left]
  intro v hm hn
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : (2 : ℝ) ^ (m + 1 : ℤ) ≤ (2 : ℝ) ^ n := zpow_le_zpow_right₀ one_le_two (Int.add_one_le_iff.mpr hlt)
    linarith [hm.2, hn.1]
  · have h1 : (2 : ℝ) ^ (n + 1 : ℤ) ≤ (2 : ℝ) ^ m := zpow_le_zpow_right₀ one_le_two (Int.add_one_le_iff.mpr hgt)
    linarith [hn.2, hm.1]

private theorem velShell_iUnion_eq_compl_zero (d : ℕ) :
    (⋃ n : ℤ, velShell d n) = ({(0 : Space d)} : Set (Space d))ᶜ := by
  ext v; simp only [mem_iUnion, mem_compl_iff, mem_singleton_iff, velShell, mem_setOf_eq]
  constructor
  · rintro ⟨n, h1, _⟩ rfl
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, Real.sqrt_zero] at h1
    exact not_lt_of_ge h1 (zpow_pos zero_lt_two n)
  · intro hv
    have hpos : 0 < Real.sqrt (∑ m : Fin d, v m ^ 2) := by
      have hex : ∃ m : Fin d, v m ≠ 0 := by
        by_contra hall; push_neg at hall; exact hv (funext hall)
      obtain ⟨m, hm⟩ := hex
      have hsq : 0 < ∑ i : Fin d, v i ^ 2 :=
        lt_of_lt_of_le (sq_pos_of_ne_zero hm) (Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ m))
      exact Real.sqrt_pos.mpr hsq
    let n : ℤ := ⌊Real.log (Real.sqrt (∑ m, v m ^ 2)) / Real.log 2⌋
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    refine ⟨n, ?_, ?_⟩
    · have h1 : (n : ℝ) * Real.log 2 ≤ Real.log (Real.sqrt (∑ m, v m ^ 2)) :=
        (le_div_iff₀ hlog2).mp (Int.floor_le _)
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos zero_lt_two, ← Real.exp_log hpos]
      exact Real.exp_le_exp.mpr (by linarith)
    · have h2 : Real.log (Real.sqrt (∑ m, v m ^ 2)) < ((n : ℝ) + 1) * Real.log 2 :=
        (div_lt_iff₀ hlog2).mp (Int.lt_floor_add_one _)
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos zero_lt_two, ← Real.exp_log hpos]
      exact Real.exp_lt_exp.mpr (by push_cast; linarith)

private theorem four_mul_lt_two_pow (d : ℕ) : 4 * (d : ℝ) < (2 : ℝ) ^ ((d : ℤ) + 3) := by
  have hnat : 4 * d < 2 ^ (d + 3) := by
    induction d with
    | zero => norm_num
    | succ k ih =>
      rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ]
      have hge : 4 ≤ 2 ^ (k + 3) := by
        calc 4 ≤ 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  rw [show (d : ℤ) + 3 = ((d + 3 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  exact_mod_cast hnat

/-- Spatial Bernstein + real interpolation synthesis on a fixed velocity shell `n`.
Given `H_j : Space d → UnitAddTorus (Fin d) → ℂ` for `j < J` with `H_j(v, ·) = spaceKernelWide j * H_j(v, ·)`,
bounds `‖∑ j < J, H_j‖_{L^{a'}(ν_n; L^{b'}_x)}^q` by `C * ∑ j < J, (2^{j d (1/r - 1/b')} ‖H_j‖_{L^{a'}(ν_n; L^r_x)})^q`. -/
private theorem shell_spatial_synthesis
    (d : ℕ) (hd : 1 ≤ d) (r q a' b' : ℝ)
    (hr1 : 1 < r) (hq1 : 1 ≤ q) (hqa' : q ≤ a') (hqb' : q ≤ b') (hrb' : r < b') :
    ∃ C_sp : ℝ, 0 < C_sp ∧ ∀ (n : ℤ) (J : ℕ)
      (H : ℕ → Space d → UnitAddTorus (Fin d) → ℂ),
      (∀ j < J, Continuous (Function.uncurry (H j))) →
      (∀ j < J, ∀ v x, H j v x = ∫ y : UnitAddTorus (Fin d), spaceKernelWide j (x - y) * H j v y) →
      (positiveLp a' (fun v : Space d =>
        positiveLp b' (fun x : Space d =>
          ENNReal.ofReal ‖∑ j ∈ Finset.range J, H j v (fun i => (x i : UnitAddCircle))‖)
          (torusMeasure d)) (shellMeasure d n)) ^ q ≤
        ENNReal.ofReal C_sp *
          ∑ j ∈ Finset.range J,
            (ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * (d : ℝ) * (1 / r - 1 / b'))) *
              positiveLp a' (fun v : Space d =>
                positiveLp r (fun x : Space d =>
                  ENNReal.ofReal ‖H j v (fun i => (x i : UnitAddCircle))‖)
                  (torusMeasure d)) (shellMeasure d n)) ^ q := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr1
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have ha'0 : 0 < a' := lt_of_lt_of_le hq0 hqa'
  have hb'0 : 0 < b' := lt_trans hr0 hrb'
  -- Choose r < b_minus < b' < b_plus
  let b_minus : ℝ := (r + b') / 2
  let b_plus : ℝ := b' + 1
  have hrbm : r < b_minus := by dsimp [b_minus]; linarith
  have hbmb' : b_minus < b' := by dsimp [b_minus]; linarith
  have hb'bp : b' < b_plus := by dsimp [b_plus]; linarith
  have hbm1 : 1 ≤ b_minus := le_of_lt (lt_trans hr1 hrbm)
  have hbm0 : 0 < b_minus := lt_of_lt_of_le zero_lt_one hbm1
  have hbp0 : 0 < b_plus := lt_trans hb'0 hb'bp
  -- Bernstein convolution exponents σ_- and σ_+
  let σ_m : ℝ := 1 / (1 + 1 / b_minus - 1 / r)
  let σ_p : ℝ := 1 / (1 + 1 / b_plus - 1 / r)
  have hσm_den : 0 < 1 + 1 / b_minus - 1 / r := by
    have : 1 / r < 1 := (div_lt_one hr0).mpr hr1
    have : 0 < 1 / b_minus := one_div_pos.mpr hbm0
    linarith
  have hσp_den : 0 < 1 + 1 / b_plus - 1 / r := by
    have : 1 / r < 1 := (div_lt_one hr0).mpr hr1
    have : 0 < 1 / b_plus := one_div_pos.mpr hbp0
    linarith
  have hσm1 : 1 ≤ σ_m := by
    dsimp [σ_m]; rw [one_le_div hσm_den]
    have : 1 / b_minus < 1 / r := (one_div_lt_one_div hbm0 hr0).mpr hrbm
    linarith
  have hσp1 : 1 ≤ σ_p := by
    dsimp [σ_p]; rw [one_le_div hσp_den]
    have : 1 / b_plus < 1 / r := (one_div_lt_one_div hbp0 hr0).mpr (lt_trans hrb' hb'bp)
    linarith
  have hrel_m : 1 / r + 1 / σ_m = 1 + 1 / b_minus := by dsimp [σ_m]; rw [one_div_one_div]; ring
  have hrel_p : 1 / r + 1 / σ_p = 1 + 1 / b_plus := by dsimp [σ_p]; rw [one_div_one_div]; ring
  have h1σm : 1 - 1 / σ_m = 1 / r - 1 / b_minus := by dsimp [σ_m]; rw [one_div_one_div]; ring
  have h1σp : 1 - 1 / σ_p = 1 / r - 1 / b_plus := by dsimp [σ_p]; rw [one_div_one_div]; ring
  -- Constants from spaceKernelWide_Lp_le
  have hbase_fin : ∫⁻ y : ℝ, ENNReal.ofReal ‖baseKernel y‖ ≠ ⊤ := by
    have := baseKernel_Lp_ne_top 1 le_rfl
    simpa using this
  let B1 : ℝ := (∫⁻ y : ℝ, ENNReal.ofReal ‖baseKernel y‖).toReal
  let C_m : ℝ := ((4 : ℝ) ^ d + 1) * (6 : ℝ) ^ ((d : ℝ) * (1 - 1 / σ_m)) * (B1 ^ (1 / σ_m)) ^ d + 1
  let C_p : ℝ := ((4 : ℝ) ^ d + 1) * (6 : ℝ) ^ ((d : ℝ) * (1 - 1 / σ_p)) * (B1 ^ (1 / σ_p)) ^ d + 1
  have hCm_pos : 0 < C_m := by dsimp [C_m]; positivity
  have hCp_pos : 0 < C_p := by dsimp [C_p]; positivity
  have hd1 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hd)
  let α : ℝ := (d : ℝ) * (1 / b_minus - 1 / b')
  let β : ℝ := (d : ℝ) * (1 / b' - 1 / b_plus)
  have hα : 0 < α := mul_pos hd1 (sub_pos.mpr ((one_div_lt_one_div hb'0 hbm0).mpr hbmb'))
  have hβ : 0 < β := mul_pos hd1 (sub_pos.mpr ((one_div_lt_one_div hbp0 hb'0).mpr hb'bp))
  let ρ : ℝ := (2 : ℝ) ^ (α + β)
  have hρ1 : 1 < ρ := Real.one_lt_rpow one_lt_two (add_pos hα hβ)
  let θ₀ : ℝ := 1 / b_minus - 1 / b_plus
  let η : ℝ := (1 / b_minus - 1 / b') / θ₀
  let R : ℝ := ρ ^ (1 / θ₀)
  have hθ₀ : 0 < θ₀ := sub_pos.mpr ((one_div_lt_one_div hbp0 hbm0).mpr (lt_trans hbmb' hb'bp))
  have hη_eq : η = α / (α + β) := by
    have h1 : α + β = (d : ℝ) * θ₀ := by dsimp only [α, β, θ₀]; ring
    rw [h1]
    exact (mul_div_mul_left _ _ hd1.ne').symm
  -- Geometric Young constants W_α and W_β
  let W_α : ℝ := 1 / (1 - (2 : ℝ) ^ (-α))
  let W_β : ℝ := (2 : ℝ) ^ (-β) / (1 - (2 : ℝ) ^ (-β))
  have hWα_pos : 0 < W_α := div_pos zero_lt_one (sub_pos.mpr (by rw [Real.rpow_neg zero_le_two]; exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hα)))
  have hWβ_pos : 0 < W_β := div_pos (Real.rpow_pos_of_pos zero_lt_two _)
    (sub_pos.mpr (by rw [Real.rpow_neg zero_le_two]; exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hβ)))
  let C_sp : ℝ := (R ^ (b' / b_minus)) ^ (q / b') * (2 : ℝ) ^ q * ((C_m * W_α) ^ q + (C_p * W_β) ^ q)
  refine ⟨C_sp, by positivity, fun n J H hHc hHconv => ?_⟩
  -- Define M_j := 2^(j * d * (1/r - 1/b')) * ‖H j‖_{L^{a'}(ν_n; L^r_x)}
  let M : ℤ → ℝ≥0∞ := fun j =>
    if hj : 0 ≤ j ∧ j.toNat < J then
      ENNReal.ofReal ((2 : ℝ) ^ ((j.toNat : ℝ) * (d : ℝ) * (1 / r - 1 / b'))) *
        positiveLp a' (fun v : Space d =>
          positiveLp r (fun x : Space d =>
            ENNReal.ofReal ‖H j.toNat v (fun i => (x i : UnitAddCircle))‖)
            (torusMeasure d)) (shellMeasure d n)
    else 0
  -- Bernstein bounds on each H j: ‖H j v‖_{b_minus} ≤ C_m * 2^(-α j) * 2^(j d (1/r - 1/b')) * ‖H j v‖_r
  have hbern_m (j : ℕ) (hj : j < J) (v : Space d) :
      (∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖H j v x‖ ^ b_minus) ^ (1 / b_minus) ≤
        ENNReal.ofReal (C_m * (2 : ℝ) ^ (-(α * (j : ℝ))) * (2 : ℝ) ^ ((j : ℝ) * (d : ℝ) * (1 / r - 1 / b'))) *
          (∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖H j v x‖ ^ r) ^ (1 / r) := by
    have hpt (x : UnitAddTorus (Fin d)) :
        ENNReal.ofReal ‖H j v x‖ ≤
          ∫⁻ y : UnitAddTorus (Fin d), ENNReal.ofReal ‖spaceKernelWide j (x - y)‖ * ENNReal.ofReal ‖H j v y‖ := by
      rw [hHconv j hj v x]
      calc ENNReal.ofReal ‖∫ y, spaceKernelWide j (x - y) * H j v y‖
          ≤ ∫⁻ y, ENNReal.ofReal ‖spaceKernelWide j (x - y) * H j v y‖ := by
            simpa only [ofReal_norm] using enorm_integral_le_lintegral_enorm _
        _ = _ := by
            refine lintegral_congr fun y => ?_
            rw [norm_mul, ENNReal.ofReal_mul (norm_nonneg _)]
    have hyoung := young_convolution_ennreal (volume : Measure (UnitAddTorus (Fin d)))
      (fun a => measurePreserving_add_right volume a) (Measure.measurePreserving_neg volume)
      hr1.le hσm1 hbm1 hrel_m
      (fun x => ENNReal.ofReal ‖spaceKernelWide j x‖) (fun x => ENNReal.ofReal ‖H j v x‖)
      (ENNReal.continuous_ofReal.measurable.comp (spaceKernelWide_continuous j).norm.measurable)
      (ENNReal.continuous_ofReal.measurable.comp ((hHc j hj).comp (continuous_const.prodMk continuous_id)).norm.measurable)
    have hK_bd : (∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖spaceKernelWide j x‖ ^ σ_m) ^ (1 / σ_m) ≤
        ENNReal.ofReal (C_m * (2 : ℝ) ^ (-(α * (j : ℝ))) * (2 : ℝ) ^ ((j : ℝ) * (d : ℝ) * (1 / r - 1 / b'))) := by
      refine (spaceKernelWide_Lp_le j hσm1).trans ?_
      rw [← ENNReal.ofReal_toReal hbase_fin,
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
        ← ENNReal.ofReal_pow (Real.rpow_nonneg ENNReal.toReal_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp : (d : ℝ) * (j : ℝ) * (1 - 1 / σ_m) = -(α * (j : ℝ)) + (j : ℝ) * (d : ℝ) * (1 / r - 1 / b') := by
        rw [h1σm]; dsimp [α]; ring
      rw [hexp, Real.rpow_add zero_lt_two]
      dsimp [C_m, B1]
      have hpos2 : 0 ≤ (2 : ℝ) ^ (-(α * (j : ℝ))) * (2 : ℝ) ^ ((j : ℝ) * (d : ℝ) * (1 / r - 1 / b')) := by positivity
      nlinarith
    calc (∫⁻ x, ENNReal.ofReal ‖H j v x‖ ^ b_minus) ^ (1 / b_minus)
        ≤ (∫⁻ x, (∫⁻ y, ENNReal.ofReal ‖spaceKernelWide j (x - y)‖ * ENNReal.ofReal ‖H j v y‖) ^ b_minus) ^ (1 / b_minus) :=
          ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow (hpt x) hbm0.le) (by positivity)
      _ ≤ (∫⁻ x, ENNReal.ofReal ‖spaceKernelWide j x‖ ^ σ_m) ^ (1 / σ_m) *
            (∫⁻ x, ENNReal.ofReal ‖H j v x‖ ^ r) ^ (1 / r) := hyoung
      _ ≤ _ := mul_le_mul' hK_bd le_rfl
  have hbern_p (j : ℕ) (hj : j < J) (v : Space d) :
      (∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖H j v x‖ ^ b_plus) ^ (1 / b_plus) ≤
        ENNReal.ofReal (C_p * (2 : ℝ) ^ (β * (j : ℝ)) * (2 : ℝ) ^ ((j : ℝ) * (d : ℝ) * (1 / r - 1 / b'))) *
          (∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖H j v x‖ ^ r) ^ (1 / r) := by
    have hpt (x : UnitAddTorus (Fin d)) :
        ENNReal.ofReal ‖H j v x‖ ≤
          ∫⁻ y : UnitAddTorus (Fin d), ENNReal.ofReal ‖spaceKernelWide j (x - y)‖ * ENNReal.ofReal ‖H j v y‖ := by
      rw [hHconv j hj v x]
      calc ENNReal.ofReal ‖∫ y, spaceKernelWide j (x - y) * H j v y‖
          ≤ ∫⁻ y, ENNReal.ofReal ‖spaceKernelWide j (x - y) * H j v y‖ := by
            simpa only [ofReal_norm] using enorm_integral_le_lintegral_enorm _
        _ = _ := by
            refine lintegral_congr fun y => ?_
            rw [norm_mul, ENNReal.ofReal_mul (norm_nonneg _)]
    have hyoung := young_convolution_ennreal (volume : Measure (UnitAddTorus (Fin d)))
      (fun a => measurePreserving_add_right volume a) (Measure.measurePreserving_neg volume)
      hr1.le hσp1 (le_of_lt (lt_trans (lt_of_le_of_lt hbm1 hbmb') hb'bp)) hrel_p
      (fun x => ENNReal.ofReal ‖spaceKernelWide j x‖) (fun x => ENNReal.ofReal ‖H j v x‖)
      (ENNReal.continuous_ofReal.measurable.comp (spaceKernelWide_continuous j).norm.measurable)
      (ENNReal.continuous_ofReal.measurable.comp ((hHc j hj).comp (continuous_const.prodMk continuous_id)).norm.measurable)
    have hK_bd : (∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖spaceKernelWide j x‖ ^ σ_p) ^ (1 / σ_p) ≤
        ENNReal.ofReal (C_p * (2 : ℝ) ^ (β * (j : ℝ)) * (2 : ℝ) ^ ((j : ℝ) * (d : ℝ) * (1 / r - 1 / b'))) := by
      refine (spaceKernelWide_Lp_le j hσp1).trans ?_
      rw [← ENNReal.ofReal_toReal hbase_fin,
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
        ← ENNReal.ofReal_pow (Real.rpow_nonneg ENNReal.toReal_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp : (d : ℝ) * (j : ℝ) * (1 - 1 / σ_p) = β * (j : ℝ) + (j : ℝ) * (d : ℝ) * (1 / r - 1 / b') := by
        rw [h1σp]; dsimp [β]; ring
      rw [hexp, Real.rpow_add zero_lt_two]
      dsimp [C_p, B1]
      have hpos2 : 0 ≤ (2 : ℝ) ^ (β * (j : ℝ)) * (2 : ℝ) ^ ((j : ℝ) * (d : ℝ) * (1 / r - 1 / b')) := by positivity
      nlinarith
    calc (∫⁻ x, ENNReal.ofReal ‖H j v x‖ ^ b_plus) ^ (1 / b_plus)
        ≤ (∫⁻ x, (∫⁻ y, ENNReal.ofReal ‖spaceKernelWide j (x - y)‖ * ENNReal.ofReal ‖H j v y‖) ^ b_plus) ^ (1 / b_plus) :=
          ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow (hpt x) hbp0.le) (by positivity)
      _ ≤ (∫⁻ x, ENNReal.ofReal ‖spaceKernelWide j x‖ ^ σ_p) ^ (1 / σ_p) *
            (∫⁻ x, ENNReal.ofReal ‖H j v x‖ ^ r) ^ (1 / r) := hyoung
      _ ≤ _ := mul_le_mul' hK_bd le_rfl
  -- Decompose ∑_{j < J} H j = A_k + B_k at each scale k : ℤ
  let A_k (k : ℤ) (v : Space d) (x : UnitAddTorus (Fin d)) : ℝ≥0∞ :=
    ∑ j ∈ (Finset.range J).filter (fun j : ℕ => k ≤ (j : ℤ)), ENNReal.ofReal ‖H j v x‖
  let B_k (k : ℤ) (v : Space d) (x : UnitAddTorus (Fin d)) : ℝ≥0∞ :=
    ∑ j ∈ (Finset.range J).filter (fun j : ℕ => (j : ℤ) < k), ENNReal.ofReal ‖H j v x‖
  have hsplit_pt (k : ℤ) (v : Space d) (x : UnitAddTorus (Fin d)) :
      ENNReal.ofReal ‖∑ j ∈ Finset.range J, H j v x‖ ≤ A_k k v x + B_k k v x := by
    have htri : ENNReal.ofReal ‖∑ j ∈ Finset.range J, H j v x‖ ≤
        ∑ j ∈ Finset.range J, ENNReal.ofReal ‖H j v x‖ := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
      exact ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
    refine htri.trans_eq ?_
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.range J) (fun j : ℕ => k ≤ (j : ℤ))
      (fun j => ENNReal.ofReal ‖H j v x‖)).symm
    simpa only [not_le] using hpart
  -- Apply spatial_real_interp + l^q ↪ l^{b'} at each fixed v
  let Φ (k : ℤ) (v : Space d) : ℝ≥0∞ :=
    ENNReal.ofReal ((ρ ^ (-k : ℝ)) ^ (-η)) *
      ((∫⁻ x : UnitAddTorus (Fin d), A_k k v x ^ b_minus) ^ (1 / b_minus) +
        ENNReal.ofReal (ρ ^ (-k : ℝ)) * (∫⁻ x : UnitAddTorus (Fin d), B_k k v x ^ b_plus) ^ (1 / b_plus))
  have hv_bound (v : Space d) :
      positiveLp b' (fun x : Space d =>
        ENNReal.ofReal ‖∑ j ∈ Finset.range J, H j v (fun i => (x i : UnitAddCircle))‖) (torusMeasure d) ≤
      ENNReal.ofReal ((R ^ (b' / b_minus)) ^ (1 / b')) * (∑' k : ℤ, Φ k v ^ q) ^ (1 / q) := by
    dsimp [positiveLp]
    rw [torusMeasure_lintegral_eq d (fun x => ENNReal.ofReal ‖∑ j ∈ Finset.range J, H j v x‖ ^ b')]
    have hhh : Measurable (fun x : UnitAddTorus (Fin d) => ENNReal.ofReal ‖∑ j ∈ Finset.range J, H j v x‖) :=
      ENNReal.continuous_ofReal.measurable.comp
        ((continuous_finset_sum (Finset.range J) fun j hj =>
          (hHc j (Finset.mem_range.mp hj)).comp (continuous_const.prodMk continuous_id)).norm.measurable)
    have hAk_m (k : ℤ) : Measurable (A_k k v) :=
      Finset.measurable_sum _ fun j hj => ENNReal.continuous_ofReal.measurable.comp
        ((hHc j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)).comp (continuous_const.prodMk continuous_id)).norm.measurable
    have hBk_m (k : ℤ) : Measurable (B_k k v) :=
      Finset.measurable_sum _ fun j hj => ENNReal.continuous_ofReal.measurable.comp
        ((hHc j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)).comp (continuous_const.prodMk continuous_id)).norm.measurable
    have hri := spatial_real_interp (volume : Measure (UnitAddTorus (Fin d)))
      hbm1 hbmb' hb'bp hρ1 _ hhh (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_ne_top)
      (fun k => A_k k v) (fun k => B_k k v) hAk_m hBk_m (fun k x => hsplit_pt k v x)
    have h1 := ENNReal.rpow_le_rpow hri (one_div_pos.mpr hb'0).le
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (Real.rpow_pos_of_pos (lt_trans zero_lt_one hρ1) _).le _) (by positivity)] at h1
    exact h1.trans (mul_le_mul' le_rfl (tsum_rpow_le_rpow_tsum (fun k => Φ k v) hq0 hqb'))
  -- Integrate in v over shellMeasure and apply Minkowski for a'/q ≥ 1
  have hΦ_meas (k : ℤ) : Measurable (Φ k) := by
    dsimp [Φ]
    have hmA : Measurable (fun p : Space d × UnitAddTorus (Fin d) => A_k k p.1 p.2) :=
      Finset.measurable_sum _ fun j hj => ENNReal.continuous_ofReal.measurable.comp
        (hHc j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)).norm.measurable
    have hmB : Measurable (fun p : Space d × UnitAddTorus (Fin d) => B_k k p.1 p.2) :=
      Finset.measurable_sum _ fun j hj => ENNReal.continuous_ofReal.measurable.comp
        (hHc j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)).norm.measurable
    exact measurable_const.mul
      (((hmA.pow_const b_minus).lintegral_prod_right'.pow_const (1 / b_minus)).add
        (measurable_const.mul ((hmB.pow_const b_plus).lintegral_prod_right'.pow_const (1 / b_plus))))
  have hmink :
      (∫⁻ v : Space d, ((∑' k : ℤ, Φ k v ^ q) ^ (1 / q)) ^ a' ∂(shellMeasure d n)) ^ (q / a') ≤
      ∑' k : ℤ, (∫⁻ v : Space d, Φ k v ^ a' ∂(shellMeasure d n)) ^ (q / a') := by
    have hrew (v : Space d) :
        ((∑' k : ℤ, Φ k v ^ q) ^ (1 / q)) ^ a' = (∫⁻ k : ℤ, Φ k v ^ q ∂Measure.count) ^ (a' / q) := by
      rw [← ENNReal.rpow_mul, one_div_mul_eq_div, lintegral_count]
    simp_rw [hrew]
    have ha'q : 1 ≤ a' / q := (one_le_div hq0).mpr hqa'
    have hjoint : Measurable (Function.uncurry fun (v : Space d) (k : ℤ) => Φ k v ^ q) := by
      intro s hs
      have heq : (Function.uncurry fun (v : Space d) (k : ℤ) => Φ k v ^ q) ⁻¹' s =
          ⋃ k : ℤ, ((fun v => Φ k v ^ q) ⁻¹' s) ×ˢ {k} := by
        ext ⟨v, k⟩; simp [Function.uncurry]
      rw [heq]
      exact MeasurableSet.iUnion fun k => ((hΦ_meas k).pow_const q hs).prod (measurableSet_singleton k)
    have hm := minkowski_integral_ennreal (shellMeasure d n) Measure.count ha'q
      (fun v k => Φ k v ^ q) hjoint
    rw [one_div_div, lintegral_count] at hm
    refine hm.trans_eq (tsum_congr fun k => ?_)
    simp_rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hq0.ne']
  -- Helper: triangle inequality for Finset sums in L^p (p ≥ 1)
  have hLp_finset_sum {X : Type} [MeasurableSpace X] (μ : Measure X) {p : ℝ} (hp1 : 1 ≤ p)
      {ι : Type} (s : Finset ι) (f : ι → X → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
      (∫⁻ x, (∑ i ∈ s, f i x) ^ p ∂μ) ^ (1 / p) ≤ ∑ i ∈ s, (∫⁻ x, f i x ^ p ∂μ) ^ (1 / p) := by
    have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
    induction s using Finset.cons_induction with
    | empty => simp [ENNReal.zero_rpow_of_pos hp0, hp0]
    | cons a s' ha ih =>
      simp only [Finset.sum_cons]
      have hfa : Measurable (f a) := hf a (Finset.mem_cons_self a s')
      have hfs : Measurable (fun x => ∑ i ∈ s', f i x) :=
        Finset.measurable_sum s' fun i hi => hf i (Finset.mem_cons_of_mem hi)
      exact (ENNReal.lintegral_Lp_add_le hfa.aemeasurable hfs.aemeasurable hp1).trans
        (add_le_add le_rfl (ih fun i hi => hf i (Finset.mem_cons_of_mem hi)))
  -- Bound ‖Φ k‖_{L^{a'}(ν_n)} by two geometric convolutions of M
  have ha'1 : 1 ≤ a' := le_trans hq1 hqa'
  have hΦ_bound (k : ℤ) :
      (∫⁻ v : Space d, Φ k v ^ a' ∂(shellMeasure d n)) ^ (1 / a') ≤
        ENNReal.ofReal C_m * (∑' m : ℤ, if 0 ≤ m then ENNReal.ofReal ((2 : ℝ) ^ (-α * (m : ℝ))) * M (k + m) else 0) +
        ENNReal.ofReal C_p * (∑' m : ℤ, if 1 ≤ m then ENNReal.ofReal ((2 : ℝ) ^ (-β * (m : ℝ))) * M (k - m) else 0) := by
    have hρk_pos : 0 < ρ ^ (-k : ℝ) := Real.rpow_pos_of_pos (lt_trans zero_lt_one hρ1) _
    have hρk_eta : (ρ ^ (-k : ℝ)) ^ (-η) = (2 : ℝ) ^ (α * (k : ℝ)) := by
      dsimp [ρ]; rw [← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, hη_eq]
      congr 1; field_simp [(add_pos hα hβ).ne']
    have hρk_1eta : (ρ ^ (-k : ℝ)) ^ (-η) * ρ ^ (-k : ℝ) = (2 : ℝ) ^ (-β * (k : ℝ)) := by
      rw [hρk_eta]; dsimp [ρ]; rw [← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
      congr 1; ring
    have hpt_Φ (v : Space d) :
        Φ k v ≤
          (∑ j ∈ (Finset.range J).filter (fun j : ℕ => k ≤ (j : ℤ)),
            ENNReal.ofReal (C_m * (2 : ℝ) ^ (-α * ((j : ℤ) - k : ℝ)) * (2 : ℝ) ^ ((j : ℝ) * (d : ℝ) * (1 / r - 1 / b'))) *
              (∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖H j v x‖ ^ r) ^ (1 / r)) +
          (∑ j ∈ (Finset.range J).filter (fun j : ℕ => (j : ℤ) < k),
            ENNReal.ofReal (C_p * (2 : ℝ) ^ (-β * ((k - (j : ℤ) : ℤ) : ℝ)) * (2 : ℝ) ^ ((j : ℝ) * (d : ℝ) * (1 / r - 1 / b'))) *
              (∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖H j v x‖ ^ r) ^ (1 / r)) := by
      dsimp [Φ]
      rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hρk_pos.le _), hρk_1eta, hρk_eta]
      refine add_le_add ?_ ?_
      · have hA_tri := hLp_finset_sum (volume : Measure (UnitAddTorus (Fin d))) hbm1
          ((Finset.range J).filter (fun j : ℕ => k ≤ (j : ℤ)))
          (fun j x => ENNReal.ofReal ‖H j v x‖)
          (fun j hj => ENNReal.continuous_ofReal.measurable.comp
            ((hHc j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)).comp (continuous_const.prodMk continuous_id)).norm.measurable)
        refine (mul_le_mul' le_rfl hA_tri).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        have hjlt : j < J := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        refine (mul_le_mul' le_rfl (hbern_m j hjlt v)).trans_eq ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]
        congr 2
        have heq : (2 : ℝ) ^ (α * (k : ℝ)) * (C_m * (2 : ℝ) ^ (-(α * (j : ℝ))) * (2 : ℝ) ^ ((j : ℝ) * (d : ℝ) * (1 / r - 1 / b'))) =
            C_m * ((2 : ℝ) ^ (α * (k : ℝ)) * (2 : ℝ) ^ (-(α * (j : ℝ)))) * (2 : ℝ) ^ ((j : ℝ) * (d : ℝ) * (1 / r - 1 / b')) := by ring
        rw [heq, ← Real.rpow_add zero_lt_two]
        congr 3; push_cast; ring
      · have hB_tri := hLp_finset_sum (volume : Measure (UnitAddTorus (Fin d)))
          (le_of_lt (lt_trans (lt_of_le_of_lt hbm1 hbmb') hb'bp))
          ((Finset.range J).filter (fun j : ℕ => (j : ℤ) < k))
          (fun j x => ENNReal.ofReal ‖H j v x‖)
          (fun j hj => ENNReal.continuous_ofReal.measurable.comp
            ((hHc j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)).comp (continuous_const.prodMk continuous_id)).norm.measurable)
        refine (mul_le_mul' le_rfl hB_tri).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        have hjlt : j < J := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        refine (mul_le_mul' le_rfl (hbern_p j hjlt v)).trans_eq ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]
        congr 2
        have heq : (2 : ℝ) ^ (-β * (k : ℝ)) * (C_p * (2 : ℝ) ^ (β * (j : ℝ)) * (2 : ℝ) ^ ((j : ℝ) * (d : ℝ) * (1 / r - 1 / b'))) =
            C_p * ((2 : ℝ) ^ (-β * (k : ℝ)) * (2 : ℝ) ^ (β * (j : ℝ))) * (2 : ℝ) ^ ((j : ℝ) * (d : ℝ) * (1 / r - 1 / b')) := by ring
        rw [heq, ← Real.rpow_add zero_lt_two]
        congr 3; push_cast; ring
    -- Apply L^{a'}(ν_n) triangle inequality to the two Finset sums
    have hnorm_j (j : ℕ) (hj : j < J) (c : ℝ) (hc : 0 ≤ c) :
        (∫⁻ v : Space d,
          (ENNReal.ofReal (c * (2 : ℝ) ^ ((j : ℝ) * (d : ℝ) * (1 / r - 1 / b'))) *
            (∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖H j v x‖ ^ r) ^ (1 / r)) ^ a'
          ∂(shellMeasure d n)) ^ (1 / a') =
        ENNReal.ofReal c * M (j : ℤ) := by
      have hpull (v : Space d) :
          (ENNReal.ofReal (c * (2 : ℝ) ^ ((j : ℝ) * (d : ℝ) * (1 / r - 1 / b'))) *
            (∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖H j v x‖ ^ r) ^ (1 / r)) ^ a' =
          ENNReal.ofReal (c * (2 : ℝ) ^ ((j : ℝ) * (d : ℝ) * (1 / r - 1 / b'))) ^ a' *
            ((∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖H j v x‖ ^ r) ^ (1 / r)) ^ a' :=
        ENNReal.mul_rpow_of_nonneg _ _ ha'0.le
      simp_rw [hpull]
      have hm_v : Measurable (fun v : Space d =>
          ((∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖H j v x‖ ^ r) ^ (1 / r)) ^ a') :=
        (((ENNReal.continuous_ofReal.measurable.comp (hHc j hj).norm.measurable).pow_const r).lintegral_prod_right'.pow_const (1 / r)).pow_const a'
      rw [lintegral_const_mul _ hm_v, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_mul, mul_one_div_cancel ha'0.ne', ENNReal.rpow_one,
        ENNReal.ofReal_mul hc, mul_assoc]
      congr 1
      have hcond : 0 ≤ (j : ℤ) ∧ (j : ℤ).toNat < J := ⟨Int.natCast_nonneg j, by simpa using hj⟩
      have hin (v : Space d) : (∫⁻ x : Space d, ENNReal.ofReal ‖H j v (fun i => (x i : UnitAddCircle))‖ ^ r
          ∂torusMeasure d) = ∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖H j v x‖ ^ r :=
        torusMeasure_lintegral_eq d (fun x => ENNReal.ofReal ‖H j v x‖ ^ r)
      dsimp only [M]
      rw [dif_pos hcond]
      simp only [Int.toNat_natCast, positiveLp, hin]
    have hm_term (j : ℕ) (hj : j < J) (c : ℝ) : Measurable (fun v : Space d =>
        ENNReal.ofReal c * (∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖H j v x‖ ^ r) ^ (1 / r)) :=
      measurable_const.mul
        (((ENNReal.continuous_ofReal.measurable.comp (hHc j hj).norm.measurable).pow_const r).lintegral_prod_right'.pow_const (1 / r))
    calc (∫⁻ v : Space d, Φ k v ^ a' ∂(shellMeasure d n)) ^ (1 / a')
        ≤ (∫⁻ v : Space d,
            ((∑ j ∈ (Finset.range J).filter (fun j : ℕ => k ≤ (j : ℤ)),
              ENNReal.ofReal (C_m * (2 : ℝ) ^ (-α * ((j : ℤ) - k : ℝ)) * (2 : ℝ) ^ ((j : ℝ) * (d : ℝ) * (1 / r - 1 / b'))) *
                (∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖H j v x‖ ^ r) ^ (1 / r)) +
            (∑ j ∈ (Finset.range J).filter (fun j : ℕ => (j : ℤ) < k),
              ENNReal.ofReal (C_p * (2 : ℝ) ^ (-β * ((k - (j : ℤ) : ℤ) : ℝ)) * (2 : ℝ) ^ ((j : ℝ) * (d : ℝ) * (1 / r - 1 / b'))) *
                (∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖H j v x‖ ^ r) ^ (1 / r))) ^ a'
            ∂(shellMeasure d n)) ^ (1 / a') :=
          ENNReal.rpow_le_rpow (lintegral_mono fun v => ENNReal.rpow_le_rpow (hpt_Φ v) ha'0.le) (by positivity)
      _ ≤ (∑ j ∈ (Finset.range J).filter (fun j : ℕ => k ≤ (j : ℤ)),
            ENNReal.ofReal (C_m * (2 : ℝ) ^ (-α * ((j : ℤ) - k : ℝ))) * M (j : ℤ)) +
          (∑ j ∈ (Finset.range J).filter (fun j : ℕ => (j : ℤ) < k),
            ENNReal.ofReal (C_p * (2 : ℝ) ^ (-β * ((k - (j : ℤ) : ℤ) : ℝ))) * M (j : ℤ)) := by
          have hm1 : Measurable (fun v : Space d => ∑ j ∈ (Finset.range J).filter (fun j : ℕ => k ≤ (j : ℤ)),
              ENNReal.ofReal (C_m * (2 : ℝ) ^ (-α * ((j : ℤ) - k : ℝ)) * (2 : ℝ) ^ ((j : ℝ) * (d : ℝ) * (1 / r - 1 / b'))) *
                (∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖H j v x‖ ^ r) ^ (1 / r)) :=
            Finset.measurable_sum _ fun j hj => hm_term j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) _
          have hm2 : Measurable (fun v : Space d => ∑ j ∈ (Finset.range J).filter (fun j : ℕ => (j : ℤ) < k),
              ENNReal.ofReal (C_p * (2 : ℝ) ^ (-β * ((k - (j : ℤ) : ℤ) : ℝ)) * (2 : ℝ) ^ ((j : ℝ) * (d : ℝ) * (1 / r - 1 / b'))) *
                (∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖H j v x‖ ^ r) ^ (1 / r)) :=
            Finset.measurable_sum _ fun j hj => hm_term j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) _
          refine (ENNReal.lintegral_Lp_add_le hm1.aemeasurable hm2.aemeasurable ha'1).trans (add_le_add ?_ ?_)
          · refine (hLp_finset_sum (shellMeasure d n) ha'1 _ _ fun j hj => by
              exact hm_term j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) _).trans_eq ?_
            refine Finset.sum_congr rfl fun j hj =>
              hnorm_j j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) _ (by positivity)
          · refine (hLp_finset_sum (shellMeasure d n) ha'1 _ _ fun j hj => by
              exact hm_term j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) _).trans_eq ?_
            refine Finset.sum_congr rfl fun j hj =>
              hnorm_j j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) _ (by positivity)
      _ ≤ _ := by
          refine add_le_add ?_ ?_
          · have hrew (j : ℕ) : ENNReal.ofReal (C_m * (2 : ℝ) ^ (-α * ((j : ℤ) - k : ℝ))) * M (j : ℤ) =
                ENNReal.ofReal C_m * (ENNReal.ofReal ((2 : ℝ) ^ (-α * ((j : ℤ) - k : ℝ))) * M (j : ℤ)) := by
              rw [ENNReal.ofReal_mul hCm_pos.le, mul_assoc]
            simp_rw [hrew, ← Finset.mul_sum]
            refine mul_le_mul' le_rfl ?_
            have hinj : Function.Injective (fun j : ℕ => (j : ℤ) - k) := fun a b h => by dsimp only at h; omega
            have hsum_le : (∑ j ∈ (Finset.range J).filter (fun j : ℕ => k ≤ (j : ℤ)),
                ENNReal.ofReal ((2 : ℝ) ^ (-α * ((j : ℤ) - k : ℝ))) * M (j : ℤ)) =
                ∑ m ∈ ((Finset.range J).filter (fun j : ℕ => k ≤ (j : ℤ))).image (fun j : ℕ => (j : ℤ) - k),
                  if 0 ≤ m then ENNReal.ofReal ((2 : ℝ) ^ (-α * (m : ℝ))) * M (k + m) else 0 := by
              rw [Finset.sum_image (fun a _ b _ h => hinj h)]
              refine Finset.sum_congr rfl fun j hj => ?_
              have hkj : k ≤ (j : ℤ) := (Finset.mem_filter.mp hj).2
              have hnn : 0 ≤ (j : ℤ) - k := sub_nonneg.mpr hkj
              rw [if_pos hnn, show k + ((j : ℤ) - k) = (j : ℤ) by ring]
              push_cast
              try rfl
            rw [hsum_le]
            exact ENNReal.sum_le_tsum _
          · have hrew (j : ℕ) : ENNReal.ofReal (C_p * (2 : ℝ) ^ (-β * ((k - (j : ℤ) : ℤ) : ℝ))) * M (j : ℤ) =
                ENNReal.ofReal C_p * (ENNReal.ofReal ((2 : ℝ) ^ (-β * ((k - (j : ℤ) : ℤ) : ℝ))) * M (j : ℤ)) := by
              rw [ENNReal.ofReal_mul hCp_pos.le, mul_assoc]
            simp_rw [hrew, ← Finset.mul_sum]
            refine mul_le_mul' le_rfl ?_
            have hinj : Function.Injective (fun j : ℕ => k - (j : ℤ)) := fun a b h => by dsimp only at h; omega
            have hsum_le : (∑ j ∈ (Finset.range J).filter (fun j : ℕ => (j : ℤ) < k),
                ENNReal.ofReal ((2 : ℝ) ^ (-β * ((k - (j : ℤ) : ℤ) : ℝ))) * M (j : ℤ)) =
                ∑ m ∈ ((Finset.range J).filter (fun j : ℕ => (j : ℤ) < k)).image (fun j : ℕ => k - (j : ℤ)),
                  if 1 ≤ m then ENNReal.ofReal ((2 : ℝ) ^ (-β * (m : ℝ))) * M (k - m) else 0 := by
              rw [Finset.sum_image (fun a _ b _ h => hinj h)]
              refine Finset.sum_congr rfl fun j hj => ?_
              have hjk : (j : ℤ) < k := (Finset.mem_filter.mp hj).2
              have hge1 : 1 ≤ k - (j : ℤ) := by omega
              simp [hge1]
            rw [hsum_le]
            exact ENNReal.sum_le_tsum _
  -- Raise hΦ_bound to q, sum over k : ℤ, and apply halfline_geom_young twice!
  have hadd_q (x y : ℝ≥0∞) : (x + y) ^ q ≤ ENNReal.ofReal ((2 : ℝ) ^ q) * (x ^ q + y ^ q) := by
    have hle : x + y ≤ 2 * max x y := by
      rw [two_mul]; exact add_le_add (le_max_left x y) (le_max_right x y)
    calc (x + y) ^ q ≤ (2 * max x y) ^ q := ENNReal.rpow_le_rpow hle hq0.le
      _ = ENNReal.ofReal ((2 : ℝ) ^ q) * (max x y) ^ q := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.ofReal_ofNat,
            ENNReal.ofReal_rpow_of_nonneg zero_le_two hq0.le]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ q) * (x ^ q + y ^ q) := by
          refine mul_le_mul' le_rfl ?_
          rcases le_total x y with h | h
          · rw [max_eq_right h]; exact le_add_self
          · rw [max_eq_left h]; exact le_self_add
  have hsum_M : (∑' j : ℤ, M j ^ q) = ∑ j ∈ Finset.range J, M (j : ℤ) ^ q := by
    have hzero : ∀ j : ℤ, j ∉ (Finset.range J).image (fun n : ℕ => (n : ℤ)) → M j ^ q = 0 := fun j hj => by
      have hnot : ¬ (0 ≤ j ∧ j.toNat < J) := by
        rintro ⟨h1, h2⟩
        apply hj
        rw [Finset.mem_image]
        exact ⟨j.toNat, Finset.mem_range.mpr h2, Int.toNat_of_nonneg h1⟩
      simp [M, hnot, ENNReal.zero_rpow_of_pos hq0]
    rw [tsum_eq_sum hzero, Finset.sum_image (fun a _ b _ h => by simpa using h)]
  have hM_eq (j : ℕ) (hj : j ∈ Finset.range J) :
      M (j : ℤ) =
        ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * (d : ℝ) * (1 / r - 1 / b'))) *
          positiveLp a' (fun v : Space d =>
            positiveLp r (fun x : Space d =>
              ENNReal.ofReal ‖H j v (fun i => (x i : UnitAddCircle))‖)
              (torusMeasure d)) (shellMeasure d n) := by
    have hcond : 0 ≤ (j : ℤ) ∧ (j : ℤ).toNat < J := ⟨Int.natCast_nonneg j, by simpa using Finset.mem_range.mp hj⟩
    dsimp only [M]
    rw [dif_pos hcond]
    simp only [Int.toNat_natCast]
  have hyoung1 :
      ∑' k : ℤ, (∑' m : ℤ, if 0 ≤ m then ENNReal.ofReal ((2 : ℝ) ^ (-α * (m : ℝ))) * M (k + m) else 0) ^ q ≤
      ENNReal.ofReal (W_α ^ q) * ∑' j : ℤ, M j ^ q := by
    have h := halfline_geom_young (ι := Unit) (fun i _ => M (-i)) hq1 hα 0 (fun _ => 0)
    simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton, neg_zero, Int.cast_zero, mul_zero, Real.rpow_zero, add_zero] at h
    have hlhs : (∑' k : ℤ, (∑' m : ℤ, if 0 ≤ m then ENNReal.ofReal ((2 : ℝ) ^ (-α * (m : ℝ))) * M (k + m) else 0) ^ q) =
        ∑' n : ℤ, (∑' m : ℤ, if 0 ≤ m then ENNReal.ofReal ((2 : ℝ) ^ (-α * (m : ℝ))) * M (-(n - m)) else 0) ^ q := by
      have hneg := (Equiv.neg ℤ).tsum_eq (fun k : ℤ =>
        (∑' m : ℤ, if 0 ≤ m then ENNReal.ofReal ((2 : ℝ) ^ (-α * (m : ℝ))) * M (k + m) else 0) ^ q)
      rw [← hneg]
      refine tsum_congr fun n => ?_; congr 1; refine tsum_congr fun m => ?_
      simp [Equiv.neg_apply, sub_eq_add_neg, neg_add, add_comm]
    have hrhs : (∑' i : ℤ, M (-i) ^ q) = ∑' j : ℤ, M j ^ q :=
      (Equiv.neg ℤ).tsum_eq (fun j : ℤ => M j ^ q)
    rw [hlhs, ← hrhs]; exact h
  have hyoung2 :
      ∑' k : ℤ, (∑' m : ℤ, if 1 ≤ m then ENNReal.ofReal ((2 : ℝ) ^ (-β * (m : ℝ))) * M (k - m) else 0) ^ q ≤
      ENNReal.ofReal (W_β ^ q) * ∑' j : ℤ, M j ^ q := by
    have h := halfline_geom_young (ι := Unit) (fun i _ => M i) hq1 hβ (-1) (fun _ => 0)
    simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton, neg_neg, Int.cast_neg, Int.cast_one, mul_neg, mul_one, add_zero] at h
    exact h
  have htsum_Φ :
      ∑' k : ℤ, (∫⁻ v : Space d, Φ k v ^ a' ∂(shellMeasure d n)) ^ (q / a') ≤
      ENNReal.ofReal ((2 : ℝ) ^ q * ((C_m * W_α) ^ q + (C_p * W_β) ^ q)) * ∑' j : ℤ, M j ^ q := by
    have hterm (k : ℤ) :
        (∫⁻ v : Space d, Φ k v ^ a' ∂(shellMeasure d n)) ^ (q / a') ≤
        ENNReal.ofReal ((2 : ℝ) ^ q) *
          (ENNReal.ofReal (C_m ^ q) * (∑' m : ℤ, if 0 ≤ m then ENNReal.ofReal ((2 : ℝ) ^ (-α * (m : ℝ))) * M (k + m) else 0) ^ q +
           ENNReal.ofReal (C_p ^ q) * (∑' m : ℤ, if 1 ≤ m then ENNReal.ofReal ((2 : ℝ) ^ (-β * (m : ℝ))) * M (k - m) else 0) ^ q) := by
      have h1 : (∫⁻ v : Space d, Φ k v ^ a' ∂(shellMeasure d n)) ^ (q / a') =
          ((∫⁻ v : Space d, Φ k v ^ a' ∂(shellMeasure d n)) ^ (1 / a')) ^ q := by
        rw [← ENNReal.rpow_mul, one_div_mul_eq_div]
      rw [h1]
      refine (ENNReal.rpow_le_rpow (hΦ_bound k) hq0.le).trans ((hadd_q _ _).trans ?_)
      refine mul_le_mul' le_rfl (add_le_add ?_ ?_)
      · rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.ofReal_rpow_of_nonneg hCm_pos.le hq0.le]
      · rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.ofReal_rpow_of_nonneg hCp_pos.le hq0.le]
    calc ∑' k : ℤ, (∫⁻ v : Space d, Φ k v ^ a' ∂(shellMeasure d n)) ^ (q / a')
        ≤ ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ q) *
            (ENNReal.ofReal (C_m ^ q) * (∑' m : ℤ, if 0 ≤ m then ENNReal.ofReal ((2 : ℝ) ^ (-α * (m : ℝ))) * M (k + m) else 0) ^ q +
             ENNReal.ofReal (C_p ^ q) * (∑' m : ℤ, if 1 ≤ m then ENNReal.ofReal ((2 : ℝ) ^ (-β * (m : ℝ))) * M (k - m) else 0) ^ q) :=
          ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal ((2 : ℝ) ^ q) *
            (ENNReal.ofReal (C_m ^ q) * ∑' k : ℤ, (∑' m : ℤ, if 0 ≤ m then ENNReal.ofReal ((2 : ℝ) ^ (-α * (m : ℝ))) * M (k + m) else 0) ^ q +
             ENNReal.ofReal (C_p ^ q) * ∑' k : ℤ, (∑' m : ℤ, if 1 ≤ m then ENNReal.ofReal ((2 : ℝ) ^ (-β * (m : ℝ))) * M (k - m) else 0) ^ q) := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ q) *
            (ENNReal.ofReal (C_m ^ q) * (ENNReal.ofReal (W_α ^ q) * ∑' j : ℤ, M j ^ q) +
             ENNReal.ofReal (C_p ^ q) * (ENNReal.ofReal (W_β ^ q) * ∑' j : ℤ, M j ^ q)) :=
          mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hyoung1) (mul_le_mul' le_rfl hyoung2))
      _ = ENNReal.ofReal ((2 : ℝ) ^ q * ((C_m * W_α) ^ q + (C_p * W_β) ^ q)) * ∑' j : ℤ, M j ^ q := by
          rw [← mul_assoc (ENNReal.ofReal (C_m ^ q)), ← mul_assoc (ENNReal.ofReal (C_p ^ q)), ← add_mul,
            ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← Real.mul_rpow hCm_pos.le hWα_pos.le, ← Real.mul_rpow hCp_pos.le hWβ_pos.le,
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  -- Assemble final bound!
  have hlhs_le :
      (positiveLp a' (fun v : Space d =>
        positiveLp b' (fun x : Space d =>
          ENNReal.ofReal ‖∑ j ∈ Finset.range J, H j v (fun i => (x i : UnitAddCircle))‖)
          (torusMeasure d)) (shellMeasure d n)) ^ q ≤
      ENNReal.ofReal ((R ^ (b' / b_minus)) ^ (q / b')) *
        (∫⁻ v : Space d, ((∑' k : ℤ, Φ k v ^ q) ^ (1 / q)) ^ a' ∂(shellMeasure d n)) ^ (q / a') := by
    dsimp [positiveLp]
    rw [← ENNReal.rpow_mul, one_div_mul_eq_div]
    have h1 : (∫⁻ v : Space d,
          ((∫⁻ x : Space d, ENNReal.ofReal ‖∑ j ∈ Finset.range J, H j v (fun i => (x i : UnitAddCircle))‖ ^ b' ∂torusMeasure d) ^ (1 / b')) ^ a'
          ∂(shellMeasure d n)) ≤
        ENNReal.ofReal ((R ^ (b' / b_minus)) ^ (1 / b')) ^ a' *
          ∫⁻ v : Space d, ((∑' k : ℤ, Φ k v ^ q) ^ (1 / q)) ^ a' ∂(shellMeasure d n) := by
      rw [← lintegral_const_mul _ (((Measurable.ennreal_tsum fun k => (hΦ_meas k).pow_const q).pow_const (1 / q)).pow_const a')]
      refine lintegral_mono fun v => ?_
      rw [← ENNReal.mul_rpow_of_nonneg _ _ ha'0.le]
      exact ENNReal.rpow_le_rpow (hv_bound v) ha'0.le
    refine (ENNReal.rpow_le_rpow h1 (by positivity)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_div_cancel₀ _ ha'0.ne',
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (Real.rpow_pos_of_pos (lt_trans zero_lt_one hρ1) _).le _) _) hq0.le,
      ← Real.rpow_mul (Real.rpow_nonneg (Real.rpow_pos_of_pos (lt_trans zero_lt_one hρ1) _).le _),
      one_div_mul_eq_div]
  calc (positiveLp a' (fun v : Space d =>
          positiveLp b' (fun x : Space d =>
            ENNReal.ofReal ‖∑ j ∈ Finset.range J, H j v (fun i => (x i : UnitAddCircle))‖)
            (torusMeasure d)) (shellMeasure d n)) ^ q
      ≤ ENNReal.ofReal ((R ^ (b' / b_minus)) ^ (q / b')) *
          (ENNReal.ofReal ((2 : ℝ) ^ q * ((C_m * W_α) ^ q + (C_p * W_β) ^ q)) * ∑' j : ℤ, M j ^ q) :=
        hlhs_le.trans (mul_le_mul' le_rfl (hmink.trans htsum_Φ))
    _ = ENNReal.ofReal C_sp * ∑ j ∈ Finset.range J,
          (ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * (d : ℝ) * (1 / r - 1 / b'))) *
            positiveLp a' (fun v : Space d =>
              positiveLp r (fun x : Space d =>
                ENNReal.ofReal ‖H j v (fun i => (x i : UnitAddCircle))‖)
                (torusMeasure d)) (shellMeasure d n)) ^ q := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hsum_M]
        have hc : (R ^ (b' / b_minus)) ^ (q / b') * ((2 : ℝ) ^ q * ((C_m * W_α) ^ q + (C_p * W_β) ^ q)) = C_sp := by
          dsimp only [C_sp]; ring
        rw [hc]
        refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
        rw [hM_eq j hj]

end H3Assembly
section H2Main

open MeasureTheory Set Function OMA.S_arxiv_2606_29993_c2 OMA.P_arxiv_2606_29993_c2_Base
open OMA.P_arxiv_2606_29993_c2_Dyadic OMA.P_arxiv_2606_29993_c2_Top OMA.P_arxiv_2606_29993_c2_Interp
open scoped ENNReal FourierTransform Real SchwartzMap BigOperators

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem perKernel1D_sum (l : ℤ) (hl : -1 ≤ l) (N : ℤ) (hN : (2 ^ (l + 1).toNat : ℤ) ≤ N) (x : UnitAddCircle) :
    perKernel1D l x = ∑ n ∈ Finset.Icc (-N) N, baseBumpSchwartz ((2 : ℝ) ^ (-l) * (n : ℝ)) * fourier n x := by
  unfold perKernel1D
  refine Finset.sum_subset (Finset.Icc_subset_Icc (by linarith) hN) fun n _ hn => ?_
  have hgt : (2 ^ (l + 1).toNat : ℤ) < |n| := by
    by_contra h
    exact hn (Finset.mem_Icc.mpr (abs_le.mp (not_lt.mp h)))
  have hgt' : (2 : ℝ) ^ (l + 1) < |(n : ℝ)| := by
    have h1 : ((2 ^ (l + 1).toNat : ℤ) : ℝ) < ((|n| : ℤ) : ℝ) := by exact_mod_cast hgt
    have h2 : (2 : ℝ) ^ (l + 1) = ((2 ^ (l + 1).toNat : ℤ) : ℝ) := by
      push_cast
      rw [← zpow_natCast, Int.toNat_of_nonneg (by linarith)]
    rw [h2]; simpa using h1
  rw [baseBump_eq_zero, zero_mul]
  rw [abs_mul, abs_of_pos (zpow_pos zero_lt_two _)]
  calc (1 : ℝ) ≤ (2 : ℝ) ^ (-l) * (2 : ℝ) ^ (l + 1) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show -l + (l + 1) = 1 by ring]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hgt'.le (zpow_pos zero_lt_two _).le

theorem perKernel_sum {d : ℕ} (l : ℤ) (hl : -1 ≤ l) (N : ℤ) (hN : (2 ^ (l + 1).toNat : ℤ) ≤ N)
    (z : UnitAddTorus (Fin d)) :
    perKernel l z = ∑ k ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc (-N) N),
      spaceBump d (fun m => (2 : ℝ) ^ (-l) * (k m : ℝ)) * UnitAddTorus.mFourier k z := by
  unfold perKernel
  simp only [perKernel1D_sum l hl N hN]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.prod_mul_distrib]
  rfl

/-- Frequency box containing the support of the wide multiplier. -/
noncomputable def wbox (d j : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(2 ^ (j + 3) : ℤ)) (2 ^ (j + 3) : ℤ))

theorem spaceKernelWide_sum {d : ℕ} (j : ℕ) (z : UnitAddTorus (Fin d)) :
    spaceKernelWide j z = ∑ k ∈ wbox d j, spaceMultWide j k * UnitAddTorus.mFourier k z := by
  unfold spaceKernelWide wbox
  rw [perKernel_sum ((j : ℤ) + 2) (by omega) (2 ^ (j + 3))
      (by rw [show ((j : ℤ) + 2 + 1).toNat = j + 3 by omega]),
    perKernel_sum ((j : ℤ) - 1) (by omega) (2 ^ (j + 3))
      (by rw [show ((j : ℤ) - 1 + 1).toNat = j by omega]; exact pow_le_pow_right₀ (by norm_num) (by omega)),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold spaceMultWide; ring

theorem norm_spaceBump_le {d : ℕ} (ξ : Fin d → ℝ) : ‖spaceBump d ξ‖ ≤ 1 := by
  unfold spaceBump
  rw [norm_prod]
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => norm_baseBump_le_one _

theorem norm_spaceMultWide_le {d : ℕ} (j : ℕ) (k : Fin d → ℤ) : ‖spaceMultWide j k‖ ≤ 2 := by
  unfold spaceMultWide
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_spaceBump_le (d := d) (fun m => (2 : ℝ) ^ (-((j : ℤ) + 2)) * (k m : ℝ)),
    norm_spaceBump_le (d := d) (fun m => (2 : ℝ) ^ (-((j : ℤ) - 1)) * (k m : ℝ))]

theorem norm_timeMultWide_le (i : ℤ) (τ : ℝ) : ‖timeMultWide i τ‖ ≤ 2 := by
  unfold timeMultWide
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_baseBump_le_one ((2 : ℝ) ^ (-(i + 2) : ℤ) * τ), norm_baseBump_le_one ((2 : ℝ) ^ (-(i - 1) : ℤ) * τ)]

theorem timeMultWide_continuous (i : ℤ) : Continuous (timeMultWide i) := by
  unfold timeMultWide
  exact (baseBumpSchwartz.continuous.comp (continuous_const.mul continuous_id)).sub
    (baseBumpSchwartz.continuous.comp (continuous_const.mul continuous_id))

theorem timeMultWide_eq_one (i : ℤ) (τ : ℝ) (hlo : (2 : ℝ) ^ (i - 1 : ℤ) ≤ |τ|) (hhi : |τ| ≤ (2 : ℝ) ^ (i + 1 : ℤ)) :
    timeMultWide i τ = 1 := by
  have h1 : |(2 : ℝ) ^ (-(i + 2) : ℤ) * τ| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (zpow_pos zero_lt_two _)]
    refine (mul_le_mul_of_nonneg_left hhi (zpow_nonneg zero_le_two _)).trans_eq ?_
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show -(i + 2) + (i + 1) = -1 by ring]; norm_num
  have h2 : 1 ≤ |(2 : ℝ) ^ (-(i - 1) : ℤ) * τ| := by
    rw [abs_mul, abs_of_pos (zpow_pos zero_lt_two _)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hlo (zpow_nonneg zero_le_two _))
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show -(i - 1) + (i - 1) = 0 by ring, zpow_zero]
  unfold timeMultWide
  rw [baseBump_eq_one h1, baseBump_eq_zero h2, sub_zero]

theorem spaceMultWide_eq_one {d : ℕ} (j : ℕ) (k : Fin d → ℤ)
    (hhi : ∀ m : Fin d, |(k m : ℝ)| ≤ (2 : ℝ) ^ ((j : ℤ) + 1))
    (hlo : ∃ m : Fin d, (2 : ℝ) ^ ((j : ℤ) - 1) < |(k m : ℝ)|) : spaceMultWide j k = 1 := by
  obtain ⟨m₀, hlo⟩ := hlo
  have hp1 : spaceBump d (fun m => (2 : ℝ) ^ (-((j : ℤ) + 2)) * (k m : ℝ)) = 1 :=
    Finset.prod_eq_one fun m _ => baseBump_eq_one (by
      rw [abs_mul, abs_of_pos (zpow_pos zero_lt_two _)]
      refine (mul_le_mul_of_nonneg_left (hhi m) (zpow_nonneg zero_le_two _)).trans_eq ?_
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show -((j : ℤ) + 2) + ((j : ℤ) + 1) = -1 by ring]; norm_num)
  have hp2 : spaceBump d (fun m => (2 : ℝ) ^ (-((j : ℤ) - 1)) * (k m : ℝ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ m₀) (baseBump_eq_zero (by
      rw [abs_mul, abs_of_pos (zpow_pos zero_lt_two _)]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hlo.le (zpow_nonneg zero_le_two _))
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show -((j : ℤ) - 1) + ((j : ℤ) - 1) = 0 by ring, zpow_zero]))
  unfold spaceMultWide
  rw [hp1, hp2, sub_zero]

theorem mode_orth {d : ℕ} (k l : Fin d → ℤ) :
    (∫ y : UnitAddTorus (Fin d), UnitAddTorus.mFourier l y * star (UnitAddTorus.mFourier k y)) =
      if k = l then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin d))) k l
  simp only [UnitAddTorus.mFourierLp] at h
  rw [ContinuousMap.inner_toLp] at h
  exact h

/-- The finite Fourier sum with Schwartz coefficients. -/
noncomputable def Gs {d : ℕ} (s : Finset (Fin d → ℤ)) (g : (Fin d → ℤ) → 𝓢(ℝ, ℂ))
    (z : ℝ × UnitAddTorus (Fin d)) : ℂ := ∑ k ∈ s, g k z.1 * UnitAddTorus.mFourier k z.2

theorem Gs_continuous {d : ℕ} (s : Finset (Fin d → ℤ)) (g : (Fin d → ℤ) → 𝓢(ℝ, ℂ)) : Continuous (Gs s g) := by
  unfold Gs
  exact continuous_finset_sum s fun k _ => ((g k).continuous.comp continuous_fst).mul
    ((UnitAddTorus.mFourier k).continuous.comp continuous_snd)

theorem Gs_integrable {d : ℕ} (s : Finset (Fin d → ℤ)) (g : (Fin d → ℤ) → 𝓢(ℝ, ℂ)) : Integrable (Gs s g) volume := by
  unfold Gs
  refine integrable_finset_sum s fun k _ => ?_
  have he : Integrable (fun y : UnitAddTorus (Fin d) => UnitAddTorus.mFourier k y) volume :=
    (UnitAddTorus.mFourier k).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact (g k).integrable.mul_prod he

theorem Gs_decay {d : ℕ} (s : Finset (Fin d → ℤ)) (g : (Fin d → ℤ) → 𝓢(ℝ, ℂ)) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ ∀ t y, R ≤ |t| → ‖Gs s g (t, y)‖ ≤ η := by
  choose C hC0 hC using fun k => (g k).decay 1 0
  have hS : 0 ≤ ∑ k ∈ s, C k := Finset.sum_nonneg fun k _ => (hC0 k).le
  refine ⟨(∑ k ∈ s, C k) / η + 1, by positivity, fun t y ht => ?_⟩
  have ht0 : 0 < |t| := lt_of_lt_of_le (by positivity) ht
  have h1 : ‖Gs s g (t, y)‖ ≤ (∑ k ∈ s, C k) / |t| := by
    unfold Gs
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_mul, norm_mFourier, mul_one, le_div_iff₀ ht0]
    have := hC k t
    simp only [pow_one, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    linarith [mul_comm |t| ‖g k t‖]
  refine h1.trans ?_
  rw [div_le_iff₀ ht0]
  have h2 : (∑ k ∈ s, C k) / η ≤ |t| := by linarith
  rw [div_le_iff₀ hη] at h2
  linarith

theorem Gs_coeff {d : ℕ} (s : Finset (Fin d → ℤ)) (g : (Fin d → ℤ) → 𝓢(ℝ, ℂ)) (k : Fin d → ℤ) (t : ℝ) :
    (∫ y : UnitAddTorus (Fin d), Gs s g (t, y) * star (UnitAddTorus.mFourier k y)) =
      if k ∈ s then g k t else 0 := by
  have h1 (y : UnitAddTorus (Fin d)) : Gs s g (t, y) * star (UnitAddTorus.mFourier k y) =
      ∑ l ∈ s, g l t * (UnitAddTorus.mFourier l y * star (UnitAddTorus.mFourier k y)) := by
    unfold Gs; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring
  have hi (l : Fin d → ℤ) : Integrable (fun y : UnitAddTorus (Fin d) =>
      g l t * (UnitAddTorus.mFourier l y * star (UnitAddTorus.mFourier k y))) volume :=
    (continuous_const.mul ((UnitAddTorus.mFourier l).continuous.mul
      (continuous_star.comp (UnitAddTorus.mFourier k).continuous))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [h1]
  rw [integral_finset_sum s (fun l _ => hi l)]
  simp only [integral_const_mul, mode_orth, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq s k (fun l => g l t)]

theorem T_op_Gs {d : ℕ} (i : ℤ) (j : ℕ) (s : Finset (Fin d → ℤ)) (g : (Fin d → ℤ) → 𝓢(ℝ, ℂ))
    (hs : ∀ k ∈ s, (∀ m : Fin d, |(k m : ℝ)| ≤ (2 : ℝ) ^ ((j : ℤ) + 1)) ∧
          (∃ m : Fin d, (2 : ℝ) ^ ((j : ℤ) - 1) < |(k m : ℝ)|))
    (hg : ∀ k ∈ s, ∀ τ : ℝ, (|τ| < (2 : ℝ) ^ (i - 1 : ℤ) ∨ (2 : ℝ) ^ (i + 1 : ℤ) < |τ|) → 𝓕 (g k) τ = 0)
    (v : Fin d → ℝ) (x : UnitAddTorus (Fin d)) :
    T_op (wbox d j) (spaceMultWide j) (timeMultWide i) (Gs s g) v x =
      ∑ k ∈ s, 𝓕 (g k) (-projection k v) * UnitAddTorus.mFourier k x := by
  have hsub : s ⊆ wbox d j := by
    intro k hk
    unfold wbox
    rw [Fintype.mem_piFinset]
    intro m
    rw [Finset.mem_Icc, ← abs_le]
    have h1 := (hs k hk).1 m
    have h2 : (2 : ℝ) ^ ((j : ℤ) + 1) ≤ ((2 ^ (j + 3) : ℤ) : ℝ) := by
      push_cast
      rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ one_le_two (by push_cast; omega)
    have h3 : ((|k m| : ℤ) : ℝ) ≤ ((2 ^ (j + 3) : ℤ) : ℝ) := by
      rw [Int.cast_abs]; exact h1.trans h2
    exact_mod_cast h3
  unfold T_op
  simp only [Gs_coeff]
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk => ?_
    simp only [if_pos hk]
    rw [spaceMultWide_eq_one j k (hs k hk).1 (hs k hk).2, one_mul]
    have he : 𝓕 (fun t : ℝ => g k t) (-projection k v) = 𝓕 (g k) (-projection k v) := by
      rw [SchwartzMap.fourier_coe]
    rw [he]
    by_cases h1 : |(-projection k v)| < (2 : ℝ) ^ (i - 1 : ℤ) ∨ (2 : ℝ) ^ (i + 1 : ℤ) < |(-projection k v)|
    · rw [hg k hk _ h1, mul_zero]
    · push_neg at h1
      rw [timeMultWide_eq_one i _ h1.1 h1.2, one_mul]
  · intro k _ hk
    simp only [if_neg hk]
    have h0 : 𝓕 (fun _ : ℝ => (0 : ℂ)) (-projection k v) = 0 := by
      rw [Real.fourier_real_eq_integral_exp_smul]; simp
    rw [h0, mul_zero, zero_mul]

theorem shell_mono' {d : ℕ} (n : ℤ) {a' a : ℝ} (ha' : 1 < a') (haa : a' ≤ a)
    (F : (Fin d → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ v, F v ^ a' ∂(shellMeasure d n)) ^ (1 / a') ≤
      ENNReal.ofReal ((4 : ℝ) ^ d) * (∫⁻ v, F v ^ a ∂(shellMeasure d n)) ^ (1 / a) := by
  have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  rcases haa.eq_or_lt with h | h
  · subst h
    calc _ = 1 * (∫⁻ v, F v ^ a' ∂(shellMeasure d n)) ^ (1 / a') := (one_mul _).symm
      _ ≤ _ := mul_le_mul' (ENNReal.one_le_ofReal.mpr h4) le_rfl
  · refine (shell_Lp_mono n (by linarith) h F hF).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    have h1 : 1 / a' - 1 / a ≤ 1 := by
      have h2 : 1 / a' ≤ 1 := (div_le_one (by linarith)).mpr ha'.le
      have h3 : 0 ≤ 1 / a := div_nonneg zero_le_one (by linarith)
      linarith
    calc ((4 : ℝ) ^ d) ^ (1 / a' - 1 / a) ≤ ((4 : ℝ) ^ d) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h4 h1
      _ = _ := Real.rpow_one _

/-- Uniform `L¹` bound for the wide kernels. -/
theorem kernels_L1 (d : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ (i : ℤ) (j : ℕ),
    (∫⁻ x : UnitAddTorus (Fin d), ‖spaceKernelWide j x‖ₑ) * ∫⁻ u : ℝ, ‖timeKernelWide i u‖ₑ ≤ ENNReal.ofReal B := by
  have hfin : ∫⁻ y : ℝ, ENNReal.ofReal ‖baseKernel y‖ ≠ ⊤ := by
    simpa using baseKernel_Lp_ne_top 1 le_rfl
  let B0 : ℝ≥0∞ := (ENNReal.ofReal ((4 : ℝ) ^ d + 1) * (∫⁻ y : ℝ, ENNReal.ofReal ‖baseKernel y‖) ^ d) *
    (2 * ∫⁻ y : ℝ, ENNReal.ofReal ‖baseKernel y‖)
  have hB0 : B0 ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hfin))
    (ENNReal.mul_ne_top (by simp) hfin)
  refine ⟨B0.toReal + 1, by positivity, fun i j => ?_⟩
  have h1 := spaceKernelWide_Lp_le (d := d) j (le_refl (1 : ℝ))
  simp only [div_one, sub_self, mul_zero, Real.rpow_zero, mul_one, ENNReal.rpow_one, ofReal_norm] at h1
  have h2 := timeKernelWide_L1_le i
  simp only [ofReal_norm] at h2
  calc _ ≤ B0 := by
        dsimp only [B0]
        simp only [ofReal_norm]
        exact mul_le_mul' h1 h2
    _ = ENNReal.ofReal B0.toReal := (ENNReal.ofReal_toReal hB0).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

/-- Level sets of a function. -/
def lev {d : ℕ} (G : ℝ × UnitAddTorus (Fin d) → ℂ) (l : ℤ) : Set (ℝ × UnitAddTorus (Fin d)) :=
  {z | (2 : ℝ) ^ l < ‖G z‖ ∧ ‖G z‖ ≤ (2 : ℝ) ^ (l + 1)}

theorem lev_meas {d : ℕ} {G : ℝ × UnitAddTorus (Fin d) → ℂ} (hG : Continuous G) (l : ℤ) : MeasurableSet (lev G l) :=
  (measurableSet_lt measurable_const hG.norm.measurable).inter (measurableSet_le hG.norm.measurable measurable_const)

theorem lev_disj {d : ℕ} (G : ℝ × UnitAddTorus (Fin d) → ℂ) : Pairwise (Function.onFun Disjoint (lev G)) := by
  have key : ∀ a b : ℤ, a < b → ∀ z, z ∈ lev G a → z ∈ lev G b → False := by
    intro a b hab z ha hb
    have h1 : (2 : ℝ) ^ (a + 1) ≤ (2 : ℝ) ^ b := zpow_le_zpow_right₀ one_le_two (by omega)
    exact absurd (ha.2.trans h1) (not_le.mpr hb.1)
  intro a b hab
  refine Set.disjoint_left.mpr fun z ha hb => ?_
  rcases lt_or_gt_of_ne hab with h | h
  · exact key a b h z ha hb
  · exact key b a h z hb ha

theorem lev_cov {d : ℕ} (G : ℝ × UnitAddTorus (Fin d) → ℂ) (z) (hz : G z ≠ 0) : ∃ l, z ∈ lev G l := by
  obtain ⟨l, h1, h2⟩ := exists_mem_Ioc_zpow (norm_pos_iff.mpr hz) (one_lt_two : (1 : ℝ) < 2)
  exact ⟨l, h1, h2⟩

theorem lev_sum {d : ℕ} {G : ℝ × UnitAddTorus (Fin d) → ℂ} (hG : Continuous G) {r : ℝ} (hr : 0 < r) :
    ∑' l : ℤ, ENNReal.ofReal ((2 : ℝ) ^ l) ^ r * volume (lev G l) ≤ ∫⁻ z, ‖G z‖ₑ ^ r := by
  calc ∑' l : ℤ, ENNReal.ofReal ((2 : ℝ) ^ l) ^ r * volume (lev G l)
      ≤ ∑' l : ℤ, ∫⁻ z in lev G l, ‖G z‖ₑ ^ r := by
        refine ENNReal.tsum_le_tsum fun l => ?_
        rw [← setLIntegral_const]
        refine setLIntegral_mono' (lev_meas hG l) fun z hz => ENNReal.rpow_le_rpow ?_ hr.le
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hz.1.le
    _ = ∫⁻ z in ⋃ l, lev G l, ‖G z‖ₑ ^ r := (lintegral_iUnion (lev_meas hG) (lev_disj G) _).symm
    _ ≤ _ := setLIntegral_le_lintegral _ _

theorem lev_piece {d : ℕ} {G : ℝ × UnitAddTorus (Fin d) → ℂ} (hG : Continuous G) (l : ℤ) {e : ℝ} (he : 0 < e) :
    ∫⁻ z, ‖(lev G l).indicator G z‖ₑ ^ e ≤ ENNReal.ofReal ((2 : ℝ) ^ (l + 1)) ^ e * volume (lev G l) := by
  have h1 (z) : ‖(lev G l).indicator G z‖ₑ ^ e = (lev G l).indicator (fun z => ‖G z‖ₑ ^ e) z := by
    by_cases hz : z ∈ lev G l
    · simp only [Set.indicator_of_mem hz]
    · simp only [Set.indicator_of_notMem hz, enorm_zero, ENNReal.zero_rpow_of_pos he]
  simp only [h1]
  rw [lintegral_indicator (lev_meas hG l), ← setLIntegral_const]
  refine setLIntegral_mono' (lev_meas hG l) fun z hz => ENNReal.rpow_le_rpow ?_ he.le
  rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hz.2

/-- The mixed norm bound on the torus side. -/
theorem T_op_mixed (d' : ℕ) {r a : ℝ} (hr : 1 < r) (hr2 : r < 2) (hra : r ≤ a) (har : a < r / (r - 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n i : ℤ) (j : ℕ) (s : Finset (Fin (d' + 1) → ℤ)) (g : (Fin (d' + 1) → ℤ) → 𝓢(ℝ, ℂ)),
      (∫⁻ v : Fin (d' + 1) → ℝ, ((∫⁻ x : UnitAddTorus (Fin (d' + 1)),
        ‖T_op (wbox (d' + 1) j) (spaceMultWide j) (timeMultWide i) (Gs s g) v x‖ₑ ^ r) ^ (1 / r)) ^ a
          ∂(shellMeasure (d' + 1) n)) ^ (1 / a) ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ (-((n : ℝ) + (j : ℝ)) * (1 - 1 / r))) *
        (∫⁻ z : ℝ × UnitAddTorus (Fin (d' + 1)), ‖Gs s g z‖ₑ ^ r) ^ (1 / r) := by
  have hr0 : 0 < r := by linarith
  obtain ⟨B, hB, hBK⟩ := kernels_L1 (d' + 1)
  let K : ℝ := 64 * (4 : ℝ) ^ d'
  have hK : 0 < K := by positivity
  let A : ℝ := 2 * B + 4 * K + 1
  have hA : 0 < A := by positivity
  have hA2 : 4 * K ≤ A ^ 2 := by
    have h1 : 1 ≤ A := by dsimp only [A]; linarith
    have h2 : 4 * K ≤ A := by dsimp only [A]; linarith
    nlinarith
  have hV : (1 : ℝ) ≤ (4 : ℝ) ^ (d' + 1) := one_le_pow₀ (by norm_num)
  obtain ⟨C, hC, hmain⟩ := interp_sum (V := Fin (d' + 1) → ℝ) (volume : Measure (UnitAddTorus (Fin (d' + 1))))
    hr hr2 hra har hA hV
  refine ⟨C * A, by positivity, fun n i j s g => ?_⟩
  let G := Gs s g
  have hGc : Continuous G := Gs_continuous s g
  have hGi : Integrable G volume := Gs_integrable s g
  let T := T_op (wbox (d' + 1) j) (spaceMultWide j) (timeMultWide i)
  let L : ℝ := (2 : ℝ) ^ (-(n + (j : ℤ)))
  have hL : 0 < L := zpow_pos zero_lt_two _
  let c : ℝ≥0∞ := ENNReal.ofReal L⁻¹
  have hcL : ENNReal.ofReal L * c = 1 := by
    dsimp only [c]; rw [← ENNReal.ofReal_mul hL.le, mul_inv_cancel₀ hL.ne', ENNReal.ofReal_one]
  have hpi (l : ℤ) : Integrable ((lev G l).indicator G) volume := hGi.indicator (lev_meas hGc l)
  have hTc (h : ℝ × UnitAddTorus (Fin (d' + 1)) → ℂ) (hh : Integrable h volume) : Measurable (fun p : (Fin (d' + 1) → ℝ) × UnitAddTorus (Fin (d' + 1)) =>
      ‖T h p.1 p.2‖ₑ) :=
    (T_op_continuous (wbox (d' + 1) j) (spaceMultWide j) (timeMultWide i) (timeMultWide_continuous i) h hh).enorm.measurable
  haveI : IsFiniteMeasure (shellMeasure (d' + 1) n) :=
    ⟨lt_of_le_of_lt (shellMeasure_univ_le (d' + 1) n) ENNReal.ofReal_lt_top⟩
  have h1 (l : ℤ) (v : Fin (d' + 1) → ℝ) : ∫⁻ x, c * ‖T ((lev G l).indicator G) v x‖ₑ ≤
      ENNReal.ofReal (A * (2 : ℝ) ^ l) * (c * volume (lev G l)) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hE := T_op_L1_endpoint (wbox (d' + 1) j) (spaceMultWide j) (timeMultWide i) (timeKernelWide i)
      (fourier_timeKernelWide i) (spaceKernelWide j) (spaceKernelWide_continuous j) (spaceKernelWide_sum j)
      _ (hpi l) v
    have hP := lev_piece hGc l (zero_lt_one (α := ℝ))
    simp only [ENNReal.rpow_one] at hP
    calc c * ∫⁻ x, ‖T ((lev G l).indicator G) v x‖ₑ
        ≤ c * (ENNReal.ofReal B * (ENNReal.ofReal ((2 : ℝ) ^ (l + 1)) * volume (lev G l))) :=
          mul_le_mul' le_rfl (hE.trans (mul_le_mul' (hBK i j) hP))
      _ = ENNReal.ofReal (B * (2 : ℝ) ^ (l + 1)) * (c * volume (lev G l)) := by
          rw [ENNReal.ofReal_mul hB.le]; ring
      _ ≤ _ := by
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
          rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
          have : 0 < (2 : ℝ) ^ l := zpow_pos zero_lt_two _
          dsimp only [A]; nlinarith
  have h2 (l : ℤ) : ∫⁻ v, (∫⁻ x, (c * ‖T ((lev G l).indicator G) v x‖ₑ) ^ (2 : ℝ)) ∂(shellMeasure (d' + 1) n) ≤
      ENNReal.ofReal (A * (2 : ℝ) ^ l) ^ (2 : ℝ) * (c * volume (lev G l)) := by
    obtain ⟨R, hR, hRd⟩ := Gs_decay s g (zpow_pos zero_lt_two l : (0 : ℝ) < 2 ^ l)
    have hsub : lev G l ⊆ Icc (-R) R ×ˢ univ := by
      intro z hz
      refine ⟨abs_le.mp ?_, mem_univ _⟩
      by_contra hlt
      exact absurd (hRd z.1 z.2 (not_le.mp hlt).le) (not_le.mpr hz.1)
    have hfin : volume (lev G l) < ⊤ := by
      refine (measure_mono hsub).trans_lt ?_
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
    haveI : IsFiniteMeasure (volume.restrict (lev G l)) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    have hmem : MemLp ((lev G l).indicator G) 2 volume := by
      rw [memLp_indicator_iff_restrict (lev_meas hGc l)]
      refine MemLp.of_bound hGc.aestronglyMeasurable ((2 : ℝ) ^ (l + 1)) ?_
      exact (ae_restrict_iff' (lev_meas hGc l)).mpr (Filter.Eventually.of_forall fun z hz => hz.2)
    have hE := T_op_L2_endpoint n j (wbox (d' + 1) j) (spaceMultWide j) (timeMultWide i)
      (fun k _ => norm_spaceMultWide_le j k) (fun k _ h => (spaceMultWide_support j k h).2)
      (timeMultWide_continuous i) (norm_timeMultWide_le i) ((lev G l).indicator G)
      (hGc.stronglyMeasurable.indicator (lev_meas hGc l)) hmem (R + 1) (by linarith)
      (fun t y ht => Set.indicator_of_notMem (fun hz => by
        have := abs_le.mpr (hsub hz).1
        dsimp only at this; linarith) _)
    simp only [sq_e] at hE
    have hP := lev_piece hGc l (zero_lt_two (α := ℝ))
    have hc2 (v : Fin (d' + 1) → ℝ) (x : UnitAddTorus (Fin (d' + 1))) : (c * ‖T ((lev G l).indicator G) v x‖ₑ) ^ (2 : ℝ) =
        c ^ (2 : ℝ) * ‖T ((lev G l).indicator G) v x‖ₑ ^ (2 : ℝ) := ENNReal.mul_rpow_of_nonneg _ _ zero_le_two
    have hctop : c ^ (2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg zero_le_two ENNReal.ofReal_ne_top
    simp only [hc2, lintegral_const_mul' _ _ hctop]
    calc c ^ (2 : ℝ) * ∫⁻ v, (∫⁻ x, ‖T ((lev G l).indicator G) v x‖ₑ ^ (2 : ℝ)) ∂(shellMeasure (d' + 1) n)
        ≤ c ^ (2 : ℝ) * (ENNReal.ofReal (K * L) * (ENNReal.ofReal ((2 : ℝ) ^ (l + 1)) ^ (2 : ℝ) * volume (lev G l))) :=
          mul_le_mul' le_rfl (hE.trans (mul_le_mul' le_rfl hP))
      _ = (ENNReal.ofReal L * c) * ((ENNReal.ofReal K * ENNReal.ofReal ((2 : ℝ) ^ (l + 1)) ^ (2 : ℝ)) * (c * volume (lev G l))) := by
          rw [ENNReal.ofReal_mul hK.le, show c ^ (2 : ℝ) = c * c by rw [ENNReal.rpow_two, sq]]; ring
      _ = (ENNReal.ofReal K * ENNReal.ofReal ((2 : ℝ) ^ (l + 1)) ^ (2 : ℝ)) * (c * volume (lev G l)) := by rw [hcL, one_mul]
      _ ≤ _ := by
          refine mul_le_mul' ?_ le_rfl
          have hp : 0 < (2 : ℝ) ^ l := zpow_pos zero_lt_two _
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two, ← ENNReal.ofReal_mul hK.le]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_two, Real.rpow_two]
          calc K * ((2 : ℝ) ^ l * 2) ^ 2 = 4 * K * ((2 : ℝ) ^ l) ^ 2 := by ring
            _ ≤ A ^ 2 * ((2 : ℝ) ^ l) ^ 2 := mul_le_mul_of_nonneg_right hA2 (sq_nonneg _)
            _ = _ := by ring
  have happ := hmain (shellMeasure (d' + 1) n) (shellMeasure_univ_le (d' + 1) n)
    (fun l v x => c * ‖T ((lev G l).indicator G) v x‖ₑ) (fun l => c * volume (lev G l))
    (fun v x => c * ‖T G v x‖ₑ) (fun l => (hTc _ (hpi l)).const_mul c) h1 h2
    (fun v x => by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl (T_op_le_tsum (wbox (d' + 1) j) (spaceMultWide j) (timeMultWide i) G hGi (lev G)
        (lev_meas hGc) (lev_disj G) (lev_cov G) v x))
  have ha0 : 0 < a := by linarith
  have hcr (e : ℝ) (he : 0 ≤ e) : c ^ e ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg he ENNReal.ofReal_ne_top
  have hleft : (∫⁻ v, ((∫⁻ x, (c * ‖T G v x‖ₑ) ^ r) ^ (1 / r)) ^ a ∂(shellMeasure (d' + 1) n)) ^ (1 / a) =
      c * (∫⁻ v, ((∫⁻ x, ‖T G v x‖ₑ ^ r) ^ (1 / r)) ^ a ∂(shellMeasure (d' + 1) n)) ^ (1 / a) := by
    have e1 (v : Fin (d' + 1) → ℝ) : ((∫⁻ x, (c * ‖T G v x‖ₑ) ^ r) ^ (1 / r)) ^ a =
        c ^ a * ((∫⁻ x, ‖T G v x‖ₑ ^ r) ^ (1 / r)) ^ a := by
      simp only [ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
      rw [lintegral_const_mul' _ _ (hcr r hr0.le), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_mul c, mul_one_div_cancel hr0.ne', ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ ha0.le]
    simp only [e1]
    rw [lintegral_const_mul' _ _ (hcr a ha0.le), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul c, mul_one_div_cancel ha0.ne', ENNReal.rpow_one]
  have hright : (∑' l : ℤ, ENNReal.ofReal (A * (2 : ℝ) ^ l) ^ r * (c * volume (lev G l))) ^ (1 / r) ≤
      ENNReal.ofReal A * c ^ (1 / r) * (∫⁻ z, ‖G z‖ₑ ^ r) ^ (1 / r) := by
    have e1 (l : ℤ) : ENNReal.ofReal (A * (2 : ℝ) ^ l) ^ r * (c * volume (lev G l)) =
        (ENNReal.ofReal A ^ r * c) * (ENNReal.ofReal ((2 : ℝ) ^ l) ^ r * volume (lev G l)) := by
      rw [ENNReal.ofReal_mul hA.le, ENNReal.mul_rpow_of_nonneg _ _ hr0.le]; ring
    simp only [e1]
    rw [ENNReal.tsum_mul_left]
    refine (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (lev_sum hGc hr0)) (by positivity)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul (ENNReal.ofReal A), mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
  rw [hleft] at happ
  have hfac : ENNReal.ofReal L * c ^ (1 / r) = ENNReal.ofReal ((2 : ℝ) ^ (-((n : ℝ) + (j : ℝ)) * (1 - 1 / r))) := by
    dsimp only [c]
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← ENNReal.ofReal_mul hL.le]
    congr 1
    rw [Real.inv_rpow hL.le, ← Real.rpow_neg hL.le]
    conv_lhs => rw [show L * L ^ (-(1 / r)) = L ^ (1 : ℝ) * L ^ (-(1 / r)) by rw [Real.rpow_one]]
    rw [← Real.rpow_add hL]
    dsimp only [L]
    rw [← Real.rpow_intCast, ← Real.rpow_mul zero_le_two]
    congr 1; push_cast; ring
  calc (∫⁻ v, ((∫⁻ x, ‖T G v x‖ₑ ^ r) ^ (1 / r)) ^ a ∂(shellMeasure (d' + 1) n)) ^ (1 / a)
      = ENNReal.ofReal L * (c * (∫⁻ v, ((∫⁻ x, ‖T G v x‖ₑ ^ r) ^ (1 / r)) ^ a ∂(shellMeasure (d' + 1) n)) ^ (1 / a)) := by
        rw [← mul_assoc, hcL, one_mul]
    _ ≤ ENNReal.ofReal L * (ENNReal.ofReal C * (ENNReal.ofReal A * c ^ (1 / r) * (∫⁻ z, ‖G z‖ₑ ^ r) ^ (1 / r))) :=
        mul_le_mul' le_rfl (happ.trans (mul_le_mul' le_rfl hright))
    _ = (ENNReal.ofReal C * ENNReal.ofReal A) * (ENNReal.ofReal L * c ^ (1 / r)) * (∫⁻ z, ‖G z‖ₑ ^ r) ^ (1 / r) := by ring
    _ = _ := by
        rw [hfac, ← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_mul (by positivity)]

theorem H2_main : H2 := by
  intro d r a' hd hr hr2 ha' har
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have hr0 : 0 < r := by linarith
  let a : ℝ := max r a'
  have hra : r ≤ a := le_max_left _ _
  have ha'a : a' ≤ a := le_max_right _ _
  have har' : a < r / (r - 1) := by
    refine max_lt ?_ har
    rw [lt_div_iff₀ (by linarith)]; nlinarith
  obtain ⟨C, hC, hmain⟩ := T_op_mixed d' hr hr2 hra har'
  refine ⟨(4 : ℝ) ^ (d' + 1) * C, by positivity, fun n i j s g hs hg => ?_⟩
  have hin (v : Space (d' + 1)) :
      positiveLp r (fun x : Space (d' + 1) => ENNReal.ofReal ‖∑ k ∈ s, 𝓕 (g k) (-projection k v) * character k x‖)
        (torusMeasure (d' + 1)) =
      (∫⁻ x : UnitAddTorus (Fin (d' + 1)),
        ‖T_op (wbox (d' + 1) j) (spaceMultWide j) (timeMultWide i) (Gs s g) v x‖ₑ ^ r) ^ (1 / r) := by
    simp only [T_op_Gs i j s g hs hg]
    rw [← torusMeasure_lintegral_eq (d' + 1) (fun x => ‖∑ k ∈ s, 𝓕 (g k) (-projection k v) * UnitAddTorus.mFourier k x‖ₑ ^ r)]
    simp only [positiveLp, character_eq_mFourier, ofReal_norm]
  have hout : positiveLp r (fun z : ℝ × Space (d' + 1) => ENNReal.ofReal ‖∑ k ∈ s, g k z.1 * character k z.2‖)
        ((volume : Measure ℝ).prod (torusMeasure (d' + 1))) =
      (∫⁻ z : ℝ × UnitAddTorus (Fin (d' + 1)), ‖Gs s g z‖ₑ ^ r) ^ (1 / r) := by
    rw [← torusMeasure_prod_lintegral_eq (d' + 1) (fun z => ‖Gs s g z‖ₑ ^ r)
      ((Gs_continuous s g).enorm.measurable.pow_const r)]
    simp only [positiveLp, character_eq_mFourier, ofReal_norm, Gs]
  rw [hout]
  simp only [hin]
  have hm : Measurable (fun v : Fin (d' + 1) → ℝ => (∫⁻ x : UnitAddTorus (Fin (d' + 1)),
        ‖T_op (wbox (d' + 1) j) (spaceMultWide j) (timeMultWide i) (Gs s g) v x‖ₑ ^ r) ^ (1 / r)) := by
    have h1 : Measurable (fun p : (Fin (d' + 1) → ℝ) × UnitAddTorus (Fin (d' + 1)) =>
        ‖T_op (wbox (d' + 1) j) (spaceMultWide j) (timeMultWide i) (Gs s g) p.1 p.2‖ₑ ^ r) :=
      (T_op_continuous (wbox (d' + 1) j) (spaceMultWide j) (timeMultWide i) (timeMultWide_continuous i) _
        (Gs_integrable s g)).enorm.measurable.pow_const r
    exact h1.lintegral_prod_right'.pow_const _
  refine (shell_mono' n ha' ha'a _ hm).trans ?_
  refine (mul_le_mul' le_rfl (hmain n i j s g)).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc]

end H2Main
section KMarc

open MeasureTheory Set Function OMA.S_arxiv_2606_29993_c2 OMA.P_arxiv_2606_29993_c2_Base
open scoped ENNReal FourierTransform Real SchwartzMap BigOperators

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs (AddCircle.haarAddCircle : Measure UnitAddCircle).IsAddHaarMeasure
local instance : (volume : Measure UnitAddCircle).IsNegInvariant :=
  inferInstanceAs (Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts UnitAddCircle)).IsNegInvariant
local instance (d : ℕ) : (volume : Measure (UnitAddTorus (Fin d))).IsAddLeftInvariant :=
  inferInstanceAs (Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle))).IsAddLeftInvariant
local instance (d : ℕ) : (volume : Measure (UnitAddTorus (Fin d))).IsAddRightInvariant :=
  inferInstance
local instance (d : ℕ) : (volume : Measure (UnitAddTorus (Fin d))).IsNegInvariant :=
  inferInstanceAs (Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle))).IsNegInvariant
local instance (d : ℕ) : SigmaFinite (torusMeasure d) := by
  unfold torusMeasure; infer_instance

theorem kernel_marc {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
    [MeasurableNeg G] (μ : Measure G) [SigmaFinite μ]
    (hadd : ∀ a : G, MeasurePreserving (fun x => x + a) μ μ)
    (hneg : MeasurePreserving (fun x => -x) μ μ)
    {m : ℕ} (hm : 1 ≤ m) {q r : ℝ} (hq1 : 1 < q) (hqr : q < r)
    (K : ℤ → G → ℝ≥0∞) (hK : ∀ l, Measurable (K l))
    (hKb : ∀ σ : ℝ, 1 ≤ σ → ∃ C : ℝ, 0 < C ∧ ∀ l : ℤ, (∫⁻ x, K l x ^ σ ∂μ) ^ (1 / σ) ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ ((m : ℝ) * (l : ℝ) * (1 - 1 / σ)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : G → ℝ≥0∞, Measurable u →
      ∑' l : ℤ, (ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ) * (1 / q - 1 / r) * (l : ℝ))) *
        (∫⁻ x, (∫⁻ y, K l (x - y) * u y ∂μ) ^ r ∂μ) ^ (1 / r)) ^ q ≤
      ENNReal.ofReal C * ∫⁻ x, u x ^ q ∂μ := by
  have hr1 : 1 < r := hq1.trans hqr
  have hr0 : 0 < r := by linarith
  have hKu (l : ℤ) (u : G → ℝ≥0∞) (hu : Measurable u) :
      Measurable (fun x => ∫⁻ y, K l (x - y) * u y ∂μ) := by
    have h : Measurable (fun z : G × G => K l (z.1 - z.2) * u z.2) :=
      ((hK l).comp (measurable_fst.sub measurable_snd)).mul (hu.comp measurable_snd)
    exact h.lintegral_prod_right'
  have key : ∀ s : ℝ, 1 < s → s < r → ∃ C : ℝ, 0 < C ∧ ∀ (l : ℤ) (u : G → ℝ≥0∞), Measurable u →
      (∫⁻ x, (∫⁻ y, K l (x - y) * u y ∂μ) ^ r ∂μ) ^ (1 / r) ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ ((m : ℝ) * (l : ℝ) * (1 / s - 1 / r))) *
          (∫⁻ x, u x ^ s ∂μ) ^ (1 / s) := by
    intro s hs1 hsr
    have hs0 : 0 < s := by linarith
    have h1s : 1 / s < 1 := (div_lt_one hs0).mpr hs1
    have h1r : 0 < 1 / r := one_div_pos.mpr hr0
    have hrs : 1 / r < 1 / s := (one_div_lt_one_div hr0 hs0).mpr hsr
    have hden : 0 < 1 + 1 / r - 1 / s := by linarith
    have hσ1 : 1 ≤ 1 / (1 + 1 / r - 1 / s) := by rw [one_le_div hden]; linarith
    have hinv : 1 / (1 / (1 + 1 / r - 1 / s)) = 1 + 1 / r - 1 / s := one_div_one_div _
    obtain ⟨C, hC, hb⟩ := hKb _ hσ1
    refine ⟨C, hC, fun l u hu => ?_⟩
    refine (young_convolution_ennreal μ hadd hneg hs1.le hσ1 hr1.le (by rw [hinv]; ring)
      (K l) u (hK l) hu).trans (mul_le_mul' ?_ le_rfl)
    have h := hb l
    rwa [show 1 - 1 / (1 / (1 + 1 / r - 1 / s)) = 1 / s - 1 / r by rw [hinv]; ring] at h
  have hs₀1 : 1 < (1 + q) / 2 := by linarith
  have hs₀q : (1 + q) / 2 < q := by linarith
  have hqs₁ : q < (q + r) / 2 := by linarith
  have hs₁r : (q + r) / 2 < r := by linarith
  obtain ⟨C₀, hC₀, hb0⟩ := key _ hs₀1 (hs₀q.trans hqr)
  obtain ⟨C₁, hC₁, hb1⟩ := key _ (hq1.trans hqs₁) hs₁r
  have hM := fun u hu => marcinkiewicz_dyadic_sum μ hm hs₀1 hs₀q hqs₁ hs₁r hC₀ hC₁
    (fun l u => (∫⁻ x, (∫⁻ y, K l (x - y) * u y ∂μ) ^ r ∂μ) ^ (1 / r)) (by
      intro l u v hu hv
      have h1 : ∀ x, (∫⁻ y, K l (x - y) * (u + v) y ∂μ) =
          (∫⁻ y, K l (x - y) * u y ∂μ) + ∫⁻ y, K l (x - y) * v y ∂μ := by
        intro x
        simp_rw [Pi.add_apply, mul_add]
        exact lintegral_add_left
          (((hK l).comp (measurable_const.sub measurable_id)).mul hu) _
      simp only [h1]
      exact ENNReal.lintegral_Lp_add_le (hKu l u hu).aemeasurable (hKu l v hv).aemeasurable hr1.le)
    hb0 hb1 u hu
  refine ⟨_, ?_, hM⟩
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h2 : 0 < 1 - (2 : ℝ) ^ (-(m : ℝ)) := by
    rw [sub_pos, Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hm0)
  have h3 : 0 < q - (1 + q) / 2 := by linarith
  have h4 : 0 < (q + r) / 2 - q := by linarith
  have h5 : 0 < q := by linarith
  positivity

theorem time_marc (d : ℕ) {q r : ℝ} (hq1 : 1 < q) (hqr : q < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : ℝ → UnitAddTorus (Fin d) → ℂ) (A : ℤ → ℝ → UnitAddTorus (Fin d) → ℂ),
      Continuous (uncurry F) → (∀ i, Continuous (uncurry (A i))) →
      (∀ i t x, A i t x = ∫ τ : ℝ, timeKernel i (t - τ) * F τ x) →
      ∑' i : ℤ, (ENNReal.ofReal ((2 : ℝ) ^ (-(1 / q - 1 / r) * (i : ℝ))) *
        (∫⁻ z : ℝ × UnitAddTorus (Fin d), ENNReal.ofReal ‖A i z.1 z.2‖ ^ r) ^ (1 / r)) ^ q ≤
      ENNReal.ofReal C * ∫⁻ t : ℝ, ((∫⁻ x : UnitAddTorus (Fin d),
        ENNReal.ofReal ‖F t x‖ ^ r) ^ (1 / r)) ^ q := by
  have hr1 : 1 < r := hq1.trans hqr
  have hr0 : 0 < r := by linarith
  obtain ⟨C, hC, hmain⟩ := kernel_marc (volume : Measure ℝ)
    (fun a => measurePreserving_add_right volume a) (Measure.measurePreserving_neg volume)
    (m := 1) le_rfl hq1 hqr (fun i t => ENNReal.ofReal ‖timeKernel i t‖)
    (fun i => ENNReal.measurable_ofReal.comp (timeKernel i).continuous.norm.measurable) (by
      intro σ hσ
      have hfin := baseKernel_Lp_ne_top σ hσ
      refine ⟨3 * ((∫⁻ y : ℝ, ENNReal.ofReal ‖baseKernel y‖ ^ σ) ^ (1 / σ)).toReal + 1,
        by positivity, fun l => ?_⟩
      refine (timeKernel_Lp_le l hσ).trans ?_
      conv_lhs => rw [← ENNReal.ofReal_toReal hfin]
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Nat.cast_one, one_mul]
      have hp : 0 < (2 : ℝ) ^ ((l : ℝ) * (1 - 1 / σ)) := by positivity
      nlinarith)
  refine ⟨C, hC, fun F A hF hA hconv => ?_⟩
  have hFm : Measurable (fun z : ℝ × UnitAddTorus (Fin d) => ENNReal.ofReal ‖F z.1 z.2‖) :=
    ENNReal.measurable_ofReal.comp hF.norm.measurable
  have hu : Measurable (fun t : ℝ => (∫⁻ x : UnitAddTorus (Fin d),
      ENNReal.ofReal ‖F t x‖ ^ r) ^ (1 / r)) :=
    (hFm.pow_const r).lintegral_prod_right'.pow_const _
  refine le_trans (ENNReal.tsum_le_tsum fun i => ?_) (hmain _ hu)
  refine ENNReal.rpow_le_rpow (mul_le_mul' (le_of_eq ?_) ?_) (by linarith)
  · rw [Nat.cast_one]; congr 2; ring
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hAm : Measurable (fun z : ℝ × UnitAddTorus (Fin d) => ENNReal.ofReal ‖A i z.1 z.2‖ ^ r) :=
    (ENNReal.measurable_ofReal.comp (hA i).norm.measurable).pow_const r
  rw [Measure.volume_eq_prod, lintegral_prod _ hAm.aemeasurable]
  refine lintegral_mono fun t => ?_
  have hKm : Measurable (fun τ : ℝ => ENNReal.ofReal ‖timeKernel i (t - τ)‖) :=
    ENNReal.measurable_ofReal.comp
      ((timeKernel i).continuous.comp (continuous_const.sub continuous_id)).norm.measurable
  have hmk := minkowski_integral_ennreal (volume : Measure (UnitAddTorus (Fin d)))
    (volume : Measure ℝ) hr1.le
    (fun x τ => ENNReal.ofReal ‖timeKernel i (t - τ)‖ * ENNReal.ofReal ‖F τ x‖)
    ((hKm.comp measurable_snd).mul (hFm.comp measurable_swap))
  have hR : ∀ τ : ℝ, (∫⁻ x : UnitAddTorus (Fin d),
      (ENNReal.ofReal ‖timeKernel i (t - τ)‖ * ENNReal.ofReal ‖F τ x‖) ^ r) ^ (1 / r) =
      ENNReal.ofReal ‖timeKernel i (t - τ)‖ *
        (∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖F τ x‖ ^ r) ^ (1 / r) := by
    intro τ
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
    rw [lintegral_const_mul _ (show Measurable (fun x : UnitAddTorus (Fin d) =>
      ENNReal.ofReal ‖F τ x‖ ^ r) from (hFm.comp measurable_prodMk_left).pow_const r),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
  simp only [hR] at hmk
  have hL : ∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖A i t x‖ ^ r ≤
      ∫⁻ x : UnitAddTorus (Fin d), (∫⁻ τ : ℝ, ENNReal.ofReal ‖timeKernel i (t - τ)‖ *
        ENNReal.ofReal ‖F τ x‖) ^ r := by
    refine lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ hr0.le
    rw [hconv i t x]
    calc ENNReal.ofReal ‖∫ τ : ℝ, timeKernel i (t - τ) * F τ x‖
        ≤ ∫⁻ τ : ℝ, ENNReal.ofReal ‖timeKernel i (t - τ) * F τ x‖ := by
          simpa only [ofReal_norm] using enorm_integral_le_lintegral_enorm _
      _ = _ := lintegral_congr fun τ => by rw [norm_mul, ENNReal.ofReal_mul (norm_nonneg _)]
  refine hL.trans ?_
  have h := ENNReal.rpow_le_rpow hmk hr0.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one] at h

theorem space_marc {d : ℕ} (hd : 1 ≤ d) {q r : ℝ} (hq1 : 1 < q) (hqr : q < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : UnitAddTorus (Fin d) → ℂ) (A : ℕ → UnitAddTorus (Fin d) → ℂ),
      Continuous F →
      (∀ j x, A j x = ∫ y : UnitAddTorus (Fin d), spaceKernel j (x - y) * F y) →
      ∑' j : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℝ) * (1 / q - 1 / r) * (j : ℝ))) *
        (∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖A j x‖ ^ r) ^ (1 / r)) ^ q ≤
      ENNReal.ofReal C * ∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖F x‖ ^ q := by
  have hr1 : 1 < r := hq1.trans hqr
  have hr0 : 0 < r := by linarith
  have hbase_fin : ∫⁻ y : ℝ, ENNReal.ofReal ‖baseKernel y‖ ≠ ⊤ := by
    have := baseKernel_Lp_ne_top 1 le_rfl
    simpa using this
  obtain ⟨C, hC, hmain⟩ := kernel_marc (volume : Measure (UnitAddTorus (Fin d)))
    (fun a => measurePreserving_add_right volume a) (Measure.measurePreserving_neg volume)
    hd hq1 hqr (fun l x => if 0 ≤ l then ENNReal.ofReal ‖spaceKernel (d := d) l.toNat x‖ else 0)
    (fun l => by
      by_cases hl : 0 ≤ l
      · simp only [hl, if_true]
        exact ENNReal.measurable_ofReal.comp (spaceKernel_continuous _).norm.measurable
      · simp only [hl, if_false]
        exact measurable_const) (by
      intro σ hσ
      have hσ0 : 0 < σ := by linarith
      set B := (∫⁻ y : ℝ, ENNReal.ofReal ‖baseKernel y‖).toReal with hB
      have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
      refine ⟨((2 : ℝ) ^ d + 1) * (6 : ℝ) ^ (d * (1 - 1 / σ)) * (B ^ (1 / σ)) ^ d + 1,
        by positivity, fun l => ?_⟩
      by_cases hl : 0 ≤ l
      · simp only [hl, if_true]
        refine (spaceKernel_Lp_le l.toNat hσ).trans ?_
        conv_lhs => rw [← ENNReal.ofReal_toReal hbase_fin]
        rw [← hB, ENNReal.ofReal_rpow_of_nonneg hB0 (by positivity),
          ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hc : ((l.toNat : ℕ) : ℝ) = (l : ℝ) := by
          have := Int.toNat_of_nonneg hl
          exact_mod_cast this
        rw [hc]
        have hp : 0 < (2 : ℝ) ^ ((d : ℝ) * (l : ℝ) * (1 - 1 / σ)) := by positivity
        nlinarith
      · simp only [hl, if_false]
        simp [ENNReal.zero_rpow_of_pos hσ0, hσ0])
  refine ⟨C, hC, fun F A hF hconv => ?_⟩
  have hFm : Measurable (fun x : UnitAddTorus (Fin d) => ENNReal.ofReal ‖F x‖) :=
    ENNReal.measurable_ofReal.comp hF.norm.measurable
  refine le_trans ?_ (hmain _ hFm)
  refine le_trans (ENNReal.tsum_le_tsum fun j => ?_)
    (ENNReal.tsum_comp_le_tsum_of_injective (f := fun j : ℕ => (j : ℤ)) Nat.cast_injective _)
  refine ENNReal.rpow_le_rpow (mul_le_mul' (le_of_eq ?_) ?_) (by linarith)
  · simp only [Int.cast_natCast]
  refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ hr0.le) (by positivity)
  simp only [Int.natCast_nonneg, if_true, Int.toNat_natCast]
  rw [hconv j x]
  calc ENNReal.ofReal ‖∫ y : UnitAddTorus (Fin d), spaceKernel j (x - y) * F y‖
      ≤ ∫⁻ y : UnitAddTorus (Fin d), ENNReal.ofReal ‖spaceKernel j (x - y) * F y‖ := by
        simpa only [ofReal_norm] using enorm_integral_le_lintegral_enorm _
    _ = _ := lintegral_congr fun y => by rw [norm_mul, ENNReal.ofReal_mul (norm_nonneg _)]

end KMarc
section H3B

open MeasureTheory Set Function OMA.S_arxiv_2606_29993_c2 OMA.P_arxiv_2606_29993_c2_Base
open scoped ENNReal FourierTransform Real SchwartzMap BigOperators

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs (AddCircle.haarAddCircle : Measure UnitAddCircle).IsAddHaarMeasure
local instance : (volume : Measure UnitAddCircle).IsNegInvariant :=
  inferInstanceAs (Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts UnitAddCircle)).IsNegInvariant
local instance (d : ℕ) : (volume : Measure (UnitAddTorus (Fin d))).IsAddLeftInvariant :=
  inferInstanceAs (Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle))).IsAddLeftInvariant
local instance (d : ℕ) : (volume : Measure (UnitAddTorus (Fin d))).IsAddRightInvariant :=
  inferInstance
local instance (d : ℕ) : (volume : Measure (UnitAddTorus (Fin d))).IsNegInvariant :=
  inferInstanceAs (Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle))).IsNegInvariant
local instance (d : ℕ) : SigmaFinite (torusMeasure d) := by
  unfold torusMeasure; infer_instance

theorem velShell_measurable' (d : ℕ) (n : ℤ) : MeasurableSet (velShell d n) := by
  have hc : Continuous (fun v : Space d => Real.sqrt (∑ m, v m ^ 2)) := by fun_prop
  exact (isClosed_le continuous_const hc).measurableSet.inter
    (isOpen_lt hc continuous_const).measurableSet

theorem Lp_finset_sum {X : Type*} [MeasurableSpace X] (μ : Measure X) {p : ℝ} (hp1 : 1 ≤ p)
    {ι : Type*} (s : Finset ι) (f : ι → X → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ x, (∑ i ∈ s, f i x) ^ p ∂μ) ^ (1 / p) ≤ ∑ i ∈ s, (∫⁻ x, f i x ^ p ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  induction s using Finset.cons_induction with
  | empty => simp [ENNReal.zero_rpow_of_pos hp0, hp0]
  | cons a s' ha ih =>
    simp only [Finset.sum_cons]
    have hfa : Measurable (f a) := hf a (Finset.mem_cons_self a s')
    have hfs : Measurable (fun x => ∑ i ∈ s', f i x) :=
      Finset.measurable_sum s' fun i hi => hf i (Finset.mem_cons_of_mem hi)
    exact (ENNReal.lintegral_Lp_add_le hfa.aemeasurable hfs.aemeasurable hp1).trans
      (add_le_add le_rfl (ih fun i hi => hf i (Finset.mem_cons_of_mem hi)))

theorem shells_to_full {d : ℕ} (hd : 1 ≤ d) {p q a' γ : ℝ} (hq0 : 0 < q) (hqa : q ≤ a')
    (hγ : 0 < γ) (hid : (d : ℝ) / a' - γ = 1 / p) (Ψ : Space d → ℝ≥0∞) (hΨ : Measurable Ψ) :
    (∫⁻ v : Space d, (ENNReal.ofReal (Real.sqrt (∑ i, v i ^ 2) ^ (-γ)) * Ψ v) ^ a') ^ (1 / a') ≤
      (∑' n : ℤ, (ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / p)) *
        (∫⁻ v, Ψ v ^ a' ∂(shellMeasure d n)) ^ (1 / a')) ^ q) ^ (1 / q) := by
  have ha0 : 0 < a' := lt_of_lt_of_le hq0 hqa
  refine le_trans ?_ (tsum_rpow_le_rpow_tsum (fun n : ℤ => ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / p)) *
        (∫⁻ v, Ψ v ^ a' ∂(shellMeasure d n)) ^ (1 / a')) hq0 hqa)
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have h0 : volume ({(0 : Space d)} : Set (Space d)) = 0 := by
    rw [← Set.univ_pi_singleton, volume_pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin d)) (by simp)
  have hU (G : Space d → ℝ≥0∞) : (∫⁻ v, G v) = ∑' n : ℤ, ∫⁻ v in velShell d n, G v := by
    rw [← lintegral_iUnion (velShell_measurable' d) (velShell_pairwise_disjoint d),
      velShell_iUnion_eq_compl_zero]
    have hae : ({(0 : Space d)}ᶜ : Set (Space d)) =ᵐ[volume] (univ : Set (Space d)) := by
      rw [ae_eq_univ, compl_compl]; exact h0
    rw [setLIntegral_congr hae, setLIntegral_univ]
  rw [hU]
  refine ENNReal.tsum_le_tsum fun n => ?_
  have hΨa : Measurable (fun v => Ψ v ^ a') := hΨ.pow_const a'
  have h1 : ∫⁻ v in velShell d n, (ENNReal.ofReal (Real.sqrt (∑ i, v i ^ 2) ^ (-γ)) * Ψ v) ^ a' ≤
      ∫⁻ v in velShell d n, ENNReal.ofReal ((2 : ℝ) ^ (-γ * (n : ℝ) * a')) * Ψ v ^ a' := by
    refine setLIntegral_mono' (velShell_measurable' d n) fun v hv => ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ ha0.le]
    refine mul_le_mul' ?_ le_rfl
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) ha0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_mul zero_le_two]
    refine Real.rpow_le_rpow (Real.rpow_nonneg (Real.sqrt_nonneg _) _) ?_ ha0.le
    have h2 : (0 : ℝ) < (2 : ℝ) ^ n := zpow_pos two_pos n
    calc Real.sqrt (∑ i, v i ^ 2) ^ (-γ) ≤ ((2 : ℝ) ^ n) ^ (-γ) :=
          Real.rpow_le_rpow_of_nonpos h2 hv.1 (by linarith)
      _ = (2 : ℝ) ^ (-γ * (n : ℝ)) := by
          rw [← Real.rpow_intCast, ← Real.rpow_mul zero_le_two]; congr 1; ring
  refine h1.trans (le_of_eq ?_)
  rw [lintegral_const_mul _ hΨa, ENNReal.mul_rpow_of_nonneg _ _ ha0.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel ha0.ne', ENNReal.rpow_one, shellMeasure, lintegral_smul_measure, smul_eq_mul,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) ha0.le, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_mul zero_le_two, ← Real.rpow_intCast,
    ← Real.rpow_add zero_lt_two]
  congr 3
  push_cast
  have h3 : (n : ℝ) / p = (n : ℝ) * (1 / p) := by ring
  rw [h3, ← hid]
  field_simp
  ring

theorem timeMult_vanish {d : ℕ} {n i : ℤ} {j : ℕ} {k : Fin d → ℤ} {v : Space d}
    (hv : v ∈ velShell d n) (hk : ∀ m : Fin d, |(k m : ℝ)| ≤ (2 : ℝ) ^ ((j : ℤ) + 1))
    (hi : n + (j : ℤ) + (d : ℤ) + 3 < i) : timeMult i (-projection k v) = 0 := by
  by_contra h
  have h1 := (timeMult_support i _ h).1
  rw [abs_neg] at h1
  have h2 : |projection k v| ≤ (d : ℝ) * ((2 : ℝ) ^ ((j : ℤ) + 1) * (2 : ℝ) ^ (n + 1 : ℤ)) := by
    unfold projection
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ ((2 : ℝ) ^ ((j : ℤ) + 1) * (2 : ℝ) ^ (n + 1 : ℤ)) fun m _ => ?_).trans ?_
    · rw [abs_mul]
      exact mul_le_mul (hk m) (velShell_abs_le hv m) (abs_nonneg _) (zpow_pos two_pos _).le
    · simp
  have h3 : (d : ℝ) ≤ (2 : ℝ) ^ (d : ℤ) := by
    rw [zpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
  have h4 : (2 : ℝ) ^ (d : ℤ) * ((2 : ℝ) ^ ((j : ℤ) + 1) * (2 : ℝ) ^ (n + 1 : ℤ)) =
      (2 : ℝ) ^ ((d : ℤ) + ((j : ℤ) + 1 + (n + 1))) := by
    rw [zpow_add₀ two_ne_zero (d : ℤ), zpow_add₀ two_ne_zero ((j : ℤ) + 1)]
  have h5 : (2 : ℝ) ^ ((d : ℤ) + ((j : ℤ) + 1 + (n + 1))) < (2 : ℝ) ^ (i - 1) :=
    zpow_lt_zpow_right₀ one_lt_two (by omega)
  have h6 : (d : ℝ) * ((2 : ℝ) ^ ((j : ℤ) + 1) * (2 : ℝ) ^ (n + 1 : ℤ)) ≤
      (2 : ℝ) ^ (d : ℤ) * ((2 : ℝ) ^ ((j : ℤ) + 1) * (2 : ℝ) ^ (n + 1 : ℤ)) :=
    mul_le_mul_of_nonneg_right h3 (by positivity)
  linarith

theorem positiveLp_const_mul {X : Type*} [MeasurableSpace X] (μ : Measure X) {b c : ℝ} (hb : 0 < b)
    (hc : 0 ≤ c) (f : X → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf : Measurable f) :
    positiveLp b (fun x => ENNReal.ofReal (c * f x)) μ =
      ENNReal.ofReal c * positiveLp b (fun x => ENNReal.ofReal (f x)) μ := by
  unfold positiveLp
  simp_rw [ENNReal.ofReal_mul hc, ENNReal.mul_rpow_of_nonneg _ _ hb.le]
  rw [lintegral_const_mul _ (show Measurable (fun x => ENNReal.ofReal (f x) ^ b) from
      (ENNReal.measurable_ofReal.comp hf).pow_const b),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hb.ne', ENNReal.rpow_one]

theorem conv_modes {d : ℕ} (K : UnitAddTorus (Fin d) → ℂ) (hK : Continuous K)
    (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) (x : UnitAddTorus (Fin d)) :
    (∫ y : UnitAddTorus (Fin d), K (x - y) * ∑ k ∈ s, c k * UnitAddTorus.mFourier k y) =
      ∑ k ∈ s, c k * ∫ y : UnitAddTorus (Fin d), K (x - y) * UnitAddTorus.mFourier k y := by
  have h : ∀ y : UnitAddTorus (Fin d), K (x - y) * ∑ k ∈ s, c k * UnitAddTorus.mFourier k y =
      ∑ k ∈ s, c k * (K (x - y) * UnitAddTorus.mFourier k y) := by
    intro y
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [h]
  rw [integral_finset_sum s (f := fun k (y : UnitAddTorus (Fin d)) =>
    c k * (K (x - y) * UnitAddTorus.mFourier k y))]
  · simp_rw [integral_const_mul]
  · intro k _
    have hc : Continuous (fun y : UnitAddTorus (Fin d) => c k * (K (x - y) * UnitAddTorus.mFourier k y)) :=
      continuous_const.mul ((hK.comp (continuous_const.sub continuous_id)).mul
        (UnitAddTorus.mFourier k).continuous)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem meas_sec {d : ℕ} {F : Space d → UnitAddTorus (Fin d) → ℂ} (hF : Continuous (uncurry F))
    (v : Space d) : Measurable (fun x => ENNReal.ofReal ‖F v x‖) :=
  ENNReal.measurable_ofReal.comp
    (hF.comp (continuous_const.prodMk continuous_id : Continuous fun x : UnitAddTorus (Fin d) => (v, x))).norm.measurable

theorem meas_Lx {d : ℕ} {F : Space d → UnitAddTorus (Fin d) → ℂ} (hF : Continuous (uncurry F))
    (r : ℝ) : Measurable (fun v : Space d =>
      (∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖F v x‖ ^ r) ^ (1 / r)) := by
  have h : Measurable (fun p : Space d × UnitAddTorus (Fin d) => ENNReal.ofReal ‖F p.1 p.2‖ ^ r) :=
    (ENNReal.measurable_ofReal.comp hF.norm.measurable).pow_const r
  exact h.lintegral_prod_right'.pow_const _

theorem shell_triangle {d : ℕ} (n : ℤ) {a' r : ℝ} (ha' : 1 ≤ a') (hr : 1 ≤ r) {ι : Type*}
    (I : Finset ι) (F : ι → Space d → UnitAddTorus (Fin d) → ℂ) (hF : ∀ i, Continuous (uncurry (F i))) :
    (∫⁻ v : Space d, ((∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖∑ i ∈ I, F i v x‖ ^ r) ^ (1 / r)) ^ a'
        ∂(shellMeasure d n)) ^ (1 / a') ≤
    ∑ i ∈ I, (∫⁻ v : Space d, ((∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖F i v x‖ ^ r) ^ (1 / r)) ^ a'
        ∂(shellMeasure d n)) ^ (1 / a') := by
  refine le_trans ?_ (Lp_finset_sum (shellMeasure d n) ha' I
    (fun i (v : Space d) => (∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖F i v x‖ ^ r) ^ (1 / r))
    fun i _ => meas_Lx (hF i) r)
  refine ENNReal.rpow_le_rpow (lintegral_mono fun v => ENNReal.rpow_le_rpow ?_ (by linarith)) (by positivity)
  refine le_trans ?_ (Lp_finset_sum (volume : Measure (UnitAddTorus (Fin d))) hr I
    (fun i (x : UnitAddTorus (Fin d)) => ENNReal.ofReal ‖F i v x‖) fun i _ => meas_sec (hF i) v)
  refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ (by linarith)) (by positivity)
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
  exact ENNReal.ofReal_le_ofReal (norm_sum_le _ _)

end H3B
section H3Main

open MeasureTheory Set Function OMA.S_arxiv_2606_29993_c2 OMA.P_arxiv_2606_29993_c2_Base
open scoped ENNReal FourierTransform Real SchwartzMap BigOperators

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs (AddCircle.haarAddCircle : Measure UnitAddCircle).IsAddHaarMeasure
local instance : (volume : Measure UnitAddCircle).IsNegInvariant :=
  inferInstanceAs (Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts UnitAddCircle)).IsNegInvariant
local instance (d : ℕ) : (volume : Measure (UnitAddTorus (Fin d))).IsAddLeftInvariant :=
  inferInstanceAs (Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle))).IsAddLeftInvariant
local instance (d : ℕ) : (volume : Measure (UnitAddTorus (Fin d))).IsAddRightInvariant :=
  inferInstance
local instance (d : ℕ) : (volume : Measure (UnitAddTorus (Fin d))).IsNegInvariant :=
  inferInstanceAs (Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle))).IsNegInvariant
local instance (d : ℕ) : SigmaFinite (torusMeasure d) := by
  unfold torusMeasure; infer_instance

set_option maxHeartbeats 600000 in
/-- Main proof of `OMA.P_arxiv_2606_29993_c2_Base.H3`. -/
theorem H3_main : OMA.P_arxiv_2606_29993_c2_Base.H3 := by
  intro hH2 d p a hd hp ha hap q a' b b' γ
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hq1 : 1 < q := by dsimp [q]; rw [one_lt_div hp1]; linarith
  have hq0 : 0 < q := lt_trans zero_lt_one hq1
  have hq2 : q < 2 := by dsimp [q]; rw [div_lt_iff₀ hp1]; linarith
  have ha1 : 1 < a := lt_trans hq1 ha
  have ha0 : 0 < a := lt_trans zero_lt_one ha1
  have ha'1 : 1 < a' := by dsimp [a']; rw [one_lt_div (sub_pos.mpr ha1)]; linarith
  have ha'0 : 0 < a' := lt_trans zero_lt_one ha'1
  have hqa' : q ≤ a' := by
    dsimp [q, a']
    rw [div_le_div_iff₀ hp1 (sub_pos.mpr ha1)]
    nlinarith
  have hb1 : 1 < b := by
    dsimp [b]; rw [one_lt_div (by linarith)]; nlinarith
  have hb0 : 0 < b := lt_trans zero_lt_one hb1
  have hb'1 : 1 < b' := by dsimp [b']; rw [one_lt_div (sub_pos.mpr hb1)]; linarith
  have hb'0 : 0 < b' := lt_trans zero_lt_one hb'1
  have hb'_inv : 1 / b' = 1 - ((d : ℝ) + 1) / ((d : ℝ) * p) := by
    dsimp [b', b]; field_simp [hd0.ne', hp0.ne', (sub_pos.mpr hb1).ne', (by linarith : (d : ℝ) + 1 ≠ 0)]
  -- Choose interpolation exponent r
  obtain ⟨r, hqr, hr2, hra, hrb'_inv⟩ := interpolation_exponent (d : ℝ) p a hd_real hp ha
  have hr1 : 1 < r := lt_trans hq1 hqr
  have hr0 : 0 < r := lt_trans zero_lt_one hr1
  have hrb' : r < b' := by
    rw [← hb'_inv] at hrb'_inv
    exact (one_div_lt_one_div hb'0 hr0).mp hrb'_inv
  have hqb' : q ≤ b' := le_of_lt (lt_trans hqr hrb')
  have ha'r : a' < r / (r - 1) := by
    dsimp [a']; rw [div_lt_div_iff₀ (sub_pos.mpr ha1) (sub_pos.mpr hr1)]; nlinarith
  let δ : ℝ := 1 / q - 1 / r
  have hδ : 0 < δ := sub_pos.mpr ((one_div_lt_one_div hr0 hq0).mpr hqr)
  have hδ_alt : δ = 1 - 1 / p - 1 / r := by dsimp [δ, q]; field_simp [hp0.ne', hp1.ne']
  have hγ_pos : 0 < γ := by
    have h1a : 1 / a < 1 - 1 / p := by
      have h1q : 1 / q = 1 - 1 / p := by dsimp [q]; field_simp [hp0.ne', hp1.ne']
      rw [← h1q]; exact (one_div_lt_one_div ha0 hq0).mpr ha
    dsimp [γ]; nlinarith [one_div_pos.mpr hp0]
  have hγ_id : (d : ℝ) / a' - γ = 1 / p := by
    dsimp [a', γ]; field_simp [ha0.ne', (sub_pos.mpr ha1).ne', hp0.ne']; ring
  -- Obtain block constant from H2 and spatial synthesis constant
  obtain ⟨C_block, hCblock_pos, hblock⟩ := hH2 d r a' hd hr1 hr2 ha'1 ha'r
  obtain ⟨C_sp, hCsp_pos, hsp⟩ := shell_spatial_synthesis d (by omega) r q a' b' hr1 hq1.le hqa' hqb' hrb'
  -- Geometric Young constant with cutoff
  let C₀ : ℤ := (d : ℤ) + 4
  let W_geom : ℝ := (2 : ℝ) ^ (δ * (C₀ : ℝ)) / (1 - (2 : ℝ) ^ (-δ))
  have hWgeom_pos : 0 < W_geom := div_pos (Real.rpow_pos_of_pos zero_lt_two _)
    (sub_pos.mpr (by rw [Real.rpow_neg zero_le_two]; exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hδ)))
  obtain ⟨C_t, hCt_pos, htm⟩ := time_marc d hq1 hqr
  obtain ⟨C_x, hCx_pos, hsm⟩ := space_marc (d := d) (by omega) hq1 hqr
  let C_tot : ℝ := (C_sp * C_block ^ q * W_geom ^ q * (C_t * C_x)) ^ (1 / q)
  have hCtot0 : 0 < C_sp * C_block ^ q * W_geom ^ q * (C_t * C_x) := by positivity
  refine ⟨C_tot, Real.rpow_pos_of_pos hCtot0 _, fun s g hs0 => ?_⟩
  -- Pick J large enough so ∑_{j < J} spaceMult j k = 1 for all k ∈ s
  have hex_J : ∃ J : ℕ, ∀ k ∈ s, ∀ m : Fin d, |(k m : ℝ)| ≤ (2 : ℝ) ^ ((J : ℤ) - 1) := by
    by_cases hs_empty : s = ∅
    · exact ⟨1, fun k hk => absurd (hs_empty ▸ hk) (Finset.notMem_empty _)⟩
    let Mmax : ℝ := s.sup' (Finset.nonempty_iff_ne_empty.mpr hs_empty)
      (fun k => Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun m => |(k m : ℝ)|))
    obtain ⟨J₀, hJ₀⟩ := exists_nat_gt Mmax
    refine ⟨J₀ + 1, fun k hk m => ?_⟩
    have h1 : |(k m : ℝ)| ≤ Mmax :=
      le_trans (Finset.le_sup' (fun m => |(k m : ℝ)|) (Finset.mem_univ m))
        (Finset.le_sup' (fun k => Finset.univ.sup' _ (fun m => |(k m : ℝ)|)) hk)
    have h2 : (J₀ : ℝ) ≤ (2 : ℝ) ^ (J₀ : ℕ) := by
      have : J₀ ≤ 2 ^ J₀ := Nat.le_of_lt (Nat.lt_two_pow_self)
      exact_mod_cast this
    have h3 : ((J₀ + 1 : ℕ) : ℤ) - 1 = (J₀ : ℤ) := by omega
    rw [h3, zpow_natCast]; linarith
  obtain ⟨J, hJ⟩ := hex_J
  -- Define dyadic blocks
  let s_j (j : ℕ) : Finset (Fin d → ℤ) := s.filter (fun k => spaceMult j k ≠ 0)
  let g_ij (i : ℤ) (j : ℕ) (k : Fin d → ℤ) : 𝓢(ℝ, ℂ) := spaceMult j k • timeProj i (g k)
  let G_torus (t : ℝ) (x : UnitAddTorus (Fin d)) : ℂ := ∑ k ∈ s, g k t * UnitAddTorus.mFourier k x
  let G_j (j : ℕ) (t : ℝ) (x : UnitAddTorus (Fin d)) : ℂ :=
    ∑ k ∈ s_j j, spaceMult j k * g k t * UnitAddTorus.mFourier k x
  let G_ij (i : ℤ) (j : ℕ) (t : ℝ) (x : UnitAddTorus (Fin d)) : ℂ :=
    ∑ k ∈ s_j j, (g_ij i j k) t * UnitAddTorus.mFourier k x
  let X_ij (i : ℤ) (j : ℕ) (v : Space d) (x : UnitAddTorus (Fin d)) : ℂ :=
    ∑ k ∈ s_j j, 𝓕 (g_ij i j k) (-projection k v) * UnitAddTorus.mFourier k x
  let H_M (M : ℕ) (j : ℕ) (v : Space d) (x : UnitAddTorus (Fin d)) : ℂ :=
    ∑ i ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), X_ij i j v x
  let X_M (M : ℕ) (v : Space d) (x : UnitAddTorus (Fin d)) : ℂ :=
    ∑ j ∈ Finset.range J, H_M M j v x
  -- Step 1: Convolution identities for G_j, G_ij, and H_M
  have hGj_conv (j : ℕ) (t : ℝ) (x : UnitAddTorus (Fin d)) :
      G_j j t x = ∫ y : UnitAddTorus (Fin d), spaceKernel j (x - y) * G_torus t y := by
    have h1 := conv_modes (spaceKernel (d := d) j) (spaceKernel_continuous j) s (fun k => g k t) x
    refine Eq.trans ?_ h1.symm
    simp only [spaceKernel_conv_mFourier]
    dsimp only [G_j, s_j]
    refine Eq.trans (Finset.sum_filter_of_ne ?_) (Finset.sum_congr rfl fun k _ => by ring)
    intro k _ hne h0
    exact hne (by rw [h0, zero_mul, zero_mul])
  have hGij_conv (i : ℤ) (j : ℕ) (t : ℝ) (x : UnitAddTorus (Fin d)) :
      G_ij i j t x = ∫ τ : ℝ, timeKernel i (t - τ) * G_j j τ x := by
    dsimp [G_ij, g_ij, G_j]
    simp_rw [Finset.mul_sum]
    rw [integral_finset_sum (s_j j) fun k _ => by
      have h1 : Integrable (fun τ : ℝ => timeKernel i (t - τ) * g k τ) volume :=
        (g k).integrable.bdd_mul
          ((timeKernel i).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun τ => SchwartzMap.norm_le_seminorm ℝ (timeKernel i) (t - τ))
      have heq : (fun τ : ℝ => timeKernel i (t - τ) * (spaceMult j k * g k τ * UnitAddTorus.mFourier k x)) =
          fun τ => (spaceMult j k * UnitAddTorus.mFourier k x) * (timeKernel i (t - τ) * g k τ) := by ext τ; ring
      rw [heq]; exact h1.const_mul _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [SchwartzMap.smul_apply, smul_eq_mul, timeProj_apply]
    have heq : (fun τ : ℝ => timeKernel i (t - τ) * (spaceMult j k * g k τ * UnitAddTorus.mFourier k x)) =
        fun τ => (spaceMult j k * UnitAddTorus.mFourier k x) * (timeKernel i (t - τ) * g k τ) := by ext τ; ring
    rw [heq, integral_const_mul]; ring
  have hHM_conv (M : ℕ) (j : ℕ) (v : Space d) (x : UnitAddTorus (Fin d)) :
      H_M M j v x = ∫ y : UnitAddTorus (Fin d), spaceKernelWide j (x - y) * H_M M j v y := by
    have hH (y : UnitAddTorus (Fin d)) : H_M M j v y = ∑ k ∈ s_j j,
        (∑ i ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), 𝓕 (g_ij i j k) (-projection k v)) * UnitAddTorus.mFourier k y := by
      dsimp only [H_M, X_ij]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
    simp only [hH]
    refine Eq.trans ?_ (conv_modes (spaceKernelWide (d := d) j) (spaceKernelWide_continuous j) (s_j j) _ x).symm
    refine Finset.sum_congr rfl fun k hk => ?_
    have hne : spaceMult j k ≠ 0 := (Finset.mem_filter.mp hk).2
    have hw : spaceMultWide j k = 1 :=
      mul_right_cancel₀ hne ((spaceMultWide_mul_spaceMult j k).trans (one_mul _).symm)
    rw [spaceKernelWide_conv_mFourier, hw, one_mul]
  -- Step 2: double dyadic summation
  let D_norm (i : ℤ) (j : ℕ) : ℝ≥0∞ :=
    ENNReal.ofReal ((2 : ℝ) ^ (-δ * (i : ℝ) - (d : ℝ) * δ * (j : ℝ))) *
      positiveLp r (fun z : ℝ × Space d =>
        ENNReal.ofReal ‖∑ k ∈ s_j j, (g_ij i j k) z.1 * character k z.2‖)
        ((volume : Measure ℝ).prod (torusMeasure d))
  let Gq : ℝ≥0∞ := positiveLp q (fun z : ℝ × Space d =>
          ENNReal.ofReal ‖∑ k ∈ s, g k z.1 * character k z.2‖)
          ((volume : Measure ℝ).prod (torusMeasure d))
  have hGc : Continuous (uncurry G_torus) := by
    dsimp only [G_torus, uncurry]
    exact continuous_finset_sum _ fun k _ => ((g k).continuous.comp continuous_fst).mul
      ((UnitAddTorus.mFourier k).continuous.comp continuous_snd)
  have hGjc (j : ℕ) : Continuous (uncurry (G_j j)) := by
    dsimp only [G_j, uncurry]
    exact continuous_finset_sum _ fun k _ => (continuous_const.mul ((g k).continuous.comp continuous_fst)).mul
      ((UnitAddTorus.mFourier k).continuous.comp continuous_snd)
  have hGijc (i : ℤ) (j : ℕ) : Continuous (uncurry (G_ij i j)) := by
    dsimp only [G_ij, uncurry]
    exact continuous_finset_sum _ fun k _ => ((g_ij i j k).continuous.comp continuous_fst).mul
      ((UnitAddTorus.mFourier k).continuous.comp continuous_snd)
  have hD_eq (i : ℤ) (j : ℕ) : D_norm i j =
      ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℝ) * δ * (j : ℝ))) *
        (ENNReal.ofReal ((2 : ℝ) ^ (-δ * (i : ℝ))) *
          (∫⁻ z : ℝ × UnitAddTorus (Fin d), ENNReal.ofReal ‖G_ij i j z.1 z.2‖ ^ r) ^ (1 / r)) := by
    have h1 := torusMeasure_prod_lintegral_eq d
      (fun z => ENNReal.ofReal ‖G_ij i j z.1 z.2‖ ^ r)
      ((ENNReal.measurable_ofReal.comp (hGijc i j).norm.measurable).pow_const r)
    rw [← h1, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add zero_lt_two]
    dsimp only [D_norm, positiveLp, G_ij]
    simp only [character_eq_mFourier]
    congr 3
    ring
  have hGq_eq : Gq ^ q = ∫⁻ t : ℝ, ∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖G_torus t x‖ ^ q := by
    have hm : Measurable (fun z : ℝ × UnitAddTorus (Fin d) => ENNReal.ofReal ‖G_torus z.1 z.2‖ ^ q) :=
      (ENNReal.measurable_ofReal.comp hGc.norm.measurable).pow_const q
    have h1 := torusMeasure_prod_lintegral_eq d (fun z => ENNReal.ofReal ‖G_torus z.1 z.2‖ ^ q) hm
    rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable] at h1
    rw [← h1]
    dsimp only [Gq, positiveLp, G_torus]
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    simp only [character_eq_mFourier]
  have hD_sum : ∑ j ∈ Finset.range J, ∑' i : ℤ, D_norm i j ^ q ≤ ENNReal.ofReal (C_t * C_x) * Gq ^ q := by
    let Nj (j : ℕ) (t : ℝ) : ℝ≥0∞ := (∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖G_j j t x‖ ^ r) ^ (1 / r)
    have hNjm (j : ℕ) : Measurable (Nj j) :=
      (((ENNReal.measurable_ofReal.comp (hGjc j).norm.measurable).pow_const r).lintegral_prod_right').pow_const _
    have hj1 (j : ℕ) : ∑' i : ℤ, D_norm i j ^ q ≤ ENNReal.ofReal C_t *
        ∫⁻ t : ℝ, (ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℝ) * δ * (j : ℝ))) * Nj j t) ^ q := by
      have h1 := htm (G_j j) (fun i => G_ij i j) (hGjc j) (fun i => hGijc i j) (fun i t x => hGij_conv i j t x)
      simp_rw [hD_eq, ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
      rw [ENNReal.tsum_mul_left, lintegral_const_mul _ ((hNjm j).pow_const q), mul_left_comm]
      refine mul_le_mul' le_rfl ?_
      simpa only [ENNReal.mul_rpow_of_nonneg _ _ hq0.le] using h1
    calc ∑ j ∈ Finset.range J, ∑' i : ℤ, D_norm i j ^ q
        ≤ ∑ j ∈ Finset.range J, ENNReal.ofReal C_t *
          ∫⁻ t : ℝ, (ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℝ) * δ * (j : ℝ))) * Nj j t) ^ q :=
          Finset.sum_le_sum fun j _ => hj1 j
      _ = ENNReal.ofReal C_t * ∫⁻ t : ℝ, ∑ j ∈ Finset.range J,
          (ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℝ) * δ * (j : ℝ))) * Nj j t) ^ q := by
          rw [← Finset.mul_sum, lintegral_finset_sum _ fun j _ => ((hNjm j).const_mul _).pow_const q]
      _ ≤ ENNReal.ofReal C_t * ∫⁻ t : ℝ, ENNReal.ofReal C_x *
          ∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖G_torus t x‖ ^ q := by
          refine mul_le_mul' le_rfl (lintegral_mono fun t => ?_)
          refine le_trans (ENNReal.sum_le_tsum _) ?_
          exact hsm (G_torus t) (fun j => G_j j t)
            (hGc.comp (continuous_const.prodMk continuous_id)) (fun j x => hGj_conv j t x)
      _ = ENNReal.ofReal (C_t * C_x) * Gq ^ q := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← ENNReal.ofReal_mul hCt_pos.le, hGq_eq]
  -- Step 3: shell bound for each n and M
  have hprojc (k : Fin d → ℤ) : Continuous (fun v : Space d => -projection k v) := by
    unfold projection; fun_prop
  have hXc (i : ℤ) (j : ℕ) : Continuous (uncurry (X_ij i j)) := by
    dsimp only [X_ij, uncurry]
    exact continuous_finset_sum _ fun k _ =>
      ((𝓕 (g_ij i j k)).continuous.comp ((hprojc k).comp continuous_fst)).mul
        ((UnitAddTorus.mFourier k).continuous.comp continuous_snd)
  have hHc (M j : ℕ) : Continuous (uncurry (H_M M j)) := by
    dsimp only [H_M, uncurry]
    exact continuous_finset_sum _ fun i _ => hXc i j
  have hXMc (M : ℕ) : Continuous (uncurry (X_M M)) := by
    dsimp only [X_M, uncurry]
    exact continuous_finset_sum _ fun j _ => hHc M j
  let D' (i : ℤ) (j : ℕ) : ℝ≥0∞ := if j < J then D_norm i j else 0
  let S (n : ℤ) (j : ℕ) : ℝ≥0∞ := ∑' m : ℤ, if -C₀ ≤ m then
        ENNReal.ofReal ((2 : ℝ) ^ (-δ * (m : ℝ))) * D' (n - m + (j : ℤ)) j else 0
  let Nn (n : ℤ) (F : Space d → UnitAddTorus (Fin d) → ℂ) : ℝ≥0∞ :=
    positiveLp a' (fun v : Space d => positiveLp r (fun x : Space d =>
      ENNReal.ofReal ‖F v (fun i => (x i : UnitAddCircle))‖) (torusMeasure d)) (shellMeasure d n)
  have hNn (n : ℤ) (F : Space d → UnitAddTorus (Fin d) → ℂ) : Nn n F =
      (∫⁻ v : Space d, ((∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖F v x‖ ^ r) ^ (1 / r)) ^ a'
        ∂(shellMeasure d n)) ^ (1 / a') := by
    have h1 (v : Space d) := torusMeasure_lintegral_eq d (fun x => ENNReal.ofReal ‖F v x‖ ^ r)
    dsimp only [Nn, positiveLp]
    simp only [h1]
  have hNsum (n : ℤ) (M j : ℕ) : Nn n (H_M M j) ≤ ∑ i ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), Nn n (X_ij i j) := by
    simp only [hNn]
    exact shell_triangle n ha'1.le hr1.le _ (fun i => X_ij i j) (fun i => hXc i j)
  have hF_gij (i : ℤ) (j : ℕ) (k : Fin d → ℤ) (τ : ℝ) :
      𝓕 (g_ij i j k) τ = spaceMult j k * (timeMult i τ * 𝓕 (g k) τ) := by
    dsimp only [g_ij]
    rw [FourierTransform.fourier_smul, SchwartzMap.smul_apply, smul_eq_mul, fourier_timeProj]
  have hXblock (n i : ℤ) (j : ℕ) : Nn n (X_ij i j) ≤
      ENNReal.ofReal (C_block * (2 : ℝ) ^ (-((n : ℝ) + (j : ℝ)) * (1 - 1 / r))) *
        positiveLp r (fun z : ℝ × Space d =>
          ENNReal.ofReal ‖∑ k ∈ s_j j, (g_ij i j k) z.1 * character k z.2‖)
          ((volume : Measure ℝ).prod (torusMeasure d)) := by
    have h1 := hblock n i j (s_j j) (g_ij i j)
      (fun k hk => spaceMult_support j k (Finset.mem_filter.mp hk).2) (by
        intro k _ τ hτ
        rw [hF_gij]
        have h0 : timeMult i τ = 0 := by
          by_contra hne
          have h2 := timeMult_support i τ hne
          rcases hτ with h | h
          · exact absurd h2.1 (not_le.mpr h)
          · exact absurd h2.2 (not_le.mpr h)
        rw [h0]; ring)
    simpa only [Nn, X_ij, character_eq_mFourier] using h1
  have hXzero (n i : ℤ) (j : ℕ) (hi : n + (j : ℤ) + C₀ < i) : Nn n (X_ij i j) = 0 := by
    rw [hNn]
    have h1 : ∫⁻ v : Space d, ((∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖X_ij i j v x‖ ^ r) ^ (1 / r)) ^ a'
        ∂(shellMeasure d n) = 0 := by
      rw [shellMeasure, lintegral_smul_measure, smul_eq_mul]
      have h2 : ∫⁻ v in velShell d n, ((∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖X_ij i j v x‖ ^ r) ^ (1 / r)) ^ a' =
          ∫⁻ v in velShell d n, 0 := by
        refine setLIntegral_congr_fun (velShell_measurable' d n) fun v hv => ?_
        have h3 : ∀ x, X_ij i j v x = 0 := by
          intro x
          refine Finset.sum_eq_zero fun k hk => ?_
          rw [hF_gij, timeMult_vanish hv (spaceMult_support j k (Finset.mem_filter.mp hk).2).1
            (by dsimp only [C₀] at hi; omega)]
          ring
        simp [h3, ENNReal.zero_rpow_of_pos hr0, ENNReal.zero_rpow_of_pos ha'0, hr0]
      rw [h2]; simp
    rw [h1, ENNReal.zero_rpow_of_pos (one_div_pos.mpr ha'0)]
  have hterm (n i : ℤ) (j : ℕ) (hj : j < J) :
      ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / p)) *
        (ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * (d : ℝ) * (1 / r - 1 / b'))) * Nn n (X_ij i j)) ≤
      ENNReal.ofReal C_block * (if -C₀ ≤ n - i + (j : ℤ) then
        ENNReal.ofReal ((2 : ℝ) ^ (-δ * ((n - i + (j : ℤ) : ℤ) : ℝ))) * D' i j else 0) := by
    by_cases hc : -C₀ ≤ n - i + (j : ℤ)
    · rw [if_pos hc]
      refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hXblock n i j))).trans (le_of_eq ?_)
      dsimp only [D', D_norm]
      rw [if_pos hj, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul hCblock_pos.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      have he := shell_exponents (d : ℝ) p r b' (i : ℝ) (j : ℝ) (n : ℝ) hd0 hp0.ne' hb'_inv
      dsimp only at he
      rw [← hδ_alt] at he
      have hl : (2 : ℝ) ^ ((n : ℝ) / p) * (2 : ℝ) ^ ((j : ℝ) * (d : ℝ) * (1 / r - 1 / b')) *
          (C_block * (2 : ℝ) ^ (-((n : ℝ) + (j : ℝ)) * (1 - 1 / r))) =
          C_block * (2 : ℝ) ^ ((n : ℝ) / p - ((n : ℝ) + j) * (1 - 1 / r) + (j : ℝ) * d * (1 / r - 1 / b')) := by
        rw [show (n : ℝ) / p - ((n : ℝ) + j) * (1 - 1 / r) + (j : ℝ) * d * (1 / r - 1 / b') =
          (n : ℝ) / p + (j : ℝ) * d * (1 / r - 1 / b') + (-((n : ℝ) + (j : ℝ)) * (1 - 1 / r)) by ring,
          Real.rpow_add zero_lt_two, Real.rpow_add zero_lt_two]
        ring
      rw [hl, he, mul_assoc C_block, ← Real.rpow_add zero_lt_two]
      congr 2
      push_cast
      ring
    · rw [if_neg hc, hXzero n i j (by omega)]
      simp
  have hNS (n : ℤ) (M j : ℕ) (hj : j < J) :
      ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / p)) *
        (ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * (d : ℝ) * (1 / r - 1 / b'))) * Nn n (H_M M j)) ≤
      ENNReal.ofReal C_block * S n j := by
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hNsum n M j))).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ => hterm n i j hj).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul' le_rfl ((ENNReal.sum_le_tsum _).trans (le_of_eq ?_))
    have h1 := (Equiv.subLeft (n + (j : ℤ))).tsum_eq (fun i : ℤ => if -C₀ ≤ n - i + (j : ℤ) then
        ENNReal.ofReal ((2 : ℝ) ^ (-δ * ((n - i + (j : ℤ) : ℤ) : ℝ))) * D' i j else 0)
    rw [← h1]
    refine tsum_congr fun m => ?_
    rw [Equiv.subLeft_apply, show n - (n + (j : ℤ) - m) + (j : ℤ) = m by ring,
      show n + (j : ℤ) - m = n - m + (j : ℤ) by ring]
  let Ψ (M : ℕ) (v : Space d) : ℝ≥0∞ :=
    (∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal ‖X_M M v x‖ ^ b') ^ (1 / b')
  have hΨm (M : ℕ) : Measurable (Ψ M) :=
    meas_Lx (hXMc M) b'
  have hshell (n : ℤ) (M : ℕ) :
      (ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / p)) *
        (∫⁻ v, Ψ M v ^ a' ∂(shellMeasure d n)) ^ (1 / a')) ^ q ≤
      ENNReal.ofReal (C_sp * C_block ^ q) * ∑' j : ℕ, S n j ^ q := by
    have h1 := hsp n J (H_M M) (fun j _ => hHc M j) (fun j _ v x => hHM_conv M j v x)
    have h2 : positiveLp a' (fun v : Space d =>
        positiveLp b' (fun x : Space d =>
          ENNReal.ofReal ‖∑ j ∈ Finset.range J, H_M M j v (fun i => (x i : UnitAddCircle))‖)
          (torusMeasure d)) (shellMeasure d n) = (∫⁻ v, Ψ M v ^ a' ∂(shellMeasure d n)) ^ (1 / a') := by
      have h3 (v : Space d) := torusMeasure_lintegral_eq d
        (fun x => ENNReal.ofReal ‖∑ j ∈ Finset.range J, H_M M j v x‖ ^ b')
      dsimp only [positiveLp, Ψ, X_M]
      simp only [h3]
    rw [h2] at h1
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
    refine (mul_le_mul' le_rfl h1).trans ?_
    rw [mul_left_comm, Finset.mul_sum, ENNReal.ofReal_mul hCsp_pos.le, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    rw [← ENNReal.tsum_mul_left]
    refine le_trans (Finset.sum_le_sum fun j hj => ?_) (ENNReal.sum_le_tsum (Finset.range J))
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.ofReal_rpow_of_nonneg hCblock_pos.le hq0.le,
      ← ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
    exact ENNReal.rpow_le_rpow (hNS n M j (Finset.mem_range.mp hj)) hq0.le
  have hM_bound (M : ℕ) :
      (∫⁻ v : Space d, (ENNReal.ofReal (Real.sqrt (∑ i, v i ^ 2) ^ (-γ)) * Ψ M v) ^ a') ^ (1 / a') ≤
        ENNReal.ofReal C_tot * Gq := by
    refine (shells_to_full (by omega) hq0 hqa' hγ_pos hγ_id (Ψ M) (hΨm M)).trans ?_
    have h1 := halfline_geom_young D' hq1.le hδ C₀ (fun j : ℕ => (j : ℤ))
    dsimp only at h1
    have h2 : ∑' j : ℕ, ∑' i : ℤ, D' i j ^ q = ∑ j ∈ Finset.range J, ∑' i : ℤ, D_norm i j ^ q := by
      rw [tsum_eq_sum (s := Finset.range J)]
      · refine Finset.sum_congr rfl fun j hj => ?_
        simp only [D', Finset.mem_range.mp hj, if_true]
      · intro j hj
        have hj' : ¬ j < J := fun h => hj (Finset.mem_range.mpr h)
        simp [D', hj', ENNReal.zero_rpow_of_pos hq0]
    rw [h2] at h1
    have h3 : ∑' n : ℤ, (ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / p)) *
        (∫⁻ v, Ψ M v ^ a' ∂(shellMeasure d n)) ^ (1 / a')) ^ q ≤
        ENNReal.ofReal (C_sp * C_block ^ q * W_geom ^ q * (C_t * C_x)) * Gq ^ q := by
      refine (ENNReal.tsum_le_tsum fun n => hshell n M).trans ?_
      rw [ENNReal.tsum_mul_left]
      refine (mul_le_mul' le_rfl (h1.trans (mul_le_mul' le_rfl hD_sum))).trans (le_of_eq ?_)
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine (ENNReal.rpow_le_rpow h3 (by positivity)).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.ofReal_rpow_of_nonneg hCtot0.le (by positivity),
      ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
  -- Step 4: pass to the limit
  have hlim : ∀ᵐ v : Space d, ∀ᶠ M : ℕ in Filter.atTop, ∀ x : UnitAddTorus (Fin d),
      X_M M v x = ∑ k ∈ s, 𝓕 (g k) (-projection k v) * UnitAddTorus.mFourier k x := by
    filter_upwards [ae_projection_ne_zero s hs0] with v hv
    have h1 : ∀ᶠ M : ℕ in Filter.atTop, ∀ k ∈ s,
        ∑ i ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), timeMult i (-projection k v) = 1 := by
      refine (Filter.eventually_all_finset s).mpr fun k hk => ?_
      obtain ⟨M₀, hM₀⟩ := sum_timeMult_eq_one (-projection k v) (neg_ne_zero.mpr (hv k hk))
      exact Filter.eventually_atTop.mpr ⟨M₀, hM₀⟩
    filter_upwards [h1] with M hM x
    dsimp only [X_M, H_M, X_ij]
    have h2 (j : ℕ) (i : ℤ) : ∑ k ∈ s_j j, 𝓕 (g_ij i j k) (-projection k v) * UnitAddTorus.mFourier k x =
        ∑ k ∈ s, spaceMult j k * (timeMult i (-projection k v) *
          (𝓕 (g k) (-projection k v) * UnitAddTorus.mFourier k x)) := by
      have h3 : ∀ k, 𝓕 (g_ij i j k) (-projection k v) * UnitAddTorus.mFourier k x =
          spaceMult j k * (timeMult i (-projection k v) *
          (𝓕 (g k) (-projection k v) * UnitAddTorus.mFourier k x)) := fun k => by rw [hF_gij]; ring
      simp only [h3]
      exact Finset.sum_filter_of_ne fun k _ hne h0 => hne (by rw [h0, zero_mul])
    simp only [h2]
    have h4 : ∀ j ∈ Finset.range J, ∑ i ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), ∑ k ∈ s,
        spaceMult j k * (timeMult i (-projection k v) *
          (𝓕 (g k) (-projection k v) * UnitAddTorus.mFourier k x)) =
        ∑ k ∈ s, spaceMult j k * (𝓕 (g k) (-projection k v) * UnitAddTorus.mFourier k x) := by
      intro j _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [← Finset.mul_sum, ← Finset.sum_mul, hM k hk, one_mul]
    rw [Finset.sum_congr rfl h4, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Finset.sum_mul, sum_spaceMult_eq_one (fun h => hs0 (h ▸ hk)) J (hJ k hk), one_mul]
  let Ψi (v : Space d) : ℝ≥0∞ :=
    (∫⁻ x : UnitAddTorus (Fin d), ENNReal.ofReal
      ‖∑ k ∈ s, 𝓕 (g k) (-projection k v) * UnitAddTorus.mFourier k x‖ ^ b') ^ (1 / b')
  have hgoal : positiveLp a' (fun v : Space d =>
          let r := Real.sqrt (∑ i, v i ^ 2)
          positiveLp b' (fun x => ENNReal.ofReal (r ^ (-γ) *
            ‖∑ k ∈ s, 𝓕 (g k) (-projection k v) * character k x‖)) (torusMeasure d)) volume =
      (∫⁻ v : Space d, (ENNReal.ofReal (Real.sqrt (∑ i, v i ^ 2) ^ (-γ)) * Ψi v) ^ a') ^ (1 / a') := by
    have h1 (v : Space d) : positiveLp b' (fun x => ENNReal.ofReal (Real.sqrt (∑ i, v i ^ 2) ^ (-γ) *
            ‖∑ k ∈ s, 𝓕 (g k) (-projection k v) * character k x‖)) (torusMeasure d) =
        ENNReal.ofReal (Real.sqrt (∑ i, v i ^ 2) ^ (-γ)) * Ψi v := by
      have hcm : Measurable (fun x : Space d => ‖∑ k ∈ s, 𝓕 (g k) (-projection k v) * character k x‖) := by
        refine Continuous.measurable (Continuous.norm (continuous_finset_sum _ fun k _ => continuous_const.mul ?_))
        unfold character projection
        fun_prop
      rw [positiveLp_const_mul _ hb'0 (Real.rpow_nonneg (Real.sqrt_nonneg _) _) _ (fun x => norm_nonneg _) hcm]
      dsimp only [positiveLp, Ψi]
      rw [← torusMeasure_lintegral_eq d (fun x => ENNReal.ofReal
        ‖∑ k ∈ s, 𝓕 (g k) (-projection k v) * UnitAddTorus.mFourier k x‖ ^ b')]
      simp only [character_eq_mFourier]
    change (∫⁻ v : Space d, (positiveLp b' (fun x => ENNReal.ofReal (Real.sqrt (∑ i, v i ^ 2) ^ (-γ) *
            ‖∑ k ∈ s, 𝓕 (g k) (-projection k v) * character k x‖)) (torusMeasure d)) ^ a') ^ (1 / a') = _
    simp only [h1]
  rw [hgoal]
  have hwm : Measurable (fun v : Space d => ENNReal.ofReal (Real.sqrt (∑ i, v i ^ 2) ^ (-γ))) := by
    refine ENNReal.measurable_ofReal.comp (Measurable.pow_const ?_ _)
    exact (by fun_prop : Continuous (fun v : Space d => Real.sqrt (∑ i, v i ^ 2))).measurable
  have hpow (M : ℕ) : ∫⁻ v : Space d, (ENNReal.ofReal (Real.sqrt (∑ i, v i ^ 2) ^ (-γ)) * Ψ M v) ^ a' ≤
      (ENNReal.ofReal C_tot * Gq) ^ a' := by
    have h1 := ENNReal.rpow_le_rpow (hM_bound M) ha'0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel ha'0.ne', ENNReal.rpow_one] at h1
  have hfat : ∫⁻ v : Space d, (ENNReal.ofReal (Real.sqrt (∑ i, v i ^ 2) ^ (-γ)) * Ψi v) ^ a' ≤
      (ENNReal.ofReal C_tot * Gq) ^ a' := by
    calc _ ≤ ∫⁻ v : Space d, Filter.liminf (fun M : ℕ =>
          (ENNReal.ofReal (Real.sqrt (∑ i, v i ^ 2) ^ (-γ)) * Ψ M v) ^ a') Filter.atTop := by
          refine lintegral_mono_ae ?_
          filter_upwards [hlim] with v hv
          refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
          filter_upwards [hv] with M hM
          dsimp only [Ψ, Ψi]
          simp only [hM, le_refl]
      _ ≤ Filter.liminf (fun M : ℕ => ∫⁻ v : Space d,
          (ENNReal.ofReal (Real.sqrt (∑ i, v i ^ 2) ^ (-γ)) * Ψ M v) ^ a') Filter.atTop :=
          lintegral_liminf_le fun M => (hwm.mul (hΨm M)).pow_const a'
      _ ≤ Filter.liminf (fun _ : ℕ => (ENNReal.ofReal C_tot * Gq) ^ a') Filter.atTop :=
          Filter.liminf_le_liminf (Filter.Eventually.of_forall hpow)
      _ = _ := Filter.liminf_const _
  refine (ENNReal.rpow_le_rpow hfat (by positivity)).trans (le_of_eq ?_)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel ha'0.ne', ENNReal.rpow_one]

end H3Main


open MeasureTheory Set
open scoped ENNReal FourierTransform Real SchwartzMap

namespace OMA.P_arxiv_2606_29993_c2_Duality

open OMA.S_arxiv_2606_29993_c2

noncomputable def projection {d : ℕ} (k : Fin d → ℤ) (v : Fin d → ℝ) : ℝ :=
  ∑ j, (k j : ℝ) * v j

noncomputable def character {d : ℕ} (k : Fin d → ℤ) (x : Fin d → ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi : ℝ) * Complex.I * (projection k x : ℝ))

theorem character_eq_mFourier {d : ℕ} (k : Fin d → ℤ) (x : Fin d → ℝ) :
    character k x = UnitAddTorus.mFourier k (fun i => (x i : UnitAddCircle)) := by
  unfold character projection
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, UnitAddCircle,
    fourier_coe_apply, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  push_cast
  ring_nf

theorem norm_character {d : ℕ} (k : Fin d → ℤ) (x : Fin d → ℝ) :
    ‖character k x‖ = 1 := by
  simp [character, Complex.norm_exp]

theorem projection_transport {d : ℕ} (k : Fin d → ℤ) (x v : Fin d → ℝ) (t : ℝ) :
    projection k (x + t • v) = projection k x + t * projection k v := by
  unfold projection
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem ray_fourier_mode {d : ℕ} (k : Fin d → ℤ) (x v : Fin d → ℝ) (h : ℝ → ℂ) :
    (∫ t : ℝ, character k (x + t • v) * h t) =
      character k x * 𝓕 h (-projection k v) := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  simp only [character, projection_transport, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_neg, mul_add, Complex.exp_add, smul_eq_mul, mul_assoc]
  congr 2
  ring_nf

theorem torusBox_ae_eq_Ioc (d : ℕ) :
    {x : Space d | ∀ i, 0 ≤ x i ∧ x i < 1} =ᵐ[volume] {x : Space d | ∀ i, x i ∈ Ioc (0 : ℝ) 1} := by
  have h1 : {x : Space d | ∀ i, 0 ≤ x i ∧ x i < 1} = univ.pi (fun _ => Ico (0 : ℝ) 1) := by
    ext x; simp [mem_pi]
  have h2 : {x : Space d | ∀ i, x i ∈ Ioc (0 : ℝ) 1} = univ.pi (fun _ => Ioc (0 : ℝ) 1) := by
    ext x; simp [mem_pi]
  rw [h1, h2, volume_pi]
  exact Measure.univ_pi_Ico_ae_eq_Icc.trans Measure.univ_pi_Ioc_ae_eq_Icc.symm

theorem torusMeasure_univ (d : ℕ) : (torusMeasure d) univ = 1 := by
  rw [torusMeasure, Measure.restrict_apply_univ]
  have h1 : {x : Space d | ∀ i, 0 ≤ x i ∧ x i < 1} = univ.pi (fun _ => Ico (0 : ℝ) 1) := by
    ext x; simp [mem_pi]
  rw [h1, Real.volume_pi_Ico]
  simp

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem torusMeasure_lintegral_eq (d : ℕ) (g : UnitAddTorus (Fin d) → ℝ≥0∞) :
    (∫⁻ x : Space d, g (fun i => (x i : UnitAddCircle)) ∂torusMeasure d) =
      ∫⁻ x : UnitAddTorus (Fin d), g x := by
  rw [torusMeasure, setLIntegral_congr (torusBox_ae_eq_Ioc d)]
  simpa using (UnitAddTorus.lintegral_preimage g 0).symm

theorem torusMeasure_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) (g : UnitAddTorus (Fin d) → E) :
    (∫ x : Space d, g (fun i => (x i : UnitAddCircle)) ∂torusMeasure d) =
      ∫ x : UnitAddTorus (Fin d), g x := by
  rw [torusMeasure, setIntegral_congr_set (torusBox_ae_eq_Ioc d)]
  simpa using (UnitAddTorus.integral_preimage g 0).symm

/-- Approximation of a continuous compactly supported function on `ℝ` by a Schwartz function
with support in a slightly larger interval. -/
theorem exists_schwartz_uniform_approx_compact (f : ℝ → ℂ) (hf : Continuous f)
    (N : ℕ) (hsupp : ∀ t : ℝ, (N : ℝ) ≤ |t| → f t = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : 𝓢(ℝ, ℂ), (∀ t : ℝ, ((N : ℝ) + 2) ≤ |t| → g t = 0) ∧
      ∀ t : ℝ, ‖g t - f t‖ ≤ ε := by
  have huc : UniformContinuousOn f (Icc (-(N : ℝ) - 1) ((N : ℝ) + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ0, hδ⟩ := huc ε hε
  let δ' := min δ (1 / 2 : ℝ)
  have hδ'0 : 0 < δ' := lt_min hδ0 (by norm_num)
  obtain ⟨g₀, hg₀_cd, hg₀_dist⟩ := hf.exists_contDiff_dist_le_of_forall_mem_ball_dist_le hδ'0
  let b : ContDiffBump (0 : ℝ) :=
    ⟨(N : ℝ) + 1, (N : ℝ) + 2, by positivity, by linarith⟩
  let gfun : ℝ → ℂ := fun t => (b t : ℂ) * g₀ t
  have hg_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) gfun := by
    change ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (Complex.ofRealCLM (b t)) * g₀ t)
    exact (Complex.ofRealCLM.contDiff.comp b.contDiff).mul hg₀_cd
  have hg_supp : HasCompactSupport gfun := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -((N : ℝ) + 2)) (b := (N : ℝ) + 2)) ?_
    intro t ht
    by_contra hnot
    have hle : b.rOut ≤ dist t 0 := by
      rw [Real.dist_eq, sub_zero]
      simp only [mem_Icc, not_and, not_le] at hnot
      change (N : ℝ) + 2 ≤ |t|
      rcases le_or_gt 0 t with ht0 | ht0
      · rw [abs_of_nonneg ht0]
        exact (hnot (by linarith)).le
      · rw [abs_of_neg ht0]
        by_contra hlt
        have : -((N : ℝ) + 2) ≤ t := by linarith
        exact (not_lt_of_ge (hnot this).le) (by linarith)
    simp [gfun, b.zero_of_le_dist hle] at ht
  refine ⟨hg_supp.toSchwartzMap hg_cd, ?_, ?_⟩
  · intro t ht
    have hle : b.rOut ≤ dist t 0 := by simpa [Real.dist_eq, b] using ht
    change ((b t : ℝ) : ℂ) * g₀ t = 0
    rw [b.zero_of_le_dist hle]; simp
  · intro t
    change ‖((b t : ℝ) : ℂ) * g₀ t - f t‖ ≤ ε
    have hdist : dist (g₀ t) (f t) ≤ ε := by
      refine hg₀_dist t ε fun x hx => ?_
      rw [Metric.mem_ball, Real.dist_eq] at hx
      have hδx : dist x t < δ := lt_of_lt_of_le hx (min_le_left _ _)
      have hhalf : |x - t| < 1 / 2 := lt_of_lt_of_le hx (min_le_right _ _)
      by_cases htN : |t| ≤ (N : ℝ) + 1 / 2
      · have ht_mem : t ∈ Icc (-(N : ℝ) - 1) ((N : ℝ) + 1) := by
          rw [abs_le] at htN
          exact ⟨by linarith, by linarith⟩
        have hx_mem : x ∈ Icc (-(N : ℝ) - 1) ((N : ℝ) + 1) := by
          rw [abs_le] at htN
          rw [abs_lt] at hhalf
          exact ⟨by linarith, by linarith⟩
        exact (hδ x hx_mem t ht_mem hδx).le
      · push_neg at htN
        have hft0 : f t = 0 := hsupp t (by linarith)
        have hxN : (N : ℝ) ≤ |x| := by
          have := abs_sub_abs_le_abs_sub t x
          rw [abs_sub_comm] at this
          linarith
        have hfx0 : f x = 0 := hsupp x hxN
        rw [hfx0, hft0, dist_self]
        exact hε.le
    by_cases htN : |t| ≤ (N : ℝ)
    · have ht_mem : t ∈ Metric.closedBall (0 : ℝ) b.rIn := by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
        exact htN.trans (by simp [b])
      rw [b.one_of_mem_closedBall ht_mem, Complex.ofReal_one, one_mul]
      simpa [dist_eq_norm] using hdist
    · push_neg at htN
      have hft0 : f t = 0 := hsupp t htN.le
      rw [hft0, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
      calc b t * ‖g₀ t‖ ≤ 1 * ‖g₀ t‖ := mul_le_mul_of_nonneg_right b.le_one (norm_nonneg _)
        _ = dist (g₀ t) (f t) := by rw [one_mul, hft0, dist_zero_right]
        _ ≤ ε := hdist

/-- Descend a continuous `ℤ^d`-periodic function on `Space d` to `C(UnitAddTorus (Fin d), ℂ)`. -/
noncomputable def periodicToTorus {d : ℕ} (F : Space d → ℂ)
    (hF : Continuous F) (hper : ∀ (k : Fin d → ℤ) (x : Space d), F (x + fun i => (k i : ℝ)) = F x) :
    C(UnitAddTorus (Fin d), ℂ) where
  toFun y := F (fun i => (AddCircle.equivIco 1 0 (y i)).1)
  continuous_toFun := by
    let Q : Set (Space d) := Icc (fun _ => 0) (fun _ => 1)
    have hQ : CompactSpace Q := isCompact_iff_compactSpace.mp isCompact_Icc
    let pr : Q → UnitAddTorus (Fin d) := fun x i => ((x.1 i : ℝ) : UnitAddCircle)
    have hpr_cont : Continuous pr := continuous_pi fun i =>
      (continuous_quotient_mk' : Continuous (fun r : ℝ => (r : UnitAddCircle))).comp
        ((continuous_apply i).comp continuous_subtype_val)
    have hpr_surj : Function.Surjective pr := by
      intro y
      have hp (i : Fin d) : 0 ≤ (AddCircle.equivIco 1 0 (y i)).1 ∧ (AddCircle.equivIco 1 0 (y i)).1 ≤ 1 := by
        have hp := (AddCircle.equivIco 1 0 (y i)).2
        exact ⟨hp.1, by simpa using hp.2.le⟩
      refine ⟨⟨fun i => (AddCircle.equivIco 1 0 (y i)).1, ⟨fun i => (hp i).1, fun i => (hp i).2⟩⟩, ?_⟩
      funext i
      exact AddCircle.coe_equivIco
    have hpr_quot : Topology.IsQuotientMap pr := hpr_cont.isClosedMap.isQuotientMap hpr_cont hpr_surj
    rw [hpr_quot.continuous_iff]
    have heq : (fun x : Q => F (fun i => (AddCircle.equivIco 1 0 (pr x i)).1)) =
        (fun x : Q => F x.1) := by
      ext x
      have hdiff (i : Fin d) : ∃ k : ℤ, (AddCircle.equivIco 1 0 (pr x i)).1 = x.1 i + (k : ℝ) := by
        have hcoe : (((AddCircle.equivIco 1 0 (pr x i)).1 : ℝ) : UnitAddCircle) = (x.1 i : UnitAddCircle) :=
          AddCircle.coe_equivIco
        rw [QuotientAddGroup.eq_iff_sub_mem] at hcoe
        rcases hcoe with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        simp only [zsmul_eq_mul, mul_one] at hk
        linarith
      choose k hk using hdiff
      have hvec : (fun i => (AddCircle.equivIco 1 0 (pr x i)).1) = x.1 + (fun i => (k i : ℝ)) := by
        ext i; exact hk i
      rw [hvec, hper]
    change Continuous (fun x : Q => F (fun i => (AddCircle.equivIco 1 0 (pr x i)).1))
    rw [heq]
    exact hF.comp continuous_subtype_val

theorem periodicToTorus_apply {d : ℕ} (F : Space d → ℂ)
    (hF : Continuous F) (hper : ∀ (k : Fin d → ℤ) (x : Space d), F (x + fun i => (k i : ℝ)) = F x)
    (x : Space d) :
    periodicToTorus F hF hper (fun i => (x i : UnitAddCircle)) = F x := by
  change F (fun i => (AddCircle.equivIco 1 0 (x i : UnitAddCircle)).1) = F x
  have hdiff (i : Fin d) : ∃ k : ℤ, (AddCircle.equivIco 1 0 (x i : UnitAddCircle)).1 = x i + (k : ℝ) := by
    have hcoe : (((AddCircle.equivIco 1 0 (x i : UnitAddCircle)).1 : ℝ) : UnitAddCircle) = (x i : UnitAddCircle) :=
      AddCircle.coe_equivIco
    rw [QuotientAddGroup.eq_iff_sub_mem] at hcoe
    rcases hcoe with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hk
    linarith
  choose k hk using hdiff
  have hvec : (fun i => (AddCircle.equivIco 1 0 (x i : UnitAddCircle)).1) = x + (fun i => (k i : ℝ)) := by
    ext i; exact hk i
  rw [hvec, hper]

/-- Uniform approximation of a continuous function on `UnitAddTorus (Fin d)` by trigonometric polynomials. -/
theorem exists_torus_mFourier_approx {d : ℕ} (F : C(UnitAddTorus (Fin d), ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
      ∀ x : UnitAddTorus (Fin d), ‖(∑ k ∈ s, c k * UnitAddTorus.mFourier k x) - F x‖ ≤ ε := by
  have hmem : F ∈ (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin d)))).topologicalClosure := by
    rw [UnitAddTorus.span_mFourier_closure_eq_top]
    trivial
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hmem
  obtain ⟨P, hP_mem, hP_dist⟩ := hmem ε hε
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hP_mem
  refine ⟨c.support, c, fun x => ?_⟩
  have hPx : P x = ∑ k ∈ c.support, c k * UnitAddTorus.mFourier k x := by
    rw [← hc]
    simp [Finsupp.sum, ContinuousMap.coe_sum, ContinuousMap.coe_smul, smul_eq_mul]
  rw [← hPx]
  have hdist : ‖P x - F x‖ ≤ dist F P := by
    rw [dist_comm, dist_eq_norm]
    exact ContinuousMap.norm_coe_le_norm (P - F) x
  exact hdist.trans hP_dist.le

/-- Uniform approximation of a continuous `ℤ^d`-periodic function compactly supported in `t`
by a finite sum of spatial characters with compactly supported Schwartz coefficients in `t`. -/
theorem exists_periodic_schwartz_approx {d : ℕ} (U : ℝ × Space d → ℂ) (hU : Continuous U)
    (hper : ∀ (k : Fin d → ℤ) (t : ℝ) (x : Space d), U (t, x + fun i => (k i : ℝ)) = U (t, x))
    (N : ℕ) (hsupp : ∀ t : ℝ, ∀ x : Space d, (N : ℝ) ≤ |t| → U (t, x) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset (Fin d → ℤ)) (g : (Fin d → ℤ) → 𝓢(ℝ, ℂ)),
      (∀ k t, ((N : ℝ) + 2) ≤ |t| → g k t = 0) ∧
      ∀ t x, ‖(∑ k ∈ s, g k t * character k x) - U (t, x)‖ ≤ ε := by
  classical
  by_cases hN0 : N = 0
  · subst hN0
    refine ⟨∅, 0, by simp, fun t x => ?_⟩
    rw [Finset.sum_empty, zero_sub, norm_neg, hsupp t x (by simp), norm_zero]
    exact hε.le
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  let K : Set (ℝ × Space d) := Icc (-(N : ℝ)) (N : ℝ) ×ˢ Icc (fun _ => 0) (fun _ => 1)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have huc : UniformContinuousOn U K := hK.uniformContinuousOn_of_continuous hU.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ0, hδ⟩ := huc (ε / 3) (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * (N : ℝ) / δ)
  have hMpos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := Nat.eq_zero_of_not_pos h0
    rw [hM0, Nat.cast_zero] at hM
    exact (not_lt_of_ge (by positivity : 0 ≤ 2 * (N : ℝ) / δ)) hM
  let h : ℝ := 2 * (N : ℝ) / (M : ℝ)
  have hh0 : 0 < h := by positivity
  have hhδ : h < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hMpos)]
    rw [div_lt_iff₀ hδ0] at hM
    linarith
  let tgrid : ℕ → ℝ := fun m => -(N : ℝ) + (m : ℝ) * h
  have htgrid_diff (m : ℕ) : tgrid (m + 1) - tgrid m = h := by
    dsimp [tgrid]; push_cast; ring
  have htgrid_M : tgrid M = (N : ℝ) := by
    dsimp [tgrid, h]
    have hM0' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
    field_simp
    ring
  let φ : ℕ → ℝ → ℝ := fun m t => max (1 - |t - tgrid m| / h) 0
  have hφ_cont (m : ℕ) : Continuous (φ m) := by unfold φ; fun_prop
  have hφ_nonneg (m : ℕ) (t : ℝ) : 0 ≤ φ m t := le_max_right _ _
  have hφ_supp_grid (m : ℕ) (t : ℝ) (hm1 : 1 ≤ m) (hm2 : m ≤ M - 1) (ht : (N : ℝ) ≤ |t|) :
      φ m t = 0 := by
    unfold φ
    rw [max_eq_right_iff, sub_nonpos, one_le_div hh0]
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hm2' : (m : ℝ) ≤ (M : ℝ) - 1 := by
      have : m + 1 ≤ M := by omega
      have : (m : ℝ) + 1 ≤ M := by exact_mod_cast this
      linarith
    have hlow : -(N : ℝ) + h ≤ tgrid m := by dsimp [tgrid]; nlinarith
    have hhigh : tgrid m ≤ (N : ℝ) - h := by
      dsimp [tgrid]
      have : (M : ℝ) * h = 2 * (N : ℝ) := by
                      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
                      dsimp only [h]; field_simp
      nlinarith
    rcases le_abs.mp ht with hpos | hneg
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith
  have hφ_sum (t : ℝ) (ht : t ∈ Icc (-(N : ℝ)) (N : ℝ)) :
      ∑ m ∈ Finset.range (M + 1), φ m t = 1 := by
    have hcell : ∃ k : ℕ, k < M ∧ tgrid k ≤ t ∧ t ≤ tgrid (k + 1) := by
      by_cases htN : t = (N : ℝ)
      · refine ⟨M - 1, Nat.sub_lt hMpos zero_lt_one, ?_, ?_⟩
        · have : M - 1 + 1 = M := Nat.sub_add_cancel hMpos
          have hd := htgrid_diff (M - 1)
          rw [this, htgrid_M] at hd
          rw [htN]; linarith
        · have : M - 1 + 1 = M := Nat.sub_add_cancel hMpos
          rw [this, htgrid_M, htN]
      · have ht_lt : t < (N : ℝ) := lt_of_le_of_ne ht.2 htN
        let k := Nat.floor ((t + (N : ℝ)) / h)
        have hnonneg : 0 ≤ (t + (N : ℝ)) / h := div_nonneg (by linarith [ht.1]) hh0.le
        have hlt_M : (t + (N : ℝ)) / h < (M : ℝ) := by
          rw [div_lt_iff₀ hh0]
          have : (M : ℝ) * h = 2 * (N : ℝ) := by
                      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
                      dsimp only [h]; field_simp
          linarith
        have hk_lt : k < M := by
          rw [← @Nat.cast_lt ℝ]
          exact (Nat.floor_le hnonneg).trans_lt hlt_M
        refine ⟨k, hk_lt, ?_, ?_⟩
        · have hk1 : (k : ℝ) ≤ (t + (N : ℝ)) / h := Nat.floor_le hnonneg
          rw [le_div_iff₀ hh0] at hk1
          dsimp [tgrid]; linarith
        · have hk2 : (t + (N : ℝ)) / h < (k : ℝ) + 1 := Nat.lt_floor_add_one _
          rw [div_lt_iff₀ hh0] at hk2
          dsimp [tgrid]; push_cast; linarith
    obtain ⟨k, hkM, hkt1, hkt2⟩ := hcell
    have hzero (m : ℕ) (hm1 : m ≠ k) (hm2 : m ≠ k + 1) : φ m t = 0 := by
      unfold φ
      rw [max_eq_right_iff, sub_nonpos, one_le_div hh0]
      rcases lt_or_gt_of_ne hm1 with hlt | hgt
      · have hm_le : m + 1 ≤ k := hlt
        have h1 : tgrid m + h = tgrid (m + 1) := by linarith [htgrid_diff m]
        have h2 : tgrid (m + 1) ≤ tgrid k := by
          dsimp [tgrid]
          have : ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hm_le
          nlinarith
        rw [abs_of_nonneg (by linarith)]; linarith
      · have hk_le : k + 2 ≤ m := by omega
        have h1 : tgrid (k + 1) + h = tgrid (k + 2) := by linarith [htgrid_diff (k + 1)]
        have h2 : tgrid (k + 2) ≤ tgrid m := by
          dsimp [tgrid]
          have : ((k + 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk_le
          nlinarith
        rw [abs_of_nonpos (by linarith)]; linarith
    have hk_mem : k ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
    have hk1_mem : k + 1 ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hk_mem,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hk1_mem⟩)]
    have hsum0 : ∑ m ∈ (Finset.range (M + 1)).erase k |>.erase (k + 1), φ m t = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hm
      exact hzero m hm.2.1 hm.1
    rw [hsum0, add_zero]
    have h1 : φ k t = 1 - (t - tgrid k) / h := by
      unfold φ
      rw [abs_of_nonneg (by linarith)]
      exact max_eq_left (sub_nonneg.mpr ((div_le_one hh0).mpr (by linarith [htgrid_diff k])))
    have h2 : φ (k + 1) t = 1 - (tgrid (k + 1) - t) / h := by
      unfold φ
      rw [abs_of_nonpos (by linarith), neg_sub]
      exact max_eq_left (sub_nonneg.mpr ((div_le_one hh0).mpr (by linarith [htgrid_diff k])))
    rw [h1, h2]
    have hdiff := htgrid_diff k
    field_simp
    linarith
  -- For each m ∈ {1, ..., M - 1}, approximate U(tgrid m, ·) on UnitAddTorus
  have htorus_approx (m : ℕ) :
      ∃ (sm : Finset (Fin d → ℤ)) (cm : (Fin d → ℤ) → ℂ),
        ∀ x : Space d, ‖(∑ k ∈ sm, cm k * character k x) - U (tgrid m, x)‖ ≤ ε / 3 := by
    let Fm := periodicToTorus (fun x => U (tgrid m, x))
      (hU.comp (continuous_const.prodMk continuous_id)) (fun k x => hper k (tgrid m) x)
    obtain ⟨sm, cm, hcm⟩ := exists_torus_mFourier_approx Fm (by positivity : 0 < ε / 3)
    refine ⟨sm, cm, fun x => ?_⟩
    have := hcm (fun i => (x i : UnitAddCircle))
    simp_rw [← character_eq_mFourier] at this
    rwa [periodicToTorus_apply] at this
  choose sm cm hcm using htorus_approx
  -- Approximate φ m by Schwartz ψ m for each m ∈ [1, M-1]
  have hschwartz_approx (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ M - 1) :
      ∃ ψm : 𝓢(ℝ, ℂ), (∀ t : ℝ, ((N : ℝ) + 2) ≤ |t| → ψm t = 0) ∧
        ∀ t : ℝ, ‖ψm t - (φ m t : ℂ)‖ ≤
          ε / (3 * (M : ℝ) * (∑ k ∈ sm m, ‖cm m k‖ + 1)) := by
    have hεm : 0 < ε / (3 * (M : ℝ) * (∑ k ∈ sm m, ‖cm m k‖ + 1)) := by
      have hsum_nonneg : 0 ≤ ∑ k ∈ sm m, ‖cm m k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      positivity
    exact exists_schwartz_uniform_approx_compact (fun t => (φ m t : ℂ))
      (Complex.continuous_ofReal.comp (hφ_cont m)) N
      (fun t ht => by simp [hφ_supp_grid m t hm1 hm2 ht]) hεm
  -- Collect into a single finite set s and Schwartz functions g k
  let idx := (Finset.Icc 1 (M - 1))
  have hψm : ∀ m ∈ idx, ∃ ψm : 𝓢(ℝ, ℂ), (∀ t : ℝ, ((N : ℝ) + 2) ≤ |t| → ψm t = 0) ∧
      ∀ t : ℝ, ‖ψm t - (φ m t : ℂ)‖ ≤
        ε / (3 * (M : ℝ) * (∑ k ∈ sm m, ‖cm m k‖ + 1)) := fun m hm =>
    hschwartz_approx m (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
  choose! ψ hψ_supp hψ_dist using hψm
  let s : Finset (Fin d → ℤ) := idx.biUnion sm
  let g : (Fin d → ℤ) → 𝓢(ℝ, ℂ) := fun k =>
    ∑ m ∈ idx, if k ∈ sm m then cm m k • ψ m else 0
  refine ⟨s, g, ?_, ?_⟩
  · intro k t ht
    simp only [g, SchwartzMap.sum_apply]
    refine Finset.sum_eq_zero fun m hm => ?_
    split_ifs
    · simp [hψ_supp m hm t ht]
    · rfl
  · intro t x
    let G_sum := ∑ k ∈ s, g k t * character k x
    have hG_eq : G_sum = ∑ m ∈ idx, ψ m t * ∑ k ∈ sm m, cm m k * character k x := by
      dsimp [G_sum, g]
      simp_rw [SchwartzMap.sum_apply, Finset.sum_mul, Finset.sum_comm (s := s)]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mul_sum]
      have hsub : sm m ⊆ s := Finset.subset_biUnion_of_mem sm hm
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [if_pos hk]
        simp only [SchwartzMap.smul_apply, smul_eq_mul]
        ring
      · intro k _ hkn
        rw [if_neg hkn]; simp
    let mid1 := ∑ m ∈ idx, (φ m t : ℂ) * ∑ k ∈ sm m, cm m k * character k x
    let mid2 := ∑ m ∈ idx, (φ m t : ℂ) * U (tgrid m, x)
    have h1 : ‖G_sum - mid1‖ ≤ ε / 3 := by
      rw [hG_eq]
      dsimp [mid1]
      rw [← Finset.sum_sub_distrib]
      calc ‖∑ m ∈ idx, (ψ m t * ∑ k ∈ sm m, cm m k * character k x -
              (φ m t : ℂ) * ∑ k ∈ sm m, cm m k * character k x)‖
          ≤ ∑ m ∈ idx, ‖(ψ m t - (φ m t : ℂ)) * ∑ k ∈ sm m, cm m k * character k x‖ := by
            refine (norm_sum_le _ _).trans (le_of_eq ?_)
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [sub_mul]
        _ ≤ ∑ m ∈ idx, (ε / (3 * (M : ℝ) * (∑ k ∈ sm m, ‖cm m k‖ + 1))) *
              (∑ k ∈ sm m, ‖cm m k‖ + 1) := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [norm_mul]
            refine mul_le_mul (hψ_dist m hm t) ?_ (norm_nonneg _) (by positivity)
            calc ‖∑ k ∈ sm m, cm m k * character k x‖
                ≤ ∑ k ∈ sm m, ‖cm m k * character k x‖ := norm_sum_le _ _
              _ = ∑ k ∈ sm m, ‖cm m k‖ := by
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [norm_mul, norm_character, mul_one]
              _ ≤ ∑ k ∈ sm m, ‖cm m k‖ + 1 := by linarith
        _ ≤ ∑ _m ∈ idx, ε / (3 * (M : ℝ)) := by
            refine Finset.sum_le_sum fun m hm => le_of_eq ?_
            have hsum_pos : 0 < ∑ k ∈ sm m, ‖cm m k‖ + 1 := by
              have : 0 ≤ ∑ k ∈ sm m, ‖cm m k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
              linarith
            have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
            field_simp [hsum_pos.ne', hMne]
        _ ≤ ε / 3 := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcard : (idx.card : ℝ) ≤ (M : ℝ) := by
              have : idx.card ≤ M := by simp [idx]
              exact_mod_cast this
            have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
            calc (idx.card : ℝ) * (ε / (3 * (M : ℝ)))
                ≤ (M : ℝ) * (ε / (3 * (M : ℝ))) := mul_le_mul_of_nonneg_right hcard (by positivity)
              _ = ε / 3 := by field_simp [hMne]
    have h2 : ‖mid1 - mid2‖ ≤ ε / 3 := by
      dsimp [mid1, mid2]
      by_cases htI : t ∈ Icc (-(N : ℝ)) (N : ℝ)
      · rw [← Finset.sum_sub_distrib]
        calc ‖∑ m ∈ idx, ((φ m t : ℂ) * ∑ k ∈ sm m, cm m k * character k x -
                (φ m t : ℂ) * U (tgrid m, x))‖
            ≤ ∑ m ∈ idx, ‖(φ m t : ℂ) * ((∑ k ∈ sm m, cm m k * character k x) - U (tgrid m, x))‖ := by
              refine (norm_sum_le _ _).trans (le_of_eq ?_)
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [mul_sub]
          _ ≤ ∑ m ∈ idx, φ m t * (ε / 3) := by
              refine Finset.sum_le_sum fun m _ => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg m t)]
              exact mul_le_mul_of_nonneg_left (hcm m x) (hφ_nonneg m t)
          _ = (∑ m ∈ idx, φ m t) * (ε / 3) := by rw [Finset.sum_mul]
          _ ≤ 1 * (ε / 3) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              calc ∑ m ∈ idx, φ m t
                  ≤ ∑ m ∈ Finset.range (M + 1), φ m t :=
                    Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => Finset.mem_range.mpr (by
                      simp only [idx, Finset.mem_Icc] at hm; omega)) (fun m _ _ => hφ_nonneg m t)
                _ = 1 := hφ_sum t htI
          _ = ε / 3 := one_mul _
      · have hnot : (N : ℝ) ≤ |t| := by
          simp only [mem_Icc, not_and, not_le] at htI
          rcases le_or_gt 0 t with ht0 | ht0
          · rw [abs_of_nonneg ht0]; exact (htI (by linarith)).le
          · rw [abs_of_neg ht0]
            by_contra hlt
            have : -(N : ℝ) ≤ t := by linarith
            exact (not_lt_of_ge (htI this).le) (by linarith)
        have hzero : mid1 = 0 ∧ mid2 = 0 := by
          constructor <;> refine Finset.sum_eq_zero fun m hm => ?_ <;>
          · simp only [idx, Finset.mem_Icc] at hm
            rw [hφ_supp_grid m t hm.1 hm.2 hnot, Complex.ofReal_zero, zero_mul]
        change ‖mid1 - mid2‖ ≤ ε / 3
        rw [hzero.1, hzero.2, sub_self, norm_zero]
        positivity
    have h3 : ‖mid2 - U (t, x)‖ ≤ ε / 3 := by
      dsimp [mid2]
      by_cases htI : t ∈ Icc (-(N : ℝ)) (N : ℝ)
      · have hU0 : U (tgrid 0, x) = 0 := by
          apply hsupp
          simp [tgrid, abs_neg, abs_of_nonneg hNpos.le]
        have hUM : U (tgrid M, x) = 0 := by
          apply hsupp
          rw [htgrid_M, abs_of_nonneg hNpos.le]
        have hid_sum : ∑ m ∈ idx, (φ m t : ℂ) * U (tgrid m, x) =
            ∑ m ∈ Finset.range (M + 1), (φ m t : ℂ) * U (tgrid m, x) := by
          have hsub : idx ⊆ Finset.range (M + 1) := fun m hm => by
            simp only [idx, Finset.mem_Icc] at hm
            exact Finset.mem_range.mpr (by omega)
          refine Finset.sum_subset hsub fun m hm hmn => ?_
          rw [Finset.mem_range] at hm
          simp only [idx, Finset.mem_Icc, not_and, not_le] at hmn
          have hor : m = 0 ∨ m = M := by omega
          rcases hor with rfl | rfl
          · rw [hU0, mul_zero]
          · rw [hUM, mul_zero]
        rw [hid_sum]
        have hU_eq : U (t, x) = ∑ m ∈ Finset.range (M + 1), (φ m t : ℂ) * U (t, x) := by
          rw [← Finset.sum_mul, ← Complex.ofReal_sum, hφ_sum t htI, Complex.ofReal_one, one_mul]
        conv_lhs => rw [hU_eq, ← Finset.sum_sub_distrib]
        calc ‖∑ m ∈ Finset.range (M + 1), ((φ m t : ℂ) * U (tgrid m, x) - (φ m t : ℂ) * U (t, x))‖
            ≤ ∑ m ∈ Finset.range (M + 1), ‖(φ m t : ℂ) * (U (tgrid m, x) - U (t, x))‖ := by
              refine (norm_sum_le _ _).trans (le_of_eq ?_)
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [mul_sub]
          _ ≤ ∑ m ∈ Finset.range (M + 1), φ m t * (ε / 3) := by
              refine Finset.sum_le_sum fun m hm => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg m t)]
              by_cases hφ0 : φ m t = 0
              · rw [hφ0, zero_mul, zero_mul]
              · have hlt : |t - tgrid m| < h := by
                  by_contra hge
                  push_neg at hge
                  apply hφ0
                  unfold φ
                  rw [max_eq_right_iff, sub_nonpos, one_le_div hh0]
                  exact hge
                let x0 : Space d := fun i => Int.fract (x i)
                have hper_t : U (t, x) = U (t, x0) := by
                  have hx : x0 + (fun i => ((⌊x i⌋ : ℤ) : ℝ)) = x := by
                    ext i; exact Int.fract_add_floor (x i)
                  conv_lhs => rw [← hx, hper]
                have hper_m : U (tgrid m, x) = U (tgrid m, x0) := by
                  have hx : x0 + (fun i => ((⌊x i⌋ : ℤ) : ℝ)) = x := by
                    ext i; exact Int.fract_add_floor (x i)
                  conv_lhs => rw [← hx, hper]
                rw [hper_m, hper_t]
                have hx0K : x0 ∈ Icc (fun _ : Fin d => (0 : ℝ)) (fun _ => 1) :=
                  ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩
                have htgrid_mem : tgrid m ∈ Icc (-(N : ℝ)) (N : ℝ) := by
                  rw [Finset.mem_range] at hm
                  have hm' : (m : ℝ) ≤ M := by exact_mod_cast (by omega : m ≤ M)
                  constructor
                  · dsimp [tgrid]; nlinarith
                  · dsimp [tgrid]
                    have : (M : ℝ) * h = 2 * (N : ℝ) := by
                      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
                      dsimp only [h]; field_simp
                    nlinarith
                have hdist_prod : dist (tgrid m, x0) (t, x0) < δ := by
                  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, abs_sub_comm]
                  exact hlt.trans hhδ
                exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using (hδ (tgrid m, x0) ⟨htgrid_mem, hx0K⟩ (t, x0) ⟨htI, hx0K⟩ hdist_prod).le) (hφ_nonneg m t)
          _ = (∑ m ∈ Finset.range (M + 1), φ m t) * (ε / 3) := by rw [Finset.sum_mul]
          _ = ε / 3 := by rw [hφ_sum t htI, one_mul]
      · have hnot : (N : ℝ) ≤ |t| := by
          simp only [mem_Icc, not_and, not_le] at htI
          rcases le_or_gt 0 t with ht0 | ht0
          · rw [abs_of_nonneg ht0]; exact (htI (by linarith)).le
          · rw [abs_of_neg ht0]
            by_contra hlt
            have : -(N : ℝ) ≤ t := by linarith
            exact (not_lt_of_ge (htI this).le) (by linarith)
        have hzero : mid2 = 0 := Finset.sum_eq_zero fun m hm => by
          simp only [idx, Finset.mem_Icc] at hm
          rw [hφ_supp_grid m t hm.1 hm.2 hnot, Complex.ofReal_zero, zero_mul]
        change ‖mid2 - U (t, x)‖ ≤ ε / 3
        rw [hzero, hsupp t x hnot, sub_self, norm_zero]
        positivity
    calc ‖G_sum - U (t, x)‖
        = ‖(G_sum - mid1) + (mid1 - mid2) + (mid2 - U (t, x))‖ := by ring_nf
      _ ≤ ‖G_sum - mid1 + (mid1 - mid2)‖ + ‖mid2 - U (t, x)‖ := norm_add_le _ _
      _ ≤ (‖G_sum - mid1‖ + ‖mid1 - mid2‖) + ‖mid2 - U (t, x)‖ := by
          gcongr
          exact norm_add_le _ _
      _ ≤ ε / 3 + ε / 3 + ε / 3 := add_le_add (add_le_add h1 h2) h3
      _ = ε := by ring

private def unitBox (d : ℕ) : Set (Fin d → ℝ) := Icc (fun _ => 0) (fun _ => 1)

private theorem unitInterval_periodic_integral (f : ℝ → ℂ)
    (hf : Function.Periodic f 1) (u : ℝ) :
    (∫ x in Icc (0 : ℝ) 1, f (x + u)) = ∫ x in Icc (0 : ℝ) 1, f x := by
  have hI : Icc (0 : ℝ) 1 =ᵐ[(volume : Measure ℝ)] Ioc 0 1 := Ioc_ae_eq_Icc.symm
  rw [setIntegral_congr_set hI, setIntegral_congr_set hI]
  rw [← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_comp_add_right]
  simpa [add_comm] using hf.intervalIntegral_add_eq u 0

theorem periodic_cube_integral (d : ℕ) (f : (Fin d → ℝ) → ℂ)
    (hf : Continuous f)
    (hp : ∀ (k : Fin d → ℤ) (x : Fin d → ℝ), f (x + (fun i => (k i : ℝ))) = f x)
    (u : Fin d → ℝ) :
    (∫ x in unitBox d, f (x + u)) = ∫ x in unitBox d, f x := by
  induction d with
  | zero =>
    have h : u = 0 := Subsingleton.elim _ _
    simp only [h, add_zero]
  | succ d ih =>
    let e : (ℝ × (Fin d → ℝ)) ≃ᵐ (Fin (d + 1) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm
    have he : MeasurePreserving e :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm _
    have hbox : e ⁻¹' unitBox (d + 1) = Icc (0 : ℝ) 1 ×ˢ unitBox d :=
      ((Fin.insertNthOrderIso (fun _ => ℝ) 0).preimage_Icc _ _).trans (Icc_prod_eq _ _)
    have hfun (z : ℝ × (Fin d → ℝ)) : e z = Fin.cons z.1 z.2 := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
    have hf' : Continuous (fun x : Fin (d + 1) → ℝ => f (x + u)) := by fun_prop
    have hcons : Continuous (fun z : ℝ × (Fin d → ℝ) =>
        Fin.cons (α := fun _ : Fin (d + 1) => ℝ) z.1 z.2) := by
      apply continuous_pi
      intro j
      cases j using Fin.cases with
      | zero => exact continuous_fst
      | succ j => exact (continuous_apply j).comp continuous_snd
    rw [← he.setIntegral_preimage_emb e.measurableEmbedding (fun x => f (x + u)) (unitBox (d + 1)),
        ← he.setIntegral_preimage_emb e.measurableEmbedding f (unitBox (d + 1)), hbox]
    simp_rw [hfun]
    rw [Measure.volume_eq_prod, setIntegral_prod, setIntegral_prod]
    · have hsplit (x : ℝ) (y : Fin d → ℝ) :
          Fin.cons x y + u = Fin.cons (x + u 0) (y + Fin.tail u) := by
        ext i; cases i using Fin.cases <;> simp [Fin.tail]
      simp_rw [hsplit]
      have hinner (x : ℝ) :
          (∫ y in unitBox d, f (Fin.cons (x + u 0) (y + Fin.tail u))) =
            ∫ y in unitBox d, f (Fin.cons (x + u 0) y) := by
        refine ih (fun y => f (Fin.cons (x + u 0) y)) ?_ ?_ (Fin.tail u)
        · exact hf.comp (continuous_pi fun j => by
            cases j using Fin.cases with
            | zero => exact continuous_const
            | succ j => exact continuous_apply j)
        · intro k y
          have hk : Fin.cons (x + u 0) (y + (fun j => (k j : ℝ))) =
              Fin.cons (x + u 0) y + (fun j => ((Fin.cons (α := fun _ => ℤ) 0 k j : ℤ) : ℝ)) := by
            ext j; cases j using Fin.cases <;> simp
          rw [hk, hp]
      simp_rw [hinner]
      have hperiod : Function.Periodic (fun x : ℝ => ∫ y in unitBox d, f (Fin.cons x y)) 1 := by
        intro x
        apply setIntegral_congr_fun (by exact measurableSet_Icc) fun y _ => ?_
        have hk : Fin.cons (x + 1) y =
            Fin.cons x y + (fun j => ((Fin.cons (α := fun _ => ℤ) 1 (fun _ => 0) j : ℤ) : ℝ)) := by
          ext j; cases j using Fin.cases <;> simp
        rw [hk, hp]
      exact unitInterval_periodic_integral _ hperiod (u 0)
    · rw [← Measure.volume_eq_prod]
      exact (hf.comp hcons).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    · rw [← Measure.volume_eq_prod]
      exact (hf'.comp hcons).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem periodic_torusMeasure_integral {d : ℕ} (f : Space d → ℂ)
    (hf : Continuous f)
    (hp : ∀ (k : Fin d → ℤ) (x : Space d), f (x + (fun i => (k i : ℝ))) = f x)
    (u : Space d) :
    (∫ x, f (x + u) ∂torusMeasure d) = ∫ x, f x ∂torusMeasure d := by
  have hbox : {x : Space d | ∀ i, 0 ≤ x i ∧ x i < 1} = univ.pi (fun _ => Ico (0 : ℝ) 1) := by
    ext x; simp [mem_pi]
  have hae : univ.pi (fun _ : Fin d => Ico (0 : ℝ) 1) =ᵐ[volume] unitBox d := by
    rw [volume_pi]
    exact Measure.univ_pi_Ico_ae_eq_Icc
  rw [torusMeasure, hbox]
  exact (setIntegral_congr_set hae).trans
    ((periodic_cube_integral d f hf hp u).trans (setIntegral_congr_set hae).symm)

theorem isTest_bounded {d : ℕ} {f : Space d × Space d → ℂ} (hf : IsTest f) :
    ∃ (K : Set (Space d)) (M : ℝ), IsCompact K ∧ 0 ≤ M ∧
      (∀ x v, v ∉ K → f (x, v) = 0) ∧ (∀ x v, ‖f (x, v)‖ ≤ M) := by
  rcases hf with ⟨hfc, hper, ⟨K, hK, hsupp⟩, _⟩
  let Q : Set (Space d) := Icc (fun _ => 0) (fun _ => 1)
  have hQ : IsCompact Q := isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := (hQ.prod hK).bddAbove_image hfc.norm.continuousOn
  let M := max M₀ 0
  refine ⟨K, M, hK, le_max_right _ _, hsupp, fun x v => ?_⟩
  by_cases hv : v ∈ K
  · let y : Space d := fun i => Int.fract (x i)
    have hy : y ∈ Q := ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩
    have heq : y + (fun i => ((⌊x i⌋ : ℤ) : ℝ)) = x := by ext i; exact Int.fract_add_floor (x i)
    have hfx : f (x, v) = f (y, v) := by simpa only [heq] using hper (fun i => ⌊x i⌋) y v
    rw [hfx]
    exact (hM₀ ⟨(y, v), ⟨hy, hv⟩, rfl⟩).trans (le_max_left _ _)
  · rw [hsupp x v hv, norm_zero]
    exact le_max_right _ _

theorem density_continuous {d : ℕ} {f : Space d × Space d → ℂ} (hf : IsTest f) :
    Continuous (density f) := by
  obtain ⟨K, M, hK, _, hsupp, hbd⟩ := isTest_bounded hf
  have hfc := hf.1
  have hmeas : ∀ z : ℝ × Space d, AEStronglyMeasurable
      (fun v : Space d => f (z.2 - z.1 • v, v)) volume := fun z =>
    (Continuous.aestronglyMeasurable (by fun_prop))
  refine continuous_of_dominated (bound := K.indicator (fun _ => M)) hmeas ?_ ?_ ?_
  · intro z
    refine Filter.Eventually.of_forall fun v => ?_
    by_cases hv : v ∈ K
    · simpa [Set.indicator_of_mem hv] using hbd (z.2 - z.1 • v) v
    · simp [Set.indicator_of_notMem hv, hsupp _ _ hv]
  · exact (integrable_indicator_iff hK.measurableSet).2
      (integrableOn_const hK.measure_lt_top.ne)
  · refine Filter.Eventually.of_forall fun v => ?_
    fun_prop

theorem density_bounded {d : ℕ} {f : Space d × Space d → ℂ} (hf : IsTest f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℝ × Space d, ‖density f z‖ ≤ B := by
  obtain ⟨K, M, hK, hM, hsupp, hbd⟩ := isTest_bounded hf
  refine ⟨M * (volume K).toReal, mul_nonneg hM ENNReal.toReal_nonneg, fun z => ?_⟩
  have hint : Integrable (K.indicator (fun _ : Space d => M)) :=
    (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne)
  calc ‖density f z‖
      ≤ ∫ v : Space d, ‖f (z.2 - z.1 • v, v)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v : Space d, K.indicator (fun _ => M) v := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hint ?_
        refine Filter.Eventually.of_forall fun v => ?_
        by_cases hv : v ∈ K
        · simp [Set.indicator_of_mem hv, hbd]
        · simp [Set.indicator_of_notMem hv, hsupp _ _ hv]
    _ = M * (volume K).toReal := by
        rw [integral_indicator hK.measurableSet, integral_const, smul_eq_mul,
          Measure.real_def, Measure.restrict_apply_univ, mul_comm]

theorem density_periodic {d : ℕ} {f : Space d × Space d → ℂ} (hf : IsTest f)
    (k : Fin d → ℤ) (t : ℝ) (x : Space d) :
    density f (t, x + fun i => (k i : ℝ)) = density f (t, x) := by
  unfold density
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  have h : x + (fun i => (k i : ℝ)) - t • v = (x - t • v) + (fun i => (k i : ℝ)) := by
    ext i; simp; ring
  change f (x + (fun i => (k i : ℝ)) - t • v, v) = f (x - t • v, v)
  rw [h, hf.2.1]

theorem density_zero_mean {d : ℕ} {f : Space d × Space d → ℂ} (hf : IsTest f) (t : ℝ) :
    (∫ x, density f (t, x) ∂torusMeasure d) = 0 := by
  obtain ⟨K, M, hK, hM, hsupp, hbd⟩ := isTest_bounded hf
  haveI : IsProbabilityMeasure (torusMeasure d) := ⟨torusMeasure_univ d⟩
  have hfc := hf.1
  have hint : Integrable (Function.uncurry fun (x v : Space d) => f (x - t • v, v))
      ((torusMeasure d).prod volume) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry fun (x v : Space d) => f (x - t • v, v))
        ((torusMeasure d).prod volume) :=
      (Continuous.aestronglyMeasurable (by fun_prop))
    have hbound : Integrable (fun z : Space d × Space d => (1 : ℝ) * K.indicator (fun _ => M) z.2)
        ((torusMeasure d).prod volume) :=
      (integrable_const (1 : ℝ)).mul_prod
        ((integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne))
    refine hbound.mono hmeas (Filter.Eventually.of_forall fun ⟨x, v⟩ => ?_)
    rw [one_mul, Real.norm_of_nonneg (by
      by_cases hv : v ∈ K
      · simp [Set.indicator_of_mem hv, hM]
      · simp [Set.indicator_of_notMem hv])]
    by_cases hv : v ∈ K
    · simp [Set.indicator_of_mem hv, hbd]
    · simp [Set.indicator_of_notMem hv, hsupp _ _ hv]
  have hswap := integral_integral_swap hint
  change (∫ x, ∫ v, f (x - t • v, v) ∂volume ∂torusMeasure d) = 0
  rw [hswap]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun v => ?_)
  have hper : ∀ (k : Fin d → ℤ) (x : Space d), f (x - t • v + (fun i => (k i : ℝ)), v) = f (x - t • v, v) := by
    intro k x; exact hf.2.1 k (x - t • v) v
  have htr := periodic_torusMeasure_integral (fun x => f (x - t • v, v)) (by fun_prop)
    (fun k x => by
      have : x + (fun i => (k i : ℝ)) - t • v = (x - t • v) + (fun i => (k i : ℝ)) := by
        ext i; simp; ring
      rw [this, hf.2.1]) (t • v)
  have hsimp : (fun x : Space d => f ((x + t • v) - t • v, v)) = (fun x => f (x, v)) := by
    ext x; simp
  rw [hsimp] at htr
  change (∫ x, f (x - t • v, v) ∂torusMeasure d) = 0
  rw [← htr]
  exact hf.2.2.2 v

/-- Duality pairing between `density f` and a finite-mode Schwartz test `G`. -/
theorem duality_pairing {d : ℕ} {f : Space d × Space d → ℂ} (hf : IsTest f)
    (s : Finset (Fin d → ℤ)) (g : (Fin d → ℤ) → 𝓢(ℝ, ℂ)) :
    (∫ z : ℝ × Space d, density f z * (∑ k ∈ s, g k z.1 * character k z.2)
        ∂((volume : Measure ℝ).prod (torusMeasure d))) =
      ∫ v : Space d, ∫ x : Space d,
        f (x, v) * (∑ k ∈ s, 𝓕 (g k) (-projection k v) * character k x) ∂torusMeasure d := by
  obtain ⟨K, M, hK, hM, hsupp, hbd⟩ := isTest_bounded hf
  haveI : IsProbabilityMeasure (torusMeasure d) := ⟨torusMeasure_univ d⟩
  let G : ℝ × Space d → ℂ := fun z => ∑ k ∈ s, g k z.1 * character k z.2
  have hG_bound (t : ℝ) (x : Space d) : ‖G (t, x)‖ ≤ ∑ k ∈ s, ‖g k t‖ := by
    calc ‖∑ k ∈ s, g k t * character k x‖
        ≤ ∑ k ∈ s, ‖g k t * character k x‖ := norm_sum_le _ _
      _ = ∑ k ∈ s, ‖g k t‖ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, norm_character, mul_one]
  have hG_int_t : Integrable (fun t : ℝ => ∑ k ∈ s, ‖g k t‖) :=
    integrable_finset_sum s fun k _ => (g k).integrable.norm
  have hprod_int : Integrable (Function.uncurry fun (z : ℝ × Space d) (v : Space d) =>
      f (z.2 - z.1 • v, v) * G z) (((volume : Measure ℝ).prod (torusMeasure d)).prod volume) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry fun (z : ℝ × Space d) (v : Space d) =>
        f (z.2 - z.1 • v, v) * G z) (((volume : Measure ℝ).prod (torusMeasure d)).prod volume) := by
      refine Continuous.aestronglyMeasurable ?_
      have hf1 : Continuous (fun p : (ℝ × Space d) × Space d => f (p.1.2 - p.1.1 • p.2, p.2)) :=
        hf.1.comp ((continuous_snd.comp continuous_fst |>.sub
          ((continuous_fst.comp continuous_fst).smul continuous_snd)).prodMk continuous_snd)
      have hG1 : Continuous (fun p : (ℝ × Space d) × Space d => G p.1) := by
        refine continuous_finset_sum s fun k _ => ?_
        have hg : Continuous (fun p : (ℝ × Space d) × Space d => g k p.1.1) :=
          (g k).continuous.comp (continuous_fst.comp continuous_fst)
        have hc : Continuous (fun p : (ℝ × Space d) × Space d => character k p.1.2) := by
          unfold character projection; fun_prop
        exact hg.mul hc
      exact hf1.mul hG1
    have hG_prod_int : Integrable (fun z : ℝ × Space d => ∑ k ∈ s, ‖g k z.1‖)
        ((volume : Measure ℝ).prod (torusMeasure d)) := by
      simpa using hG_int_t.mul_prod (integrable_const (1 : ℝ) : Integrable (fun _ : Space d => (1 : ℝ)) (torusMeasure d))
    have hK_int : Integrable (K.indicator (fun _ : Space d => M)) volume :=
      (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne)
    refine (hG_prod_int.mul_prod hK_int).mono hmeas (Filter.Eventually.of_forall fun ⟨⟨t, x⟩, v⟩ => ?_)
    have hsum_nn : 0 ≤ ∑ k ∈ s, ‖g k t‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hK_nn : 0 ≤ K.indicator (fun _ : Space d => M) v := by
      by_cases hv : v ∈ K
      · simp [Set.indicator_of_mem hv, hM]
      · simp [Set.indicator_of_notMem hv]
    rw [Real.norm_of_nonneg (mul_nonneg hsum_nn hK_nn)]
    change ‖f (x - t • v, v) * G (t, x)‖ ≤ (∑ k ∈ s, ‖g k t‖) * K.indicator (fun _ => M) v
    rw [norm_mul]
    by_cases hv : v ∈ K
    · simp only [Set.indicator_of_mem hv]
      rw [mul_comm (∑ k ∈ s, ‖g k t‖) M]
      exact mul_le_mul (hbd _ _) (hG_bound t x) (norm_nonneg _) hM
    · simp [Set.indicator_of_notMem hv, hsupp _ _ hv]
  have h1 : (∫ z : ℝ × Space d, density f z * G z ∂((volume : Measure ℝ).prod (torusMeasure d))) =
      ∫ z : ℝ × Space d, (∫ v : Space d, f (z.2 - z.1 • v, v) * G z)
        ∂((volume : Measure ℝ).prod (torusMeasure d)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    exact (integral_mul_const _ _).symm
  rw [h1, integral_integral_swap hprod_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  have hv_int : Integrable (Function.uncurry fun (t : ℝ) (x : Space d) => f (x - t • v, v) * G (t, x))
      ((volume : Measure ℝ).prod (torusMeasure d)) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry fun (t : ℝ) (x : Space d) =>
        f (x - t • v, v) * G (t, x)) ((volume : Measure ℝ).prod (torusMeasure d)) := by
      refine Continuous.aestronglyMeasurable ?_
      have hf1 : Continuous (fun p : ℝ × Space d => f (p.2 - p.1 • v, v)) :=
        hf.1.comp ((continuous_snd.sub (continuous_fst.smul continuous_const)).prodMk continuous_const)
      have hG1 : Continuous G := by
        refine continuous_finset_sum s fun k _ => ?_
        have hg : Continuous (fun p : ℝ × Space d => g k p.1) := (g k).continuous.comp continuous_fst
        have hc : Continuous (fun p : ℝ × Space d => character k p.2) := by
          unfold character projection; fun_prop
        exact hg.mul hc
      exact hf1.mul hG1
    have hG_prod_int : Integrable (fun p : ℝ × Space d => (∑ k ∈ s, ‖g k p.1‖) * (1 : ℝ))
        ((volume : Measure ℝ).prod (torusMeasure d)) :=
      hG_int_t.mul_prod (integrable_const (1 : ℝ))
    refine ((hG_prod_int.const_mul M).mono hmeas (Filter.Eventually.of_forall fun ⟨t, x⟩ => ?_))
    have hsum_nn : 0 ≤ ∑ k ∈ s, ‖g k t‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg hM (by linarith)), mul_one]
    change ‖f (x - t • v, v) * G (t, x)‖ ≤ M * ∑ k ∈ s, ‖g k t‖
    rw [norm_mul]
    exact mul_le_mul (hbd _ _) (hG_bound t x) (norm_nonneg _) hM
  refine (integral_prod _ hv_int).trans ?_
  have hshift_t (t : ℝ) :
      (∫ x : Space d, f (x - t • v, v) * G (t, x) ∂torusMeasure d) =
        ∫ x : Space d, f (x, v) * G (t, x + t • v) ∂torusMeasure d := by
    have hper_fg : ∀ (k : Fin d → ℤ) (x : Space d),
        (fun y => f (y - t • v, v) * G (t, y)) (x + fun i => (k i : ℝ)) =
          (fun y => f (y - t • v, v) * G (t, y)) x := by
      intro k x
      have hx1 : x + (fun i => (k i : ℝ)) - t • v = (x - t • v) + (fun i => (k i : ℝ)) := by
        ext i; simp; ring
      have hx2 : G (t, x + fun i => (k i : ℝ)) = G (t, x) := by
        dsimp [G]
        refine Finset.sum_congr rfl fun m _ => ?_
        congr 1
        unfold character projection
        have : ∑ j, (m j : ℝ) * (x j + (k j : ℝ)) =
            (∑ j, (m j : ℝ) * x j) + ((∑ j, m j * k j : ℤ) : ℝ) := by
          push_cast; simp [mul_add, Finset.sum_add_distrib]
        simp only [Pi.add_apply]
        rw [this, Complex.ofReal_add, mul_add, Complex.exp_add]
        have hexp : Complex.exp ((2 * Real.pi : ℝ) * Complex.I * ((∑ j, m j * k j : ℤ) : ℂ)) = 1 := by
          rw [← Complex.exp_int_mul_two_pi_mul_I (∑ j, m j * k j)]
          congr 1; push_cast; ring
        rw [show ((2 * Real.pi : ℝ) * Complex.I * ((∑ j, m j * k j : ℤ) : ℝ) : ℂ) =
            (2 * Real.pi : ℝ) * Complex.I * ((∑ j, m j * k j : ℤ) : ℂ) by norm_cast, hexp, mul_one]
      change f (x + (fun i => (k i : ℝ)) - t • v, v) * G (t, x + fun i => (k i : ℝ)) = f (x - t • v, v) * G (t, x)
      rw [hx1, hf.2.1, hx2]
    have hc_fg : Continuous (fun y : Space d => f (y - t • v, v) * G (t, y)) := by
      refine (hf.1.comp ((continuous_id.sub continuous_const).prodMk continuous_const)).mul ?_
      refine continuous_finset_sum s fun k _ => ?_
      change Continuous (fun y : Space d => g k t * character k y)
      have hc : Continuous (fun y : Space d => character k y) := by unfold character projection; fun_prop
      exact continuous_const.mul hc
    have htr := periodic_torusMeasure_integral _ hc_fg hper_fg (t • v)
    refine htr.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
    change f (x + t • v - t • v, v) * G (t, x + t • v) = f (x, v) * G (t, x + t • v)
    rw [add_sub_cancel_right]
  refine (integral_congr_ae (Filter.Eventually.of_forall hshift_t)).trans ?_
  have hv_int2 : Integrable (Function.uncurry fun (t : ℝ) (x : Space d) =>
      f (x, v) * G (t, x + t • v)) ((volume : Measure ℝ).prod (torusMeasure d)) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry fun (t : ℝ) (x : Space d) =>
        f (x, v) * G (t, x + t • v)) ((volume : Measure ℝ).prod (torusMeasure d)) := by
      refine Continuous.aestronglyMeasurable ?_
      have hf1 : Continuous (fun p : ℝ × Space d => f (p.2, v)) := hf.1.comp (continuous_snd.prodMk continuous_const)
      have hG1 : Continuous (fun p : ℝ × Space d => G (p.1, p.2 + p.1 • v)) := by
        refine continuous_finset_sum s fun k _ => ?_
        have hg : Continuous (fun p : ℝ × Space d => g k p.1) := (g k).continuous.comp continuous_fst
        have hc : Continuous (fun p : ℝ × Space d => character k (p.2 + p.1 • v)) := by
          unfold character projection; fun_prop
        exact hg.mul hc
      exact hf1.mul hG1
    have hG_prod_int : Integrable (fun p : ℝ × Space d => (∑ k ∈ s, ‖g k p.1‖) * (1 : ℝ))
        ((volume : Measure ℝ).prod (torusMeasure d)) :=
      hG_int_t.mul_prod (integrable_const (1 : ℝ))
    refine ((hG_prod_int.const_mul M).mono hmeas (Filter.Eventually.of_forall fun ⟨t, x⟩ => ?_))
    have hsum_nn : 0 ≤ ∑ k ∈ s, ‖g k t‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg hM (by linarith)), mul_one]
    change ‖f (x, v) * G (t, x + t • v)‖ ≤ M * ∑ k ∈ s, ‖g k t‖
    rw [norm_mul]
    exact mul_le_mul (hbd _ _) (hG_bound t (x + t • v)) (norm_nonneg _) hM
  refine (integral_integral_swap hv_int2).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change (∫ t : ℝ, f (x, v) * G (t, x + t • v)) =
    f (x, v) * ∑ k ∈ s, 𝓕 (g k) (-projection k v) * character k x
  rw [integral_const_mul]
  congr 1
  dsimp [G]
  have hterm_int (k : Fin d → ℤ) : Integrable (fun t : ℝ => g k t * character k (x + t • v)) := by
    refine (g k).integrable.norm.mono ?_ (Filter.Eventually.of_forall fun t => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      have hc : Continuous (fun t : ℝ => character k (x + t • v)) := by unfold character projection; fun_prop
      exact (g k).continuous.mul hc
    · rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_character, mul_one]
  rw [integral_finset_sum s (fun k _ => hterm_int k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [mul_comm (g k _) (character k _)]
  rw [ray_fourier_mode, mul_comm, SchwartzMap.fourier_coe]

theorem volume_singleton_space {d : ℕ} (hd : 1 ≤ d) (x₀ : Space d) :
    (volume : Measure (Space d)) {x₀} = 0 := by
  have heq : ({x₀} : Set (Space d)) = univ.pi (fun i => {x₀ i}) := by
    ext x
    simp [Set.mem_pi, funext_iff]
  rw [heq, volume_pi, Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hd⟩ : Fin d)) (by simp)

theorem holder_pairing_bound {d : ℕ} {p a : ℝ} (hd : 2 ≤ d) (hp : 2 < p)
    (ha : p / (p - 1) < a) (hap : a ≤ p)
    {f : Space d × Space d → ℂ} (hf : IsTest f)
    (s : Finset (Fin d → ℤ)) (g : (Fin d → ℤ) → 𝓢(ℝ, ℂ)) :
    let b : ℝ := (d : ℝ) * p / ((d : ℝ) + 1)
    let a' : ℝ := a / (a - 1)
    let b' : ℝ := b / (b - 1)
    let γ : ℝ := (d : ℝ) * (1 - 1 / a) - 1 / p
    ENNReal.ofReal ‖∫ z : ℝ × Space d, density f z * (∑ k ∈ s, g k z.1 * character k z.2)
        ∂((volume : Measure ℝ).prod (torusMeasure d))‖ ≤
      weightedNorm a b γ f *
        positiveLp a' (fun v : Space d =>
          let r := Real.sqrt (∑ i, v i ^ 2)
          positiveLp b' (fun x => ENNReal.ofReal (r ^ (-γ) *
            ‖∑ k ∈ s, 𝓕 (g k) (-projection k v) * character k x‖)) (torusMeasure d)) volume := by
  intro b a' b' γ
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hp1 : 1 < p := by linarith
  have hq1 : 1 < p / (p - 1) := by rw [one_lt_div (by linarith)]; linarith
  have ha1 : 1 < a := hq1.trans ha
  have hb1 : 1 < b := by
    dsimp [b]
    rw [one_lt_div (by positivity)]
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have haa' : a.HolderConjugate a' := (Real.holderConjugate_iff_eq_conjExponent ha1).2 rfl
  have hbb' : b.HolderConjugate b' := (Real.holderConjugate_iff_eq_conjExponent hb1).2 rfl
  rw [duality_pairing hf s g]
  let H : Space d × Space d → ℂ := fun p =>
    ∑ k ∈ s, 𝓕 (g k) (-projection k p.2) * character k p.1
  have hH_cont : Continuous H := by
    dsimp [H]
    refine continuous_finset_sum s fun k _ => ?_
    have h1 : Continuous (fun p : Space d × Space d => 𝓕 (g k) (-projection k p.2)) :=
      (𝓕 (g k)).continuous.comp (Continuous.neg (by unfold projection; fun_prop))
    have h2 : Continuous (fun p : Space d × Space d => character k p.1) := by
      unfold character projection; fun_prop
    exact h1.mul h2
  have h_ae : ({0}ᶜ : Set (Space d)) ∈ ae (volume : Measure (Space d)) := by
    rw [mem_ae_iff, compl_compl]
    exact volume_singleton_space (by omega) 0
  calc ENNReal.ofReal ‖∫ v : Space d, ∫ x : Space d, f (x, v) * H (x, v) ∂torusMeasure d‖
      = ‖∫ v : Space d, ∫ x : Space d, f (x, v) * H (x, v) ∂torusMeasure d‖ₑ := by
          rw [ofReal_norm_eq_enorm]
    _ ≤ ∫⁻ v : Space d, ‖∫ x : Space d, f (x, v) * H (x, v) ∂torusMeasure d‖ₑ :=
          enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ v : Space d, ∫⁻ x : Space d, ENNReal.ofReal (‖f (x, v)‖ * ‖H (x, v)‖) ∂torusMeasure d := by
          refine lintegral_mono fun v => ?_
          refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
          refine lintegral_congr fun x => ?_
          rw [← ofReal_norm_eq_enorm, norm_mul]
    _ = ∫⁻ v : Space d, ∫⁻ x : Space d,
          ENNReal.ofReal (Real.sqrt (∑ i, v i ^ 2) ^ γ * ‖f (x, v)‖) *
          ENNReal.ofReal (Real.sqrt (∑ i, v i ^ 2) ^ (-γ) * ‖H (x, v)‖) ∂torusMeasure d := by
          refine lintegral_congr_ae ?_
          filter_upwards [h_ae] with v hv
          have hv0 : v ≠ 0 := hv
          have hrpos : 0 < Real.sqrt (∑ i, v i ^ 2) := by
            rw [Real.sqrt_pos]
            by_contra hle
            push_neg at hle
            have hsum0 : ∑ i, v i ^ 2 = 0 := le_antisymm hle (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at hsum0
            apply hv0
            ext i
            exact sq_eq_zero_iff.mp (hsum0 i (Finset.mem_univ i))
          refine lintegral_congr fun x => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hcancel : Real.sqrt (∑ i, v i ^ 2) ^ γ * Real.sqrt (∑ i, v i ^ 2) ^ (-γ) = 1 := by
            rw [← Real.rpow_add hrpos, add_neg_cancel, Real.rpow_zero]
          calc ‖f (x, v)‖ * ‖H (x, v)‖
              = (Real.sqrt (∑ i, v i ^ 2) ^ γ * Real.sqrt (∑ i, v i ^ 2) ^ (-γ)) *
                  (‖f (x, v)‖ * ‖H (x, v)‖) := by rw [hcancel, one_mul]
            _ = (Real.sqrt (∑ i, v i ^ 2) ^ γ * ‖f (x, v)‖) *
                  (Real.sqrt (∑ i, v i ^ 2) ^ (-γ) * ‖H (x, v)‖) := by ring
    _ ≤ ∫⁻ v : Space d,
          positiveLp b (fun x => ENNReal.ofReal (Real.sqrt (∑ i, v i ^ 2) ^ γ * ‖f (x, v)‖)) (torusMeasure d) *
          positiveLp b' (fun x => ENNReal.ofReal (Real.sqrt (∑ i, v i ^ 2) ^ (-γ) * ‖H (x, v)‖)) (torusMeasure d) := by
          refine lintegral_mono fun v => ?_
          have hm1 : AEMeasurable (fun x : Space d =>
              ENNReal.ofReal (Real.sqrt (∑ i, v i ^ 2) ^ γ * ‖f (x, v)‖)) (torusMeasure d) := by
            refine Measurable.aemeasurable ?_
            exact ENNReal.continuous_ofReal.measurable.comp
              ((measurable_const.mul (hf.1.comp (continuous_id.prodMk continuous_const)).norm.measurable))
          have hm2 : AEMeasurable (fun x : Space d =>
              ENNReal.ofReal (Real.sqrt (∑ i, v i ^ 2) ^ (-γ) * ‖H (x, v)‖)) (torusMeasure d) := by
            refine Measurable.aemeasurable ?_
            exact ENNReal.continuous_ofReal.measurable.comp
              ((measurable_const.mul (hH_cont.comp (continuous_id.prodMk continuous_const)).norm.measurable))
          exact ENNReal.lintegral_mul_le_Lp_mul_Lq (torusMeasure d) hbb' hm1 hm2
    _ ≤ weightedNorm a b γ f *
          positiveLp a' (fun v : Space d =>
            let r := Real.sqrt (∑ i, v i ^ 2)
            positiveLp b' (fun x => ENNReal.ofReal (r ^ (-γ) * ‖H (x, v)‖)) (torusMeasure d)) volume := by
          haveI : IsProbabilityMeasure (torusMeasure d) := ⟨torusMeasure_univ d⟩
          have hmeas1 : Measurable (fun v : Space d =>
              positiveLp b (fun x => ENNReal.ofReal (Real.sqrt (∑ i, v i ^ 2) ^ γ * ‖f (x, v)‖))
                (torusMeasure d)) := by
            unfold positiveLp
            refine Measurable.pow_const ?_ _
            have hmp : Measurable (fun p : Space d × Space d =>
                ENNReal.ofReal (Real.sqrt (∑ i, p.1 i ^ 2) ^ γ * ‖f (p.2, p.1)‖) ^ b) := by
              refine Measurable.pow_const ?_ _
              refine ENNReal.continuous_ofReal.measurable.comp ?_
              have hr : Measurable (fun p : Space d × Space d => Real.sqrt (∑ i, p.1 i ^ 2) ^ γ) :=
                (Continuous.measurable (by fun_prop)).pow_const γ
              have hf' : Measurable (fun p : Space d × Space d => ‖f (p.2, p.1)‖) :=
                Continuous.measurable (hf.1.norm.comp (continuous_snd.prodMk continuous_fst))
              exact hr.mul hf'
            exact hmp.lintegral_prod_right'
          have hmeas2 : Measurable (fun v : Space d =>
              positiveLp b' (fun x => ENNReal.ofReal (Real.sqrt (∑ i, v i ^ 2) ^ (-γ) * ‖H (x, v)‖))
                (torusMeasure d)) := by
            unfold positiveLp
            refine Measurable.pow_const ?_ _
            have hmp : Measurable (fun p : Space d × Space d =>
                ENNReal.ofReal (Real.sqrt (∑ i, p.1 i ^ 2) ^ (-γ) * ‖H (p.2, p.1)‖) ^ b') := by
              refine Measurable.pow_const ?_ _
              refine ENNReal.continuous_ofReal.measurable.comp ?_
              have hr : Measurable (fun p : Space d × Space d => Real.sqrt (∑ i, p.1 i ^ 2) ^ (-γ)) :=
                (Continuous.measurable (by fun_prop)).pow_const (-γ)
              have hH' : Measurable (fun p : Space d × Space d => ‖H (p.2, p.1)‖) :=
                Continuous.measurable (hH_cont.norm.comp (continuous_snd.prodMk continuous_fst))
              exact hr.mul hH'
            exact hmp.lintegral_prod_right'
          exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume haa' hmeas1.aemeasurable hmeas2.aemeasurable

theorem integral_character_eq_zero {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) :
    (∫ x : Space d, character k x ∂torusMeasure d) = 0 := by
  simp_rw [character_eq_mFourier]
  rw [torusMeasure_integral_eq]
  have horth : inner ℂ (UnitAddTorus.mFourierLp 2 (0 : Fin d → ℤ)) (UnitAddTorus.mFourierLp 2 k) = (0 : ℂ) :=
    (UnitAddTorus.orthonormal_mFourier (d := Fin d)).2 hk.symm
  rw [MeasureTheory.L2.inner_def] at horth
  have h0 : (UnitAddTorus.mFourierLp (d := Fin d) 2 0 : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
      fun _ => (1 : ℂ) := by
    filter_upwards [UnitAddTorus.coeFn_mFourierLp 2 0] with y hy
    rw [hy, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply]
  have hk_ae : (UnitAddTorus.mFourierLp (d := Fin d) 2 k : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
      UnitAddTorus.mFourier k :=
    UnitAddTorus.coeFn_mFourierLp 2 k
  have hint : (∫ y : UnitAddTorus (Fin d),
      inner ℂ (UnitAddTorus.mFourierLp 2 0 y) (UnitAddTorus.mFourierLp 2 k y)) =
      ∫ y : UnitAddTorus (Fin d), UnitAddTorus.mFourier k y := by
    refine integral_congr_ae ?_
    filter_upwards [h0, hk_ae] with y hy0 hyk
    rw [hy0, hyk]
    simp [RCLike.inner_apply]
  rw [← hint]
  exact horth

theorem proj_zero_mean_norm_le {d : ℕ} {q : ℝ} (hq : 1 ≤ q)
    (s : Finset (Fin d → ℤ)) (g : (Fin d → ℤ) → 𝓢(ℝ, ℂ)) :
    positiveLp q (fun z : ℝ × Space d =>
        ENNReal.ofReal ‖∑ k ∈ s.erase 0, g k z.1 * character k z.2‖)
        ((volume : Measure ℝ).prod (torusMeasure d)) ≤
      2 * positiveLp q (fun z : ℝ × Space d =>
        ENNReal.ofReal ‖∑ k ∈ s, g k z.1 * character k z.2‖)
        ((volume : Measure ℝ).prod (torusMeasure d)) := by
  haveI : IsProbabilityMeasure (torusMeasure d) := ⟨torusMeasure_univ d⟩
  let G_raw : ℝ × Space d → ℂ := fun z => ∑ k ∈ s, g k z.1 * character k z.2
  let G : ℝ × Space d → ℂ := fun z => ∑ k ∈ s.erase 0, g k z.1 * character k z.2
  let G0 : ℝ → ℂ := fun t => ∫ y : Space d, G_raw (t, y) ∂torusMeasure d
  have hG0_eq (t : ℝ) : G0 t = if (0 : Fin d → ℤ) ∈ s then g 0 t else 0 := by
    dsimp [G0, G_raw]
    have hint (k : Fin d → ℤ) : Integrable (fun y : Space d => g k t * character k y) (torusMeasure d) := by
      refine Integrable.of_bound ?_ ‖g k t‖ (Filter.Eventually.of_forall fun y => ?_)
      · refine Continuous.aestronglyMeasurable ?_
        exact continuous_const.mul (by unfold character projection; fun_prop)
      · rw [norm_mul, norm_character, mul_one]
    rw [integral_finset_sum s (fun k _ => hint k)]
    by_cases h0 : (0 : Fin d → ℤ) ∈ s
    · rw [if_pos h0, ← Finset.add_sum_erase s _ h0]
      have hchar0 : (fun y : Space d => g 0 t * character 0 y) = fun _ => g 0 t := by
        ext y; simp [character, projection]
      rw [hchar0, integral_const, Measure.real_def, torusMeasure_univ, ENNReal.toReal_one, one_smul]
      have hrest : ∑ k ∈ s.erase 0, ∫ y : Space d, g k t * character k y ∂torusMeasure d = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [integral_const_mul, integral_character_eq_zero (Finset.ne_of_mem_erase hk), mul_zero]
      rw [hrest, add_zero]
    · rw [if_neg h0]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk0 : k ≠ 0 := fun heq => h0 (heq ▸ hk)
      rw [integral_const_mul, integral_character_eq_zero hk0, mul_zero]
  have hG_sub (z : ℝ × Space d) : G z = G_raw z - G0 z.1 := by
    rw [hG0_eq]
    dsimp [G, G_raw]
    by_cases h0 : (0 : Fin d → ℤ) ∈ s
    · rw [if_pos h0, ← Finset.add_sum_erase s _ h0]
      have hchar0 : character 0 z.2 = 1 := by simp [character, projection]
      rw [hchar0, mul_one]
      ring
    · rw [if_neg h0, Finset.erase_eq_of_notMem h0, sub_zero]
  have hpoint (z : ℝ × Space d) :
      ENNReal.ofReal ‖G z‖ ≤ ENNReal.ofReal ‖G_raw z‖ + ENNReal.ofReal ‖G0 z.1‖ := by
    rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by rw [hG_sub]; exact norm_sub_le _ _)
  have hG_meas : AEMeasurable (fun z : ℝ × Space d => ENNReal.ofReal ‖G z‖)
      ((volume : Measure ℝ).prod (torusMeasure d)) := by
    refine Measurable.aemeasurable (ENNReal.continuous_ofReal.measurable.comp ?_)
    refine Continuous.measurable (Continuous.norm ?_)
    refine continuous_finset_sum _ fun k _ => ?_
    exact ((g k).continuous.comp continuous_fst).mul (by unfold character projection; fun_prop)
  have hGraw_meas : AEMeasurable (fun z : ℝ × Space d => ENNReal.ofReal ‖G_raw z‖)
      ((volume : Measure ℝ).prod (torusMeasure d)) := by
    refine Measurable.aemeasurable (ENNReal.continuous_ofReal.measurable.comp ?_)
    refine Continuous.measurable (Continuous.norm ?_)
    refine continuous_finset_sum _ fun k _ => ?_
    exact ((g k).continuous.comp continuous_fst).mul (by unfold character projection; fun_prop)
  have hG0_meas : AEMeasurable (fun z : ℝ × Space d => ENNReal.ofReal ‖G0 z.1‖)
      ((volume : Measure ℝ).prod (torusMeasure d)) := by
    refine Measurable.aemeasurable (ENNReal.continuous_ofReal.measurable.comp ?_)
    refine Continuous.measurable (Continuous.norm ?_)
    simp_rw [hG0_eq]
    split_ifs
    · exact (g 0).continuous.comp continuous_fst
    · exact continuous_const
  have hq0 : 0 < q := by linarith
  have hmink := ENNReal.lintegral_Lp_add_le hGraw_meas hG0_meas hq
  have hle1 : positiveLp q (fun z => ENNReal.ofReal ‖G z‖) ((volume : Measure ℝ).prod (torusMeasure d)) ≤
      positiveLp q (fun z => ENNReal.ofReal ‖G_raw z‖ + ENNReal.ofReal ‖G0 z.1‖)
        ((volume : Measure ℝ).prod (torusMeasure d)) := by
    unfold positiveLp
    exact ENNReal.rpow_le_rpow (lintegral_mono fun z => ENNReal.rpow_le_rpow (hpoint z) hq0.le) (by positivity)
  have hG0_norm : positiveLp q (fun z : ℝ × Space d => ENNReal.ofReal ‖G0 z.1‖)
      ((volume : Measure ℝ).prod (torusMeasure d)) ≤
      positiveLp q (fun z : ℝ × Space d => ENNReal.ofReal ‖G_raw z‖)
        ((volume : Measure ℝ).prod (torusMeasure d)) := by
    unfold positiveLp
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    rw [lintegral_prod _ (by exact (hG0_meas.pow_const q))]
    have hconst (t : ℝ) : (∫⁻ _ : Space d, ENNReal.ofReal ‖G0 t‖ ^ q ∂torusMeasure d) =
        ENNReal.ofReal ‖G0 t‖ ^ q := by
      rw [lintegral_const, torusMeasure_univ, mul_one]
    simp_rw [hconst]
    rw [lintegral_prod _ (by exact (hGraw_meas.pow_const q))]
    refine lintegral_mono fun t => ?_
    have hj : ENNReal.ofReal ‖G0 t‖ ≤ ∫⁻ y : Space d, ENNReal.ofReal ‖G_raw (t, y)‖ ∂torusMeasure d := by
      rw [ofReal_norm_eq_enorm]
      exact (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun y => (ofReal_norm_eq_enorm _).symm))
    have hle_j : ENNReal.ofReal ‖G0 t‖ ^ q ≤
        (∫⁻ y : Space d, ENNReal.ofReal ‖G_raw (t, y)‖ ∂torusMeasure d) ^ q :=
      ENNReal.rpow_le_rpow hj hq0.le
    refine hle_j.trans ?_
    by_cases hq1 : q = 1
    · subst hq1; simp
    · have hq_gt : 1 < q := lt_of_le_of_ne hq (Ne.symm hq1)
      let q' := q / (q - 1)
      have hqq' : q.HolderConjugate q' := (Real.holderConjugate_iff_eq_conjExponent hq_gt).2 rfl
      have hmeas_y : AEMeasurable (fun y : Space d => ENNReal.ofReal ‖G_raw (t, y)‖) (torusMeasure d) := by
        refine Measurable.aemeasurable (ENNReal.continuous_ofReal.measurable.comp ?_)
        refine Continuous.measurable (Continuous.norm ?_)
        refine continuous_finset_sum _ fun k _ => ?_
        change Continuous (fun y : Space d => g k t * character k y)
        have hc : Continuous (fun y : Space d => character k y) := by unfold character projection; fun_prop
        exact continuous_const.mul hc
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (torusMeasure d) hqq'
        hmeas_y (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
      simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, torusMeasure_univ] at hhold
      have hpow := ENNReal.rpow_le_rpow hhold hq0.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at hpow
      exact hpow
  calc positiveLp q (fun z => ENNReal.ofReal ‖G z‖) ((volume : Measure ℝ).prod (torusMeasure d))
      ≤ positiveLp q (fun z => ENNReal.ofReal ‖G_raw z‖ + ENNReal.ofReal ‖G0 z.1‖)
          ((volume : Measure ℝ).prod (torusMeasure d)) := hle1
    _ ≤ positiveLp q (fun z => ENNReal.ofReal ‖G_raw z‖) ((volume : Measure ℝ).prod (torusMeasure d)) +
          positiveLp q (fun z => ENNReal.ofReal ‖G0 z.1‖) ((volume : Measure ℝ).prod (torusMeasure d)) := hmink
    _ ≤ positiveLp q (fun z => ENNReal.ofReal ‖G_raw z‖) ((volume : Measure ℝ).prod (torusMeasure d)) +
          positiveLp q (fun z => ENNReal.ofReal ‖G_raw z‖) ((volume : Measure ℝ).prod (torusMeasure d)) :=
          add_le_add le_rfl hG0_norm
    _ = 2 * positiveLp q (fun z => ENNReal.ofReal ‖G_raw z‖) ((volume : Measure ℝ).prod (torusMeasure d)) :=
          (two_mul _).symm

/-- H1: Duality pairing and finite-mode Schwartz approximation for `density f`. -/
theorem H1_duality_approx :
    ∀ (d : ℕ) (p a : ℝ), 2 ≤ d → 2 < p → p / (p - 1) < a → a ≤ p →
      let q : ℝ := p / (p - 1)
      let a' : ℝ := a / (a - 1)
      let b : ℝ := (d : ℝ) * p / ((d : ℝ) + 1)
      let b' : ℝ := b / (b - 1)
      let γ : ℝ := (d : ℝ) * (1 - 1 / a) - 1 / p
      ∀ (f : Space d × Space d → ℂ), IsTest f →
        ∀ (N : ℕ) (ε : ℝ), 0 < ε →
          let LN := positiveLp p (fun z => ENNReal.ofReal ‖density f z‖)
            (((volume : Measure ℝ).restrict (Icc (-(N : ℝ)) (N : ℝ))).prod (torusMeasure d))
          ∃ (s : Finset (Fin d → ℤ)) (g : (Fin d → ℤ) → 𝓢(ℝ, ℂ)),
            (0 : Fin d → ℤ) ∉ s ∧
            positiveLp q (fun z : ℝ × Space d =>
              ENNReal.ofReal ‖∑ k ∈ s, g k z.1 * character k z.2‖)
              ((volume : Measure ℝ).prod (torusMeasure d)) ≤ 2 * LN ^ (p - 1) ∧
            LN ^ p ≤ ENNReal.ofReal ε +
              weightedNorm a b γ f *
              positiveLp a' (fun v : Space d =>
                let r := Real.sqrt (∑ i, v i ^ 2)
                positiveLp b' (fun x => ENNReal.ofReal (r ^ (-γ) *
                  ‖∑ k ∈ s, 𝓕 (g k) (-projection k v) * character k x‖)) (torusMeasure d)) volume := by
  intro d p a hd hp ha hap q a' b b' γ f hf N ε hε LN
  haveI : IsProbabilityMeasure (torusMeasure d) := ⟨torusMeasure_univ d⟩
  have hp0 : 0 < p := by linarith
  have hq1 : 1 < q := by dsimp [q]; rw [one_lt_div (by linarith)]; linarith
  have hq0 : 0 < q := by linarith
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent (by linarith)).2 rfl
  by_cases hLN0 : LN = 0
  · refine ⟨∅, 0, Finset.notMem_empty _, ?_, ?_⟩
    · simp [positiveLp, hq0]
    · have hLNp : LN ^ p = 0 := by rw [hLN0, ENNReal.zero_rpow_of_pos hp0]
      rw [hLNp]
      exact zero_le
  have hN0 : N ≠ 0 := by
    intro h0
    apply hLN0
    subst h0
    dsimp [LN, positiveLp]
    have hvol0 : (volume : Measure ℝ) (Icc (-(0 : ℝ)) 0) = 0 := by simp
    have hmeas0 : (((volume : Measure ℝ).restrict (Icc (-(0 : ℝ)) 0)).prod (torusMeasure d)) univ = 0 := by
      rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, hvol0, zero_mul]
    have : ∫⁻ z, ENNReal.ofReal ‖density f z‖ ^ p ∂(((volume : Measure ℝ).restrict (Icc (-(0 : ℝ)) 0)).prod (torusMeasure d)) = 0 := by
      rw [← Measure.restrict_univ (μ := (((volume : Measure ℝ).restrict (Icc (-(0 : ℝ)) 0)).prod (torusMeasure d)))]
      exact setLIntegral_measure_zero _ _ hmeas0
    simp only [Nat.cast_zero]
    rw [this, ENNReal.zero_rpow_of_pos (by positivity)]
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  obtain ⟨B, hB0, hB⟩ := density_bounded hf
  have hLN_top : LN < ⊤ := by
    dsimp [LN, positiveLp]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have hle : ∫⁻ z, ENNReal.ofReal ‖density f z‖ ^ p
          ∂(((volume : Measure ℝ).restrict (Icc (-(N : ℝ)) (N : ℝ))).prod (torusMeasure d)) ≤
        ENNReal.ofReal (B ^ p) * (((volume : Measure ℝ).restrict (Icc (-(N : ℝ)) (N : ℝ))).prod (torusMeasure d)) univ := by
      calc _ ≤ ∫⁻ _z, ENNReal.ofReal (B ^ p)
              ∂(((volume : Measure ℝ).restrict (Icc (-(N : ℝ)) (N : ℝ))).prod (torusMeasure d)) := by
            refine lintegral_mono fun z => ?_
            rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
            exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (hB z) hp0.le)
        _ = _ := lintegral_const _
    refine (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)).ne
    rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by rw [torusMeasure_univ]; exact ENNReal.one_lt_top)
  let L : ℝ := LN.toReal
  have hL_pos : 0 < L := ENNReal.toReal_pos hLN0 hLN_top.ne
  have hLN_eq : LN = ENNReal.ofReal L := (ENNReal.ofReal_toReal hLN_top.ne).symm
  -- Choose δ for the cutoff χ, η for scaling, and η' for uniform Schwartz approx
  let δ : ℝ := min ((N : ℝ) / 2) (ε / (8 * (B ^ p + 1)))
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  let η : ℝ := min (1 / 2) (ε / (4 * (L ^ p + 1)))
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let M_len : ℝ := 2 * ((N : ℝ) + 2)
  have hM_len0 : 0 < M_len := by positivity
  let η' : ℝ := min (ε / (4 * (B * M_len + 1))) ((η * L ^ (p - 1)) / (2 * (M_len ^ (1 / q) + 1)))
  have hη'0 : 0 < η' := by
    have hp1_pos : 0 < L ^ (p - 1) := Real.rpow_pos_of_pos hL_pos _
    positivity
  let χ : ℝ → ℝ := fun t => max 0 (min 1 (((N : ℝ) - |t|) / δ))
  have hχ_cont : Continuous χ := by unfold χ; fun_prop
  have hχ_nonneg (t : ℝ) : 0 ≤ χ t := le_max_left _ _
  have hχ_le_one (t : ℝ) : χ t ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  have hχ_supp (t : ℝ) (ht : (N : ℝ) ≤ |t|) : χ t = 0 := by
    unfold χ
    rw [max_eq_left_iff]
    exact min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le)
  have hχ_one (t : ℝ) (ht : |t| ≤ (N : ℝ) - δ) : χ t = 1 := by
    unfold χ
    rw [max_eq_right]
    · exact min_eq_left (by rw [one_le_div hδ0]; linarith)
    · exact le_min (by norm_num) (div_nonneg (by linarith) hδ0.le)
  let u0 : ℝ × Space d → ℂ := fun z =>
    star (density f z) * ((‖density f z‖ ^ (p - 2) : ℝ) : ℂ)
  have hu0_cont : Continuous u0 := by
    dsimp [u0]
    have hdc := density_continuous hf
    have hc1 : Continuous (fun z => star (density f z)) := continuous_star.comp hdc
    have hc2 : Continuous (fun z => ((‖density f z‖ ^ (p - 2) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((hdc.norm).rpow_const fun z => Or.inr (by linarith))
    exact hc1.mul hc2
  let U : ℝ × Space d → ℂ := fun z => (((1 - η) * χ z.1 : ℝ) : ℂ) * u0 z
  have hU_cont : Continuous U :=
    (Complex.continuous_ofReal.comp ((continuous_const.mul (hχ_cont.comp continuous_fst)))).mul hu0_cont
  have hU_per : ∀ (k : Fin d → ℤ) (t : ℝ) (x : Space d), U (t, x + fun i => (k i : ℝ)) = U (t, x) := by
    intro k t x
    dsimp [U, u0]
    rw [density_periodic hf k t x]
  have hU_supp : ∀ t x, (N : ℝ) ≤ |t| → U (t, x) = 0 := by
    intro t x ht
    dsimp [U]
    rw [hχ_supp t ht, mul_zero, Complex.ofReal_zero, zero_mul]
  obtain ⟨s_raw, g, hg_supp, hg_approx⟩ :=
    exists_periodic_schwartz_approx U hU_cont hU_per N hU_supp hη'0
  let s := s_raw.erase 0
  refine ⟨s, g, Finset.notMem_erase 0 s_raw, ?_, ?_⟩
  · -- First bound: positiveLp q G ≤ 2 * LN ^ (p - 1)
    let G_raw : ℝ × Space d → ℂ := fun z => ∑ k ∈ s_raw, g k z.1 * character k z.2
    have hproj := proj_zero_mean_norm_le hq1.le s_raw g
    refine hproj.trans ?_
    gcongr
    have hU_norm : positiveLp q (fun z : ℝ × Space d => ENNReal.ofReal ‖U z‖)
        ((volume : Measure ℝ).prod (torusMeasure d)) ≤ ENNReal.ofReal ((1 - η) * L ^ (p - 1)) := by
      have hU_pt (z : ℝ × Space d) :
          ‖U z‖ ≤ (1 - η) * (if z.1 ∈ Icc (-(N : ℝ)) (N : ℝ) then ‖density f z‖ ^ (p - 1) else 0) := by
        have hst : ‖(starRingEnd ℂ) (density f z)‖ = ‖density f z‖ := norm_star (density f z)
        dsimp [U, u0]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, hst,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        have hpow : ‖density f z‖ * ‖density f z‖ ^ (p - 2) = ‖density f z‖ ^ (p - 1) := by
          by_cases hz : ‖density f z‖ = 0
          · rw [hz, zero_mul, Real.zero_rpow (by linarith)]
          · have hpos : 0 < ‖density f z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
            calc ‖density f z‖ * ‖density f z‖ ^ (p - 2)
                = ‖density f z‖ ^ (1 : ℝ) * ‖density f z‖ ^ (p - 2) := by rw [Real.rpow_one]
              _ = ‖density f z‖ ^ (1 + (p - 2)) := (Real.rpow_add hpos _ _).symm
              _ = ‖density f z‖ ^ (p - 1) := by ring_nf
        rw [hpow, abs_of_nonneg (mul_nonneg (by linarith) (hχ_nonneg z.1))]
        by_cases hzI : z.1 ∈ Icc (-(N : ℝ)) (N : ℝ)
        · rw [if_pos hzI]
          exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by linarith) (hχ_le_one z.1))
            (Real.rpow_nonneg (norm_nonneg _) _)
        · have hnot : (N : ℝ) ≤ |z.1| := by
            simp only [mem_Icc, not_and, not_le] at hzI
            rcases le_or_gt 0 z.1 with h0 | h0
            · rw [abs_of_nonneg h0]; exact (hzI (by linarith)).le
            · rw [abs_of_neg h0]; by_contra hlt; exact (not_lt_of_ge (hzI (by linarith)).le) (by linarith)
          rw [if_neg hzI, hχ_supp z.1 hnot, mul_zero, zero_mul]
      have hq_exp : (p - 1) * q = p := by
        dsimp [q]
        have : p - 1 ≠ 0 := by linarith
        field_simp
      have hpow_pt (z : ℝ × Space d) :
          ENNReal.ofReal ‖U z‖ ^ q ≤
            ENNReal.ofReal ((1 - η) ^ q) *
            (Icc (-(N : ℝ)) (N : ℝ)).indicator (fun _ => ENNReal.ofReal ‖density f z‖ ^ p) z.1 := by
        have h1 : ENNReal.ofReal ‖U z‖ ^ q = ENNReal.ofReal (‖U z‖ ^ q) :=
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le
        rw [h1]
        by_cases hzI : z.1 ∈ Icc (-(N : ℝ)) (N : ℝ)
        · rw [Set.indicator_of_mem hzI]
          have hle : ‖U z‖ ^ q ≤ ((1 - η) * ‖density f z‖ ^ (p - 1)) ^ q :=
            Real.rpow_le_rpow (norm_nonneg _) (by simpa [hzI] using hU_pt z) hq0.le
          rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg (norm_nonneg _) _),
            ← Real.rpow_mul (norm_nonneg _), hq_exp] at hle
          refine (ENNReal.ofReal_le_ofReal hle).trans_eq ?_
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _),
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
        · rw [Set.indicator_of_notMem hzI, mul_zero]
          have h0 : ‖U z‖ = 0 := le_antisymm (by simpa [hzI] using hU_pt z) (norm_nonneg _)
          rw [h0, Real.zero_rpow hq0.ne', ENNReal.ofReal_zero]
      unfold positiveLp
      have hlint : ∫⁻ z : ℝ × Space d, ENNReal.ofReal ‖U z‖ ^ q ∂((volume : Measure ℝ).prod (torusMeasure d)) ≤
          ENNReal.ofReal ((1 - η) ^ q) * LN ^ p := by
        calc _ ≤ ∫⁻ z : ℝ × Space d, ENNReal.ofReal ((1 - η) ^ q) *
                  (Icc (-(N : ℝ)) (N : ℝ)).indicator (fun _ => ENNReal.ofReal ‖density f z‖ ^ p) z.1
                  ∂((volume : Measure ℝ).prod (torusMeasure d)) := lintegral_mono hpow_pt
          _ = ENNReal.ofReal ((1 - η) ^ q) *
                ∫⁻ z : ℝ × Space d, (Icc (-(N : ℝ)) (N : ℝ)).indicator
                  (fun _ => ENNReal.ofReal ‖density f z‖ ^ p) z.1
                  ∂((volume : Measure ℝ).prod (torusMeasure d)) := lintegral_const_mul _ (by
                refine Measurable.indicator ?_ (measurableSet_Icc.preimage measurable_fst)
                exact (ENNReal.continuous_ofReal.measurable.comp (density_continuous hf).norm.measurable).pow_const p)
          _ = ENNReal.ofReal ((1 - η) ^ q) * LN ^ p := by
              congr 1
              dsimp [LN, positiveLp]
              rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
              rw [← Measure.restrict_univ (μ := torusMeasure d), Measure.prod_restrict, Measure.restrict_univ]
              rw [← lintegral_indicator (measurableSet_Icc.prod MeasurableSet.univ)]
              refine lintegral_congr fun z => ?_
              by_cases hz : z.1 ∈ Icc (-(N : ℝ)) (N : ℝ)
              · simp [hz, mem_prod]
              · simp [hz, mem_prod]
      have hU_norm' : positiveLp q (fun z : ℝ × Space d => ENNReal.ofReal ‖U z‖)
          ((volume : Measure ℝ).prod (torusMeasure d)) ≤ ENNReal.ofReal ((1 - η) * L ^ (p - 1)) := by
        unfold positiveLp
        calc (∫⁻ z, ENNReal.ofReal ‖U z‖ ^ q ∂((volume : Measure ℝ).prod (torusMeasure d))) ^ (1 / q)
            ≤ (ENNReal.ofReal ((1 - η) ^ q) * LN ^ p) ^ (1 / q) :=
              ENNReal.rpow_le_rpow hlint (by positivity)
          _ = ENNReal.ofReal (1 - η) * LN ^ (p / q) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (by linarith) hq0.le,
                ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one,
                ← ENNReal.rpow_mul, mul_one_div]
          _ = ENNReal.ofReal ((1 - η) * L ^ (p - 1)) := by
              have hpq_div : p / q = p - 1 := by
                have hpne : p ≠ 0 := hp0.ne'
                have hpne1 : p - 1 ≠ 0 := by linarith
                dsimp [q]
                field_simp
              rw [hpq_div, hLN_eq, ENNReal.ofReal_rpow_of_nonneg hL_pos.le (by linarith),
                ← ENNReal.ofReal_mul (by linarith)]
      exact hU_norm'
    -- Now bound positiveLp q G_raw ≤ positiveLp q U + positiveLp q (G_raw - U)
    have hG_diff_supp (z : ℝ × Space d) (hz : z.1 ∉ Icc (-((N : ℝ) + 2)) ((N : ℝ) + 2)) :
        G_raw z - U z = 0 := by
      have hnot2 : (N : ℝ) + 2 ≤ |z.1| := by
        simp only [mem_Icc, not_and, not_le] at hz
        rcases le_or_gt 0 z.1 with h0 | h0
        · rw [abs_of_nonneg h0]; exact (hz (by linarith)).le
        · rw [abs_of_neg h0]; by_contra hlt; exact (not_lt_of_ge (hz (by linarith)).le) (by linarith)
      have h1 : G_raw z = 0 := Finset.sum_eq_zero fun k _ => by rw [hg_supp k z.1 hnot2, zero_mul]
      have h2 : U z = 0 := hU_supp z.1 z.2 (by linarith)
      rw [h1, h2, sub_zero]
    have hG_diff_norm : positiveLp q (fun z : ℝ × Space d => ENNReal.ofReal ‖G_raw z - U z‖)
        ((volume : Measure ℝ).prod (torusMeasure d)) ≤ ENNReal.ofReal (η * L ^ (p - 1)) := by
      have hpt (z : ℝ × Space d) :
          ENNReal.ofReal ‖G_raw z - U z‖ ^ q ≤
            (Icc (-((N : ℝ) + 2)) ((N : ℝ) + 2) ×ˢ (univ : Set (Space d))).indicator
              (fun _ => ENNReal.ofReal (η' ^ q)) z := by
        by_cases hz : z ∈ Icc (-((N : ℝ) + 2)) ((N : ℝ) + 2) ×ˢ (univ : Set (Space d))
        · rw [Set.indicator_of_mem hz, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (hg_approx z.1 z.2) hq0.le)
        · have hz1 : z.1 ∉ Icc (-((N : ℝ) + 2)) ((N : ℝ) + 2) := by simpa [mem_prod] using hz
          rw [Set.indicator_of_notMem hz, hG_diff_supp z hz1, norm_zero, ENNReal.ofReal_zero,
            ENNReal.zero_rpow_of_pos hq0]
      have hlint : ∫⁻ z : ℝ × Space d, ENNReal.ofReal ‖G_raw z - U z‖ ^ q
            ∂((volume : Measure ℝ).prod (torusMeasure d)) ≤
          ENNReal.ofReal (η' ^ q * M_len) := by
        calc _ ≤ ∫⁻ z : ℝ × Space d, (Icc (-((N : ℝ) + 2)) ((N : ℝ) + 2) ×ˢ (univ : Set (Space d))).indicator
                  (fun _ => ENNReal.ofReal (η' ^ q)) z
                  ∂((volume : Measure ℝ).prod (torusMeasure d)) := lintegral_mono hpt
          _ = ENNReal.ofReal (η' ^ q) * ((volume : Measure ℝ).prod (torusMeasure d))
                (Icc (-((N : ℝ) + 2)) ((N : ℝ) + 2) ×ˢ (univ : Set (Space d))) :=
                lintegral_indicator_const (measurableSet_Icc.prod MeasurableSet.univ) _
          _ = ENNReal.ofReal (η' ^ q * M_len) := by
                rw [Measure.prod_prod, Real.volume_Icc, torusMeasure_univ, mul_one,
                  show ((N : ℝ) + 2 - -((N : ℝ) + 2)) = M_len by dsimp [M_len]; ring,
                  ← ENNReal.ofReal_mul (Real.rpow_nonneg hη'0.le _)]
      unfold positiveLp
      calc (∫⁻ z, ENNReal.ofReal ‖G_raw z - U z‖ ^ q ∂((volume : Measure ℝ).prod (torusMeasure d))) ^ (1 / q)
          ≤ ENNReal.ofReal (η' ^ q * M_len) ^ (1 / q) := ENNReal.rpow_le_rpow hlint (by positivity)
        _ = ENNReal.ofReal ((η' ^ q * M_len) ^ (1 / q)) :=
            ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hη'0.le _) hM_len0.le) (by positivity)
        _ = ENNReal.ofReal (η' * M_len ^ (1 / q)) := by
            rw [Real.mul_rpow (Real.rpow_nonneg hη'0.le _) hM_len0.le,
              ← Real.rpow_mul hη'0.le, mul_one_div_cancel hq0.ne', Real.rpow_one]
        _ ≤ ENNReal.ofReal (η * L ^ (p - 1)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hη'_le : η' ≤ (η * L ^ (p - 1)) / (2 * (M_len ^ (1 / q) + 1)) := min_le_right _ _
            have hpos1 : 0 < M_len ^ (1 / q) + 1 := by positivity
            calc η' * M_len ^ (1 / q)
                ≤ ((η * L ^ (p - 1)) / (2 * (M_len ^ (1 / q) + 1))) * M_len ^ (1 / q) :=
                  mul_le_mul_of_nonneg_right hη'_le (by positivity)
              _ ≤ ((η * L ^ (p - 1)) / (2 * (M_len ^ (1 / q) + 1))) * (2 * (M_len ^ (1 / q) + 1)) := by
                  refine mul_le_mul_of_nonneg_left (by linarith [Real.rpow_nonneg hM_len0.le (1 / q)]) (by positivity)
              _ = η * L ^ (p - 1) := by field_simp [hpos1.ne']
    have hG_raw_meas : AEMeasurable (fun z : ℝ × Space d => ENNReal.ofReal ‖U z‖)
        ((volume : Measure ℝ).prod (torusMeasure d)) := by
      refine Measurable.aemeasurable (ENNReal.continuous_ofReal.measurable.comp (hU_cont.norm.measurable))
    have hG_diff_meas : AEMeasurable (fun z : ℝ × Space d => ENNReal.ofReal ‖G_raw z - U z‖)
        ((volume : Measure ℝ).prod (torusMeasure d)) := by
      refine Measurable.aemeasurable (ENNReal.continuous_ofReal.measurable.comp ?_)
      refine Continuous.measurable (Continuous.norm (Continuous.sub ?_ hU_cont))
      refine continuous_finset_sum _ fun k _ => ?_
      exact ((g k).continuous.comp continuous_fst).mul (by unfold character projection; fun_prop)
    have hmink := ENNReal.lintegral_Lp_add_le hG_raw_meas hG_diff_meas hq1.le
    have hpt_add (z : ℝ × Space d) :
        ENNReal.ofReal ‖G_raw z‖ ≤ ENNReal.ofReal ‖U z‖ + ENNReal.ofReal ‖G_raw z - U z‖ := by
      rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖G_raw z‖ = ‖U z + (G_raw z - U z)‖ := by ring_nf
        _ ≤ ‖U z‖ + ‖G_raw z - U z‖ := norm_add_le _ _
    have hle_sum : positiveLp q (fun z => ENNReal.ofReal ‖G_raw z‖) ((volume : Measure ℝ).prod (torusMeasure d)) ≤
        positiveLp q (fun z => ENNReal.ofReal ‖U z‖) ((volume : Measure ℝ).prod (torusMeasure d)) +
        positiveLp q (fun z => ENNReal.ofReal ‖G_raw z - U z‖) ((volume : Measure ℝ).prod (torusMeasure d)) := by
      refine (ENNReal.rpow_le_rpow (lintegral_mono fun z => ENNReal.rpow_le_rpow (hpt_add z) hq0.le)
        (by positivity)).trans hmink
    refine hle_sum.trans ?_
    calc _ ≤ ENNReal.ofReal ((1 - η) * L ^ (p - 1)) + ENNReal.ofReal (η * L ^ (p - 1)) :=
            add_le_add hU_norm hG_diff_norm
      _ = ENNReal.ofReal (L ^ (p - 1)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
      _ = LN ^ (p - 1) := by
          rw [hLN_eq, ENNReal.ofReal_rpow_of_nonneg hL_pos.le (by linarith)]
  · -- Second bound: LN ^ p ≤ ENNReal.ofReal ε + weightedNorm * outNorm
    let G_raw : ℝ × Space d → ℂ := fun z => ∑ k ∈ s_raw, g k z.1 * character k z.2
    let G : ℝ × Space d → ℂ := fun z => ∑ k ∈ s, g k z.1 * character k z.2
    have hG_int_G : Integrable (fun z : ℝ × Space d => density f z * G z)
        ((volume : Measure ℝ).prod (torusMeasure d)) := by
      have hmeas : AEStronglyMeasurable (fun z : ℝ × Space d => density f z * G z)
          ((volume : Measure ℝ).prod (torusMeasure d)) := by
        refine Continuous.aestronglyMeasurable ((density_continuous hf).mul ?_)
        refine continuous_finset_sum _ fun k _ => ?_
        exact ((g k).continuous.comp continuous_fst).mul (by unfold character projection; fun_prop)
      have hG_int_t : Integrable (fun t : ℝ => ∑ k ∈ s, ‖g k t‖) :=
        integrable_finset_sum s fun k _ => (g k).integrable.norm
      have hbd : Integrable (fun z : ℝ × Space d => (B * ∑ k ∈ s, ‖g k z.1‖) * (1 : ℝ))
          ((volume : Measure ℝ).prod (torusMeasure d)) :=
        ((hG_int_t.const_mul B).mul_prod (integrable_const (1 : ℝ)))
      refine hbd.mono hmeas (Filter.Eventually.of_forall fun z => ?_)
      have hsum_nn : 0 ≤ ∑ k ∈ s, ‖g k z.1‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hB0 hsum_nn) zero_le_one), mul_one, norm_mul]
      refine mul_le_mul (hB z) ?_ (norm_nonneg _) hB0
      calc ‖G z‖ ≤ ∑ k ∈ s, ‖g k z.1 * character k z.2‖ := norm_sum_le _ _
        _ = ∑ k ∈ s, ‖g k z.1‖ := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [norm_mul, norm_character, mul_one]
    have hG_int_Graw : Integrable (fun z : ℝ × Space d => density f z * G_raw z)
        ((volume : Measure ℝ).prod (torusMeasure d)) := by
      have hmeas : AEStronglyMeasurable (fun z : ℝ × Space d => density f z * G_raw z)
          ((volume : Measure ℝ).prod (torusMeasure d)) := by
        refine Continuous.aestronglyMeasurable ((density_continuous hf).mul ?_)
        refine continuous_finset_sum _ fun k _ => ?_
        exact ((g k).continuous.comp continuous_fst).mul (by unfold character projection; fun_prop)
      have hG_int_t : Integrable (fun t : ℝ => ∑ k ∈ s_raw, ‖g k t‖) :=
        integrable_finset_sum s_raw fun k _ => (g k).integrable.norm
      have hbd : Integrable (fun z : ℝ × Space d => (B * ∑ k ∈ s_raw, ‖g k z.1‖) * (1 : ℝ))
          ((volume : Measure ℝ).prod (torusMeasure d)) :=
        ((hG_int_t.const_mul B).mul_prod (integrable_const (1 : ℝ)))
      refine hbd.mono hmeas (Filter.Eventually.of_forall fun z => ?_)
      have hsum_nn : 0 ≤ ∑ k ∈ s_raw, ‖g k z.1‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hB0 hsum_nn) zero_le_one), mul_one, norm_mul]
      refine mul_le_mul (hB z) ?_ (norm_nonneg _) hB0
      calc ‖G_raw z‖ ≤ ∑ k ∈ s_raw, ‖g k z.1 * character k z.2‖ := norm_sum_le _ _
        _ = ∑ k ∈ s_raw, ‖g k z.1‖ := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [norm_mul, norm_character, mul_one]
    have hpair_eq :
        (∫ z : ℝ × Space d, density f z * G z ∂((volume : Measure ℝ).prod (torusMeasure d))) =
        (∫ z : ℝ × Space d, density f z * G_raw z ∂((volume : Measure ℝ).prod (torusMeasure d))) := by
      by_cases h0 : (0 : Fin d → ℤ) ∈ s_raw
      · have hdiff : (fun z : ℝ × Space d => density f z * G_raw z - density f z * G z) =
            (fun z => density f z * g 0 z.1) := by
          ext z
          dsimp [G_raw, G, s]
          rw [← mul_sub, ← Finset.add_sum_erase s_raw _ h0]
          have hchar0 : character 0 z.2 = 1 := by simp [character, projection]
          rw [hchar0, mul_one]
          ring
        have hzero : (∫ z : ℝ × Space d, density f z * g 0 z.1
            ∂((volume : Measure ℝ).prod (torusMeasure d))) = 0 := by
          have hint0 : Integrable (fun z : ℝ × Space d => density f z * g 0 z.1)
              ((volume : Measure ℝ).prod (torusMeasure d)) := by
            exact (hG_int_Graw.sub hG_int_G).congr (Filter.Eventually.of_forall fun z => congrFun hdiff z)
          rw [integral_prod _ hint0]
          refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t => ?_)
          have : (fun x : Space d => density f (t, x) * g 0 t) =
              fun x => g 0 t * density f (t, x) := by ext x; ring
          change (∫ x : Space d, density f (t, x) * g 0 t ∂torusMeasure d) = 0
          rw [this, integral_const_mul, density_zero_mean hf t, mul_zero]
        have hsub : (∫ z, density f z * G_raw z ∂((volume : Measure ℝ).prod (torusMeasure d))) -
            (∫ z, density f z * G z ∂((volume : Measure ℝ).prod (torusMeasure d))) = 0 := by
          rw [← integral_sub hG_int_Graw hG_int_G]
          simpa [hdiff] using hzero
        exact (sub_eq_zero.mp hsub).symm
      · have heq : G = G_raw := by
          ext z; dsimp [G, G_raw, s]; rw [Finset.erase_eq_of_notMem h0]
        rw [heq]
    have hU_int : Integrable (fun z : ℝ × Space d => density f z * U z)
        ((volume : Measure ℝ).prod (torusMeasure d)) := by
      have hmeas : AEStronglyMeasurable (fun z : ℝ × Space d => density f z * U z)
          ((volume : Measure ℝ).prod (torusMeasure d)) :=
        Continuous.aestronglyMeasurable ((density_continuous hf).mul hU_cont)
      let I2 : Set (ℝ × Space d) := Icc (-(N : ℝ)) (N : ℝ) ×ˢ univ
      have hI2_meas : MeasurableSet I2 := measurableSet_Icc.prod MeasurableSet.univ
      have hI2_fin : ((volume : Measure ℝ).prod (torusMeasure d)) I2 < ⊤ := by
        rw [Measure.prod_prod, Real.volume_Icc, torusMeasure_univ, mul_one]
        exact ENNReal.ofReal_lt_top
      have hbd : Integrable (I2.indicator (fun _ => B * (B ^ (p - 1))))
          ((volume : Measure ℝ).prod (torusMeasure d)) :=
        (integrable_indicator_iff hI2_meas).2 (integrableOn_const hI2_fin.ne)
      refine hbd.mono hmeas (Filter.Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ I2
      · rw [Set.indicator_of_mem hz, Real.norm_of_nonneg (mul_nonneg hB0 (Real.rpow_nonneg hB0 _)), norm_mul]
        refine mul_le_mul (hB z) ?_ (norm_nonneg _) hB0
        have hst : ‖(starRingEnd ℂ) (density f z)‖ = ‖density f z‖ := norm_star (density f z)
        dsimp [U, u0]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, hst,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        have hpow : ‖density f z‖ * ‖density f z‖ ^ (p - 2) = ‖density f z‖ ^ (p - 1) := by
          by_cases hz0 : ‖density f z‖ = 0
          · rw [hz0, zero_mul, Real.zero_rpow (by linarith)]
          · have hpos : 0 < ‖density f z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz0)
            calc ‖density f z‖ * ‖density f z‖ ^ (p - 2)
                = ‖density f z‖ ^ (1 : ℝ) * ‖density f z‖ ^ (p - 2) := by rw [Real.rpow_one]
              _ = ‖density f z‖ ^ (1 + (p - 2)) := (Real.rpow_add hpos _ _).symm
              _ = ‖density f z‖ ^ (p - 1) := by ring_nf
        rw [hpow, abs_of_nonneg (mul_nonneg (by linarith) (hχ_nonneg z.1))]
        calc (1 - η) * χ z.1 * ‖density f z‖ ^ (p - 1)
            ≤ 1 * 1 * B ^ (p - 1) := by
              refine mul_le_mul (mul_le_mul (by linarith) (hχ_le_one z.1) (hχ_nonneg z.1) (by linarith))
                (Real.rpow_le_rpow (norm_nonneg _) (hB z) (by linarith))
                (Real.rpow_nonneg (norm_nonneg _) _) (by linarith)
          _ = B ^ (p - 1) := by ring
      · have hz1 : (N : ℝ) ≤ |z.1| := by
          simp only [I2, mem_prod, mem_univ, and_true, mem_Icc, not_and, not_le] at hz
          rcases le_or_gt 0 z.1 with h0 | h0
          · rw [abs_of_nonneg h0]; exact (hz (by linarith)).le
          · rw [abs_of_neg h0]; by_contra hlt; exact (not_lt_of_ge (hz (by linarith)).le) (by linarith)
        rw [Set.indicator_of_notMem hz, norm_zero, hU_supp z.1 z.2 hz1, mul_zero, norm_zero]
    have hdiff_int :
        ‖(∫ z : ℝ × Space d, density f z * G_raw z ∂((volume : Measure ℝ).prod (torusMeasure d))) -
         (∫ z : ℝ × Space d, density f z * U z ∂((volume : Measure ℝ).prod (torusMeasure d)))‖ ≤ ε / 4 := by
      rw [← integral_sub hG_int_Graw hU_int]
      let I3 : Set (ℝ × Space d) := Icc (-((N : ℝ) + 2)) ((N : ℝ) + 2) ×ˢ univ
      have hI3_meas : MeasurableSet I3 := measurableSet_Icc.prod MeasurableSet.univ
      have hI3_fin : ((volume : Measure ℝ).prod (torusMeasure d)) I3 < ⊤ := by
        rw [Measure.prod_prod, Real.volume_Icc, torusMeasure_univ, mul_one]
        exact ENNReal.ofReal_lt_top
      have hbd : Integrable (I3.indicator (fun _ => B * η'))
          ((volume : Measure ℝ).prod (torusMeasure d)) :=
        (integrable_indicator_iff hI3_meas).2 (integrableOn_const hI3_fin.ne)
      calc ‖∫ z, density f z * G_raw z - density f z * U z ∂((volume : Measure ℝ).prod (torusMeasure d))‖
          ≤ ∫ z, ‖density f z * (G_raw z - U z)‖ ∂((volume : Measure ℝ).prod (torusMeasure d)) := by
            refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
            refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
            change ‖density f z * G_raw z - density f z * U z‖ = ‖density f z * (G_raw z - U z)‖
            rw [mul_sub]
        _ ≤ ∫ z, I3.indicator (fun _ => B * η') z ∂((volume : Measure ℝ).prod (torusMeasure d)) := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hbd ?_
            refine Filter.Eventually.of_forall fun z => ?_
            change ‖density f z * (G_raw z - U z)‖ ≤ I3.indicator (fun _ => B * η') z
            by_cases hz : z ∈ I3
            · rw [Set.indicator_of_mem hz, norm_mul]
              exact mul_le_mul (hB z) (hg_approx z.1 z.2) (norm_nonneg _) hB0
            · have hz1 : (N : ℝ) + 2 ≤ |z.1| := by
                simp only [I3, mem_prod, mem_univ, and_true, mem_Icc, not_and, not_le] at hz
                rcases le_or_gt 0 z.1 with h0 | h0
                · rw [abs_of_nonneg h0]; exact (hz (by linarith)).le
                · rw [abs_of_neg h0]; by_contra hlt; exact (not_lt_of_ge (hz (by linarith)).le) (by linarith)
              have h1 : G_raw z = 0 := Finset.sum_eq_zero fun k _ => by rw [hg_supp k z.1 hz1, zero_mul]
              have h2 : U z = 0 := hU_supp z.1 z.2 (by linarith)
              rw [Set.indicator_of_notMem hz, h1, h2, sub_zero, mul_zero, norm_zero]
        _ = B * M_len * η' := by
            rw [integral_indicator hI3_meas, integral_const, smul_eq_mul, Measure.real_def,
              Measure.restrict_apply_univ, Measure.prod_prod, Real.volume_Icc, torusMeasure_univ, mul_one,
              ENNReal.toReal_ofReal (by linarith)]
            dsimp [M_len]; ring
        _ ≤ ε / 4 := by
            have hη'_le : η' ≤ ε / (4 * (B * M_len + 1)) := min_le_left _ _
            have hpos : 0 < B * M_len + 1 := by positivity
            calc B * M_len * η'
                ≤ B * M_len * (ε / (4 * (B * M_len + 1))) :=
                  mul_le_mul_of_nonneg_left hη'_le (mul_nonneg hB0 hM_len0.le)
              _ ≤ (B * M_len + 1) * (ε / (4 * (B * M_len + 1))) :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = ε / 4 := by field_simp [hpos.ne']
    -- Now compute Re (∫ density f * U)
    have hU_eq (z : ℝ × Space d) :
        density f z * U z = (((1 - η) * χ z.1 * ‖density f z‖ ^ p : ℝ) : ℂ) := by
      dsimp [U, u0]
      have h1 : density f z * star (density f z) = ((‖density f z‖ ^ 2 : ℝ) : ℂ) := by
        change density f z * starRingEnd ℂ (density f z) = _
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h2 : ‖density f z‖ ^ 2 * ‖density f z‖ ^ (p - 2) = ‖density f z‖ ^ p := by
        by_cases hz0 : ‖density f z‖ = 0
        · rw [hz0, zero_pow two_ne_zero, zero_mul, Real.zero_rpow hp0.ne']
        · have hpos : 0 < ‖density f z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz0)
          calc ‖density f z‖ ^ 2 * ‖density f z‖ ^ (p - 2)
              = ‖density f z‖ ^ ((2 : ℕ) : ℝ) * ‖density f z‖ ^ (p - 2) := by rw [Real.rpow_natCast]
            _ = ‖density f z‖ ^ ((2 : ℝ) + (p - 2)) := (Real.rpow_add hpos _ _).symm
            _ = ‖density f z‖ ^ p := by ring_nf
      calc density f z * ((((1 - η) * χ z.1 : ℝ) : ℂ) *
            (star (density f z) * ((‖density f z‖ ^ (p - 2) : ℝ) : ℂ)))
          = (((1 - η) * χ z.1 : ℝ) : ℂ) *
              ((density f z * star (density f z)) * ((‖density f z‖ ^ (p - 2) : ℝ) : ℂ)) := by ring
        _ = (((1 - η) * χ z.1 : ℝ) : ℂ) *
              (((‖density f z‖ ^ 2 * ‖density f z‖ ^ (p - 2) : ℝ) : ℂ)) := by
            rw [h1]; push_cast; ring
        _ = (((1 - η) * χ z.1 * ‖density f z‖ ^ p : ℝ) : ℂ) := by
            rw [h2]; push_cast; ring
    let μN := ((volume : Measure ℝ).restrict (Icc (-(N : ℝ)) (N : ℝ))).prod (torusMeasure d)
    have hLN_real : ∫ z : ℝ × Space d, ‖density f z‖ ^ p ∂μN = L ^ p := by
      have hnonneg : 0 ≤ᵐ[μN] fun z => ‖density f z‖ ^ p :=
        Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _
      have hint_p : Integrable (fun z : ℝ × Space d => ‖density f z‖ ^ p) μN := by
        have hfin : μN univ < ⊤ := by
          dsimp only [μN]
          rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Icc, torusMeasure_univ, mul_one]
          exact ENNReal.ofReal_lt_top
        haveI : IsFiniteMeasure μN := ⟨hfin⟩
        refine Integrable.of_bound ((density_continuous hf).norm.rpow_const fun _ => Or.inr hp0.le).aestronglyMeasurable
          (B ^ p) (Filter.Eventually.of_forall fun z => ?_)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact Real.rpow_le_rpow (norm_nonneg _) (hB z) hp0.le
      have h_ofReal : ENNReal.ofReal (∫ z, ‖density f z‖ ^ p ∂μN) = LN ^ p := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_p hnonneg]
        dsimp [LN, positiveLp]
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
        refine lintegral_congr fun z => ?_
        exact (ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le).symm
      rw [hLN_eq, ENNReal.ofReal_rpow_of_nonneg hL_pos.le hp0.le] at h_ofReal
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg hL_pos.le _)).mp h_ofReal
    have h_int_U : ∫ z : ℝ × Space d, density f z * U z ∂((volume : Measure ℝ).prod (torusMeasure d)) =
        (((1 - η) * ∫ z : ℝ × Space d, χ z.1 * ‖density f z‖ ^ p ∂μN : ℝ) : ℂ) := by
      simp_rw [hU_eq]
      have hI2 : (∫ z : ℝ × Space d, (1 - η) * χ z.1 * ‖density f z‖ ^ p
            ∂((volume : Measure ℝ).prod (torusMeasure d))) =
          (1 - η) * ∫ z : ℝ × Space d, χ z.1 * ‖density f z‖ ^ p ∂μN := by
        simp_rw [mul_assoc]
        rw [integral_const_mul]
        congr 1
        have hsupp_χ : ∀ z : ℝ × Space d, z ∉ Icc (-(N : ℝ)) (N : ℝ) ×ˢ (univ : Set (Space d)) →
            χ z.1 * ‖density f z‖ ^ p = 0 := by
          intro z hz
          have hz1 : (N : ℝ) ≤ |z.1| := by
            simp only [mem_prod, mem_univ, and_true, mem_Icc, not_and, not_le] at hz
            rcases le_or_gt 0 z.1 with h0 | h0
            · rw [abs_of_nonneg h0]; exact (hz (by linarith)).le
            · rw [abs_of_neg h0]; by_contra hlt; exact (not_lt_of_ge (hz (by linarith)).le) (by linarith)
          rw [hχ_supp z.1 hz1, zero_mul]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_χ]
        dsimp [μN]
        rw [← Measure.restrict_univ (μ := torusMeasure d), Measure.prod_restrict, Measure.restrict_univ]
      exact (integral_ofReal (𝕜 := ℂ) (f := fun z : ℝ × Space d => (1 - η) * χ z.1 * ‖density f z‖ ^ p)).trans
        (congrArg (fun r : ℝ => (r : ℂ)) hI2)
    have h_chi_gap : L ^ p - ∫ z : ℝ × Space d, χ z.1 * ‖density f z‖ ^ p ∂μN ≤ ε / 4 := by
      have hint_p : Integrable (fun z : ℝ × Space d => ‖density f z‖ ^ p) μN := by
        have hfin : μN univ < ⊤ := by
          dsimp only [μN]
          rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Icc, torusMeasure_univ, mul_one]
          exact ENNReal.ofReal_lt_top
        haveI : IsFiniteMeasure μN := ⟨hfin⟩
        refine Integrable.of_bound ((density_continuous hf).norm.rpow_const fun _ => Or.inr hp0.le).aestronglyMeasurable
          (B ^ p) (Filter.Eventually.of_forall fun z => ?_)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact Real.rpow_le_rpow (norm_nonneg _) (hB z) hp0.le
      have hint_chi : Integrable (fun z : ℝ × Space d => χ z.1 * ‖density f z‖ ^ p) μN := by
        refine hint_p.mono (((hχ_cont.comp continuous_fst).mul
          ((density_continuous hf).norm.rpow_const fun _ => Or.inr hp0.le)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun z => ?_)
        rw [norm_mul, Real.norm_of_nonneg (hχ_nonneg z.1),
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) (hχ_le_one z.1)
      rw [← hLN_real, ← integral_sub hint_p hint_chi]
      let S_edge : Set (ℝ × Space d) :=
        (Icc (-(N : ℝ)) (-(N : ℝ) + δ) ∪ Icc ((N : ℝ) - δ) (N : ℝ)) ×ˢ (univ : Set (Space d))
      have hS_meas : MeasurableSet S_edge :=
        ((measurableSet_Icc.union measurableSet_Icc).prod MeasurableSet.univ)
      have hS_vol : μN S_edge ≤ ENNReal.ofReal (2 * δ) := by
        have hsub : S_edge ⊆ (Icc (-(N : ℝ)) (-(N : ℝ) + δ) ×ˢ univ) ∪
            (Icc ((N : ℝ) - δ) (N : ℝ) ×ˢ univ) := by
          intro z hz
          rcases hz with ⟨hz1 | hz1, hz2⟩
          · exact Or.inl ⟨hz1, hz2⟩
          · exact Or.inr ⟨hz1, hz2⟩
        refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
        have h1 : μN (Icc (-(N : ℝ)) (-(N : ℝ) + δ) ×ˢ univ) ≤ ENNReal.ofReal δ := by
          dsimp [μN]
          rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Icc, torusMeasure_univ, mul_one]
          refine (measure_mono Set.inter_subset_left).trans ?_
          rw [Real.volume_Icc]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        have h2 : μN (Icc ((N : ℝ) - δ) (N : ℝ) ×ˢ univ) ≤ ENNReal.ofReal δ := by
          dsimp [μN]
          rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Icc, torusMeasure_univ, mul_one]
          refine (measure_mono Set.inter_subset_left).trans ?_
          rw [Real.volume_Icc]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        calc _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ := add_le_add h1 h2
          _ = ENNReal.ofReal (2 * δ) := by rw [← ENNReal.ofReal_add hδ0.le hδ0.le, two_mul]
      have hS_fin : μN S_edge < ⊤ := hS_vol.trans_lt ENNReal.ofReal_lt_top
      have hbd_edge : Integrable (S_edge.indicator (fun _ => B ^ p)) μN :=
        (integrable_indicator_iff hS_meas).2 (integrableOn_const hS_fin.ne)
      calc ∫ z : ℝ × Space d, ‖density f z‖ ^ p - χ z.1 * ‖density f z‖ ^ p ∂μN
          ≤ ∫ z : ℝ × Space d, S_edge.indicator (fun _ => B ^ p) z ∂μN := by
            refine integral_mono_ae (hint_p.sub hint_chi) hbd_edge ?_
            have h_in_N : (Icc (-(N : ℝ)) (N : ℝ) ×ˢ (univ : Set (Space d))) ∈ ae μN := by
              dsimp [μN]
              rw [← Measure.restrict_univ (μ := torusMeasure d), Measure.prod_restrict]
              exact ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)
            filter_upwards [h_in_N] with z hz
            have hz_sub : ‖density f z‖ ^ p - χ z.1 * ‖density f z‖ ^ p =
                (1 - χ z.1) * ‖density f z‖ ^ p := by ring
            rw [hz_sub]
            by_cases hze : z ∈ S_edge
            · rw [Set.indicator_of_mem hze]
              exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) (by linarith [hχ_nonneg z.1]) |>.trans
                (Real.rpow_le_rpow (norm_nonneg _) (hB z) hp0.le)
            · rw [Set.indicator_of_notMem hze]
              have hle_nd : |z.1| ≤ (N : ℝ) - δ := by
                simp only [S_edge, mem_prod, mem_univ, and_true, mem_union, mem_Icc, not_or, not_and, not_le] at hze
                simp only [mem_prod, mem_univ, and_true, mem_Icc] at hz
                rw [abs_le]
                constructor
                · by_contra hlt
                  exact (not_lt_of_ge (hze.1 hz.1).le) (by linarith)
                · by_contra hlt
                  have h9 := hze.2 (not_le.mp hlt).le
                  linarith [hz.2]
              rw [hχ_one z.1 hle_nd, sub_self, zero_mul]
        _ = (μN S_edge).toReal * B ^ p := by
            rw [integral_indicator hS_meas, integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ]
        _ ≤ (2 * δ) * B ^ p := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hB0 _)
            exact (ENNReal.toReal_le_of_le_ofReal (by linarith) hS_vol)
        _ ≤ ε / 4 := by
            have hδ_le : δ ≤ ε / (8 * (B ^ p + 1)) := min_le_right _ _
            have hpos : 0 < B ^ p + 1 := by positivity
            calc (2 * δ) * B ^ p
                ≤ 2 * (ε / (8 * (B ^ p + 1))) * B ^ p := by
                  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_le (by norm_num))
                    (Real.rpow_nonneg hB0 _)
              _ ≤ 2 * (ε / (8 * (B ^ p + 1))) * (B ^ p + 1) := by
                  refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              _ = ε / 4 := by field_simp [hpos.ne']; ring
    have h_int_U_ge : L ^ p - (ε / 4 + ε / 4) ≤ (∫ z : ℝ × Space d, density f z * U z
        ∂((volume : Measure ℝ).prod (torusMeasure d))).re := by
      rw [h_int_U, Complex.ofReal_re]
      have hchi_nn : 0 ≤ ∫ z : ℝ × Space d, χ z.1 * ‖density f z‖ ^ p ∂μN :=
        integral_nonneg fun z => mul_nonneg (hχ_nonneg z.1) (Real.rpow_nonneg (norm_nonneg _) _)
      have hchi_le : ∫ z : ℝ × Space d, χ z.1 * ‖density f z‖ ^ p ∂μN ≤ L ^ p := by
        rw [← hLN_real]
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z =>
          mul_nonneg (hχ_nonneg z.1) (Real.rpow_nonneg (norm_nonneg _) _)) ?_
          (Filter.Eventually.of_forall fun z =>
            mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) (hχ_le_one z.1))
        have hfin : μN univ < ⊤ := by
          dsimp only [μN]
          rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Icc, torusMeasure_univ, mul_one]
          exact ENNReal.ofReal_lt_top
        haveI : IsFiniteMeasure μN := ⟨hfin⟩
        refine Integrable.of_bound ((density_continuous hf).norm.rpow_const fun _ => Or.inr hp0.le).aestronglyMeasurable
          (B ^ p) (Filter.Eventually.of_forall fun z => ?_)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact Real.rpow_le_rpow (norm_nonneg _) (hB z) hp0.le
      have hη_le : η * L ^ p ≤ ε / 4 := by
        have h1 : η ≤ ε / (4 * (L ^ p + 1)) := min_le_right _ _
        have hpos : 0 < L ^ p + 1 := by positivity
        calc η * L ^ p ≤ (ε / (4 * (L ^ p + 1))) * L ^ p := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ ≤ (ε / (4 * (L ^ p + 1))) * (L ^ p + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = ε / 4 := by field_simp [hpos.ne']
      nlinarith
    have h_pair_ge : L ^ p ≤ ε + ‖∫ z : ℝ × Space d, density f z * G z
        ∂((volume : Measure ℝ).prod (torusMeasure d))‖ := by
      rw [hpair_eq]
      have hre : (∫ z, density f z * U z ∂((volume : Measure ℝ).prod (torusMeasure d))).re - ε / 4 ≤
          (∫ z, density f z * G_raw z ∂((volume : Measure ℝ).prod (torusMeasure d))).re := by
        have h1 := (Complex.abs_re_le_norm _).trans hdiff_int
        have h2 : ((∫ z, density f z * U z ∂((volume : Measure ℝ).prod (torusMeasure d))) -
            (∫ z, density f z * G_raw z ∂((volume : Measure ℝ).prod (torusMeasure d)))).re ≤ ε / 4 := by
          rw [← norm_neg, neg_sub] at hdiff_int
          exact (Complex.abs_re_le_norm _).trans hdiff_int |> (le_abs_self _).trans
        rw [Complex.sub_re] at h2
        linarith
      have h3 : (∫ z, density f z * G_raw z ∂((volume : Measure ℝ).prod (torusMeasure d))).re ≤
          ‖∫ z, density f z * G_raw z ∂((volume : Measure ℝ).prod (torusMeasure d))‖ :=
        (le_abs_self _).trans (Complex.abs_re_le_norm _)
      linarith
    calc LN ^ p = ENNReal.ofReal (L ^ p) := by
          rw [hLN_eq, ENNReal.ofReal_rpow_of_nonneg hL_pos.le hp0.le]
      _ ≤ ENNReal.ofReal (ε + ‖∫ z, density f z * G z ∂((volume : Measure ℝ).prod (torusMeasure d))‖) :=
          ENNReal.ofReal_le_ofReal h_pair_ge
      _ = ENNReal.ofReal ε + ENNReal.ofReal ‖∫ z, density f z * G z ∂((volume : Measure ℝ).prod (torusMeasure d))‖ :=
          ENNReal.ofReal_add hε.le (norm_nonneg _)
      _ ≤ ENNReal.ofReal ε + weightedNorm a b γ f *
            positiveLp a' (fun v : Space d =>
              let r := Real.sqrt (∑ i, v i ^ 2)
              positiveLp b' (fun x => ENNReal.ofReal (r ^ (-γ) *
                ‖∑ k ∈ s, 𝓕 (g k) (-projection k v) * character k x‖)) (torusMeasure d)) volume :=
          add_le_add le_rfl (holder_pairing_bound hd hp ha hap hf s g)


end OMA.P_arxiv_2606_29993_c2_Duality


namespace OMA.P_arxiv_2606_29993_c2

open MeasureTheory Set OMA.S_arxiv_2606_29993_c2 OMA.P_arxiv_2606_29993_c2_Base
open scoped ENNReal NNReal FourierTransform Real SchwartzMap BigOperators

/-- Step 1: Dual approximation of `density f` on `[-N, N] × 𝕋^d` by finite zero-mean
spatial Fourier polynomials with Schwartz time coefficients. -/
def H1 : Prop :=
  ∀ (d : ℕ) (p a : ℝ), 2 ≤ d → 2 < p → p / (p - 1) < a → a ≤ p →
    let q : ℝ := p / (p - 1)
    let a' : ℝ := a / (a - 1)
    let b : ℝ := (d : ℝ) * p / ((d : ℝ) + 1)
    let b' : ℝ := b / (b - 1)
    let γ : ℝ := (d : ℝ) * (1 - 1 / a) - 1 / p
    ∀ (f : Space d × Space d → ℂ), IsTest f →
      ∀ (N : ℕ) (ε : ℝ), 0 < ε →
        let LN := positiveLp p (fun z => ENNReal.ofReal ‖density f z‖)
          (((volume : Measure ℝ).restrict (Icc (-(N : ℝ)) (N : ℝ))).prod (torusMeasure d))
        ∃ (s : Finset (Fin d → ℤ)) (g : (Fin d → ℤ) → 𝓢(ℝ, ℂ)),
          (0 : Fin d → ℤ) ∉ s ∧
          positiveLp q (fun z : ℝ × Space d =>
            ENNReal.ofReal ‖∑ k ∈ s, g k z.1 * character k z.2‖)
            ((volume : Measure ℝ).prod (torusMeasure d)) ≤ 2 * LN ^ (p - 1) ∧
          LN ^ p ≤ ENNReal.ofReal ε +
            weightedNorm a b γ f *
            positiveLp a' (fun v : Space d =>
              let r := Real.sqrt (∑ i, v i ^ 2)
              positiveLp b' (fun x => ENNReal.ofReal (r ^ (-γ) *
                ‖∑ k ∈ s, 𝓕 (g k) (-projection k v) * character k x‖)) (torusMeasure d)) volume


def H2W : Prop :=
    ∀ (d : ℕ) (p a : ℝ), 2 ≤ d → 2 < p → p / (p - 1) < a → a ≤ p →
      let q : ℝ := p / (p - 1)
      let a' : ℝ := a / (a - 1)
      let b : ℝ := (d : ℝ) * p / ((d : ℝ) + 1)
      let b' : ℝ := b / (b - 1)
      let γ : ℝ := (d : ℝ) * (1 - 1 / a) - 1 / p
      ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset (Fin d → ℤ)) (g : (Fin d → ℤ) → 𝓢(ℝ, ℂ)),
        (0 : Fin d → ℤ) ∉ s →
        positiveLp a' (fun v : Space d =>
          let r := Real.sqrt (∑ i, v i ^ 2)
          positiveLp b' (fun x => ENNReal.ofReal (r ^ (-γ) *
            ‖∑ k ∈ s, 𝓕 (g k) (-projection k v) * character k x‖)) (torusMeasure d)) volume
        ≤ ENNReal.ofReal C *
          positiveLp q (fun z : ℝ × Space d =>
            ENNReal.ofReal ‖∑ k ∈ s, g k z.1 * character k z.2‖)
            ((volume : Measure ℝ).prod (torusMeasure d))

private theorem torusMeasure_univ (d : ℕ) : (torusMeasure d) univ = 1 := by
  rw [torusMeasure, Measure.restrict_apply_univ]
  have h1 : {x : Space d | ∀ i, 0 ≤ x i ∧ x i < 1} = univ.pi (fun _ => Ico (0 : ℝ) 1) := by
    ext x; simp [mem_pi]
  rw [h1, Real.volume_pi_Ico]
  simp

private theorem isTest_bounded {d : ℕ} {f : Space d × Space d → ℂ} (hf : IsTest f) :
    ∃ (K : Set (Space d)) (M : ℝ), IsCompact K ∧ 0 ≤ M ∧
      (∀ x v, v ∉ K → f (x, v) = 0) ∧ (∀ x v, ‖f (x, v)‖ ≤ M) := by
  rcases hf with ⟨hfc, hper, ⟨K, hK, hsupp⟩, _⟩
  let Q : Set (Space d) := Icc (fun _ => 0) (fun _ => 1)
  have hQ : IsCompact Q := isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := (hQ.prod hK).bddAbove_image hfc.norm.continuousOn
  let M := max M₀ 0
  refine ⟨K, M, hK, le_max_right _ _, hsupp, fun x v => ?_⟩
  by_cases hv : v ∈ K
  · let y : Space d := fun i => Int.fract (x i)
    have hy : y ∈ Q := ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩
    have heq : y + (fun i => ((⌊x i⌋ : ℤ) : ℝ)) = x := by ext i; exact Int.fract_add_floor (x i)
    have hfx : f (x, v) = f (y, v) := by simpa only [heq] using hper (fun i => ⌊x i⌋) y v
    rw [hfx]
    exact (hM₀ ⟨(y, v), ⟨hy, hv⟩, rfl⟩).trans (le_max_left _ _)
  · rw [hsupp x v hv, norm_zero]
    exact le_max_right _ _

private theorem density_continuous {d : ℕ} {f : Space d × Space d → ℂ} (hf : IsTest f) :
    Continuous (density f) := by
  obtain ⟨K, M, hK, _, hsupp, hbd⟩ := isTest_bounded hf
  have hfc := hf.1
  have hmeas : ∀ z : ℝ × Space d, AEStronglyMeasurable
      (fun v : Space d => f (z.2 - z.1 • v, v)) volume := fun z =>
    (Continuous.aestronglyMeasurable (by fun_prop))
  refine continuous_of_dominated (bound := K.indicator (fun _ => M)) hmeas ?_ ?_ ?_
  · intro z
    refine Filter.Eventually.of_forall fun v => ?_
    by_cases hv : v ∈ K
    · simpa [Set.indicator_of_mem hv] using hbd (z.2 - z.1 • v) v
    · simp [Set.indicator_of_notMem hv, hsupp _ _ hv]
  · exact (integrable_indicator_iff hK.measurableSet).2
      (integrableOn_const hK.measure_lt_top.ne)
  · refine Filter.Eventually.of_forall fun v => ?_
    fun_prop

private theorem density_bounded {d : ℕ} {f : Space d × Space d → ℂ} (hf : IsTest f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℝ × Space d, ‖density f z‖ ≤ B := by
  obtain ⟨K, M, hK, hM, hsupp, hbd⟩ := isTest_bounded hf
  refine ⟨M * (volume K).toReal, mul_nonneg hM ENNReal.toReal_nonneg, fun z => ?_⟩
  have hint : Integrable (K.indicator (fun _ : Space d => M)) :=
    (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne)
  calc ‖density f z‖
      ≤ ∫ v : Space d, ‖f (z.2 - z.1 • v, v)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v : Space d, K.indicator (fun _ => M) v := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hint ?_
        refine Filter.Eventually.of_forall fun v => ?_
        by_cases hv : v ∈ K
        · simp [Set.indicator_of_mem hv, hbd]
        · simp [Set.indicator_of_notMem hv, hsupp _ _ hv]
    _ = M * (volume K).toReal := by
        rw [integral_indicator hK.measurableSet, integral_const, smul_eq_mul,
          Measure.real_def, Measure.restrict_apply_univ, mul_comm]

theorem main : H1 → H2W → type_of% @OMA.S_arxiv_2606_29993_c2.main := by
  intro h1 h2 d p a hd hp ha hap b γ
  obtain ⟨C, hC0, hC⟩ := h2 d p a hd hp ha hap
  refine ⟨2 * C, by positivity, fun f hf => ?_⟩
  haveI : IsProbabilityMeasure (torusMeasure d) := ⟨torusMeasure_univ d⟩
  have hp0 : 0 < p := by linarith
  have hN_bound (N : ℕ) :
      positiveLp p (fun z => ENNReal.ofReal ‖density f z‖)
        (((volume : Measure ℝ).restrict (Icc (-(N : ℝ)) (N : ℝ))).prod (torusMeasure d)) ≤
      ENNReal.ofReal (2 * C) * weightedNorm a b γ f := by
    let LN := positiveLp p (fun z => ENNReal.ofReal ‖density f z‖)
      (((volume : Measure ℝ).restrict (Icc (-(N : ℝ)) (N : ℝ))).prod (torusMeasure d))
    by_cases hLN0 : LN = 0
    · change LN ≤ _
      rw [hLN0]; exact zero_le
    obtain ⟨B, hB0, hB⟩ := density_bounded hf
    have hLN_top : LN < ⊤ := by
      dsimp [LN, positiveLp]
      refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
      have hle : ∫⁻ z, ENNReal.ofReal ‖density f z‖ ^ p
            ∂(((volume : Measure ℝ).restrict (Icc (-(N : ℝ)) (N : ℝ))).prod (torusMeasure d)) ≤
          ENNReal.ofReal (B ^ p) * (((volume : Measure ℝ).restrict (Icc (-(N : ℝ)) (N : ℝ))).prod (torusMeasure d)) univ := by
        calc _ ≤ ∫⁻ _z, ENNReal.ofReal (B ^ p)
                ∂(((volume : Measure ℝ).restrict (Icc (-(N : ℝ)) (N : ℝ))).prod (torusMeasure d)) := by
              refine lintegral_mono fun z => ?_
              rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
              exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (hB z) hp0.le)
          _ = _ := lintegral_const _
      refine (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)).ne
      rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Icc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by rw [torusMeasure_univ]; exact ENNReal.one_lt_top)
    by_cases hW_top : weightedNorm a b γ f = ⊤
    · rw [hW_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
      exact le_top
    have h_eps (ε : ℝ≥0) (hε : 0 < ε) :
        LN ^ p ≤ ENNReal.ofReal (2 * C) * weightedNorm a b γ f * LN ^ (p - 1) + (ε : ℝ≥0∞) := by
      obtain ⟨s, g, hs0, hg_in, hg_pair⟩ := h1 d p a hd hp ha hap f hf N (ε : ℝ) hε
      have h2_bd := hC s g hs0
      calc LN ^ p
          ≤ ENNReal.ofReal (ε : ℝ) + weightedNorm a b γ f *
              positiveLp (a / (a - 1)) (fun v : Space d =>
                let r := Real.sqrt (∑ i, v i ^ 2)
                positiveLp (b / (b - 1)) (fun x => ENNReal.ofReal (r ^ (-γ) *
                  ‖∑ k ∈ s, 𝓕 (g k) (-projection k v) * character k x‖)) (torusMeasure d)) volume := hg_pair
        _ ≤ ENNReal.ofReal (ε : ℝ) + weightedNorm a b γ f * (ENNReal.ofReal C * (2 * LN ^ (p - 1))) :=
            add_le_add le_rfl (mul_le_mul' le_rfl (h2_bd.trans (mul_le_mul' le_rfl hg_in)))
        _ = ENNReal.ofReal (2 * C) * weightedNorm a b γ f * LN ^ (p - 1) + (ε : ℝ≥0∞) := by
            rw [add_comm, show ENNReal.ofReal (ε : ℝ) = (ε : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal]
            congr 1
            rw [show (2 * C : ℝ) = C * 2 by ring, ENNReal.ofReal_mul hC0.le, ENNReal.ofReal_ofNat]
            ring
    have h_lim : LN ^ p ≤ ENNReal.ofReal (2 * C) * weightedNorm a b γ f * LN ^ (p - 1) :=
      ENNReal.le_of_forall_pos_le_add fun ε hε _ => h_eps ε hε
    have hLNp1_pos : LN ^ (p - 1) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hLN0) hLN_top.ne).ne'
    have hLNp1_top : LN ^ (p - 1) ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by linarith) hLN_top.ne).ne
    have hsplit : LN ^ p = LN * LN ^ (p - 1) := by
      conv_lhs => rw [show p = 1 + (p - 1) by ring, ENNReal.rpow_add 1 (p - 1) hLN0 hLN_top.ne, ENNReal.rpow_one]
    rw [hsplit] at h_lim
    have hmul := mul_le_mul' h_lim (le_refl (LN ^ (p - 1))⁻¹)
    rwa [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hLNp1_pos hLNp1_top, mul_one, mul_one] at hmul
  unfold positiveLp
  have hsup : (∫⁻ z : ℝ × Space d, ENNReal.ofReal ‖density f z‖ ^ p
      ∂((volume : Measure ℝ).prod (torusMeasure d))) =
      ⨆ N : ℕ, ∫⁻ z : ℝ × Space d, ENNReal.ofReal ‖density f z‖ ^ p
        ∂(((volume : Measure ℝ).restrict (Icc (-(N : ℝ)) (N : ℝ))).prod (torusMeasure d)) := by
    have heq (N : ℕ) :
        (∫⁻ z : ℝ × Space d, ENNReal.ofReal ‖density f z‖ ^ p
          ∂(((volume : Measure ℝ).restrict (Icc (-(N : ℝ)) (N : ℝ))).prod (torusMeasure d))) =
        ∫⁻ z : ℝ × Space d, (Icc (-(N : ℝ)) (N : ℝ) ×ˢ (univ : Set (Space d))).indicator
          (fun z => ENNReal.ofReal ‖density f z‖ ^ p) z
          ∂((volume : Measure ℝ).prod (torusMeasure d)) := by
      rw [← Measure.restrict_univ (μ := torusMeasure d), Measure.prod_restrict, Measure.restrict_univ,
        lintegral_indicator (measurableSet_Icc.prod MeasurableSet.univ)]
    simp_rw [heq]
    have hmeas (N : ℕ) : Measurable (fun z : ℝ × Space d =>
        (Icc (-(N : ℝ)) (N : ℝ) ×ˢ (univ : Set (Space d))).indicator
          (fun z => ENNReal.ofReal ‖density f z‖ ^ p) z) :=
      Measurable.indicator ((ENNReal.continuous_ofReal.measurable.comp (density_continuous hf).norm.measurable).pow_const p)
        (measurableSet_Icc.prod MeasurableSet.univ)
    have hmono : Monotone (fun N : ℕ => fun z : ℝ × Space d =>
        (Icc (-(N : ℝ)) (N : ℝ) ×ˢ (univ : Set (Space d))).indicator
          (fun z => ENNReal.ofReal ‖density f z‖ ^ p) z) := by
      intro m n hmn z
      by_cases hz : z ∈ Icc (-(m : ℝ)) (m : ℝ) ×ˢ (univ : Set (Space d))
      · have hz' : z ∈ Icc (-(n : ℝ)) (n : ℝ) ×ˢ (univ : Set (Space d)) := by
          simp only [mem_prod, mem_univ, and_true, mem_Icc] at hz ⊢
          have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
          exact ⟨by linarith, by linarith⟩
        simp only [Set.indicator_of_mem hz, Set.indicator_of_mem hz', le_rfl]
      · simp only [Set.indicator_of_notMem hz, zero_le]
    rw [← lintegral_iSup hmeas hmono]
    refine lintegral_congr fun z => ?_
    obtain ⟨N, hN⟩ := exists_nat_ge |z.1|
    have hz : z ∈ Icc (-(N : ℝ)) (N : ℝ) ×ˢ (univ : Set (Space d)) := by
      simp only [mem_prod, mem_univ, and_true, mem_Icc]
      rw [abs_le] at hN
      exact hN
    refine le_antisymm ?_ ?_
    · exact le_iSup_of_le N (by simp only [Set.indicator_of_mem hz, le_rfl])
    · refine iSup_le fun m => ?_
      by_cases hm : z ∈ Icc (-(m : ℝ)) (m : ℝ) ×ˢ (univ : Set (Space d))
      · simp only [Set.indicator_of_mem hm, le_rfl]
      · simp only [Set.indicator_of_notMem hm, zero_le]
  rw [hsup]
  have hsup_le : (⨆ N : ℕ, ∫⁻ z : ℝ × Space d, ENNReal.ofReal ‖density f z‖ ^ p
      ∂(((volume : Measure ℝ).restrict (Icc (-(N : ℝ)) (N : ℝ))).prod (torusMeasure d))) ≤
      (ENNReal.ofReal (2 * C) * weightedNorm a b γ f) ^ p := by
    refine iSup_le fun N => ?_
    have hpow := ENNReal.rpow_le_rpow (hN_bound N) hp0.le
    dsimp [positiveLp] at hpow
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
  calc (⨆ N : ℕ, ∫⁻ z : ℝ × Space d, ENNReal.ofReal ‖density f z‖ ^ p
          ∂(((volume : Measure ℝ).restrict (Icc (-(N : ℝ)) (N : ℝ))).prod (torusMeasure d))) ^ (1 / p)
      ≤ ((ENNReal.ofReal (2 * C) * weightedNorm a b γ f) ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hsup_le (by positivity)
    _ = ENNReal.ofReal (2 * C) * weightedNorm a b γ f := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]


end OMA.P_arxiv_2606_29993_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_29993_c2.main :=
  OMA.P_arxiv_2606_29993_c2.main OMA.P_arxiv_2606_29993_c2_Duality.H1_duality_approx (H3_main H2_main)
