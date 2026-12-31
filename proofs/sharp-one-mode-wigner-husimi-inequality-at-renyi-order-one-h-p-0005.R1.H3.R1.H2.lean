import OMAReductions.R_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005_R1_H3_R1
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set

-- Problem: sharp-one-mode-wigner-husimi-inequality-at-renyi-order-one-h-p-0005.R1.H3.R1.H2
-- Proves Hudson's theorem in 1D: any normalized L^2 wavefunction with everywhere nonnegative
-- Wigner function is a.e. equal to a complex Gaussian c * exp(-a * t^2 + b * t) with a.re > 0.
-- Credit: @knewberg

open MeasureTheory Filter Set Metric
open scoped ComplexConjugate Topology FourierTransform RealInnerProductSpace
open OMA.S_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005

/-! ### Section 1: 1D Fourier uniqueness for `L^1` functions -/

private lemma h_ae_eq_zero_of_fourier_eq_zero {k : ℝ → ℂ} (hk_int : Integrable k volume)
    (hFk_zero : ∀ u : ℝ, 𝓕 k u = 0) :
    k =ᵐ[volume] 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hconv_zero : ∀ (c : ℝ), 0 < c → ∀ v : ℝ,
      (∫ w : ℝ, ((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
        Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖v - w‖ : ℂ) ^ 2)) • k w) = 0 := by
    intro c hc v
    have hc_inv_pos : 0 < c⁻¹ := inv_pos.mpr hc
    have hJ : Integrable (fun u : ℝ =>
        Complex.exp (-(c⁻¹ : ℂ) * (‖u‖ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (⟪v, u⟫ : ℂ))) volume :=
      GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (by simpa using hc_inv_pos) _ _
    have hflip :
        (∫ w : ℝ,
          𝓕 (fun u : ℝ => Complex.exp (-(c⁻¹ : ℂ) * (‖u‖ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (⟪v, u⟫ : ℂ))) w • k w) =
        ∫ u : ℝ, Complex.exp (-(c⁻¹ : ℂ) * (‖u‖ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (⟪v, u⟫ : ℂ)) • 𝓕 k u := by
      simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
        Real.continuous_fourierChar continuous_inner hJ hk_int)
    have hzero_lhs :
        (∫ u : ℝ, Complex.exp (-(c⁻¹ : ℂ) * (‖u‖ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (⟪v, u⟫ : ℂ)) •
          𝓕 k u) = 0 := by
      simp_rw [hFk_zero, smul_zero, integral_zero]
    have hpt : ∀ w : ℝ,
        𝓕 (fun u : ℝ => Complex.exp (-(c⁻¹ : ℂ) * (‖u‖ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (⟪v, u⟫ : ℂ))) w =
        (Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
          Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖v - w‖ : ℂ) ^ 2) := by
      intro w
      rw [fourier_gaussian_innerProductSpace' (by simpa using hc_inv_pos)]
      congr 1
      · simp
      · congr 1; simp; ring
    have hEq : (∫ w : ℝ,
        ((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
          Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖v - w‖ : ℂ) ^ 2)) • k w) =
        ∫ u : ℝ, Complex.exp (-(c⁻¹ : ℂ) * (‖u‖ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (⟪v, u⟫ : ℂ)) •
          𝓕 k u := by
      simp_rw [← hpt]
      exact hflip
    rw [hEq, hzero_lhs]
  have hK_zero : ∀ K : Set ℝ, IsCompact K → (∫ w in K, k w) = 0 := by
    intro K hK
    by_cases hKne : K.Nonempty
    · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
      have hR_nn : 0 ≤ max R 0 := le_max_right R 0
      set R0 : ℝ := max R 0
      let η : ℕ → ℝ → ℂ := fun n v => ((max (0 : ℝ) (1 - ((n + 1 : ℕ) : ℝ) * Metric.infDist v K) : ℝ) : ℂ)
      have hη_cont : ∀ n : ℕ, Continuous (η n) := fun n => by
        unfold η
        exact Complex.continuous_ofReal.comp
          (continuous_const.max (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt K))))
      have hη_norm_le : ∀ n : ℕ, ∀ v : ℝ, ‖η n v‖ ≤ 1 := by
        intro n v
        dsimp only [η]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
        apply max_le zero_le_one
        have hd : 0 ≤ Metric.infDist v K := Metric.infDist_nonneg
        have hn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
        nlinarith
      have hη_supp : ∀ n : ℕ, ∀ v : ℝ, R0 + 1 < |v| → η n v = 0 := by
        intro n v hv
        dsimp only [η]
        have hinf : 1 ≤ Metric.infDist v K := by
          rw [Metric.le_infDist hKne]
          intro y hy
          have hyR : |y| ≤ R0 := by
            have h1 : dist y 0 ≤ R := Metric.mem_closedBall.mp (hR hy)
            rw [Real.dist_eq, sub_zero] at h1
            exact h1.trans (le_max_left R 0)
          rw [Real.dist_eq]
          have htri : |v| - |y| ≤ |v - y| := abs_sub_abs_le_abs_sub v y
          linarith
        have hle0 : 1 - ((n + 1 : ℕ) : ℝ) * Metric.infDist v K ≤ 0 := by
          have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
          nlinarith
        rw [max_eq_left hle0, Complex.ofReal_zero]
      have hη_int : ∀ n : ℕ, Integrable (η n) volume := by
        intro n
        have hdom : Integrable ((Icc (-(R0 + 1)) (R0 + 1)).indicator (fun _ : ℝ => (1 : ℝ))) volume := by
          rw [integrable_indicator_iff measurableSet_Icc]
          exact integrableOn_const (by simp)
        refine hdom.mono' (hη_cont n).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
        by_cases hv : v ∈ Icc (-(R0 + 1)) (R0 + 1)
        · rw [Set.indicator_of_mem hv]; exact hη_norm_le n v
        · rw [Set.indicator_of_notMem hv]
          have hgt : R0 + 1 < |v| := by
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hv
            rcases hv with hlt | hgt
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          rw [hη_supp n v hgt, norm_zero]
      have hη_k_zero : ∀ n : ℕ, (∫ w : ℝ, η n w * k w) = 0 := by
        intro n
        have hGc_norm : ∀ (c : ℝ), 0 < c → ∀ v w : ℝ,
            ‖(Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
              Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖v - w‖ : ℂ) ^ 2)‖ =
            Real.sqrt (Real.pi * c) * Real.exp (-(Real.pi ^ 2 * c) * (v - w) ^ 2) := by
          intro c hc v w
          have hfr : (Module.finrank ℝ ℝ : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) := by simp
          rw [hfr, norm_mul, ← Complex.ofReal_mul, ← Complex.ofReal_cpow (by positivity),
            Complex.norm_real, Real.norm_eq_abs, ← Real.sqrt_eq_rpow,
            abs_of_pos (Real.sqrt_pos.mpr (by positivity)), Complex.norm_exp]
          congr 2
          have hcast : -(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖v - w‖ : ℂ) ^ 2 =
              ((-(Real.pi ^ 2 * c) * (v - w) ^ 2 : ℝ) : ℂ) := by
            rw [Real.norm_eq_abs, ← Complex.ofReal_pow |v - w|, sq_abs]; push_cast; ring
          rw [hcast, Complex.ofReal_re]
        have hGc_int : ∀ (c : ℝ), 0 < c → ∀ w : ℝ,
            (∫ v : ℝ, Real.sqrt (Real.pi * c) * Real.exp (-(Real.pi ^ 2 * c) * (v - w) ^ 2)) = 1 := by
          intro c hc w
          rw [integral_const_mul,
            integral_sub_right_eq_self (fun s : ℝ => Real.exp (-(Real.pi ^ 2 * c) * s ^ 2)) w,
            integral_gaussian (Real.pi ^ 2 * c), ← Real.sqrt_mul (by positivity)]
          have h1 : Real.pi * c * (Real.pi / (Real.pi ^ 2 * c)) = 1 := by field_simp
          rw [h1, Real.sqrt_one]
        have hswap : ∀ c : ℝ, 0 < c →
            (∫ w : ℝ, k w *
              (∫ v : ℝ, ((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖w - v‖ : ℂ) ^ 2)) • η n v)) = 0 := by
          intro c hc
          have hpair_int : Integrable (fun p : ℝ × ℝ =>
              η n p.1 * (((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖p.1 - p.2‖ : ℂ) ^ 2)) • k p.2))
              (volume.prod volume) := by
            have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ =>
                η n p.1 * (((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                  Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖p.1 - p.2‖ : ℂ) ^ 2)) • k p.2))
                (volume.prod volume) := by
              have h1 : Continuous (fun p : ℝ × ℝ => η n p.1) := (hη_cont n).comp continuous_fst
              have h2 : Continuous (fun p : ℝ × ℝ =>
                  (Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                    Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖p.1 - p.2‖ : ℂ) ^ 2)) := by
                have hnorm_c : Continuous (fun p : ℝ × ℝ => (‖p.1 - p.2‖ : ℂ)) :=
                  Complex.continuous_ofReal.comp (continuous_norm.comp (continuous_fst.sub continuous_snd))
                exact continuous_const.mul (Complex.continuous_exp.comp
                  (continuous_const.mul (hnorm_c.pow 2)))
              exact h1.aestronglyMeasurable.mul (h2.aestronglyMeasurable.smul hk_int.aestronglyMeasurable.comp_snd)
            refine ⟨hmeas, ?_⟩
            rw [HasFiniteIntegral]
            have hle : ∀ p : ℝ × ℝ,
                ‖η n p.1 * (((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                  Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖p.1 - p.2‖ : ℂ) ^ 2)) • k p.2)‖ₑ ≤
                ENNReal.ofReal ((Real.sqrt (Real.pi * c) * Real.exp (-(Real.pi ^ 2 * c) * (p.1 - p.2) ^ 2)) * ‖k p.2‖) := by
              intro p
              rw [← ofReal_norm]
              apply ENNReal.ofReal_le_ofReal
              rw [norm_mul, norm_smul, hGc_norm c hc p.1 p.2]
              have h1 := hη_norm_le n p.1
              have hnn : 0 ≤ Real.sqrt (Real.pi * c) * Real.exp (-(Real.pi ^ 2 * c) * (p.1 - p.2) ^ 2) * ‖k p.2‖ := by
                positivity
              nlinarith
            refine lt_of_le_of_lt (lintegral_mono hle) ?_
            have hm_rhs : AEMeasurable (fun p : ℝ × ℝ =>
                ENNReal.ofReal ((Real.sqrt (Real.pi * c) * Real.exp (-(Real.pi ^ 2 * c) * (p.1 - p.2) ^ 2)) * ‖k p.2‖))
                (volume.prod volume) := by
              have hc' : Continuous (fun p : ℝ × ℝ =>
                  Real.sqrt (Real.pi * c) * Real.exp (-(Real.pi ^ 2 * c) * (p.1 - p.2) ^ 2)) := by fun_prop
              exact (hc'.measurable.aemeasurable.mul hk_int.aestronglyMeasurable.norm.aemeasurable.comp_snd).ennreal_ofReal
            rw [lintegral_prod_symm _ hm_rhs]
            have hinner : ∀ w : ℝ,
                (∫⁻ v : ℝ, ENNReal.ofReal ((Real.sqrt (Real.pi * c) *
                  Real.exp (-(Real.pi ^ 2 * c) * (v - w) ^ 2)) * ‖k w‖)) = ENNReal.ofReal ‖k w‖ := by
              intro w
              have hint_v : Integrable (fun v : ℝ =>
                  (Real.sqrt (Real.pi * c) * Real.exp (-(Real.pi ^ 2 * c) * (v - w) ^ 2)) * ‖k w‖) volume := by
                have hg0 : Integrable (fun v : ℝ => Real.exp (-(Real.pi ^ 2 * c) * (v - w) ^ 2)) volume := by
                  simpa [sub_eq_add_neg] using
                    (integrable_exp_neg_mul_sq (by positivity : 0 < Real.pi ^ 2 * c)).comp_sub_right w
                exact (hg0.const_mul _).mul_const _
              rw [← ofReal_integral_eq_lintegral_ofReal hint_v (Eventually.of_forall fun _ => by positivity),
                integral_mul_const, hGc_int c hc w, one_mul]
            simp_rw [hinner]
            rw [← ofReal_integral_eq_lintegral_ofReal hk_int.norm (Eventually.of_forall fun _ => norm_nonneg _)]
            exact ENNReal.ofReal_lt_top
          have h0_v : (∫ v : ℝ, ∫ w : ℝ,
              η n v * (((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖v - w‖ : ℂ) ^ 2)) • k w)) = 0 := by
            have hinner0 : ∀ v : ℝ,
                (∫ w : ℝ, η n v * (((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                  Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖v - w‖ : ℂ) ^ 2)) • k w)) = 0 := by
              intro v
              rw [integral_const_mul, hconv_zero c hc v, mul_zero]
            simp_rw [hinner0, integral_zero]
          rw [integral_integral_swap hpair_int] at h0_v
          have hrearr : (fun w : ℝ => ∫ v : ℝ,
              η n v * (((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖v - w‖ : ℂ) ^ 2)) • k w)) =
              fun w : ℝ => k w * (∫ v : ℝ, ((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖w - v‖ : ℂ) ^ 2)) • η n v) := by
            ext w
            rw [← integral_const_mul]
            congr 1; ext v
            rw [norm_sub_rev v w, smul_eq_mul, smul_eq_mul]
            ring
          rwa [hrearr] at h0_v
        have htend : Tendsto (fun c : ℝ =>
            ∫ w : ℝ, k w *
              (∫ v : ℝ, ((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖w - v‖ : ℂ) ^ 2)) • η n v))
            atTop (𝓝 (∫ w : ℝ, k w * η n w)) := by
          refine tendsto_integral_filter_of_dominated_convergence (fun w => ‖k w‖) ?_ ?_ hk_int.norm ?_
          · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
            have hc' : 0 < c := hc
            have hcont_c : Continuous (fun w : ℝ =>
                ∫ v : ℝ, ((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                  Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖w - v‖ : ℂ) ^ 2)) • η n v) := by
              refine continuous_of_dominated (bound := fun v : ℝ => Real.sqrt (Real.pi * c) * ‖η n v‖) ?_ ?_ ?_ ?_
              · intro w
                have hc1 : Continuous (fun v : ℝ =>
                    ((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                      Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖w - v‖ : ℂ) ^ 2)) • η n v) := by
                  have hnorm_c : Continuous (fun v : ℝ => (‖w - v‖ : ℂ)) :=
                    Complex.continuous_ofReal.comp (continuous_norm.comp (continuous_const.sub continuous_id))
                  exact (continuous_const.mul (Complex.continuous_exp.comp
                    (continuous_const.mul (hnorm_c.pow 2)))).smul (hη_cont n)
                exact hc1.aestronglyMeasurable
              · intro w
                refine Eventually.of_forall fun v => ?_
                rw [norm_smul, hGc_norm c hc' w v]
                have hpc : 0 ≤ Real.pi ^ 2 * c := by positivity
                have hexp1 : Real.exp (-(Real.pi ^ 2 * c) * (w - v) ^ 2) ≤ 1 := by
                  rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg (w - v)]
                have hprod_nn : 0 ≤ Real.sqrt (Real.pi * c) * ‖η n v‖ := by positivity
                nlinarith
              · exact (hη_int n).norm.const_mul _
              · refine Eventually.of_forall fun v => ?_
                have hnorm_c : Continuous (fun w : ℝ => (‖w - v‖ : ℂ)) :=
                  Complex.continuous_ofReal.comp (continuous_norm.comp (continuous_id.sub continuous_const))
                exact (continuous_const.mul (Complex.continuous_exp.comp
                  (continuous_const.mul (hnorm_c.pow 2)))).smul continuous_const
            exact hk_int.aestronglyMeasurable.mul hcont_c.aestronglyMeasurable
          · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
            have hc' : 0 < c := hc
            refine Eventually.of_forall fun w => ?_
            rw [norm_mul]
            have hle1 : ‖∫ v : ℝ, ((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖w - v‖ : ℂ) ^ 2)) • η n v‖ ≤ 1 := by
              have hint_b : Integrable (fun v : ℝ =>
                  Real.sqrt (Real.pi * c) * Real.exp (-(Real.pi ^ 2 * c) * (v - w) ^ 2)) volume := by
                have hg0 : Integrable (fun v : ℝ => Real.exp (-(Real.pi ^ 2 * c) * (v - w) ^ 2)) volume := by
                  simpa [sub_eq_add_neg] using
                    (integrable_exp_neg_mul_sq (by positivity : 0 < Real.pi ^ 2 * c)).comp_sub_right w
                exact hg0.const_mul _
              calc
                ‖∫ v : ℝ, ((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                    Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖w - v‖ : ℂ) ^ 2)) • η n v‖
                    ≤ ∫ v : ℝ, ‖((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                        Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖w - v‖ : ℂ) ^ 2)) • η n v‖ :=
                      norm_integral_le_integral_norm _
                _ ≤ ∫ v : ℝ, Real.sqrt (Real.pi * c) * Real.exp (-(Real.pi ^ 2 * c) * (v - w) ^ 2) := by
                      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hint_b
                        (Eventually.of_forall fun v => ?_)
                      dsimp only
                      rw [norm_smul, hGc_norm c hc' w v]
                      have hsq : (w - v) ^ 2 = (v - w) ^ 2 := by ring
                      rw [hsq]
                      have h1 := hη_norm_le n v
                      have hpos_g : 0 ≤ Real.sqrt (Real.pi * c) * Real.exp (-(Real.pi ^ 2 * c) * (v - w) ^ 2) := by
                        positivity
                      nlinarith
                _ = 1 := hGc_int c hc' w
            nlinarith [norm_nonneg (k w)]
          · refine Eventually.of_forall fun w => ?_
            have ht := Real.tendsto_integral_gaussian_smul' (hη_int n) (hη_cont n).continuousAt (v := w)
            exact tendsto_const_nhds.mul ht
        have htend0 : Tendsto (fun c : ℝ =>
            ∫ w : ℝ, k w *
              (∫ v : ℝ, ((Real.pi * c : ℂ) ^ (Module.finrank ℝ ℝ / 2 : ℂ) *
                Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖w - v‖ : ℂ) ^ 2)) • η n v))
            atTop (𝓝 0) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
          exact (hswap c hc).symm
        have heq0 : (∫ w : ℝ, k w * η n w) = 0 := tendsto_nhds_unique htend htend0
        have hcomm : (fun w : ℝ => η n w * k w) = fun w : ℝ => k w * η n w := by ext w; ring
        rw [hcomm, heq0]
      have htend_K : Tendsto (fun n : ℕ => ∫ w : ℝ, η n w * k w) atTop
          (𝓝 (∫ w : ℝ, K.indicator k w)) := by
        refine tendsto_integral_of_dominated_convergence (fun w => ‖k w‖) ?_ hk_int.norm ?_ ?_
        · intro n
          exact (hη_cont n).aestronglyMeasurable.mul hk_int.aestronglyMeasurable
        · intro n
          refine Eventually.of_forall fun w => ?_
          rw [norm_mul]
          nlinarith [hη_norm_le n w, norm_nonneg (k w)]
        · refine Eventually.of_forall fun w => ?_
          by_cases hw : w ∈ K
          · rw [Set.indicator_of_mem hw]
            have hconst : ∀ n : ℕ, η n w * k w = k w := by
              intro n
              dsimp only [η]
              rw [Metric.infDist_zero_of_mem hw, mul_zero, sub_zero, max_eq_right zero_le_one,
                Complex.ofReal_one, one_mul]
            simp_rw [hconst]
            exact tendsto_const_nhds
          · rw [Set.indicator_of_notMem hw]
            have hd_pos : 0 < Metric.infDist w K := (hK.isClosed.notMem_iff_infDist_pos hKne).mp hw
            obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist w K)
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [Ici_mem_atTop N] with n hn
            dsimp only [η]
            have hn_gt : 1 / Metric.infDist w K < ((n + 1 : ℕ) : ℝ) := by
              have h1 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              push_cast; linarith
            have hmul_gt : 1 < ((n + 1 : ℕ) : ℝ) * Metric.infDist w K := (div_lt_iff₀ hd_pos).mp hn_gt
            rw [max_eq_left (by linarith), Complex.ofReal_zero, zero_mul]
      have htend_K0 : Tendsto (fun n : ℕ => ∫ w : ℝ, η n w * k w) atTop (𝓝 0) := by
        simp_rw [hη_k_zero]; exact tendsto_const_nhds
      have hset : (∫ w : ℝ, K.indicator k w) = 0 := tendsto_nhds_unique htend_K htend_K0
      rwa [integral_indicator hK.measurableSet] at hset
    · rw [Set.not_nonempty_iff_eq_empty.mp hKne, setIntegral_empty]
  exact ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero hk_int hK_zero

/-! ### Section 2: Entire Gaussian-windowed Laplace transform `h_F` -/

private noncomputable def h_F (ψ : Wavefunction) (z : ℂ) : ℂ :=
  ∫ t : ℝ, ψ t * Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2 + z * (t : ℂ))

private lemma h_rpow_neg_quarter_sq :
    (Real.rpow Real.pi (-(1 : ℝ) / 4)) ^ 2 = (Real.sqrt Real.pi)⁻¹ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  change (Real.pi ^ (-(1 : ℝ) / 4)) ^ 2 = (Real.sqrt Real.pi)⁻¹
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpi.le]
  norm_num
  rw [Real.rpow_neg hpi.le, Real.sqrt_eq_rpow]

private lemma h_rpow_quarter_sq :
    (Real.rpow Real.pi ((1 : ℝ) / 4)) ^ 2 = Real.sqrt Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  change (Real.pi ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt Real.pi
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpi.le]
  norm_num
  rw [Real.sqrt_eq_rpow]

private lemma h_exp_kernel_norm (z : ℂ) (t : ℝ) :
    ‖Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2 + z * (t : ℂ))‖ =
      Real.exp (-(t ^ 2) / 2 + z.re * t) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.add_re, Complex.mul_re, sq]
  ring

private lemma h_exp_kernel_norm_sq (z : ℂ) (t : ℝ) :
    ‖Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2 + z * (t : ℂ))‖ ^ 2 =
      Real.exp (z.re ^ 2) * Real.exp (-((t - z.re) ^ 2)) := by
  rw [h_exp_kernel_norm, sq, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

private lemma h_integrable_exp_shift_sq (a : ℝ) :
    Integrable (fun t : ℝ => Real.exp (-((t - a) ^ 2))) volume := by
  have h0 : Integrable (fun t : ℝ => Real.exp (-(t ^ 2))) volume := by
    simpa using integrable_exp_neg_mul_sq zero_lt_one
  simpa [sub_eq_add_neg] using h0.comp_sub_right a

private lemma h_integrable_kernel {ψ : Wavefunction} (hψ : MemLp ψ 2 volume) (z : ℂ) :
    Integrable (fun t : ℝ => ψ t * Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2 + z * (t : ℂ))) volume := by
  have hψ2 : Integrable (fun t : ℝ => ‖ψ t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hψ.aestronglyMeasurable).1 hψ
  have hg : Integrable (fun t : ℝ => Real.exp (z.re ^ 2) * Real.exp (-((t - z.re) ^ 2))) volume :=
    (h_integrable_exp_shift_sq z.re).const_mul _
  refine ((hψ2.add hg).div_const 2).mono'
    (hψ.aestronglyMeasurable.mul
      (by fun_prop : Continuous fun t : ℝ => Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2 + z * (t : ℂ))).aestronglyMeasurable)
    (Eventually.of_forall fun t => ?_)
  dsimp only [Pi.add_apply]
  rw [norm_mul, ← h_exp_kernel_norm_sq z t]
  nlinarith [sq_nonneg (‖ψ t‖ - ‖Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2 + z * (t : ℂ))‖)]

private lemma h_F_norm_le {ψ : Wavefunction} (hψ : IsWavefunction ψ) (z : ℂ) :
    ‖h_F ψ z‖ ≤ Real.rpow Real.pi ((1 : ℝ) / 4) * Real.exp (‖z‖ ^ 2 / 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set S : ℝ := Real.rpow Real.pi ((1 : ℝ) / 4) * Real.exp (z.re ^ 2 / 2)
  have hS_pos : 0 < S := mul_pos (Real.rpow_pos_of_pos hpi _) (Real.exp_pos _)
  have hS_sq : S ^ 2 = Real.sqrt Real.pi * Real.exp (z.re ^ 2) := by
    dsimp only [S]
    rw [mul_pow, h_rpow_quarter_sq, sq, ← Real.exp_add]
    congr 2; ring
  have hψ2 : Integrable (fun t : ℝ => ‖ψ t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hψ.1.aestronglyMeasurable).1 hψ.1
  have hψ2_val : (∫ t : ℝ, ‖ψ t‖ ^ 2) = 1 := by
    have heq : (fun t : ℝ => ‖ψ t‖ ^ 2) = fun t : ℝ => Complex.normSq (ψ t) := by
      ext t; exact (Complex.normSq_eq_norm_sq (ψ t)).symm
    rw [heq]; exact hψ.2
  have hg_int : Integrable (fun t : ℝ => Real.exp (z.re ^ 2) * Real.exp (-((t - z.re) ^ 2))) volume :=
    (h_integrable_exp_shift_sq z.re).const_mul _
  have hg_val : (∫ t : ℝ, Real.exp (z.re ^ 2) * Real.exp (-((t - z.re) ^ 2))) = S ^ 2 := by
    rw [integral_const_mul,
      integral_sub_right_eq_self (fun t : ℝ => Real.exp (-(t ^ 2))) z.re]
    have hgauss : (∫ t : ℝ, Real.exp (-(t ^ 2))) = Real.sqrt Real.pi := by
      simpa using integral_gaussian (1 : ℝ)
    rw [hgauss, hS_sq, mul_comm]
  have hdom_int : Integrable (fun t : ℝ =>
      (S * ‖ψ t‖ ^ 2 + S⁻¹ * (Real.exp (z.re ^ 2) * Real.exp (-((t - z.re) ^ 2)))) / 2) volume :=
    ((hψ2.const_mul S).add (hg_int.const_mul S⁻¹)).div_const 2
  have hle_S : ‖h_F ψ z‖ ≤ S := by
    calc
      ‖h_F ψ z‖ ≤ ∫ t : ℝ, ‖ψ t * Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2 + z * (t : ℂ))‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, (S * ‖ψ t‖ ^ 2 + S⁻¹ * (Real.exp (z.re ^ 2) * Real.exp (-((t - z.re) ^ 2)))) / 2 := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hdom_int
          (Eventually.of_forall fun t => ?_)
        dsimp only
        rw [norm_mul, ← h_exp_kernel_norm_sq z t]
        have hsq : 0 ≤ (S * ‖ψ t‖ - ‖Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2 + z * (t : ℂ))‖) ^ 2 :=
          sq_nonneg _
        have hS_ne : S ≠ 0 := hS_pos.ne'
        have hmul : 2 * S * (‖ψ t‖ * ‖Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2 + z * (t : ℂ))‖) ≤
            S ^ 2 * ‖ψ t‖ ^ 2 + ‖Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2 + z * (t : ℂ))‖ ^ 2 := by
          nlinarith
        have hdiv := (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * S)).mpr hmul
        have hl : 2 * S * (‖ψ t‖ * ‖Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2 + z * (t : ℂ))‖) / (2 * S) =
            ‖ψ t‖ * ‖Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2 + z * (t : ℂ))‖ := by
          field_simp [hS_ne]
        have hr : (S ^ 2 * ‖ψ t‖ ^ 2 + ‖Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2 + z * (t : ℂ))‖ ^ 2) / (2 * S) =
            (S * ‖ψ t‖ ^ 2 + S⁻¹ * ‖Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2 + z * (t : ℂ))‖ ^ 2) / 2 := by
          field_simp [hS_ne]
        linarith
      _ = S := by
        rw [integral_div, integral_add (hψ2.const_mul S) (hg_int.const_mul S⁻¹),
          integral_const_mul, integral_const_mul, hψ2_val, hg_val]
        have hS_ne : S ≠ 0 := hS_pos.ne'
        field_simp [hS_ne]
        ring
  refine hle_S.trans ?_
  dsimp only [S]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hpi.le _)
  apply Real.exp_le_exp.mpr
  have habs : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have hsq : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [← sq_abs z.re]
    nlinarith [abs_nonneg z.re, norm_nonneg z]
  linarith

private lemma h_F_differentiable {ψ : Wavefunction} (hψ : MemLp ψ 2 volume) :
    Differentiable ℂ (h_F ψ) := by
  intro z₀
  set R : ℝ := ‖z₀‖ + 2
  have hψ2 : Integrable (fun t : ℝ => ‖ψ t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hψ.aestronglyMeasurable).1 hψ
  let bound : ℝ → ℝ := fun t =>
    (‖ψ t‖ ^ 2 + 2 * (Real.exp (R ^ 2) * Real.exp (-((t - R) ^ 2)) +
      Real.exp (R ^ 2) * Real.exp (-((t + R) ^ 2)))) / 2
  have hbound_int : Integrable bound volume := by
    have h1 : Integrable (fun t : ℝ => Real.exp (R ^ 2) * Real.exp (-((t - R) ^ 2))) volume :=
      (h_integrable_exp_shift_sq R).const_mul _
    have h2 : Integrable (fun t : ℝ => Real.exp (R ^ 2) * Real.exp (-((t + R) ^ 2))) volume := by
      simpa [sub_neg_eq_add] using (h_integrable_exp_shift_sq (-R)).const_mul (Real.exp (R ^ 2))
    exact (hψ2.add ((h1.add h2).const_mul 2)).div_const 2
  let F' : ℂ → ℝ → ℂ := fun z t =>
    ψ t * ((t : ℂ) * Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2 + z * (t : ℂ)))
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball z₀ 1)
    (F := fun z t => ψ t * Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2 + z * (t : ℂ)))
    (F' := F')
    (bound := bound)
    (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Eventually.of_forall fun z =>
      hψ.aestronglyMeasurable.mul
        (by fun_prop : Continuous fun t : ℝ => Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2 + z * (t : ℂ))).aestronglyMeasurable)
    (h_integrable_kernel hψ z₀)
    (hψ.aestronglyMeasurable.mul
      (by fun_prop : Continuous fun t : ℝ => (t : ℂ) * Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2 + z₀ * (t : ℂ))).aestronglyMeasurable)
    (Eventually.of_forall fun t z hz => ?_)
    hbound_int
    (Eventually.of_forall fun t z _ => ?_)
  · exact hderiv.2.differentiableAt
  · dsimp only [F', bound]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, h_exp_kernel_norm z t]
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have hdist : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have htri := norm_sub_norm_le z z₀
      linarith
    have hzre_le : z.re * t ≤ (‖z₀‖ + 1) * |t| := by
      calc
        z.re * t ≤ |z.re * t| := le_abs_self _
        _ = |z.re| * |t| := abs_mul _ _
        _ ≤ ‖z‖ * |t| := mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) (abs_nonneg t)
        _ ≤ (‖z₀‖ + 1) * |t| := mul_le_mul_of_nonneg_right hz_norm (abs_nonneg t)
    have ht_exp : |t| ≤ Real.exp |t| := by linarith [Real.add_one_le_exp |t|]
    have hprod_le : |t| * Real.exp (-(t ^ 2) / 2 + z.re * t) ≤
        Real.exp (-(t ^ 2) / 2 + R * t) + Real.exp (-(t ^ 2) / 2 - R * t) := by
      have h1 : |t| * Real.exp (-(t ^ 2) / 2 + z.re * t) ≤
          Real.exp |t| * Real.exp (-(t ^ 2) / 2 + (‖z₀‖ + 1) * |t|) := by
        apply mul_le_mul ht_exp (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (Real.exp_pos _).le
      rw [← Real.exp_add] at h1
      have h2 : |t| + (-(t ^ 2) / 2 + (‖z₀‖ + 1) * |t|) = -(t ^ 2) / 2 + R * |t| := by
        dsimp only [R]; ring
      rw [h2] at h1
      refine h1.trans ?_
      rcases le_or_gt 0 t with ht | ht
      · rw [abs_of_nonneg ht]; linarith [Real.exp_pos (-(t ^ 2) / 2 - R * t)]
      · rw [abs_of_neg ht]
        have heq : -(t ^ 2) / 2 + R * -t = -(t ^ 2) / 2 - R * t := by ring
        rw [heq]; linarith [Real.exp_pos (-(t ^ 2) / 2 + R * t)]
    have hsq_le : (|t| * Real.exp (-(t ^ 2) / 2 + z.re * t)) ^ 2 ≤
        2 * (Real.exp (R ^ 2) * Real.exp (-((t - R) ^ 2)) +
          Real.exp (R ^ 2) * Real.exp (-((t + R) ^ 2))) := by
      set u := Real.exp (-(t ^ 2) / 2 + R * t)
      set v := Real.exp (-(t ^ 2) / 2 - R * t)
      have hu2 : u ^ 2 = Real.exp (R ^ 2) * Real.exp (-((t - R) ^ 2)) := by
        dsimp only [u]; rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hv2 : v ^ 2 = Real.exp (R ^ 2) * Real.exp (-((t + R) ^ 2)) := by
        dsimp only [v]; rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hnn1 : 0 ≤ |t| * Real.exp (-(t ^ 2) / 2 + z.re * t) := by positivity
      have hsq1 : (|t| * Real.exp (-(t ^ 2) / 2 + z.re * t)) ^ 2 ≤ (u + v) ^ 2 := by
        nlinarith [Real.exp_pos (-(t ^ 2) / 2 + R * t), Real.exp_pos (-(t ^ 2) / 2 - R * t)]
      have hsq2 : (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u - v)]
      linarith
    nlinarith [sq_nonneg (‖ψ t‖ - |t| * Real.exp (-(t ^ 2) / 2 + z.re * t))]
  · dsimp only [F']
    have hlin : HasDerivAt (fun w : ℂ => -(1 / 2 : ℂ) * (t : ℂ) ^ 2 + w * (t : ℂ)) (t : ℂ) z := by
      simpa using ((hasDerivAt_id z).mul_const (t : ℂ)).const_add (-(1 / 2 : ℂ) * (t : ℂ) ^ 2)
    have hexp : HasDerivAt (fun w : ℂ => Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2 + w * (t : ℂ)))
        (Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2 + z * (t : ℂ)) * (t : ℂ)) z :=
      hlin.cexp
    simpa [mul_comm, mul_left_comm, mul_assoc] using hexp.const_mul (ψ t)

private lemma h_pureHusimi_eq_normSq_F (ψ : Wavefunction) (xp : PhaseSpace) :
    pureHusimi ψ xp =
      (2 * Real.pi * Real.sqrt Real.pi)⁻¹ * Real.exp (-(xp.1 ^ 2)) *
        Complex.normSq (h_F ψ ((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ))) := by
  unfold pureHusimi h_F
  have hpt : ∀ t : ℝ,
      conj (coherent xp t) * ψ t =
      (((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
        Complex.exp ((-(xp.1 ^ 2 / 2 : ℝ) : ℂ) + Complex.I * ((xp.2 * xp.1 / 2 : ℝ) : ℂ))) *
        (ψ t * Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2 + ((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ)) * (t : ℂ))) := by
    intro t
    unfold coherent
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
    have hexp :
        Complex.exp ((-((t - xp.1) ^ 2) / 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((xp.2 * (t - xp.1 / 2) : ℝ) : ℂ)) =
        Complex.exp ((-(xp.1 ^ 2 / 2 : ℝ) : ℂ) + Complex.I * ((xp.2 * xp.1 / 2 : ℝ) : ℂ)) *
          Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2 + ((xp.1 : ℂ) - Complex.I * (xp.2 : ℂ)) * (t : ℂ)) := by
      simp only [← Complex.exp_add]
      congr 1; push_cast; ring
    calc
      ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
          Complex.exp ((-((t - xp.1) ^ 2) / 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((xp.2 * (t - xp.1 / 2) : ℝ) : ℂ)) * ψ t
          = ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
            (Complex.exp ((-((t - xp.1) ^ 2) / 2 : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((xp.2 * (t - xp.1 / 2) : ℝ) : ℂ))) * ψ t := by ring
      _ = _ := by rw [hexp]; ring
  simp_rw [hpt]
  rw [integral_const_mul, map_mul, map_mul, Complex.normSq_ofReal, ← sq, h_rpow_neg_quarter_sq,
    Complex.normSq_eq_norm_sq (Complex.exp _), Complex.norm_exp, sq, ← Real.exp_add]
  have hre : ((-(xp.1 ^ 2 / 2 : ℝ) : ℂ) + Complex.I * ((xp.2 * xp.1 / 2 : ℝ) : ℂ)).re = -(xp.1 ^ 2 / 2) := by
    rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re]
    simp
  rw [hre]
  have hexp_sum : -(xp.1 ^ 2 / 2) + -(xp.1 ^ 2 / 2) = -(xp.1 ^ 2) := by ring
  rw [hexp_sum]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsq : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp [hpi, hsq]

/-! ### Section 3: Wigner–Husimi Gaussian convolution and zero-freeness of `h_F` -/

private lemma h_pureWigner_complex_eq {ψ : Wavefunction} (hψ : MemLp ψ 2 volume) (uv : PhaseSpace) :
    ((pureWigner ψ uv : ℝ) : ℂ) =
      ((Real.pi : ℂ)⁻¹) *
        ∫ y : ℝ, conj (ψ (uv.1 + y)) * ψ (uv.1 - y) *
          Complex.exp (Complex.I * ((2 * uv.2 * y : ℝ) : ℂ)) := by
  have hint : Integrable (fun y : ℝ =>
      conj (ψ (uv.1 + y)) * ψ (uv.1 - y) *
        Complex.exp (Complex.I * ((2 * uv.2 * y : ℝ) : ℂ))) volume := by
    have h1 : MemLp (fun y : ℝ => ψ (uv.1 + y)) 2 volume :=
      hψ.comp_measurePreserving (MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) uv.1)
    have h2 : MemLp (fun y : ℝ => ψ (uv.1 - y)) 2 volume :=
      hψ.comp_measurePreserving (Measure.measurePreserving_sub_left (volume : Measure ℝ) uv.1)
    have h1sq : Integrable (fun y : ℝ => ‖ψ (uv.1 + y)‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm h1.aestronglyMeasurable).1 h1
    have h2sq : Integrable (fun y : ℝ => ‖ψ (uv.1 - y)‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).1 h2
    refine ((h1sq.add h2sq).div_const 2).mono'
      (((Complex.continuous_conj.comp_aestronglyMeasurable h1.aestronglyMeasurable).mul
        h2.aestronglyMeasurable).mul
        (by fun_prop : Continuous fun y : ℝ => Complex.exp (Complex.I * ((2 * uv.2 * y : ℝ) : ℂ))).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    dsimp only [Pi.add_apply]
    rw [norm_mul, norm_mul, Complex.norm_conj, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    nlinarith [sq_nonneg (‖ψ (uv.1 + y)‖ - ‖ψ (uv.1 - y)‖)]
  set I : ℂ := ∫ y : ℝ, conj (ψ (uv.1 + y)) * ψ (uv.1 - y) *
      Complex.exp (Complex.I * ((2 * uv.2 * y : ℝ) : ℂ))
  have hconj_I : conj I = I := by
    have h1 : conj I = ∫ y : ℝ, conj (conj (ψ (uv.1 + y)) * ψ (uv.1 - y) *
        Complex.exp (Complex.I * ((2 * uv.2 * y : ℝ) : ℂ))) := by
      simpa [I] using (ContinuousLinearMap.integral_comp_comm Complex.conjCLE.toContinuousLinearMap hint).symm
    rw [h1, ← integral_neg_eq_self]
    congr 1; ext y
    simp only [map_mul, Complex.conj_conj, ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal]
    have hadd : uv.1 + -y = uv.1 - y := by ring
    have hsub : uv.1 - -y = uv.1 + y := by ring
    have hexp : -Complex.I * ((2 * uv.2 * -y : ℝ) : ℂ) = Complex.I * ((2 * uv.2 * y : ℝ) : ℂ) := by
      push_cast; ring
    rw [hadd, hsub, hexp]
    ring
  have hIre : ((I.re : ℝ) : ℂ) = I := by
    apply Complex.ext
    · simp
    · have him := congrArg Complex.im hconj_I
      simp only [Complex.conj_im] at him
      simp only [Complex.ofReal_im]
      linarith
  unfold pureWigner
  change (((I.re / Real.pi : ℝ) : ℂ)) = (Real.pi : ℂ)⁻¹ * I
  rw [Complex.ofReal_div, hIre, div_eq_inv_mul]

private lemma h_pureHusimi_eq_wigner_conv {ψ : Wavefunction} (hψ : MemLp ψ 2 volume) (xp : PhaseSpace) :
    Integrable (fun uv : PhaseSpace =>
        pureWigner ψ uv * Real.exp (-((uv.1 - xp.1) ^ 2 + (uv.2 - xp.2) ^ 2))) volume ∧
      pureHusimi ψ xp =
        (∫ uv : PhaseSpace,
          pureWigner ψ uv * Real.exp (-((uv.1 - xp.1) ^ 2 + (uv.2 - xp.2) ^ 2))) / Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  -- Replace ψ with its StronglyMeasurable representative g
  let g : Wavefunction := hψ.aestronglyMeasurable.mk ψ
  have hg_sm : StronglyMeasurable g := hψ.aestronglyMeasurable.stronglyMeasurable_mk
  have hae : ψ =ᵐ[volume] g := hψ.aestronglyMeasurable.ae_eq_mk
  have hg_lp : MemLp g 2 volume := hψ.ae_eq hae
  have hW_eq : pureWigner ψ = pureWigner g := by
    ext uv; unfold pureWigner; congr 2; apply integral_congr_ae
    have h1 := (MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) uv.1).quasiMeasurePreserving.ae_eq_comp hae
    have h2 := (Measure.measurePreserving_sub_left (volume : Measure ℝ) uv.1).quasiMeasurePreserving.ae_eq_comp hae
    filter_upwards [h1, h2] with y hy1 hy2
    dsimp only [Function.comp_apply] at hy1 hy2
    rw [hy1, hy2]
  have hQ_eq : pureHusimi ψ xp = pureHusimi g xp := by
    unfold pureHusimi; congr 2; apply integral_congr_ae
    filter_upwards [hae] with t ht; rw [ht]
  rw [hW_eq, hQ_eq]
  have hg2 : Integrable (fun t : ℝ => ‖g t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hg_lp.aestronglyMeasurable).1 hg_lp
  -- 3D integrand Φ on PhaseSpace × ℝ
  let Φ : PhaseSpace × ℝ → ℂ := fun p =>
    conj (g (p.1.1 + p.2)) * g (p.1.1 - p.2) *
      Complex.exp (Complex.I * ((2 * p.1.2 * p.2 : ℝ) : ℂ)) *
      Complex.exp ((-((p.1.1 - xp.1) ^ 2 + (p.1.2 - xp.2) ^ 2) : ℝ) : ℂ)
  have hΦ_sm : StronglyMeasurable Φ := by
    have h1 : StronglyMeasurable (fun p : PhaseSpace × ℝ => conj (g (p.1.1 + p.2))) :=
      Complex.continuous_conj.comp_stronglyMeasurable
        (hg_sm.comp_measurable ((measurable_fst.comp measurable_fst).add measurable_snd))
    have h2 : StronglyMeasurable (fun p : PhaseSpace × ℝ => g (p.1.1 - p.2)) :=
      hg_sm.comp_measurable ((measurable_fst.comp measurable_fst).sub measurable_snd)
    have h3 : Continuous (fun p : PhaseSpace × ℝ =>
        Complex.exp (Complex.I * ((2 * p.1.2 * p.2 : ℝ) : ℂ))) := by fun_prop
    have h4 : Continuous (fun p : PhaseSpace × ℝ =>
        Complex.exp ((-((p.1.1 - xp.1) ^ 2 + (p.1.2 - xp.2) ^ 2) : ℝ) : ℂ)) := by fun_prop
    exact ((h1.mul h2).mul h3.stronglyMeasurable).mul h4.stronglyMeasurable
  have hΦ_int : Integrable Φ (volume.prod volume) := by
    refine ⟨hΦ_sm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hle : ∀ p : PhaseSpace × ℝ,
        ‖Φ p‖ₑ ≤ ENNReal.ofReal (((‖g (p.1.1 + p.2)‖ ^ 2 + ‖g (p.1.1 - p.2)‖ ^ 2) / 2) *
          Real.exp (-((p.1.1 - xp.1) ^ 2 + (p.1.2 - xp.2) ^ 2))) := by
      intro p
      rw [← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      dsimp only [Φ]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_exp, Complex.ofReal_re]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      nlinarith [sq_nonneg (‖g (p.1.1 + p.2)‖ - ‖g (p.1.1 - p.2)‖)]
    refine lt_of_le_of_lt (lintegral_mono hle) ?_
    have hm_rhs : AEMeasurable (fun p : PhaseSpace × ℝ =>
        ENNReal.ofReal (((‖g (p.1.1 + p.2)‖ ^ 2 + ‖g (p.1.1 - p.2)‖ ^ 2) / 2) *
          Real.exp (-((p.1.1 - xp.1) ^ 2 + (p.1.2 - xp.2) ^ 2)))) (volume.prod volume) := by
      have m1 : Measurable (fun p : PhaseSpace × ℝ => ‖g (p.1.1 + p.2)‖ ^ 2) :=
        (hg_sm.norm.measurable.comp ((measurable_fst.comp measurable_fst).add measurable_snd)).pow_const 2
      have m2 : Measurable (fun p : PhaseSpace × ℝ => ‖g (p.1.1 - p.2)‖ ^ 2) :=
        (hg_sm.norm.measurable.comp ((measurable_fst.comp measurable_fst).sub measurable_snd)).pow_const 2
      have m3 : Measurable (fun p : PhaseSpace × ℝ => Real.exp (-((p.1.1 - xp.1) ^ 2 + (p.1.2 - xp.2) ^ 2))) :=
        (by fun_prop : Continuous fun p : PhaseSpace × ℝ =>
          Real.exp (-((p.1.1 - xp.1) ^ 2 + (p.1.2 - xp.2) ^ 2))).measurable
      exact (((m1.add m2).div_const 2).mul m3).ennreal_ofReal.aemeasurable
    rw [lintegral_prod _ hm_rhs]
    have hinner : ∀ uv : PhaseSpace,
        (∫⁻ y : ℝ, ENNReal.ofReal (((‖g (uv.1 + y)‖ ^ 2 + ‖g (uv.1 - y)‖ ^ 2) / 2) *
          Real.exp (-((uv.1 - xp.1) ^ 2 + (uv.2 - xp.2) ^ 2)))) =
        ENNReal.ofReal ((∫ t : ℝ, ‖g t‖ ^ 2) * Real.exp (-((uv.1 - xp.1) ^ 2 + (uv.2 - xp.2) ^ 2))) := by
      intro uv
      have h1 : Integrable (fun y : ℝ => ‖g (uv.1 + y)‖ ^ 2) volume := by
        simpa [add_comm] using hg2.comp_add_left uv.1
      have h2 : Integrable (fun y : ℝ => ‖g (uv.1 - y)‖ ^ 2) volume := by
        have hsub : (fun y : ℝ => ‖g (uv.1 - y)‖ ^ 2) = fun y : ℝ => ‖g (uv.1 + -y)‖ ^ 2 := by
          ext y; rw [sub_eq_add_neg]
        rw [hsub]
        exact (hg2.comp_add_left uv.1).comp_neg
      have hint_y : Integrable (fun y : ℝ => ((‖g (uv.1 + y)‖ ^ 2 + ‖g (uv.1 - y)‖ ^ 2) / 2) *
          Real.exp (-((uv.1 - xp.1) ^ 2 + (uv.2 - xp.2) ^ 2))) volume :=
        (((h1.add h2).div_const 2).mul_const _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_y (Eventually.of_forall fun _ => by positivity),
        integral_mul_const, integral_div, integral_add h1 h2,
        integral_add_left_eq_self (fun t => ‖g t‖ ^ 2) uv.1]
      have hneg : (∫ y : ℝ, ‖g (uv.1 - y)‖ ^ 2) = ∫ t : ℝ, ‖g t‖ ^ 2 := by
        have hsub : (fun y : ℝ => ‖g (uv.1 - y)‖ ^ 2) = fun y : ℝ => ‖g (uv.1 + -y)‖ ^ 2 := by
          ext y; rw [sub_eq_add_neg]
        rw [hsub, integral_neg_eq_self (fun y : ℝ => ‖g (uv.1 + y)‖ ^ 2),
          integral_add_left_eq_self (fun t => ‖g t‖ ^ 2) uv.1]
      rw [hneg]
      congr 1; ring
    simp_rw [hinner]
    have h2d_int : Integrable (fun uv : PhaseSpace =>
        (∫ t : ℝ, ‖g t‖ ^ 2) * Real.exp (-((uv.1 - xp.1) ^ 2 + (uv.2 - xp.2) ^ 2))) volume := by
      have heq : (fun uv : PhaseSpace => Real.exp (-((uv.1 - xp.1) ^ 2 + (uv.2 - xp.2) ^ 2))) =
          fun uv : ℝ × ℝ => Real.exp (-((uv.1 - xp.1) ^ 2)) * Real.exp (-((uv.2 - xp.2) ^ 2)) := by
        ext uv; rw [← Real.exp_add]; congr 1; ring
      have hprod : Integrable (fun uv : PhaseSpace => Real.exp (-((uv.1 - xp.1) ^ 2 + (uv.2 - xp.2) ^ 2))) volume := by
        rw [heq]; exact (h_integrable_exp_shift_sq xp.1).mul_prod (h_integrable_exp_shift_sq xp.2)
      exact hprod.const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal h2d_int
      (Eventually.of_forall fun _ => mul_nonneg (integral_nonneg fun _ => sq_nonneg _) (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_top
  -- Part 1: integrating y first recovers π * pureWigner g uv * exp(-...)
  have hΦ_uv_int : Integrable (fun uv : PhaseSpace => ∫ y : ℝ, Φ (uv, y)) volume :=
    hΦ_int.integral_prod_left
  have hinner_y : ∀ uv : PhaseSpace,
      (∫ y : ℝ, Φ (uv, y)) =
        ((Real.pi * (pureWigner g uv * Real.exp (-((uv.1 - xp.1) ^ 2 + (uv.2 - xp.2) ^ 2))) : ℝ) : ℂ) := by
    intro uv
    dsimp only [Φ]
    rw [integral_mul_const]
    have hW := h_pureWigner_complex_eq hg_lp uv
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi.ne'
    have hI_eq : (∫ y : ℝ, conj (g (uv.1 + y)) * g (uv.1 - y) *
        Complex.exp (Complex.I * ((2 * uv.2 * y : ℝ) : ℂ))) = (Real.pi : ℂ) * (pureWigner g uv : ℂ) := by
      rw [hW, ← mul_assoc, mul_inv_cancel₀ hpi_ne, one_mul]
    rw [hI_eq, ← Complex.ofReal_exp]
    push_cast; ring
  have hconv_int : Integrable (fun uv : PhaseSpace =>
      pureWigner g uv * Real.exp (-((uv.1 - xp.1) ^ 2 + (uv.2 - xp.2) ^ 2))) volume := by
    have hre : Integrable (fun uv : PhaseSpace => (∫ y : ℝ, Φ (uv, y)).re) volume :=
      Complex.reCLM.integrable_comp hΦ_uv_int
    have hre_eq : (fun uv : PhaseSpace => (∫ y : ℝ, Φ (uv, y)).re) =
        fun uv : PhaseSpace => Real.pi * (pureWigner g uv * Real.exp (-((uv.1 - xp.1) ^ 2 + (uv.2 - xp.2) ^ 2))) := by
      ext uv; rw [hinner_y uv, Complex.ofReal_re]
    rw [hre_eq] at hre
    have hdiv := hre.div_const Real.pi
    have heq : (fun uv : PhaseSpace =>
        Real.pi * (pureWigner g uv * Real.exp (-((uv.1 - xp.1) ^ 2 + (uv.2 - xp.2) ^ 2))) / Real.pi) =
        fun uv : PhaseSpace => pureWigner g uv * Real.exp (-((uv.1 - xp.1) ^ 2 + (uv.2 - xp.2) ^ 2)) := by
      ext uv; rw [mul_div_cancel_left₀ _ hpi.ne']
    rwa [heq] at hdiv
  refine ⟨hconv_int, ?_⟩
  have hlhs_eq : (∫ uv : PhaseSpace, ∫ y : ℝ, Φ (uv, y)) =
      ((Real.pi * ∫ uv : PhaseSpace,
        pureWigner g uv * Real.exp (-((uv.1 - xp.1) ^ 2 + (uv.2 - xp.2) ^ 2)) : ℝ) : ℂ) := by
    simp_rw [hinner_y]
    rw [show (fun uv : PhaseSpace =>
        ((Real.pi * (pureWigner g uv * Real.exp (-((uv.1 - xp.1) ^ 2 + (uv.2 - xp.2) ^ 2))) : ℝ) : ℂ)) =
        fun uv => Complex.ofRealCLM (Real.pi * (pureWigner g uv * Real.exp (-((uv.1 - xp.1) ^ 2 + (uv.2 - xp.2) ^ 2)))) by rfl,
      ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM (hconv_int.const_mul Real.pi),
      integral_const_mul]
    rfl
  -- Part 2: swap uv and y, integrate v explicitly, then change variables (u, y) ↦ (u+y, u-y)
  have hswap1 : (∫ uv : PhaseSpace, ∫ y : ℝ, Φ (uv, y)) = ∫ y : ℝ, ∫ uv : PhaseSpace, Φ (uv, y) :=
    integral_integral_swap hΦ_int
  let A : ℝ → ℂ := fun s =>
    conj (g s) * Complex.exp ((-((s - xp.1) ^ 2 / 2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((xp.2 * (s - xp.1 / 2) : ℝ) : ℂ))
  let B : ℝ → ℂ := fun t =>
    g t * Complex.exp ((-((t - xp.1) ^ 2 / 2) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((xp.2 * (t - xp.1 / 2) : ℝ) : ℂ))
  have hA_conj : ∀ s : ℝ, A s = conj (B s) := by
    intro s
    dsimp only [A, B]
    simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal]
    congr 1
    congr 1
    simp only [map_neg, Complex.conj_I, neg_neg]
  have hB_int : Integrable B volume := by
    have hg_e : Integrable (fun t : ℝ => Real.exp (-((t - xp.1) ^ 2))) volume :=
      h_integrable_exp_shift_sq xp.1
    refine ((hg2.add hg_e).div_const 2).mono'
      ((hg_sm.aestronglyMeasurable.mul
        (by fun_prop : Continuous fun t : ℝ => Complex.exp ((-((t - xp.1) ^ 2 / 2) : ℝ) : ℂ)).aestronglyMeasurable).mul
        (by fun_prop : Continuous fun t : ℝ => Complex.exp (-Complex.I * ((xp.2 * (t - xp.1 / 2) : ℝ) : ℂ))).aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    dsimp only [B, Pi.add_apply]
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.ofReal_re]
    have hph : ‖Complex.exp (-Complex.I * ((xp.2 * (t - xp.1 / 2) : ℝ) : ℂ))‖ = 1 := by
      rw [show -Complex.I * ((xp.2 * (t - xp.1 / 2) : ℝ) : ℂ) = (((-(xp.2 * (t - xp.1 / 2))) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [hph, mul_one]
    have hsq : (Real.exp (-((t - xp.1) ^ 2 / 2))) ^ 2 = Real.exp (-((t - xp.1) ^ 2)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    nlinarith [sq_nonneg (‖g t‖ - Real.exp (-((t - xp.1) ^ 2 / 2)))]
  have hA_int : Integrable A volume := by
    have heq : A = fun s => Complex.conjCLE.toContinuousLinearMap (B s) := funext hA_conj
    rw [heq]
    exact Complex.conjCLE.toContinuousLinearMap.integrable_comp hB_int
  have hinner_v : ∀ u y : ℝ,
      (∫ v : ℝ, Φ ((u, v), y)) = (Real.sqrt Real.pi : ℂ) * (A (u + y) * B (u - y)) := by
    intro u y
    have hpt : ∀ v : ℝ,
        Φ ((u, v), y) =
        (conj (g (u + y)) * g (u - y) * Complex.exp ((-((u - xp.1) ^ 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) *
        (Complex.exp (Complex.I * ((2 * y : ℝ) : ℂ) * ((v - xp.2 : ℝ) : ℂ)) *
          Complex.exp (-((1 : ℝ) : ℂ) * ((v - xp.2 : ℝ) : ℂ) ^ 2)) := by
      intro v
      dsimp only [Φ]
      have hexp :
          Complex.exp (Complex.I * ((2 * v * y : ℝ) : ℂ)) *
            Complex.exp ((-((u - xp.1) ^ 2 + (v - xp.2) ^ 2) : ℝ) : ℂ) =
          Complex.exp ((-((u - xp.1) ^ 2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * ((2 * y : ℝ) : ℂ) * ((v - xp.2 : ℝ) : ℂ)) *
              Complex.exp (-((1 : ℝ) : ℂ) * ((v - xp.2 : ℝ) : ℂ) ^ 2)) := by
        simp only [← Complex.exp_add]
        congr 1; push_cast; ring
      calc
        conj (g (u + y)) * g (u - y) * Complex.exp (Complex.I * ((2 * v * y : ℝ) : ℂ)) *
            Complex.exp ((-((u - xp.1) ^ 2 + (v - xp.2) ^ 2) : ℝ) : ℂ)
            = (conj (g (u + y)) * g (u - y)) *
              (Complex.exp (Complex.I * ((2 * v * y : ℝ) : ℂ)) *
                Complex.exp ((-((u - xp.1) ^ 2 + (v - xp.2) ^ 2) : ℝ) : ℂ)) := by ring
        _ = _ := by rw [hexp]; ring
    simp_rw [hpt]
    rw [integral_const_mul,
      integral_sub_right_eq_self
        (fun w : ℝ => Complex.exp (Complex.I * ((2 * y : ℝ) : ℂ) * (w : ℂ)) *
          Complex.exp (-((1 : ℝ) : ℂ) * (w : ℂ) ^ 2)) xp.2,
      fourierIntegral_gaussian (by norm_num : (0 : ℝ) < ((1 : ℝ) : ℂ).re)]
    have hsqrt_pi : ((Real.pi : ℂ) / ((1 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
      have hcast : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [hcast, Complex.ofReal_one, div_one, ← Complex.ofReal_cpow hpi.le, Real.sqrt_eq_rpow]
    rw [hsqrt_pi]
    dsimp only [A, B]
    have hexp2 :
        Complex.exp ((-((u - xp.1) ^ 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ)) *
          Complex.exp (-((2 * y : ℝ) : ℂ) ^ 2 / (4 * ((1 : ℝ) : ℂ))) =
        Complex.exp ((-((u + y - xp.1) ^ 2 / 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((xp.2 * (u + y - xp.1 / 2) : ℝ) : ℂ)) *
          (Complex.exp ((-((u - y - xp.1) ^ 2 / 2) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((xp.2 * (u - y - xp.1 / 2) : ℝ) : ℂ))) := by
      simp only [← Complex.exp_add]
      congr 1; push_cast; ring
    calc
      conj (g (u + y)) * g (u - y) * Complex.exp ((-((u - xp.1) ^ 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ)) *
          ((Real.sqrt Real.pi : ℂ) * Complex.exp (-((2 * y : ℝ) : ℂ) ^ 2 / (4 * ((1 : ℝ) : ℂ))))
          = (Real.sqrt Real.pi : ℂ) * (conj (g (u + y)) * g (u - y)) *
            (Complex.exp ((-((u - xp.1) ^ 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ)) *
              Complex.exp (-((2 * y : ℝ) : ℂ) ^ 2 / (4 * ((1 : ℝ) : ℂ)))) := by ring
      _ = _ := by rw [hexp2]; ring
  have hy_ae : ∀ᵐ y : ℝ, (∫ uv : PhaseSpace, Φ (uv, y)) =
      (Real.sqrt Real.pi : ℂ) * ∫ u : ℝ, A (u + y) * B (u - y) := by
    filter_upwards [hΦ_int.prod_left_ae] with y hy
    change (∫ uv : ℝ × ℝ, Φ (uv, y) ∂(volume.prod volume)) = _
    rw [integral_prod _ hy]
    simp_rw [hinner_v, integral_const_mul]
  have hstep2 : (∫ y : ℝ, ∫ uv : PhaseSpace, Φ (uv, y)) =
      (Real.sqrt Real.pi : ℂ) * ∫ y : ℝ, ∫ u : ℝ, A (u + y) * B (u - y) := by
    rw [integral_congr_ae hy_ae, integral_const_mul]
  -- Integrability of (u, s) ↦ A s * B (2 * u - s) and (y, u) ↦ A (u + y) * B (u - y)
  have hAsm : StronglyMeasurable A := by
    dsimp only [A]
    exact (Complex.continuous_conj.comp_stronglyMeasurable hg_sm).mul
      (by fun_prop : Continuous fun s : ℝ => Complex.exp ((-((s - xp.1) ^ 2 / 2) : ℝ) : ℂ)).stronglyMeasurable
      |>.mul (by fun_prop : Continuous fun s : ℝ => Complex.exp (Complex.I * ((xp.2 * (s - xp.1 / 2) : ℝ) : ℂ))).stronglyMeasurable
  have hBsm : StronglyMeasurable B := by
    dsimp only [B]
    exact (hg_sm.mul
      (by fun_prop : Continuous fun t : ℝ => Complex.exp ((-((t - xp.1) ^ 2 / 2) : ℝ) : ℂ)).stronglyMeasurable).mul
      (by fun_prop : Continuous fun t : ℝ => Complex.exp (-Complex.I * ((xp.2 * (t - xp.1 / 2) : ℝ) : ℂ))).stronglyMeasurable
  have hAB_us : Integrable (fun p : ℝ × ℝ => A p.2 * B (2 * p.1 - p.2)) (volume.prod volume) := by
    have hsm : StronglyMeasurable (fun p : ℝ × ℝ => A p.2 * B (2 * p.1 - p.2)) :=
      (hAsm.comp_measurable measurable_snd).mul
        (hBsm.comp_measurable ((measurable_const.mul measurable_fst).sub measurable_snd))
    refine ⟨hsm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hsm.aestronglyMeasurable.enorm]
    have h2 : ∀ s : ℝ, (∫⁻ u : ℝ, ‖A s * B (2 * u - s)‖ₑ) =
        ENNReal.ofReal |(2 : ℝ)⁻¹| * (‖A s‖ₑ * ∫⁻ t : ℝ, ‖B t‖ₑ) := by
      intro s
      simp_rw [enorm_mul]
      rw [lintegral_const_mul' _ _ enorm_ne_top]
      have hm_sub : Measurable (fun y : ℝ => ‖B (y - s)‖ₑ) :=
        hBsm.enorm.comp (measurable_id.sub measurable_const)
      have hmap : (∫⁻ u : ℝ, ‖B (2 * u - s)‖ₑ) =
          ∫⁻ y : ℝ, ‖B (y - s)‖ₑ ∂(Measure.map (2 * ·) volume) :=
        (lintegral_map hm_sub (measurable_const_mul 2)).symm
      rw [hmap, Real.map_volume_mul_left two_ne_zero, lintegral_smul_measure, smul_eq_mul,
        lintegral_sub_right_eq_self (fun t => ‖B t‖ₑ) s]
      ring
    simp_rw [h2]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_mul_const' _ _ hB_int.hasFiniteIntegral.ne]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top hA_int.hasFiniteIntegral hB_int.hasFiniteIntegral)
  have hAB_yu : Integrable (fun p : ℝ × ℝ => A (p.2 + p.1) * B (p.2 - p.1)) (volume.prod volume) := by
    have hsm : StronglyMeasurable (fun p : ℝ × ℝ => A (p.2 + p.1) * B (p.2 - p.1)) :=
      (hAsm.comp_measurable (measurable_snd.add measurable_fst)).mul
        (hBsm.comp_measurable (measurable_snd.sub measurable_fst))
    refine ⟨hsm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hsm.aestronglyMeasurable.enorm]
    have h1 : ∀ u : ℝ, (∫⁻ y : ℝ, ‖A (u + y) * B (u - y)‖ₑ) = ∫⁻ s : ℝ, ‖A s * B (2 * u - s)‖ₑ := by
      intro u
      have heq : (fun y : ℝ => ‖A (u + y) * B (u - y)‖ₑ) = fun y => ‖A (u + y) * B (2 * u - (u + y))‖ₑ := by
        ext y; congr 3; ring
      rw [heq]
      exact lintegral_add_left_eq_self (fun s => ‖A s * B (2 * u - s)‖ₑ) u
    simp_rw [h1]
    have hm_us : AEMeasurable (fun p : ℝ × ℝ => ‖A p.2 * B (2 * p.1 - p.2)‖ₑ) (volume.prod volume) :=
      hAB_us.aestronglyMeasurable.enorm
    rw [← lintegral_prod _ hm_us]
    exact hAB_us.hasFiniteIntegral
  have hchange : (∫ y : ℝ, ∫ u : ℝ, A (u + y) * B (u - y)) =
      ((2 : ℝ)⁻¹ : ℂ) * ((∫ s : ℝ, A s) * (∫ t : ℝ, B t)) := by
    rw [integral_integral_swap hAB_yu]
    have hshift : ∀ u : ℝ, (∫ y : ℝ, A (u + y) * B (u - y)) = ∫ s : ℝ, A s * B (2 * u - s) := by
      intro u
      have heq : (fun y : ℝ => A (u + y) * B (u - y)) = fun y => A (u + y) * B (2 * u - (u + y)) := by
        ext y; congr 2; ring
      rw [heq]
      exact integral_add_left_eq_self (fun s => A s * B (2 * u - s)) u
    simp_rw [hshift]
    rw [integral_integral_swap hAB_us]
    have hmul2 : ∀ s : ℝ, (∫ u : ℝ, A s * B (2 * u - s)) = ((2 : ℝ)⁻¹ : ℂ) * (A s * ∫ t : ℝ, B t) := by
      intro s
      rw [integral_const_mul]
      have hcomp := Measure.integral_comp_mul_left (fun y : ℝ => B (y - s)) 2
      have hre : (∫ u : ℝ, B (2 * u - s)) = |(2 : ℝ)⁻¹| • ∫ y : ℝ, B (y - s) := hcomp
      rw [hre, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹),
        integral_sub_right_eq_self B s, Complex.real_smul]
      push_cast; ring
    simp_rw [hmul2]
    rw [integral_const_mul, integral_mul_const]
  have hA_eq_conj_B : (∫ s : ℝ, A s) = conj (∫ t : ℝ, B t) := by
    have heq : A = fun s => Complex.conjCLE.toContinuousLinearMap (B s) := funext hA_conj
    rw [heq]
    exact ContinuousLinearMap.integral_comp_comm Complex.conjCLE.toContinuousLinearMap hB_int
  have hAB_normSq : (∫ s : ℝ, A s) * (∫ t : ℝ, B t) = (Complex.normSq (∫ t : ℝ, B t) : ℂ) := by
    rw [hA_eq_conj_B, mul_comm, Complex.mul_conj]
  have hcoh_eq : (∫ t : ℝ, conj (coherent xp t) * g t) =
      ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) * (∫ t : ℝ, B t) := by
    have hpt : ∀ t : ℝ, conj (coherent xp t) * g t =
        ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) * B t := by
      intro t
      unfold coherent
      dsimp only [B]
      simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
      ring
    simp_rw [hpt, integral_const_mul]
  have htotal : ((Real.pi * ∫ uv : PhaseSpace,
      pureWigner g uv * Real.exp (-((uv.1 - xp.1) ^ 2 + (uv.2 - xp.2) ^ 2)) : ℝ) : ℂ) =
      ((Real.sqrt Real.pi * (2 : ℝ)⁻¹ * Complex.normSq (∫ t : ℝ, B t) : ℝ) : ℂ) := by
    rw [← hlhs_eq, hswap1, hstep2, hchange, hAB_normSq]
    push_cast; ring
  have hreal := congrArg Complex.re htotal
  simp only [Complex.ofReal_re] at hreal
  unfold pureHusimi
  rw [hcoh_eq, map_mul, Complex.normSq_ofReal, ← sq, h_rpow_neg_quarter_sq]
  have hpi_ne : Real.pi ≠ 0 := hpi.ne'
  have hsq_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr hpi
  have hsq_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hpi.le
  have hconv_val : (∫ uv : PhaseSpace,
      pureWigner g uv * Real.exp (-((uv.1 - xp.1) ^ 2 + (uv.2 - xp.2) ^ 2))) =
      Real.sqrt Real.pi * (2 : ℝ)⁻¹ * Complex.normSq (∫ t : ℝ, B t) / Real.pi := by
    exact (eq_div_iff hpi_ne).mpr (by linarith)
  rw [hconv_val]
  field_simp [hpi_ne, hsq_ne]
  rw [Real.sq_sqrt hpi.le]
  ring

private lemma h_F_ne_zero {ψ : Wavefunction} (hψ : IsWavefunction ψ)
    (hW_nn : ∀ xp : PhaseSpace, 0 ≤ pureWigner ψ xp) (z : ℂ) :
    h_F ψ z ≠ 0 := by
  intro hz0
  have hpi : 0 < Real.pi := Real.pi_pos
  set xp₀ : PhaseSpace := (z.re, -z.im)
  have hxp₀_eq : (xp₀.1 : ℂ) - Complex.I * (xp₀.2 : ℂ) = z := by
    dsimp only [xp₀]
    apply Complex.ext <;> simp
  have hQ0 : pureHusimi ψ xp₀ = 0 := by
    rw [h_pureHusimi_eq_normSq_F, hxp₀_eq, hz0, map_zero, mul_zero]
  rcases h_pureHusimi_eq_wigner_conv hψ.1 xp₀ with ⟨hint0, hconv0⟩
  rw [hQ0] at hconv0
  have hint_zero : (∫ uv : PhaseSpace,
      pureWigner ψ uv * Real.exp (-((uv.1 - xp₀.1) ^ 2 + (uv.2 - xp₀.2) ^ 2))) = 0 := by
    have h := (div_eq_zero_iff.mp hconv0.symm).resolve_right hpi.ne'
    exact h
  have hae_prod : (fun uv : PhaseSpace =>
      pureWigner ψ uv * Real.exp (-((uv.1 - xp₀.1) ^ 2 + (uv.2 - xp₀.2) ^ 2))) =ᵐ[volume] 0 := by
    exact (integral_eq_zero_iff_of_nonneg
      (fun uv => mul_nonneg (hW_nn uv) (Real.exp_pos _).le) hint0).mp hint_zero
  have hW_ae : pureWigner ψ =ᵐ[volume] 0 := by
    filter_upwards [hae_prod] with uv huv
    dsimp only [Pi.zero_apply] at huv ⊢
    exact (mul_eq_zero.mp huv).resolve_right (Real.exp_pos _).ne'
  have hQ_all : ∀ xp : PhaseSpace, pureHusimi ψ xp = 0 := by
    intro xp
    rcases h_pureHusimi_eq_wigner_conv hψ.1 xp with ⟨_, hconv⟩
    rw [hconv]
    have hae0 : (fun uv : PhaseSpace =>
        pureWigner ψ uv * Real.exp (-((uv.1 - xp.1) ^ 2 + (uv.2 - xp.2) ^ 2))) =ᵐ[volume] 0 := by
      filter_upwards [hW_ae] with uv huv
      dsimp only [Pi.zero_apply] at huv ⊢
      rw [huv, zero_mul]
    rw [integral_congr_ae hae0]
    simp
  let k : ℝ → ℂ := fun t => ψ t * Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2)
  have hk_int : Integrable k volume := by
    simpa [k] using h_integrable_kernel hψ.1 0
  have hFk_zero : ∀ u : ℝ, 𝓕 k u = 0 := by
    intro u
    have hFu : 𝓕 k u = h_F ψ (Complex.I * ((-2 * Real.pi * u : ℝ) : ℂ)) := by
      change (∫ t : ℝ, Real.fourierChar (-⟪t, u⟫) • k t) =
        ∫ t : ℝ, ψ t * Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2 +
          Complex.I * ((-2 * Real.pi * u : ℝ) : ℂ) * (t : ℂ))
      congr 1; ext t
      dsimp only [k]
      simp only [Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul]
      rw [mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hFu]
    have hQu := hQ_all (0, 2 * Real.pi * u)
    rw [h_pureHusimi_eq_normSq_F] at hQu
    have hpos : 0 < (2 * Real.pi * Real.sqrt Real.pi)⁻¹ * Real.exp (-((0 : ℝ) ^ 2)) := by
      positivity
    have hns0 : Complex.normSq (h_F ψ ((0 : ℂ) - Complex.I * ((2 * Real.pi * u : ℝ) : ℂ))) = 0 :=
      (mul_eq_zero.mp hQu).resolve_left hpos.ne'
    have harg : ((0 : ℂ) - Complex.I * ((2 * Real.pi * u : ℝ) : ℂ)) =
        Complex.I * ((-2 * Real.pi * u : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg] at hns0
    exact Complex.normSq_eq_zero.mp hns0
  have hk_ae : k =ᵐ[volume] 0 := h_ae_eq_zero_of_fourier_eq_zero hk_int hFk_zero
  have hψ_ae : ψ =ᵐ[volume] 0 := by
    filter_upwards [hk_ae] with t ht
    dsimp only [k, Pi.zero_apply] at ht ⊢
    exact (mul_eq_zero.mp ht).resolve_right (Complex.exp_ne_zero _)
  have hnorm0 : (∫ t : ℝ, Complex.normSq (ψ t)) = 0 := by
    have hae_ns : (fun t : ℝ => Complex.normSq (ψ t)) =ᵐ[volume] 0 := by
      filter_upwards [hψ_ae] with t ht
      dsimp only [Pi.zero_apply] at ht ⊢
      rw [ht, map_zero]
    rw [integral_congr_ae hae_ns]
    simp
  linarith [hψ.2]

/-! ### Section 4: Zero-free entire function of order ≤ 2 is a quadratic exponential -/

private lemma h_entire_quadratic_exp {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hF_ne : ∀ z : ℂ, F z ≠ 0) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hbound : ∀ z : ℂ, ‖F z‖ ≤ C₀ * Real.exp (‖z‖ ^ 2 / 2)) :
    ∃ c₀ c₁ c₂ : ℂ, ∀ z : ℂ, F z = Complex.exp (c₀ + c₁ * z + c₂ * z ^ 2) := by
  -- Step 1: Entire logarithmic primitive h with F = exp ∘ h
  have hF'_diff : Differentiable ℂ (deriv F) := hF.deriv
  have hg_diff : Differentiable ℂ (fun z => deriv F z / F z) := hF'_diff.div hF hF_ne
  obtain ⟨h, hh0, hh⟩ := hg_diff.isExactOn_univ.with_val_at 0 (Complex.log (F 0))
  have hh_diff : Differentiable ℂ h := fun z => (hh z trivial).differentiableAt
  have hq_deriv : ∀ z : ℂ, HasDerivAt (fun w => F w * Complex.exp (-h w)) 0 z := by
    intro z
    have h1 : HasDerivAt F (deriv F z) z := (hF z).hasDerivAt
    have h2 : HasDerivAt (fun w => Complex.exp (-h w))
        (Complex.exp (-h z) * -(deriv F z / F z)) z :=
      ((hh z trivial).neg).cexp
    have h3 := h1.mul h2
    have hz : deriv F z * Complex.exp (-h z) + F z * (Complex.exp (-h z) * -(deriv F z / F z)) = 0 := by
      have hne : F z ≠ 0 := hF_ne z
      field_simp [hne]
      ring
    rwa [hz] at h3
  have hq_diff : Differentiable ℂ (fun w => F w * Complex.exp (-h w)) :=
    fun z => (hq_deriv z).differentiableAt
  have hF_eq_exp : ∀ z : ℂ, F z = Complex.exp (h z) := by
    intro z
    have hconst := is_const_of_deriv_eq_zero hq_diff (fun w => (hq_deriv w).deriv) z 0
    have h0val : F 0 * Complex.exp (-h 0) = 1 := by
      rw [hh0, Complex.exp_neg, Complex.exp_log (hF_ne 0), mul_inv_cancel₀ (hF_ne 0)]
    rw [h0val] at hconst
    calc
      F z = (F z * Complex.exp (-h z)) * Complex.exp (h z) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = Complex.exp (h z) := by rw [hconst, one_mul]
  -- Step 2: Upper bound on (h z).re
  have hre_le : ∀ z : ℂ, (h z).re ≤ Real.log C₀ + ‖z‖ ^ 2 / 2 := by
    intro z
    have hexp_le : Real.exp (h z).re ≤ Real.exp (Real.log C₀ + ‖z‖ ^ 2 / 2) := by
      rw [← Complex.norm_exp, ← hF_eq_exp z, Real.exp_add, Real.exp_log hC₀]
      exact hbound z
    exact Real.exp_le_exp.mp hexp_le
  -- Step 3: Borel–Carathéodory quadratic norm bound on h
  set A : ℝ := max 1 (Real.log C₀)
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hA_ge : Real.log C₀ ≤ A := le_max_right 1 _
  have hnorm_le : ∀ {r : ℝ}, 0 < r → ∀ z : ℂ, ‖z‖ ≤ r →
      ‖h z‖ ≤ (2 * A + 3 * ‖h 0‖) + 4 * r ^ 2 := by
    intro r hr z hz
    set R : ℝ := 2 * r
    set M : ℝ := A + 2 * r ^ 2
    have hR : 0 < R := by positivity
    have hM : 0 < M := by positivity
    have hz_ball : z ∈ Metric.ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff]; dsimp only [R]; linarith
    have hmaps : Set.MapsTo h (Metric.ball 0 R) {w | w.re ≤ M} := by
      intro w hw
      simp only [Set.mem_ofPred_eq]
      have hwR : ‖w‖ < R := mem_ball_zero_iff.mp hw
      have hw2 : ‖w‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg w]
      have h1 := hre_le w
      dsimp only [M, R] at hw2 ⊢
      nlinarith
    have hbc := Complex.borelCaratheodory hM hh_diff.differentiableOn hmaps hR hz_ball
    have hden_ge : r ≤ R - ‖z‖ := by dsimp only [R]; linarith
    have hden_pos : 0 < R - ‖z‖ := lt_of_lt_of_le hr hden_ge
    have ht1 : 2 * M * ‖z‖ / (R - ‖z‖) ≤ 2 * M := by
      rw [div_le_iff₀ hden_pos]
      nlinarith
    have ht2 : ‖h 0‖ * (R + ‖z‖) / (R - ‖z‖) ≤ 3 * ‖h 0‖ := by
      rw [div_le_iff₀ hden_pos]
      have hnum : R + ‖z‖ ≤ 3 * r := by dsimp only [R]; linarith
      nlinarith [norm_nonneg (h 0)]
    dsimp only [M] at ht1
    linarith
  -- Step 4: Cauchy estimate implies iteratedDeriv 3 h = 0 everywhere
  have hderiv3_zero : ∀ c : ℂ, iteratedDeriv 3 h c = 0 := by
    intro c
    by_contra hne
    have hd_pos : 0 < ‖iteratedDeriv 3 h c‖ := norm_pos_iff.mpr hne
    set K : ℝ := 2 * A + 3 * ‖h 0‖ + 16
    have hK_pos : 0 < K := by positivity
    set R : ℝ := max (max 1 ‖c‖) (12 * K / ‖iteratedDeriv 3 h c‖)
    have hR1 : 1 ≤ R := le_trans (le_max_left 1 ‖c‖) (le_max_left _ _)
    have hRc : ‖c‖ ≤ R := le_trans (le_max_right 1 ‖c‖) (le_max_left _ _)
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    have hR_big : 12 * K / ‖iteratedDeriv 3 h c‖ ≤ R := le_max_right _ _
    have hCauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 3 hR_pos
      hh_diff.diffContOnCl (C := (2 * A + 3 * ‖h 0‖) + 16 * R ^ 2) (fun z hz => by
        have hdist : ‖z - c‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
        have hzn : ‖z‖ ≤ 2 * R := by
          have htri : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := norm_le_norm_sub_add z c
          linarith
        have hb := hnorm_le (by positivity : 0 < 2 * R) z hzn
        nlinarith)
    have hfac : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num
    rw [hfac] at hCauchy
    have hR2 : 1 ≤ R ^ 2 := by nlinarith
    have hnum_le : (2 * A + 3 * ‖h 0‖) + 16 * R ^ 2 ≤ K * R ^ 2 := by
      dsimp only [K]; nlinarith [norm_nonneg (h 0)]
    have hbound1 : ‖iteratedDeriv 3 h c‖ ≤ 6 * K / R := by
      calc
        ‖iteratedDeriv 3 h c‖ ≤ 6 * ((2 * A + 3 * ‖h 0‖) + 16 * R ^ 2) / R ^ 3 := hCauchy
        _ ≤ 6 * (K * R ^ 2) / R ^ 3 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          linarith
        _ = 6 * K / R := by
          have hR_ne : R ≠ 0 := hR_pos.ne'
          field_simp [hR_ne]
    have hbound2 : 6 * K / R ≤ ‖iteratedDeriv 3 h c‖ / 2 := by
      have h1 : 12 * K ≤ R * ‖iteratedDeriv 3 h c‖ := (div_le_iff₀ hd_pos).mp hR_big
      rw [div_le_div_iff₀ hR_pos two_pos]
      linarith
    linarith
  -- Step 5: Integrate thrice using is_const_of_deriv_eq_zero
  have hh1_diff : Differentiable ℂ (deriv h) := hh_diff.deriv
  have hh2_diff : Differentiable ℂ (deriv (deriv h)) := hh1_diff.deriv
  have h2_deriv_zero : ∀ z : ℂ, deriv (deriv (deriv h)) z = 0 := by
    intro z
    have h3 : iteratedDeriv 3 h z = deriv (deriv (deriv h)) z := by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
    rw [← h3]
    exact hderiv3_zero z
  set d₂ : ℂ := deriv (deriv h) 0
  have hh2_const : ∀ z : ℂ, deriv (deriv h) z = d₂ :=
    fun z => is_const_of_deriv_eq_zero hh2_diff h2_deriv_zero z 0
  set d₁ : ℂ := deriv h 0
  have hh1_lin : ∀ z : ℂ, deriv h z = d₁ + d₂ * z := by
    intro z
    have hd_sub : ∀ w : ℂ, HasDerivAt (fun u => deriv h u - d₂ * u) 0 w := by
      intro w
      have h1 : HasDerivAt (deriv h) (deriv (deriv h) w) w := (hh1_diff w).hasDerivAt
      have h2 : HasDerivAt (fun u => d₂ * u) d₂ w := by simpa using (hasDerivAt_id w).const_mul d₂
      have h3 := h1.sub h2
      rw [hh2_const w, sub_self] at h3
      exact h3
    have hconst := is_const_of_deriv_eq_zero (fun w => (hd_sub w).differentiableAt)
      (fun w => (hd_sub w).deriv) z 0
    simp only [mul_zero, sub_zero] at hconst
    exact eq_add_of_sub_eq hconst
  have hh_quad : ∀ z : ℂ, h z = h 0 + d₁ * z + (d₂ / 2) * z ^ 2 := by
    intro z
    have hd_sub : ∀ w : ℂ, HasDerivAt (fun u => h u - (d₁ * u + (d₂ / 2) * u ^ 2)) 0 w := by
      intro w
      have h1 : HasDerivAt h (deriv h w) w := (hh_diff w).hasDerivAt
      have h2 : HasDerivAt (fun u => d₁ * u) d₁ w := by simpa using (hasDerivAt_id w).const_mul d₁
      have h3 : HasDerivAt (fun u => (d₂ / 2) * u ^ 2) (d₂ * w) w := by
        have hp : HasDerivAt (fun u : ℂ => u ^ 2) (2 * w) w := by
          simpa using hasDerivAt_pow 2 w
        have hm := hp.const_mul (d₂ / 2)
        have heq : (d₂ / 2) * (2 * w) = d₂ * w := by ring
        rwa [heq] at hm
      have h4 := h1.sub (h2.add h3)
      rw [hh1_lin w, sub_self] at h4
      exact h4
    have hconst := is_const_of_deriv_eq_zero (fun w => (hd_sub w).differentiableAt)
      (fun w => (hd_sub w).deriv) z 0
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      sub_zero] at hconst
    linear_combination hconst
  refine ⟨h 0, d₁, d₂ / 2, fun z => ?_⟩
  rw [hF_eq_exp z, hh_quad z]

/-! ### Section 5: Recovering the Gaussian wavefunction and proving `0 < a.re` -/

theorem OMA.solution : OMA.R_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005_R1_H3_R1.H2 := by
  intro ψ hψ hW_nn
  have hpi : 0 < Real.pi := Real.pi_pos
  have hF_diff : Differentiable ℂ (h_F ψ) := h_F_differentiable hψ.1
  have hF_ne : ∀ z : ℂ, h_F ψ z ≠ 0 := h_F_ne_zero hψ hW_nn
  have hC₀_pos : 0 < Real.rpow Real.pi ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hpi _
  obtain ⟨c₀, c₁, c₂, hF_quad⟩ := h_entire_quadratic_exp hF_diff hF_ne hC₀_pos (h_F_norm_le hψ)
  -- Step 1: Show 0 < c₂.re via Riemann–Lebesgue lemma
  let k : ℝ → ℂ := fun t => ψ t * Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2)
  have hk_int : Integrable k volume := by
    simpa [k] using h_integrable_kernel hψ.1 0
  have hFk_eq : ∀ u : ℝ, 𝓕 k u = h_F ψ (Complex.I * ((-2 * Real.pi * u : ℝ) : ℂ)) := by
    intro u
    change (∫ t : ℝ, Real.fourierChar (-⟪t, u⟫) • k t) =
      ∫ t : ℝ, ψ t * Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2 +
        Complex.I * ((-2 * Real.pi * u : ℝ) : ℂ) * (t : ℂ))
    congr 1; ext t
    dsimp only [k]
    simp only [Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul]
    rw [mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hc₂_pos : 0 < c₂.re := by
    by_contra hle
    push Not at hle
    have hrl : Tendsto (𝓕 k) (cocompact ℝ) (𝓝 0) := Real.zero_at_infty_fourier k
    have ht_pos : Tendsto (fun u : ℝ => ‖𝓕 k u‖) atTop (𝓝 0) := by
      have h1 : Tendsto (𝓕 k) atTop (𝓝 0) := hrl.mono_left atTop_le_cocompact
      have h2 := h1.norm
      rwa [norm_zero] at h2
    have ht_neg : Tendsto (fun u : ℝ => ‖𝓕 k (-u)‖) atTop (𝓝 0) := by
      have hneg_c : Tendsto (fun u : ℝ => -u) atTop (cocompact ℝ) :=
        tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact
      have h1 := hrl.comp hneg_c
      have h2 := h1.norm
      rwa [norm_zero] at h2
    have hprod_tend : Tendsto (fun u : ℝ => ‖𝓕 k u‖ * ‖𝓕 k (-u)‖) atTop (𝓝 0) := by
      simpa using ht_pos.mul ht_neg
    have hprod_ge : ∀ u : ℝ, Real.exp (2 * c₀.re) ≤ ‖𝓕 k u‖ * ‖𝓕 k (-u)‖ := by
      intro u
      rw [hFk_eq u, hFk_eq (-u), hF_quad, hF_quad, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hre_form : ∀ ω : ℝ,
          (c₀ + c₁ * (Complex.I * (ω : ℂ)) + c₂ * (Complex.I * (ω : ℂ)) ^ 2).re =
          c₀.re - c₁.im * ω - c₂.re * ω ^ 2 := by
        intro ω
        have hI2 : (Complex.I * (ω : ℂ)) ^ 2 = -((ω ^ 2 : ℝ) : ℂ) := by
          rw [mul_pow, Complex.I_sq]; push_cast; ring
        rw [hI2, Complex.add_re, Complex.add_re]
        simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, zero_mul, one_mul, sub_zero, zero_sub, neg_zero]
        ring
      rw [hre_form (-2 * Real.pi * u), hre_form (-2 * Real.pi * -u)]
      nlinarith [sq_nonneg (2 * Real.pi * u)]
    have hle0 : Real.exp (2 * c₀.re) ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds hprod_tend hprod_ge
    linarith [Real.exp_pos (2 * c₀.re)]
  -- Step 2: Construct candidate Gaussian parameters (a, b, c) and match Fourier transforms
  have hc₂_ne : c₂ ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hc₂_pos; linarith
  set α : ℂ := 1 / (4 * c₂)
  have hα_re : 0 < α.re := by
    dsimp only [α]
    rw [Complex.div_re]
    have h4c₂ : Complex.normSq (4 * c₂) = 16 * Complex.normSq c₂ := by rw [map_mul]; norm_num
    have hns : 0 < Complex.normSq c₂ := Complex.normSq_pos.mpr hc₂_ne
    simp only [Complex.one_re, Complex.one_im, zero_mul, one_mul, h4c₂]
    have hre4 : (4 * c₂).re = 4 * c₂.re := by simp
    rw [hre4]
    positivity
  have hα_ne : α ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hα_re; linarith
  set a : ℂ := α - 1 / 2
  set b : ℂ := c₁ / (2 * c₂)
  set D : ℂ := ((Real.pi : ℂ) / α) ^ (1 / 2 : ℂ)
  have hD_ne : D ≠ 0 := by
    dsimp only [D]
    have hdiv_ne : (Real.pi : ℂ) / α ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr hpi.ne') hα_ne
    rw [Complex.cpow_def_of_ne_zero hdiv_ne]
    exact Complex.exp_ne_zero _
  set c : ℂ := Complex.exp (c₀ - c₁ ^ 2 / (4 * c₂)) / D
  have hc_ne : c ≠ 0 := div_ne_zero (Complex.exp_ne_zero _) hD_ne
  let g_cand : Wavefunction := fun t => c * Complex.exp (-a * (t : ℂ) ^ 2 + b * (t : ℂ))
  let G : ℝ → ℂ := fun t => g_cand t * Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2)
  have hG_eq : ∀ t : ℝ, G t = c * Complex.exp ((-α) * (t : ℂ) ^ 2 + b * (t : ℂ)) := by
    intro t
    dsimp only [G, g_cand, a]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2; ring
  have hG_int : Integrable G volume := by
    have hG_fun : G = fun t : ℝ => c * Complex.exp ((-α) * (t : ℂ) ^ 2 + b * (t : ℂ)) := funext hG_eq
    have hcont : Continuous G := by
      rw [hG_fun]; fun_prop
    have hdom : Integrable (fun t : ℝ =>
        ‖c‖ * Real.exp (b.re ^ 2 / (4 * α.re)) * Real.exp (-α.re * (t - b.re / (2 * α.re)) ^ 2)) volume := by
      have hg0 : Integrable (fun t : ℝ => Real.exp (-α.re * (t - b.re / (2 * α.re)) ^ 2)) volume := by
        simpa [sub_eq_add_neg] using (integrable_exp_neg_mul_sq hα_re).comp_sub_right (b.re / (2 * α.re))
      exact hg0.const_mul _
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [hG_eq t, norm_mul, Complex.norm_exp, mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg c)
    apply Real.exp_le_exp.mpr
    have hre : ((-α) * (t : ℂ) ^ 2 + b * (t : ℂ)).re = -α.re * t ^ 2 + b.re * t := by
      simp [Complex.add_re, Complex.mul_re, sq]
    rw [hre]
    have hα_ne_r : α.re ≠ 0 := hα_re.ne'
    have hid : b.re ^ 2 / (4 * α.re) + -α.re * (t - b.re / (2 * α.re)) ^ 2 = -α.re * t ^ 2 + b.re * t := by
      field_simp [hα_ne_r]; ring
    linarith
  have hFG_eq : ∀ u : ℝ, 𝓕 G u = 𝓕 k u := by
    intro u
    rw [hFk_eq u, hF_quad]
    change (∫ t : ℝ, Real.fourierChar (-⟪t, u⟫) • G t) = _
    set z : ℂ := Complex.I * ((-2 * Real.pi * u : ℝ) : ℂ)
    have hpt : ∀ t : ℝ, Real.fourierChar (-⟪t, u⟫) • G t =
        c * Complex.exp ((-α) * (t : ℂ) ^ 2 + (b + z) * (t : ℂ) + 0) := by
      intro t
      rw [hG_eq t]
      simp only [Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul]
      rw [mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
      congr 2
      dsimp only [z]
      push_cast; ring
    simp_rw [hpt]
    rw [integral_const_mul]
    have hnegα : (-α).re < 0 := by simp [hα_re]
    have hq := integral_cexp_quadratic hnegα (b + z) 0
    rw [neg_neg] at hq
    rw [hq]
    dsimp only [c]
    have hcancel :
        Complex.exp (c₀ - c₁ ^ 2 / (4 * c₂)) / D *
          (D * Complex.exp (0 - (b + z) ^ 2 / (4 * -α))) =
        Complex.exp (c₀ - c₁ ^ 2 / (4 * c₂)) * Complex.exp (0 - (b + z) ^ 2 / (4 * -α)) := by
      field_simp [hD_ne]
    rw [hcancel, ← Complex.exp_add]
    congr 1
    dsimp only [α, b]
    field_simp [hc₂_ne]
    ring
  have hdiff_zero : ∀ u : ℝ, 𝓕 (fun t => k t - G t) u = 0 := by
    intro u
    have hsub : 𝓕 (fun t => k t - G t) u = 𝓕 k u - 𝓕 G u := by
      change (∫ t : ℝ, Real.fourierChar (-⟪t, u⟫) • (k t - G t)) =
        (∫ t : ℝ, Real.fourierChar (-⟪t, u⟫) • k t) - (∫ t : ℝ, Real.fourierChar (-⟪t, u⟫) • G t)
      simp_rw [smul_sub]
      exact integral_sub ((Real.fourierIntegral_convergent_iff u).2 hk_int)
        ((Real.fourierIntegral_convergent_iff u).2 hG_int)
    rw [hsub, hFG_eq u, sub_self]
  have hdiff_ae : (fun t => k t - G t) =ᵐ[volume] 0 :=
    h_ae_eq_zero_of_fourier_eq_zero (hk_int.sub hG_int) hdiff_zero
  have hψ_ae : ψ =ᵐ[volume] g_cand := by
    filter_upwards [hdiff_ae] with t ht
    dsimp only [k, G, Pi.zero_apply] at ht
    have heq : ψ t * Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2) =
        g_cand t * Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2) := sub_eq_zero.mp ht
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) heq
  -- Step 3: Prove 0 < a.re from L^2 integrability of ψ
  have ha_pos : 0 < a.re := by
    by_contra hale
    push Not at hale
    have hg_lp : MemLp g_cand 2 volume := hψ.1.ae_eq hψ_ae
    have hg_ns_int : Integrable (fun t : ℝ => Complex.normSq (g_cand t)) volume := by
      have hsq := (memLp_two_iff_integrable_sq_norm hg_lp.aestronglyMeasurable).1 hg_lp
      have heq : (fun t : ℝ => ‖g_cand t‖ ^ 2) = fun t : ℝ => Complex.normSq (g_cand t) := by
        ext t; exact (Complex.normSq_eq_norm_sq (g_cand t)).symm
      rwa [heq] at hsq
    have hns_eq : ∀ t : ℝ, Complex.normSq (g_cand t) =
        Complex.normSq c * Real.exp (-2 * a.re * t ^ 2 + 2 * b.re * t) := by
      intro t
      dsimp only [g_cand]
      rw [map_mul, Complex.normSq_eq_norm_sq (Complex.exp _), Complex.norm_exp, sq, ← Real.exp_add]
      have hre : (-a * (t : ℂ) ^ 2 + b * (t : ℂ)).re = -a.re * t ^ 2 + b.re * t := by
        simp [Complex.add_re, Complex.mul_re, sq]
      rw [hre]
      congr 2; ring
    have hc_ns_pos : 0 < Complex.normSq c := Complex.normSq_pos.mpr hc_ne
    have hcontra : ∀ (S : Set ℝ), MeasurableSet S → volume S = ⊤ →
        (∀ t ∈ S, Complex.normSq c ≤ Complex.normSq (g_cand t)) → False := by
      intro S hSm hS_top hS_ge
      have hlt : (∫⁻ t in S, ENNReal.ofReal (Complex.normSq (g_cand t))) < ⊤ := by
        have hintS := hg_ns_int.integrableOn (s := S)
        rw [← ofReal_integral_eq_lintegral_ofReal hintS (Eventually.of_forall fun _ => Complex.normSq_nonneg _)]
        exact ENNReal.ofReal_lt_top
      have hge_top : (∫⁻ t in S, ENNReal.ofReal (Complex.normSq c)) ≤
          ∫⁻ t in S, ENNReal.ofReal (Complex.normSq (g_cand t)) :=
        setLIntegral_mono' hSm fun t ht => ENNReal.ofReal_le_ofReal (hS_ge t ht)
      rw [setLIntegral_const, hS_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_ns_pos).ne'] at hge_top
      exact not_lt_of_ge hge_top hlt
    rcases le_or_gt 0 b.re with hbre | hbre
    · refine hcontra (Set.Ici 0) measurableSet_Ici Real.volume_Ici fun t ht => ?_
      rw [hns_eq t]
      have ht0 : 0 ≤ t := ht
      have hexp : 1 ≤ Real.exp (-2 * a.re * t ^ 2 + 2 * b.re * t) := by
        rw [Real.one_le_exp_iff]
        nlinarith [sq_nonneg t]
      nlinarith
    · refine hcontra (Set.Iic 0) measurableSet_Iic Real.volume_Iic fun t ht => ?_
      rw [hns_eq t]
      have ht0 : t ≤ 0 := ht
      have hexp : 1 ≤ Real.exp (-2 * a.re * t ^ 2 + 2 * b.re * t) := by
        rw [Real.one_le_exp_iff]
        nlinarith [sq_nonneg t]
      nlinarith
  exact ⟨a, b, c, ha_pos, hψ_ae⟩
