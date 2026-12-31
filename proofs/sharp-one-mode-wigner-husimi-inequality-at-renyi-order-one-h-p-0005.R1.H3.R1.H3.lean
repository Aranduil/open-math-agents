import OMAReductions.R_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005_R1_H3_R1
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod

-- Problem: sharp-one-mode-wigner-husimi-inequality-at-renyi-order-one-h-p-0005.R1.H3.R1.H3
-- Proves exact closed-form Wigner L^1 norm (= 1) and Husimi L^{1/2} mass squared
-- (= 8 * π * ‖a + 1/2‖ / √(2 * a.re)) for all normalized pure Gaussian wavefunctions.
-- Credit: @knewberg

open MeasureTheory
open scoped ComplexConjugate
open OMA.S_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005

private lemma g_rpow_neg_quarter_sq :
    (Real.rpow Real.pi (-(1 : ℝ) / 4)) ^ 2 = (Real.sqrt Real.pi)⁻¹ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  change (Real.pi ^ (-(1 : ℝ) / 4)) ^ 2 = (Real.sqrt Real.pi)⁻¹
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpi.le]
  norm_num
  rw [Real.rpow_neg hpi.le, Real.sqrt_eq_rpow]

private lemma g_norm_cpow_half (z : ℂ) (hz : z ≠ 0) :
    ‖z ^ (1 / 2 : ℂ)‖ = Real.sqrt ‖z‖ := by
  have hmul : z ^ (1 / 2 : ℂ) * z ^ (1 / 2 : ℂ) = z := by
    rw [← Complex.cpow_add _ _ hz]
    norm_num
  have hnm : ‖z ^ (1 / 2 : ℂ)‖ * ‖z ^ (1 / 2 : ℂ)‖ = ‖z‖ := by
    rw [← norm_mul, hmul]
  exact (Real.sqrt_eq_iff_mul_self_eq (norm_nonneg z) (norm_nonneg _)).mpr hnm.symm |>.symm

private lemma g_normalization (a b c : ℂ) (ha : 0 < a.re)
    (hg : IsWavefunction (fun t : ℝ => c * Complex.exp (-a * (t : ℂ) ^ 2 + b * (t : ℂ)))) :
    Complex.normSq c * Real.exp (b.re ^ 2 / (2 * a.re)) = Real.sqrt (2 * a.re / Real.pi) := by
  have h2a : 0 < 2 * a.re := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hns : ∀ t : ℝ,
      Complex.normSq (c * Complex.exp (-a * (t : ℂ) ^ 2 + b * (t : ℂ))) =
        (Complex.normSq c * Real.exp (b.re ^ 2 / (2 * a.re))) *
          Real.exp (-(2 * a.re) * (t - b.re / (2 * a.re)) ^ 2) := by
    intro t
    rw [map_mul, Complex.normSq_eq_norm_sq (Complex.exp _), Complex.norm_exp, sq, ← Real.exp_add]
    have hre : (-a * (t : ℂ) ^ 2 + b * (t : ℂ)).re = -a.re * t ^ 2 + b.re * t := by
      simp [Complex.add_re, Complex.mul_re, sq]
    rw [hre, mul_assoc, ← Real.exp_add]
    congr 2
    have ha_ne : a.re ≠ 0 := ha.ne'
    field_simp [ha_ne]
    ring
  have h1 := hg.2
  simp_rw [hns] at h1
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun t : ℝ => Real.exp (-(2 * a.re) * t ^ 2)) (b.re / (2 * a.re)),
    integral_gaussian (2 * a.re)] at h1
  have hsqrt_ne : Real.sqrt (Real.pi / (2 * a.re)) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by positivity)
  have hinv : (Real.sqrt (Real.pi / (2 * a.re)))⁻¹ = Real.sqrt (2 * a.re / Real.pi) := by
    rw [← Real.sqrt_inv, inv_div]
  have hsolve : Complex.normSq c * Real.exp (b.re ^ 2 / (2 * a.re)) =
      (Real.sqrt (Real.pi / (2 * a.re)))⁻¹ := by
    exact eq_inv_of_mul_eq_one_left h1
  rw [hsolve, hinv]

private lemma g_pureWigner_eq (a b c : ℂ) (ha : 0 < a.re)
    (hg : IsWavefunction (fun t : ℝ => c * Complex.exp (-a * (t : ℂ) ^ 2 + b * (t : ℂ))))
    (xp : PhaseSpace) :
    pureWigner (fun t : ℝ => c * Complex.exp (-a * (t : ℂ) ^ 2 + b * (t : ℂ))) xp =
      Real.exp (-(2 * a.re) * (xp.1 - b.re / (2 * a.re)) ^ 2 -
        (1 / (2 * a.re)) * (xp.2 + 2 * a.im * xp.1 - b.im) ^ 2) / Real.pi := by
  have h2a : 0 < 2 * a.re := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  unfold pureWigner
  congr 1
  have hintegrand : ∀ y : ℝ,
      conj (c * Complex.exp (-a * ((xp.1 + y : ℝ) : ℂ) ^ 2 + b * ((xp.1 + y : ℝ) : ℂ))) *
        (c * Complex.exp (-a * ((xp.1 - y : ℝ) : ℂ) ^ 2 + b * ((xp.1 - y : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ)) =
      ((Complex.normSq c * Real.exp (b.re ^ 2 / (2 * a.re)) *
          Real.exp (-(2 * a.re) * (xp.1 - b.re / (2 * a.re)) ^ 2) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((2 * (xp.2 + 2 * a.im * xp.1 - b.im) : ℝ) : ℂ) * (y : ℂ)) *
          Complex.exp (-((2 * a.re : ℝ) : ℂ) * (y : ℂ) ^ 2)) := by
    intro y
    simp only [map_mul, ← Complex.exp_conj]
    have hcc : conj c * c = (Complex.normSq c : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    set ar : ℝ := a.re
    set ai : ℝ := a.im
    set br : ℝ := b.re
    set bi : ℝ := b.im
    have ha_split : a = (ar : ℂ) + (ai : ℂ) * Complex.I := (Complex.re_add_im a).symm
    have hb_split : b = (br : ℂ) + (bi : ℂ) * Complex.I := (Complex.re_add_im b).symm
    have ha_conj : conj a = (ar : ℂ) - (ai : ℂ) * Complex.I := by
      conv_lhs => rw [ha_split]
      simp [sub_eq_add_neg]
    have hb_conj : conj b = (br : ℂ) - (bi : ℂ) * Complex.I := by
      conv_lhs => rw [hb_split]
      simp [sub_eq_add_neg]
    have hexp :
        Complex.exp (conj (-a * ((xp.1 + y : ℝ) : ℂ) ^ 2 + b * ((xp.1 + y : ℝ) : ℂ))) *
          Complex.exp (-a * ((xp.1 - y : ℝ) : ℂ) ^ 2 + b * ((xp.1 - y : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ)) =
        Complex.exp ((br ^ 2 / (2 * ar) : ℝ) : ℂ) *
          Complex.exp ((-(2 * ar) * (xp.1 - br / (2 * ar)) ^ 2 : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((2 * (xp.2 + 2 * ai * xp.1 - bi) : ℝ) : ℂ) * (y : ℂ)) *
            Complex.exp (-((2 * ar : ℝ) : ℂ) * (y : ℂ) ^ 2)) := by
      simp only [← Complex.exp_add]
      congr 1
      simp only [map_add, map_neg, map_mul, map_pow, Complex.conj_ofReal]
      rw [ha_conj, hb_conj, ha_split, hb_split]
      have har_c : (ar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      push_cast
      field_simp [har_c]
      ring
    calc
      conj c * Complex.exp (conj (-a * ((xp.1 + y : ℝ) : ℂ) ^ 2 + b * ((xp.1 + y : ℝ) : ℂ))) *
          (c * Complex.exp (-a * ((xp.1 - y : ℝ) : ℂ) ^ 2 + b * ((xp.1 - y : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))
          = (conj c * c) *
            (Complex.exp (conj (-a * ((xp.1 + y : ℝ) : ℂ) ^ 2 + b * ((xp.1 + y : ℝ) : ℂ))) *
              Complex.exp (-a * ((xp.1 - y : ℝ) : ℂ) ^ 2 + b * ((xp.1 - y : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))) := by ring
      _ = (Complex.normSq c : ℂ) *
            (Complex.exp ((br ^ 2 / (2 * ar) : ℝ) : ℂ) *
              Complex.exp ((-(2 * ar) * (xp.1 - br / (2 * ar)) ^ 2 : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((2 * (xp.2 + 2 * ai * xp.1 - bi) : ℝ) : ℂ) * (y : ℂ)) *
                Complex.exp (-((2 * ar : ℝ) : ℂ) * (y : ℂ) ^ 2))) := by rw [hcc, hexp]
      _ = ((Complex.normSq c * Real.exp (br ^ 2 / (2 * ar)) *
            Real.exp (-(2 * ar) * (xp.1 - br / (2 * ar)) ^ 2) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((2 * (xp.2 + 2 * ai * xp.1 - bi) : ℝ) : ℂ) * (y : ℂ)) *
              Complex.exp (-((2 * ar : ℝ) : ℂ) * (y : ℂ) ^ 2)) := by
            simp only [Complex.ofReal_mul, Complex.ofReal_exp]
            ring
  simp_rw [hintegrand]
  rw [integral_const_mul, fourierIntegral_gaussian (by simpa using h2a : (0 : ℝ) < ((2 * a.re : ℝ) : ℂ).re)]
  have hcpow : ((Real.pi : ℂ) / ((2 * a.re : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      (Real.sqrt (Real.pi / (2 * a.re)) : ℂ) := by
    have hcast : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hcast, ← Complex.ofReal_div, ← Complex.ofReal_cpow (by positivity), Real.sqrt_eq_rpow]
  have hcexp :
      Complex.exp (-((2 * (xp.2 + 2 * a.im * xp.1 - b.im) : ℝ) : ℂ) ^ 2 / (4 * ((2 * a.re : ℝ) : ℂ))) =
      ((Real.exp (-(1 / (2 * a.re)) * (xp.2 + 2 * a.im * xp.1 - b.im) ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    field_simp
    ring
  rw [hcpow, hcexp, g_normalization a b c ha hg]
  have hprod :
      ((Real.sqrt (2 * a.re / Real.pi) * Real.exp (-(2 * a.re) * (xp.1 - b.re / (2 * a.re)) ^ 2) : ℝ) : ℂ) *
        ((Real.sqrt (Real.pi / (2 * a.re)) : ℂ) *
          ((Real.exp (-(1 / (2 * a.re)) * (xp.2 + 2 * a.im * xp.1 - b.im) ^ 2) : ℝ) : ℂ)) =
      ((Real.exp (-(2 * a.re) * (xp.1 - b.re / (2 * a.re)) ^ 2 -
        (1 / (2 * a.re)) * (xp.2 + 2 * a.im * xp.1 - b.im) ^ 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    have hsq1 : Real.sqrt (2 * a.re / Real.pi) * Real.sqrt (Real.pi / (2 * a.re)) = 1 := by
      have hmul1 : (2 * a.re / Real.pi) * (Real.pi / (2 * a.re)) = 1 := by field_simp
      rw [← Real.sqrt_mul (by positivity), hmul1, Real.sqrt_one]
    calc
      Real.sqrt (2 * a.re / Real.pi) * Real.exp (-(2 * a.re) * (xp.1 - b.re / (2 * a.re)) ^ 2) *
          (Real.sqrt (Real.pi / (2 * a.re)) * Real.exp (-(1 / (2 * a.re)) * (xp.2 + 2 * a.im * xp.1 - b.im) ^ 2))
          = (Real.sqrt (2 * a.re / Real.pi) * Real.sqrt (Real.pi / (2 * a.re))) *
            (Real.exp (-(2 * a.re) * (xp.1 - b.re / (2 * a.re)) ^ 2) *
              Real.exp (-(1 / (2 * a.re)) * (xp.2 + 2 * a.im * xp.1 - b.im) ^ 2)) := by ring
      _ = Real.exp (-(2 * a.re) * (xp.1 - b.re / (2 * a.re)) ^ 2 -
            (1 / (2 * a.re)) * (xp.2 + 2 * a.im * xp.1 - b.im) ^ 2) := by
            rw [hsq1, one_mul, ← Real.exp_add]
            congr 1; ring
  rw [hprod, Complex.ofReal_re]

private lemma g_integral_skew_gaussian (α β γ x0 y0 : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    (∫ xp : PhaseSpace, Real.exp (-α * (xp.1 - x0) ^ 2 - β * (xp.2 + γ * xp.1 - y0) ^ 2)) =
      Real.pi / Real.sqrt (α * β) := by
  have hint : Integrable (fun xp : PhaseSpace =>
      Real.exp (-α * (xp.1 - x0) ^ 2 - β * (xp.2 + γ * xp.1 - y0) ^ 2)) volume := by
    have hcont : Continuous (fun xp : PhaseSpace =>
        Real.exp (-α * (xp.1 - x0) ^ 2 - β * (xp.2 + γ * xp.1 - y0) ^ 2)) := by fun_prop
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hm : AEMeasurable (fun xp : ℝ × ℝ =>
        ENNReal.ofReal (Real.exp (-α * (xp.1 - x0) ^ 2 - β * (xp.2 + γ * xp.1 - y0) ^ 2)))
        (volume.prod volume) := hcont.measurable.ennreal_ofReal.aemeasurable
    have hfin : (∫⁻ xp : PhaseSpace,
        ‖Real.exp (-α * (xp.1 - x0) ^ 2 - β * (xp.2 + γ * xp.1 - y0) ^ 2)‖ₑ) =
        ∫⁻ xp : ℝ × ℝ,
          ENNReal.ofReal (Real.exp (-α * (xp.1 - x0) ^ 2 - β * (xp.2 + γ * xp.1 - y0) ^ 2)) ∂(volume.prod volume) := by
      refine lintegral_congr fun xp => Real.enorm_eq_ofReal (Real.exp_pos _).le
    rw [hfin, lintegral_prod _ hm]
    have hinner : ∀ x : ℝ,
        (∫⁻ p : ℝ, ENNReal.ofReal (Real.exp (-α * (x - x0) ^ 2 - β * (p + γ * x - y0) ^ 2))) =
        ENNReal.ofReal (Real.exp (-α * (x - x0) ^ 2) * Real.sqrt (Real.pi / β)) := by
      intro x
      have hsplit : ∀ p : ℝ, Real.exp (-α * (x - x0) ^ 2 - β * (p + γ * x - y0) ^ 2) =
          Real.exp (-α * (x - x0) ^ 2) * Real.exp (-β * (p + (γ * x - y0)) ^ 2) := by
        intro p; rw [← Real.exp_add]; congr 1; ring
      have hint_p : Integrable (fun p : ℝ => Real.exp (-β * (p + (γ * x - y0)) ^ 2)) volume :=
        (integrable_exp_neg_mul_sq hβ).comp_add_right (γ * x - y0)
      simp_rw [hsplit]
      rw [← ofReal_integral_eq_lintegral_ofReal (hint_p.const_mul _)
        (Filter.Eventually.of_forall fun _ => by positivity),
        integral_const_mul, integral_add_right_eq_self (fun p : ℝ => Real.exp (-β * p ^ 2)),
        integral_gaussian β]
    simp_rw [hinner]
    have hint_x : Integrable (fun x : ℝ => Real.exp (-α * (x - x0) ^ 2) * Real.sqrt (Real.pi / β)) volume := by
      have hx : Integrable (fun x : ℝ => Real.exp (-α * (x - x0) ^ 2)) volume := by
        simpa [sub_eq_add_neg] using (integrable_exp_neg_mul_sq hα).comp_sub_right x0
      exact hx.mul_const _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_x (Filter.Eventually.of_forall fun _ => by positivity)]
    exact ENNReal.ofReal_lt_top
  change (∫ xp : ℝ × ℝ, Real.exp (-α * (xp.1 - x0) ^ 2 - β * (xp.2 + γ * xp.1 - y0) ^ 2) ∂(volume.prod volume)) = _
  rw [integral_prod _ hint]
  have hinner : ∀ x : ℝ,
      (∫ p : ℝ, Real.exp (-α * (x - x0) ^ 2 - β * (p + γ * x - y0) ^ 2)) =
      Real.exp (-α * (x - x0) ^ 2) * Real.sqrt (Real.pi / β) := by
    intro x
    have hsplit : (fun p : ℝ => Real.exp (-α * (x - x0) ^ 2 - β * (p + γ * x - y0) ^ 2)) =
        fun p : ℝ => Real.exp (-α * (x - x0) ^ 2) * Real.exp (-β * (p + (γ * x - y0)) ^ 2) := by
      ext p; rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, integral_const_mul,
      integral_add_right_eq_self (fun p : ℝ => Real.exp (-β * p ^ 2)) (γ * x - y0),
      integral_gaussian β]
  simp_rw [hinner]
  rw [integral_mul_const, integral_sub_right_eq_self (fun x : ℝ => Real.exp (-α * x ^ 2)) x0,
    integral_gaussian α, ← Real.sqrt_mul (by positivity)]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsimp : Real.pi / α * (Real.pi / β) = Real.pi ^ 2 / (α * β) := by ring
  rw [hsimp, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hpi.le]

private lemma g_sqrt_pureHusimi_eq (a b c : ℂ) (ha : 0 < a.re)
    (hg : IsWavefunction (fun t : ℝ => c * Complex.exp (-a * (t : ℂ) ^ 2 + b * (t : ℂ))))
    (xp : PhaseSpace) :
    Real.sqrt (pureHusimi (fun t : ℝ => c * Complex.exp (-a * (t : ℂ) ^ 2 + b * (t : ℂ))) xp) =
      (Real.sqrt (Real.sqrt (2 * a.re)) / (Real.sqrt (2 * Real.pi) * Real.sqrt ‖a + (1 / 2 : ℂ)‖)) *
        Real.exp (-(a.re / (2 * (a.re + 1 / 2))) * (xp.1 - b.re / (2 * a.re)) ^ 2 -
          ((a.re + 1 / 2) / (4 * Complex.normSq (a + (1 / 2 : ℂ)))) *
            (xp.2 + (a.im / (a.re + 1 / 2)) * xp.1 - (b.im - (a.im / (a.re + 1 / 2)) * b.re)) ^ 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2a : 0 < 2 * a.re := by linarith
  set A : ℂ := a + (1 / 2 : ℂ)
  have hAre : A.re = a.re + 1 / 2 := by simp [A]
  have hAim : A.im = a.im := by simp [A]
  have hAre_pos : 0 < A.re := by linarith
  have hA_ne : A ≠ 0 := by intro h; rw [h, Complex.zero_re] at hAre_pos; linarith
  have hAns_pos : 0 < Complex.normSq A := Complex.normSq_pos.mpr hA_ne
  have hAnorm_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA_ne
  have hsqrtQ : Real.sqrt (pureHusimi (fun t : ℝ => c * Complex.exp (-a * (t : ℂ) ^ 2 + b * (t : ℂ))) xp) =
      ‖∫ t : ℝ, conj (coherent xp t) * (c * Complex.exp (-a * (t : ℂ) ^ 2 + b * (t : ℂ)))‖ /
        Real.sqrt (2 * Real.pi) := by
    unfold pureHusimi
    rw [Complex.normSq_eq_norm_sq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  rw [hsqrtQ]
  have hint_eq : (∫ t : ℝ, conj (coherent xp t) * (c * Complex.exp (-a * (t : ℂ) ^ 2 + b * (t : ℂ)))) =
      (((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) * c) *
        (((Real.pi : ℂ) / A) ^ (1 / 2 : ℂ) *
          Complex.exp (((-(xp.1 ^ 2 / 2 : ℝ) : ℂ) + Complex.I * ((xp.2 * xp.1 / 2 : ℝ) : ℂ)) -
            (((xp.1 : ℂ) + b - Complex.I * (xp.2 : ℂ)) ^ 2) / (4 * (-A)))) := by
    have hpt : ∀ t : ℝ,
        conj (coherent xp t) * (c * Complex.exp (-a * (t : ℂ) ^ 2 + b * (t : ℂ))) =
        (((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) * c) *
          Complex.exp ((-A) * (t : ℂ) ^ 2 + ((xp.1 : ℂ) + b - Complex.I * (xp.2 : ℂ)) * (t : ℂ) +
            ((-(xp.1 ^ 2 / 2 : ℝ) : ℂ) + Complex.I * ((xp.2 * xp.1 / 2 : ℝ) : ℂ))) := by
      intro t
      unfold coherent
      simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
      have hexp :
          Complex.exp ((-((t - xp.1) ^ 2) / 2 : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((xp.2 * (t - xp.1 / 2) : ℝ) : ℂ)) *
            Complex.exp (-a * (t : ℂ) ^ 2 + b * (t : ℂ)) =
          Complex.exp ((-A) * (t : ℂ) ^ 2 + ((xp.1 : ℂ) + b - Complex.I * (xp.2 : ℂ)) * (t : ℂ) +
            ((-(xp.1 ^ 2 / 2 : ℝ) : ℂ) + Complex.I * ((xp.2 * xp.1 / 2 : ℝ) : ℂ))) := by
        simp only [← Complex.exp_add]
        congr 1
        dsimp only [A]
        push_cast
        ring
      calc
        ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
            Complex.exp ((-((t - xp.1) ^ 2) / 2 : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((xp.2 * (t - xp.1 / 2) : ℝ) : ℂ)) *
            (c * Complex.exp (-a * (t : ℂ) ^ 2 + b * (t : ℂ)))
            = (((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) * c) *
              (Complex.exp ((-((t - xp.1) ^ 2) / 2 : ℝ) : ℂ) *
                Complex.exp (-Complex.I * ((xp.2 * (t - xp.1 / 2) : ℝ) : ℂ)) *
                Complex.exp (-a * (t : ℂ) ^ 2 + b * (t : ℂ))) := by ring
        _ = _ := by rw [hexp]
    simp_rw [hpt]
    rw [integral_const_mul]
    congr 1
    have hnegA : (-A).re < 0 := by simp [hAre_pos]
    have hq := integral_cexp_quadratic hnegA ((xp.1 : ℂ) + b - Complex.I * (xp.2 : ℂ))
      ((-(xp.1 ^ 2 / 2 : ℝ) : ℂ) + Complex.I * ((xp.2 * xp.1 / 2 : ℝ) : ℂ))
    rw [neg_neg] at hq
    exact hq
  rw [hint_eq]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hrpow_pos : 0 < Real.rpow Real.pi (-(1 : ℝ) / 4) := Real.rpow_pos_of_pos hpi (-(1 : ℝ) / 4)
  rw [abs_of_pos hrpow_pos]
  have hdiv_ne : ((Real.pi : ℂ) / A) ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr hpi.ne') hA_ne
  rw [g_norm_cpow_half _ hdiv_ne, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi,
    Complex.norm_exp]
  -- Compute the exact real part of the exponent!
  have hexp_re :
      (((-(xp.1 ^ 2 / 2 : ℝ) : ℂ) + Complex.I * ((xp.2 * xp.1 / 2 : ℝ) : ℂ)) -
        (((xp.1 : ℂ) + b - Complex.I * (xp.2 : ℂ)) ^ 2) / (4 * (-A))).re =
      b.re ^ 2 / (4 * a.re) -
        (a.re / (2 * (a.re + 1 / 2))) * (xp.1 - b.re / (2 * a.re)) ^ 2 -
        ((a.re + 1 / 2) / (4 * Complex.normSq A)) *
          (xp.2 + (a.im / (a.re + 1 / 2)) * xp.1 - (b.im - (a.im / (a.re + 1 / 2)) * b.re)) ^ 2 := by
    set w : ℂ := (xp.1 : ℂ) + b - Complex.I * (xp.2 : ℂ)
    have hwr : w.re = xp.1 + b.re := by simp [w]
    have hwi : w.im = b.im - xp.2 := by simp [w]
    have hdiv_eq : w ^ 2 / (4 * (-A)) = -(w ^ 2 / (4 * A)) := by ring
    have hsub_eq : ((-(xp.1 ^ 2 / 2 : ℝ) : ℂ) + Complex.I * ((xp.2 * xp.1 / 2 : ℝ) : ℂ)) -
        w ^ 2 / (4 * (-A)) =
        ((-(xp.1 ^ 2 / 2 : ℝ) : ℂ) + Complex.I * ((xp.2 * xp.1 / 2 : ℝ) : ℂ)) + w ^ 2 / (4 * A) := by
      rw [hdiv_eq, sub_neg_eq_add]
    rw [hsub_eq, Complex.add_re]
    have hre1 : ((-(xp.1 ^ 2 / 2 : ℝ) : ℂ) + Complex.I * ((xp.2 * xp.1 / 2 : ℝ) : ℂ)).re = -(xp.1 ^ 2 / 2) := by
      rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re]
      simp
    have hre2 : (w ^ 2 / (4 * A)).re =
        (A.re * (w.re ^ 2 - w.im ^ 2) + 2 * A.im * w.re * w.im) / (4 * Complex.normSq A) := by
      rw [Complex.div_re, sq, Complex.mul_re, Complex.mul_im]
      have h4A : Complex.normSq (4 * A) = 16 * Complex.normSq A := by
        rw [map_mul]; norm_num
      have h4Ar : (4 * A).re = 4 * A.re := by simp
      have h4Ai : (4 * A).im = 4 * A.im := by simp
      rw [h4A, h4Ar, h4Ai]
      field_simp
      ring
    rw [hre1, hre2, hwr, hwi, hAre, hAim]
    have hAns_eq : Complex.normSq A = (a.re + 1 / 2) ^ 2 + a.im ^ 2 := by
      rw [Complex.normSq_apply, hAre, hAim]; ring
    have hAr_ne : a.re + 1 / 2 ≠ 0 := by linarith
    have ha_ne : a.re ≠ 0 := ha.ne'
    have hAns_ne : Complex.normSq A ≠ 0 := hAns_pos.ne'
    field_simp [hAr_ne, ha_ne, hAns_ne]
    rw [hAns_eq]
    ring
  rw [hexp_re]
  have hexp_split :
      Real.exp (b.re ^ 2 / (4 * a.re) -
        (a.re / (2 * (a.re + 1 / 2))) * (xp.1 - b.re / (2 * a.re)) ^ 2 -
        ((a.re + 1 / 2) / (4 * Complex.normSq A)) *
          (xp.2 + (a.im / (a.re + 1 / 2)) * xp.1 - (b.im - (a.im / (a.re + 1 / 2)) * b.re)) ^ 2) =
      Real.exp (b.re ^ 2 / (4 * a.re)) *
        Real.exp (-(a.re / (2 * (a.re + 1 / 2))) * (xp.1 - b.re / (2 * a.re)) ^ 2 -
          ((a.re + 1 / 2) / (4 * Complex.normSq A)) *
            (xp.2 + (a.im / (a.re + 1 / 2)) * xp.1 - (b.im - (a.im / (a.re + 1 / 2)) * b.re)) ^ 2) := by
    rw [← Real.exp_add]
    congr 1; ring
  rw [hexp_split]
  -- Simplify prefactor: π^(-1/4) * ‖c‖ * exp(b.re^2 / (4 a.re)) * √(π / ‖A‖) / √(2 π)
  have hc_norm : ‖c‖ * Real.exp (b.re ^ 2 / (4 * a.re)) = Real.sqrt (Real.sqrt (2 * a.re / Real.pi)) := by
    have hsq := g_normalization a b c ha hg
    have hlhs : (‖c‖ * Real.exp (b.re ^ 2 / (4 * a.re))) ^ 2 =
        Complex.normSq c * Real.exp (b.re ^ 2 / (2 * a.re)) := by
      rw [mul_pow, ← Complex.normSq_eq_norm_sq, sq, ← Real.exp_add]
      congr 2; ring
    have hnn : 0 ≤ ‖c‖ * Real.exp (b.re ^ 2 / (4 * a.re)) := by positivity
    rw [← Real.sqrt_sq hnn, hlhs, hsq]
  have hpre :
      Real.rpow Real.pi (-(1 : ℝ) / 4) * ‖c‖ *
        (Real.sqrt (Real.pi / ‖A‖) * Real.exp (b.re ^ 2 / (4 * a.re))) / Real.sqrt (2 * Real.pi) =
      Real.sqrt (Real.sqrt (2 * a.re)) / (Real.sqrt (2 * Real.pi) * Real.sqrt ‖A‖) := by
    have hrearr :
        Real.rpow Real.pi (-(1 : ℝ) / 4) * ‖c‖ *
          (Real.sqrt (Real.pi / ‖A‖) * Real.exp (b.re ^ 2 / (4 * a.re))) =
        (Real.rpow Real.pi (-(1 : ℝ) / 4) * Real.sqrt (Real.pi / ‖A‖)) *
          (‖c‖ * Real.exp (b.re ^ 2 / (4 * a.re))) := by ring
    rw [hrearr, hc_norm]
    have h1 : Real.rpow Real.pi (-(1 : ℝ) / 4) * Real.sqrt (Real.pi / ‖A‖) *
        Real.sqrt (Real.sqrt (2 * a.re / Real.pi)) =
        Real.sqrt (Real.sqrt (2 * a.re)) / Real.sqrt ‖A‖ := by
      have hl_nn : 0 ≤ Real.rpow Real.pi (-(1 : ℝ) / 4) * Real.sqrt (Real.pi / ‖A‖) *
          Real.sqrt (Real.sqrt (2 * a.re / Real.pi)) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hpi.le _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      have hr_nn : 0 ≤ Real.sqrt (Real.sqrt (2 * a.re)) / Real.sqrt ‖A‖ := by positivity
      rw [← Real.sqrt_sq hl_nn, ← Real.sqrt_sq hr_nn]
      congr 1
      rw [mul_pow, mul_pow, div_pow, g_rpow_neg_quarter_sq,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sqrt_div (by positivity)]
      have hsqpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr hpi
      have hAn : ‖A‖ ≠ 0 := hAnorm_pos.ne'
      field_simp [hsqpi, hAn]
      rw [Real.sq_sqrt hpi.le]
    rw [h1, div_div, mul_comm (Real.sqrt ‖A‖)]
  calc
    Real.rpow Real.pi (-(1 : ℝ) / 4) * ‖c‖ *
        (Real.sqrt (Real.pi / ‖A‖) *
          (Real.exp (b.re ^ 2 / (4 * a.re)) *
            Real.exp (-(a.re / (2 * (a.re + 1 / 2))) * (xp.1 - b.re / (2 * a.re)) ^ 2 -
              ((a.re + 1 / 2) / (4 * Complex.normSq A)) *
                (xp.2 + (a.im / (a.re + 1 / 2)) * xp.1 - (b.im - (a.im / (a.re + 1 / 2)) * b.re)) ^ 2))) /
        Real.sqrt (2 * Real.pi)
        = (Real.rpow Real.pi (-(1 : ℝ) / 4) * ‖c‖ *
            (Real.sqrt (Real.pi / ‖A‖) * Real.exp (b.re ^ 2 / (4 * a.re))) / Real.sqrt (2 * Real.pi)) *
          Real.exp (-(a.re / (2 * (a.re + 1 / 2))) * (xp.1 - b.re / (2 * a.re)) ^ 2 -
            ((a.re + 1 / 2) / (4 * Complex.normSq A)) *
              (xp.2 + (a.im / (a.re + 1 / 2)) * xp.1 - (b.im - (a.im / (a.re + 1 / 2)) * b.re)) ^ 2) := by
          ring
    _ = _ := by rw [hpre]

theorem OMA.solution :
    OMA.R_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005_R1_H3_R1.H3 := by
  intro a b c ha hg
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2a : 0 < 2 * a.re := by linarith
  constructor
  · have heq : (fun xp : PhaseSpace =>
        |pureWigner (fun t : ℝ => c * Complex.exp (-a * (t : ℂ) ^ 2 + b * (t : ℂ))) xp|) =
        fun xp : PhaseSpace =>
          Real.exp (-(2 * a.re) * (xp.1 - b.re / (2 * a.re)) ^ 2 -
            (1 / (2 * a.re)) * (xp.2 + 2 * a.im * xp.1 - b.im) ^ 2) / Real.pi := by
      ext xp
      rw [g_pureWigner_eq a b c ha hg xp, abs_of_pos (by positivity)]
    rw [heq, integral_div,
      g_integral_skew_gaussian (2 * a.re) (1 / (2 * a.re)) (2 * a.im) (b.re / (2 * a.re)) b.im h2a (by positivity)]
    have hmul : (2 * a.re) * (1 / (2 * a.re)) = 1 := by field_simp
    rw [hmul, Real.sqrt_one, div_one, div_self hpi.ne']
  · set A : ℂ := a + (1 / 2 : ℂ)
    have hAre_pos : 0 < a.re + 1 / 2 := by linarith
    have hA_ne : A ≠ 0 := by
      intro h
      have hre : A.re = a.re + 1 / 2 := by simp [A]
      rw [h, Complex.zero_re] at hre
      linarith
    have hAns_pos : 0 < Complex.normSq A := Complex.normSq_pos.mpr hA_ne
    have hAnorm_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA_ne
    have heq : (fun xp : PhaseSpace =>
        Real.sqrt (pureHusimi (fun t : ℝ => c * Complex.exp (-a * (t : ℂ) ^ 2 + b * (t : ℂ))) xp)) =
        fun xp : PhaseSpace =>
          (Real.sqrt (Real.sqrt (2 * a.re)) / (Real.sqrt (2 * Real.pi) * Real.sqrt ‖A‖)) *
            Real.exp (-(a.re / (2 * (a.re + 1 / 2))) * (xp.1 - b.re / (2 * a.re)) ^ 2 -
              ((a.re + 1 / 2) / (4 * Complex.normSq A)) *
                (xp.2 + (a.im / (a.re + 1 / 2)) * xp.1 - (b.im - (a.im / (a.re + 1 / 2)) * b.re)) ^ 2) := by
      ext xp
      exact g_sqrt_pureHusimi_eq a b c ha hg xp
    rw [heq, integral_const_mul,
      g_integral_skew_gaussian (a.re / (2 * (a.re + 1 / 2)))
        ((a.re + 1 / 2) / (4 * Complex.normSq A))
        (a.im / (a.re + 1 / 2)) (b.re / (2 * a.re)) (b.im - (a.im / (a.re + 1 / 2)) * b.re)
        (by positivity) (by positivity)]
    have hprod_ab : (a.re / (2 * (a.re + 1 / 2))) * ((a.re + 1 / 2) / (4 * Complex.normSq A)) =
        a.re / (8 * Complex.normSq A) := by
      field_simp
      ring
    rw [hprod_ab, mul_pow, div_pow, div_pow, mul_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Complex.normSq_eq_norm_sq]
    have hpi_ne : Real.pi ≠ 0 := hpi.ne'
    have hAn_ne : ‖A‖ ≠ 0 := hAnorm_pos.ne'
    have ha_ne : a.re ≠ 0 := ha.ne'
    have hsqrt2a_ne : Real.sqrt (2 * a.re) ≠ 0 := Real.sqrt_ne_zero'.mpr h2a
    field_simp [hpi_ne, hAn_ne, ha_ne, hsqrt2a_ne]
    rw [Real.sq_sqrt h2a.le]
