import OMAReductions.R_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005_R1
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

-- Reduction sharp-one-mode-wigner-husimi-inequality-at-renyi-order-one-h-p-0005.R1.H3.R1
-- Credit: @knewberg
-- Reduces pure-state coherent rigidity (R1.H3) via Hudson's theorem and the
-- exact Gaussian Wigner/Husimi formulas to strict inequality on Wigner-negative pure states.

namespace OMA.R_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005_R1_H3_R1

open MeasureTheory
open scoped ComplexConjugate
open OMA.S_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005

private lemma rpow_neg_quarter_sq :
    (Real.rpow Real.pi (-(1 : ℝ) / 4)) ^ 2 = (Real.sqrt Real.pi)⁻¹ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  change (Real.pi ^ (-(1 : ℝ) / 4)) ^ 2 = (Real.sqrt Real.pi)⁻¹
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpi.le]
  norm_num
  rw [Real.rpow_neg hpi.le, Real.sqrt_eq_rpow]

private lemma rpow_quarter_mul_neg_quarter :
    Real.rpow Real.pi ((1 : ℝ) / 4) * Real.rpow Real.pi (-(1 : ℝ) / 4) = 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  change Real.pi ^ ((1 : ℝ) / 4) * Real.pi ^ (-(1 : ℝ) / 4) = 1
  rw [← Real.rpow_add hpi]
  norm_num

private lemma coherent_normSq (xp : PhaseSpace) (t : ℝ) :
    Complex.normSq (coherent xp t) =
      (Real.sqrt Real.pi)⁻¹ * Real.exp (-((t - xp.1) ^ 2)) := by
  unfold coherent
  simp only [map_mul, Complex.normSq_ofReal]
  have h1 : Complex.normSq (Complex.exp ((-((t - xp.1) ^ 2) / 2 : ℝ) : ℂ)) =
      Real.exp (-((t - xp.1) ^ 2)) := by
    rw [← Complex.ofReal_exp, Complex.normSq_ofReal, ← Real.exp_add]
    congr 1
    ring
  have h2 : Complex.normSq (Complex.exp (Complex.I * ((xp.2 * (t - xp.1 / 2) : ℝ) : ℂ))) = 1 := by
    rw [mul_comm Complex.I, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    norm_num
  rw [h1, h2, mul_one, ← sq, rpow_neg_quarter_sq]

private lemma coherent_normSq_integral (xp : PhaseSpace) :
    (∫ t : ℝ, Complex.normSq (coherent xp t)) = 1 := by
  simp_rw [coherent_normSq]
  rw [integral_const_mul]
  have hval : (∫ t : ℝ, Real.exp (-((t - xp.1) ^ 2))) = Real.sqrt Real.pi := by
    rw [integral_sub_right_eq_self (fun t : ℝ => Real.exp (-(t ^ 2))) xp.1]
    have hg := integral_gaussian (1 : ℝ)
    simpa using hg
  rw [hval, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr Real.pi_pos)]

private lemma measurePreserving_sub_left_real (x : ℝ) :
    MeasurePreserving (fun y : ℝ => x - y) (volume : Measure ℝ) volume :=
  Measure.measurePreserving_sub_left (volume : Measure ℝ) x

private lemma isWavefunction_of_ae_eq {ψ φ : Wavefunction}
    (hψ : IsWavefunction ψ) (hae : ψ =ᵐ[volume] φ) : IsWavefunction φ := by
  refine ⟨hψ.1.ae_eq hae, ?_⟩
  have hnorm : (fun t : ℝ => Complex.normSq (ψ t)) =ᵐ[volume] (fun t : ℝ => Complex.normSq (φ t)) :=
    hae.mono fun t ht => by dsimp only; rw [ht]
  rw [← integral_congr_ae hnorm]
  exact hψ.2

private lemma pureWigner_congr_ae {ψ φ : Wavefunction}
    (hae : ψ =ᵐ[volume] φ) (xp : PhaseSpace) :
    pureWigner ψ xp = pureWigner φ xp := by
  unfold pureWigner
  congr 2
  apply integral_congr_ae
  have h1 : (fun y : ℝ => ψ (xp.1 + y)) =ᵐ[volume] (fun y : ℝ => φ (xp.1 + y)) :=
    (MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) xp.1).quasiMeasurePreserving.ae_eq_comp hae
  have h2 : (fun y : ℝ => ψ (xp.1 - y)) =ᵐ[volume] (fun y : ℝ => φ (xp.1 - y)) :=
    (measurePreserving_sub_left_real xp.1).quasiMeasurePreserving.ae_eq_comp hae
  filter_upwards [h1, h2] with y hy1 hy2
  rw [hy1, hy2]

private lemma pureHusimi_congr_ae {ψ φ : Wavefunction}
    (hae : ψ =ᵐ[volume] φ) (xp : PhaseSpace) :
    pureHusimi ψ xp = pureHusimi φ xp := by
  unfold pureHusimi
  congr 2
  apply integral_congr_ae
  filter_upwards [hae] with t ht
  rw [ht]

private lemma gaussian_half_eq_phase_mul_coherent (b c : ℂ) (t : ℝ) :
    let xp : PhaseSpace := (b.re, b.im)
    let phase : ℂ :=
      c * ((Real.rpow Real.pi ((1 : ℝ) / 4) : ℝ) : ℂ) *
        Complex.exp ((((b.re ^ 2) / 2 : ℝ) : ℂ) + Complex.I * (((b.im * b.re) / 2 : ℝ) : ℂ))
    c * Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2 + b * (t : ℂ)) = phase * coherent xp t := by
  dsimp only
  unfold coherent
  have hpi_cancel :
      ((Real.rpow Real.pi ((1 : ℝ) / 4) : ℝ) : ℂ) *
        ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, rpow_quarter_mul_neg_quarter]
    simp
  have hb : b = (b.re : ℂ) + (b.im : ℂ) * Complex.I := (Complex.re_add_im b).symm
  have hexp :
      Complex.exp ((((b.re ^ 2) / 2 : ℝ) : ℂ) + Complex.I * (((b.im * b.re) / 2 : ℝ) : ℂ)) *
        Complex.exp ((-((t - b.re) ^ 2) / 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((b.im * (t - b.re / 2) : ℝ) : ℂ)) =
      Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2 + b * (t : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    conv_rhs => rw [hb]
    push_cast
    ring
  calc
    c * Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2 + b * (t : ℂ))
        = c * 1 *
          (Complex.exp ((((b.re ^ 2) / 2 : ℝ) : ℂ) + Complex.I * (((b.im * b.re) / 2 : ℝ) : ℂ)) *
            Complex.exp ((-((t - b.re) ^ 2) / 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((b.im * (t - b.re / 2) : ℝ) : ℂ))) := by
          rw [mul_one, hexp]
    _ = c * (((Real.rpow Real.pi ((1 : ℝ) / 4) : ℝ) : ℂ) *
            ((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ)) *
          (Complex.exp ((((b.re ^ 2) / 2 : ℝ) : ℂ) + Complex.I * (((b.im * b.re) / 2 : ℝ) : ℂ)) *
            Complex.exp ((-((t - b.re) ^ 2) / 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((b.im * (t - b.re / 2) : ℝ) : ℂ))) := by
          rw [hpi_cancel]
    _ = c * ((Real.rpow Real.pi ((1 : ℝ) / 4) : ℝ) : ℂ) *
          Complex.exp ((((b.re ^ 2) / 2 : ℝ) : ℂ) + Complex.I * (((b.im * b.re) / 2 : ℝ) : ℂ)) *
          (((Real.rpow Real.pi (-(1 : ℝ) / 4) : ℝ) : ℂ) *
            Complex.exp ((-((t - b.re) ^ 2) / 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((b.im * (t - b.re / 2) : ℝ) : ℂ))) := by
          ring

def H1 : Prop :=
  ∀ (ψ : Wavefunction), IsWavefunction ψ →
    Integrable (fun xp : PhaseSpace => Real.sqrt (pureHusimi ψ xp)) volume →
    (∃ xp : PhaseSpace, pureWigner ψ xp < 0) →
    (∫ xp : PhaseSpace, |pureWigner ψ xp|) <
      ((∫ xp : PhaseSpace, Real.sqrt (pureHusimi ψ xp)) ^ 2) / (8 * Real.pi)

def H2 : Prop :=
  ∀ (ψ : Wavefunction), IsWavefunction ψ →
    (∀ xp : PhaseSpace, 0 ≤ pureWigner ψ xp) →
    ∃ (a b c : ℂ), 0 < a.re ∧
      ψ =ᵐ[volume] (fun t : ℝ => c * Complex.exp (-a * (t : ℂ) ^ 2 + b * (t : ℂ)))

def H3 : Prop :=
  ∀ (a b c : ℂ), 0 < a.re →
    IsWavefunction (fun t : ℝ => c * Complex.exp (-a * (t : ℂ) ^ 2 + b * (t : ℂ))) →
    (∫ xp : PhaseSpace,
        |pureWigner (fun t : ℝ => c * Complex.exp (-a * (t : ℂ) ^ 2 + b * (t : ℂ))) xp|) = 1 ∧
      (∫ xp : PhaseSpace,
        Real.sqrt (pureHusimi (fun t : ℝ => c * Complex.exp (-a * (t : ℂ) ^ 2 + b * (t : ℂ))) xp)) ^ 2 =
        8 * Real.pi * (‖a + (1 / 2 : ℂ)‖ / Real.sqrt (2 * a.re))

theorem main : H1 → H2 → H3 → OMA.R_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005_R1.H3 := by
  intro hH1 hH2 hH3 ψ hψ hQ heq
  by_cases hneg : ∃ xp : PhaseSpace, pureWigner ψ xp < 0
  · have hlt := hH1 ψ hψ hQ hneg
    linarith
  · push Not at hneg
    rcases hH2 ψ hψ hneg with ⟨a, b, c, ha, hae⟩
    let g : Wavefunction := fun t : ℝ => c * Complex.exp (-a * (t : ℂ) ^ 2 + b * (t : ℂ))
    have hg : IsWavefunction g := isWavefunction_of_ae_eq hψ hae
    have hW_eq : pureWigner ψ = pureWigner g := by
      ext xp; exact pureWigner_congr_ae hae xp
    have hQ_eq : pureHusimi ψ = pureHusimi g := by
      ext xp; exact pureHusimi_congr_ae hae xp
    rcases hH3 a b c ha hg with ⟨hWg1, hMg2⟩
    have hratio : ‖a + (1 / 2 : ℂ)‖ / Real.sqrt (2 * a.re) = 1 := by
      rw [hW_eq, hQ_eq, hWg1, hMg2] at heq
      have hpi : (8 * Real.pi : ℝ) ≠ 0 := by positivity
      rw [mul_div_cancel_left₀ _ hpi] at heq
      exact heq.symm
    have hsqrt_pos : 0 < Real.sqrt (2 * a.re) := Real.sqrt_pos.mpr (by linarith)
    have hnorm_eq : ‖a + (1 / 2 : ℂ)‖ = Real.sqrt (2 * a.re) := by
      have h := (div_eq_iff hsqrt_pos.ne').mp hratio
      simpa using h
    have hsq : Complex.normSq (a + (1 / 2 : ℂ)) = 2 * a.re := by
      rw [Complex.normSq_eq_norm_sq, hnorm_eq, Real.sq_sqrt (by linarith)]
    have hns_expand : Complex.normSq (a + (1 / 2 : ℂ)) = (a.re + 1 / 2) ^ 2 + a.im ^ 2 := by
      simp [Complex.normSq_apply]
      ring
    have hzero : (a.re - 1 / 2) ^ 2 + a.im ^ 2 = 0 := by linarith
    have hare : a.re = 1 / 2 := by nlinarith [sq_nonneg (a.re - 1 / 2), sq_nonneg a.im]
    have haim : a.im = 0 := by nlinarith [sq_nonneg (a.re - 1 / 2), sq_nonneg a.im]
    have ha_eq : a = (1 / 2 : ℂ) := by
      apply Complex.ext
      · simpa using hare
      · simpa using haim
    let xp : PhaseSpace := (b.re, b.im)
    let phase : ℂ :=
      c * ((Real.rpow Real.pi ((1 : ℝ) / 4) : ℝ) : ℂ) *
        Complex.exp ((((b.re ^ 2) / 2 : ℝ) : ℂ) + Complex.I * (((b.im * b.re) / 2 : ℝ) : ℂ))
    have hg_eq : ∀ t : ℝ, g t = phase * coherent xp t := by
      intro t
      dsimp only [g]
      rw [ha_eq]
      exact gaussian_half_eq_phase_mul_coherent b c t
    have hphase_normSq : Complex.normSq phase = 1 := by
      have h1 : (∫ t : ℝ, Complex.normSq (g t)) = 1 := hg.2
      have h2 : (fun t : ℝ => Complex.normSq (g t)) =
          fun t : ℝ => Complex.normSq phase * Complex.normSq (coherent xp t) := by
        ext t
        rw [hg_eq t, map_mul]
      rw [h2, integral_const_mul, coherent_normSq_integral xp, mul_one] at h1
      exact h1
    refine ⟨xp, phase, hphase_normSq, ?_⟩
    filter_upwards [hae] with t ht
    rw [ht]
    exact hg_eq t

end OMA.R_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005_R1_H3_R1
