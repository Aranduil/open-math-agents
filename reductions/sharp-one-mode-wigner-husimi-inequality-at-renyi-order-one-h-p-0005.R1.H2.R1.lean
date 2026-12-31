import OMAReductions.R_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005_R1
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

-- Reduction sharp-one-mode-wigner-husimi-inequality-at-renyi-order-one-h-p-0005.R1.H2.R1
-- Credit: @knewberg
-- Reduces the pure-state sharp Wigner-Husimi inequality (R1.H2) to normalized
-- polynomial-Gaussian (finite Fock / Bargmann polynomial) wavefunctions via
-- F^1-continuity of the Wigner L^1 norm and density of polynomial-Gaussians.

namespace OMA.R_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005_R1_H2_R1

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

private lemma coherent_continuous (xp : PhaseSpace) : Continuous (coherent xp) := by
  unfold coherent
  fun_prop

private lemma coherent_memLp (xp : PhaseSpace) : MemLp (coherent xp) 2 volume := by
  have hnorm : ∀ t : ℝ, ‖coherent xp t‖ ^ 2 =
      (Real.sqrt Real.pi)⁻¹ * Real.exp (-((t - xp.1) ^ 2)) := by
    intro t
    rw [← Complex.normSq_eq_norm_sq, coherent_normSq]
  have hint_g : Integrable (fun t : ℝ => Real.exp (-((t - xp.1) ^ 2))) volume := by
    have h0 : Integrable (fun t : ℝ => Real.exp (-(1 : ℝ) * t ^ 2)) volume :=
      integrable_exp_neg_mul_sq zero_lt_one
    have h1 : Integrable (fun t : ℝ => Real.exp (-(t ^ 2))) volume := by
      simpa using h0
    simpa [sub_eq_add_neg] using h1.comp_sub_right xp.1
  have hint_sq : Integrable (fun t : ℝ => ‖coherent xp t‖ ^ 2) volume := by
    simp_rw [hnorm]
    exact hint_g.const_mul _
  exact (memLp_two_iff_integrable_sq_norm (coherent_continuous xp).aestronglyMeasurable).2 hint_sq

private lemma integrable_conj_coherent_mul {f : Wavefunction} (hf : MemLp f 2 volume)
    (xp : PhaseSpace) :
    Integrable (fun t : ℝ => conj (coherent xp t) * f t) volume := by
  have hc2 : Integrable (fun t : ℝ => ‖coherent xp t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (coherent_continuous xp).aestronglyMeasurable).1 (coherent_memLp xp)
  have hf2 : Integrable (fun t : ℝ => ‖f t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hdom : Integrable (fun t : ℝ => (‖coherent xp t‖ ^ 2 + ‖f t‖ ^ 2) / 2) volume :=
    (hc2.add hf2).div_const 2
  have hmeas : AEStronglyMeasurable (fun t : ℝ => conj (coherent xp t) * f t) volume :=
    (Complex.continuous_conj.comp_aestronglyMeasurable
      (coherent_continuous xp).aestronglyMeasurable).mul hf.aestronglyMeasurable
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun t => ?_)
  simp only [norm_mul, Complex.norm_conj]
  nlinarith [sq_nonneg (‖coherent xp t‖ - ‖f t‖)]

private lemma pureHusimi_continuous_of_memLp {f : Wavefunction} (hf : MemLp f 2 volume) :
    Continuous (pureHusimi f) := by
  unfold pureHusimi
  have hinner : Continuous (fun xp : PhaseSpace => ∫ t : ℝ, conj (coherent xp t) * f t) := by
    rw [continuous_iff_continuousAt]
    intro xp0
    have hf2 : Integrable (fun t : ℝ => ‖f t‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
    have hg : Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * (t - xp0.1) ^ 2)) volume := by
      have h0 : Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) volume :=
        integrable_exp_neg_mul_sq (by norm_num)
      simpa [sub_eq_add_neg] using h0.comp_sub_right xp0.1
    have hbound_int : Integrable
        (fun t : ℝ =>
          ((Real.sqrt Real.pi)⁻¹ * Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * (t - xp0.1) ^ 2) +
            ‖f t‖ ^ 2) / 2) volume :=
      ((hg.const_mul _).add hf2).div_const 2
    have hnhds : ∀ᶠ xp : PhaseSpace in nhds xp0, |xp.1 - xp0.1| < 1 := by
      have hopen : IsOpen {xp : PhaseSpace | |xp.1 - xp0.1| < 1} :=
        isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const
      exact hopen.mem_nhds (by simp)
    refine continuousAt_of_dominated
      (bound := fun t : ℝ =>
        ((Real.sqrt Real.pi)⁻¹ * Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * (t - xp0.1) ^ 2) +
          ‖f t‖ ^ 2) / 2)
      ?_ ?_ hbound_int ?_
    · exact Filter.Eventually.of_forall fun xp =>
        (Complex.continuous_conj.comp_aestronglyMeasurable
          (coherent_continuous xp).aestronglyMeasurable).mul hf.aestronglyMeasurable
    · refine hnhds.mono fun xp hxp => Filter.Eventually.of_forall fun t => ?_
      simp only [norm_mul, Complex.norm_conj]
      have hsq : ‖coherent xp t‖ ^ 2 ≤
          (Real.sqrt Real.pi)⁻¹ * Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * (t - xp0.1) ^ 2) := by
        rw [← Complex.normSq_eq_norm_sq, coherent_normSq, mul_assoc, ← Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        have hdx : (xp.1 - xp0.1) ^ 2 ≤ 1 := by
          have h1 : |xp.1 - xp0.1| ≤ 1 := le_of_lt hxp
          rw [← sq_abs]
          nlinarith [abs_nonneg (xp.1 - xp0.1)]
        have hsplit : (t - xp0.1) ^ 2 ≤ 2 * (t - xp.1) ^ 2 + 2 * (xp.1 - xp0.1) ^ 2 := by
          nlinarith [sq_nonneg ((t - xp.1) - (xp.1 - xp0.1))]
        nlinarith
      nlinarith [sq_nonneg (‖coherent xp t‖ - ‖f t‖)]
    · refine Filter.Eventually.of_forall fun t => ?_
      have hc : Continuous (fun xp : PhaseSpace => conj (coherent xp t) * f t) := by
        unfold coherent
        fun_prop
      exact hc.continuousAt
  exact (Complex.continuous_normSq.comp hinner).div_const _

private lemma sqrt_pureHusimi_eq_norm_div (f : Wavefunction) (xp : PhaseSpace) :
    Real.sqrt (pureHusimi f xp) =
      ‖∫ t : ℝ, conj (coherent xp t) * f t‖ / Real.sqrt (2 * Real.pi) := by
  unfold pureHusimi
  rw [Complex.normSq_eq_norm_sq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

private lemma sqrt_pureHusimi_sub_le {f g : Wavefunction}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (xp : PhaseSpace) :
    Real.sqrt (pureHusimi (fun t => f t - g t) xp) ≤
      Real.sqrt (pureHusimi f xp) + Real.sqrt (pureHusimi g xp) := by
  rw [sqrt_pureHusimi_eq_norm_div, sqrt_pureHusimi_eq_norm_div, sqrt_pureHusimi_eq_norm_div,
    ← add_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have heq : (∫ t : ℝ, conj (coherent xp t) * (f t - g t)) =
      (∫ t : ℝ, conj (coherent xp t) * f t) - (∫ t : ℝ, conj (coherent xp t) * g t) := by
    have hmul : (fun t : ℝ => conj (coherent xp t) * (f t - g t)) =
        (fun t : ℝ => conj (coherent xp t) * f t - conj (coherent xp t) * g t) := by
      ext t; ring
    rw [hmul, integral_sub (integrable_conj_coherent_mul hf xp) (integrable_conj_coherent_mul hg xp)]
  rw [heq]
  exact norm_sub_le _ _

private lemma sqrt_pureHusimi_le_add_sub {ψ φ : Wavefunction}
    (hψ : MemLp ψ 2 volume) (hφ : MemLp φ 2 volume) (xp : PhaseSpace) :
    Real.sqrt (pureHusimi φ xp) ≤
      Real.sqrt (pureHusimi ψ xp) + Real.sqrt (pureHusimi (fun t => ψ t - φ t) xp) := by
  have heq : φ = fun t => ψ t - (ψ t - φ t) := by
    ext t; ring
  have hsub_mem : MemLp (fun t => ψ t - φ t) 2 volume := hψ.sub hφ
  calc
    Real.sqrt (pureHusimi φ xp)
        = Real.sqrt (pureHusimi (fun t => ψ t - (ψ t - φ t)) xp) := by rw [← heq]
    _ ≤ Real.sqrt (pureHusimi ψ xp) + Real.sqrt (pureHusimi (fun t => ψ t - φ t) xp) :=
        sqrt_pureHusimi_sub_le hψ hsub_mem xp

private lemma pureWigner_zero (xp : PhaseSpace) :
    pureWigner (fun _ : ℝ => (0 : ℂ)) xp = 0 := by
  unfold pureWigner
  simp

private lemma pureHusimi_zero (xp : PhaseSpace) :
    pureHusimi (fun _ : ℝ => (0 : ℂ)) xp = 0 := by
  unfold pureHusimi
  simp

def H1 : Prop :=
  ∀ (ψ φ : Wavefunction), MemLp ψ 2 volume → MemLp φ 2 volume →
    Integrable (fun xp : PhaseSpace => Real.sqrt (pureHusimi ψ xp)) volume →
    Integrable (fun xp : PhaseSpace => Real.sqrt (pureHusimi φ xp)) volume →
    Integrable (fun xp : PhaseSpace => |pureWigner ψ xp - pureWigner φ xp|) volume ∧
      (∫ xp : PhaseSpace, |pureWigner ψ xp - pureWigner φ xp|) ≤
        (∫ xp : PhaseSpace, Real.sqrt (pureHusimi (fun t => ψ t - φ t) xp)) *
          ((∫ xp : PhaseSpace, Real.sqrt (pureHusimi ψ xp)) +
           (∫ xp : PhaseSpace, Real.sqrt (pureHusimi φ xp))) / (4 * Real.pi)

def H2 : Prop :=
  ∀ (ψ : Wavefunction), IsWavefunction ψ →
    Integrable (fun xp : PhaseSpace => Real.sqrt (pureHusimi ψ xp)) volume →
    ∀ ε : ℝ, 0 < ε →
      ∃ (φ : Wavefunction), IsWavefunction φ ∧
        (∃ (N : ℕ) (c : ℕ → ℂ), ∀ t : ℝ,
          φ t = (∑ k ∈ Finset.range N, c k * (t : ℂ) ^ k) * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ)) ∧
        Integrable (fun xp : PhaseSpace => Real.sqrt (pureHusimi φ xp)) volume ∧
        (∫ xp : PhaseSpace, Real.sqrt (pureHusimi (fun t => ψ t - φ t) xp)) < ε

def H3 : Prop :=
  ∀ (φ : Wavefunction), IsWavefunction φ →
    (∃ (N : ℕ) (c : ℕ → ℂ), ∀ t : ℝ,
      φ t = (∑ k ∈ Finset.range N, c k * (t : ℂ) ^ k) * Complex.exp ((-((t ^ 2) / 2) : ℝ) : ℂ)) →
    (∫ xp : PhaseSpace, |pureWigner φ xp|) ≤
      ((∫ xp : PhaseSpace, Real.sqrt (pureHusimi φ xp)) ^ 2) / (8 * Real.pi)

theorem main : H1 → H2 → H3 → OMA.R_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005_R1.H2 := by
  intro hH1 hH2 hH3 ψ hψ hQ
  set M : ℝ := ∫ xp : PhaseSpace, Real.sqrt (pureHusimi ψ xp)
  have hM_nn : 0 ≤ M := integral_nonneg fun _ => Real.sqrt_nonneg _
  have h0_mem : MemLp (fun _ : ℝ => (0 : ℂ)) 2 volume := MemLp.zero
  have h0_Q : Integrable (fun xp : PhaseSpace => Real.sqrt (pureHusimi (fun _ : ℝ => (0 : ℂ)) xp)) volume := by
    simp_rw [pureHusimi_zero, Real.sqrt_zero]
    exact integrable_zero _ _ _
  have hWψ_int : Integrable (fun xp : PhaseSpace => |pureWigner ψ xp|) volume := by
    have h := (hH1 ψ (fun _ => 0) hψ.1 h0_mem hQ h0_Q).1
    simpa [pureWigner_zero] using h
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let ε : ℝ := min 1 ((4 * Real.pi * δ) / (3 * (2 * M + 2)))
  have hε_pos : 0 < ε := by
    apply lt_min zero_lt_one
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_leδ : ε ≤ (4 * Real.pi * δ) / (3 * (2 * M + 2)) := min_le_right _ _
  rcases hH2 ψ hψ hQ ε hε_pos with ⟨φ, hφ, hpoly, hQφ, hdist⟩
  have hWφ_int : Integrable (fun xp : PhaseSpace => |pureWigner φ xp|) volume := by
    have h := (hH1 φ (fun _ => 0) hφ.1 h0_mem hQφ h0_Q).1
    simpa [pureWigner_zero] using h
  rcases hH1 ψ φ hψ.1 hφ.1 hQ hQφ with ⟨hWdiff_int, hWdiff_le⟩
  have hQd_int : Integrable (fun xp : PhaseSpace => Real.sqrt (pureHusimi (fun t => ψ t - φ t) xp)) volume := by
    have hcont : Continuous (fun xp : PhaseSpace => Real.sqrt (pureHusimi (fun t => ψ t - φ t) xp)) :=
      Real.continuous_sqrt.comp (pureHusimi_continuous_of_memLp (hψ.1.sub hφ.1))
    refine (hQ.add hQφ).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun xp => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact sqrt_pureHusimi_sub_le hψ.1 hφ.1 xp
  set Mφ : ℝ := ∫ xp : PhaseSpace, Real.sqrt (pureHusimi φ xp)
  have hMφ_nn : 0 ≤ Mφ := integral_nonneg fun _ => Real.sqrt_nonneg _
  set D : ℝ := ∫ xp : PhaseSpace, Real.sqrt (pureHusimi (fun t => ψ t - φ t) xp)
  have hD_nn : 0 ≤ D := integral_nonneg fun _ => Real.sqrt_nonneg _
  have hMφ_le : Mφ ≤ M + D := by
    calc
      Mφ = ∫ xp : PhaseSpace, Real.sqrt (pureHusimi φ xp) := rfl
      _ ≤ ∫ xp : PhaseSpace,
            (Real.sqrt (pureHusimi ψ xp) + Real.sqrt (pureHusimi (fun t => ψ t - φ t) xp)) :=
          integral_mono hQφ (hQ.add hQd_int) (fun xp => sqrt_pureHusimi_le_add_sub hψ.1 hφ.1 xp)
      _ = M + D := integral_add hQ hQd_int
  have hMφ_lt : Mφ ≤ M + ε := by linarith
  have hWψ_le : (∫ xp : PhaseSpace, |pureWigner ψ xp|) ≤
      (∫ xp : PhaseSpace, |pureWigner φ xp|) + (∫ xp : PhaseSpace, |pureWigner ψ xp - pureWigner φ xp|) := by
    calc
      (∫ xp : PhaseSpace, |pureWigner ψ xp|)
          ≤ ∫ xp : PhaseSpace, (|pureWigner φ xp| + |pureWigner ψ xp - pureWigner φ xp|) := by
            refine integral_mono hWψ_int (hWφ_int.add hWdiff_int) fun xp => ?_
            have htri := abs_add_le (pureWigner φ xp) (pureWigner ψ xp - pureWigner φ xp)
            simpa [add_sub_cancel] using htri
      _ = (∫ xp : PhaseSpace, |pureWigner φ xp|) + (∫ xp : PhaseSpace, |pureWigner ψ xp - pureWigner φ xp|) :=
          integral_add hWφ_int hWdiff_int
  have hWφ_bound : (∫ xp : PhaseSpace, |pureWigner φ xp|) ≤ Mφ ^ 2 / (8 * Real.pi) :=
    hH3 φ hφ hpoly
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : Mφ ^ 2 / (8 * Real.pi) ≤ (M + ε) ^ 2 / (8 * Real.pi) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ hMφ_nn hMφ_lt 2
  have h2 : D * (M + Mφ) / (4 * Real.pi) ≤ ε * (2 * M + ε) / (4 * Real.pi) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hsum_le : M + Mφ ≤ 2 * M + ε := by linarith
    exact mul_le_mul hdist.le hsum_le (by linarith) hε_pos.le
  have hgap : (M + ε) ^ 2 / (8 * Real.pi) + ε * (2 * M + ε) / (4 * Real.pi) ≤ M ^ 2 / (8 * Real.pi) + δ := by
    have hcomb : (M + ε) ^ 2 / (8 * Real.pi) + ε * (2 * M + ε) / (4 * Real.pi) - M ^ 2 / (8 * Real.pi) =
        (3 * ε * (2 * M + ε)) / (8 * Real.pi) := by
      field_simp
      ring
    have hbound1 : 3 * ε * (2 * M + ε) ≤ 3 * ε * (2 * M + 2) := by
      nlinarith
    have hbound2 : 3 * ε * (2 * M + 2) ≤ 4 * Real.pi * δ := by
      have hpos_den : 0 < 3 * (2 * M + 2) := by linarith
      have hmul := (le_div_iff₀ hpos_den).mp hε_leδ
      linarith
    have hbound3 : (3 * ε * (2 * M + ε)) / (8 * Real.pi) ≤ δ := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * Real.pi)]
      nlinarith
    linarith
  linarith

end OMA.R_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005_R1_H2_R1
