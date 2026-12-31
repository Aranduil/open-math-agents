import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R5_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

open Finset MeasureTheory Set

namespace OMA.DirPolyMVT

private noncomputable def fejerWeight (T t : ℝ) : ℝ := 1 - |t| / (2 * T)

private noncomputable def fejerKernel (T u : ℝ) : ℝ :=
  ∫ t in (-2 * T)..(2 * T), fejerWeight T t * Real.cos (u * t)

private lemma fejerWeight_cont (T : ℝ) : Continuous (fejerWeight T) := by
  unfold fejerWeight
  exact continuous_const.sub (continuous_abs.div_const _)

private lemma fejerWeight_nonneg {T t : ℝ} (hT : 0 < T) (ht : |t| ≤ 2 * T) :
    0 ≤ fejerWeight T t := by
  unfold fejerWeight
  have h1 : |t| / (2 * T) ≤ 1 := (div_le_one (by positivity)).2 ht
  linarith

private lemma fejerWeight_ge_half {T t : ℝ} (hT : 0 < T) (ht : |t| ≤ T) :
    (1 : ℝ) / 2 ≤ fejerWeight T t := by
  unfold fejerWeight
  have h1 : |t| / (2 * T) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

private lemma integral_odd_eq_zero (A : ℝ) (g : ℝ → ℝ) (hodd : ∀ t, g (-t) = -g t) :
    ∫ t in (-A)..A, g t = 0 := by
  have h := intervalIntegral.integral_comp_neg (f := g) (a := -A) (b := A)
  simp only [neg_neg] at h
  have h2 : ∫ t in (-A)..A, g (-t) = -(∫ t in (-A)..A, g t) := by
    simp_rw [hodd]
    exact intervalIntegral.integral_neg
  linarith

private lemma fejerKernel_eq_two_mul_half {T u : ℝ} (hT : 0 < T) :
    fejerKernel T u = 2 * ∫ t in (0 : ℝ)..(2 * T), (1 - t / (2 * T)) * Real.cos (u * t) := by
  unfold fejerKernel
  have hcont : Continuous (fun t : ℝ => fejerWeight T t * Real.cos (u * t)) :=
    (fejerWeight_cont T).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-2 * T) 0) (hcont.intervalIntegrable 0 (2 * T))]
  have hneg : ∫ t in (-2 * T)..(0 : ℝ), fejerWeight T t * Real.cos (u * t) =
      ∫ t in (0 : ℝ)..(2 * T), fejerWeight T t * Real.cos (u * t) := by
    have h := intervalIntegral.integral_comp_neg
      (f := fun t : ℝ => fejerWeight T t * Real.cos (u * t)) (a := -(2 * T)) (b := 0)
    simp only [fejerWeight, abs_neg, mul_neg, Real.cos_neg, neg_zero, neg_neg] at h
    simpa only [fejerWeight, neg_mul] using h
  rw [hneg]
  have hpos : ∫ t in (0 : ℝ)..(2 * T), fejerWeight T t * Real.cos (u * t) =
      ∫ t in (0 : ℝ)..(2 * T), (1 - t / (2 * T)) * Real.cos (u * t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    simp only [fejerWeight, abs_of_nonneg ht.1]
  rw [hpos]
  ring

private lemma integral_one_sub_div_eq {T : ℝ} (hT : 0 < T) :
    ∫ t in (0 : ℝ)..(2 * T), (1 - t / (2 * T)) = T := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * T),
      HasDerivAt (fun x : ℝ => x - x ^ 2 / (4 * T)) (1 - t / (2 * T)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t ^ (2 - 1)) t := hasDerivAt_pow 2 t
    have h3 : HasDerivAt (fun x : ℝ => x ^ 2 / (4 * T)) ((2 * t ^ (2 - 1)) / (4 * T)) t :=
      h2.div_const (4 * T)
    have h4 := h1.sub h3
    have heq : 1 - t / (2 * T) = 1 - (2 * t ^ (2 - 1)) / (4 * T) := by
      have hTne : T ≠ 0 := hT.ne'
      norm_num
      field_simp [hTne]
      ring
    rw [heq]
    exact h4
  have hcont : Continuous (fun t : ℝ => (1 : ℝ) - t / (2 * T)) :=
    continuous_const.sub (continuous_id.div_const _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  field_simp
  ring

private lemma fejerKernel_zero {T : ℝ} (hT : 0 < T) : fejerKernel T 0 = 2 * T := by
  rw [fejerKernel_eq_two_mul_half hT]
  simp only [zero_mul, Real.cos_zero, mul_one, integral_one_sub_div_eq hT]

private lemma fejerKernel_eq_of_ne_zero {T u : ℝ} (hT : 0 < T) (hu : u ≠ 0) :
    fejerKernel T u = (1 - Real.cos (2 * u * T)) / (T * u ^ 2) := by
  rw [fejerKernel_eq_two_mul_half hT]
  set F : ℝ → ℝ := fun x =>
    (1 - x / (2 * T)) * (Real.sin (u * x) / u) - Real.cos (u * x) / (2 * T * u ^ 2)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * T),
      HasDerivAt F ((1 - t / (2 * T)) * Real.cos (u * t)) t := by
    intro t _
    have hu1 : HasDerivAt (fun x : ℝ => u * x) u t := by
      simpa using (hasDerivAt_id t).const_mul u
    have hlin : HasDerivAt (fun x : ℝ => (1 : ℝ) - x / (2 * T)) (0 - 1 / (2 * T)) t :=
      (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).div_const (2 * T))
    have hsin : HasDerivAt (fun x : ℝ => Real.sin (u * x) / u) ((Real.cos (u * t) * u) / u) t :=
      (hu1.sin).div_const u
    have hcos : HasDerivAt (fun x : ℝ => Real.cos (u * x) / (2 * T * u ^ 2))
        ((-Real.sin (u * t) * u) / (2 * T * u ^ 2)) t :=
      (hu1.cos).div_const (2 * T * u ^ 2)
    have hprod := (hlin.mul hsin).sub hcos
    have heq : (1 - t / (2 * T)) * Real.cos (u * t) =
        (0 - 1 / (2 * T)) * (Real.sin (u * t) / u) +
          (1 - t / (2 * T)) * (Real.cos (u * t) * u / u) -
          (-Real.sin (u * t) * u) / (2 * T * u ^ 2) := by
      have hTne : T ≠ 0 := hT.ne'
      field_simp [hTne, hu]
      ring
    rw [heq]
    exact hprod
  have hcont : Continuous (fun t : ℝ => (1 - t / (2 * T)) * Real.cos (u * t)) :=
    (continuous_const.sub (continuous_id.div_const _)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp only [F, mul_zero, Real.sin_zero, Real.cos_zero]
  have h2T : 2 * T / (2 * T) = 1 := div_self (by positivity)
  have hu2T : u * (2 * T) = 2 * u * T := by ring
  rw [h2T, hu2T]
  field_simp
  ring

private lemma fejerKernel_nonneg {T : ℝ} (hT : 0 < T) (u : ℝ) : 0 ≤ fejerKernel T u := by
  by_cases hu : u = 0
  · rw [hu, fejerKernel_zero hT]; positivity
  · rw [fejerKernel_eq_of_ne_zero hT hu]
    have hcos : Real.cos (2 * u * T) ≤ 1 := Real.cos_le_one _
    exact div_nonneg (by linarith) (by positivity)

private lemma fejerKernel_le_two_mul {T : ℝ} (hT : 0 < T) (u : ℝ) :
    fejerKernel T u ≤ 2 * T := by
  rw [fejerKernel_eq_two_mul_half hT]
  have hcont1 : Continuous (fun t : ℝ => (1 - t / (2 * T)) * Real.cos (u * t)) :=
    (continuous_const.sub (continuous_id.div_const _)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hcont2 : Continuous (fun t : ℝ => (1 : ℝ) - t / (2 * T)) :=
    continuous_const.sub (continuous_id.div_const _)
  have hmono : ∫ t in (0 : ℝ)..(2 * T), (1 - t / (2 * T)) * Real.cos (u * t) ≤
      ∫ t in (0 : ℝ)..(2 * T), (1 - t / (2 * T)) := by
    refine intervalIntegral.integral_mono_on (by linarith)
      (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _) fun t ht => ?_
    have hw : 0 ≤ 1 - t / (2 * T) := by
      have : t / (2 * T) ≤ 1 := (div_le_one (by positivity)).2 ht.2
      linarith
    have hcos : Real.cos (u * t) ≤ 1 := Real.cos_le_one _
    nlinarith
  rw [integral_one_sub_div_eq hT] at hmono
  linarith

private lemma fejerKernel_le_inv_sq {T u : ℝ} (hT : 0 < T) (hu : u ≠ 0) :
    fejerKernel T u ≤ 2 / (T * u ^ 2) := by
  rw [fejerKernel_eq_of_ne_zero hT hu]
  have hcos : -1 ≤ Real.cos (2 * u * T) := Real.neg_one_le_cos _
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma log_diff_ge_of_lt {a b X : ℝ} (ha : 0 < a) (hab : a < b) (hbX : b ≤ 2 * X) :
    (b - a) / (2 * X) ≤ Real.log b - Real.log a := by
  have hb : 0 < b := lt_trans ha hab
  have hlog : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at hlog
  have h1 : (b - a) / b ≤ Real.log b - Real.log a := by
    have heq : (b - a) / b = 1 - a / b := by field_simp
    linarith
  have h2 : (b - a) / (2 * X) ≤ (b - a) / b :=
    div_le_div_of_nonneg_left (by linarith) hb hbX
  linarith

private lemma sum_inv_sq_range_shift (a m : ℕ) (ha : 1 ≤ a) :
    ∑ i ∈ Finset.range (m + 1), (1 : ℝ) / ((a + i : ℕ) : ℝ) ^ 2 ≤
      1 / (a : ℝ) ^ 2 + 1 / (a : ℝ) - 1 / ((a + m : ℕ) : ℝ) := by
  induction m with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one, Nat.add_zero]
    linarith
  | succ m ih =>
    rw [Finset.sum_range_succ]
    set y : ℝ := ((a + m : ℕ) : ℝ)
    have hy : 1 ≤ y := by
      dsimp only [y]
      have : 1 ≤ a + m := le_trans ha (Nat.le_add_right a m)
      exact_mod_cast this
    have hy1 : ((a + (m + 1) : ℕ) : ℝ) = y + 1 := by
      dsimp only [y]
      push_cast
      ring
    rw [hy1]
    have hstep : (1 : ℝ) / (y + 1) ^ 2 ≤ 1 / y - 1 / (y + 1) := by
      have hdiff : 1 / y - 1 / (y + 1) - 1 / (y + 1) ^ 2 = 1 / (y * (y + 1) ^ 2) := by
        field_simp
        ring
      have hpos : (0 : ℝ) ≤ 1 / (y * (y + 1) ^ 2) := by positivity
      linarith
    linarith

private lemma sum_inv_sq_Icc_le (a b : ℕ) (ha : 1 ≤ a) :
    ∑ k ∈ Finset.Icc a b, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 / (a : ℝ) := by
  by_cases hab : a ≤ b
  · have hIcc : Finset.Icc a b = Finset.Ico a (b + 1) := rfl
    rw [hIcc, Finset.sum_Ico_eq_sum_range]
    have hsub : b + 1 - a = (b - a) + 1 := by omega
    rw [hsub]
    have h1 := sum_inv_sq_range_shift a (b - a) ha
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have ha_sq : (1 : ℝ) / (a : ℝ) ^ 2 ≤ 1 / (a : ℝ) := by
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
    have hpos : (0 : ℝ) ≤ 1 / ((a + (b - a) : ℕ) : ℝ) := by positivity
    have h2a : (2 : ℝ) / (a : ℝ) = 1 / (a : ℝ) + 1 / (a : ℝ) := by ring
    linarith
  · push Not at hab
    have hempty : Finset.Icc a b = ∅ := Finset.Icc_eq_empty_of_lt hab
    rw [hempty, Finset.sum_empty]
    positivity

private lemma cpow_neg_one_add_I_mul {n : ℕ} (hn : 0 < n) (t : ℝ) :
    (n : ℂ) ^ (-(1 + Complex.I * t)) =
      ((n : ℝ)⁻¹ : ℂ) * Complex.exp (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Complex.cpow_def_of_ne_zero hnC]
  have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hnR.le]
  rw [hlog]
  have hexp_eq : (Real.log (n : ℝ) : ℂ) * -(1 + Complex.I * t) =
      ((-Real.log (n : ℝ) : ℝ) : ℂ) + (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hexp_eq, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hnR, Complex.ofReal_inv]

private lemma norm_sq_dirpoly_eq (I : Finset ℕ) (a : ℕ → ℂ) (hI : ∀ m ∈ I, 0 < m) (t : ℝ) :
    ‖∑ n ∈ I, a n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 =
      ∑ m ∈ I, ∑ n ∈ I,
        ((a m * starRingEnd ℂ (a n) * (((m : ℝ) * (n : ℝ))⁻¹ : ℂ)).re *
            Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t) -
         (a m * starRingEnd ℂ (a n) * (((m : ℝ) * (n : ℝ))⁻¹ : ℂ)).im *
            Real.sin ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t)) := by
  set S : ℂ := ∑ n ∈ I, a n * (n : ℂ) ^ (-(1 + Complex.I * t))
  have hnsq : ‖S‖ ^ 2 = (S * starRingEnd ℂ S).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  rw [hnsq]
  have hprod : S * starRingEnd ℂ S =
      ∑ m ∈ I, ∑ n ∈ I,
        (a m * (m : ℂ) ^ (-(1 + Complex.I * t))) *
        starRingEnd ℂ (a n * (n : ℂ) ^ (-(1 + Complex.I * t))) := by
    simp only [S, map_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hprod, Complex.re_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [cpow_neg_one_add_I_mul (hI m hm) t, cpow_neg_one_add_I_mul (hI n hn) t]
  rw [map_mul, map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj]
  have hconj : starRingEnd ℂ (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ)) =
      Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ) := by
    rw [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  rw [hconj]
  set z : ℂ := a m * starRingEnd ℂ (a n) * (((m : ℝ) * (n : ℝ))⁻¹ : ℂ)
  set u : ℝ := Real.log (n : ℝ) - Real.log (m : ℝ)
  have hterm : (a m * (((m : ℝ)⁻¹ : ℂ) * Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)))) *
      (starRingEnd ℂ (a n) * (((n : ℝ)⁻¹ : ℂ) * Complex.exp (Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ)))) =
      z * Complex.exp (((u * t : ℝ) : ℂ) * Complex.I) := by
    have hinv : (((m : ℝ)⁻¹ : ℂ) * ((n : ℝ)⁻¹ : ℂ)) = (((m : ℝ) * (n : ℝ))⁻¹ : ℂ) := by
      push_cast; rw [mul_inv]
    have hexp : Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ)) =
        Complex.exp (((u * t : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      simp only [u]
      push_cast
      ring
    calc (a m * (((m : ℝ)⁻¹ : ℂ) * Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)))) *
          (starRingEnd ℂ (a n) * (((n : ℝ)⁻¹ : ℂ) * Complex.exp (Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ))))
        = (a m * starRingEnd ℂ (a n) * (((m : ℝ)⁻¹ : ℂ) * ((n : ℝ)⁻¹ : ℂ))) *
          (Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)) *
           Complex.exp (Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ))) := by ring
      _ = z * Complex.exp (((u * t : ℝ) : ℂ) * Complex.I) := by rw [hinv, hexp]
  rw [hterm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero, zero_add]

private lemma dirpoly_sq_cont' (I : Finset ℕ) (a : ℕ → ℂ) (hI : ∀ m ∈ I, 0 < m) :
    Continuous (fun t : ℝ => ‖∑ n ∈ I, a n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2) := by
  apply Continuous.pow
  apply Continuous.norm
  apply continuous_finsetSum
  intro m hm
  apply Continuous.mul continuous_const
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (hI m hm).ne'
  have : (fun t : ℝ => (m : ℂ) ^ (-(1 + Complex.I * t))) =
      fun t : ℝ => Complex.exp (Complex.log m * (-(1 + Complex.I * t))) := by
    funext t; rw [Complex.cpow_def_of_ne_zero hm0]
  rw [this]
  fun_prop

private lemma mvt_dirpoly :
    ∃ C : ℝ, 0 < C ∧ ∀ X T : ℝ, 1 ≤ X → 1 ≤ T →
      ∀ a : ℕ → ℂ, (∀ n : ℕ, ‖a n‖ ≤ 1) →
        ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, a n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
          C * (T / X + 1) := by
  refine ⟨144, by norm_num, fun X T hX hT a ha => ?_⟩
  have hX0 : 0 < X := by linarith
  have hT0 : 0 < T := by linarith
  set I : Finset ℕ := Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊
  have hI_bounds : ∀ n ∈ I, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * X := fun n hn => by
    have hmem := Finset.mem_Icc.1 hn
    refine ⟨le_trans (Nat.le_ceil X) (by exact_mod_cast hmem.1), ?_⟩
    exact le_trans (by exact_mod_cast hmem.2) (Nat.floor_le (by linarith))
  have hI_pos : ∀ n ∈ I, 0 < n := fun n hn => by
    have : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hX0 (hI_bounds n hn).1
    exact_mod_cast this
  have hI_card : (I.card : ℝ) ≤ 2 * X := by
    have hsub : I ⊆ Finset.Icc 1 ⌊2 * X⌋₊ := by
      intro n hn
      exact Finset.mem_Icc.2 ⟨hI_pos n hn, (Finset.mem_Icc.1 hn).2⟩
    have hc : I.card ≤ ⌊2 * X⌋₊ := by
      calc I.card ≤ (Finset.Icc 1 ⌊2 * X⌋₊).card := Finset.card_le_card hsub
        _ = ⌊2 * X⌋₊ := by simp
    exact le_trans (by exact_mod_cast hc) (Nat.floor_le (by linarith))
  set F : ℝ → ℝ := fun t => ‖∑ n ∈ I, a n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2
  have hF_cont : Continuous F := dirpoly_sq_cont' I a hI_pos
  have hwF_cont : Continuous (fun t => fejerWeight T t * F t) :=
    (fejerWeight_cont T).mul hF_cont
  -- Step 1: Bound by Fejer weighted integral over [-2T, 2T]
  have hstep1 : ∫ t in (-T)..T, F t ≤ 2 * ∫ t in (-2 * T)..(2 * T), fejerWeight T t * F t := by
    have h1 : ∫ t in (-T)..T, F t ≤ ∫ t in (-T)..T, 2 * (fejerWeight T t * F t) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (hF_cont.intervalIntegrable _ _)
        ((continuous_const.mul hwF_cont).intervalIntegrable _ _) fun t ht => ?_
      have hw : (1 : ℝ) / 2 ≤ fejerWeight T t := fejerWeight_ge_half hT0 (abs_le.2 ht)
      have hFnn : 0 ≤ F t := sq_nonneg _
      nlinarith
    rw [intervalIntegral.integral_const_mul] at h1
    have hsplit1 : ∫ t in (-2 * T)..(2 * T), fejerWeight T t * F t =
        (∫ t in (-2 * T)..(-T), fejerWeight T t * F t) +
        (∫ t in (-T)..(2 * T), fejerWeight T t * F t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hwF_cont.intervalIntegrable (-2 * T) (-T))
        (hwF_cont.intervalIntegrable (-T) (2 * T))).symm
    have hsplit2 : ∫ t in (-T)..(2 * T), fejerWeight T t * F t =
        (∫ t in (-T)..T, fejerWeight T t * F t) +
        (∫ t in T..(2 * T), fejerWeight T t * F t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hwF_cont.intervalIntegrable (-T) T)
        (hwF_cont.intervalIntegrable T (2 * T))).symm
    have hleft_nn : 0 ≤ ∫ t in (-2 * T)..(-T), fejerWeight T t * F t :=
      intervalIntegral.integral_nonneg (by linarith) fun t ht =>
        mul_nonneg (fejerWeight_nonneg hT0 (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)) (sq_nonneg _)
    have hright_nn : 0 ≤ ∫ t in T..(2 * T), fejerWeight T t * F t :=
      intervalIntegral.integral_nonneg (by linarith) fun t ht =>
        mul_nonneg (fejerWeight_nonneg hT0 (abs_le.2 ⟨by linarith [ht.1], ht.2⟩)) (sq_nonneg _)
    linarith
  -- Step 2: Expand weighted integral into double sum of Fejer kernels
  have hstep2 : ∫ t in (-2 * T)..(2 * T), fejerWeight T t * F t ≤
      (X ^ 2)⁻¹ * ∑ m ∈ I, ∑ n ∈ I, fejerKernel T (Real.log (n : ℝ) - Real.log (m : ℝ)) := by
    have hrew : ∀ t : ℝ, fejerWeight T t * F t =
        ∑ m ∈ I, ∑ n ∈ I,
          ((a m * starRingEnd ℂ (a n) * (((m : ℝ) * (n : ℝ))⁻¹ : ℂ)).re *
              (fejerWeight T t * Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t)) -
           (a m * starRingEnd ℂ (a n) * (((m : ℝ) * (n : ℝ))⁻¹ : ℂ)).im *
              (fejerWeight T t * Real.sin ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t))) := by
      intro t
      rw [show F t = _ from norm_sq_dirpoly_eq I a hI_pos t, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    simp_rw [hrew]
    rw [intervalIntegral.integral_finsetSum]
    · have hinner : ∀ m ∈ I,
          ∫ t in (-2 * T)..(2 * T),
            ∑ n ∈ I,
              ((a m * starRingEnd ℂ (a n) * (((m : ℝ) * (n : ℝ))⁻¹ : ℂ)).re *
                  (fejerWeight T t * Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t)) -
               (a m * starRingEnd ℂ (a n) * (((m : ℝ) * (n : ℝ))⁻¹ : ℂ)).im *
                  (fejerWeight T t * Real.sin ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t))) =
          ∑ n ∈ I,
            (a m * starRingEnd ℂ (a n) * (((m : ℝ) * (n : ℝ))⁻¹ : ℂ)).re *
              fejerKernel T (Real.log (n : ℝ) - Real.log (m : ℝ)) := by
        intro m _
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun n _ => ?_
          set u : ℝ := Real.log (n : ℝ) - Real.log (m : ℝ)
          set z : ℂ := a m * starRingEnd ℂ (a n) * (((m : ℝ) * (n : ℝ))⁻¹ : ℂ)
          have hc1 : Continuous (fun t => z.re * (fejerWeight T t * Real.cos (u * t))) :=
            continuous_const.mul ((fejerWeight_cont T).mul
              (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
          have hc2 : Continuous (fun t => z.im * (fejerWeight T t * Real.sin (u * t))) :=
            continuous_const.mul ((fejerWeight_cont T).mul
              (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
          rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
          have hsin0 : ∫ t in (-2 * T)..(2 * T), fejerWeight T t * Real.sin (u * t) = 0 := by
            have h := integral_odd_eq_zero (2 * T) (fun t => fejerWeight T t * Real.sin (u * t)) (fun t => by
              simp only [fejerWeight, abs_neg, mul_neg, Real.sin_neg, mul_neg])
            simpa only [neg_mul] using h
          rw [hsin0, mul_zero, sub_zero]
          rfl
        · intro n _
          have hc : Continuous (fun t =>
              (a m * starRingEnd ℂ (a n) * (((m : ℝ) * (n : ℝ))⁻¹ : ℂ)).re *
                (fejerWeight T t * Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t)) -
              (a m * starRingEnd ℂ (a n) * (((m : ℝ) * (n : ℝ))⁻¹ : ℂ)).im *
                (fejerWeight T t * Real.sin ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t))) := by
            exact (continuous_const.mul ((fejerWeight_cont T).mul
              (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).sub
              (continuous_const.mul ((fejerWeight_cont T).mul
              (Real.continuous_sin.comp (continuous_const.mul continuous_id))))
          exact hc.intervalIntegrable _ _
      rw [Finset.sum_congr rfl hinner, Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have hre_le : (a m * starRingEnd ℂ (a n) * (((m : ℝ) * (n : ℝ))⁻¹ : ℂ)).re ≤ (X ^ 2)⁻¹ := by
        calc (a m * starRingEnd ℂ (a n) * (((m : ℝ) * (n : ℝ))⁻¹ : ℂ)).re
            ≤ ‖a m * starRingEnd ℂ (a n) * (((m : ℝ) * (n : ℝ))⁻¹ : ℂ)‖ := Complex.re_le_norm _
          _ = ‖a m‖ * ‖a n‖ * ((m : ℝ) * (n : ℝ))⁻¹ := by
              rw [norm_mul, norm_mul, Complex.norm_conj, norm_inv, norm_mul,
                  Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
                  abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          _ ≤ 1 * 1 * (X ^ 2)⁻¹ := by
              have hmn : X ^ 2 ≤ (m : ℝ) * (n : ℝ) := by
                rw [sq]
                exact mul_le_mul (hI_bounds m hm).1 (hI_bounds n hn).1 hX0.le (by linarith [(hI_bounds m hm).1])
              have hinv : ((m : ℝ) * (n : ℝ))⁻¹ ≤ (X ^ 2)⁻¹ :=
                inv_anti₀ (by positivity) hmn
              have hab : ‖a m‖ * ‖a n‖ ≤ 1 * 1 :=
                mul_le_mul (ha m) (ha n) (norm_nonneg _) zero_le_one
              exact mul_le_mul hab hinv (by positivity) (by norm_num)
          _ = (X ^ 2)⁻¹ := by ring
      exact mul_le_mul_of_nonneg_right hre_le (fejerKernel_nonneg hT0 _)
    · intro m _
      apply Continuous.intervalIntegrable
      apply continuous_finsetSum
      intro n _
      exact (continuous_const.mul ((fejerWeight_cont T).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).sub
        (continuous_const.mul ((fejerWeight_cont T).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))))
  -- Step 3: Bound the row sum ∑ n ∈ I, fejerKernel T (log n - log m) for each m ∈ I
  set N : ℕ := ⌊2 * X⌋₊
  set B : ℕ → ℝ := fun k => min (2 * T) (8 * X ^ 2 / (T * (k : ℝ) ^ 2))
  have hB_nn : ∀ k : ℕ, 0 ≤ B k := fun k => le_min (by positivity) (by positivity)
  have hB_sum : ∑ k ∈ Finset.Icc 1 N, B k ≤ 18 * X := by
    set K₀ : ℕ := ⌊X / T⌋₊
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun k => k ≤ K₀)]
    have hpart1 : ∑ k ∈ (Finset.Icc 1 N).filter (· ≤ K₀), B k ≤ 2 * X := by
      have hle : ∑ k ∈ (Finset.Icc 1 N).filter (· ≤ K₀), B k ≤
          ∑ _k ∈ (Finset.Icc 1 N).filter (· ≤ K₀), (2 * T) :=
        Finset.sum_le_sum fun k _ => min_le_left _ _
      rw [Finset.sum_const, nsmul_eq_mul] at hle
      have hsub : (Finset.Icc 1 N).filter (· ≤ K₀) ⊆ Finset.Icc 1 K₀ := fun k hk => by
        rw [Finset.mem_filter, Finset.mem_Icc] at hk
        exact Finset.mem_Icc.2 ⟨hk.1.1, hk.2⟩
      have hcard : (((Finset.Icc 1 N).filter (· ≤ K₀)).card : ℝ) ≤ (K₀ : ℝ) := by
        have hc : ((Finset.Icc 1 N).filter (· ≤ K₀)).card ≤ K₀ := by
          calc ((Finset.Icc 1 N).filter (· ≤ K₀)).card ≤ (Finset.Icc 1 K₀).card := Finset.card_le_card hsub
            _ = K₀ := by simp
        exact_mod_cast hc
      have hK₀ : (K₀ : ℝ) ≤ X / T := Nat.floor_le (by positivity)
      calc ∑ k ∈ (Finset.Icc 1 N).filter (· ≤ K₀), B k
          ≤ (((Finset.Icc 1 N).filter (· ≤ K₀)).card : ℝ) * (2 * T) := hle
        _ ≤ (K₀ : ℝ) * (2 * T) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ ≤ (X / T) * (2 * T) := mul_le_mul_of_nonneg_right hK₀ (by positivity)
        _ = 2 * X := by field_simp
    have hpart2 : ∑ k ∈ (Finset.Icc 1 N).filter (fun k => ¬ k ≤ K₀), B k ≤ 16 * X := by
      have hsub : (Finset.Icc 1 N).filter (fun k => ¬ k ≤ K₀) ⊆ Finset.Icc (K₀ + 1) N := fun k hk => by
        rw [Finset.mem_filter, Finset.mem_Icc] at hk
        exact Finset.mem_Icc.2 ⟨by omega, hk.1.2⟩
      have hle : ∑ k ∈ (Finset.Icc 1 N).filter (fun k => ¬ k ≤ K₀), B k ≤
          ∑ k ∈ Finset.Icc (K₀ + 1) N, (8 * X ^ 2 / T) * ((1 : ℝ) / (k : ℝ) ^ 2) := by
        calc ∑ k ∈ (Finset.Icc 1 N).filter (fun k => ¬ k ≤ K₀), B k
            ≤ ∑ k ∈ Finset.Icc (K₀ + 1) N, B k :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hB_nn k
          _ ≤ ∑ k ∈ Finset.Icc (K₀ + 1) N, (8 * X ^ 2 / T) * ((1 : ℝ) / (k : ℝ) ^ 2) := by
              refine Finset.sum_le_sum fun k _ => ?_
              calc B k ≤ 8 * X ^ 2 / (T * (k : ℝ) ^ 2) := min_le_right _ _
                _ = (8 * X ^ 2 / T) * ((1 : ℝ) / (k : ℝ) ^ 2) := by ring
      rw [← Finset.mul_sum] at hle
      have htail : ∑ k ∈ Finset.Icc (K₀ + 1) N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 / ((K₀ + 1 : ℕ) : ℝ) :=
        sum_inv_sq_Icc_le (K₀ + 1) N (Nat.succ_pos K₀)
      have hK₀1 : X / T < ((K₀ + 1 : ℕ) : ℝ) := by
        push_cast
        exact Nat.lt_floor_add_one (X / T)
      have hinvK : 2 / ((K₀ + 1 : ℕ) : ℝ) ≤ 2 * (T / X) := by
        have h1 : 1 / ((K₀ + 1 : ℕ) : ℝ) ≤ 1 / (X / T) :=
          one_div_le_one_div_of_le (by positivity) hK₀1.le
        have h2 : 1 / (X / T) = T / X := by field_simp
        rw [h2] at h1
        have h3 : 2 / ((K₀ + 1 : ℕ) : ℝ) = 2 * (1 / ((K₀ + 1 : ℕ) : ℝ)) := by ring
        linarith
      calc ∑ k ∈ (Finset.Icc 1 N).filter (fun k => ¬ k ≤ K₀), B k
          ≤ (8 * X ^ 2 / T) * ∑ k ∈ Finset.Icc (K₀ + 1) N, (1 : ℝ) / (k : ℝ) ^ 2 := hle
        _ ≤ (8 * X ^ 2 / T) * (2 / ((K₀ + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left htail (by positivity)
        _ ≤ (8 * X ^ 2 / T) * (2 * (T / X)) :=
            mul_le_mul_of_nonneg_left hinvK (by positivity)
        _ = 16 * X := by field_simp; ring
    linarith
  have hrow : ∀ m ∈ I,
      ∑ n ∈ I, fejerKernel T (Real.log (n : ℝ) - Real.log (m : ℝ)) ≤ 2 * T + 36 * X := by
    intro m hm
    have hsplit_eq : ∑ n ∈ I, fejerKernel T (Real.log (n : ℝ) - Real.log (m : ℝ)) =
        fejerKernel T (Real.log (m : ℝ) - Real.log (m : ℝ)) +
        ∑ n ∈ I.filter (fun n => m < n), fejerKernel T (Real.log (n : ℝ) - Real.log (m : ℝ)) +
        ∑ n ∈ I.filter (fun n => n < m), fejerKernel T (Real.log (n : ℝ) - Real.log (m : ℝ)) := by
      have h1 := (Finset.add_sum_erase I
        (fun n => fejerKernel T (Real.log (n : ℝ) - Real.log (m : ℝ))) hm).symm
      rw [h1, add_assoc]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not (I.erase m) (fun n => m < n)]
      congr 1
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext n; simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hn⟩, hlt⟩; exact ⟨hn, hlt⟩
        · rintro ⟨hn, hlt⟩; exact ⟨⟨hlt.ne', hn⟩, hlt⟩
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext n; simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨hne, hn⟩, hnot⟩; exact ⟨hn, lt_of_le_of_ne (not_lt.1 hnot) hne⟩
        · rintro ⟨hn, hlt⟩; exact ⟨⟨hlt.ne, hn⟩, not_lt.2 hlt.le⟩
    rw [hsplit_eq, sub_self, fejerKernel_zero hT0]
    have hgt : ∑ n ∈ I.filter (fun n => m < n),
        fejerKernel T (Real.log (n : ℝ) - Real.log (m : ℝ)) ≤ ∑ k ∈ Finset.Icc 1 N, B k := by
      have hle : ∑ n ∈ I.filter (fun n => m < n),
          fejerKernel T (Real.log (n : ℝ) - Real.log (m : ℝ)) ≤
          ∑ n ∈ I.filter (fun n => m < n), B (n - m) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [Finset.mem_filter] at hn
        have hltR : (m : ℝ) < (n : ℝ) := by exact_mod_cast hn.2
        have hlog_ge : ((n - m : ℕ) : ℝ) / (2 * X) ≤ Real.log (n : ℝ) - Real.log (m : ℝ) := by
          have hsubR : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hn.2.le
          rw [hsubR]
          exact log_diff_ge_of_lt (by exact_mod_cast hI_pos m hm) hltR (hI_bounds n hn.1).2
        have hkpos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hn.2
        have hu_pos : 0 < Real.log (n : ℝ) - Real.log (m : ℝ) :=
          lt_of_lt_of_le (by positivity) hlog_ge
        refine le_min (fejerKernel_le_two_mul hT0 _) ?_
        calc fejerKernel T (Real.log (n : ℝ) - Real.log (m : ℝ))
            ≤ 2 / (T * (Real.log (n : ℝ) - Real.log (m : ℝ)) ^ 2) :=
              fejerKernel_le_inv_sq hT0 hu_pos.ne'
          _ ≤ 2 / (T * (((n - m : ℕ) : ℝ) / (2 * X)) ^ 2) := by
              refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) hlog_ge 2) hT0.le
          _ = 8 * X ^ 2 / (T * ((n - m : ℕ) : ℝ) ^ 2) := by field_simp; ring
      have hinj : Set.InjOn (fun n => n - m) ↑(I.filter (fun n => m < n)) := by
        intro n₁ hn₁ n₂ hn₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
        dsimp only at heq
        omega
      have himg : ∑ n ∈ I.filter (fun n => m < n), B (n - m) =
          ∑ k ∈ (I.filter (fun n => m < n)).image (fun n => n - m), B k :=
        (Finset.sum_image hinj).symm
      have hsub : (I.filter (fun n => m < n)).image (fun n => n - m) ⊆ Finset.Icc 1 N := by
        intro k hk
        rcases Finset.mem_image.1 hk with ⟨n, hn, rfl⟩
        rw [Finset.mem_filter] at hn
        have hnN : n ≤ N := (Finset.mem_Icc.1 hn.1).2
        exact Finset.mem_Icc.2 ⟨Nat.sub_pos_of_lt hn.2, le_trans (Nat.sub_le n m) hnN⟩
      calc ∑ n ∈ I.filter (fun n => m < n), fejerKernel T (Real.log (n : ℝ) - Real.log (m : ℝ))
          ≤ ∑ k ∈ (I.filter (fun n => m < n)).image (fun n => n - m), B k := by rw [← himg]; exact hle
        _ ≤ ∑ k ∈ Finset.Icc 1 N, B k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hB_nn k
    have hlt : ∑ n ∈ I.filter (fun n => n < m),
        fejerKernel T (Real.log (n : ℝ) - Real.log (m : ℝ)) ≤ ∑ k ∈ Finset.Icc 1 N, B k := by
      have hle : ∑ n ∈ I.filter (fun n => n < m),
          fejerKernel T (Real.log (n : ℝ) - Real.log (m : ℝ)) ≤
          ∑ n ∈ I.filter (fun n => n < m), B (m - n) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [Finset.mem_filter] at hn
        have hltR : (n : ℝ) < (m : ℝ) := by exact_mod_cast hn.2
        have hlog_ge : ((m - n : ℕ) : ℝ) / (2 * X) ≤ Real.log (m : ℝ) - Real.log (n : ℝ) := by
          have hsubR : ((m - n : ℕ) : ℝ) = (m : ℝ) - (n : ℝ) := Nat.cast_sub hn.2.le
          rw [hsubR]
          exact log_diff_ge_of_lt (by exact_mod_cast hI_pos n hn.1) hltR (hI_bounds m hm).2
        have hkpos : (0 : ℝ) < ((m - n : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hn.2
        have hu_pos : 0 < Real.log (m : ℝ) - Real.log (n : ℝ) :=
          lt_of_lt_of_le (by positivity) hlog_ge
        have hu_ne : Real.log (n : ℝ) - Real.log (m : ℝ) ≠ 0 := by linarith
        have hsq_eq : (Real.log (n : ℝ) - Real.log (m : ℝ)) ^ 2 =
            (Real.log (m : ℝ) - Real.log (n : ℝ)) ^ 2 := by ring
        refine le_min (fejerKernel_le_two_mul hT0 _) ?_
        calc fejerKernel T (Real.log (n : ℝ) - Real.log (m : ℝ))
            ≤ 2 / (T * (Real.log (n : ℝ) - Real.log (m : ℝ)) ^ 2) :=
              fejerKernel_le_inv_sq hT0 hu_ne
          _ = 2 / (T * (Real.log (m : ℝ) - Real.log (n : ℝ)) ^ 2) := by rw [hsq_eq]
          _ ≤ 2 / (T * (((m - n : ℕ) : ℝ) / (2 * X)) ^ 2) := by
              refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) hlog_ge 2) hT0.le
          _ = 8 * X ^ 2 / (T * ((m - n : ℕ) : ℝ) ^ 2) := by field_simp; ring
      have hinj : Set.InjOn (fun n => m - n) ↑(I.filter (fun n => n < m)) := by
        intro n₁ hn₁ n₂ hn₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
        dsimp only at heq
        omega
      have himg : ∑ n ∈ I.filter (fun n => n < m), B (m - n) =
          ∑ k ∈ (I.filter (fun n => n < m)).image (fun n => m - n), B k :=
        (Finset.sum_image hinj).symm
      have hsub : (I.filter (fun n => n < m)).image (fun n => m - n) ⊆ Finset.Icc 1 N := by
        intro k hk
        rcases Finset.mem_image.1 hk with ⟨n, hn, rfl⟩
        rw [Finset.mem_filter] at hn
        have hmN : m ≤ N := (Finset.mem_Icc.1 hm).2
        exact Finset.mem_Icc.2 ⟨Nat.sub_pos_of_lt hn.2, le_trans (Nat.sub_le m n) hmN⟩
      calc ∑ n ∈ I.filter (fun n => n < m), fejerKernel T (Real.log (n : ℝ) - Real.log (m : ℝ))
          ≤ ∑ k ∈ (I.filter (fun n => n < m)).image (fun n => m - n), B k := by rw [← himg]; exact hle
        _ ≤ ∑ k ∈ Finset.Icc 1 N, B k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hB_nn k
    linarith
  -- Step 4: Combine everything
  have hdouble : ∑ m ∈ I, ∑ n ∈ I, fejerKernel T (Real.log (n : ℝ) - Real.log (m : ℝ)) ≤
      (2 * X) * (2 * T + 36 * X) := by
    calc ∑ m ∈ I, ∑ n ∈ I, fejerKernel T (Real.log (n : ℝ) - Real.log (m : ℝ))
        ≤ ∑ _m ∈ I, (2 * T + 36 * X) := Finset.sum_le_sum hrow
      _ = (I.card : ℝ) * (2 * T + 36 * X) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * X) * (2 * T + 36 * X) := mul_le_mul_of_nonneg_right hI_card (by positivity)
  have hfinal : 2 * ((X ^ 2)⁻¹ * ((2 * X) * (2 * T + 36 * X))) = 8 * (T / X) + 144 := by
    field_simp
    ring
  have hTX_nn : 0 ≤ T / X := by positivity
  calc ∫ t in (-T)..T, F t
      ≤ 2 * ∫ t in (-2 * T)..(2 * T), fejerWeight T t * F t := hstep1
    _ ≤ 2 * ((X ^ 2)⁻¹ * ∑ m ∈ I, ∑ n ∈ I, fejerKernel T (Real.log (n : ℝ) - Real.log (m : ℝ))) :=
        mul_le_mul_of_nonneg_left hstep2 (by norm_num)
    _ ≤ 2 * ((X ^ 2)⁻¹ * ((2 * X) * (2 * T + 36 * X))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdouble (by positivity)) (by norm_num)
    _ = 8 * (T / X) + 144 := hfinal
    _ ≤ 144 * (T / X + 1) := by linarith

end OMA.DirPolyMVT

theorem OMA.solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R5_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 :=
  OMA.DirPolyMVT.mvt_dirpoly
