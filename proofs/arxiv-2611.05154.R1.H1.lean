import OMAReductions.R_arxiv_2611_05154_R1
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
namespace Arxiv2611H1
open MeasureTheory Real Filter Topology Set
open scoped Real Complex ENNReal NNReal FourierTransform
open ENNReal (ofReal ofReal_mul ofReal_le_ofReal ofReal_rpow_of_nonneg ofReal_pos ofReal_zero ofReal_one ofReal_add ofReal_coe_nnreal ofReal_le_ofReal_iff ofReal_prod_of_nonneg ofReal_tsum_of_nonneg)
noncomputable def h_0 (a x: ℝ) (j: ℕ): ℝ :=
  (-x) ^ j / ((j.factorial: ℝ) * Gamma (a + j))
noncomputable def G (a x: ℝ): ℝ :=
  ∑' j: ℕ,h_0 a x j
lemma h_1 (j: ℕ) :
    (j.factorial: ℝ) * Gamma ((j: ℝ) + 1 / 2) =
      ((2 * j).factorial: ℝ) * √π / (4: ℝ) ^ j := by
  induction j with
  | zero =>
    simp only [Nat.factorial_zero,Nat.cast_one,one_mul,Nat.cast_zero,zero_add,
      mul_zero,pow_zero,div_one]
    exact Gamma_one_half_eq
  | succ j ih =>
    have hpos: (j: ℝ) + 1 / 2 ≠ 0 := by positivity
    have hgam: Gamma ((j + 1: ℕ) + 1 / 2) = ((j: ℝ) + 1 / 2) * Gamma ((j: ℝ) + 1 / 2) := by
      rw [Nat.cast_succ,show (j: ℝ) + 1 + 1 / 2 = ((j: ℝ) + 1 / 2) + 1 by ring,
        Gamma_add_one hpos]
    rw [hgam,Nat.factorial_succ,Nat.cast_mul]
    have h2: (2 * (j + 1)).factorial = (2 * j + 2) * (2 * j + 1) * (2 * j).factorial := by
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega,Nat.factorial_succ,
        Nat.factorial_succ]
      ring
    rw [h2,Nat.cast_mul,Nat.cast_mul,pow_succ]
    calc
      ((j + 1: ℕ): ℝ) * (j.factorial: ℝ) * (((j: ℝ) + 1 / 2) * Gamma ((j: ℝ) + 1 / 2))
          = ((j + 1: ℕ): ℝ) * ((j: ℝ) + 1 / 2) * ((j.factorial: ℝ) * Gamma ((j: ℝ) + 1 / 2)) := by ring
      _ = ((j + 1: ℕ): ℝ) * ((j: ℝ) + 1 / 2) * (((2 * j).factorial: ℝ) * √π / (4: ℝ) ^ j) := by rw [ih]
      _ = ((2 * j + 2: ℕ): ℝ) * ((2 * j + 1: ℕ): ℝ) * ((2 * j).factorial: ℝ) * √π / ((4: ℝ) ^ j * 4) := by
          push_cast; ring
lemma h_2 (a: ℝ) (K: ℕ) (hK: 1 ≤ a + (K: ℝ)) (m: ℕ) :
    ((m.factorial: ℝ) * Gamma (a + (K: ℝ))) ≤ Gamma (a + ((K + m: ℕ): ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpos: 1 ≤ a + ((K + m: ℕ): ℝ) := by
      push_cast; linarith
    have hgam: Gamma (a + ((K + (m + 1): ℕ): ℝ)) =
        (a + ((K + m: ℕ): ℝ)) * Gamma (a + ((K + m: ℕ): ℝ)) := by
      rw [show a + ((K + (m + 1): ℕ): ℝ) = (a + ((K + m: ℕ): ℝ)) + 1 by push_cast; ring]
      exact Gamma_add_one (by linarith)
    rw [hgam,Nat.factorial_succ,Nat.cast_mul]
    have h1: ((m + 1: ℕ): ℝ) ≤ a + ((K + m: ℕ): ℝ) := by
      push_cast; linarith
    have h0: 0 ≤ (m.factorial: ℝ) * Gamma (a + (K: ℝ)) := by
      have: 0 < Gamma (a + (K: ℝ)) := Gamma_pos_of_pos (by linarith)
      positivity
    calc
      ((m + 1: ℕ): ℝ) * (m.factorial: ℝ) * Gamma (a + (K: ℝ))
          = ((m + 1: ℕ): ℝ) * ((m.factorial: ℝ) * Gamma (a + (K: ℝ))) := by ring
      _ ≤ (a + ((K + m: ℕ): ℝ)) * Gamma (a + ((K + m: ℕ): ℝ)) :=
          mul_le_mul h1 ih h0 (by linarith)
lemma h_3 (a R: ℝ) (hR: 0 ≤ R) :
    ∃ u: ℕ → ℝ,Summable u ∧ ∀ x: ℝ, |x| ≤ R → ∀ j: ℕ, ‖h_0 a x j‖ ≤ u j := by
  let K: ℕ := Nat.ceil (|a| + 1)
  have hK: 1 ≤ a + (K: ℝ) := by
    have h1: |a| + 1 ≤ (K: ℝ) := Nat.le_ceil _
    have h2: -|a| ≤ a := neg_abs_le a
    linarith
  have hGK: 0 < Gamma (a + (K: ℝ)) := Gamma_pos_of_pos (by linarith)
  let u: ℕ → ℝ := fun j =>
    if j < K then R ^ j / ((j.factorial: ℝ) * |Gamma (a + j)|)
    else (1 / Gamma (a + (K: ℝ))) * (R ^ j / (j.factorial: ℝ))
  refine ⟨u, ?_, ?_⟩
  · have htail: Summable (fun j: ℕ => (1 / Gamma (a + (K: ℝ))) * (R ^ j / (j.factorial: ℝ))) :=
      (Real.summable_pow_div_factorial R).mul_left _
    rw [← summable_nat_add_iff K] at htail ⊢
    refine htail.congr fun m => ?_
    simp only [u,if_neg (show ¬ (m + K < K) by omega)]
  · intro x hx j
    simp only [h_0,norm_eq_abs,abs_div,abs_pow,abs_neg,abs_mul,
      Nat.abs_cast]
    by_cases hj: j < K
    · simp only [u,if_pos hj]
      by_cases hgz: Gamma (a + j) = 0
      · simp [hgz]
      · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx j) (by positivity)
    · simp only [u,if_neg hj]
      push Not at hj
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hj
      have hge := h_2 a K hK m
      have hm1: (1: ℝ) ≤ (m.factorial: ℝ) := by exact_mod_cast Nat.factorial_pos m
      have hge': Gamma (a + (K: ℝ)) ≤ Gamma (a + ((K + m: ℕ): ℝ)) :=
        le_trans (by nlinarith) hge
      have hgpos: 0 < Gamma (a + ((K + m: ℕ): ℝ)) := lt_of_lt_of_le hGK hge'
      rw [abs_of_pos hgpos,one_div,inv_mul_eq_div,div_div]
      exact div_le_div₀ (pow_nonneg hR _) (pow_le_pow_left₀ (abs_nonneg x) hx _)
        (by positivity) (mul_le_mul_of_nonneg_left hge' (by positivity))
lemma h_4 (a x: ℝ): Summable (h_0 a x) := by
  obtain ⟨u,hu,hbound⟩ := h_3 a |x| (abs_nonneg x)
  exact Summable.of_norm_bounded hu (hbound x le_rfl)
lemma h_5 (a x: ℝ) (j: ℕ) :
    HasDerivAt (fun y => h_0 a y j) (if j = 0 then 0 else -h_0 (a + 1) x (j - 1)) x := by
  cases j with
  | zero =>
    simp [h_0,hasDerivAt_const]
  | succ k =>
    simp only [Nat.add_eq_zero_iff,one_ne_zero,and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    have h1: HasDerivAt (fun y: ℝ => (-y) ^ (k + 1)) (((k + 1: ℕ): ℝ) * (-x) ^ k * (-1)) x := by
      have h0 := (hasDerivAt_neg x).pow (k + 1)
      exact h0.congr_deriv (by push_cast; ring)
    have h2 := h1.div_const (((k + 1).factorial: ℝ) * Gamma (a + ((k + 1: ℕ): ℝ)))
    refine h2.congr_deriv ?_
    unfold h_0
    simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    have hk: ((k: ℝ) + 1) ≠ 0 := by positivity
    rw [show a + 1 + (k: ℝ) = a + ((k: ℝ) + 1) by ring]
    field_simp [hk]
lemma h_6 (a x: ℝ): HasDerivAt (G a) (-G (a + 1) x) x := by
  let R: ℝ := |x| + 1
  have hR: 0 ≤ R := by positivity
  obtain ⟨u1,hu1,hb1⟩ := h_3 (a + 1) R hR
  let u: ℕ → ℝ := fun j => if j = 0 then 0 else u1 (j - 1)
  have hu: Summable u := by
    rw [← summable_nat_add_iff 1]
    exact hu1.congr fun k => by simp [u]
  have htsum: ∑' j: ℕ, (if j = 0 then (0: ℝ) else -h_0 (a + 1) x (j - 1)) = -G (a + 1) x := by
    have hsum_d: Summable (fun j: ℕ => if j = 0 then (0: ℝ) else -h_0 (a + 1) x (j - 1)) := by
      refine Summable.of_norm_bounded hu fun j => ?_
      cases j with
      | zero => simp [u]
      | succ k =>
        simp only [u,Nat.add_eq_zero_iff,one_ne_zero,and_false, ↓reduceIte,
          Nat.add_sub_cancel,norm_neg]
        exact hb1 x (by dsimp [R]; linarith) k
    rw [hsum_d.tsum_eq_zero_add]
    simp only [↓reduceIte,zero_add,Nat.add_eq_zero_iff,one_ne_zero,and_false,
      Nat.add_sub_cancel,tsum_neg,G]
  rw [← htsum]
  change HasDerivAt (fun y: ℝ => ∑' j: ℕ,h_0 a y j) _ x
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun j y => h_0 a y j)
    (g' := fun j y => if j = 0 then 0 else -h_0 (a + 1) y (j - 1))
    (t := Metric.ball x 1) hu Metric.isOpen_ball
    (convex_ball x 1).isPreconnected ?_ ?_ (Metric.mem_ball_self zero_lt_one) (h_4 a x)
    (Metric.mem_ball_self zero_lt_one)
  · intro j y _
    exact h_5 a y j
  · intro j y hy
    have hyR: |y| ≤ R := by
      rw [Metric.mem_ball,Real.dist_eq] at hy
      have := abs_sub_abs_le_abs_sub y x
      dsimp [R]; linarith
    cases j with
    | zero => simp [u]
    | succ k =>
      simp only [u,Nat.add_eq_zero_iff,one_ne_zero,and_false, ↓reduceIte,
        Nat.add_sub_cancel,norm_neg]
      exact hb1 y hyR k
lemma h_7 (a: ℝ): Continuous (G a) :=
  continuous_iff_continuousAt.mpr fun x => (h_6 a x).continuousAt
lemma h_8 (a x: ℝ): G a x = a * G (a + 1) x - x * G (a + 2) x := by
  have hterm: ∀ j: ℕ,h_0 a x j =
      a * h_0 (a + 1) x j + (if j = 0 then 0 else -x * h_0 (a + 2) x (j - 1)) := by
    intro j
    have hgam: ∀ z: ℝ, (Gamma z)⁻¹ = z * (Gamma (z + 1))⁻¹ := by
      intro z
      by_cases hz: z = 0
      · subst hz; simp [Gamma_zero]
      · rw [Gamma_add_one hz,mul_inv,mul_inv_cancel_left₀ hz]
    cases j with
    | zero =>
      simp only [h_0,pow_zero,Nat.factorial_zero,Nat.cast_one,one_mul,Nat.cast_zero,
        add_zero,one_div, ↓reduceIte,add_zero]
      rw [hgam a]
    | succ k =>
      simp only [h_0,Nat.add_eq_zero_iff,one_ne_zero,and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      have h1: (Gamma (a + ((k + 1: ℕ): ℝ)))⁻¹ =
          (a + ((k + 1: ℕ): ℝ)) * (Gamma (a + ((k + 1: ℕ): ℝ) + 1))⁻¹ :=
        hgam (a + ((k + 1: ℕ): ℝ))
      have h2: a + ((k + 1: ℕ): ℝ) + 1 = a + 2 + (k: ℝ) := by push_cast; ring
      have h3: a + 1 + ((k + 1: ℕ): ℝ) = a + 2 + (k: ℝ) := by push_cast; ring
      rw [div_eq_mul_inv,mul_inv,h1,h2,h3]
      simp only [div_eq_mul_inv,mul_inv,Nat.factorial_succ,Nat.cast_mul,pow_succ]
      have hk: ((k + 1: ℕ): ℝ) ≠ 0 := by positivity
      field_simp [hk]
      ring
  have hs1: Summable (fun j => a * h_0 (a + 1) x j) := (h_4 (a + 1) x).mul_left a
  have hs2: Summable (fun j => if j = 0 then (0: ℝ) else -x * h_0 (a + 2) x (j - 1)) := by
    rw [← summable_nat_add_iff 1]
    exact ((h_4 (a + 2) x).mul_left (-x)).congr fun k => by simp
  have hsum2: ∑' j: ℕ, (if j = 0 then (0: ℝ) else -x * h_0 (a + 2) x (j - 1)) =
      -x * G (a + 2) x := by
    rw [hs2.tsum_eq_zero_add]
    simp only [↓reduceIte,zero_add,Nat.add_eq_zero_iff,one_ne_zero,and_false,
      Nat.add_sub_cancel,tsum_mul_left,G]
  calc
    G a x = ∑' j, (a * h_0 (a + 1) x j +
        (if j = 0 then 0 else -x * h_0 (a + 2) x (j - 1))) := by
      unfold G; congr 1; ext j; exact hterm j
    _ = (∑' j,a * h_0 (a + 1) x j) +
        (∑' j,if j = 0 then (0: ℝ) else -x * h_0 (a + 2) x (j - 1)) :=
      hs1.tsum_add hs2
    _ = a * G (a + 1) x - x * G (a + 2) x := by
      rw [tsum_mul_left,hsum2]; change a * G (a + 1) x + -x * G (a + 2) x = _; ring
lemma h_9 (r: ℝ): G (1 / 2) ((π * r)^2) = Real.cos (2 * π * r) / √π := by
  have hcos := (Real.hasSum_cos (2 * π * r)).div_const √π
  rw [G]
  refine HasSum.tsum_eq ?_
  refine hcos.congr_fun fun j => ?_
  simp only [h_0]
  rw [add_comm (1 / 2: ℝ) (j: ℝ),h_1 j]
  have hsq: √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have h4: (4: ℝ) ^ j ≠ 0 := by positivity
  have hfac: ((2 * j).factorial: ℝ) ≠ 0 := by positivity
  have hpow: (-((π * r)^2)) ^ j = (-1: ℝ) ^ j * (π * r) ^ (2 * j) := by
    rw [neg_eq_neg_one_mul,mul_pow, ← pow_mul,mul_comm 2 j]
  have h2pow: (2 * π * r) ^ (2 * j) = (4: ℝ) ^ j * (π * r) ^ (2 * j) := by
    rw [mul_assoc,mul_pow,pow_mul]
    norm_num
  rw [hpow,h2pow]
  field_simp [hsq,h4,hfac]
lemma h_10 {p q: ℝ} (hp: 0 < p) (hq: 0 < q) :
    ∫ u in (0: ℝ)..1,u ^ (p - 1) * (1 - u) ^ (q - 1) =
      Gamma p * Gamma q / Gamma (p + q) := by
  have hC := Complex.betaIntegral_eq_Gamma_mul_div (p: ℂ) (q: ℂ) (by simpa using hp)
    (by simpa using hq)
  have hEq: Complex.betaIntegral (p: ℂ) (q: ℂ) =
      ((∫ u in (0: ℝ)..1,u ^ (p - 1) * (1 - u) ^ (q - 1): ℝ): ℂ) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with u hu
    rw [uIoc_of_le (zero_le_one: (0: ℝ) ≤ 1)] at hu
    have hu0: 0 ≤ u := hu.1.le
    have hu1: 0 ≤ 1 - u := sub_nonneg.mpr hu.2
    push_cast
    rw [Complex.ofReal_cpow hu0,Complex.ofReal_cpow hu1]
    push_cast; rfl
  rw [hEq] at hC
  have hR: ((Gamma p * Gamma q / Gamma (p + q): ℝ): ℂ) =
      Complex.Gamma (p: ℂ) * Complex.Gamma (q: ℂ) / Complex.Gamma ((p: ℂ) + (q: ℂ)) := by
    rw [Complex.ofReal_div,Complex.ofReal_mul, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal,
      ← Complex.Gamma_ofReal,Complex.ofReal_add]
  exact Complex.ofReal_injective (hC.trans hR.symm)
lemma h_11 {s: ℝ} (hs: 0 < s) :
    IntervalIntegrable (fun t: ℝ => (1 - t^2) ^ (s - 1)) volume (-1) 1 := by
  have h01: IntervalIntegrable (fun t: ℝ => (1 - t^2) ^ (s - 1)) volume 0 1 := by
    have h1: IntervalIntegrable (fun t: ℝ => (1 - t) ^ (s - 1)) volume 0 1 := by
      have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (r := s - 1) (by linarith)).comp_sub_left 1
      simpa using hi.symm
    have h2: ContinuousOn (fun t: ℝ => (1 + t) ^ (s - 1)) (uIcc 0 1) := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      exact (ContinuousAt.rpow continuousAt_id continuousAt_const
        (Or.inl (by dsimp; linarith [ht.1]))).comp (continuousAt_const.add continuousAt_id) |>.continuousWithinAt
    refine (h1.mul_continuousOn h2).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [uIoc_of_le zero_le_one] at ht
    have h1m: 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have h1p: 0 ≤ 1 + t := by linarith [ht.1]
    rw [show 1 - t^2 = (1 - t) * (1 + t) by ring,Real.mul_rpow h1m h1p]
  have hm10: IntervalIntegrable (fun t: ℝ => (1 - t^2) ^ (s - 1)) volume (-1) 0 := by
    have hneg := h01.comp_sub_left 0
    simpa [zero_sub,neg_sq] using hneg.symm
  exact hm10.trans h01
lemma h_12 {s: ℝ} (hs: 0 < s) (j: ℕ) :
    ∫ t in (-1: ℝ)..1, (1 - t^2) ^ (s - 1) * t ^ (2 * j) =
      Gamma ((j: ℝ) + 1 / 2) * Gamma s / Gamma ((j: ℝ) + 1 / 2 + s) := by
  have hint: IntervalIntegrable (fun t: ℝ => (1 - t^2) ^ (s - 1) * t ^ (2 * j)) volume (-1) 1 :=
    (h_11 hs).mul_continuousOn (continuous_pow (2 * j)).continuousOn
  have heven: ∫ t in (-1: ℝ)..1, (1 - t^2) ^ (s - 1) * t ^ (2 * j) =
      2 * ∫ t in (0: ℝ)..1, (1 - t^2) ^ (s - 1) * t ^ (2 * j) := by
    have h0mem: (0: ℝ) ∈ uIcc (-1: ℝ) 1 := by rw [uIcc_of_le (by norm_num)]; norm_num
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (uIcc_subset_uIcc left_mem_uIcc h0mem))
      (hint.mono_set (uIcc_subset_uIcc h0mem right_mem_uIcc))]
    have hsym: ∫ t in (-1: ℝ)..0, (1 - t^2) ^ (s - 1) * t ^ (2 * j) =
        ∫ t in (0: ℝ)..1, (1 - t^2) ^ (s - 1) * t ^ (2 * j) := by
      have h := intervalIntegral.integral_comp_neg (a := (0: ℝ)) (b := 1)
        (fun t: ℝ => (1 - t^2) ^ (s - 1) * t ^ (2 * j))
      simp only [neg_zero,neg_sq, (even_two_mul j).neg_pow] at h
      exact h.symm
    rw [hsym]; ring
  rw [heven]
  have hsub: 2 * ∫ t in (0: ℝ)..1, (1 - t^2) ^ (s - 1) * t ^ (2 * j) =
      ∫ u in (0: ℝ)..1,u ^ (((j: ℝ) + 1 / 2) - 1) * (1 - u) ^ (s - 1) := by
    rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    have himg: (fun t: ℝ => t^2) '' Ioo (0: ℝ) 1 = Ioo (0: ℝ) 1 := by
      ext u
      simp only [mem_image,mem_Ioo]
      constructor
      · rintro ⟨t, ⟨ht0,ht1⟩,rfl⟩
        exact ⟨sq_pos_of_pos ht0,by nlinarith⟩
      · rintro ⟨hu0,hu1⟩
        refine ⟨√u, ⟨sqrt_pos.mpr hu0, ?_⟩,Real.sq_sqrt hu0.le⟩
        rw [sqrt_lt' zero_lt_one]; simpa using hu1
    have hinj: InjOn (fun t: ℝ => t^2) (Ioo (0: ℝ) 1) :=
      fun x hx y hy h => by nlinarith [hx.1,hy.1]
    have hderiv: ∀ t ∈ Ioo (0: ℝ) 1,
        HasDerivWithinAt (fun x: ℝ => x^2) (2 * t) (Ioo (0: ℝ) 1) t :=
      fun t _ => (hasDerivAt_pow 2 t).hasDerivWithinAt.congr_deriv (by ring)
    have hchg := integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioo hderiv hinj
      (fun u: ℝ => u ^ (((j: ℝ) + 1 / 2) - 1) * (1 - u) ^ (s - 1))
    rw [himg] at hchg
    rw [hchg, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have ht0: 0 < t := ht.1
    rw [abs_of_pos (by positivity: 0 < 2 * t),smul_eq_mul]
    have hpow: (t^2) ^ (((j: ℝ) + 1 / 2) - 1) * t = t ^ (2 * j) := by
      rw [show (t^2: ℝ) = t ^ (2: ℝ) by norm_cast, ← rpow_mul ht0.le,
        show (2: ℝ) * ((j: ℝ) + 1 / 2 - 1) = (2 * j: ℕ) - 1 by push_cast; ring,
        ← rpow_add_one ht0.ne',sub_add_cancel,rpow_natCast]
    calc
      2 * ((1 - t^2) ^ (s - 1) * t ^ (2 * j))
          = 2 * ((1 - t^2) ^ (s - 1) * ((t^2) ^ (((j: ℝ) + 1 / 2) - 1) * t)) := by rw [hpow]
      _ = (2 * t) * ((t^2) ^ (((j: ℝ) + 1 / 2) - 1) * (1 - t^2) ^ (s - 1)) := by ring
  rw [hsub]
  exact h_10 (by positivity) hs
lemma h_13 {a: ℝ} (ha: 1 / 2 < a) (r: ℝ) :
    G a ((π * r)^2) =
      (1 / (√π * Gamma (a - 1 / 2))) *
        ∫ t in (-1: ℝ)..1, (1 - t^2) ^ (a - 3 / 2) * Real.cos (2 * π * r * t) := by
  set s: ℝ := a - 1 / 2 with hs_def
  have hs: 0 < s := by linarith
  have ha32: a - 3 / 2 = s - 1 := by dsimp [s]; ring
  rw [ha32]
  have hweight_int: IntervalIntegrable (fun t: ℝ => (1 - t^2) ^ (s - 1)) volume (-1) 1 :=
    h_11 hs
  have hF_int: ∀ j: ℕ,IntervalIntegrable
      (fun t: ℝ => (1 - t^2) ^ (s - 1) * ((-1: ℝ) ^ j * (2 * π * r * t) ^ (2 * j) / ((2 * j).factorial: ℝ)))
      volume (-1) 1 := by
    intro j
    exact hweight_int.mul_continuousOn (by fun_prop)
  have hswap: ∫ t in (-1: ℝ)..1, (1 - t^2) ^ (s - 1) * Real.cos (2 * π * r * t) =
      ∑' j: ℕ, ∫ t in (-1: ℝ)..1,
        (1 - t^2) ^ (s - 1) * ((-1: ℝ) ^ j * (2 * π * r * t) ^ (2 * j) / ((2 * j).factorial: ℝ)) := by
    have hle: (-1: ℝ) ≤ 1 := by norm_num
    simp_rw [intervalIntegral.integral_of_le hle]
    have hcongr: ∀ t: ℝ, (1 - t^2) ^ (s - 1) * Real.cos (2 * π * r * t) =
        ∑' j: ℕ, (1 - t^2) ^ (s - 1) *
          ((-1: ℝ) ^ j * (2 * π * r * t) ^ (2 * j) / ((2 * j).factorial: ℝ)) := by
      intro t
      rw [cos_eq_tsum,tsum_mul_left]
    simp_rw [hcongr]
    refine integral_tsum ?_ ?_
    · intro j
      exact ((hF_int j).1.aestronglyMeasurable)
    ·
      have hI_fin: (∫⁻ t in Ioc (-1: ℝ) 1, ‖(1 - t^2) ^ (s - 1)‖ₑ) < ⊤ :=
        hweight_int.1.2
      have hsum_c: Summable (fun j: ℕ => (|2 * π * r|) ^ (2 * j) / ((2 * j).factorial: ℝ)) := by
        have h1 := Real.summable_pow_div_factorial |2 * π * r|
        exact h1.comp_injective (fun _ _ h => by omega)
      have hle_j: ∀ j: ℕ,
          (∫⁻ t in Ioc (-1: ℝ) 1, ‖(1 - t^2) ^ (s - 1) *
            ((-1: ℝ) ^ j * (2 * π * r * t) ^ (2 * j) / ((2 * j).factorial: ℝ))‖ₑ) ≤
          ofReal ((|2 * π * r|) ^ (2 * j) / ((2 * j).factorial: ℝ)) *
            (∫⁻ t in Ioc (-1: ℝ) 1, ‖(1 - t^2) ^ (s - 1)‖ₑ) := by
        intro j
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono_ae (by fun_prop) ?_
        filter_upwards with t ht
        have ht1: |t| ≤ 1 := abs_le.mpr ⟨ht.1.le,ht.2⟩
        rw [enorm_mul,mul_comm]
        gcongr
        rw [Real.enorm_eq_ofReal_abs,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,
          one_mul,abs_pow,abs_mul,Nat.abs_cast]
        refine ofReal_le_ofReal ?_
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        calc
          (|2 * π * r| * |t|) ^ (2 * j) ≤ (|2 * π * r| * 1) ^ (2 * j) :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ht1 (abs_nonneg _)) _
          _ = |2 * π * r| ^ (2 * j) := by rw [mul_one]
      refine ne_of_lt ?_
      calc
        ∑' j: ℕ, (∫⁻ t in Ioc (-1: ℝ) 1, ‖(1 - t^2) ^ (s - 1) *
            ((-1: ℝ) ^ j * (2 * π * r * t) ^ (2 * j) / ((2 * j).factorial: ℝ))‖ₑ)
            ≤ ∑' j: ℕ,ofReal ((|2 * π * r|) ^ (2 * j) / ((2 * j).factorial: ℝ)) *
              (∫⁻ t in Ioc (-1: ℝ) 1, ‖(1 - t^2) ^ (s - 1)‖ₑ) :=
          ENNReal.tsum_le_tsum hle_j
        _ = (∑' j: ℕ,ofReal ((|2 * π * r|) ^ (2 * j) / ((2 * j).factorial: ℝ))) *
              (∫⁻ t in Ioc (-1: ℝ) 1, ‖(1 - t^2) ^ (s - 1)‖ₑ) :=
          ENNReal.tsum_mul_right
        _ = ofReal (∑' j: ℕ, (|2 * π * r|) ^ (2 * j) / ((2 * j).factorial: ℝ)) *
              (∫⁻ t in Ioc (-1: ℝ) 1, ‖(1 - t^2) ^ (s - 1)‖ₑ) := by
          rw [ofReal_tsum_of_nonneg (fun j => by positivity) hsum_c]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI_fin
  rw [hswap, ← tsum_mul_left,G]
  congr 1
  ext j
  have hpull: ∫ t in (-1: ℝ)..1,
      (1 - t^2) ^ (s - 1) * ((-1: ℝ) ^ j * (2 * π * r * t) ^ (2 * j) / ((2 * j).factorial: ℝ)) =
      ((-1: ℝ) ^ j * (2 * π * r) ^ (2 * j) / ((2 * j).factorial: ℝ)) *
        ∫ t in (-1: ℝ)..1, (1 - t^2) ^ (s - 1) * t ^ (2 * j) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext t; rw [mul_pow]; ring
  rw [hpull,h_12 hs j]
  simp only [h_0]
  have hsq: √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hGs: Gamma s ≠ 0 := (Gamma_pos_of_pos hs).ne'
  have hGaj: Gamma (a + (j: ℝ)) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hfac2: ((2 * j).factorial: ℝ) ≠ 0 := by positivity
  have hfac: (j.factorial: ℝ) ≠ 0 := by positivity
  have h4: (4: ℝ) ^ j ≠ 0 := by positivity
  have hhalf := h_1 j
  have hsum_idx: (j: ℝ) + 1 / 2 + s = a + (j: ℝ) := by dsimp [s]; ring
  rw [hsum_idx]
  have hpow: (-((π * r)^2)) ^ j = (-1: ℝ) ^ j * (π * r) ^ (2 * j) := by
    rw [neg_eq_neg_one_mul,mul_pow, ← pow_mul,mul_comm 2 j]
  have h2pow: (2 * π * r) ^ (2 * j) = (4: ℝ) ^ j * (π * r) ^ (2 * j) := by
    rw [mul_assoc,mul_pow,pow_mul]; norm_num
  have hGhalf: Gamma ((j: ℝ) + 1 / 2) =
      ((2 * j).factorial: ℝ) * √π / ((4: ℝ) ^ j * (j.factorial: ℝ)) := by
    field_simp [h4,hfac] at hhalf ⊢
    linarith
  rw [hpow,h2pow,hGhalf]
  field_simp [hsq,hGs,hGaj,hfac2,hfac,h4]
lemma h_14 {s c: ℝ} (hs: 0 < s) (hc: 0 < c) :
    IntegrableOn (fun t: ℝ => t ^ (s - 1) * Real.exp (-c * t)) (Ioi 0) volume := by
  have h1: IntegrableOn (fun u: ℝ => u ^ (s - 1) * Real.exp (-u)) (Ioi 0) volume := by
    simpa [mul_comm] using GammaIntegral_convergent hs
  have h1_ind: Integrable ((Ioi (0: ℝ)).indicator (fun u: ℝ => u ^ (s - 1) * Real.exp (-u))) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr h1
  have hcomp_ind := (h1_ind.comp_mul_left' hc.ne').const_mul (c ^ (-(s - 1)))
  rw [← integrable_indicator_iff measurableSet_Ioi]
  refine hcomp_ind.congr (Eventually.of_forall fun t => ?_)
  by_cases ht: t ∈ Ioi (0: ℝ)
  · have ht0: 0 < t := ht
    have hct: c * t ∈ Ioi (0: ℝ) := mul_pos hc ht0
    simp only [Set.indicator_of_mem ht,Set.indicator_of_mem hct]
    rw [Real.mul_rpow hc.le ht0.le, ← mul_assoc, ← mul_assoc, ← rpow_add hc,
      neg_add_cancel,rpow_zero,one_mul, ← neg_mul]
  · have hct: c * t ∉ Ioi (0: ℝ) := fun h => ht (pos_of_mul_pos_right h hc.le)
    simp only [Set.indicator_of_notMem ht,Set.indicator_of_notMem hct,mul_zero]
lemma h_15 {s: ℝ} (hs: 0 < s) {z: ℂ} (hz: 0 < z.re) :
    ∫ t in Ioi (0: ℝ), ((t: ℝ): ℂ) ^ ((s: ℂ) - 1) * Complex.exp (-z * t) =
      z ^ (-(s: ℂ)) * Complex.Gamma (s: ℂ) := by
  let U: Set ℂ := {w: ℂ | 0 < w.re}
  have hU_open: IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn: IsPreconnected U := by
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab => ?_
    have hx': 0 < x.re := hx
    have hy': 0 < y.re := hy
    change 0 < (a • x + b • y).re
    simp only [Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1: b = 1 := by linarith
      subst hb1; simpa using hy'
    · nlinarith [hx',hy']
  let F₁: ℂ → ℂ := fun w => ∫ t in Ioi (0: ℝ), ((t: ℝ): ℂ) ^ ((s: ℂ) - 1) * Complex.exp (-w * t)
  let F₂: ℂ → ℂ := fun w => w ^ (-(s: ℂ)) * Complex.Gamma (s: ℂ)
  have hF₁_diff: DifferentiableOn ℂ F₁ U := by
    intro w₀ hw₀
    have hw₀': 0 < w₀.re := hw₀
    let δ: ℝ := w₀.re / 2
    have hδ: 0 < δ := half_pos hw₀'
    have hball_re: ∀ w ∈ Metric.ball w₀ δ,δ ≤ w.re := by
      intro w hw
      rw [Metric.mem_ball,Complex.dist_eq] at hw
      have h1: |w.re - w₀.re| ≤ ‖w - w₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - w₀)
      have h2 := (abs_le.mp (h1.trans hw.le)).1
      dsimp [δ] at h2 ⊢; linarith
    have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w (t: ℝ) => ((t: ℝ): ℂ) ^ ((s: ℂ) - 1) * Complex.exp (-w * t))
      (F' := fun w (t: ℝ) => -((t: ℝ): ℂ) ^ (s: ℂ) * Complex.exp (-w * t))
      (bound := fun t: ℝ => t ^ s * Real.exp (-δ * t))
      (μ := volume.restrict (Ioi (0: ℝ)))
      (s := Metric.ball w₀ δ) (Metric.ball_mem_nhds w₀ hδ)
      (by
        filter_upwards with w
        refine AEStronglyMeasurable.mul ?_ ?_
        · exact ((Complex.continuous_ofReal.measurable.pow_const _)).aestronglyMeasurable
        · exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
      (by
        have hint: IntegrableOn (fun t: ℝ => t ^ (s - 1) * Real.exp (-w₀.re * t)) (Ioi 0) volume :=
          h_14 hs hw₀'
        refine hint.mono' ?_ ?_
        · exact (((Complex.continuous_ofReal.measurable.pow_const _)).mul
            (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0: 0 < t := ht
          rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht0,Complex.norm_exp]
          simp only [Complex.sub_re,Complex.ofReal_re,Complex.one_re,Complex.mul_re,
            Complex.neg_re,Complex.ofReal_im,mul_zero,sub_zero,neg_mul]
          rfl)
      (by
        exact (((Complex.continuous_ofReal.measurable.pow_const _).neg).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable).aestronglyMeasurable)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
        have ht0: 0 < t := ht
        rw [norm_mul,norm_neg,Complex.norm_cpow_eq_rpow_re_of_pos ht0,Complex.norm_exp]
        simp only [Complex.ofReal_re,Complex.mul_re,Complex.neg_re,Complex.ofReal_im,
          mul_zero,sub_zero]
        have hre: δ ≤ w.re := hball_re w hw
        gcongr)
      (by
        have hint := h_14 (s := s + 1) (by linarith) hδ
        simpa [IntegrableOn,add_sub_cancel_right,neg_mul] using hint)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w _
        have ht0: 0 < t := ht
        have h1: HasDerivAt (fun z: ℂ => Complex.exp (-z * (t: ℂ)))
            (Complex.exp (-w * (t: ℂ)) * (-(t: ℂ))) w := by
          have ha: HasDerivAt (fun z: ℂ => -z * (t: ℂ)) (-(1: ℂ) * (t: ℂ)) w :=
            (hasDerivAt_id w).neg.mul_const (t: ℂ)
          simpa using ha.cexp
        have h2 := h1.const_mul (((t: ℝ): ℂ) ^ ((s: ℂ) - 1))
        refine h2.congr_deriv ?_
        have hpow: ((t: ℝ): ℂ) ^ ((s: ℂ) - 1) * (t: ℂ) = ((t: ℝ): ℂ) ^ (s: ℂ) := by
          conv_lhs => arg 2; rw [← Complex.cpow_one (t: ℂ)]
          rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht0.ne'),sub_add_cancel]
        calc
          ((t: ℝ): ℂ) ^ ((s: ℂ) - 1) * (Complex.exp (-w * (t: ℂ)) * -(t: ℂ))
              = -(((t: ℝ): ℂ) ^ ((s: ℂ) - 1) * (t: ℂ)) * Complex.exp (-w * (t: ℂ)) := by ring
          _ = -((t: ℝ): ℂ) ^ (s: ℂ) * Complex.exp (-w * (t: ℂ)) := by rw [hpow])
    exact hderiv.2.differentiableAt.differentiableWithinAt
  have hF₂_diff: DifferentiableOn ℂ F₂ U := by
    intro w hw
    have hslit: w ∈ Complex.slitPlane := Or.inl hw
    exact ((differentiableAt_id.cpow_const hslit).mul_const _).differentiableWithinAt
  have hA₁: AnalyticOnNhd ℂ F₁ U := hF₁_diff.analyticOnNhd hU_open
  have hA₂: AnalyticOnNhd ℂ F₂ U := hF₂_diff.analyticOnNhd hU_open
  have hfreq: ∃ᶠ w in 𝓝[≠] (1: ℂ),F₁ w = F₂ w := by
    have htend: Tendsto ((↑): ℝ → ℂ) (𝓝[≠] (1: ℝ)) (𝓝[≠] (1: ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨tendsto_nhdsWithin_of_tendsto_nhds Complex.continuous_ofReal.continuousAt,
        eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun r hr => Complex.ofReal_ne_one.mpr hr)⟩
    refine htend.frequently ?_
    refine (Filter.Eventually.filter_mono nhdsWithin_le_nhds
      ((eventually_gt_nhds zero_lt_one).mono fun r (hr: 0 < r) => ?_)).frequently
    dsimp [F₁,F₂]
    have hR := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := (s: ℂ)) (r := r) (by simpa using hs) hr
    have h1: (1 / (r: ℂ)) ^ (s: ℂ) = (r: ℂ) ^ (-(s: ℂ)) := by
      rw [one_div,Complex.inv_cpow_eq_ite,
        if_neg (by rw [Complex.arg_ofReal_of_nonneg hr.le]; exact pi_ne_zero.symm),
        Complex.cpow_neg]
    rw [← h1, ← hR]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [neg_mul]
  have heq: EqOn F₁ F₂ U := hA₁.eqOn_of_preconnected_of_frequently_eq hA₂ hU_conn
    (show (1: ℂ) ∈ U by simp [U]) hfreq
  exact heq hz
lemma h_16 {s ω: ℝ} (hs: 0 < s) (hω: 1 ≤ ω) :
    ‖(1 + Complex.I * (ω: ℂ)) ^ (-(s: ℂ)) -
      ((ω ^ (-s): ℝ): ℂ) * Complex.exp (-Complex.I * ((π * s / 2: ℝ): ℂ))‖ ≤
      (2 * s) * ω ^ (-(s + 1)) := by
  have hωpos: 0 < ω := by linarith
  set r: ℝ := √(1 + ω^2) with hr_def
  have hrpos: 0 < r := sqrt_pos.mpr (by positivity)
  have hr_ge: ω ≤ r := by
    rw [hr_def,Real.le_sqrt hωpos.le (by positivity)]
    nlinarith
  set α: ℝ := Real.arctan (1 / ω) with hα_def
  have hα0: 0 < α := Real.arctan_pos.mpr (by positivity)
  have hα_le: α ≤ 1 / ω := by
    have hle' := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Real.arctan) (f' := fun t: ℝ => 1 / (1 + t^2)) (s := Icc 0 (1 / ω)) (C := 1)
      (fun t _ => (Real.hasDerivAt_arctan t).hasDerivWithinAt)
      (fun t _ => by
        rw [norm_eq_abs,abs_of_pos (by positivity)]
        exact div_le_one_of_le₀ (by nlinarith) (by positivity))
      (convex_Icc 0 (1 / ω)) (left_mem_Icc.mpr (by positivity)) (right_mem_Icc.mpr (by positivity))
    rw [Real.arctan_zero,sub_zero,sub_zero,one_mul,norm_eq_abs,norm_eq_abs,
      abs_of_pos (by positivity: 0 < 1 / ω)] at hle'
    exact (le_abs_self _).trans hle'
  set θ: ℝ := π / 2 - α with hθ_def
  have hθ_pos: 0 < θ := by
    have := Real.arctan_lt_pi_div_two (1 / ω); linarith
  have hθ_lt: θ < π / 2 := by linarith
  have hexp: Complex.exp ((Real.log r: ℂ) + Complex.I * (θ: ℂ)) = 1 + Complex.I * (ω: ℂ) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp,exp_log hrpos,mul_comm Complex.I (θ: ℂ),
      Complex.exp_mul_I]
    have hcos: Real.cos θ = 1 / r := by
      rw [hθ_def,cos_pi_div_two_sub,hα_def,sin_arctan]
      have hsq: √(1 + (1 / ω)^2) = r / ω := by
        rw [eq_div_iff hωpos.ne',hr_def]
        have h1: (√(1 + (1 / ω)^2) * ω)^2 = (√(1 + ω^2))^2 := by
          rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
          field_simp [hωpos.ne']; ring
        have hnn: 0 ≤ √(1 + (1 / ω)^2) * ω := mul_nonneg (sqrt_nonneg _) hωpos.le
        nlinarith [hnn,sqrt_nonneg (1 + ω^2)]
      rw [hsq]; field_simp [hωpos.ne',hrpos.ne']
    have hsin: Real.sin θ = ω / r := by
      rw [hθ_def,sin_pi_div_two_sub,hα_def,cos_arctan]
      have hsq: √(1 + (1 / ω)^2) = r / ω := by
        rw [eq_div_iff hωpos.ne',hr_def]
        have h1: (√(1 + (1 / ω)^2) * ω)^2 = (√(1 + ω^2))^2 := by
          rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
          field_simp [hωpos.ne']; ring
        have hnn: 0 ≤ √(1 + (1 / ω)^2) * ω := mul_nonneg (sqrt_nonneg _) hωpos.le
        nlinarith [hnn,sqrt_nonneg (1 + ω^2)]
      rw [hsq]; field_simp [hωpos.ne',hrpos.ne']
    apply Complex.ext
    · simp only [Complex.mul_re,Complex.add_re,Complex.one_re,Complex.ofReal_re,Complex.ofReal_im,
        Complex.cos_ofReal_re,Complex.sin_ofReal_re,Complex.sin_ofReal_im,
        Complex.I_re,Complex.I_im,mul_zero,sub_zero,zero_mul,add_zero,hcos]
      field_simp [hrpos.ne']
    · simp only [Complex.mul_im,Complex.add_im,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.sin_ofReal_re,Complex.sin_ofReal_im,Complex.cos_ofReal_im,
        Complex.I_re,Complex.I_im,mul_zero,zero_mul,one_mul,add_zero,zero_add,hsin]
      field_simp [hrpos.ne']
  have hlog: Complex.log (1 + Complex.I * (ω: ℂ)) = (Real.log r: ℂ) + Complex.I * (θ: ℂ) := by
    rw [← hexp]
    refine Complex.log_exp ?_ ?_
    · simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
        Complex.ofReal_re,zero_mul,one_mul,zero_add]
      linarith [pi_pos]
    · simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
        Complex.ofReal_re,zero_mul,one_mul,zero_add]
      linarith [pi_pos]
  have hne: (1 + Complex.I * (ω: ℂ)) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have hcpow: (1 + Complex.I * (ω: ℂ)) ^ (-(s: ℂ)) =
      ((r ^ (-s): ℝ): ℂ) * Complex.exp (-Complex.I * ((s * θ: ℝ): ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hne,hlog,
      show ((Real.log r: ℂ) + Complex.I * (θ: ℂ)) * -(s: ℂ) =
        ((-s * Real.log r: ℝ): ℂ) + (-Complex.I * ((s * θ: ℝ): ℂ)) by push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp,rpow_def_of_pos hrpos]
    congr 2; ring
  rw [hcpow]
  have hsplit :
      ((r ^ (-s): ℝ): ℂ) * Complex.exp (-Complex.I * ((s * θ: ℝ): ℂ)) -
      ((ω ^ (-s): ℝ): ℂ) * Complex.exp (-Complex.I * ((π * s / 2: ℝ): ℂ)) =
      (((r ^ (-s) - ω ^ (-s): ℝ): ℂ)) * Complex.exp (-Complex.I * ((s * θ: ℝ): ℂ)) +
      ((ω ^ (-s): ℝ): ℂ) * (Complex.exp (-Complex.I * ((s * θ: ℝ): ℂ)) -
        Complex.exp (-Complex.I * ((π * s / 2: ℝ): ℂ))) := by
    push_cast; ring
  rw [hsplit]
  have hnorm_e1: ‖Complex.exp (-Complex.I * ((s * θ: ℝ): ℂ))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have hrad: |r ^ (-s) - ω ^ (-s)| ≤ s * ω ^ (-(s + 1)) := by
    have hr_sub: r - ω ≤ 1 / (2 * ω) := by
      have hsq: r^2 - ω^2 = 1 := by
        rw [hr_def,Real.sq_sqrt (by positivity)]; ring
      have hsum: 2 * ω ≤ r + ω := by linarith
      have hprod: (r - ω) * (r + ω) = 1 := by nlinarith
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t: ℝ => t ^ (-s)) (f' := fun t: ℝ => (-s) * t ^ (-s - 1))
      (s := Icc ω r) (C := s * ω ^ (-s - 1))
      (fun t ht => ((Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hωpos ht.1).ne')).hasDerivWithinAt))
      (fun t ht => by
        have htpos: 0 < t := lt_of_lt_of_le hωpos ht.1
        rw [norm_eq_abs,abs_mul,abs_neg,abs_of_pos hs,abs_of_pos (rpow_pos_of_pos htpos _)]
        exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hωpos ht.1 (by linarith)) hs.le)
      (convex_Icc ω r) (left_mem_Icc.mpr hr_ge) (right_mem_Icc.mpr hr_ge)
    rw [norm_eq_abs,norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hr_ge)] at hle
    have hsub1: r - ω ≤ 1 := hr_sub.trans (by rw [div_le_one (by positivity)]; linarith)
    calc
      |r ^ (-s) - ω ^ (-s)| ≤ s * ω ^ (-s - 1) * (r - ω) := hle
      _ ≤ s * ω ^ (-s - 1) * 1 := mul_le_mul_of_nonneg_left hsub1 (by positivity)
      _ = s * ω ^ (-(s + 1)) := by rw [mul_one,show -s - 1 = -(s + 1) by ring]
  have hphase: ‖Complex.exp (-Complex.I * ((s * θ: ℝ): ℂ)) -
      Complex.exp (-Complex.I * ((π * s / 2: ℝ): ℂ))‖ ≤ s / ω := by
    have hle_mvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u: ℝ => Complex.exp (-Complex.I * (u: ℂ)))
      (f' := fun u: ℝ => Complex.exp (-Complex.I * (u: ℂ)) * (-Complex.I))
      (s := Icc (s * θ) (π * s / 2)) (C := 1)
      (fun u _ => by
        have h1: HasDerivAt (fun v: ℝ => -Complex.I * (v: ℂ)) (-Complex.I * 1) u :=
          Complex.ofRealCLM.hasDerivAt.const_mul (-Complex.I)
        simpa using h1.cexp.hasDerivWithinAt)
      (fun u _ => by
        rw [norm_mul,Complex.norm_exp,norm_neg,Complex.norm_I,mul_one]
        simp)
      (convex_Icc _ _) (left_mem_Icc.mpr (by rw [hθ_def]; nlinarith))
      (right_mem_Icc.mpr (by rw [hθ_def]; nlinarith))
    rw [norm_sub_rev] at hle_mvt
    calc
      ‖Complex.exp (-Complex.I * ((s * θ: ℝ): ℂ)) - Complex.exp (-Complex.I * ((π * s / 2: ℝ): ℂ))‖
          ≤ 1 * ‖π * s / 2 - s * θ‖ := hle_mvt
      _ = s * α := by
          rw [one_mul,norm_eq_abs,hθ_def,
            show π * s / 2 - s * (π / 2 - α) = s * α by ring,
            abs_of_pos (mul_pos hs hα0)]
      _ ≤ s * (1 / ω) := mul_le_mul_of_nonneg_left hα_le hs.le
      _ = s / ω := by ring
  have hpow_mul: ω ^ (-s) * (s / ω) = s * ω ^ (-(s + 1)) := by
    rw [show -(s + 1) = -s + (-1) by ring,rpow_add hωpos,rpow_neg_one]
    ring
  calc
    ‖((r ^ (-s) - ω ^ (-s): ℝ): ℂ) * Complex.exp (-Complex.I * ((s * θ: ℝ): ℂ)) +
      ((ω ^ (-s): ℝ): ℂ) * (Complex.exp (-Complex.I * ((s * θ: ℝ): ℂ)) -
        Complex.exp (-Complex.I * ((π * s / 2: ℝ): ℂ)))‖
        ≤ ‖((r ^ (-s) - ω ^ (-s): ℝ): ℂ) * Complex.exp (-Complex.I * ((s * θ: ℝ): ℂ))‖ +
          ‖((ω ^ (-s): ℝ): ℂ) * (Complex.exp (-Complex.I * ((s * θ: ℝ): ℂ)) -
            Complex.exp (-Complex.I * ((π * s / 2: ℝ): ℂ)))‖ := norm_add_le _ _
    _ = |r ^ (-s) - ω ^ (-s)| + ω ^ (-s) * ‖Complex.exp (-Complex.I * ((s * θ: ℝ): ℂ)) -
            Complex.exp (-Complex.I * ((π * s / 2: ℝ): ℂ))‖ := by
          rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,norm_eq_abs,
            norm_eq_abs,hnorm_e1,mul_one,abs_of_pos (rpow_pos_of_pos hωpos _)]
    _ ≤ s * ω ^ (-(s + 1)) + ω ^ (-s) * (s / ω) := by
          gcongr
    _ = (2 * s) * ω ^ (-(s + 1)) := by rw [hpow_mul]; ring
lemma h_17 {f f': ℝ → ℂ} {ω: ℝ} (hω: ω ≠ 0)
    (hcont: ContinuousWithinAt f (Ici 0) 0) (hf0: f 0 = 0)
    (hderiv: ∀ u ∈ Ioi (0: ℝ),HasDerivAt f (f' u) u)
    (htend: Tendsto f atTop (𝓝 0))
    (hf_int: IntegrableOn f (Ioi 0) volume)
    (hf'_int: IntegrableOn f' (Ioi 0) volume) :
    ∫ u in Ioi (0: ℝ),f u * Complex.exp (-Complex.I * (ω: ℂ) * u) =
      (1 / (Complex.I * (ω: ℂ))) *
        ∫ u in Ioi (0: ℝ),f' u * Complex.exp (-Complex.I * (ω: ℂ) * u) := by
  have hiω: Complex.I * (ω: ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  let c: ℂ := -(1 / (Complex.I * (ω: ℂ)))
  let g: ℝ → ℂ := fun u => c * (f u * Complex.exp (-Complex.I * (ω: ℂ) * u))
  let g': ℝ → ℂ := fun u =>
    f u * Complex.exp (-Complex.I * (ω: ℂ) * u) +
    c * (f' u * Complex.exp (-Complex.I * (ω: ℂ) * u))
  have hg_cont: ContinuousWithinAt g (Ici 0) 0 := by
    refine ContinuousWithinAt.mul continuousWithinAt_const (hcont.mul ?_)
    exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousWithinAt
  have hg_deriv: ∀ u ∈ Ioi (0: ℝ),HasDerivAt g (g' u) u := by
    intro u hu
    have he: HasDerivAt (fun x: ℝ => Complex.exp (-Complex.I * (ω: ℂ) * (x: ℂ)))
        (Complex.exp (-Complex.I * (ω: ℂ) * (u: ℂ)) * (-Complex.I * (ω: ℂ))) u := by
      have ha: HasDerivAt (fun x: ℝ => -Complex.I * (ω: ℂ) * (x: ℂ)) (-Complex.I * (ω: ℂ) * 1) u :=
        (Complex.ofRealCLM.hasDerivAt).const_mul _
      simpa using ha.cexp
    have hmul := ((hderiv u hu).mul he).const_mul c
    exact hmul.congr_deriv (by dsimp [g',c]; field_simp [hiω,Complex.ofReal_ne_zero.mpr hω]; ring)
  have hg_tend: Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm: (fun u: ℝ => ‖g u‖) = fun u: ℝ => ‖c‖ * ‖f u‖ := by
      ext u
      simp only [g,norm_mul,Complex.norm_exp]
      have him: (-Complex.I * (ω: ℂ) * (u: ℂ)).re = 0 := by
        simp [Complex.mul_re]
      rw [him,exp_zero,mul_one]
    rw [hnorm]
    simpa using (tendsto_zero_iff_norm_tendsto_zero.mp htend).const_mul ‖c‖
  have h1_int: IntegrableOn (fun u: ℝ => f u * Complex.exp (-Complex.I * (ω: ℂ) * u)) (Ioi 0) volume := by
    refine hf_int.norm.mono' ?_ ?_
    · exact hf_int.aestronglyMeasurable.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
    · filter_upwards with u
      rw [norm_mul,Complex.norm_exp]
      have him: (-Complex.I * (ω: ℂ) * (u: ℂ)).re = 0 := by simp [Complex.mul_re]
      rw [him,exp_zero,mul_one]
  have h2_int: IntegrableOn (fun u: ℝ => f' u * Complex.exp (-Complex.I * (ω: ℂ) * u)) (Ioi 0) volume := by
    refine hf'_int.norm.mono' ?_ ?_
    · exact hf'_int.aestronglyMeasurable.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
    · filter_upwards with u
      rw [norm_mul,Complex.norm_exp]
      have him: (-Complex.I * (ω: ℂ) * (u: ℂ)).re = 0 := by simp [Complex.mul_re]
      rw [him,exp_zero,mul_one]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hg_cont hg_deriv
    (h1_int.add (h2_int.const_mul c)) hg_tend
  have hg0: g 0 = 0 := by simp [g,hf0]
  rw [hg0,sub_zero] at hftc
  have hadd := integral_add h1_int (h2_int.const_mul c)
  rw [integral_const_mul] at hadd
  have h0: (∫ u in Ioi (0: ℝ),f u * Complex.exp (-Complex.I * (ω: ℂ) * u)) +
      c * ∫ u in Ioi (0: ℝ),f' u * Complex.exp (-Complex.I * (ω: ℂ) * u) = 0 :=
    hadd.symm.trans hftc
  dsimp [c] at h0
  linear_combination h0
lemma h_18 {f f': ℝ → ℂ} {ω: ℝ} (hω: ω ≠ 0)
    (hfm1: f (-1) = 0) (hf1: f 1 = 0)
    (hderiv: ∀ t ∈ uIcc (-1: ℝ) 1,HasDerivAt f (f' t) t)
    (hf'_cont: ContinuousOn f' (uIcc (-1: ℝ) 1)) :
    ∫ t in (-1: ℝ)..1,f t * Complex.exp (Complex.I * (ω: ℂ) * t) =
      -(1 / (Complex.I * (ω: ℂ))) *
        ∫ t in (-1: ℝ)..1,f' t * Complex.exp (Complex.I * (ω: ℂ) * t) := by
  have hiω: Complex.I * (ω: ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  let c: ℂ := 1 / (Complex.I * (ω: ℂ))
  have hf_cont: ContinuousOn f (uIcc (-1: ℝ) 1) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have he_deriv: ∀ t ∈ uIcc (-1: ℝ) 1,
      HasDerivAt (fun x: ℝ => c * Complex.exp (Complex.I * (ω: ℂ) * (x: ℂ)))
        (Complex.exp (Complex.I * (ω: ℂ) * (t: ℂ))) t := by
    intro t _
    have ha: HasDerivAt (fun x: ℝ => Complex.I * (ω: ℂ) * (x: ℂ)) (Complex.I * (ω: ℂ) * 1) t :=
      (Complex.ofRealCLM.hasDerivAt).const_mul _
    have hb := ha.cexp.const_mul c
    exact hb.congr_deriv (by dsimp [c]; field_simp [hiω,Complex.ofReal_ne_zero.mpr hω])
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hderiv he_deriv
    (hf'_cont.intervalIntegrable)
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn.intervalIntegrable)
  rw [hfm1,hf1,zero_mul,zero_mul,sub_self,zero_sub] at h1
  rw [h1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
  congr 1; ext t; dsimp [c]; ring
lemma h_19 {t ω: ℝ} (ht: 0 < t) (hω: 1 ≤ ω) :
    ‖(1 + Complex.I * (ω: ℂ)) ^ (-(t: ℂ))‖ ≤ ω ^ (-t) := by
  have hωpos: 0 < ω := by linarith
  have h1: ‖(1 + Complex.I * (ω: ℂ)) ^ (-(t: ℂ))‖ ≤
      ‖(1 + Complex.I * (ω: ℂ)) ^ (-(t: ℂ)) -
        ((ω ^ (-t): ℝ): ℂ) * Complex.exp (-Complex.I * ((π * t / 2: ℝ): ℂ))‖ +
      ‖((ω ^ (-t): ℝ): ℂ) * Complex.exp (-Complex.I * ((π * t / 2: ℝ): ℂ))‖ :=
    norm_le_norm_sub_add _ _
  set r: ℝ := √(1 + ω^2)
  have hrpos: 0 < r := sqrt_pos.mpr (by positivity)
  have hr_ge: ω ≤ r := by
    rw [Real.le_sqrt hωpos.le (by positivity)]; nlinarith
  have hnorm_z: ‖(1 + Complex.I * (ω: ℂ))‖ = r := by
    rw [Complex.norm_def,Complex.normSq_apply]
    simp only [Complex.add_re,Complex.one_re,Complex.mul_re,Complex.I_re,Complex.ofReal_re,
      Complex.I_im,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero,
      Complex.add_im,Complex.one_im,Complex.mul_im,one_mul,zero_add]
    rw [show (1: ℝ) + ω * ω = 1 + ω^2 by ring]
  have hne: (1 + Complex.I * (ω: ℂ)) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  rw [Complex.cpow_def_of_ne_zero hne,Complex.norm_exp]
  have hre: (Complex.log (1 + Complex.I * (ω: ℂ)) * -(t: ℂ)).re = -t * Real.log r := by
    simp only [Complex.mul_re,Complex.log_re,hnorm_z,Complex.neg_re,Complex.ofReal_re,
      Complex.neg_im,Complex.ofReal_im,neg_zero,mul_zero,sub_zero]
    ring
  rw [hre,show -t * Real.log r = Real.log r * (-t) by ring, ← rpow_def_of_pos hrpos]
  exact rpow_le_rpow_of_nonpos hωpos hr_ge (by linarith)
lemma h_20 {R R1 R2 R3: ℝ → ℝ} {δ M: ℝ} (_hδ: 0 < δ) (hM: 0 ≤ M)
    (h0: R 0 = 0) (h1: R1 0 = 0) (h2: R2 0 = 0)
    (hd1: ∀ u ∈ Icc (0: ℝ) δ,HasDerivAt R (R1 u) u)
    (hd2: ∀ u ∈ Icc (0: ℝ) δ,HasDerivAt R1 (R2 u) u)
    (hd3: ∀ u ∈ Icc (0: ℝ) δ,HasDerivAt R2 (R3 u) u)
    (hb3: ∀ u ∈ Icc (0: ℝ) δ, |R3 u| ≤ M) :
    ∀ u ∈ Icc (0: ℝ) δ, |R2 u| ≤ M * u ∧ |R1 u| ≤ M * u^2 ∧ |R u| ≤ M * u^3 := by
  intro u hu
  have hR2: ∀ x ∈ Icc (0: ℝ) u, |R2 x| ≤ M * x := by
    intro x hx
    have hsub: Icc (0: ℝ) x ⊆ Icc 0 δ := Icc_subset_Icc_right (hx.2.trans hu.2)
    have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := R2) (f' := R3) (s := Icc 0 x) (C := M)
      (fun t ht => (hd3 t (hsub ht)).hasDerivWithinAt)
      (fun t ht => by simpa [norm_eq_abs] using hb3 t (hsub ht))
      (convex_Icc 0 x) (left_mem_Icc.mpr hx.1) (right_mem_Icc.mpr hx.1)
    simpa [h2,norm_eq_abs,abs_of_nonneg hx.1] using hle
  have hR1: ∀ x ∈ Icc (0: ℝ) u, |R1 x| ≤ M * x^2 := by
    intro x hx
    have hsub: Icc (0: ℝ) x ⊆ Icc 0 δ := Icc_subset_Icc_right (hx.2.trans hu.2)
    have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := R1) (f' := R2) (s := Icc 0 x) (C := M * x)
      (fun t ht => (hd2 t (hsub ht)).hasDerivWithinAt)
      (fun t ht => by
        rw [norm_eq_abs]
        exact (hR2 t ⟨ht.1,ht.2.trans hx.2⟩).trans (mul_le_mul_of_nonneg_left ht.2 hM))
      (convex_Icc 0 x) (left_mem_Icc.mpr hx.1) (right_mem_Icc.mpr hx.1)
    simpa [h1,norm_eq_abs,abs_of_nonneg hx.1,sq,mul_assoc] using hle
  have hR0: |R u| ≤ M * u^3 := by
    have hsub: Icc (0: ℝ) u ⊆ Icc 0 δ := Icc_subset_Icc_right hu.2
    have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := R) (f' := R1) (s := Icc 0 u) (C := M * u^2)
      (fun t ht => (hd1 t (hsub ht)).hasDerivWithinAt)
      (fun t ht => by
        rw [norm_eq_abs]
        exact (hR1 t ht).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ ht.1 ht.2 2) hM))
      (convex_Icc 0 u) (left_mem_Icc.mpr hu.1) (right_mem_Icc.mpr hu.1)
    simpa [h0,norm_eq_abs,abs_of_nonneg hu.1,pow_succ,mul_assoc] using hle
  exact ⟨hR2 u ⟨hu.1,le_rfl⟩,hR1 u ⟨hu.1,le_rfl⟩,hR0⟩
lemma h_21 {f: ℝ → ℝ} (hf: ContDiff ℝ 3 f) :
    ∃ f1 f2 f3: ℝ → ℝ,
      (∀ x,HasDerivAt f (f1 x) x) ∧
      (∀ x,HasDerivAt f1 (f2 x) x) ∧
      (∀ x,HasDerivAt f2 (f3 x) x) ∧
      Continuous f3 := by
  refine ⟨deriv f,deriv (deriv f),deriv (deriv (deriv f)), ?_, ?_, ?_, ?_⟩
  · intro x
    exact (hf.differentiable (by norm_num) x).hasDerivAt
  · intro x
    have hf1: ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
    exact (hf1.differentiable (by norm_num) x).hasDerivAt
  · intro x
    have hf1: ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
    have hf2: ContDiff ℝ 1 (deriv (deriv f)) := (contDiff_succ_iff_deriv.mp hf1).2.2
    exact (hf2.differentiable (by norm_num) x).hasDerivAt
  · have hf1: ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
    have hf2: ContDiff ℝ 1 (deriv (deriv f)) := (contDiff_succ_iff_deriv.mp hf1).2.2
    have hf3: ContDiff ℝ 0 (deriv (deriv (deriv f))) := (contDiff_succ_iff_deriv.mp hf2).2.2
    exact contDiff_zero.mp hf3
private noncomputable def h_22 (t: ℝ): ℝ :=
  Real.smoothTransition (2 - 4 * t^2)
private lemma h_23: ContDiff ℝ 3 h_22 :=
  Real.smoothTransition.contDiff.comp (by fun_prop)
private lemma h_24 (t: ℝ): h_22 (-t) = h_22 t := by simp [h_22]
private lemma h_25 {t: ℝ} (ht: |t| ≤ 1 / 2): h_22 t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hsq: t^2 ≤ (1 / 2)^2 := by nlinarith [abs_le.mp ht]
  nlinarith
private lemma h_26 {t: ℝ} (ht: 3 / 4 ≤ |t|): h_22 t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hsq: (3 / 4)^2 ≤ t^2 := by
    rw [← sq_abs t]; exact pow_le_pow_left₀ (by norm_num) ht 2
  nlinarith
private lemma h_27 {s: ℝ} (hs2: s < 2) :
    ∃ M_int: ℝ,0 ≤ M_int ∧
      ∀ ω: ℝ,1 ≤ ω →
        ‖∫ t in (-1: ℝ)..1,
            ((h_22 t * (1 - t^2) ^ (s - 1): ℝ): ℂ) * Complex.exp (Complex.I * (ω: ℂ) * t)‖ ≤
          (2 * M_int) * ω ^ (-(s + 1)) := by
  let fInt: ℝ → ℝ := fun t => if |t| < 7 / 8 then h_22 t * (1 - t^2) ^ (s - 1) else 0
  have hfInt_eq: ∀ t ∈ Icc (-1: ℝ) 1,fInt t = h_22 t * (1 - t^2) ^ (s - 1) := by
    intro t _
    by_cases h: |t| < 7 / 8
    · simp [fInt,h]
    · simp only [fInt,if_neg h]
      rw [h_26 (by linarith [not_lt.mp h]),zero_mul]
  have hfInt_smooth: ContDiff ℝ 3 fInt := by
    rw [contDiff_iff_contDiffAt]
    intro t₀
    by_cases h: |t₀| < 7 / 8
    · have hpos: 0 < 1 - t₀^2 := by
        have: t₀^2 < (7 / 8)^2 := by nlinarith [abs_lt.mp h]
        nlinarith
      have hnbd: ∀ᶠ t in 𝓝 t₀,fInt t = h_22 t * (1 - t^2) ^ (s - 1) := by
        have hopen: IsOpen {t: ℝ | |t| < 7 / 8} := isOpen_lt continuous_abs continuous_const
        filter_upwards [hopen.mem_nhds h] with t ht
        simp [fInt,show |t| < 7 / 8 from ht]
      refine ContDiffAt.congr_of_eventuallyEq ?_ hnbd
      refine (h_23.contDiffAt).mul ?_
      exact (contDiffAt_const.sub (contDiffAt_id.pow 2)).rpow_const_of_ne hpos.ne'
    · have hopen: IsOpen {t: ℝ | 3 / 4 < |t|} := isOpen_lt continuous_const continuous_abs
      have hnbd: ∀ᶠ t in 𝓝 t₀,fInt t = 0 := by
        filter_upwards [hopen.mem_nhds (show (3 / 4: ℝ) < |t₀| by linarith [not_lt.mp h])] with t ht
        by_cases hlt: |t| < 7 / 8
        · simp [fInt,hlt,h_26 (show (3 / 4: ℝ) < |t| from ht).le]
        · simp [fInt,hlt]
      exact contDiffAt_const.congr_of_eventuallyEq hnbd
  obtain ⟨fI1,fI2,fI3,hfI1,hfI2,hfI3,hfI3_cont⟩ := h_21 hfInt_smooth
  have hfInt_zero_end: ∀ t: ℝ,3 / 4 < |t| → fInt t = 0 ∧ fI1 t = 0 ∧ fI2 t = 0 := by
    intro t ht
    have hopen: IsOpen {x: ℝ | 3 / 4 < |x|} := isOpen_lt continuous_const continuous_abs
    have hev0: fInt =ᶠ[𝓝 t] 0 := by
      filter_upwards [hopen.mem_nhds ht] with x hx
      by_cases hlt: |x| < 7 / 8
      · simp [fInt,hlt,h_26 (show (3 / 4: ℝ) < |x| from hx).le]
      · simp [fInt,hlt]
    have hf0: fInt t = 0 := hev0.eq_of_nhds
    have hev1: fI1 =ᶠ[𝓝 t] 0 := by
      filter_upwards [hopen.mem_nhds ht] with x hx
      have hsub: fInt =ᶠ[𝓝 x] 0 := by
        filter_upwards [hopen.mem_nhds hx] with y hy
        by_cases hlt: |y| < 7 / 8
        · simp [fInt,hlt,h_26 (show (3 / 4: ℝ) < |y| from hy).le]
        · simp [fInt,hlt]
      exact (hfI1 x).unique ((hasDerivAt_const x (0: ℝ)).congr_of_eventuallyEq hsub)
    have hf1: fI1 t = 0 := hev1.eq_of_nhds
    have hf2: fI2 t = 0 := (hfI2 t).unique ((hasDerivAt_const t (0: ℝ)).congr_of_eventuallyEq hev1)
    exact ⟨hf0,hf1,hf2⟩
  obtain ⟨M_int,hM_int⟩ := (isCompact_uIcc (a := (-1: ℝ)) (b := 1)).exists_bound_of_continuousOn
    hfI3_cont.continuousOn
  have hM_int_nn: 0 ≤ M_int := le_trans (norm_nonneg _) (hM_int 0 (by rw [uIcc_of_le (by norm_num)]; norm_num))
  refine ⟨M_int,hM_int_nn,fun ω hω => ?_⟩
  have hω0: ω ≠ 0 := by linarith
  have heq_fInt: ∫ t in (-1: ℝ)..1,
      ((h_22 t * (1 - t^2) ^ (s - 1): ℝ): ℂ) * Complex.exp (Complex.I * (ω: ℂ) * t) =
      ∫ t in (-1: ℝ)..1, (fInt t: ℂ) * Complex.exp (Complex.I * (ω: ℂ) * t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by norm_num: (-1: ℝ) ≤ 1)] at ht
    rw [hfInt_eq t ht]
  rw [heq_fInt]
  have hm1: 3 / 4 < |(-1: ℝ)| := by norm_num
  have hp1: 3 / 4 < |(1: ℝ)| := by norm_num
  have h1 := h_18 (f := fun t => (fInt t: ℂ)) (f' := fun t => (fI1 t: ℂ)) hω0
    (by simp [(hfInt_zero_end (-1) hm1).1]) (by simp [(hfInt_zero_end 1 hp1).1])
    (fun t _ => (hfI1 t).ofReal_comp)
    (Complex.continuous_ofReal.comp (continuous_iff_continuousAt.mpr fun x => (hfI2 x).continuousAt)).continuousOn
  have h2 := h_18 (f := fun t => (fI1 t: ℂ)) (f' := fun t => (fI2 t: ℂ)) hω0
    (by simp [(hfInt_zero_end (-1) hm1).2.1]) (by simp [(hfInt_zero_end 1 hp1).2.1])
    (fun t _ => (hfI2 t).ofReal_comp)
    (Complex.continuous_ofReal.comp (continuous_iff_continuousAt.mpr fun x => (hfI3 x).continuousAt)).continuousOn
  have h3 := h_18 (f := fun t => (fI2 t: ℂ)) (f' := fun t => (fI3 t: ℂ)) hω0
    (by simp [(hfInt_zero_end (-1) hm1).2.2]) (by simp [(hfInt_zero_end 1 hp1).2.2])
    (fun t _ => (hfI3 t).ofReal_comp)
    (Complex.continuous_ofReal.comp hfI3_cont).continuousOn
  rw [h1,h2,h3]
  have hnorm_c: ‖-(1 / (Complex.I * (ω: ℂ)))‖ = ω⁻¹ := by
    rw [norm_neg,one_div,norm_inv,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
      norm_eq_abs,abs_of_pos (by linarith)]
  have hJ: ‖∫ t in (-1: ℝ)..1, (fI3 t: ℂ) * Complex.exp (Complex.I * (ω: ℂ) * t)‖ ≤ 2 * M_int := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t: ℝ => (fI3 t: ℂ) * Complex.exp (Complex.I * (ω: ℂ) * t))
      (a := (-1: ℝ)) (b := 1) (C := M_int) fun t ht => by
        rw [norm_mul,Complex.norm_real,Complex.norm_exp]
        have him: (Complex.I * (ω: ℂ) * (t: ℂ)).re = 0 := by simp [Complex.mul_re]
        rw [him,exp_zero,mul_one]
        exact hM_int t (by rw [uIcc_of_le (by norm_num)]; exact Ioc_subset_Icc_self (by rwa [uIoc_of_le (by norm_num)] at ht))
    rw [show |(1: ℝ) - -1| = 2 by norm_num,mul_comm M_int 2] at hle
    exact hle
  have hpow: (ω⁻¹)^3 ≤ ω ^ (-(s + 1)) := by
    rw [← rpow_natCast (ω⁻¹) 3,Real.inv_rpow (by linarith), ← rpow_neg (by linarith)]
    exact rpow_le_rpow_of_exponent_le hω (by norm_num; linarith)
  calc
    ‖-(1 / (Complex.I * (ω: ℂ))) * (-(1 / (Complex.I * (ω: ℂ))) *
        (-(1 / (Complex.I * (ω: ℂ))) * ∫ t in (-1: ℝ)..1,
          (fI3 t: ℂ) * Complex.exp (Complex.I * (ω: ℂ) * t)))‖
        = (ω⁻¹)^3 * ‖∫ t in (-1: ℝ)..1, (fI3 t: ℂ) * Complex.exp (Complex.I * (ω: ℂ) * t)‖ := by
          simp only [norm_mul,hnorm_c]; ring
    _ ≤ (ω⁻¹)^3 * (2 * M_int) := mul_le_mul_of_nonneg_left hJ (by positivity)
    _ ≤ ω ^ (-(s + 1)) * (2 * M_int) := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = (2 * M_int) * ω ^ (-(s + 1)) := mul_comm _ _
private noncomputable def h_28 (s u: ℝ): ℝ :=
  if u < 1 then (1 - h_22 (1 - u)) * (2 - u) ^ (s - 1) else 0
private lemma h_29 (s: ℝ) {u: ℝ} (hu: 1 / 2 ≤ u): h_28 s u = 0 := by
  by_cases h1: u < 1
  · simp only [h_28,if_pos h1]
    have h1u: |1 - u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith,by linarith⟩
    rw [h_25 h1u,sub_self,zero_mul]
  · simp [h_28,h1]
private lemma h_30 (s: ℝ) {u: ℝ} (hu: u < 1 / 4): h_28 s u = (2 - u) ^ (s - 1) := by
  simp only [h_28,if_pos (by linarith: u < 1)]
  have h1u: 3 / 4 ≤ |1 - u| := by
    have: 3 / 4 ≤ 1 - u := by linarith
    exact this.trans (le_abs_self _)
  rw [h_26 h1u,sub_zero,one_mul]
private lemma h_31 (s: ℝ): ContDiff ℝ 3 (h_28 s) := by
  rw [contDiff_iff_contDiffAt]
  intro u₀
  by_cases h: u₀ < 1
  · have hpos: 0 < 2 - u₀ := by linarith
    have hnbd: ∀ᶠ u in 𝓝 u₀,h_28 s u = (1 - h_22 (1 - u)) * (2 - u) ^ (s - 1) := by
      filter_upwards [isOpen_Iio.mem_nhds h] with u hu
      simp [h_28,show u < 1 from hu]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hnbd
    refine (contDiffAt_const.sub (h_23.contDiffAt.comp u₀ (contDiffAt_const.sub contDiffAt_id))).mul ?_
    exact (contDiffAt_const.sub contDiffAt_id).rpow_const_of_ne hpos.ne'
  · have hnbd: ∀ᶠ u in 𝓝 u₀,h_28 s u = 0 := by
      filter_upwards [isOpen_Ioi.mem_nhds (show (1 / 2: ℝ) < u₀ by linarith [not_lt.mp h])] with u hu
      exact h_29 s (show (1 / 2: ℝ) < u from hu).le
    exact contDiffAt_const.congr_of_eventuallyEq hnbd
private noncomputable def h_32 (s: ℝ): ℝ := (2: ℝ) ^ (s - 1)
private noncomputable def h_33 (s: ℝ): ℝ := (2: ℝ) ^ (s - 2) * (3 - s)
private noncomputable def h_34 (s: ℝ): ℝ :=
  ((2: ℝ) ^ (s - 1) - 2 * (s - 1) * (2: ℝ) ^ (s - 2) + (s - 1) * (s - 2) * (2: ℝ) ^ (s - 3)) / 2
private noncomputable def h_35 (s u: ℝ): ℝ :=
  (h_32 s + h_33 s * u + h_34 s * u^2) * Real.exp (-u)
private noncomputable def h_36 (s u: ℝ): ℝ :=
  h_28 s u - h_35 s u
private lemma h_37 (s: ℝ) :
    ∃ (R1 R2 R3: ℝ → ℝ) (M0: ℝ),
      0 ≤ M0 ∧
      (∀ x,HasDerivAt (h_36 s) (R1 x) x) ∧
      (∀ x,HasDerivAt R1 (R2 x) x) ∧
      (∀ x,HasDerivAt R2 (R3 x) x) ∧
      Continuous R3 ∧
      (∀ u ∈ Icc (0: ℝ) 1, |R3 u| ≤ M0) ∧
      (∀ u ∈ Icc (0: ℝ) 1, |R2 u| ≤ M0 * u ∧ |R1 u| ≤ M0 * u^2 ∧ |h_36 s u| ≤ M0 * u^3) ∧
      (∀ u: ℝ,1 / 2 < u →
        h_36 s u = -(h_32 s + h_33 s * u + h_34 s * u^2) * Real.exp (-u) ∧
        R1 u = -((h_33 s - h_32 s) + (2 * h_34 s - h_33 s) * u - h_34 s * u^2) * Real.exp (-u) ∧
        R2 u = -((2 * h_34 s - 2 * h_33 s + h_32 s) + (-4 * h_34 s + h_33 s) * u + h_34 s * u^2) * Real.exp (-u) ∧
        R3 u = -((-6 * h_34 s + 3 * h_33 s - h_32 s) + (6 * h_34 s - h_33 s) * u - h_34 s * u^2) * Real.exp (-u)) := by
  let c₀ := h_32 s
  let c₁ := h_33 s
  let c₂ := h_34 s
  have hP_smooth: ContDiff ℝ 3 (h_35 s) := by unfold h_35; fun_prop
  have hR_smooth: ContDiff ℝ 3 (h_36 s) := (h_31 s).sub hP_smooth
  obtain ⟨R1,R2,R3,hR1,hR2,hR3,hR3_cont⟩ := h_21 hR_smooth
  have hR0: h_36 s 0 = 0 := by
    simp [h_36,h_30 s (u := 0) (by norm_num),h_35,h_32]
  have hd_exp: ∀ x: ℝ,HasDerivAt (fun y: ℝ => Real.exp (-y)) (-Real.exp (-x)) x := fun x => by
    exact ((hasDerivAt_neg x).exp).congr_deriv (by ring)
  have hd_quad_exp: ∀ (a0 a1 a2 x: ℝ),
      HasDerivAt (fun y: ℝ => (a0 + a1 * y + a2 * y^2) * Real.exp (-y))
        (((a1 - a0) + (2 * a2 - a1) * x - a2 * x^2) * Real.exp (-x)) x := by
    intro a0 a1 a2 x
    have hp: HasDerivAt (fun y: ℝ => a0 + a1 * y + a2 * y^2) (a1 + 2 * a2 * x) x := by
      have h1 := ((hasDerivAt_const x a0).add ((hasDerivAt_id x).const_mul a1)).add
        ((hasDerivAt_pow 2 x).const_mul a2)
      exact h1.congr_deriv (by ring)
    exact (hp.mul (hd_exp x)).congr_deriv (by ring)
  have hR1_near0: ∀ u < (1 / 4: ℝ),R1 u = -(s - 1) * (2 - u) ^ (s - 2) -
      ((c₁ - c₀) + (2 * c₂ - c₁) * u - c₂ * u^2) * Real.exp (-u) := by
    intro u hu
    have hloc: h_36 s =ᶠ[𝓝 u] fun x => (2 - x) ^ (s - 1) - h_35 s x := by
      filter_upwards [isOpen_Iio.mem_nhds hu] with x hx
      simp [h_36,h_30 s (show x < 1 / 4 from hx)]
    have h2u: 2 - u ≠ 0 := by linarith
    have ha: HasDerivAt (fun x: ℝ => 2 - x) (-1) u := by
      exact ((hasDerivAt_const u (2: ℝ)).sub (hasDerivAt_id u)).congr_deriv (by norm_num)
    have hd_pow: HasDerivAt (fun x: ℝ => (2 - x) ^ (s - 1)) (-(s - 1) * (2 - u) ^ (s - 2)) u := by
      have hb := (Real.hasDerivAt_rpow_const (p := s - 1) (Or.inl h2u)).comp u ha
      exact hb.congr_deriv (by rw [show s - 1 - 1 = s - 2 by ring]; ring)
    exact (hR1 u).unique ((hd_pow.sub (hd_quad_exp c₀ c₁ c₂ u)).congr_of_eventuallyEq hloc)
  have hR1_0: R1 0 = 0 := by
    rw [hR1_near0 0 (by norm_num)]
    have h2pow: (2: ℝ) ^ (s - 1) = 2 * (2: ℝ) ^ (s - 2) := by
      rw [show s - 1 = 1 + (s - 2) by ring,rpow_add two_pos,rpow_one]
    simp only [sub_zero,mul_zero,add_zero,zero_pow two_ne_zero,neg_zero,exp_zero,mul_one,
      c₁,c₀,h_33,h_32,h2pow]
    ring
  have hR2_0: R2 0 = 0 := by
    have hloc: R1 =ᶠ[𝓝 (0: ℝ)] fun u => -(s - 1) * (2 - u) ^ (s - 2) -
        ((c₁ - c₀) + (2 * c₂ - c₁) * u + (-c₂) * u^2) * Real.exp (-u) := by
      filter_upwards [isOpen_Iio.mem_nhds (by norm_num: (0: ℝ) < 1 / 4)] with u hu
      rw [hR1_near0 u (show u < 1 / 4 from hu)]; ring
    have h20: (2 - (0: ℝ)) ≠ 0 := by norm_num
    have ha: HasDerivAt (fun x: ℝ => 2 - x) (-1) (0: ℝ) :=
      ((hasDerivAt_const (0: ℝ) (2: ℝ)).sub (hasDerivAt_id (0: ℝ))).congr_deriv (by norm_num)
    have hd_pow: HasDerivAt (fun x: ℝ => -(s - 1) * (2 - x) ^ (s - 2))
        ((s - 1) * (s - 2) * (2: ℝ) ^ (s - 3)) 0 := by
      have hb := ((Real.hasDerivAt_rpow_const (p := s - 2) (Or.inl h20)).comp 0 ha).const_mul (-(s - 1))
      exact hb.congr_deriv (by rw [sub_zero,show s - 2 - 1 = s - 3 by ring]; ring)
    have hd_P1: HasDerivAt (fun x: ℝ => ((c₁ - c₀) + (2 * c₂ - c₁) * x + (-c₂) * x^2) * Real.exp (-x))
        (2 * c₂ - 2 * c₁ + c₀) 0 :=
      (hd_quad_exp (c₁ - c₀) (2 * c₂ - c₁) (-c₂) 0).congr_deriv (by
        simp only [mul_zero,zero_pow two_ne_zero,sub_zero,add_zero,neg_zero,exp_zero,mul_one]; ring)
    have hval := (hR2 0).unique ((hd_pow.sub hd_P1).congr_of_eventuallyEq hloc)
    rw [hval]
    have h2p1: (2: ℝ) ^ (s - 1) = 4 * (2: ℝ) ^ (s - 3) := by
      rw [show s - 1 = 2 + (s - 3) by ring,rpow_add two_pos]; norm_num
    have h2p2: (2: ℝ) ^ (s - 2) = 2 * (2: ℝ) ^ (s - 3) := by
      rw [show s - 2 = 1 + (s - 3) by ring,rpow_add two_pos,rpow_one]
    simp only [c₂,c₁,c₀,h_34,h_33,h_32,h2p1,h2p2]
    ring
  obtain ⟨M0,hM0⟩ := (isCompact_Icc (a := (0: ℝ)) (b := 1)).exists_bound_of_continuousOn hR3_cont.continuousOn
  have hM0_nn: 0 ≤ M0 := le_trans (norm_nonneg _) (hM0 0 ⟨le_rfl,zero_le_one⟩)
  have hM0_abs: ∀ u ∈ Icc (0: ℝ) 1, |R3 u| ≤ M0 := fun u hu => by simpa [norm_eq_abs] using hM0 u hu
  have hMVT := h_20 zero_lt_one hM0_nn hR0 hR1_0 hR2_0
    (fun u _ => hR1 u) (fun u _ => hR2 u) (fun u _ => hR3 u) hM0_abs
  have hR_tail: ∀ u: ℝ,1 / 2 < u →
      h_36 s u = -(c₀ + c₁ * u + c₂ * u^2) * Real.exp (-u) ∧
      R1 u = -((c₁ - c₀) + (2 * c₂ - c₁) * u - c₂ * u^2) * Real.exp (-u) ∧
      R2 u = -((2 * c₂ - 2 * c₁ + c₀) + (-4 * c₂ + c₁) * u + c₂ * u^2) * Real.exp (-u) ∧
      R3 u = -((-6 * c₂ + 3 * c₁ - c₀) + (6 * c₂ - c₁) * u - c₂ * u^2) * Real.exp (-u) := by
    intro u hu
    have hloc0: ∀ x > (1 / 2: ℝ),h_36 s x = -((c₀ + c₁ * x + c₂ * x^2) * Real.exp (-x)) := fun x hx => by
      simp [h_36,h_29 s hx.le,h_35,c₀,c₁,c₂]
    have hloc1: ∀ x > (1 / 2: ℝ),
        R1 x = -(((c₁ - c₀) + (2 * c₂ - c₁) * x + (-c₂) * x^2) * Real.exp (-x)) := by
      intro x hx
      have hev: h_36 s =ᶠ[𝓝 x] fun y => -((c₀ + c₁ * y + c₂ * y^2) * Real.exp (-y)) := by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy; exact hloc0 y (show (1 / 2: ℝ) < y from hy)
      have hd: HasDerivAt (fun y: ℝ => -((c₀ + c₁ * y + c₂ * y^2) * Real.exp (-y)))
          (-(((c₁ - c₀) + (2 * c₂ - c₁) * x + (-c₂) * x^2) * Real.exp (-x))) x :=
        (hd_quad_exp c₀ c₁ c₂ x).neg.congr_deriv (by ring)
      exact (hR1 x).unique (hd.congr_of_eventuallyEq hev)
    have hloc2: ∀ x > (1 / 2: ℝ),
        R2 x = -(((2 * c₂ - 2 * c₁ + c₀) + (-4 * c₂ + c₁) * x + c₂ * x^2) * Real.exp (-x)) := by
      intro x hx
      have hev: R1 =ᶠ[𝓝 x] fun y => -(((c₁ - c₀) + (2 * c₂ - c₁) * y + (-c₂) * y^2) * Real.exp (-y)) := by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy; exact hloc1 y (show (1 / 2: ℝ) < y from hy)
      have hd: HasDerivAt (fun y: ℝ => -(((c₁ - c₀) + (2 * c₂ - c₁) * y + (-c₂) * y^2) * Real.exp (-y)))
          (-(((2 * c₂ - 2 * c₁ + c₀) + (-4 * c₂ + c₁) * x + c₂ * x^2) * Real.exp (-x))) x :=
        (hd_quad_exp (c₁ - c₀) (2 * c₂ - c₁) (-c₂) x).neg.congr_deriv (by ring)
      exact (hR2 x).unique (hd.congr_of_eventuallyEq hev)
    have h3': R3 u = -(((-6 * c₂ + 3 * c₁ - c₀) + (6 * c₂ - c₁) * u - c₂ * u^2) * Real.exp (-u)) := by
      have hev: R2 =ᶠ[𝓝 u] fun y => -(((2 * c₂ - 2 * c₁ + c₀) + (-4 * c₂ + c₁) * y + c₂ * y^2) * Real.exp (-y)) := by
        filter_upwards [isOpen_Ioi.mem_nhds hu] with y hy; exact hloc2 y (show (1 / 2: ℝ) < y from hy)
      have hd: HasDerivAt (fun y: ℝ => -(((2 * c₂ - 2 * c₁ + c₀) + (-4 * c₂ + c₁) * y + c₂ * y^2) * Real.exp (-y)))
          (-(((-6 * c₂ + 3 * c₁ - c₀) + (6 * c₂ - c₁) * u - c₂ * u^2) * Real.exp (-u))) u :=
        (hd_quad_exp (2 * c₂ - 2 * c₁ + c₀) (-4 * c₂ + c₁) c₂ u).neg.congr_deriv (by ring)
      exact (hR3 u).unique (hd.congr_of_eventuallyEq hev)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hloc0 u hu]; ring
    · rw [hloc1 u hu]; ring
    · rw [hloc2 u hu]; ring
    · rw [h3']; ring
  exact ⟨R1,R2,R3,M0,hM0_nn,hR1,hR2,hR3,hR3_cont,hM0_abs,hMVT,hR_tail⟩
private lemma h_38 {s: ℝ} (_hs0: 0 < s) :
    ∃ (h1 h2 h3: ℝ → ℝ) (C_loc C_tail: ℝ),
      0 ≤ C_loc ∧ 0 ≤ C_tail ∧
      Measurable (fun u: ℝ => if 0 < u then u ^ (s - 1) * h_36 s u else 0) ∧
      Measurable h1 ∧ Measurable h2 ∧ Measurable h3 ∧
      h1 0 = 0 ∧ h2 0 = 0 ∧
      (∀ u ∈ Ioi (0: ℝ),HasDerivAt (fun u: ℝ => if 0 < u then u ^ (s - 1) * h_36 s u else 0) (h1 u) u) ∧
      (∀ u ∈ Ioi (0: ℝ),HasDerivAt h1 (h2 u) u) ∧
      (∀ u ∈ Ioi (0: ℝ),HasDerivAt h2 (h3 u) u) ∧
      (∀ u ∈ Ioc (0: ℝ) 1,
        |(if 0 < u then u ^ (s - 1) * h_36 s u else 0)| ≤ C_loc * u ^ (s + 2) ∧
        |h1 u| ≤ C_loc * u ^ (s + 1) ∧ |h2 u| ≤ C_loc * u ^ s ∧ |h3 u| ≤ C_loc * u ^ (s - 1)) ∧
      (∀ u: ℝ,1 ≤ u →
        |(if 0 < u then u ^ (s - 1) * h_36 s u else 0)| ≤ C_tail * u ^ (s + 1) * Real.exp (-u) ∧
        |h1 u| ≤ C_tail * u ^ (s + 1) * Real.exp (-u) ∧
        |h2 u| ≤ C_tail * u ^ (s + 1) * Real.exp (-u) ∧
        |h3 u| ≤ C_tail * u ^ (s + 1) * Real.exp (-u)) := by
  let c₀ := h_32 s
  let c₁ := h_33 s
  let c₂ := h_34 s
  let R := h_36 s
  obtain ⟨R1,R2,R3,M0,hM0_nn,hR1,hR2,hR3,hR3_cont,hM0_abs,hMVT,hR_tail⟩ := h_37 s
  let h0: ℝ → ℝ := fun u => if 0 < u then u ^ (s - 1) * R u else 0
  let h1: ℝ → ℝ := fun u => if 0 < u then (s - 1) * u ^ (s - 2) * R u + u ^ (s - 1) * R1 u else 0
  let h2: ℝ → ℝ := fun u => if 0 < u then
      (s - 1) * (s - 2) * u ^ (s - 3) * R u + 2 * (s - 1) * u ^ (s - 2) * R1 u + u ^ (s - 1) * R2 u else 0
  let h3: ℝ → ℝ := fun u => if 0 < u then
      (s - 1) * (s - 2) * (s - 3) * u ^ (s - 4) * R u +
      3 * (s - 1) * (s - 2) * u ^ (s - 3) * R1 u +
      3 * (s - 1) * u ^ (s - 2) * R2 u +
      u ^ (s - 1) * R3 u else 0
  have hh01: ∀ u ∈ Ioi (0: ℝ),HasDerivAt h0 (h1 u) u := by
    intro u hu
    have hu0: 0 < u := hu
    have hev: h0 =ᶠ[𝓝 u] fun x => x ^ (s - 1) * R x := by
      filter_upwards [isOpen_Ioi.mem_nhds hu0] with x hx; simp [h0,show 0 < x from hx]
    have hd: HasDerivAt (fun x: ℝ => x ^ (s - 1) * R x) (h1 u) u := by
      have hp := (Real.hasDerivAt_rpow_const (p := s - 1) (Or.inl hu0.ne')).mul (hR1 u)
      exact hp.congr_deriv (by simp only [h1,if_pos hu0,show s - 1 - 1 = s - 2 by ring]; ring)
    exact hd.congr_of_eventuallyEq hev
  have hh12: ∀ u ∈ Ioi (0: ℝ),HasDerivAt h1 (h2 u) u := by
    intro u hu
    have hu0: 0 < u := hu
    have hev: h1 =ᶠ[𝓝 u] fun x => (s - 1) * x ^ (s - 2) * R x + x ^ (s - 1) * R1 x := by
      filter_upwards [isOpen_Ioi.mem_nhds hu0] with x hx; simp [h1,show 0 < x from hx]
    have hd: HasDerivAt (fun x: ℝ => (s - 1) * x ^ (s - 2) * R x + x ^ (s - 1) * R1 x) (h2 u) u := by
      have ha := ((Real.hasDerivAt_rpow_const (p := s - 2) (Or.inl hu0.ne')).const_mul (s - 1)).mul (hR1 u)
      have hb := (Real.hasDerivAt_rpow_const (p := s - 1) (Or.inl hu0.ne')).mul (hR2 u)
      exact (ha.add hb).congr_deriv (by
        simp only [h2,if_pos hu0,show s - 1 - 1 = s - 2 by ring,show s - 2 - 1 = s - 3 by ring]; ring)
    exact hd.congr_of_eventuallyEq hev
  have hh23: ∀ u ∈ Ioi (0: ℝ),HasDerivAt h2 (h3 u) u := by
    intro u hu
    have hu0: 0 < u := hu
    have hev: h2 =ᶠ[𝓝 u] fun x =>
        (s - 1) * (s - 2) * x ^ (s - 3) * R x + 2 * (s - 1) * x ^ (s - 2) * R1 x + x ^ (s - 1) * R2 x := by
      filter_upwards [isOpen_Ioi.mem_nhds hu0] with x hx; simp [h2,show 0 < x from hx]
    have hd: HasDerivAt (fun x: ℝ =>
        (s - 1) * (s - 2) * x ^ (s - 3) * R x + 2 * (s - 1) * x ^ (s - 2) * R1 x + x ^ (s - 1) * R2 x)
        (h3 u) u := by
      have ha := ((Real.hasDerivAt_rpow_const (p := s - 3) (Or.inl hu0.ne')).const_mul ((s - 1) * (s - 2))).mul (hR1 u)
      have hb := ((Real.hasDerivAt_rpow_const (p := s - 2) (Or.inl hu0.ne')).const_mul (2 * (s - 1))).mul (hR2 u)
      have hc := (Real.hasDerivAt_rpow_const (p := s - 1) (Or.inl hu0.ne')).mul (hR3 u)
      exact ((ha.add hb).add hc).congr_deriv (by
        simp only [h3,if_pos hu0,show s - 1 - 1 = s - 2 by ring,show s - 2 - 1 = s - 3 by ring,
          show s - 3 - 1 = s - 4 by ring]; ring)
    exact hd.congr_of_eventuallyEq hev
  let K_s: ℝ := |(s - 1) * (s - 2) * (s - 3)| + 3 * |(s - 1) * (s - 2)| + 3 * |s - 1| + 1
  have hKs_ge1: 1 ≤ K_s := by
    dsimp [K_s]; linarith [abs_nonneg ((s-1)*(s-2)*(s-3)),abs_nonneg ((s-1)*(s-2)),abs_nonneg (s-1)]
  let C_loc: ℝ := K_s * M0
  have hC_loc_nn: 0 ≤ C_loc := mul_nonneg (by linarith) hM0_nn
  have hh_loc: ∀ u ∈ Ioc (0: ℝ) 1,
      |h0 u| ≤ C_loc * u ^ (s + 2) ∧ |h1 u| ≤ C_loc * u ^ (s + 1) ∧
      |h2 u| ≤ C_loc * u ^ s ∧ |h3 u| ≤ C_loc * u ^ (s - 1) := by
    intro u hu
    have hu0: 0 < u := hu.1
    have hu1: u ≤ 1 := hu.2
    obtain ⟨hb2,hb1,hb0⟩ := hMVT u ⟨hu0.le,hu1⟩
    have hpow_id: ∀ (p: ℝ) (k: ℕ),u ^ p * u ^ k = u ^ (p + k) := fun p k => by
      rw [← rpow_natCast u k, ← rpow_add hu0]
    have hr0: 0 ≤ u ^ (s - 1) := (rpow_pos_of_pos hu0 _).le
    have hr1: 0 ≤ u ^ (s - 2) := (rpow_pos_of_pos hu0 _).le
    have hr2: 0 ≤ u ^ (s - 3) := (rpow_pos_of_pos hu0 _).le
    have hr3: 0 ≤ u ^ (s - 4) := (rpow_pos_of_pos hu0 _).le
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [h0,if_pos hu0,abs_mul,abs_of_nonneg hr0]
      calc u ^ (s - 1) * |R u| ≤ u ^ (s - 1) * (M0 * u^3) := mul_le_mul_of_nonneg_left hb0 hr0
        _ = (1 * M0) * u ^ (s + 2) := by rw [one_mul,mul_left_comm,hpow_id (s - 1) 3]; congr 2; push_cast; ring
        _ ≤ C_loc * u ^ (s + 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKs_ge1 hM0_nn) (rpow_pos_of_pos hu0 _).le
    · simp only [h1,if_pos hu0]
      have h1a: |(s - 1) * u ^ (s - 2) * R u| ≤ |s - 1| * M0 * u ^ (s + 1) := by
        rw [abs_mul,abs_mul,abs_of_nonneg hr1]
        calc |s - 1| * u ^ (s - 2) * |R u| ≤ |s - 1| * u ^ (s - 2) * (M0 * u^3) := mul_le_mul_of_nonneg_left hb0 (by positivity)
          _ = |s - 1| * M0 * u ^ (s + 1) := by
              rw [show |s - 1| * u ^ (s - 2) * (M0 * u^3) = |s - 1| * M0 * (u ^ (s - 2) * u^3) by ring,
                hpow_id (s - 2) 3]; congr 2; push_cast; ring
      have h1b: |u ^ (s - 1) * R1 u| ≤ M0 * u ^ (s + 1) := by
        rw [abs_mul,abs_of_nonneg hr0]
        calc u ^ (s - 1) * |R1 u| ≤ u ^ (s - 1) * (M0 * u^2) := mul_le_mul_of_nonneg_left hb1 hr0
          _ = M0 * u ^ (s + 1) := by rw [mul_left_comm,hpow_id (s - 1) 2]; congr 2; push_cast; ring
      have hcoef: (|s - 1| + 1) * M0 ≤ C_loc := mul_le_mul_of_nonneg_right
        (by dsimp [K_s]; linarith [abs_nonneg ((s-1)*(s-2)*(s-3)),abs_nonneg ((s-1)*(s-2)),abs_nonneg (s-1)]) hM0_nn
      calc |(s - 1) * u ^ (s - 2) * R u + u ^ (s - 1) * R1 u|
          ≤ |(s - 1) * u ^ (s - 2) * R u| + |u ^ (s - 1) * R1 u| := abs_add_le _ _
        _ ≤ ((|s - 1| + 1) * M0) * u ^ (s + 1) := by linarith
        _ ≤ C_loc * u ^ (s + 1) := mul_le_mul_of_nonneg_right hcoef (rpow_pos_of_pos hu0 _).le
    · simp only [h2,if_pos hu0]
      have h2a: |(s - 1) * (s - 2) * u ^ (s - 3) * R u| ≤ |(s - 1) * (s - 2)| * M0 * u ^ s := by
        rw [abs_mul,abs_mul,abs_of_nonneg hr2]
        calc |(s - 1) * (s - 2)| * u ^ (s - 3) * |R u| ≤ |(s - 1) * (s - 2)| * u ^ (s - 3) * (M0 * u^3) :=
              mul_le_mul_of_nonneg_left hb0 (by positivity)
          _ = |(s - 1) * (s - 2)| * M0 * u ^ s := by
              rw [show |(s - 1) * (s - 2)| * u ^ (s - 3) * (M0 * u^3) =
                |(s - 1) * (s - 2)| * M0 * (u ^ (s - 3) * u^3) by ring,hpow_id (s - 3) 3]
              congr 2; push_cast; ring
      have h2b: |2 * (s - 1) * u ^ (s - 2) * R1 u| ≤ 2 * |s - 1| * M0 * u ^ s := by
        rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num: (0: ℝ) ≤ 2),abs_of_nonneg hr1]
        calc 2 * |s - 1| * u ^ (s - 2) * |R1 u| ≤ 2 * |s - 1| * u ^ (s - 2) * (M0 * u^2) :=
              mul_le_mul_of_nonneg_left hb1 (by positivity)
          _ = 2 * |s - 1| * M0 * u ^ s := by
              rw [show 2 * |s - 1| * u ^ (s - 2) * (M0 * u^2) =
                2 * |s - 1| * M0 * (u ^ (s - 2) * u^2) by ring,hpow_id (s - 2) 2]
              congr 2; push_cast; ring
      have h2c: |u ^ (s - 1) * R2 u| ≤ M0 * u ^ s := by
        rw [abs_mul,abs_of_nonneg hr0]
        calc u ^ (s - 1) * |R2 u| ≤ u ^ (s - 1) * (M0 * u) := mul_le_mul_of_nonneg_left hb2 hr0
          _ = M0 * u ^ s := by
              rw [show u ^ (s - 1) * (M0 * u) = M0 * (u ^ (s - 1) * u ^ (1: ℕ)) by ring,hpow_id (s - 1) 1]
              congr 2; push_cast; ring
      have hcoef: (|(s - 1) * (s - 2)| + 2 * |s - 1| + 1) * M0 ≤ C_loc := mul_le_mul_of_nonneg_right
        (by dsimp [K_s]; linarith [abs_nonneg ((s-1)*(s-2)*(s-3)),abs_nonneg ((s-1)*(s-2)),abs_nonneg (s-1)]) hM0_nn
      calc |(s - 1) * (s - 2) * u ^ (s - 3) * R u + 2 * (s - 1) * u ^ (s - 2) * R1 u + u ^ (s - 1) * R2 u|
          ≤ |(s - 1) * (s - 2) * u ^ (s - 3) * R u| + |2 * (s - 1) * u ^ (s - 2) * R1 u| +
            |u ^ (s - 1) * R2 u| :=
              (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ ((|(s - 1) * (s - 2)| + 2 * |s - 1| + 1) * M0) * u ^ s := by linarith
        _ ≤ C_loc * u ^ s := mul_le_mul_of_nonneg_right hcoef (rpow_pos_of_pos hu0 _).le
    · simp only [h3,if_pos hu0]
      have h3a: |(s - 1) * (s - 2) * (s - 3) * u ^ (s - 4) * R u| ≤
          |(s - 1) * (s - 2) * (s - 3)| * M0 * u ^ (s - 1) := by
        rw [abs_mul,abs_mul,abs_of_nonneg hr3]
        calc |(s - 1) * (s - 2) * (s - 3)| * u ^ (s - 4) * |R u|
            ≤ |(s - 1) * (s - 2) * (s - 3)| * u ^ (s - 4) * (M0 * u^3) := mul_le_mul_of_nonneg_left hb0 (by positivity)
          _ = |(s - 1) * (s - 2) * (s - 3)| * M0 * u ^ (s - 1) := by
              rw [show |(s - 1) * (s - 2) * (s - 3)| * u ^ (s - 4) * (M0 * u^3) =
                |(s - 1) * (s - 2) * (s - 3)| * M0 * (u ^ (s - 4) * u^3) by ring,hpow_id (s - 4) 3]
              congr 2; push_cast; ring
      have h3b: |3 * (s - 1) * (s - 2) * u ^ (s - 3) * R1 u| ≤
          3 * |(s - 1) * (s - 2)| * M0 * u ^ (s - 1) := by
        rw [show 3 * (s - 1) * (s - 2) = 3 * ((s - 1) * (s - 2)) by ring,
          abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num: (0: ℝ) ≤ 3),abs_of_nonneg hr2]
        calc 3 * |(s - 1) * (s - 2)| * u ^ (s - 3) * |R1 u|
            ≤ 3 * |(s - 1) * (s - 2)| * u ^ (s - 3) * (M0 * u^2) := mul_le_mul_of_nonneg_left hb1 (by positivity)
          _ = 3 * |(s - 1) * (s - 2)| * M0 * u ^ (s - 1) := by
              rw [show 3 * |(s - 1) * (s - 2)| * u ^ (s - 3) * (M0 * u^2) =
                3 * |(s - 1) * (s - 2)| * M0 * (u ^ (s - 3) * u^2) by ring,hpow_id (s - 3) 2]
              congr 2; push_cast; ring
      have h3c: |3 * (s - 1) * u ^ (s - 2) * R2 u| ≤ 3 * |s - 1| * M0 * u ^ (s - 1) := by
        rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num: (0: ℝ) ≤ 3),abs_of_nonneg hr1]
        calc 3 * |s - 1| * u ^ (s - 2) * |R2 u|
            ≤ 3 * |s - 1| * u ^ (s - 2) * (M0 * u) := mul_le_mul_of_nonneg_left hb2 (by positivity)
          _ = 3 * |s - 1| * M0 * u ^ (s - 1) := by
              rw [show 3 * |s - 1| * u ^ (s - 2) * (M0 * u) =
                3 * |s - 1| * M0 * (u ^ (s - 2) * u ^ (1: ℕ)) by ring,hpow_id (s - 2) 1]
              congr 2; push_cast; ring
      have h3d: |u ^ (s - 1) * R3 u| ≤ M0 * u ^ (s - 1) := by
        rw [abs_mul,abs_of_nonneg hr0]
        calc u ^ (s - 1) * |R3 u| ≤ u ^ (s - 1) * M0 := mul_le_mul_of_nonneg_left (hM0_abs u ⟨hu0.le,hu1⟩) hr0
          _ = M0 * u ^ (s - 1) := mul_comm _ _
      calc |(s - 1) * (s - 2) * (s - 3) * u ^ (s - 4) * R u +
            3 * (s - 1) * (s - 2) * u ^ (s - 3) * R1 u +
            3 * (s - 1) * u ^ (s - 2) * R2 u + u ^ (s - 1) * R3 u|
          ≤ |(s - 1) * (s - 2) * (s - 3) * u ^ (s - 4) * R u| +
            |3 * (s - 1) * (s - 2) * u ^ (s - 3) * R1 u| +
            |3 * (s - 1) * u ^ (s - 2) * R2 u| + |u ^ (s - 1) * R3 u| :=
              (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
        _ ≤ C_loc * u ^ (s - 1) := by dsimp [C_loc,K_s]; linarith
  let B_poly: ℝ := |c₀| + |c₁| + |c₂| + |c₁ - c₀| + |2 * c₂ - c₁| + |2 * c₂ - 2 * c₁ + c₀| +
      |-4 * c₂ + c₁| + |-6 * c₂ + 3 * c₁ - c₀| + |6 * c₂ - c₁|
  have hB_nn: 0 ≤ B_poly := by dsimp [B_poly]; positivity
  let C_tail: ℝ := K_s * B_poly
  have hC_tail_nn: 0 ≤ C_tail := mul_nonneg (by linarith) hB_nn
  have hh_tail: ∀ u: ℝ,1 ≤ u →
      |h0 u| ≤ C_tail * u ^ (s + 1) * Real.exp (-u) ∧
      |h1 u| ≤ C_tail * u ^ (s + 1) * Real.exp (-u) ∧
      |h2 u| ≤ C_tail * u ^ (s + 1) * Real.exp (-u) ∧
      |h3 u| ≤ C_tail * u ^ (s + 1) * Real.exp (-u) := by
    intro u hu1
    have hu0: 0 < u := by linarith
    obtain ⟨ht0,ht1,ht2,ht3⟩ := hR_tail u (by linarith)
    have h1u: 1 ≤ u^2 := by nlinarith
    have hu_le: u ≤ u^2 := by nlinarith
    have hR_b: |R u| ≤ B_poly * u^2 * Real.exp (-u) ∧
        |R1 u| ≤ B_poly * u^2 * Real.exp (-u) ∧
        |R2 u| ≤ B_poly * u^2 * Real.exp (-u) ∧
        |R3 u| ≤ B_poly * u^2 * Real.exp (-u) := by
      have hexp: 0 < Real.exp (-u) := exp_pos (-u)
      have hquad: ∀ a0 a1 a2: ℝ, |a0| + |a1| + |a2| ≤ B_poly →
          |-(a0 + a1 * u + a2 * u^2) * Real.exp (-u)| ≤ B_poly * u^2 * Real.exp (-u) := by
        intro a0 a1 a2 hab
        rw [abs_mul,abs_neg,abs_of_pos hexp]
        have htri: |a0 + a1 * u + a2 * u^2| ≤ (|a0| + |a1| + |a2|) * u^2 := by
          have h1 := (abs_add_le (a0 + a1 * u) (a2 * u^2)).trans (add_le_add (abs_add_le a0 (a1 * u)) le_rfl)
          rw [abs_mul,abs_mul,abs_of_pos hu0,abs_of_pos (sq_pos_of_pos hu0)] at h1
          nlinarith [abs_nonneg a0,abs_nonneg a1,abs_nonneg a2]
        have h2: |a0 + a1 * u + a2 * u^2| ≤ B_poly * u^2 :=
          htri.trans (mul_le_mul_of_nonneg_right hab (sq_nonneg u))
        exact mul_le_mul_of_nonneg_right h2 hexp.le
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp [R]; rw [ht0]; exact hquad c₀ c₁ c₂ (by dsimp [B_poly]; linarith [abs_nonneg (c₁-c₀),abs_nonneg (2*c₂-c₁),abs_nonneg (2*c₂-2*c₁+c₀),abs_nonneg (-4*c₂+c₁),abs_nonneg (-6*c₂+3*c₁-c₀),abs_nonneg (6*c₂-c₁)])
      · rw [ht1,show (c₁ - c₀) + (2 * c₂ - c₁) * u - c₂ * u^2 = (c₁ - c₀) + (2 * c₂ - c₁) * u + (-c₂) * u^2 by ring]
        exact hquad (c₁ - c₀) (2 * c₂ - c₁) (-c₂) (by rw [abs_neg]; dsimp [B_poly]; linarith [abs_nonneg c₀,abs_nonneg c₁,abs_nonneg (2*c₂-2*c₁+c₀),abs_nonneg (-4*c₂+c₁),abs_nonneg (-6*c₂+3*c₁-c₀),abs_nonneg (6*c₂-c₁)])
      · rw [ht2]
        exact hquad (2 * c₂ - 2 * c₁ + c₀) (-4 * c₂ + c₁) c₂ (by dsimp [B_poly]; linarith [abs_nonneg c₀,abs_nonneg c₁,abs_nonneg (c₁-c₀),abs_nonneg (2*c₂-c₁),abs_nonneg (-6*c₂+3*c₁-c₀),abs_nonneg (6*c₂-c₁)])
      · rw [ht3,show (-6 * c₂ + 3 * c₁ - c₀) + (6 * c₂ - c₁) * u - c₂ * u^2 = (-6 * c₂ + 3 * c₁ - c₀) + (6 * c₂ - c₁) * u + (-c₂) * u^2 by ring]
        exact hquad (-6 * c₂ + 3 * c₁ - c₀) (6 * c₂ - c₁) (-c₂) (by rw [abs_neg]; dsimp [B_poly]; linarith [abs_nonneg c₀,abs_nonneg c₁,abs_nonneg (c₁-c₀),abs_nonneg (2*c₂-c₁),abs_nonneg (2*c₂-2*c₁+c₀),abs_nonneg (-4*c₂+c₁)])
    have hpow_le: ∀ p: ℝ,p ≤ s - 1 → u ^ p * u^2 ≤ u ^ (s + 1) := fun p hp => by
      rw [← rpow_natCast u 2, ← rpow_add hu0]
      exact rpow_le_rpow_of_exponent_le hu1 (by push_cast; linarith)
    have hup: 0 ≤ u ^ (s + 1) * Real.exp (-u) := by positivity
    have hterm: ∀ (p: ℝ) (fval: ℝ),p ≤ s - 1 → |fval| ≤ B_poly * u^2 * Real.exp (-u) →
        |u ^ p * fval| ≤ B_poly * (u ^ (s + 1) * Real.exp (-u)) := by
      intro p fval hp hf
      rw [abs_mul,abs_of_pos (rpow_pos_of_pos hu0 p)]
      calc u ^ p * |fval| ≤ u ^ p * (B_poly * u^2 * Real.exp (-u)) := mul_le_mul_of_nonneg_left hf (rpow_pos_of_pos hu0 p).le
        _ = B_poly * ((u ^ p * u^2) * Real.exp (-u)) := by ring
        _ ≤ B_poly * (u ^ (s + 1) * Real.exp (-u)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hpow_le p hp) (exp_pos _).le) hB_nn
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [h0,if_pos hu0]
      calc |u ^ (s - 1) * R u| ≤ (1 * B_poly) * (u ^ (s + 1) * Real.exp (-u)) := by
            rw [one_mul]; exact hterm (s - 1) (R u) le_rfl hR_b.1
        _ ≤ C_tail * (u ^ (s + 1) * Real.exp (-u)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKs_ge1 hB_nn) hup
        _ = C_tail * u ^ (s + 1) * Real.exp (-u) := by ring
    · simp only [h1,if_pos hu0]
      have ha: |(s - 1) * u ^ (s - 2) * R u| ≤ |s - 1| * B_poly * (u ^ (s + 1) * Real.exp (-u)) := by
        rw [mul_assoc,abs_mul,mul_assoc]
        exact mul_le_mul_of_nonneg_left (hterm (s - 2) (R u) (by linarith) hR_b.1) (abs_nonneg _)
      have hb := hterm (s - 1) (R1 u) le_rfl hR_b.2.1
      have hcoef: (|s - 1| + 1) * B_poly ≤ C_tail := mul_le_mul_of_nonneg_right
        (by dsimp [K_s]; linarith [abs_nonneg ((s-1)*(s-2)*(s-3)),abs_nonneg ((s-1)*(s-2)),abs_nonneg (s-1)]) hB_nn
      calc |(s - 1) * u ^ (s - 2) * R u + u ^ (s - 1) * R1 u|
          ≤ |(s - 1) * u ^ (s - 2) * R u| + |u ^ (s - 1) * R1 u| := abs_add_le _ _
        _ ≤ ((|s - 1| + 1) * B_poly) * (u ^ (s + 1) * Real.exp (-u)) := by linarith
        _ ≤ C_tail * (u ^ (s + 1) * Real.exp (-u)) := mul_le_mul_of_nonneg_right hcoef hup
        _ = C_tail * u ^ (s + 1) * Real.exp (-u) := by ring
    · simp only [h2,if_pos hu0]
      have ha: |(s - 1) * (s - 2) * u ^ (s - 3) * R u| ≤ |(s - 1) * (s - 2)| * B_poly * (u ^ (s + 1) * Real.exp (-u)) := by
        rw [mul_assoc ((s - 1) * (s - 2)),abs_mul,mul_assoc]
        exact mul_le_mul_of_nonneg_left (hterm (s - 3) (R u) (by linarith) hR_b.1) (abs_nonneg _)
      have hb: |2 * (s - 1) * u ^ (s - 2) * R1 u| ≤ 2 * |s - 1| * B_poly * (u ^ (s + 1) * Real.exp (-u)) := by
        rw [show 2 * (s - 1) * u ^ (s - 2) * R1 u = (2 * (s - 1)) * (u ^ (s - 2) * R1 u) by ring,
          abs_mul,abs_mul,abs_of_nonneg (by norm_num: (0: ℝ) ≤ 2)]
        calc 2 * |s - 1| * |u ^ (s - 2) * R1 u|
            ≤ (2 * |s - 1|) * (B_poly * (u ^ (s + 1) * Real.exp (-u))) :=
              mul_le_mul_of_nonneg_left (hterm (s - 2) (R1 u) (by linarith) hR_b.2.1) (by positivity)
          _ = 2 * |s - 1| * B_poly * (u ^ (s + 1) * Real.exp (-u)) := by ring
      have hc := hterm (s - 1) (R2 u) le_rfl hR_b.2.2.1
      have hcoef: (|(s - 1) * (s - 2)| + 2 * |s - 1| + 1) * B_poly ≤ C_tail := mul_le_mul_of_nonneg_right
        (by dsimp [K_s]; linarith [abs_nonneg ((s-1)*(s-2)*(s-3)),abs_nonneg ((s-1)*(s-2)),abs_nonneg (s-1)]) hB_nn
      calc |(s - 1) * (s - 2) * u ^ (s - 3) * R u + 2 * (s - 1) * u ^ (s - 2) * R1 u + u ^ (s - 1) * R2 u|
          ≤ |(s - 1) * (s - 2) * u ^ (s - 3) * R u| + |2 * (s - 1) * u ^ (s - 2) * R1 u| + |u ^ (s - 1) * R2 u| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ ((|(s - 1) * (s - 2)| + 2 * |s - 1| + 1) * B_poly) * (u ^ (s + 1) * Real.exp (-u)) := by linarith
        _ ≤ C_tail * (u ^ (s + 1) * Real.exp (-u)) := mul_le_mul_of_nonneg_right hcoef hup
        _ = C_tail * u ^ (s + 1) * Real.exp (-u) := by ring
    · simp only [h3,if_pos hu0]
      have ha: |(s - 1) * (s - 2) * (s - 3) * u ^ (s - 4) * R u| ≤
          |(s - 1) * (s - 2) * (s - 3)| * B_poly * (u ^ (s + 1) * Real.exp (-u)) := by
        rw [show (s - 1) * (s - 2) * (s - 3) * u ^ (s - 4) * R u =
            ((s - 1) * (s - 2) * (s - 3)) * (u ^ (s - 4) * R u) by ring,abs_mul]
        calc |(s - 1) * (s - 2) * (s - 3)| * |u ^ (s - 4) * R u|
            ≤ |(s - 1) * (s - 2) * (s - 3)| * (B_poly * (u ^ (s + 1) * Real.exp (-u))) :=
              mul_le_mul_of_nonneg_left (hterm (s - 4) (R u) (by linarith) hR_b.1) (abs_nonneg _)
          _ = |(s - 1) * (s - 2) * (s - 3)| * B_poly * (u ^ (s + 1) * Real.exp (-u)) := by ring
      have hb: |3 * (s - 1) * (s - 2) * u ^ (s - 3) * R1 u| ≤
          3 * |(s - 1) * (s - 2)| * B_poly * (u ^ (s + 1) * Real.exp (-u)) := by
        rw [show 3 * (s - 1) * (s - 2) * u ^ (s - 3) * R1 u = (3 * ((s - 1) * (s - 2))) * (u ^ (s - 3) * R1 u) by ring,
          abs_mul,abs_mul,abs_of_nonneg (by norm_num: (0: ℝ) ≤ 3)]
        calc 3 * |(s - 1) * (s - 2)| * |u ^ (s - 3) * R1 u|
            ≤ (3 * |(s - 1) * (s - 2)|) * (B_poly * (u ^ (s + 1) * Real.exp (-u))) :=
              mul_le_mul_of_nonneg_left (hterm (s - 3) (R1 u) (by linarith) hR_b.2.1) (by positivity)
          _ = 3 * |(s - 1) * (s - 2)| * B_poly * (u ^ (s + 1) * Real.exp (-u)) := by ring
      have hc: |3 * (s - 1) * u ^ (s - 2) * R2 u| ≤ 3 * |s - 1| * B_poly * (u ^ (s + 1) * Real.exp (-u)) := by
        rw [show 3 * (s - 1) * u ^ (s - 2) * R2 u = (3 * (s - 1)) * (u ^ (s - 2) * R2 u) by ring,
          abs_mul,abs_mul,abs_of_nonneg (by norm_num: (0: ℝ) ≤ 3)]
        calc 3 * |s - 1| * |u ^ (s - 2) * R2 u|
            ≤ (3 * |s - 1|) * (B_poly * (u ^ (s + 1) * Real.exp (-u))) :=
              mul_le_mul_of_nonneg_left (hterm (s - 2) (R2 u) (by linarith) hR_b.2.2.1) (by positivity)
          _ = 3 * |s - 1| * B_poly * (u ^ (s + 1) * Real.exp (-u)) := by ring
      have hd := hterm (s - 1) (R3 u) le_rfl hR_b.2.2.2
      calc |(s - 1) * (s - 2) * (s - 3) * u ^ (s - 4) * R u +
            3 * (s - 1) * (s - 2) * u ^ (s - 3) * R1 u +
            3 * (s - 1) * u ^ (s - 2) * R2 u + u ^ (s - 1) * R3 u|
          ≤ |(s - 1) * (s - 2) * (s - 3) * u ^ (s - 4) * R u| +
            |3 * (s - 1) * (s - 2) * u ^ (s - 3) * R1 u| +
            |3 * (s - 1) * u ^ (s - 2) * R2 u| + |u ^ (s - 1) * R3 u| :=
              (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
        _ ≤ C_tail * (u ^ (s + 1) * Real.exp (-u)) := by dsimp [C_tail,K_s]; linarith
        _ = C_tail * u ^ (s + 1) * Real.exp (-u) := by ring
  have hR_m: Measurable R := (continuous_iff_continuousAt.mpr fun x => (hR1 x).continuousAt).measurable
  have hR1_m: Measurable R1 := (continuous_iff_continuousAt.mpr fun x => (hR2 x).continuousAt).measurable
  have hR2_m: Measurable R2 := (continuous_iff_continuousAt.mpr fun x => (hR3 x).continuousAt).measurable
  have hR3_m: Measurable R3 := hR3_cont.measurable
  have hh0_m: Measurable h0 :=
    Measurable.ite measurableSet_Ioi ((measurable_id.pow_const (s - 1)).mul hR_m) measurable_const
  have hh1_m: Measurable h1 :=
    Measurable.ite measurableSet_Ioi
      (((measurable_const.mul (measurable_id.pow_const (s - 2))).mul hR_m).add
        ((measurable_id.pow_const (s - 1)).mul hR1_m)) measurable_const
  have hh2_m: Measurable h2 :=
    Measurable.ite measurableSet_Ioi
      ((((measurable_const.mul (measurable_id.pow_const (s - 3))).mul hR_m).add
        ((measurable_const.mul (measurable_id.pow_const (s - 2))).mul hR1_m)).add
        ((measurable_id.pow_const (s - 1)).mul hR2_m)) measurable_const
  have hh3_m: Measurable h3 :=
    Measurable.ite measurableSet_Ioi
      (((((measurable_const.mul (measurable_id.pow_const (s - 4))).mul hR_m).add
        ((measurable_const.mul (measurable_id.pow_const (s - 3))).mul hR1_m)).add
        ((measurable_const.mul (measurable_id.pow_const (s - 2))).mul hR2_m)).add
        ((measurable_id.pow_const (s - 1)).mul hR3_m)) measurable_const
  exact ⟨h1,h2,h3,C_loc,C_tail,hC_loc_nn,hC_tail_nn,hh0_m,hh1_m,hh2_m,hh3_m,
    by simp [h1],by simp [h2],hh01,hh12,hh23,hh_loc,hh_tail⟩
private lemma h_39 {s: ℝ} (hs0: 0 < s) (hs2: s < 2) :
    ∃ M_rem: ℝ,0 ≤ M_rem ∧
      IntegrableOn (fun u: ℝ => ((if 0 < u then u ^ (s - 1) * h_36 s u else 0: ℝ): ℂ)) (Ioi 0) volume ∧
      ∀ ω: ℝ,1 ≤ ω →
        ‖∫ u in Ioi (0: ℝ),
            ((if 0 < u then u ^ (s - 1) * h_36 s u else 0: ℝ): ℂ) *
              Complex.exp (-Complex.I * (ω: ℂ) * u)‖ ≤
          M_rem * ω ^ (-(s + 1)) := by
  let h0: ℝ → ℝ := fun u => if 0 < u then u ^ (s - 1) * h_36 s u else 0
  obtain ⟨h1,h2,h3,C_loc,C_tail,hC_loc_nn,hC_tail_nn,hh0_m,hh1_m,hh2_m,hh3_m,
    hh1_0,hh2_0,hh01,hh12,hh23,hh_loc,hh_tail⟩ := h_38 hs0
  let dom: ℝ → ℝ := fun u => (if u ≤ 1 then C_loc * u ^ (s - 1) else 0) + C_tail * u ^ (s + 1) * Real.exp (-u)
  have hdom_int: IntegrableOn dom (Ioi 0) volume := by
    have h1: IntegrableOn (fun u: ℝ => if u ≤ 1 then C_loc * u ^ (s - 1) else 0) (Ioi 0) volume := by
      have hi: IntegrableOn (fun u: ℝ => C_loc * u ^ (s - 1)) (Ioc 0 1) volume :=
        ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := s - 1) (by linarith)).1).const_mul C_loc
      have hind: IntegrableOn ((Ioc (0: ℝ) 1).indicator (fun u: ℝ => C_loc * u ^ (s - 1))) (Ioi 0) volume :=
        ((integrable_indicator_iff measurableSet_Ioc).mpr hi).integrableOn
      exact IntegrableOn.congr_fun hind (fun u hu => by
        by_cases hle: u ≤ 1
        · simp [Set.indicator,mem_Ioc,show 0 < u from hu,hle]
        · simp [Set.indicator,mem_Ioc,hle]) measurableSet_Ioi
    have h2: IntegrableOn (fun u: ℝ => C_tail * u ^ (s + 1) * Real.exp (-u)) (Ioi 0) volume := by
      have hi := (h_14 (s := s + 2) (c := 1) (by linarith) zero_lt_one).const_mul C_tail
      exact IntegrableOn.congr_fun hi (fun u _ => by
        rw [show s + 2 - 1 = s + 1 by ring,neg_one_mul, ← mul_assoc]) measurableSet_Ioi
    exact h1.add h2
  have hdom_ge: ∀ u ∈ Ioi (0: ℝ), |h0 u| ≤ dom u ∧ |h1 u| ≤ dom u ∧ |h2 u| ≤ dom u ∧ |h3 u| ≤ dom u := by
    intro u hu
    have hu0: 0 < u := hu
    by_cases hle: u ≤ 1
    · obtain ⟨b0,b1,b2,b3⟩ := hh_loc u ⟨hu0,hle⟩
      have htail_nn: 0 ≤ C_tail * u ^ (s + 1) * Real.exp (-u) := by positivity
      have hpow0: u ^ (s + 2) ≤ u ^ (s - 1) := rpow_le_rpow_of_exponent_ge hu0 hle (by linarith)
      have hpow1: u ^ (s + 1) ≤ u ^ (s - 1) := rpow_le_rpow_of_exponent_ge hu0 hle (by linarith)
      have hpow2: u ^ s ≤ u ^ (s - 1) := rpow_le_rpow_of_exponent_ge hu0 hle (by linarith)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [dom,if_pos hle]
      · exact b0.trans (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hpow0 hC_loc_nn) htail_nn)
      · exact b1.trans (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hpow1 hC_loc_nn) htail_nn)
      · exact b2.trans (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hpow2 hC_loc_nn) htail_nn)
      · exact b3.trans (le_add_of_nonneg_right htail_nn)
    · push Not at hle
      obtain ⟨b0,b1,b2,b3⟩ := hh_tail u hle.le
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [dom,if_neg (not_le.mpr hle),zero_add] <;> assumption
  have hh0_int: IntegrableOn (fun u => (h0 u: ℂ)) (Ioi 0) volume :=
    hdom_int.mono' (Complex.continuous_ofReal.measurable.comp hh0_m).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => by simpa [Complex.norm_real] using (hdom_ge u hu).1)
  have hh1_int: IntegrableOn (fun u => (h1 u: ℂ)) (Ioi 0) volume :=
    hdom_int.mono' (Complex.continuous_ofReal.measurable.comp hh1_m).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => by simpa [Complex.norm_real] using (hdom_ge u hu).2.1)
  have hh2_int: IntegrableOn (fun u => (h2 u: ℂ)) (Ioi 0) volume :=
    hdom_int.mono' (Complex.continuous_ofReal.measurable.comp hh2_m).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => by simpa [Complex.norm_real] using (hdom_ge u hu).2.2.1)
  have hh3_int: IntegrableOn (fun u => (h3 u: ℂ)) (Ioi 0) volume :=
    hdom_int.mono' (Complex.continuous_ofReal.measurable.comp hh3_m).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => by simpa [Complex.norm_real] using (hdom_ge u hu).2.2.2)
  have htend0_of_pow: ∀ (g: ℝ → ℝ) (p: ℝ),0 < p → g 0 = 0 →
      (∀ u ∈ Ioc (0: ℝ) 1, |g u| ≤ C_loc * u ^ p) → ContinuousWithinAt (fun u => (g u: ℂ)) (Ici 0) 0 := by
    intro g p hp hg0 hgb
    have hR_cont: ContinuousWithinAt g (Ici 0) 0 := by
      rw [ContinuousWithinAt,hg0,Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hpow_t: Tendsto (fun u: ℝ => C_loc * u ^ p) (𝓝[≥] 0) (𝓝 0) := by
        have hcont: ContinuousWithinAt (fun u: ℝ => C_loc * u ^ p) (Ici 0) 0 :=
          ((Real.continuous_rpow_const hp.le).continuousWithinAt (s := Ici 0) (x := 0)).const_mul C_loc
        simpa [Real.zero_rpow hp.ne'] using hcont.tendsto
      obtain ⟨δ,hδ,hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp hpow_t ε hε
      refine ⟨min δ 1,lt_min hδ zero_lt_one,fun u hu hdist => ?_⟩
      rw [Real.dist_eq,sub_zero] at hdist ⊢
      rcases eq_or_lt_of_le (show 0 ≤ u from hu) with rfl | hu0
      · simpa [hg0] using hε
      · have hu1: u ≤ 1 := by
          have: u < 1 := by rw [abs_of_pos hu0] at hdist; exact lt_of_lt_of_le hdist (min_le_right _ _)
          exact this.le
        have hlt := hδ_lt hu (by rw [Real.dist_eq,sub_zero]; exact lt_of_lt_of_le hdist (min_le_left _ _))
        rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg hC_loc_nn (rpow_pos_of_pos hu0 p).le)] at hlt
        exact (hgb u ⟨hu0,hu1⟩).trans_lt hlt
    exact Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt hR_cont
  have htendInf_of_tail: ∀ (g: ℝ → ℝ),
      (∀ u: ℝ,1 ≤ u → |g u| ≤ C_tail * u ^ (s + 1) * Real.exp (-u)) →
      Tendsto (fun u => (g u: ℂ)) atTop (𝓝 0) := by
    intro g hgb
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hpow_exp: Tendsto (fun u: ℝ => C_tail * u ^ (s + 1) * Real.exp (-u)) atTop (𝓝 0) := by
      let m: ℕ := Nat.ceil (s + 1)
      have hm: s + 1 ≤ (m: ℝ) := Nat.le_ceil _
      have h1: Tendsto (fun u: ℝ => C_tail * (u ^ m * Real.exp (-u))) atTop (𝓝 0) := by
        simpa [mul_zero] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).const_mul C_tail
      refine squeeze_zero' ?_ ?_ h1
      · filter_upwards [eventually_ge_atTop (1: ℝ)] with u hu
        have: 0 ≤ u := by linarith
        positivity
      · filter_upwards [eventually_ge_atTop (1: ℝ)] with u hu
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le) hC_tail_nn
        rw [← rpow_natCast u m]
        exact rpow_le_rpow_of_exponent_le hu hm
    refine squeeze_zero_norm' ?_ hpow_exp
    filter_upwards [eventually_ge_atTop (1: ℝ)] with u hu
    rw [norm_eq_abs,abs_norm,Complex.norm_real,norm_eq_abs]
    exact hgb u hu
  let M_rem: ℝ := ∫ u in Ioi (0: ℝ),dom u
  have hMrem_nn: 0 ≤ M_rem := setIntegral_nonneg measurableSet_Ioi fun u hu =>
    le_trans (abs_nonneg (h0 u)) (hdom_ge u hu).1
  refine ⟨M_rem,hMrem_nn,hh0_int,fun ω hω => ?_⟩
  have hω0: ω ≠ 0 := by linarith
  have i1 := h_17 hω0 (htend0_of_pow h0 (s + 2) (by linarith) (by simp [h0]) fun u hu => (hh_loc u hu).1)
    (by simp [h0]) (fun u hu => (hh01 u hu).ofReal_comp)
    (htendInf_of_tail h0 fun u hu => (hh_tail u hu).1) hh0_int hh1_int
  have i2 := h_17 hω0 (htend0_of_pow h1 (s + 1) (by linarith) hh1_0 fun u hu => (hh_loc u hu).2.1)
    (by simp [hh1_0]) (fun u hu => (hh12 u hu).ofReal_comp)
    (htendInf_of_tail h1 fun u hu => (hh_tail u hu).2.1) hh1_int hh2_int
  have i3 := h_17 hω0 (htend0_of_pow h2 s hs0 hh2_0 fun u hu => (hh_loc u hu).2.2.1)
    (by simp [hh2_0]) (fun u hu => (hh23 u hu).ofReal_comp)
    (htendInf_of_tail h2 fun u hu => (hh_tail u hu).2.2.1) hh2_int hh3_int
  rw [i1,i2,i3]
  have hnorm_c: ‖(1: ℂ) / (Complex.I * (ω: ℂ))‖ = ω⁻¹ := by
    rw [one_div,norm_inv,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
      norm_eq_abs,abs_of_pos (by linarith)]
  have hJ: ‖∫ u in Ioi (0: ℝ), (h3 u: ℂ) * Complex.exp (-Complex.I * (ω: ℂ) * u)‖ ≤ M_rem := by
    calc ‖∫ u in Ioi (0: ℝ), (h3 u: ℂ) * Complex.exp (-Complex.I * (ω: ℂ) * u)‖
        ≤ ∫ u in Ioi (0: ℝ), ‖(h3 u: ℂ) * Complex.exp (-Complex.I * (ω: ℂ) * u)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u in Ioi (0: ℝ),dom u := by
          refine setIntegral_mono_on ?_ hdom_int measurableSet_Ioi fun u hu => ?_
          · exact (hh3_int.norm.mono' (hh3_int.aestronglyMeasurable.mul
              (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable).norm
              (Eventually.of_forall fun u => by
                rw [norm_norm,norm_mul,Complex.norm_exp]
                have him: (-Complex.I * (ω: ℂ) * (u: ℂ)).re = 0 := by simp [Complex.mul_re]
                rw [him,exp_zero,mul_one]))
          · rw [norm_mul,Complex.norm_real,norm_eq_abs,Complex.norm_exp]
            have him: (-Complex.I * (ω: ℂ) * (u: ℂ)).re = 0 := by simp [Complex.mul_re]
            rw [him,exp_zero,mul_one]
            exact (hdom_ge u hu).2.2.2
  have hpow: (ω⁻¹)^3 ≤ ω ^ (-(s + 1)) := by
    rw [← rpow_natCast (ω⁻¹) 3,Real.inv_rpow (by linarith), ← rpow_neg (by linarith)]
    exact rpow_le_rpow_of_exponent_le hω (by norm_num; linarith)
  calc
    ‖(1 / (Complex.I * (ω: ℂ))) * ((1 / (Complex.I * (ω: ℂ))) *
        ((1 / (Complex.I * (ω: ℂ))) * ∫ u in Ioi (0: ℝ),
          (h3 u: ℂ) * Complex.exp (-Complex.I * (ω: ℂ) * u)))‖
        = (ω⁻¹)^3 * ‖∫ u in Ioi (0: ℝ), (h3 u: ℂ) * Complex.exp (-Complex.I * (ω: ℂ) * u)‖ := by
          simp only [norm_mul,hnorm_c]; ring
    _ ≤ (ω⁻¹)^3 * M_rem := mul_le_mul_of_nonneg_left hJ (by positivity)
    _ ≤ ω ^ (-(s + 1)) * M_rem := mul_le_mul_of_nonneg_right hpow hMrem_nn
    _ = M_rem * ω ^ (-(s + 1)) := mul_comm _ _
private lemma h_40 {f: ℝ → ℝ} {a b: ℝ} (hf: IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t: ℝ => (f t: ℂ)) volume a b :=
  ⟨Complex.ofRealCLM.integrable_comp hf.1,Complex.ofRealCLM.integrable_comp hf.2⟩
lemma h_41 {a: ℝ} (ha1: 1 / 2 < a) (ha2: a < 5 / 2) :
    ∃ C: ℝ,0 < C ∧ ∀ r: ℝ,1 ≤ r →
      |G a ((π * r)^2) - π ^ (-a) * r ^ (1 / 2 - a) *
        Real.cos (2 * π * r - π * a / 2 + π / 4)| ≤ C * r ^ (-1 / 2 - a) := by
  set s: ℝ := a - 1 / 2 with hs_def
  have hs0: 0 < s := by linarith
  have hs2: s < 2 := by linarith
  have hGs: 0 < Gamma s := Gamma_pos_of_pos hs0
  have hsq: 0 < √π := sqrt_pos.mpr pi_pos
  obtain ⟨M_int,hM_int_nn,hInt_bound⟩ := h_27 hs2
  obtain ⟨M_rem,hMrem_nn,hh0_int,hRem_bound⟩ := h_39 hs0 hs2
  let c₀ := h_32 s
  let c₁ := h_33 s
  let c₂ := h_34 s
  let C_raw: ℝ := 2 * M_int + 2 * (c₀ * Gamma s * (2 * s) + |c₁| * Gamma (s + 1) +
      |c₂| * Gamma (s + 2) + M_rem)
  let C_final: ℝ := (C_raw + 1) / (√π * Gamma s) * (2 * π) ^ (-(s + 1))
  have hC_raw_nn: 0 ≤ C_raw := by
    have hc0_nn: 0 ≤ c₀ := (rpow_pos_of_pos two_pos _).le
    have hGs1: 0 ≤ Gamma (s + 1) := (Gamma_pos_of_pos (by linarith)).le
    have hGs2: 0 ≤ Gamma (s + 2) := (Gamma_pos_of_pos (by linarith)).le
    dsimp [C_raw]; positivity
  refine ⟨C_final,by dsimp [C_final]; positivity,fun r hr => ?_⟩
  set ω: ℝ := 2 * π * r with hω_def
  have hω1: 1 ≤ ω := by nlinarith [pi_gt_three]
  have hωpos: 0 < ω := by linarith
  rw [h_13 ha1 r]
  have hint_full: IntervalIntegrable
      (fun t: ℝ => (((1 - t^2) ^ (s - 1): ℝ): ℂ) * Complex.exp (Complex.I * (ω: ℂ) * t)) volume (-1) 1 :=
    (h_40 (h_11 hs0)).mul_continuousOn
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  have hcos_re: ∫ t in (-1: ℝ)..1, (1 - t^2) ^ (a - 3 / 2) * Real.cos (2 * π * r * t) =
      (∫ t in (-1: ℝ)..1, (((1 - t^2) ^ (s - 1): ℝ): ℂ) * Complex.exp (Complex.I * (ω: ℂ) * t)).re := by
    rw [show a - 3 / 2 = s - 1 by dsimp [s]; ring, ← Complex.reCLM_apply,
      ← ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM hint_full]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Complex.reCLM_apply]
    rw [show Complex.I * (ω: ℂ) * (t: ℂ) = ((2 * π * r * t: ℝ): ℂ) * Complex.I by
      dsimp [ω]; push_cast; ring,Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.add_im,
      Complex.I_re,Complex.I_im]
    ring
  rw [hcos_re]
  have hint_chi: IntervalIntegrable
      (fun t: ℝ => ((h_22 t * (1 - t^2) ^ (s - 1): ℝ): ℂ) * Complex.exp (Complex.I * (ω: ℂ) * t))
      volume (-1) 1 :=
    (h_40
      ((h_11 hs0).continuousOn_mul h_23.continuous.continuousOn)).mul_continuousOn
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  have hint_bdry: IntervalIntegrable
      (fun t: ℝ => (((1 - h_22 t) * (1 - t^2) ^ (s - 1): ℝ): ℂ) * Complex.exp (Complex.I * (ω: ℂ) * t))
      volume (-1) 1 :=
    (h_40
      ((h_11 hs0).continuousOn_mul
        (continuous_const.sub h_23.continuous).continuousOn)).mul_continuousOn
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  have hsplit_int: ∫ t in (-1: ℝ)..1, (((1 - t^2) ^ (s - 1): ℝ): ℂ) * Complex.exp (Complex.I * (ω: ℂ) * t) =
      (∫ t in (-1: ℝ)..1, ((h_22 t * (1 - t^2) ^ (s - 1): ℝ): ℂ) * Complex.exp (Complex.I * (ω: ℂ) * t)) +
      (∫ t in (-1: ℝ)..1, (((1 - h_22 t) * (1 - t^2) ^ (s - 1): ℝ): ℂ) * Complex.exp (Complex.I * (ω: ℂ) * t)) := by
    rw [← intervalIntegral.integral_add hint_chi hint_bdry]
    refine intervalIntegral.integral_congr fun t _ => ?_; push_cast; ring
  have hbdry_re: (∫ t in (-1: ℝ)..1,
      (((1 - h_22 t) * (1 - t^2) ^ (s - 1): ℝ): ℂ) * Complex.exp (Complex.I * (ω: ℂ) * t)).re =
      2 * (Complex.exp (Complex.I * (ω: ℂ)) *
        ∫ u in Ioi (0: ℝ), ((u ^ (s - 1) * h_28 s u: ℝ): ℂ) * Complex.exp (-Complex.I * (ω: ℂ) * u)).re := by
    have hre1: (∫ t in (-1: ℝ)..1,
        (((1 - h_22 t) * (1 - t^2) ^ (s - 1): ℝ): ℂ) * Complex.exp (Complex.I * (ω: ℂ) * t)).re =
        ∫ t in (-1: ℝ)..1, (1 - h_22 t) * (1 - t^2) ^ (s - 1) * Real.cos (ω * t) := by
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM hint_bdry]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [Complex.reCLM_apply]
      rw [show Complex.I * (ω: ℂ) * (t: ℂ) = ((ω * t: ℝ): ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.add_im,
        Complex.I_re,Complex.I_im]
      ring
    rw [hre1]
    have hint_real: IntervalIntegrable
        (fun t: ℝ => (1 - h_22 t) * (1 - t^2) ^ (s - 1) * Real.cos (ω * t)) volume (-1) 1 :=
      ((h_11 hs0).continuousOn_mul
        (continuous_const.sub h_23.continuous).continuousOn).mul_continuousOn
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
    have heven: ∫ t in (-1: ℝ)..1, (1 - h_22 t) * (1 - t^2) ^ (s - 1) * Real.cos (ω * t) =
        2 * ∫ t in (0: ℝ)..1, (1 - h_22 t) * (1 - t^2) ^ (s - 1) * Real.cos (ω * t) := by
      have h0mem: (0: ℝ) ∈ uIcc (-1: ℝ) 1 := by rw [uIcc_of_le (by norm_num)]; norm_num
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint_real.mono_set (uIcc_subset_uIcc left_mem_uIcc h0mem))
        (hint_real.mono_set (uIcc_subset_uIcc h0mem right_mem_uIcc))]
      have hsym: ∫ t in (-1: ℝ)..0, (1 - h_22 t) * (1 - t^2) ^ (s - 1) * Real.cos (ω * t) =
          ∫ t in (0: ℝ)..1, (1 - h_22 t) * (1 - t^2) ^ (s - 1) * Real.cos (ω * t) := by
        have h := intervalIntegral.integral_comp_neg (a := (0: ℝ)) (b := 1)
          (fun t: ℝ => (1 - h_22 t) * (1 - t^2) ^ (s - 1) * Real.cos (ω * t))
        simp only [neg_zero,h_24,neg_sq,mul_neg,cos_neg] at h
        exact h.symm
      rw [hsym]; ring
    rw [heven]; congr 1
    have hsub: ∫ t in (0: ℝ)..1, (1 - h_22 t) * (1 - t^2) ^ (s - 1) * Real.cos (ω * t) =
        ∫ u in (0: ℝ)..1,u ^ (s - 1) * h_28 s u * Real.cos (ω * (1 - u)) := by
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun t: ℝ => (1 - h_22 t) * (1 - t^2) ^ (s - 1) * Real.cos (ω * t)) (a := (0: ℝ)) (b := 1) 1
      simp only [sub_self,sub_zero] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with u hu
      rw [uIoc_of_le zero_le_one] at hu
      by_cases hu1: u < 1
      · simp only [h_28,if_pos hu1]
        have hfac: 1 - (1 - u)^2 = u * (2 - u) := by ring
        rw [hfac,Real.mul_rpow hu.1.le (by linarith)]; ring
      · have hu_eq: u = 1 := le_antisymm hu.2 (not_lt.mp hu1)
        subst hu_eq
        simp [h_29 s (u := 1) (by norm_num),h_25 (t := 0) (by norm_num)]
    rw [hsub]
    have hψ_int0: IntegrableOn (fun u: ℝ => ((u ^ (s - 1) * h_28 s u: ℝ): ℂ) *
        Complex.exp (-Complex.I * (ω: ℂ) * u)) (Ioi 0) volume := by
      obtain ⟨Mψ,hMψ⟩ := (isCompact_Icc (a := (0: ℝ)) (b := 1)).exists_bound_of_continuousOn
        (h_31 s).continuous.continuousOn
      have hhi: IntegrableOn (fun u: ℝ => if u ≤ 1 then Mψ * u ^ (s - 1) else 0) (Ioi 0) volume := by
        have h1: IntegrableOn (fun u: ℝ => Mψ * u ^ (s - 1)) (Ioc 0 1) volume :=
          ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := s - 1) (by linarith)).1).const_mul Mψ
        have hind: IntegrableOn ((Ioc (0: ℝ) 1).indicator (fun u: ℝ => Mψ * u ^ (s - 1))) (Ioi 0) volume :=
          ((integrable_indicator_iff measurableSet_Ioc).mpr h1).integrableOn
        exact IntegrableOn.congr_fun hind (fun u hu => by
          by_cases hle: u ≤ 1
          · simp [Set.indicator,mem_Ioc,show 0 < u from hu,hle]
          · simp [Set.indicator,mem_Ioc,hle]) measurableSet_Ioi
      refine hhi.mono' ?_ ?_
      · exact ((Complex.continuous_ofReal.measurable.comp
          ((measurable_id.pow_const (s - 1)).mul (h_31 s).continuous.measurable)).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu0: 0 < u := hu
        rw [norm_mul,Complex.norm_real,norm_eq_abs,Complex.norm_exp]
        have him: (-Complex.I * (ω: ℂ) * (u: ℂ)).re = 0 := by simp [Complex.mul_re]
        rw [him,exp_zero,mul_one]
        by_cases hle: u ≤ 1
        · rw [if_pos hle,abs_mul,abs_of_pos (rpow_pos_of_pos hu0 _),mul_comm]
          exact mul_le_mul_of_nonneg_right (by simpa [norm_eq_abs] using hMψ u ⟨hu0.le,hle⟩)
            (rpow_pos_of_pos hu0 _).le
        · rw [if_neg hle,h_29 s (by linarith),mul_zero,abs_zero]
    rw [← integral_const_mul, ← Complex.reCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm _ (hψ_int0.const_mul _),
      intervalIntegral.integral_of_le zero_le_one]
    have hIoi_eq: ∫ u in Ioi (0: ℝ),Complex.reCLM
        (Complex.exp (Complex.I * (ω: ℂ)) * (((u ^ (s - 1) * h_28 s u: ℝ): ℂ) * Complex.exp (-Complex.I * (ω: ℂ) * u))) =
        ∫ u in Ioc (0: ℝ) 1,Complex.reCLM
        (Complex.exp (Complex.I * (ω: ℂ)) * (((u ^ (s - 1) * h_28 s u: ℝ): ℂ) * Complex.exp (-Complex.I * (ω: ℂ) * u))) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      by_cases h1: u ∈ Ioc (0: ℝ) 1
      · rw [Set.indicator_of_mem h1,Set.indicator_of_mem (Ioc_subset_Ioi_self h1)]
      · rw [Set.indicator_of_notMem h1]
        by_cases h2: u ∈ Ioi (0: ℝ)
        · rw [Set.indicator_of_mem h2]
          have hu1: 1 < u := not_le.mp fun h => h1 ⟨h2,h⟩
          simp [h_29 s (by linarith)]
        · rw [Set.indicator_of_notMem h2]
    rw [hIoi_eq]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
    simp only [Complex.reCLM_apply]
    have hexp: Complex.exp (Complex.I * (ω: ℂ)) * (((u ^ (s - 1) * h_28 s u: ℝ): ℂ) *
        Complex.exp (-Complex.I * (ω: ℂ) * u)) =
        ((u ^ (s - 1) * h_28 s u: ℝ): ℂ) * Complex.exp (((ω * (1 - u): ℝ): ℂ) * Complex.I) := by
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hexp,Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.add_im,
      Complex.I_re,Complex.I_im]
    ring
  have hL0 := h_15 (s := s) hs0 (z := 1 + Complex.I * (ω: ℂ)) (by simp)
  have hL1 := h_15 (s := s + 1) (by linarith) (z := 1 + Complex.I * (ω: ℂ)) (by simp)
  have hL2 := h_15 (s := s + 2) (by linarith) (z := 1 + Complex.I * (ω: ℂ)) (by simp)
  have hI_lap: ∀ (p: ℝ),0 < p →
      IntegrableOn (fun u: ℝ => ((u: ℝ): ℂ) ^ ((p: ℂ) - 1) * Complex.exp (-(1 + Complex.I * (ω: ℂ)) * u))
        (Ioi 0) volume := by
    intro p hp
    refine (h_14 hp zero_lt_one).mono' ?_ ?_
    · exact (((Complex.continuous_ofReal.measurable.pow_const _)).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hu,Complex.norm_exp]
      simp [Complex.mul_re]
  have hψ_decomp: ∫ u in Ioi (0: ℝ), ((u ^ (s - 1) * h_28 s u: ℝ): ℂ) * Complex.exp (-Complex.I * (ω: ℂ) * u) =
      (c₀: ℂ) * ((1 + Complex.I * (ω: ℂ)) ^ (-(s: ℂ)) * Complex.Gamma (s: ℂ)) +
      (c₁: ℂ) * ((1 + Complex.I * (ω: ℂ)) ^ (-((s + 1: ℝ): ℂ)) * Complex.Gamma ((s + 1: ℝ): ℂ)) +
      (c₂: ℂ) * ((1 + Complex.I * (ω: ℂ)) ^ (-((s + 2: ℝ): ℂ)) * Complex.Gamma ((s + 2: ℝ): ℂ)) +
      ∫ u in Ioi (0: ℝ), ((if 0 < u then u ^ (s - 1) * h_36 s u else 0: ℝ): ℂ) *
        Complex.exp (-Complex.I * (ω: ℂ) * u) := by
    rw [← hL0, ← hL1, ← hL2, ← integral_const_mul, ← integral_const_mul,
      ← integral_const_mul]
    have hI0 := (hI_lap s hs0).const_mul (c₀: ℂ)
    have hI1 := (hI_lap (s + 1) (by linarith)).const_mul (c₁: ℂ)
    have hI2 := (hI_lap (s + 2) (by linarith)).const_mul (c₂: ℂ)
    have hIh: IntegrableOn (fun u: ℝ => ((if 0 < u then u ^ (s - 1) * h_36 s u else 0: ℝ): ℂ) *
        Complex.exp (-Complex.I * (ω: ℂ) * u)) (Ioi 0) volume :=
      hh0_int.norm.mono' (hh0_int.aestronglyMeasurable.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
        (Eventually.of_forall fun u => by
          rw [norm_mul,Complex.norm_exp]
          have him: (-Complex.I * (ω: ℂ) * (u: ℂ)).re = 0 := by simp [Complex.mul_re]
          rw [him,exp_zero,mul_one])
    have hI01: IntegrableOn (fun u: ℝ =>
        (c₀: ℂ) * (((u: ℝ): ℂ) ^ ((s: ℂ) - 1) * Complex.exp (-(1 + Complex.I * (ω: ℂ)) * u)) +
        (c₁: ℂ) * (((u: ℝ): ℂ) ^ (((s + 1: ℝ): ℂ) - 1) * Complex.exp (-(1 + Complex.I * (ω: ℂ)) * u)))
        (Ioi 0) volume := hI0.add hI1
    have hI012: IntegrableOn (fun u: ℝ =>
        ((c₀: ℂ) * (((u: ℝ): ℂ) ^ ((s: ℂ) - 1) * Complex.exp (-(1 + Complex.I * (ω: ℂ)) * u)) +
        (c₁: ℂ) * (((u: ℝ): ℂ) ^ (((s + 1: ℝ): ℂ) - 1) * Complex.exp (-(1 + Complex.I * (ω: ℂ)) * u))) +
        (c₂: ℂ) * (((u: ℝ): ℂ) ^ (((s + 2: ℝ): ℂ) - 1) * Complex.exp (-(1 + Complex.I * (ω: ℂ)) * u)))
        (Ioi 0) volume := hI01.add hI2
    rw [← integral_add hI0 hI1, ← integral_add hI01 hI2,
      ← integral_add hI012 hIh]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0: 0 < u := hu
    have hexp_mul: Complex.exp (-(1 + Complex.I * (ω: ℂ)) * (u: ℂ)) =
        (Real.exp (-u): ℂ) * Complex.exp (-Complex.I * (ω: ℂ) * (u: ℂ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    have hc0: ((u: ℝ): ℂ) ^ ((s: ℂ) - 1) = ((u ^ (s - 1): ℝ): ℂ) := by
      rw [Complex.ofReal_cpow hu0.le]; push_cast; rfl
    have hc1: ((u: ℝ): ℂ) ^ (((s + 1: ℝ): ℂ) - 1) = ((u ^ (s - 1) * u: ℝ): ℂ) := by
      rw [show (((s + 1: ℝ): ℂ) - 1) = (s: ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hu0.le,show u ^ (s - 1) * u = u ^ s by rw [← rpow_add_one hu0.ne',sub_add_cancel]]
    have hc2: ((u: ℝ): ℂ) ^ (((s + 2: ℝ): ℂ) - 1) = ((u ^ (s - 1) * u^2: ℝ): ℂ) := by
      rw [show (((s + 2: ℝ): ℂ) - 1) = ((s + 1: ℝ): ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hu0.le,
        show u ^ (s - 1) * u^2 = u ^ (s + 1) by
          rw [← rpow_natCast u 2, ← rpow_add hu0]; congr 1; push_cast; ring]
    rw [hc0,hc1,hc2,hexp_mul]
    simp only [if_pos hu0,h_36,h_35,c₀,c₁,c₂]
    push_cast; ring
  let mainC: ℂ := ((c₀ * Gamma s * ω ^ (-s): ℝ): ℂ) *
      Complex.exp (Complex.I * ((ω - π * s / 2: ℝ): ℂ))
  have hmain_eq: (1 / (√π * Gamma s)) * (2 * mainC.re) =
      π ^ (-a) * r ^ (1 / 2 - a) * Real.cos (2 * π * r - π * a / 2 + π / 4) := by
    have hre: mainC.re = c₀ * Gamma s * ω ^ (-s) * Real.cos (ω - π * s / 2) := by
      dsimp [mainC]; rw [mul_comm Complex.I,Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.add_im,
        Complex.I_re,Complex.I_im]
      ring
    rw [hre,show ω - π * s / 2 = 2 * π * r - π * a / 2 + π / 4 by dsimp [ω,s]; ring]
    have hω_pow: ω ^ (-s) = (2: ℝ) ^ (-s) * π ^ (-s) * r ^ (-s) := by
      rw [hω_def,Real.mul_rpow (by positivity) (by linarith),Real.mul_rpow two_pos.le pi_pos.le]
    have h2_cancel: (2: ℝ) * c₀ * (2: ℝ) ^ (-s) = 1 := by
      dsimp [c₀,h_32]
      rw [mul_assoc, ← rpow_add two_pos,show (s - 1) + (-s) = -1 by ring,rpow_neg_one]; norm_num
    have hpi_cancel: (√π)⁻¹ * π ^ (-s) = π ^ (-a) := by
      rw [sqrt_eq_rpow, ← rpow_neg pi_pos.le, ← rpow_add pi_pos]
      congr 1; dsimp [s]; ring
    have hr_exp: r ^ (-s) = r ^ (1 / 2 - a) := by congr 1; dsimp [s]; ring
    rw [hω_pow,hr_exp,one_div,mul_inv]
    calc
      (√π)⁻¹ * (Gamma s)⁻¹ * (2 * (c₀ * Gamma s * ((2: ℝ) ^ (-s) * π ^ (-s) * r ^ (1 / 2 - a)) *
          Real.cos (2 * π * r - π * a / 2 + π / 4)))
          = ((2: ℝ) * c₀ * (2: ℝ) ^ (-s)) * ((√π)⁻¹ * π ^ (-s)) *
            ((Gamma s)⁻¹ * Gamma s) * r ^ (1 / 2 - a) *
            Real.cos (2 * π * r - π * a / 2 + π / 4) := by ring
      _ = 1 * π ^ (-a) * 1 * r ^ (1 / 2 - a) * Real.cos (2 * π * r - π * a / 2 + π / 4) := by
            rw [h2_cancel,hpi_cancel,inv_mul_cancel₀ hGs.ne']
      _ = π ^ (-a) * r ^ (1 / 2 - a) * Real.cos (2 * π * r - π * a / 2 + π / 4) := by ring
  have herr_bdry: ‖Complex.exp (Complex.I * (ω: ℂ)) *
      (∫ u in Ioi (0: ℝ), ((u ^ (s - 1) * h_28 s u: ℝ): ℂ) * Complex.exp (-Complex.I * (ω: ℂ) * u)) -
      mainC‖ ≤ (c₀ * Gamma s * (2 * s) + |c₁| * Gamma (s + 1) +
        |c₂| * Gamma (s + 2) + M_rem) * ω ^ (-(s + 1)) := by
    have hmain_fac: mainC = Complex.exp (Complex.I * (ω: ℂ)) *
        ((c₀: ℂ) * (((ω ^ (-s): ℝ): ℂ) * Complex.exp (-Complex.I * ((π * s / 2: ℝ): ℂ)) *
          Complex.Gamma (s: ℂ))) := by
      dsimp [mainC]; rw [Complex.Gamma_ofReal]
      have he: Complex.exp (Complex.I * ((ω - π * s / 2: ℝ): ℂ)) =
          Complex.exp (Complex.I * (ω: ℂ)) * Complex.exp (-Complex.I * ((π * s / 2: ℝ): ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [he]; push_cast; ring
    rw [hψ_decomp,hmain_fac, ← mul_sub,norm_mul]
    have hne1: ‖Complex.exp (Complex.I * (ω: ℂ))‖ = 1 := by rw [Complex.norm_exp]; simp
    rw [hne1,one_mul]
    set t0: ℂ := (c₀: ℂ) * Complex.Gamma (s: ℂ) *
      ((1 + Complex.I * (ω: ℂ)) ^ (-(s: ℂ)) -
        ((ω ^ (-s): ℝ): ℂ) * Complex.exp (-Complex.I * ((π * s / 2: ℝ): ℂ)))
    set t1: ℂ := (c₁: ℂ) * ((1 + Complex.I * (ω: ℂ)) ^ (-((s + 1: ℝ): ℂ)) * Complex.Gamma ((s + 1: ℝ): ℂ))
    set t2: ℂ := (c₂: ℂ) * ((1 + Complex.I * (ω: ℂ)) ^ (-((s + 2: ℝ): ℂ)) * Complex.Gamma ((s + 2: ℝ): ℂ))
    set t3: ℂ := ∫ u in Ioi (0: ℝ), ((if 0 < u then u ^ (s - 1) * h_36 s u else 0: ℝ): ℂ) *
      Complex.exp (-Complex.I * (ω: ℂ) * u)
    have hdiff_eq: ((c₀: ℂ) * ((1 + Complex.I * (ω: ℂ)) ^ (-(s: ℂ)) * Complex.Gamma (s: ℂ)) + t1 + t2 + t3) -
        (c₀: ℂ) * (((ω ^ (-s): ℝ): ℂ) * Complex.exp (-Complex.I * ((π * s / 2: ℝ): ℂ)) *
          Complex.Gamma (s: ℂ)) = t0 + t1 + t2 + t3 := by dsimp [t0]; ring
    rw [hdiff_eq]
    have hb0: ‖t0‖ ≤ c₀ * Gamma s * (2 * s) * ω ^ (-(s + 1)) := by
      dsimp [t0]
      rw [Complex.Gamma_ofReal,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
        norm_eq_abs,norm_eq_abs,abs_of_pos (show 0 < c₀ from rpow_pos_of_pos two_pos _),abs_of_pos hGs]
      calc c₀ * Gamma s * ‖(1 + Complex.I * (ω: ℂ)) ^ (-(s: ℂ)) -
            ((ω ^ (-s): ℝ): ℂ) * Complex.exp (-Complex.I * ((π * s / 2: ℝ): ℂ))‖
          ≤ c₀ * Gamma s * ((2 * s) * ω ^ (-(s + 1))) :=
            mul_le_mul_of_nonneg_left (h_16 hs0 hω1)
              (mul_nonneg (rpow_pos_of_pos two_pos _).le hGs.le)
        _ = c₀ * Gamma s * (2 * s) * ω ^ (-(s + 1)) := by ring
    have hb1: ‖t1‖ ≤ |c₁| * Gamma (s + 1) * ω ^ (-(s + 1)) := by
      dsimp [t1]
      rw [Complex.Gamma_ofReal,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
        norm_eq_abs,norm_eq_abs,abs_of_pos (Gamma_pos_of_pos (by linarith))]
      calc |c₁| * (‖(1 + Complex.I * (ω: ℂ)) ^ (-((s + 1: ℝ): ℂ))‖ * Gamma (s + 1))
          ≤ |c₁| * (ω ^ (-(s + 1)) * Gamma (s + 1)) := by gcongr; exact h_19 (by linarith) hω1
        _ = |c₁| * Gamma (s + 1) * ω ^ (-(s + 1)) := by ring
    have hb2: ‖t2‖ ≤ |c₂| * Gamma (s + 2) * ω ^ (-(s + 1)) := by
      dsimp [t2]
      rw [Complex.Gamma_ofReal,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
        norm_eq_abs,norm_eq_abs,abs_of_pos (Gamma_pos_of_pos (by linarith))]
      have hle_exp: ω ^ (-(s + 2)) ≤ ω ^ (-(s + 1)) := rpow_le_rpow_of_exponent_le hω1 (by linarith)
      calc |c₂| * (‖(1 + Complex.I * (ω: ℂ)) ^ (-((s + 2: ℝ): ℂ))‖ * Gamma (s + 2))
          ≤ |c₂| * (ω ^ (-(s + 1)) * Gamma (s + 2)) := by
            gcongr; exact (h_19 (by linarith) hω1).trans hle_exp
        _ = |c₂| * Gamma (s + 2) * ω ^ (-(s + 1)) := by ring
    have hb3: ‖t3‖ ≤ M_rem * ω ^ (-(s + 1)) := hRem_bound ω hω1
    calc ‖t0 + t1 + t2 + t3‖ ≤ ‖t0‖ + ‖t1‖ + ‖t2‖ + ‖t3‖ :=
          (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      _ ≤ (c₀ * Gamma s * (2 * s) + |c₁| * Gamma (s + 1) +
            |c₂| * Gamma (s + 2) + M_rem) * ω ^ (-(s + 1)) := by linarith
  rw [← hmain_eq,hsplit_int,Complex.add_re,hbdry_re, ← mul_sub,abs_mul,
    abs_of_pos (by positivity: 0 < 1 / (√π * Gamma s))]
  have hre_sub: |(∫ t in (-1: ℝ)..1, ((h_22 t * (1 - t^2) ^ (s - 1): ℝ): ℂ) *
        Complex.exp (Complex.I * (ω: ℂ) * t)).re +
      2 * (Complex.exp (Complex.I * (ω: ℂ)) *
        ∫ u in Ioi (0: ℝ), ((u ^ (s - 1) * h_28 s u: ℝ): ℂ) * Complex.exp (-Complex.I * (ω: ℂ) * u)).re -
      2 * mainC.re| ≤ C_raw * ω ^ (-(s + 1)) := by
    have h1: |(∫ t in (-1: ℝ)..1, ((h_22 t * (1 - t^2) ^ (s - 1): ℝ): ℂ) *
        Complex.exp (Complex.I * (ω: ℂ) * t)).re| ≤ (2 * M_int) * ω ^ (-(s + 1)) :=
      (Complex.abs_re_le_norm _).trans (hInt_bound ω hω1)
    set Iψ: ℂ := ∫ u in Ioi (0: ℝ), ((u ^ (s - 1) * h_28 s u: ℝ): ℂ) * Complex.exp (-Complex.I * (ω: ℂ) * u)
    have h2: |2 * (Complex.exp (Complex.I * (ω: ℂ)) * Iψ).re - 2 * mainC.re| ≤
        2 * ((c₀ * Gamma s * (2 * s) + |c₁| * Gamma (s + 1) +
          |c₂| * Gamma (s + 2) + M_rem) * ω ^ (-(s + 1))) := by
      rw [show 2 * (Complex.exp (Complex.I * (ω: ℂ)) * Iψ).re - 2 * mainC.re =
          2 * (Complex.exp (Complex.I * (ω: ℂ)) * Iψ - mainC).re by simp [Complex.sub_re]; ring,
        abs_mul,abs_of_pos two_pos]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans herr_bdry) two_pos.le
    calc
      |_ + _ - _| = |(∫ t in (-1: ℝ)..1, ((h_22 t * (1 - t^2) ^ (s - 1): ℝ): ℂ) *
            Complex.exp (Complex.I * (ω: ℂ) * t)).re +
          (2 * (Complex.exp (Complex.I * (ω: ℂ)) *
            ∫ u in Ioi (0: ℝ), ((u ^ (s - 1) * h_28 s u: ℝ): ℂ) * Complex.exp (-Complex.I * (ω: ℂ) * u)).re -
          2 * mainC.re)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ (2 * M_int) * ω ^ (-(s + 1)) +
          2 * ((c₀ * Gamma s * (2 * s) + |c₁| * Gamma (s + 1) +
            |c₂| * Gamma (s + 2) + M_rem) * ω ^ (-(s + 1))) := add_le_add h1 h2
      _ = C_raw * ω ^ (-(s + 1)) := by dsimp [C_raw]; ring
  have hω_pow: ω ^ (-(s + 1)) = (2 * π) ^ (-(s + 1)) * r ^ (-1 / 2 - a) := by
    rw [hω_def,Real.mul_rpow (by positivity) (by linarith)]
    congr 2; dsimp [s]; ring
  calc
    1 / (√π * Gamma s) * |_ + _ - _|
        ≤ 1 / (√π * Gamma s) * (C_raw * ω ^ (-(s + 1))) :=
          mul_le_mul_of_nonneg_left hre_sub (by positivity)
    _ ≤ 1 / (√π * Gamma s) * ((C_raw + 1) * ω ^ (-(s + 1))) := by gcongr; linarith
    _ = C_final * r ^ (-1 / 2 - a) := by rw [hω_pow]; dsimp [C_final]; ring
def h_42 (a: ℝ): Prop :=
  ∃ C: ℝ,0 < C ∧ ∀ r: ℝ,1 ≤ r →
    |G a ((π * r)^2) - π ^ (-a) * r ^ (1 / 2 - a) *
      Real.cos (2 * π * r - π * a / 2 + π / 4)| ≤ C * r ^ (-1 / 2 - a)
lemma h_43: h_42 (1 / 2) := by
  refine ⟨1,zero_lt_one,fun r hr => ?_⟩
  rw [h_9 r]
  have hpi: π ^ (-(1 / 2: ℝ)) = (√π)⁻¹ := by
    rw [sqrt_eq_rpow,rpow_neg pi_pos.le]
  have hangle: 2 * π * r - π * (1 / 2) / 2 + π / 4 = 2 * π * r := by ring
  rw [hpi,hangle,show (1 / 2: ℝ) - 1 / 2 = 0 by ring,rpow_zero,mul_one,
    div_eq_inv_mul,sub_self,abs_zero]
  positivity
lemma h_44 {a: ℝ} (ha1: 1 / 2 ≤ a) (ha2: a < 5 / 2): h_42 a := by
  rcases eq_or_lt_of_le ha1 with rfl | hlt
  · exact h_43
  · exact h_41 hlt ha2
lemma h_45 {a: ℝ} (h1: h_42 (a + 1)) (h2: h_42 (a + 2)): h_42 a := by
  obtain ⟨C1,hC1,hb1⟩ := h1
  obtain ⟨C2,hC2,hb2⟩ := h2
  refine ⟨|a| * (π ^ (-(a + 1)) + C1) + π^2 * C2 + 1,by positivity,fun r hr => ?_⟩
  have hrpos: 0 < r := by linarith
  rw [h_8 a ((π * r)^2)]
  have hcos_shift: Real.cos (2 * π * r - π * (a + 2) / 2 + π / 4) =
      -Real.cos (2 * π * r - π * a / 2 + π / 4) := by
    rw [show 2 * π * r - π * (a + 2) / 2 + π / 4 = (2 * π * r - π * a / 2 + π / 4) - π by ring,
      cos_sub_pi]
  have hlead2: -((π * r)^2) * (π ^ (-(a + 2)) * r ^ (1 / 2 - (a + 2)) *
      Real.cos (2 * π * r - π * (a + 2) / 2 + π / 4)) =
      π ^ (-a) * r ^ (1 / 2 - a) * Real.cos (2 * π * r - π * a / 2 + π / 4) := by
    rw [hcos_shift,mul_pow]
    have hpi: π^2 * π ^ (-(a + 2)) = π ^ (-a) := by
      rw [← rpow_natCast π 2, ← rpow_add pi_pos]; congr 1; push_cast; ring
    have hrr: r^2 * r ^ (1 / 2 - (a + 2)) = r ^ (1 / 2 - a) := by
      rw [← rpow_natCast r 2, ← rpow_add hrpos]; congr 1; push_cast; ring
    calc
      -(π^2 * r^2) * (π ^ (-(a + 2)) * r ^ (1 / 2 - (a + 2)) *
          -Real.cos (2 * π * r - π * a / 2 + π / 4))
          = (π^2 * π ^ (-(a + 2))) * (r^2 * r ^ (1 / 2 - (a + 2))) *
            Real.cos (2 * π * r - π * a / 2 + π / 4) := by ring
      _ = π ^ (-a) * r ^ (1 / 2 - a) * Real.cos (2 * π * r - π * a / 2 + π / 4) := by rw [hpi,hrr]
  have hG1_le: |G (a + 1) ((π * r)^2)| ≤ (π ^ (-(a + 1)) + C1) * r ^ (-1 / 2 - a) := by
    have htri := abs_sub_abs_le_abs_sub (G (a + 1) ((π * r)^2))
      (π ^ (-(a + 1)) * r ^ (1 / 2 - (a + 1)) * Real.cos (2 * π * r - π * (a + 1) / 2 + π / 4))
    have hbd := hb1 r hr
    have hpow_le: r ^ (-1 / 2 - (a + 1)) ≤ r ^ (-1 / 2 - a) :=
      rpow_le_rpow_of_exponent_le hr (by linarith)
    have hcos_le: |Real.cos (2 * π * r - π * (a + 1) / 2 + π / 4)| ≤ 1 := Real.abs_cos_le_one _
    have hm1: |π ^ (-(a + 1)) * r ^ (1 / 2 - (a + 1)) * Real.cos (2 * π * r - π * (a + 1) / 2 + π / 4)| ≤
        π ^ (-(a + 1)) * r ^ (-1 / 2 - a) := by
      rw [abs_mul,abs_mul,abs_of_pos (rpow_pos_of_pos pi_pos _),
        abs_of_pos (rpow_pos_of_pos hrpos _),show (1 / 2: ℝ) - (a + 1) = -1 / 2 - a by ring]
      exact mul_le_of_le_one_right (by positivity) hcos_le
    nlinarith [htri,hbd,hpow_le,hm1]
  have herr2: |((π * r)^2) * (G (a + 2) ((π * r)^2) -
      π ^ (-(a + 2)) * r ^ (1 / 2 - (a + 2)) * Real.cos (2 * π * r - π * (a + 2) / 2 + π / 4))| ≤
      π^2 * C2 * r ^ (-1 / 2 - a) := by
    rw [abs_mul,abs_of_pos (sq_pos_of_pos (mul_pos pi_pos hrpos))]
    have hrr: r^2 * r ^ (-1 / 2 - (a + 2)) = r ^ (-1 / 2 - a) := by
      rw [← rpow_natCast r 2, ← rpow_add hrpos]; congr 1; push_cast; ring
    calc (π * r)^2 * |G (a + 2) ((π * r)^2) - _|
        ≤ (π * r)^2 * (C2 * r ^ (-1 / 2 - (a + 2))) :=
          mul_le_mul_of_nonneg_left (hb2 r hr) (sq_nonneg _)
      _ = π^2 * C2 * (r^2 * r ^ (-1 / 2 - (a + 2))) := by rw [mul_pow]; ring
      _ = π^2 * C2 * r ^ (-1 / 2 - a) := by rw [hrr]
  calc
    |a * G (a + 1) ((π * r)^2) - (π * r)^2 * G (a + 2) ((π * r)^2) -
        π ^ (-a) * r ^ (1 / 2 - a) * Real.cos (2 * π * r - π * a / 2 + π / 4)|
        = |a * G (a + 1) ((π * r)^2) - (π * r)^2 * (G (a + 2) ((π * r)^2) -
            π ^ (-(a + 2)) * r ^ (1 / 2 - (a + 2)) *
              Real.cos (2 * π * r - π * (a + 2) / 2 + π / 4))| := by
          congr 1; linear_combination hlead2
    _ ≤ |a * G (a + 1) ((π * r)^2)| + |(π * r)^2 * (G (a + 2) ((π * r)^2) -
            π ^ (-(a + 2)) * r ^ (1 / 2 - (a + 2)) *
              Real.cos (2 * π * r - π * (a + 2) / 2 + π / 4))| := abs_sub _ _
    _ ≤ |a| * ((π ^ (-(a + 1)) + C1) * r ^ (-1 / 2 - a)) + π^2 * C2 * r ^ (-1 / 2 - a) := by
          rw [abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_left hG1_le (abs_nonneg a)) herr2
    _ ≤ (|a| * (π ^ (-(a + 1)) + C1) + π^2 * C2 + 1) * r ^ (-1 / 2 - a) := by
          nlinarith [rpow_pos_of_pos hrpos (-1 / 2 - a)]
lemma h_46 {a: ℝ} (h0: h_42 a) (h1: h_42 (a + 1)): h_42 (a + 2) := by
  obtain ⟨C0,hC0,hb0⟩ := h0
  obtain ⟨C1,hC1,hb1⟩ := h1
  refine ⟨(|a| * (π ^ (-(a + 1)) + C1) + C0) / π^2 + 1,by positivity,fun r hr => ?_⟩
  have hrpos: 0 < r := by linarith
  have hpr: (π * r)^2 ≠ 0 := (sq_pos_of_pos (mul_pos pi_pos hrpos)).ne'
  have hrec := h_8 a ((π * r)^2)
  have hG2: G (a + 2) ((π * r)^2) = (a * G (a + 1) ((π * r)^2) - G a ((π * r)^2)) / (π * r)^2 := by
    rw [eq_div_iff hpr]; linarith
  rw [hG2]
  have hcos_shift: Real.cos (2 * π * r - π * (a + 2) / 2 + π / 4) =
      -Real.cos (2 * π * r - π * a / 2 + π / 4) := by
    rw [show 2 * π * r - π * (a + 2) / 2 + π / 4 = (2 * π * r - π * a / 2 + π / 4) - π by ring,
      cos_sub_pi]
  have hlead: -(π ^ (-a) * r ^ (1 / 2 - a) * Real.cos (2 * π * r - π * a / 2 + π / 4)) / (π * r)^2 =
      π ^ (-(a + 2)) * r ^ (1 / 2 - (a + 2)) * Real.cos (2 * π * r - π * (a + 2) / 2 + π / 4) := by
    rw [hcos_shift,mul_pow]
    have hpi: π ^ (-a) / π^2 = π ^ (-(a + 2)) := by
      rw [← rpow_natCast π 2, ← rpow_sub pi_pos]; congr 1; push_cast; ring
    have hrr: r ^ (1 / 2 - a) / r^2 = r ^ (1 / 2 - (a + 2)) := by
      rw [← rpow_natCast r 2, ← rpow_sub hrpos]; congr 1; push_cast; ring
    calc
      -(π ^ (-a) * r ^ (1 / 2 - a) * Real.cos (2 * π * r - π * a / 2 + π / 4)) / (π^2 * r^2)
          = (π ^ (-a) / π^2) * (r ^ (1 / 2 - a) / r^2) * (-Real.cos (2 * π * r - π * a / 2 + π / 4)) := by ring
      _ = _ := by rw [hpi,hrr]
  have hG1_le: |G (a + 1) ((π * r)^2)| ≤ (π ^ (-(a + 1)) + C1) * r ^ (-1 / 2 - a) := by
    have htri := abs_sub_abs_le_abs_sub (G (a + 1) ((π * r)^2))
      (π ^ (-(a + 1)) * r ^ (1 / 2 - (a + 1)) * Real.cos (2 * π * r - π * (a + 1) / 2 + π / 4))
    have hbd := hb1 r hr
    have hpow_le: r ^ (-1 / 2 - (a + 1)) ≤ r ^ (-1 / 2 - a) :=
      rpow_le_rpow_of_exponent_le hr (by linarith)
    have hm1: |π ^ (-(a + 1)) * r ^ (1 / 2 - (a + 1)) * Real.cos (2 * π * r - π * (a + 1) / 2 + π / 4)| ≤
        π ^ (-(a + 1)) * r ^ (-1 / 2 - a) := by
      rw [abs_mul,abs_mul,abs_of_pos (rpow_pos_of_pos pi_pos _),
        abs_of_pos (rpow_pos_of_pos hrpos _),show (1 / 2: ℝ) - (a + 1) = -1 / 2 - a by ring]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    nlinarith [htri,hbd,hpow_le,hm1]
  have hrr_div: r ^ (-1 / 2 - a) / r^2 = r ^ (-1 / 2 - (a + 2)) := by
    rw [← rpow_natCast r 2, ← rpow_sub hrpos]; congr 1; push_cast; ring
  calc
    |(a * G (a + 1) ((π * r)^2) - G a ((π * r)^2)) / (π * r)^2 -
        π ^ (-(a + 2)) * r ^ (1 / 2 - (a + 2)) * Real.cos (2 * π * r - π * (a + 2) / 2 + π / 4)|
        = |(a * G (a + 1) ((π * r)^2) - (G a ((π * r)^2) -
            π ^ (-a) * r ^ (1 / 2 - a) * Real.cos (2 * π * r - π * a / 2 + π / 4))) / (π * r)^2| := by
          congr 1; rw [← hlead]; ring
    _ = |a * G (a + 1) ((π * r)^2) - (G a ((π * r)^2) -
            π ^ (-a) * r ^ (1 / 2 - a) * Real.cos (2 * π * r - π * a / 2 + π / 4))| / (π * r)^2 := by
          rw [abs_div,abs_of_pos (sq_pos_of_pos (mul_pos pi_pos hrpos))]
    _ ≤ (|a * G (a + 1) ((π * r)^2)| + |G a ((π * r)^2) -
            π ^ (-a) * r ^ (1 / 2 - a) * Real.cos (2 * π * r - π * a / 2 + π / 4)|) / (π * r)^2 :=
          div_le_div_of_nonneg_right (abs_sub _ _) (sq_nonneg _)
    _ ≤ (|a| * ((π ^ (-(a + 1)) + C1) * r ^ (-1 / 2 - a)) + C0 * r ^ (-1 / 2 - a)) / (π * r)^2 := by
          rw [abs_mul]
          exact div_le_div_of_nonneg_right
            (add_le_add (mul_le_mul_of_nonneg_left hG1_le (abs_nonneg a)) (hb0 r hr)) (sq_nonneg _)
    _ = ((|a| * (π ^ (-(a + 1)) + C1) + C0) / π^2) * (r ^ (-1 / 2 - a) / r^2) := by rw [mul_pow]; ring
    _ ≤ ((|a| * (π ^ (-(a + 1)) + C1) + C0) / π^2 + 1) * r ^ (-1 / 2 - (a + 2)) := by
          rw [hrr_div]; nlinarith [rpow_pos_of_pos hrpos (-1 / 2 - (a + 2))]
theorem h_47 (a: ℝ): h_42 a := by
  by_cases ha: 1 / 2 ≤ a
  · have h_ind: ∀ k: ℕ, ∀ b: ℝ,1 / 2 ≤ b → b < 3 / 2 → h_42 (b + k) ∧ h_42 (b + k + 1) := by
      intro k
      induction k with
      | zero =>
        intro b hb1 hb2
        exact ⟨by simpa using h_44 hb1 (by linarith),
          by simpa using h_44 (by linarith) (by linarith)⟩
      | succ k ih =>
        intro b hb1 hb2
        obtain ⟨h0,h1⟩ := ih b hb1 hb2
        have h2 := h_46 h0 h1
        exact ⟨by convert h1 using 1; push_cast; ring,by convert h2 using 1; push_cast; ring⟩
    let k: ℕ := Nat.floor (a - 1 / 2)
    have hk1: (k: ℝ) ≤ a - 1 / 2 := Nat.floor_le (by linarith)
    have hk2: a - 1 / 2 < (k: ℝ) + 1 := Nat.lt_floor_add_one (a - 1 / 2)
    let b: ℝ := a - (k: ℝ)
    have hb1: 1 / 2 ≤ b := by dsimp [b]; linarith
    have hb2: b < 3 / 2 := by dsimp [b]; linarith
    have hres := (h_ind k b hb1 hb2).1
    rwa [show b + (k: ℝ) = a by dsimp [b]; ring] at hres
  · push Not at ha
    have h_ind: ∀ k: ℕ, ∀ b: ℝ,1 / 2 ≤ b → b < 3 / 2 → h_42 (b - k) ∧ h_42 (b - k + 1) := by
      intro k
      induction k with
      | zero =>
        intro b hb1 hb2
        exact ⟨by simpa using h_44 hb1 (by linarith),
          by simpa using h_44 (by linarith) (by linarith)⟩
      | succ k ih =>
        intro b hb1 hb2
        obtain ⟨h1,h2⟩ := ih b hb1 hb2
        have h0 := h_45 (a := b - (k + 1: ℕ))
          (by convert h1 using 1; push_cast; ring) (by convert h2 using 1; push_cast; ring)
        exact ⟨h0,by convert h1 using 1; push_cast; ring⟩
    let k: ℕ := Nat.ceil (1 / 2 - a)
    have hk1: 1 / 2 - a ≤ (k: ℝ) := Nat.le_ceil _
    have hk2: (k: ℝ) < (1 / 2 - a) + 1 := Nat.ceil_lt_add_one (by linarith)
    let b: ℝ := a + (k: ℝ)
    have hb1: 1 / 2 ≤ b := by dsimp [b]; linarith
    have hb2: b < 3 / 2 := by dsimp [b]; linarith
    have hres := (h_ind k b hb1 hb2).1
    rwa [show b - (k: ℝ) = a by dsimp [b]; ring] at hres
theorem h_48 (a: ℝ) :
    ∃ C: ℝ,0 < C ∧ ∀ r: ℝ,0 ≤ r →
      |G a ((π * r)^2)| ≤ C * (1 + r) ^ (max (0: ℝ) (1 / 2 - a)) := by
  obtain ⟨C1,hC1,hb1⟩ := h_47 a
  obtain ⟨M0,hM0⟩ := (isCompact_Icc (a := (0: ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((h_7 a).comp ((continuous_const.mul continuous_id).pow 2)).continuousOn
  have hM0_nn: 0 ≤ M0 := le_trans (norm_nonneg _) (hM0 0 ⟨le_rfl,zero_le_one⟩)
  let C: ℝ := max M0 (π ^ (-a) + C1) + 1
  refine ⟨C,by dsimp [C]; positivity,fun r hr => ?_⟩
  have h1r: 1 ≤ 1 + r := by linarith
  have hexp_nn: 0 ≤ max (0: ℝ) (1 / 2 - a) := le_max_left _ _
  have hpow1: 1 ≤ (1 + r) ^ (max (0: ℝ) (1 / 2 - a)) := Real.one_le_rpow h1r hexp_nn
  by_cases hr1: r ≤ 1
  · have hm: |G a ((π * r)^2)| ≤ M0 := by simpa [norm_eq_abs] using hM0 r ⟨hr,hr1⟩
    calc |G a ((π * r)^2)| ≤ M0 := hm
      _ ≤ C * 1 := by dsimp [C]; linarith [le_max_left M0 (π ^ (-a) + C1)]
      _ ≤ C * (1 + r) ^ (max (0: ℝ) (1 / 2 - a)) := mul_le_mul_of_nonneg_left hpow1 (by dsimp [C]; positivity)
  · push Not at hr1
    have hrpos: 0 < r := by linarith
    have hbd := hb1 r hr1.le
    have htri := abs_sub_abs_le_abs_sub (G a ((π * r)^2))
      (π ^ (-a) * r ^ (1 / 2 - a) * Real.cos (2 * π * r - π * a / 2 + π / 4))
    have hlead: |π ^ (-a) * r ^ (1 / 2 - a) * Real.cos (2 * π * r - π * a / 2 + π / 4)| ≤
        π ^ (-a) * r ^ (1 / 2 - a) := by
      rw [abs_mul,abs_mul,abs_of_pos (rpow_pos_of_pos pi_pos _),
        abs_of_pos (rpow_pos_of_pos hrpos _)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    have hpow_err: r ^ (-1 / 2 - a) ≤ r ^ (1 / 2 - a) :=
      rpow_le_rpow_of_exponent_le hr1.le (by linarith)
    have hpow_max: r ^ (1 / 2 - a) ≤ (1 + r) ^ (max (0: ℝ) (1 / 2 - a)) := by
      calc r ^ (1 / 2 - a) ≤ r ^ (max (0: ℝ) (1 / 2 - a)) :=
            rpow_le_rpow_of_exponent_le hr1.le (le_max_right _ _)
        _ ≤ (1 + r) ^ (max (0: ℝ) (1 / 2 - a)) :=
            rpow_le_rpow hr (by linarith) hexp_nn
    calc |G a ((π * r)^2)|
        ≤ (π ^ (-a) + C1) * r ^ (1 / 2 - a) := by nlinarith [htri,hbd,hlead,hpow_err]
      _ ≤ (π ^ (-a) + C1) * (1 + r) ^ (max (0: ℝ) (1 / 2 - a)) :=
          mul_le_mul_of_nonneg_left hpow_max (by positivity)
      _ ≤ C * (1 + r) ^ (max (0: ℝ) (1 / 2 - a)) := by
          gcongr; dsimp [C]; linarith [le_max_right M0 (π ^ (-a) + C1)]
open scoped ContDiff
abbrev Space (n: ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable def h_49 (n: ℕ) (α r: ℝ): ℝ :=
  Gamma (α + (n: ℝ) / 2) * G (α + (n: ℝ) / 2) ((π * r)^2)
noncomputable def h_50 {n: ℕ} (α t: ℝ) (f: SchwartzMap (Space n) ℂ): Space n → ℂ :=
  𝓕⁻ (fun ξ: Space n => (h_49 n α (t * ‖ξ‖): ℂ) * (𝓕 (f: Space n → ℂ)) ξ)
noncomputable def h_51 {n: ℕ} (α: ℝ) (f: SchwartzMap (Space n) ℂ) (x: Space n): ℝ≥0∞ :=
  ⨆ t: {t: ℝ // 0 < t},ofReal ‖h_50 α t.val f x‖
def h_52 (n: ℕ) (α p: ℝ): Prop :=
  ∃ C: ℝ≥0, ∀ f: SchwartzMap (Space n) ℂ,
    (∫⁻ x, (h_51 α f x) ^ p) ≤ (C: ℝ≥0∞) * ∫⁻ x, (ofReal ‖f x‖) ^ p
lemma h_53 {n: ℕ} (u v: Space n) (hu: ‖u‖ = 1) (hv: ‖v‖ = 1) :
    ∃ U: Space n ≃ₗᵢ[ℝ] Space n,U u = v := by
  by_cases huv: u = v
  · exact ⟨LinearIsometryEquiv.refl ℝ (Space n),huv⟩
  · let w: Space n := u - v
    have hw: w ≠ 0 := sub_ne_zero.mpr huv
    have hwn: ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    let f: Space n →ₗ[ℝ] Space n :=
      LinearMap.id - ((2 / ‖w‖ ^ 2: ℝ) • (innerSL ℝ w).toLinearMap).smulRight w
    have hf_apply: ∀ x: Space n,f x = x - ((2 * inner ℝ w x) / ‖w‖ ^ 2) • w := by
      intro x
      simp only [f,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.smulRight_apply,
        LinearMap.smul_apply,ContinuousLinearMap.coe_coe,innerSL_apply_apply,smul_eq_mul]
      congr 1; ring
    have hf_norm: ∀ x: Space n, ‖f x‖ = ‖x‖ := by
      intro x
      rw [hf_apply]
      have hsq: ‖x - ((2 * inner ℝ w x) / ‖w‖ ^ 2) • w‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sub_sq_real,norm_smul,norm_eq_abs,inner_smul_right,
          mul_pow,sq_abs,real_inner_comm x w]
        field_simp [hwn]
        ring
      nlinarith [norm_nonneg (x - ((2 * inner ℝ w x) / ‖w‖ ^ 2) • w),norm_nonneg x]
    have hf_invol: ∀ x: Space n,f (f x) = x := by
      intro x
      rw [hf_apply,hf_apply,inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq]
      have hcoef: 2 * (inner ℝ w x - 2 * inner ℝ w x / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
          -(2 * inner ℝ w x / ‖w‖ ^ 2) := by
        field_simp [hwn]; ring
      rw [hcoef,neg_smul,sub_neg_eq_add,sub_add_cancel]
    let e: Space n ≃ₗ[ℝ] Space n :=
      LinearEquiv.ofLinearMap f f (LinearMap.ext hf_invol) (LinearMap.ext hf_invol)
    refine ⟨LinearIsometryEquiv.mk e hf_norm, ?_⟩
    change f u = v
    rw [hf_apply]
    have hin: 2 * inner ℝ w u = ‖w‖ ^ 2 := by
      dsimp [w]
      rw [norm_sub_sq_real,hu,hv,inner_sub_left,real_inner_self_eq_norm_sq,hu,
        real_inner_comm v u]
      ring
    rw [hin,div_self hwn,one_smul]
    simp [w]
lemma h_54: (volume: Measure (Fin 0 → ℝ)) Set.univ = 1 := by
  rw [volume_pi,Measure.pi_univ]; simp
lemma h_55 {n: ℕ} (g: Fin n → ℝ → ℂ) :
    ∫ x: Fin n → ℝ, (∏ i: Fin n,g i (x i)) = ∏ i: Fin n, ∫ u: ℝ,g i u := by
  induction n with
  | zero =>
    simp [Measure.real_def,h_54]
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _: Fin (m + 1) => ℝ) (0: Fin (m + 1))
    have hmp := (volume_preserving_piFinSuccAbove (fun _: Fin (m + 1) => ℝ) (0: Fin (m + 1))).symm
    rw [← hmp.integral_comp e.symm.measurableEmbedding (fun x: Fin (m + 1) → ℝ => ∏ i: Fin (m + 1),g i (x i))]
    have hcongr: (fun p: ℝ × (Fin m → ℝ) => ∏ i: Fin (m + 1),g i (e.symm p i)) =
        fun p: ℝ × (Fin m → ℝ) => g 0 p.1 * ∏ j: Fin m,g j.succ (p.2 j) := by
      ext ⟨u,y⟩
      rw [Fin.prod_univ_succ]
      simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply]
    rw [hcongr,Measure.volume_eq_prod,
      integral_prod_mul (f := fun u: ℝ => g 0 u) (g := fun y: Fin m → ℝ => ∏ j: Fin m,g j.succ (y j)),
      ih (fun j => g j.succ),Fin.prod_univ_succ]
lemma h_56 {n: ℕ} (g: Fin n → ℝ → ℂ) :
    ∫ x: Space n, (∏ i: Fin n,g i (x i)) = ∏ i: Fin n, ∫ u: ℝ,g i u := by
  have hmp := PiLp.volume_preserving_toLp (Fin n)
  rw [← hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
    (fun x: Space n => ∏ i: Fin n,g i (x i))]
  exact h_55 g
lemma h_57 {n: ℕ} (g: Fin n → ℝ → ℝ≥0∞) (hg: ∀ i,Measurable (g i)) :
    ∫⁻ x: Fin n → ℝ, (∏ i: Fin n,g i (x i)) = ∏ i: Fin n, ∫⁻ u: ℝ,g i u := by
  induction n with
  | zero => simp [h_54]
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _: Fin (m + 1) => ℝ) (0: Fin (m + 1))
    have hmp := (volume_preserving_piFinSuccAbove (fun _: Fin (m + 1) => ℝ) (0: Fin (m + 1))).symm
    rw [← hmp.lintegral_comp_emb e.symm.measurableEmbedding (fun x: Fin (m + 1) → ℝ => ∏ i: Fin (m + 1),g i (x i))]
    have hcongr: (fun p: ℝ × (Fin m → ℝ) => ∏ i: Fin (m + 1),g i (e.symm p i)) =
        fun p: ℝ × (Fin m → ℝ) => g 0 p.1 * ∏ j: Fin m,g j.succ (p.2 j) := by
      ext ⟨u,y⟩
      rw [Fin.prod_univ_succ]
      simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply]
    rw [hcongr,Measure.volume_eq_prod,lintegral_prod]
    · have hm: Measurable (fun y: Fin m → ℝ => ∏ j: Fin m,g j.succ (y j)) :=
        Finset.measurable_prod _ fun (j: Fin m) _ => (hg j.succ).comp (measurable_pi_apply j)
      have hinner: ∀ a: ℝ, ∫⁻ b: Fin m → ℝ,g 0 a * ∏ j: Fin m,g j.succ (b j) =
          g 0 a * ∫⁻ b: Fin m → ℝ, ∏ j: Fin m,g j.succ (b j) :=
        fun a => lintegral_const_mul (g 0 a) hm
      simp_rw [hinner]
      rw [lintegral_mul_const _ (hg 0),ih (fun j => g j.succ) (fun j => hg j.succ),Fin.prod_univ_succ]
    · exact ((hg 0).comp measurable_fst).mul
        ((Finset.measurable_prod _ fun (j: Fin m) _ => (hg j.succ).comp (measurable_pi_apply j)).comp measurable_snd) |>.aemeasurable
lemma h_58 {n: ℕ} (g: Fin n → ℝ → ℝ≥0∞) (hg: ∀ i,Measurable (g i)) :
    ∫⁻ x: Space n, (∏ i: Fin n,g i (x i)) = ∏ i: Fin n, ∫⁻ u: ℝ,g i u := by
  have hmp := PiLp.volume_preserving_toLp (Fin n)
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
    (fun x: Space n => ∏ i: Fin n,g i (x i))]
  exact h_57 g hg
lemma h_59 {n: ℕ} (a b: Fin n → ℝ) :
    MeasurableSet {x: Space n | ∀ i: Fin n,x i ∈ Icc (a i) (b i)} := by
  rw [show {x: Space n | ∀ i: Fin n,x i ∈ Icc (a i) (b i)} =
      ⋂ i: Fin n, {x: Space n | x i ∈ Icc (a i) (b i)} by ext; simp]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Icc.preimage (EuclideanSpace.proj i).continuous.measurable
lemma h_60 {n: ℕ} (a b: Fin n → ℝ) (hab: ∀ i,a i ≤ b i) :
    volume {x: Space n | ∀ i: Fin n,x i ∈ Icc (a i) (b i)} =
      ofReal (∏ i: Fin n, (b i - a i)) := by
  let S: Set (Space n) := {x | ∀ i: Fin n,x i ∈ Icc (a i) (b i)}
  have hS: MeasurableSet S := h_59 a b
  have hchi: (fun x: Space n => S.indicator (1: Space n → ℝ≥0∞) x) =
      fun x => ∏ i: Fin n, (Icc (a i) (b i)).indicator (1: ℝ → ℝ≥0∞) (x i) := by
    ext x
    by_cases hx: x ∈ S
    · rw [Set.indicator_of_mem hx]; symm
      exact Finset.prod_eq_one fun i _ => Set.indicator_of_mem (hx i) (1: ℝ → ℝ≥0∞)
    · rw [Set.indicator_of_notMem hx]; symm
      simp only [S,Set.mem_ofPred_eq,not_forall] at hx
      obtain ⟨i,hi⟩ := hx
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi (1: ℝ → ℝ≥0∞))
  rw [← lintegral_indicator_one hS,hchi,
    h_58 (fun i => (Icc (a i) (b i)).indicator (1: ℝ → ℝ≥0∞))
      (fun i => measurable_const.indicator measurableSet_Icc)]
  simp only [lintegral_indicator_one measurableSet_Icc,Real.volume_Icc]
  rw [ofReal_prod_of_nonneg fun i _ => sub_nonneg.mpr (hab i)]
lemma h_61 (r u: ℝ) :
    ‖Complex.exp (-2 * π * Complex.I * (r: ℂ) * (u: ℂ))‖ = 1 := by
  rw [Complex.norm_exp,show (-2 * π * Complex.I * (r: ℂ) * (u: ℂ)) =
    ((-2 * π * r * u: ℝ): ℂ) * Complex.I by push_cast; ring]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  norm_num
lemma h_62 {m: ℕ} {F: Space (m + 1) → ℂ} (hF: Integrable F volume) :
    ∫ x: Space (m + 1),F x =
      ∫ y: Fin m → ℝ, ∫ u: ℝ,F (WithLp.toLp 2 (Fin.cons u y)) := by
  let e1 := MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)
  let e2 := MeasurableEquiv.piFinSuccAbove (fun _: Fin (m + 1) => ℝ) (0: Fin (m + 1))
  have hmp1 := PiLp.volume_preserving_toLp (Fin (m + 1))
  have hmp2 := (volume_preserving_piFinSuccAbove (fun _: Fin (m + 1) => ℝ) (0: Fin (m + 1))).symm
  have h1: ∫ x: Space (m + 1),F x = ∫ w: Fin (m + 1) → ℝ,F (WithLp.toLp 2 w) :=
    (hmp1.integral_comp e1.measurableEmbedding F).symm
  have hF1: Integrable (fun w: Fin (m + 1) → ℝ => F (WithLp.toLp 2 w)) volume :=
    (hmp1.integrable_comp_emb e1.measurableEmbedding).mpr hF
  have he2_eq: ∀ p: ℝ × (Fin m → ℝ),e2.symm p = Fin.cons p.1 p.2 := fun ⟨u,y⟩ => by
    ext i; refine Fin.cases ?_ ?_ i <;> simp [e2,MeasurableEquiv.piFinSuccAbove_symm_apply]
  have h2: ∫ w: Fin (m + 1) → ℝ,F (WithLp.toLp 2 w) =
      ∫ p: ℝ × (Fin m → ℝ),F (WithLp.toLp 2 (Fin.cons p.1 p.2)) := by
    rw [← hmp2.integral_comp e2.symm.measurableEmbedding (fun w => F (WithLp.toLp 2 w))]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    change F (WithLp.toLp 2 (e2.symm p)) = _
    rw [he2_eq p]
  have hF2: Integrable (fun p: ℝ × (Fin m → ℝ) => F (WithLp.toLp 2 (Fin.cons p.1 p.2))) volume := by
    have htmp: Integrable (fun p: ℝ × (Fin m → ℝ) => F (WithLp.toLp 2 (e2.symm p))) volume :=
      (hmp2.integrable_comp_emb e2.symm.measurableEmbedding).mpr hF1
    exact htmp.congr (Eventually.of_forall fun p => by dsimp only; rw [he2_eq p])
  rw [h1,h2]
  exact integral_prod_symm (fun p: ℝ × (Fin m → ℝ) => F (WithLp.toLp 2 (Fin.cons p.1 p.2))) hF2
lemma h_63 {n: ℕ} (α t: ℝ) (U: Space n ≃ₗᵢ[ℝ] Space n)
    (f: SchwartzMap (Space n) ℂ) (x: Space n) :
    h_50 α t (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ U.symm.toContinuousLinearEquiv f) (U x) =
      h_50 α t f x := by
  unfold h_50
  rw [Real.fourierInv_eq,Real.fourierInv_eq]
  have hmp: MeasurePreserving U volume volume := U.measurePreserving
  rw [← hmp.integral_comp U.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  have hfg: 𝓕 (fun v: Space n => f (U.symm v)) (U ξ) = 𝓕 (f: Space n → ℂ) ξ := by
    rw [Real.fourier_eq,Real.fourier_eq]
    rw [← hmp.integral_comp U.toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    have hin: inner ℝ (U v) (U ξ) = inner ℝ v ξ := U.inner_map_map v ξ
    simp only [hin,LinearIsometryEquiv.symm_apply_apply]
  have hcoe: (⇑(SchwartzMap.compCLMOfContinuousLinearEquiv ℂ U.symm.toContinuousLinearEquiv f) :
      Space n → ℂ) = fun v => f (U.symm v) := rfl
  simp only [hcoe,hfg,U.norm_map,U.inner_map_map]
lemma h_64 {n: ℕ} (α t: ℝ) (a: Space n) (f: SchwartzMap (Space n) ℂ) (x: Space n) :
    h_50 α t (SchwartzMap.compSubConstCLM ℂ a f) x = h_50 α t f (x - a) := by
  unfold h_50
  rw [Real.fourierInv_eq,Real.fourierInv_eq]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  have hcoe: (⇑(SchwartzMap.compSubConstCLM ℂ a f): Space n → ℂ) =
      fun v => f (v - a) := by
    ext v; exact SchwartzMap.compSubConstCLM_apply f a v
  have htrans: 𝓕 (fun v: Space n => f (v - a)) ξ =
      𝐞 (-(inner ℝ a ξ)) • 𝓕 (f: Space n → ℂ) ξ := by
    rw [Real.fourier_eq,Real.fourier_eq]
    rw [← integral_add_right_eq_self
      (fun v: Space n => 𝐞 (-(inner ℝ v ξ)) • (f (v - a): ℂ)) a]
    simp only [add_sub_cancel_right,Circle.smul_def,smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [inner_add_left,neg_add,Real.fourierChar_apply,Real.fourierChar_apply,
      Real.fourierChar_apply, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  simp only [hcoe,htrans,Circle.smul_def,smul_eq_mul,real_inner_comm ξ a]
  rw [inner_sub_right,sub_eq_add_neg,Real.fourierChar_apply,Real.fourierChar_apply,
    Real.fourierChar_apply]
  calc _ = (Complex.exp (((2 * π * inner ℝ ξ x: ℝ): ℂ) * Complex.I) *
          Complex.exp (((2 * π * -inner ℝ ξ a: ℝ): ℂ) * Complex.I)) *
          ((h_49 n α (t * ‖ξ‖): ℂ) * 𝓕 (f: Space n → ℂ) ξ) := by ring
    _ = _ := by rw [← Complex.exp_add]; congr 2; push_cast; ring
noncomputable def h_65 (u: ℝ): ℝ :=
  Real.smoothTransition (2 - 2 * u^2)
lemma h_66: ContDiff ℝ (⊤ : ℕ∞) h_65 :=
  Real.smoothTransition.contDiff.comp (by fun_prop)
lemma h_67 (u: ℝ): 0 ≤ h_65 u :=
  Real.smoothTransition.nonneg _
lemma h_68 (u: ℝ): h_65 u ≤ 1 :=
  Real.smoothTransition.le_one _
lemma h_69 {u: ℝ} (hu: |u| ≤ 1 / 2): h_65 u = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hsq: u^2 ≤ (1 / 2)^2 := by nlinarith [abs_le.mp hu]
  nlinarith
lemma h_70 {u: ℝ} (hu: 1 ≤ |u|): h_65 u = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hsq: (1: ℝ) ≤ u^2 := by nlinarith [le_abs_self u,neg_le_abs u,sq_abs u]
  nlinarith
lemma h_71: HasCompactSupport h_65 := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1: ℝ)) (b := 1)) ?_
  intro u hu
  rw [Function.mem_support] at hu
  by_contra hnot
  have habs: 1 ≤ |u| := by
    rw [mem_Icc,not_and_or,not_le,not_le] at hnot
    rcases hnot with h1 | h2
    · exact le_trans (by linarith) (neg_le_abs u)
    · exact le_trans (by linarith) (le_abs_self u)
  exact hu (h_70 habs)
noncomputable def h_72: SchwartzMap ℝ ℂ :=
  (h_71.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp h_66)
lemma h_73 (u: ℝ): h_72 u = (h_65 u: ℂ) := rfl
lemma h_74: 1 ≤ ∫ u: ℝ,h_65 u := by
  have hint: Integrable h_65 volume :=
    h_66.continuous.integrable_of_hasCompactSupport h_71
  have hle: ∫ u in Icc (-1 / 2: ℝ) (1 / 2),h_65 u ≤ ∫ u: ℝ,h_65 u :=
    setIntegral_le_integral hint (Eventually.of_forall h_67)
  have heq: ∫ u in Icc (-1 / 2: ℝ) (1 / 2),h_65 u = 1 := by
    have hcongr: EqOn h_65 (fun _ => (1: ℝ)) (Icc (-1 / 2: ℝ) (1 / 2)) := fun u hu =>
      h_69 (abs_le.mpr ⟨by linarith [hu.1],hu.2⟩)
    rw [setIntegral_congr_fun measurableSet_Icc hcongr,setIntegral_const,smul_eq_mul,mul_one,
      Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  linarith
noncomputable def h1D: SchwartzMap ℝ ℂ := 𝓕⁻ h_72
lemma h_75 (k: ℕ): ∃ C: ℝ,0 < C ∧ ∀ x: ℝ, ‖h1D x‖ ≤ C / (1 + |x|) ^ k := by
  let S0: ℝ := SchwartzMap.seminorm ℝ 0 0 h1D
  let Sk: ℝ := SchwartzMap.seminorm ℝ k 0 h1D
  refine ⟨2 ^ k * (S0 + Sk) + 1,by positivity,fun x => ?_⟩
  have h0: ‖h1D x‖ ≤ S0 := by simpa [S0] using SchwartzMap.norm_le_seminorm ℝ h1D x
  have hk: |x| ^ k * ‖h1D x‖ ≤ Sk := by
    simpa [Sk,norm_eq_abs] using SchwartzMap.norm_pow_mul_le_seminorm ℝ h1D k x
  have h1x: 0 < (1 + |x|) ^ k := by positivity
  rw [le_div_iff₀ h1x]
  have hmax: (1 + |x|) ^ k ≤ 2 ^ k * (1 + |x| ^ k) := by
    by_cases hx: |x| ≤ 1
    · calc (1 + |x|) ^ k ≤ (2: ℝ) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
        _ ≤ 2 ^ k * (1 + |x| ^ k) := by nlinarith [pow_nonneg (abs_nonneg x) k,pow_pos (by norm_num: (0: ℝ) < 2) k]
    · push Not at hx
      calc (1 + |x|) ^ k ≤ (2 * |x|) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
        _ = 2 ^ k * |x| ^ k := mul_pow 2 |x| k
        _ ≤ 2 ^ k * (1 + |x| ^ k) := by nlinarith [pow_pos (by norm_num: (0: ℝ) < 2) k]
  calc ‖h1D x‖ * (1 + |x|) ^ k
      ≤ ‖h1D x‖ * (2 ^ k * (1 + |x| ^ k)) := mul_le_mul_of_nonneg_left hmax (norm_nonneg _)
    _ = 2 ^ k * (‖h1D x‖ + |x| ^ k * ‖h1D x‖) := by ring
    _ ≤ 2 ^ k * (S0 + Sk) := mul_le_mul_of_nonneg_left (add_le_add h0 hk) (by positivity)
    _ ≤ 2 ^ k * (S0 + Sk) + 1 := by linarith
noncomputable def h_76 {n: ℕ} (R A B: ℝ) (ξ: Space n): ℂ :=
  ∏ i: Fin n,if i.val = 0 then (h_65 ((ξ i + R) / A): ℂ) else (h_65 (ξ i / B): ℂ)
lemma h_77 {n: ℕ} (R A B: ℝ): ContDiff ℝ (⊤ : ℕ∞) (h_76 (n := n) R A B) := by
  unfold h_76
  refine contDiff_prod fun i _ => ?_
  by_cases hi: i.val = 0
  · simp only [if_pos hi]
    exact Complex.ofRealCLM.contDiff.comp (h_66.comp
      ((((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).add contDiff_const).div_const A))
  · simp only [if_neg hi]
    exact Complex.ofRealCLM.contDiff.comp (h_66.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).div_const B))
lemma h_78 {n: ℕ} (R A B: ℝ) (hA: 0 < A) (hB: 0 < B) :
    HasCompactSupport (h_76 (n := n) R A B) := by
  let M: ℝ := |R| + A + B + 1
  have hcomp: IsCompact (Metric.closedBall (0: Space n) (√n * M)) := isCompact_closedBall _ _
  refine HasCompactSupport.of_support_subset_isCompact hcomp ?_
  intro ξ hξ
  rw [Function.mem_support] at hξ
  rw [Metric.mem_closedBall,dist_zero_right]
  have hcoord: ∀ i: Fin n, |ξ i| ≤ M := by
    intro i
    have hne: (if i.val = 0 then (h_65 ((ξ i + R) / A): ℂ) else (h_65 (ξ i / B): ℂ)) ≠ 0 := by
      intro h0
      exact hξ (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    by_cases hi: i.val = 0
    · simp only [if_pos hi] at hne
      replace hne: h_65 ((ξ i + R) / A) ≠ 0 := fun h => hne (by simp [h])
      have hlt: |(ξ i + R) / A| < 1 := lt_of_not_ge fun hge => hne (h_70 hge)
      rw [abs_div,abs_of_pos hA,div_lt_one hA] at hlt
      have := abs_sub_abs_le_abs_sub (ξ i) (-R)
      simp only [sub_neg_eq_add,abs_neg] at this
      dsimp [M]; linarith
    · simp only [if_neg hi] at hne
      replace hne: h_65 (ξ i / B) ≠ 0 := fun h => hne (by simp [h])
      have hlt: |ξ i / B| < 1 := lt_of_not_ge fun hge => hne (h_70 hge)
      rw [abs_div,abs_of_pos hB,div_lt_one hB] at hlt
      dsimp [M]; linarith [abs_nonneg R]
  have hsq: ‖ξ‖ ^ 2 ≤ (√n * M)^2 := by
    rw [EuclideanSpace.norm_sq_eq,mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
    calc ∑ i: Fin n, ‖ξ i‖ ^ 2
        ≤ ∑ _i: Fin n,M^2 := Finset.sum_le_sum fun i _ => by
          rw [norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ = (n: ℝ) * M^2 := by simp
  nlinarith [norm_nonneg ξ,mul_nonneg (sqrt_nonneg n) (show 0 ≤ M by dsimp [M]; positivity)]
noncomputable def h_79 {n: ℕ} (R A B: ℝ) (hA: 0 < A) (hB: 0 < B): SchwartzMap (Space n) ℂ :=
  (h_78 R A B hA hB).toSchwartzMap (h_77 R A B)
noncomputable def h_80 {n: ℕ} (R A B: ℝ) (hA: 0 < A) (hB: 0 < B): SchwartzMap (Space n) ℂ :=
  𝓕⁻ (h_79 R A B hA hB)
lemma h_81 {n: ℕ} (R A B: ℝ) (hA: 0 < A) (hB: 0 < B) :
    𝓕 ((h_80 R A B hA hB: SchwartzMap (Space n) ℂ): Space n → ℂ) = h_76 R A B := by
  change 𝓕 ((𝓕⁻ (h_79 R A B hA hB): SchwartzMap (Space n) ℂ): Space n → ℂ) = _
  rw [← SchwartzMap.fourier_coe,FourierTransform.fourier_fourierInv_eq]
  rfl
lemma h_82 {n: ℕ} (R A B: ℝ) (hA: 0 < A) (hB: 0 < B) (x: Space n) :
    h_80 R A B hA hB x =
      ∏ i: Fin n,if i.val = 0 then
        (A: ℂ) * Complex.exp (-2 * π * Complex.I * (R: ℂ) * (x i: ℂ)) * h1D (A * x i)
      else
        (B: ℂ) * h1D (B * x i) := by
  change (𝓕⁻ (h_79 R A B hA hB): SchwartzMap (Space n) ℂ) x = _
  rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq]
  have hcongr: (fun ξ: Space n => 𝐞 (inner ℝ ξ x) • h_76 R A B ξ) =
      fun ξ: Space n => ∏ i: Fin n,
        (𝐞 (ξ i * x i) • if i.val = 0 then (h_65 ((ξ i + R) / A): ℂ) else (h_65 (ξ i / B): ℂ)) := by
    ext ξ
    have hin: inner ℝ ξ x = ∑ i: Fin n,ξ i * x i := by
      rw [PiLp.inner_apply]; simp [mul_comm]
    rw [hin,h_76]
    simp only [Circle.smul_def,smul_eq_mul,Real.fourierChar_apply,Finset.prod_mul_distrib]
    congr 1
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum,Finset.sum_mul]
  change ∫ ξ: Space n,𝐞 (inner ℝ ξ x) • h_76 R A B ξ = _
  rw [hcongr,h_56 (fun i u => 𝐞 (u * x i) •
    if i.val = 0 then (h_65 ((u + R) / A): ℂ) else (h_65 (u / B): ℂ))]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi: i.val = 0
  · simp only [if_pos hi]
    have hsub := integral_sub_right_eq_self (μ := (volume: Measure ℝ))
      (fun u: ℝ => 𝐞 (u * x i) • (h_65 ((u + R) / A): ℂ)) R
    rw [← hsub]
    have hstep1: ∫ u: ℝ,𝐞 ((u - R) * x i) • (h_65 ((u - R + R) / A): ℂ) =
        (A: ℂ) * ∫ v: ℝ,𝐞 ((A * v - R) * x i) • (h_65 v: ℂ) := by
      simp only [sub_add_cancel]
      have h1 := Measure.integral_comp_mul_left
        (fun u: ℝ => 𝐞 ((u - R) * x i) • (h_65 (u / A): ℂ)) A
      rw [abs_of_pos (inv_pos.mpr hA)] at h1
      simp only [mul_div_cancel_left₀ _ hA.ne'] at h1
      rw [h1,Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,mul_inv_cancel₀ hA.ne',
        Complex.ofReal_one,one_mul]
    rw [hstep1]
    have hstep2: ∫ v: ℝ,𝐞 ((A * v - R) * x i) • (h_65 v: ℂ) =
        Complex.exp (-2 * π * Complex.I * (R: ℂ) * (x i: ℂ)) * h1D (A * x i) := by
      change _ = _ * ((𝓕⁻ h_72: SchwartzMap ℝ ℂ): ℝ → ℂ) (A * x i)
      rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      dsimp only
      rw [h_73]
      simp only [Circle.smul_def,smul_eq_mul,RCLike.inner_apply,conj_trivial,Real.fourierChar_apply]
      rw [← mul_assoc (Complex.exp (-2 * π * Complex.I * (R: ℂ) * (x i: ℂ)))]
      congr 1
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hstep2, ← mul_assoc]
  · simp only [if_neg hi]
    have h1 := Measure.integral_comp_mul_left
      (fun u: ℝ => 𝐞 (u * x i) • (h_65 (u / B): ℂ)) B
    rw [abs_of_pos (inv_pos.mpr hB)] at h1
    simp only [mul_div_cancel_left₀ _ hB.ne'] at h1
    have h1': ∫ u: ℝ,𝐞 (u * x i) • (h_65 (u / B): ℂ) =
        (B: ℂ) * ∫ v: ℝ,𝐞 (B * v * x i) • (h_65 v: ℂ) := by
      rw [h1,Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,mul_inv_cancel₀ hB.ne',
        Complex.ofReal_one,one_mul]
    rw [h1']
    congr 1
    change _ = ((𝓕⁻ h_72: SchwartzMap ℝ ℂ): ℝ → ℂ) (B * x i)
    rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    rw [h_73,RCLike.inner_apply,conj_trivial]
    congr 2; ring
private lemma h_83 (a R t x0 sy u Mφ: ℝ)
    (hR: 4 ≤ R) (ht1: 1 / 2 ≤ t) (ht2: t ≤ 2) (hsy0: 0 ≤ sy) (hsy: sy ≤ R / 400)
    (hu: u ∈ Icc (-9 * R / 8) (-7 * R / 8))
    (hMφ: ∀ v ∈ Icc (-1: ℝ) 1, ‖deriv h_65 v‖ ≤ Mφ) (hMφ_nn: 0 ≤ Mφ) :
    let K1: ℝ := max ((7 / 16: ℝ) ^ (1 / 2 - a)) ((5 / 2: ℝ) ^ (1 / 2 - a))
    let K2: ℝ := max ((7 / 16: ℝ) ^ (-1 / 2 - a)) ((5 / 2: ℝ) ^ (-1 / 2 - a))
    let C: ℝ := (|1 / 2 - a| * K2 * 2 + K1 * 8 * Mφ + K1 * 4) + 1
    let w: ℝ := √(u^2 + sy)
    let Φ: ℝ := 2 * π * (u * x0 - t * w)
    let Φ': ℝ := 2 * π * (x0 - t * (u / w))
    let Φ'': ℝ := -2 * π * t * (sy / w^3)
    let g: ℝ := (t * w) ^ (1 / 2 - a) * h_65 ((u + R) / (R / 8))
    let g': ℝ :=
      (1 / 2 - a) * (t * w) ^ (-1 / 2 - a) * (t * (u / w)) * h_65 ((u + R) / (R / 8)) +
      (t * w) ^ (1 / 2 - a) * (deriv h_65 ((u + R) / (R / 8)) * (8 / R))
    7 * R / 8 ≤ w → w ≤ 5 * R / 4 → 7 / 16 * R ≤ t * w → t * w ≤ 5 / 2 * R → 3 ≤ Φ' →
    ‖((((g' * Φ' - g * Φ'') / Φ'^2: ℝ): ℂ) / Complex.I) * Complex.exp (Complex.I * (Φ: ℂ))‖ ≤
      (C / (R / 4)) * R ^ (1 / 2 - a) := by
  intro K1 K2 C w Φ Φ' Φ'' g g' hw1 hw2 htw1 htw2 hΦ3
  have hRpos: 0 < R := by linarith
  have hwpos: 0 < w := by linarith
  have htwpos: 0 < t * w := by linarith
  have hΦpos: 0 < Φ' := by linarith
  have hK1_pos: 0 < K1 := lt_of_lt_of_le (rpow_pos_of_pos (by norm_num) _) (le_max_left _ _)
  have hK2_pos: 0 < K2 := lt_of_lt_of_le (rpow_pos_of_pos (by norm_num) _) (le_max_left _ _)
  have hexp1: ‖Complex.exp (Complex.I * (Φ: ℂ))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  rw [norm_mul,hexp1,mul_one,norm_div,Complex.norm_I,div_one,Complex.norm_real,norm_eq_abs]
  have hdiv: (t * w) / R ∈ Icc (7 / 16: ℝ) (5 / 2) :=
    ⟨(le_div_iff₀ hRpos).mpr (by linarith), (div_le_iff₀ hRpos).mpr (by linarith)⟩
  have hpow1: (t * w) ^ (1 / 2 - a) ≤ K1 * R ^ (1 / 2 - a) := by
    have h1: (t * w) ^ (1 / 2 - a) = ((t * w) / R) ^ (1 / 2 - a) * R ^ (1 / 2 - a) := by
      rw [← Real.mul_rpow (by positivity) hRpos.le,div_mul_cancel₀ _ hRpos.ne']
    rw [h1]
    refine mul_le_mul_of_nonneg_right ?_ (rpow_pos_of_pos hRpos _).le
    by_cases hexp: 0 ≤ 1 / 2 - a
    · exact (rpow_le_rpow (by linarith [hdiv.1]) hdiv.2 hexp).trans (le_max_right _ _)
    · exact (rpow_le_rpow_of_nonpos (by norm_num) hdiv.1 (le_of_not_ge hexp)).trans (le_max_left _ _)
  have hpow2: (t * w) ^ (-1 / 2 - a) ≤ K2 * R ^ (-1 / 2 - a) := by
    have h1: (t * w) ^ (-1 / 2 - a) = ((t * w) / R) ^ (-1 / 2 - a) * R ^ (-1 / 2 - a) := by
      rw [← Real.mul_rpow (by positivity) hRpos.le,div_mul_cancel₀ _ hRpos.ne']
    rw [h1]
    refine mul_le_mul_of_nonneg_right ?_ (rpow_pos_of_pos hRpos _).le
    by_cases hexp: 0 ≤ -1 / 2 - a
    · exact (rpow_le_rpow (by linarith [hdiv.1]) hdiv.2 hexp).trans (le_max_right _ _)
    · exact (rpow_le_rpow_of_nonpos (by norm_num) hdiv.1 (le_of_not_ge hexp)).trans (le_max_left _ _)
  have hRpow_div: R ^ (-1 / 2 - a) = R ^ (1 / 2 - a) / R := by
    rw [show (-1 / 2: ℝ) - a = (1 / 2 - a) - 1 by ring,rpow_sub hRpos,rpow_one]
  have hg_le: |g| ≤ K1 * R ^ (1 / 2 - a) := by
    dsimp [g]
    rw [abs_mul,abs_of_pos (rpow_pos_of_pos htwpos _),abs_of_nonneg (h_67 _)]
    exact (mul_le_of_le_one_right (rpow_pos_of_pos htwpos _).le (h_68 _)).trans hpow1
  have hu_le_w: |u / w| ≤ 1 := by
    rw [abs_div,abs_of_pos hwpos,div_le_one hwpos]
    dsimp [w]
    rw [Real.le_sqrt (abs_nonneg u) (by positivity),sq_abs]; linarith
  have harg_Icc: (u + R) / (R / 8) ∈ Icc (-1: ℝ) 1 :=
    ⟨(le_div_iff₀ (by positivity)).mpr (by linarith [hu.1]),
      (div_le_iff₀ (by positivity)).mpr (by linarith [hu.2])⟩
  have hg'_le: |g'| ≤ (|1 / 2 - a| * K2 * 2 + K1 * 8 * Mφ) * (R ^ (1 / 2 - a) / R) := by
    dsimp [g']
    have h1: |(1 / 2 - a) * (t * w) ^ (-1 / 2 - a) * (t * (u / w)) * h_65 ((u + R) / (R / 8))| ≤
        |1 / 2 - a| * K2 * 2 * (R ^ (1 / 2 - a) / R) := by
      rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (rpow_pos_of_pos htwpos _),
        abs_of_pos (by linarith: 0 < t),abs_of_nonneg (h_67 _)]
      have htu: t * |u / w| ≤ 2 * 1 := mul_le_mul ht2 hu_le_w (abs_nonneg _) (by norm_num)
      have hstep1: |1 / 2 - a| * (t * w) ^ (-1 / 2 - a) * (t * |u / w|) ≤
          |1 / 2 - a| * (K2 * R ^ (-1 / 2 - a)) * (2 * 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow2 (abs_nonneg _)) htu (by positivity) (by positivity)
      calc |1 / 2 - a| * (t * w) ^ (-1 / 2 - a) * (t * |u / w|) * h_65 ((u + R) / (R / 8))
          ≤ |1 / 2 - a| * (K2 * R ^ (-1 / 2 - a)) * (2 * 1) * 1 :=
            mul_le_mul hstep1 (h_68 _) (h_67 _) (by positivity)
        _ = |1 / 2 - a| * K2 * 2 * (R ^ (1 / 2 - a) / R) := by rw [hRpow_div]; ring
    have h2: |(t * w) ^ (1 / 2 - a) * (deriv h_65 ((u + R) / (R / 8)) * (8 / R))| ≤
        K1 * 8 * Mφ * (R ^ (1 / 2 - a) / R) := by
      rw [abs_mul,abs_mul,abs_of_pos (rpow_pos_of_pos htwpos _),
        abs_of_pos (by positivity: 0 < 8 / R)]
      have hd_le: |deriv h_65 ((u + R) / (R / 8))| ≤ Mφ := by
        simpa [norm_eq_abs] using hMφ _ harg_Icc
      calc (t * w) ^ (1 / 2 - a) * (|deriv h_65 ((u + R) / (R / 8))| * (8 / R))
          ≤ (K1 * R ^ (1 / 2 - a)) * (Mφ * (8 / R)) :=
            mul_le_mul hpow1 (mul_le_mul_of_nonneg_right hd_le (by positivity)) (by positivity) (by positivity)
        _ = K1 * 8 * Mφ * (R ^ (1 / 2 - a) / R) := by ring
    exact (abs_add_le _ _).trans (by linarith)
  have hΦ''_le: |Φ''| ≤ 4 / R := by
    dsimp [Φ'']
    rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos two_pos,abs_of_pos pi_pos,
      abs_of_pos (by linarith: 0 < t),abs_div,abs_of_nonneg hsy0,abs_of_pos (pow_pos hwpos 3)]
    rw [show 2 * π * t * (sy / w^3) = (2 * π * t * sy) / w^3 by ring,div_le_div_iff₀ (pow_pos hwpos 3) hRpos]
    have hw3: (7 * R / 8)^3 ≤ w^3 := pow_le_pow_left₀ (by positivity) hw1 3
    have hpi4: π < 4 := pi_lt_four
    have hL1: 2 * π * t ≤ 16 := by nlinarith [pi_pos]
    have hsy25: sy ≤ R / 25 := hsy.trans (by linarith)
    have hL2: 2 * π * t * sy * R ≤ 16 * (R / 25) * R :=
      mul_le_mul_of_nonneg_right (mul_le_mul hL1 hsy25 hsy0 (by norm_num)) hRpos.le
    have hR2: 16 * (R / 25) * R ≤ 4 * (7 * R / 8)^3 := by
      have hRsq: R^2 ≤ R^3 := by
        rw [show R^3 = R^2 * R by ring]
        exact le_mul_of_one_le_right (sq_nonneg R) (by linarith)
      have hcoef: (16 / 25: ℝ) * R^2 ≤ (343 / 128: ℝ) * R^3 := by nlinarith [sq_nonneg R]
      linarith [show (16: ℝ) * (R / 25) * R = (16 / 25: ℝ) * R^2 by ring,
        show (4: ℝ) * (7 * R / 8)^3 = (343 / 128: ℝ) * R^3 by ring]
    linarith
  have hsplit: |(g' * Φ' - g * Φ'') / Φ'^2| ≤ |g'| / Φ' + |g| * |Φ''| / Φ'^2 := by
    rw [abs_div,abs_of_pos (sq_pos_of_pos hΦpos)]
    calc |g' * Φ' - g * Φ''| / Φ'^2
        ≤ (|g' * Φ'| + |g * Φ''|) / Φ'^2 := div_le_div_of_nonneg_right (abs_sub _ _) (sq_nonneg _)
      _ = |g'| * Φ' / Φ'^2 + |g| * |Φ''| / Φ'^2 := by
            rw [add_div,abs_mul g' Φ',abs_mul g Φ'',abs_of_pos hΦpos]
      _ = |g'| / Φ' + |g| * |Φ''| / Φ'^2 := by field_simp [hΦpos.ne']
  have hterm1: |g'| / Φ' ≤ (|1 / 2 - a| * K2 * 2 + K1 * 8 * Mφ) * (R ^ (1 / 2 - a) / R) :=
    (div_le_self (abs_nonneg _) (by linarith: 1 ≤ Φ')).trans hg'_le
  have hterm2: |g| * |Φ''| / Φ'^2 ≤ K1 * 4 * (R ^ (1 / 2 - a) / R) := by
    have h1: |g| * |Φ''| ≤ (K1 * R ^ (1 / 2 - a)) * (4 / R) :=
      mul_le_mul hg_le hΦ''_le (abs_nonneg _) (by positivity)
    have h2: (K1 * R ^ (1 / 2 - a)) * (4 / R) = K1 * 4 * (R ^ (1 / 2 - a) / R) := by ring
    exact (div_le_self (by positivity) (by nlinarith: 1 ≤ Φ'^2)).trans (h1.trans h2.le)
  calc |(g' * Φ' - g * Φ'') / Φ'^2|
      ≤ (|1 / 2 - a| * K2 * 2 + K1 * 8 * Mφ + K1 * 4) * (R ^ (1 / 2 - a) / R) := by linarith
    _ ≤ (4 * C) * (R ^ (1 / 2 - a) / R) := by
        have hposR: 0 ≤ R ^ (1 / 2 - a) / R := by positivity
        have hCnn: 0 ≤ C := by dsimp [C]; positivity
        have hleC: |1 / 2 - a| * K2 * 2 + K1 * 8 * Mφ + K1 * 4 ≤ 4 * C := by dsimp [C]; linarith
        exact mul_le_mul_of_nonneg_right hleC hposR
    _ = (C / (R / 4)) * R ^ (1 / 2 - a) := by field_simp [hRpos.ne']
lemma h_84 (a: ℝ) :
    ∃ C: ℝ,0 < C ∧
      ∀ (R t x0 sy: ℝ),4 ≤ R → 1 / 2 ≤ t → t ≤ 2 → 1 / 4 ≤ x0 → 0 ≤ sy → sy ≤ R / 400 →
        ‖∫ u in (-9 * R / 8)..(-7 * R / 8),
          Complex.exp (2 * π * Complex.I * ((u * x0 - t * √(u^2 + sy): ℝ): ℂ)) *
            (((t * √(u^2 + sy)) ^ (1 / 2 - a) * h_65 ((u + R) / (R / 8)): ℝ): ℂ)‖ ≤
          C * R ^ (1 / 2 - a) := by
  have hb_diff: ContDiff ℝ 1 h_65 := h_66.of_le (by norm_num)
  have hb_dcont: Continuous (deriv h_65) :=
    contDiff_zero.mp (contDiff_succ_iff_deriv.mp hb_diff).2.2
  obtain ⟨Mφ,hMφ⟩ := (isCompact_Icc (a := (-1: ℝ)) (b := 1)).exists_bound_of_continuousOn hb_dcont.continuousOn
  have hMφ_nn: 0 ≤ Mφ := le_trans (norm_nonneg _) (hMφ 0 ⟨by norm_num,by norm_num⟩)
  let K1: ℝ := max ((7 / 16: ℝ) ^ (1 / 2 - a)) ((5 / 2: ℝ) ^ (1 / 2 - a))
  let K2: ℝ := max ((7 / 16: ℝ) ^ (-1 / 2 - a)) ((5 / 2: ℝ) ^ (-1 / 2 - a))
  have hK1_pos: 0 < K1 := lt_of_lt_of_le (rpow_pos_of_pos (by norm_num) _) (le_max_left _ _)
  have hK2_pos: 0 < K2 := lt_of_lt_of_le (rpow_pos_of_pos (by norm_num) _) (le_max_left _ _)
  let C: ℝ := (|1 / 2 - a| * K2 * 2 + K1 * 8 * Mφ + K1 * 4) + 1
  refine ⟨C,by dsimp [C]; positivity,fun R t x0 sy hR ht1 ht2 hx0 hsy0 hsy => ?_⟩
  have hRpos: 0 < R := by linarith
  have hle_ab: -9 * R / 8 ≤ -7 * R / 8 := by linarith
  let w: ℝ → ℝ := fun u => √(u^2 + sy)
  let Φ: ℝ → ℝ := fun u => 2 * π * (u * x0 - t * w u)
  let Φ': ℝ → ℝ := fun u => 2 * π * (x0 - t * (u / w u))
  let Φ'': ℝ → ℝ := fun u => -2 * π * t * (sy / w u^3)
  let g: ℝ → ℝ := fun u => (t * w u) ^ (1 / 2 - a) * h_65 ((u + R) / (R / 8))
  let g': ℝ → ℝ := fun u =>
    (1 / 2 - a) * (t * w u) ^ (-1 / 2 - a) * (t * (u / w u)) * h_65 ((u + R) / (R / 8)) +
    (t * w u) ^ (1 / 2 - a) * (deriv h_65 ((u + R) / (R / 8)) * (8 / R))
  have hw_bounds: ∀ u ∈ uIcc (-9 * R / 8) (-7 * R / 8),
      7 * R / 8 ≤ w u ∧ w u ≤ 5 * R / 4 ∧ 7 / 16 * R ≤ t * w u ∧ t * w u ≤ 5 / 2 * R := by
    intro u hu
    rw [uIcc_of_le hle_ab] at hu
    have hu_abs: 7 * R / 8 ≤ -u ∧ -u ≤ 9 * R / 8 := ⟨by linarith [hu.2],by linarith [hu.1]⟩
    have hw1: 7 * R / 8 ≤ w u := by
      dsimp [w]
      rw [Real.le_sqrt (by positivity) (by positivity)]
      nlinarith [hu_abs.1,hsy0]
    have hw2: w u ≤ 5 * R / 4 := by
      dsimp [w]
      rw [sqrt_le_iff]
      exact ⟨by positivity,by nlinarith [hu_abs.2,hsy,hR]⟩
    exact ⟨hw1,hw2,by nlinarith,by nlinarith⟩
  have hΦ'_ge: ∀ u ∈ uIcc (-9 * R / 8) (-7 * R / 8),3 ≤ Φ' u := by
    intro u hu
    have hwb := hw_bounds u hu
    rw [uIcc_of_le hle_ab] at hu
    have hwpos: 0 < w u := by linarith [hwb.1]
    have hfrac: 7 / 10 ≤ -u / w u := by
      rw [le_div_iff₀ hwpos]; nlinarith [hu.2,hwb.2.1]
    have h1: 1 / 4 + 7 / 20 ≤ x0 - t * (u / w u) := by
      have: -(u / w u) = -u / w u := by ring
      nlinarith [hfrac,ht1,hx0]
    dsimp [Φ']
    nlinarith [pi_gt_three]
  have hΦ_deriv: ∀ u ∈ uIcc (-9 * R / 8) (-7 * R / 8),HasDerivAt Φ (Φ' u) u := by
    intro u hu
    have hpos: 0 < u^2 + sy := by
      have hwb := hw_bounds u hu
      have hw0: 0 < w u := by linarith [hwb.1]
      exact (sqrt_pos.mp hw0)
    have hsq: HasDerivAt (fun x: ℝ => x^2 + sy) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).add_const sy
    have hw_d: HasDerivAt w (u / w u) u := by
      have h1 := hsq.sqrt hpos.ne'
      exact h1.congr_deriv (by dsimp [w]; ring)
    have h2 := ((hasDerivAt_id u).mul_const x0).sub (hw_d.const_mul t)
    exact (h2.const_mul (2 * π)).congr_deriv (by dsimp [Φ']; ring)
  have hΦ'_deriv: ∀ u ∈ uIcc (-9 * R / 8) (-7 * R / 8),HasDerivAt Φ' (Φ'' u) u := by
    intro u hu
    have hwb := hw_bounds u hu
    have hwpos: 0 < w u := by linarith [hwb.1]
    have hpos: 0 < u^2 + sy := sqrt_pos.mp hwpos
    have hw_d: HasDerivAt w (u / w u) u := by
      have hsq: HasDerivAt (fun x: ℝ => x^2 + sy) (2 * u) u := by
        simpa using (hasDerivAt_pow 2 u).add_const sy
      exact (hsq.sqrt hpos.ne').congr_deriv (by dsimp [w]; ring)
    have hq_d: HasDerivAt (fun x => x / w x) (sy / w u^3) u := by
      have h1 := (hasDerivAt_id u).div hw_d hwpos.ne'
      refine h1.congr_deriv ?_
      have hwsq: w u^2 = u^2 + sy := Real.sq_sqrt hpos.le
      have hnum: 1 * w u - u * (u / w u) = sy / w u := by
        field_simp [hwpos.ne']; linarith [hwsq]
      dsimp only [id_eq]
      rw [hnum,div_div,show w u * w u^2 = w u^3 by ring]
    have h2 := (hasDerivAt_const u x0).sub (hq_d.const_mul t)
    exact (h2.const_mul (2 * π)).congr_deriv (by dsimp [Φ'']; ring)
  have hg_deriv: ∀ u ∈ uIcc (-9 * R / 8) (-7 * R / 8),HasDerivAt g (g' u) u := by
    intro u hu
    have hwb := hw_bounds u hu
    have hwpos: 0 < w u := by linarith [hwb.1]
    have htwpos: 0 < t * w u := by linarith [hwb.2.2.1]
    have hpos: 0 < u^2 + sy := sqrt_pos.mp hwpos
    have hw_d: HasDerivAt w (u / w u) u := by
      have hsq: HasDerivAt (fun x: ℝ => x^2 + sy) (2 * u) u := by
        simpa using (hasDerivAt_pow 2 u).add_const sy
      exact (hsq.sqrt hpos.ne').congr_deriv (by dsimp [w]; ring)
    have hp_d: HasDerivAt (fun x => (t * w x) ^ (1 / 2 - a))
        ((1 / 2 - a) * (t * w u) ^ (-1 / 2 - a) * (t * (u / w u))) u := by
      have h1 := (Real.hasDerivAt_rpow_const (p := 1 / 2 - a) (Or.inl htwpos.ne')).comp u (hw_d.const_mul t)
      exact h1.congr_deriv (by rw [show (1 / 2: ℝ) - a - 1 = -1 / 2 - a by ring])
    have hlin: HasDerivAt (fun x: ℝ => (x + R) / (R / 8)) (8 / R) u := by
      have h1 := ((hasDerivAt_id u).add_const R).div_const (R / 8)
      exact h1.congr_deriv (by field_simp [hRpos.ne'])
    have hb_d: HasDerivAt (fun x => h_65 ((x + R) / (R / 8)))
        (deriv h_65 ((u + R) / (R / 8)) * (8 / R)) u :=
      HasDerivAt.comp (h₂ := h_65) u ((hb_diff.differentiable (by norm_num) ((u + R) / (R / 8))).hasDerivAt) hlin
    exact hp_d.mul hb_d
  let Q: ℝ → ℂ := fun u => (((g u / Φ' u: ℝ): ℂ)) / Complex.I
  let Q': ℝ → ℂ := fun u => ((((g' u * Φ' u - g u * Φ'' u) / Φ' u^2: ℝ): ℂ)) / Complex.I
  have hQ_deriv: ∀ u ∈ uIcc (-9 * R / 8) (-7 * R / 8),HasDerivAt Q (Q' u) u := by
    intro u hu
    have hΦne: Φ' u ≠ 0 := by linarith [hΦ'_ge u hu]
    have h1 := ((hg_deriv u hu).div (hΦ'_deriv u hu) hΦne).ofReal_comp.div_const Complex.I
    exact h1
  have he_deriv: ∀ u ∈ uIcc (-9 * R / 8) (-7 * R / 8),
      HasDerivAt (fun x: ℝ => Complex.exp (Complex.I * (Φ x: ℂ)))
        (Complex.exp (Complex.I * (Φ u: ℂ)) * (Complex.I * (Φ' u: ℂ))) u := by
    intro u hu
    have h1 := ((hΦ_deriv u hu).ofReal_comp.const_mul Complex.I).cexp
    simpa using h1
  have hQ_a: Q (-9 * R / 8) = 0 := by
    have h1: ((-9 * R / 8) + R) / (R / 8) = -1 := by field_simp [hRpos.ne']; ring
    dsimp only [Q,g]; rw [h1,h_70 (u := -1) (by norm_num)]; simp
  have hQ_b: Q (-7 * R / 8) = 0 := by
    have h1: ((-7 * R / 8) + R) / (R / 8) = 1 := by field_simp [hRpos.ne']; ring
    dsimp only [Q,g]; rw [h1,h_70 (u := 1) (by norm_num)]; simp
  have hQ'_cont: ContinuousOn Q' (uIcc (-9 * R / 8) (-7 * R / 8)) := by
    intro u hu
    have hwb := hw_bounds u hu
    have hwpos: 0 < w u := by linarith [hwb.1]
    have htwpos: 0 < t * w u := by linarith [hwb.2.2.1]
    have hΦne: Φ' u ≠ 0 := by linarith [hΦ'_ge u hu]
    have hw_c: ContinuousAt w u := (continuousAt_id.pow 2 |>.add continuousAt_const).sqrt
    have hΦ'_c: ContinuousAt Φ' u :=
      continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.div hw_c hwpos.ne')))
    have hΦ''_c: ContinuousAt Φ'' u :=
      continuousAt_const.mul (continuousAt_const.div (hw_c.pow 3) (pow_ne_zero 3 hwpos.ne'))
    have hg_c: ContinuousAt g u :=
      ((continuousAt_const.mul hw_c).rpow continuousAt_const (Or.inl htwpos.ne')).mul
        (h_66.continuous.continuousAt.comp ((continuousAt_id.add continuousAt_const).div_const _))
    have hg'_c: ContinuousAt g' u := by
      refine ContinuousAt.add ?_ ?_
      · refine (((continuousAt_const.mul ((continuousAt_const.mul hw_c).rpow continuousAt_const
            (Or.inl htwpos.ne'))).mul (continuousAt_const.mul (continuousAt_id.div hw_c hwpos.ne'))).mul
            (h_66.continuous.continuousAt.comp ((continuousAt_id.add continuousAt_const).div_const _)))
      · refine ((continuousAt_const.mul hw_c).rpow continuousAt_const (Or.inl htwpos.ne')).mul
          ((hb_dcont.continuousAt.comp ((continuousAt_id.add continuousAt_const).div_const _)).mul continuousAt_const)
    exact (Complex.continuous_ofReal.continuousAt.comp
      (((hg'_c.mul hΦ'_c).sub (hg_c.mul hΦ''_c)).div (hΦ'_c.pow 2) (pow_ne_zero 2 hΦne))).div_const Complex.I
      |>.continuousWithinAt
  have he'_cont: ContinuousOn (fun u => Complex.exp (Complex.I * (Φ u: ℂ)) * (Complex.I * (Φ' u: ℂ)))
      (uIcc (-9 * R / 8) (-7 * R / 8)) := by
    intro u hu
    have h1 := (hΦ_deriv u hu).continuousAt
    have h2 := (hΦ'_deriv u hu).continuousAt
    exact ((Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp h1))).mul
      (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp h2))).continuousWithinAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hQ_deriv he_deriv
    hQ'_cont.intervalIntegrable he'_cont.intervalIntegrable
  rw [hQ_a,hQ_b,zero_mul,zero_mul,sub_self,zero_sub] at hibp
  have heq_lhs: ∫ u in (-9 * R / 8)..(-7 * R / 8),
      Complex.exp (2 * π * Complex.I * ((u * x0 - t * √(u^2 + sy): ℝ): ℂ)) *
        (((t * √(u^2 + sy)) ^ (1 / 2 - a) * h_65 ((u + R) / (R / 8)): ℝ): ℂ) =
      ∫ u in (-9 * R / 8)..(-7 * R / 8),Q u * (Complex.exp (Complex.I * (Φ u: ℂ)) * (Complex.I * (Φ' u: ℂ))) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    have hΦne: (Φ' u: ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hΦ'_ge u hu])
    have hexp: 2 * π * Complex.I * ((u * x0 - t * √(u^2 + sy): ℝ): ℂ) = Complex.I * (Φ u: ℂ) := by
      dsimp [Φ,w]; push_cast; ring
    rw [hexp]
    dsimp [Q,g,w]
    push_cast
    field_simp [hΦne,Complex.I_ne_zero]
  rw [heq_lhs,hibp,norm_neg]
  have hQ'_bound: ∀ u ∈ uIoc (-9 * R / 8) (-7 * R / 8),
      ‖Q' u * Complex.exp (Complex.I * (Φ u: ℂ))‖ ≤ (C / (R / 4)) * R ^ (1 / 2 - a) := by
    intro u hu
    have hu_Icc: u ∈ Icc (-9 * R / 8) (-7 * R / 8) := Ioc_subset_Icc_self (by rwa [uIoc_of_le hle_ab] at hu)
    have hu': u ∈ uIcc (-9 * R / 8) (-7 * R / 8) := by rwa [uIcc_of_le hle_ab]
    have hwb := hw_bounds u hu'
    exact h_83 a R t x0 sy u Mφ hR ht1 ht2 hsy0 hsy hu_Icc hMφ hMφ_nn
      hwb.1 hwb.2.1 hwb.2.2.1 hwb.2.2.2 (hΦ'_ge u hu')
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hQ'_bound
  rw [show |-7 * R / 8 - -9 * R / 8| = R / 4 by rw [show -7 * R / 8 - -9 * R / 8 = R / 4 by ring,abs_of_pos (by positivity)]] at hle
  calc ‖∫ u in (-9 * R / 8)..(-7 * R / 8),Q' u * Complex.exp (Complex.I * (Φ u: ℂ))‖
      ≤ (C / (R / 4)) * R ^ (1 / 2 - a) * (R / 4) := hle
    _ = C * R ^ (1 / 2 - a) := by field_simp [hRpos.ne']
private lemma h_85 {m: ℕ} {R B: ℝ} (hRpos: 0 < R) (hB: 0 < B)
    (ξ: Space (m + 1)) (hne: h_76 R (R / 8) B ξ ≠ 0) :
    ξ 0 ∈ Icc (-9 * R / 8) (-7 * R / 8) ∧ ∀ j: Fin m,ξ j.succ ∈ Icc (-B) B := by
  have hA: 0 < R / 8 := by positivity
  have hfac: ∀ i: Fin (m + 1),
      (if i.val = 0 then (h_65 ((ξ i + R) / (R / 8)): ℂ) else (h_65 (ξ i / B): ℂ)) ≠ 0 :=
    fun i hi => hne (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  refine ⟨?_,fun j => ?_⟩
  · have h0 := hfac 0
    simp only [Fin.val_zero, ↓reduceIte] at h0
    replace h0: h_65 ((ξ 0 + R) / (R / 8)) ≠ 0 := fun h => h0 (by simp [h])
    have hlt: |(ξ 0 + R) / (R / 8)| < 1 := lt_of_not_ge fun hge => h0 (h_70 hge)
    rw [abs_div,abs_of_pos hA,div_lt_one hA] at hlt
    exact ⟨by linarith [(abs_lt.mp hlt).1],by linarith [(abs_lt.mp hlt).2]⟩
  · have hj := hfac j.succ
    simp only [Fin.val_succ,Nat.succ_ne_zero, ↓reduceIte] at hj
    replace hj: h_65 (ξ j.succ / B) ≠ 0 := fun h => hj (by simp [h])
    have hlt: |ξ j.succ / B| < 1 := lt_of_not_ge fun hge => hj (h_70 hge)
    rw [abs_div,abs_of_pos hB,div_lt_one hB] at hlt
    exact ⟨by linarith [(abs_lt.mp hlt).1],by linarith [(abs_lt.mp hlt).2]⟩
private lemma h_86 {m: ℕ} {R B t: ℝ} (hR4: 4 ≤ R) (hB: 0 < B)
    (hBR: B ≤ (1 / (20 * √((m + 1: ℕ): ℝ))) * √R) (ht1: 1 / 2 ≤ t) (ht2: t ≤ 2)
    (x: Space (m + 1)) (hx0: |x 0 - t| ≤ 1 / (100 * R))
    (hxi: ∀ i: Fin (m + 1),i.val ≠ 0 → |x i| ≤ 1 / (100 * ((m + 1: ℕ): ℝ) * B))
    (ξ: Space (m + 1)) (hne: h_76 R (R / 8) B ξ ≠ 0) :
    let sy: ℝ := ∑ j: Fin m, (ξ j.succ)^2
    sy ≤ R / 400 ∧ 7 * R / 8 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 5 * R / 4 ∧
    7 / 16 * R ≤ t * ‖ξ‖ ∧ t * ‖ξ‖ ≤ 5 / 2 * R ∧
    1 ≤ t * ‖ξ‖ ∧
    |2 * π * (inner ℝ ξ x + t * ‖ξ‖)| ≤ 1 / 4 := by
  intro sy
  have hRpos: 0 < R := by linarith
  obtain ⟨h0,hj⟩ := h_85 hRpos hB ξ hne
  have hsy_le: sy ≤ (m: ℝ) * B^2 := by
    calc ∑ j: Fin m, (ξ j.succ)^2
        ≤ ∑ _j: Fin m,B^2 := Finset.sum_le_sum fun j _ => by
          rw [← sq_abs (ξ j.succ)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hj j)) 2
      _ = (m: ℝ) * B^2 := by simp
  have hBsq: B^2 ≤ R / (400 * ((m + 1: ℕ): ℝ)) := by
    have h1: B^2 ≤ ((1 / (20 * √((m + 1: ℕ): ℝ))) * √R)^2 :=
      pow_le_pow_left₀ hB.le hBR 2
    rw [mul_pow,div_pow,one_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt hRpos.le] at h1
    calc B^2 ≤ 1 / (20^2 * ((m + 1: ℕ): ℝ)) * R := h1
      _ = R / (400 * ((m + 1: ℕ): ℝ)) := by ring
  have hsy_R: sy ≤ R / 400 := by
    have hm_le: (m: ℝ) ≤ ((m + 1: ℕ): ℝ) := by push_cast; linarith
    have hm1pos: (0: ℝ) < ((m + 1: ℕ): ℝ) := by positivity
    calc sy ≤ (m: ℝ) * B^2 := hsy_le
      _ ≤ ((m + 1: ℕ): ℝ) * (R / (400 * ((m + 1: ℕ): ℝ))) :=
          mul_le_mul hm_le hBsq (sq_nonneg B) hm1pos.le
      _ = R / 400 := by field_simp [hm1pos.ne']
  have hnorm_sq: ‖ξ‖ ^ 2 = (ξ 0)^2 + sy := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
    simp [sy,norm_eq_abs,sq_abs]
  have hξ0_neg: 7 * R / 8 ≤ -ξ 0 ∧ -ξ 0 ≤ 9 * R / 8 := ⟨by linarith [h0.2],by linarith [h0.1]⟩
  have hsy_nn: 0 ≤ sy := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hnorm1: 7 * R / 8 ≤ ‖ξ‖ := by
    have hsq1: (7 * R / 8)^2 ≤ ‖ξ‖ ^ 2 := by
      have: (7 * R / 8)^2 ≤ (-ξ 0)^2 := pow_le_pow_left₀ (by positivity) hξ0_neg.1 2
      linarith [show (-ξ 0)^2 = (ξ 0)^2 by ring]
    nlinarith [norm_nonneg ξ]
  have hnorm2: ‖ξ‖ ≤ 5 * R / 4 := by
    have hsq2: ‖ξ‖ ^ 2 ≤ (5 * R / 4)^2 := by
      have: (-ξ 0)^2 ≤ (9 * R / 8)^2 := pow_le_pow_left₀ (by linarith [hξ0_neg.1]) hξ0_neg.2 2
      nlinarith [show (-ξ 0)^2 = (ξ 0)^2 by ring,hR4]
    nlinarith [norm_nonneg ξ]
  have ht1': 7 / 16 * R ≤ t * ‖ξ‖ := by
    calc 7 / 16 * R = (1 / 2) * (7 * R / 8) := by ring
      _ ≤ t * ‖ξ‖ := mul_le_mul ht1 hnorm1 (by positivity) (by linarith)
  have ht2': t * ‖ξ‖ ≤ 5 / 2 * R := by
    calc t * ‖ξ‖ ≤ 2 * (5 * R / 4) := mul_le_mul ht2 hnorm2 (norm_nonneg _) (by norm_num)
      _ = 5 / 2 * R := by ring
  have ht_ge1: 1 ≤ t * ‖ξ‖ := by linarith
  have hξ_plus: 0 ≤ ξ 0 + ‖ξ‖ ∧ ξ 0 + ‖ξ‖ ≤ 1 / 700 := by
    have hdiff: (‖ξ‖ + ξ 0) * (‖ξ‖ - ξ 0) = sy := by
      have: (‖ξ‖ + ξ 0) * (‖ξ‖ - ξ 0) = ‖ξ‖ ^ 2 - (ξ 0)^2 := by ring
      linarith
    have hsum_ge: 7 * R / 4 ≤ ‖ξ‖ - ξ 0 := by linarith [hnorm1,hξ0_neg.1]
    have hsum_pos: 0 < ‖ξ‖ - ξ 0 := by linarith
    have hnn: 0 ≤ ξ 0 + ‖ξ‖ := by
      have: 0 ≤ (‖ξ‖ + ξ 0) * (‖ξ‖ - ξ 0) := by linarith
      have := nonneg_of_mul_nonneg_left this hsum_pos
      linarith
    refine ⟨hnn, ?_⟩
    have hmul: (‖ξ‖ + ξ 0) * (7 * R / 4) ≤ R / 400 := by
      calc (‖ξ‖ + ξ 0) * (7 * R / 4) ≤ (‖ξ‖ + ξ 0) * (‖ξ‖ - ξ 0) :=
            mul_le_mul_of_nonneg_left hsum_ge (by linarith)
        _ = sy := hdiff
        _ ≤ R / 400 := hsy_R
    have hdiv: ‖ξ‖ + ξ 0 ≤ (R / 400) / (7 * R / 4) := (le_div_iff₀ (by positivity)).mpr hmul
    rw [show (R / 400) / (7 * R / 4) = 1 / 700 by field_simp [hRpos.ne']; ring] at hdiv
    linarith
  have hin_eq: inner ℝ ξ x + t * ‖ξ‖ =
      ξ 0 * (x 0 - t) + t * (ξ 0 + ‖ξ‖) + ∑ j: Fin m,ξ j.succ * x j.succ := by
    rw [PiLp.inner_apply,Fin.sum_univ_succ]
    simp only [RCLike.inner_apply,conj_trivial]
    have hswap: ∑ j: Fin m,x j.succ * ξ j.succ = ∑ j: Fin m,ξ j.succ * x j.succ :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hswap]; ring
  have hterm1: |ξ 0 * (x 0 - t)| ≤ 9 / 800 := by
    rw [abs_mul,abs_of_neg (by linarith [h0.2]: ξ 0 < 0)]
    calc (-ξ 0) * |x 0 - t| ≤ (9 * R / 8) * (1 / (100 * R)) :=
          mul_le_mul hξ0_neg.2 hx0 (abs_nonneg _) (by positivity)
      _ = 9 / 800 := by field_simp [hRpos.ne']; ring
  have hterm2: |t * (ξ 0 + ‖ξ‖)| ≤ 2 / 700 := by
    rw [abs_mul,abs_of_pos (by linarith: 0 < t),abs_of_nonneg hξ_plus.1]
    exact (mul_le_mul ht2 hξ_plus.2 hξ_plus.1 (by norm_num)).trans (by norm_num)
  have hterm3: |∑ j: Fin m,ξ j.succ * x j.succ| ≤ 1 / 100 := by
    have hm1pos: (0: ℝ) < ((m + 1: ℕ): ℝ) := by positivity
    calc |∑ j: Fin m,ξ j.succ * x j.succ|
        ≤ ∑ j: Fin m, |ξ j.succ * x j.succ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j: Fin m, (1 / (100 * ((m + 1: ℕ): ℝ))) := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          have h1: |ξ j.succ| ≤ B := abs_le.mpr (hj j)
          have h2: |x j.succ| ≤ 1 / (100 * ((m + 1: ℕ): ℝ) * B) := hxi j.succ (Nat.succ_ne_zero j.val)
          calc |ξ j.succ| * |x j.succ| ≤ B * (1 / (100 * ((m + 1: ℕ): ℝ) * B)) :=
                mul_le_mul h1 h2 (abs_nonneg _) hB.le
            _ = 1 / (100 * ((m + 1: ℕ): ℝ)) := by field_simp [hB.ne',hm1pos.ne']
      _ = (m: ℝ) / (100 * ((m + 1: ℕ): ℝ)) := by simp [div_eq_mul_inv]
      _ ≤ 1 / 100 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          push_cast; linarith
  have hphase_le: |2 * π * (inner ℝ ξ x + t * ‖ξ‖)| ≤ 1 / 4 := by
    rw [abs_mul,abs_of_pos (by positivity: 0 < 2 * π),hin_eq]
    have hsum_le: |ξ 0 * (x 0 - t) + t * (ξ 0 + ‖ξ‖) + ∑ j: Fin m,ξ j.succ * x j.succ| ≤
        9 / 800 + 2 / 700 + 1 / 100 := by
      linarith [abs_add_le (ξ 0 * (x 0 - t) + t * (ξ 0 + ‖ξ‖)) (∑ j: Fin m,ξ j.succ * x j.succ),
        abs_add_le (ξ 0 * (x 0 - t)) (t * (ξ 0 + ‖ξ‖)),hterm1,hterm2,hterm3]
    have hpi4: π < 4 := pi_lt_four
    calc 2 * π * |ξ 0 * (x 0 - t) + t * (ξ 0 + ‖ξ‖) + ∑ j: Fin m,ξ j.succ * x j.succ|
        ≤ 2 * 4 * (9 / 800 + 2 / 700 + 1 / 100) :=
          mul_le_mul (by linarith) hsum_le (abs_nonneg _) (by norm_num)
      _ ≤ 1 / 4 := by norm_num
  exact ⟨hsy_R,hnorm1,hnorm2,ht1',ht2',ht_ge1,hphase_le⟩
private lemma h_87 {m: ℕ} {a R B t C_ar: ℝ} (hR4: 4 ≤ R) (hRpos: 0 < R)
    (hB: 0 < B) (hBR: B ≤ (1 / (20 * √((m + 1: ℕ): ℝ))) * √R) (ht1: 1 / 2 ≤ t) (ht2: t ≤ 2)
    (hGa: Gamma a ≠ 0) (_hC_ar: 0 < C_ar)
    (hAR: ∀ (R' t' x0 sy: ℝ),4 ≤ R' → 1 / 2 ≤ t' → t' ≤ 2 → 1 / 4 ≤ x0 → 0 ≤ sy → sy ≤ R' / 400 →
      ‖∫ u in (-9 * R' / 8)..(-7 * R' / 8),
        Complex.exp (2 * π * Complex.I * ((u * x0 - t' * √(u^2 + sy): ℝ): ℂ)) *
          (((t' * √(u^2 + sy)) ^ (1 / 2 - a) * h_65 ((u + R') / (R' / 8)): ℝ): ℂ)‖ ≤
        C_ar * R' ^ (1 / 2 - a))
    (x: Space (m + 1)) (hx0: |x 0 - t| ≤ 1 / (100 * R)) :
    let phase: ℂ := ((if 0 < Gamma a then (1: ℝ) else -1: ℝ): ℂ) *
      Complex.exp (Complex.I * ((π * a / 2 - π / 4: ℝ): ℂ))
    let ψR: Space (m + 1) → ℝ := fun ξ =>
      ∏ i: Fin (m + 1),if i.val = 0 then h_65 ((ξ i + R) / (R / 8)) else h_65 (ξ i / B)
    let eMinus: Space (m + 1) → ℂ := fun ξ =>
      if h_76 R (R / 8) B ξ = 0 then 0 else
        phase * ((Gamma a * π ^ (-a) / 2: ℝ): ℂ) *
          Complex.exp (Complex.I * ((π * a / 2 - π / 4: ℝ): ℂ)) *
          Complex.exp (2 * π * Complex.I * ((inner ℝ ξ x - t * ‖ξ‖ : ℝ): ℂ)) *
          (((t * ‖ξ‖) ^ (1 / 2 - a) * ψR ξ: ℝ): ℂ)
    Integrable eMinus volume →
    ‖∫ ξ,eMinus ξ‖ ≤ |Gamma a| * (π ^ (-a) / 2 * C_ar * (2: ℝ) ^ m) * R ^ (1 / 2 - a) * B ^ m := by
  intro phase ψR eMinus heMinus_int
  have hA: 0 < R / 8 := by positivity
  have hpi_a: 0 < π ^ (-a) := rpow_pos_of_pos pi_pos _
  have hsupp := fun (ξ: Space (m + 1)) hne => h_85 hRpos hB ξ hne
  have hknapp_eq: ∀ ξ,h_76 R (R / 8) B ξ = (ψR ξ: ℂ) := fun ξ => by
    unfold h_76 ψR
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi: i.val = 0 <;> simp [hi]
  rw [h_62 heMinus_int]
  let yBox: Set (Fin m → ℝ) := {y | ∀ j: Fin m,y j ∈ Icc (-B) B}
  have hyBox_meas: MeasurableSet yBox := by
    rw [show yBox = ⋂ j: Fin m, {y: Fin m → ℝ | y j ∈ Icc (-B) B} by ext; simp [yBox]]
    exact MeasurableSet.iInter fun j => measurableSet_Icc.preimage (measurable_pi_apply j)
  have hyBox_vol: volume yBox = ofReal ((2 * B) ^ m) := by
    have hchi: (fun y: Fin m → ℝ => yBox.indicator (1: (Fin m → ℝ) → ℝ≥0∞) y) =
        fun y => ∏ j: Fin m, (Icc (-B) B).indicator (1: ℝ → ℝ≥0∞) (y j) := by
      ext y
      by_cases hy: y ∈ yBox
      · rw [Set.indicator_of_mem hy]
        symm; exact Finset.prod_eq_one fun j _ => Set.indicator_of_mem (hy j) (1: ℝ → ℝ≥0∞)
      · rw [Set.indicator_of_notMem hy]
        symm
        simp only [yBox,Set.mem_ofPred_eq,not_forall] at hy
        obtain ⟨j,hj⟩ := hy
        exact Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj (1: ℝ → ℝ≥0∞))
    rw [← lintegral_indicator_one hyBox_meas,hchi,
      h_57 (fun _ => (Icc (-B) B).indicator (1: ℝ → ℝ≥0∞))
        (fun _ => measurable_const.indicator measurableSet_Icc)]
    simp only [lintegral_indicator_one measurableSet_Icc,Real.volume_Icc,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin,show B - -B = 2 * B by ring]
    rw [← ENNReal.ofReal_pow (by positivity)]
  have hyBox_fin: volume yBox < ⊤ := by rw [hyBox_vol]; exact ENNReal.ofReal_lt_top
  have hzero_y: ∀ y: Fin m → ℝ,y ∉ yBox → ∫ u: ℝ,eMinus (WithLp.toLp 2 (Fin.cons u y)) = 0 := by
    intro y hy
    refine integral_eq_zero_of_ae (Eventually.of_forall fun u => ?_)
    have h0: h_76 R (R / 8) B (WithLp.toLp 2 (Fin.cons u y)) = 0 := by
      by_contra hne
      exact hy fun j => by simpa using (hsupp _ hne).2 j
    simp [eMinus,h0]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_y]
  have hbd_y: ∀ y ∈ yBox, ‖∫ u: ℝ,eMinus (WithLp.toLp 2 (Fin.cons u y))‖ ≤
      |Gamma a| * π ^ (-a) / 2 * C_ar * R ^ (1 / 2 - a) := by
    intro y hy
    set sy: ℝ := ∑ j: Fin m, (y j)^2 with hsy_def
    have hsy0: 0 ≤ sy := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hsy_R: sy ≤ R / 400 := by
      have h1: sy ≤ (m: ℝ) * B^2 := by
        calc ∑ j: Fin m, (y j)^2
            ≤ ∑ _j: Fin m,B^2 := Finset.sum_le_sum fun j _ => by
              rw [← sq_abs (y j)]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hy j)) 2
          _ = (m: ℝ) * B^2 := by simp
      have hBsq: B^2 ≤ R / (400 * ((m + 1: ℕ): ℝ)) := by
        have hb1: B^2 ≤ ((1 / (20 * √((m + 1: ℕ): ℝ))) * √R)^2 := pow_le_pow_left₀ hB.le hBR 2
        rw [mul_pow,div_pow,one_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt hRpos.le] at hb1
        calc B^2 ≤ 1 / (20^2 * ((m + 1: ℕ): ℝ)) * R := hb1
          _ = R / (400 * ((m + 1: ℕ): ℝ)) := by ring
      have hm1pos: (0: ℝ) < ((m + 1: ℕ): ℝ) := by positivity
      calc sy ≤ (m: ℝ) * B^2 := h1
        _ ≤ ((m + 1: ℕ): ℝ) * (R / (400 * ((m + 1: ℕ): ℝ))) :=
            mul_le_mul (by push_cast; linarith) hBsq (sq_nonneg B) hm1pos.le
        _ = R / 400 := by field_simp [hm1pos.ne']
    let pref: ℂ := phase * ((Gamma a * π ^ (-a) / 2: ℝ): ℂ) *
      Complex.exp (Complex.I * ((π * a / 2 - π / 4: ℝ): ℂ)) *
      Complex.exp (2 * π * Complex.I * ((∑ j: Fin m,y j * x j.succ: ℝ): ℂ)) *
      ((∏ j: Fin m,h_65 (y j / B): ℝ): ℂ)
    have hpref_le: ‖pref‖ ≤ |Gamma a| * π ^ (-a) / 2 := by
      dsimp [pref]
      have hph1: ‖phase‖ = 1 := by
        dsimp [phase]; rw [norm_mul,Complex.norm_real,norm_eq_abs,Complex.norm_exp]
        have: |if 0 < Gamma a then (1: ℝ) else -1| = 1 := by split_ifs <;> norm_num
        simp [this]
      have he1: ‖Complex.exp (Complex.I * ((π * a / 2 - π / 4: ℝ): ℂ))‖ = 1 := by rw [Complex.norm_exp]; simp
      have he2: ‖Complex.exp (2 * π * Complex.I * ((∑ j: Fin m,y j * x j.succ: ℝ): ℂ))‖ = 1 := by
        rw [Complex.norm_exp,show (2 * π * Complex.I * ((∑ j: Fin m,y j * x j.succ: ℝ): ℂ)) =
          ((2 * π * ∑ j: Fin m,y j * x j.succ: ℝ): ℂ) * Complex.I by push_cast; ring]
        simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]; norm_num
      have hprod1: 0 ≤ ∏ j: Fin m,h_65 (y j / B) ∧ ∏ j: Fin m,h_65 (y j / B) ≤ 1 :=
        ⟨Finset.prod_nonneg fun j _ => h_67 _,
         Finset.prod_le_one (fun j _ => h_67 _) (fun j _ => h_68 _)⟩
      rw [norm_mul,norm_mul,norm_mul,norm_mul,hph1,one_mul,he1,mul_one,he2,mul_one,
        Complex.norm_real,Complex.norm_real,norm_eq_abs,norm_eq_abs,
        abs_div,abs_mul,abs_of_pos (by norm_num: (0: ℝ) < 2),abs_of_pos hpi_a,abs_of_nonneg hprod1.1]
      exact mul_le_of_le_one_right (by positivity) hprod1.2
    have hfactor: ∀ u: ℝ,eMinus (WithLp.toLp 2 (Fin.cons u y)) =
        pref * (Complex.exp (2 * π * Complex.I * ((u * x 0 - t * √(u^2 + sy): ℝ): ℂ)) *
          (((t * √(u^2 + sy)) ^ (1 / 2 - a) * h_65 ((u + R) / (R / 8)): ℝ): ℂ)) := by
      intro u
      let ξ: Space (m + 1) := WithLp.toLp 2 (Fin.cons u y)
      change eMinus ξ = _
      have hnorm_ξ: ‖ξ‖ = √(u^2 + sy) := by
        rw [← sqrt_sq (norm_nonneg ξ),EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
        simp [ξ,sy,norm_eq_abs,sq_abs]
      have hin_ξ: inner ℝ ξ x = u * x 0 + ∑ j: Fin m,y j * x j.succ := by
        rw [PiLp.inner_apply,Fin.sum_univ_succ]
        simp only [ξ,RCLike.inner_apply,conj_trivial,Fin.cons_zero,Fin.cons_succ]
        have hsw: ∑ j: Fin m,x j.succ * y j = ∑ j: Fin m,y j * x j.succ :=
          Finset.sum_congr rfl fun j _ => mul_comm _ _
        rw [hsw]; ring
      have hψ_ξ: ψR ξ = h_65 ((u + R) / (R / 8)) * ∏ j: Fin m,h_65 (y j / B) := by
        unfold ψR; rw [Fin.prod_univ_succ]; simp [ξ]
      by_cases h0: h_76 R (R / 8) B ξ = 0
      · have hψ0: ψR ξ = 0 := Complex.ofReal_eq_zero.mp (by rw [← hknapp_eq]; exact h0)
        rw [hψ_ξ,mul_eq_zero] at hψ0
        simp only [eMinus,if_pos h0]
        rcases hψ0 with hb0 | hp0
        · simp [hb0]
        · simp [pref,hp0]
      · simp only [eMinus,if_neg h0,hnorm_ξ,hin_ξ,hψ_ξ]
        have hexp: Complex.exp (2 * π * Complex.I * (((u * x 0 + ∑ j: Fin m,y j * x j.succ) - t * √(u^2 + sy): ℝ): ℂ)) =
            Complex.exp (2 * π * Complex.I * ((∑ j: Fin m,y j * x j.succ: ℝ): ℂ)) *
            Complex.exp (2 * π * Complex.I * ((u * x 0 - t * √(u^2 + sy): ℝ): ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; dsimp [pref]; push_cast; ring
    have hInt_eq: ∫ u: ℝ,eMinus (WithLp.toLp 2 (Fin.cons u y)) =
        pref * ∫ u in (-9 * R / 8)..(-7 * R / 8),
          Complex.exp (2 * π * Complex.I * ((u * x 0 - t * √(u^2 + sy): ℝ): ℂ)) *
            (((t * √(u^2 + sy)) ^ (1 / 2 - a) * h_65 ((u + R) / (R / 8)): ℝ): ℂ) := by
      simp_rw [hfactor]
      rw [integral_const_mul]
      congr 1
      rw [intervalIntegral.integral_of_le (by linarith: -9 * R / 8 ≤ -7 * R / 8)]
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
      have hb0: h_65 ((u + R) / (R / 8)) = 0 := by
        apply h_70
        rw [mem_Ioc,not_and_or,not_lt,not_le] at hu
        rw [abs_div,abs_of_pos hA,one_le_div hA]
        rcases hu with h | h
        · exact le_trans (by linarith) (neg_le_abs (u + R))
        · exact le_trans (by linarith) (le_abs_self (u + R))
      simp [hb0]
    rw [hInt_eq,norm_mul]
    have hx0_ge: 1 / 4 ≤ x 0 := by
      have h1 := (abs_le.mp hx0).1
      have: 1 / (100 * R) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    calc ‖pref‖ * ‖∫ u in (-9 * R / 8)..(-7 * R / 8),_‖
        ≤ (|Gamma a| * π ^ (-a) / 2) * (C_ar * R ^ (1 / 2 - a)) :=
          mul_le_mul hpref_le (hAR R t (x 0) sy hR4 ht1 ht2 hx0_ge hsy0 hsy_R) (norm_nonneg _) (by positivity)
      _ = |Gamma a| * π ^ (-a) / 2 * C_ar * R ^ (1 / 2 - a) := by ring
  have hle := norm_setIntegral_le_of_norm_le_const hyBox_fin hbd_y
  rw [Measure.real,hyBox_vol,ENNReal.toReal_ofReal (by positivity)] at hle
  calc ‖∫ y in yBox, ∫ u: ℝ,eMinus (WithLp.toLp 2 (Fin.cons u y))‖
      ≤ |Gamma a| * π ^ (-a) / 2 * C_ar * R ^ (1 / 2 - a) * (2 * B) ^ m := hle
    _ = |Gamma a| * (π ^ (-a) / 2 * C_ar * (2: ℝ) ^ m) * R ^ (1 / 2 - a) * B ^ m := by
        rw [mul_pow]; ring
private lemma h_88 {m: ℕ} {α R B t: ℝ}
    (hGa: Gamma (α + ((m + 1: ℕ): ℝ) / 2) ≠ 0) (x ξ: Space (m + 1)) :
    let a: ℝ := α + ((m + 1: ℕ): ℝ) / 2
    let phase: ℂ := ((if 0 < Gamma a then (1: ℝ) else -1: ℝ): ℂ) *
      Complex.exp (Complex.I * ((π * a / 2 - π / 4: ℝ): ℂ))
    let ψR: Space (m + 1) → ℝ := fun η =>
      ∏ i: Fin (m + 1),if i.val = 0 then h_65 ((η i + R) / (R / 8)) else h_65 (η i / B)
    let ePlus: Space (m + 1) → ℂ := fun η =>
      if h_76 R (R / 8) B η = 0 then 0 else
        ((|Gamma a| * π ^ (-a) / 2 * (t * ‖η‖) ^ (1 / 2 - a) * ψR η: ℝ): ℂ) *
          Complex.exp (2 * π * Complex.I * ((inner ℝ η x + t * ‖η‖ : ℝ): ℂ))
    let eMinus: Space (m + 1) → ℂ := fun η =>
      if h_76 R (R / 8) B η = 0 then 0 else
        phase * ((Gamma a * π ^ (-a) / 2: ℝ): ℂ) *
          Complex.exp (Complex.I * ((π * a / 2 - π / 4: ℝ): ℂ)) *
          Complex.exp (2 * π * Complex.I * ((inner ℝ η x - t * ‖η‖ : ℝ): ℂ)) *
          (((t * ‖η‖) ^ (1 / 2 - a) * ψR η: ℝ): ℂ)
    let eRem: Space (m + 1) → ℂ := fun η =>
      if h_76 R (R / 8) B η = 0 then 0 else
        phase * ((Gamma a * (G a ((π * (t * ‖η‖))^2) -
          π ^ (-a) * (t * ‖η‖) ^ (1 / 2 - a) * Real.cos (2 * π * (t * ‖η‖) - π * a / 2 + π / 4)) * ψR η: ℝ): ℂ) *
          Complex.exp (2 * π * Complex.I * ((inner ℝ η x: ℝ): ℂ))
    phase * (𝐞 (inner ℝ ξ x) • ((h_49 (m + 1) α (t * ‖ξ‖): ℂ) * h_76 R (R / 8) B ξ)) =
      ePlus ξ + eMinus ξ + eRem ξ := by
  intro a phase ψR ePlus eMinus eRem
  have hknapp_eq: h_76 R (R / 8) B ξ = (ψR ξ: ℂ) := by
    unfold h_76 ψR
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi: i.val = 0 <;> simp [hi]
  by_cases h0: h_76 R (R / 8) B ξ = 0
  · simp [h0,ePlus,eMinus,eRem]
  · simp only [ePlus,eMinus,eRem,if_neg h0]
    have hsgn: (if 0 < Gamma a then (1: ℝ) else -1) * Gamma a = |Gamma a| := by
      split_ifs with h
      · rw [one_mul,abs_of_pos h]
      · rw [neg_one_mul,abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hGa)]
    have he_char: (𝐞 (inner ℝ ξ x): ℂ) = Complex.exp (2 * π * Complex.I * ((inner ℝ ξ x: ℝ): ℂ)) := by
      rw [Real.fourierChar_apply]; congr 1; push_cast; ring
    have hcos_def: (Real.cos (2 * π * (t * ‖ξ‖) - π * a / 2 + π / 4): ℂ) =
        (Complex.exp (Complex.I * ((2 * π * (t * ‖ξ‖): ℝ): ℂ)) *
          Complex.exp (-Complex.I * ((π * a / 2 - π / 4: ℝ): ℂ)) +
        Complex.exp (-Complex.I * ((2 * π * (t * ‖ξ‖): ℝ): ℂ)) *
          Complex.exp (Complex.I * ((π * a / 2 - π / 4: ℝ): ℂ))) / 2 := by
      rw [Complex.ofReal_cos,Complex.cos, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; congr 1 <;> (congr 1; push_cast; ring)
    have hGsplit: (h_49 (m + 1) α (t * ‖ξ‖): ℂ) =
        ((Gamma a * π ^ (-a) * (t * ‖ξ‖) ^ (1 / 2 - a): ℝ): ℂ) *
          (Real.cos (2 * π * (t * ‖ξ‖) - π * a / 2 + π / 4): ℂ) +
        ((Gamma a * (G a ((π * (t * ‖ξ‖))^2) -
          π ^ (-a) * (t * ‖ξ‖) ^ (1 / 2 - a) * Real.cos (2 * π * (t * ‖ξ‖) - π * a / 2 + π / 4)): ℝ): ℂ) := by
      unfold h_49; dsimp [a]; push_cast; ring
    have he_plus: Complex.exp (2 * π * Complex.I * ((inner ℝ ξ x: ℝ): ℂ)) *
        Complex.exp (Complex.I * ((2 * π * (t * ‖ξ‖): ℝ): ℂ)) =
        Complex.exp (2 * π * Complex.I * ((inner ℝ ξ x + t * ‖ξ‖ : ℝ): ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he_minus: Complex.exp (2 * π * Complex.I * ((inner ℝ ξ x: ℝ): ℂ)) *
        Complex.exp (-Complex.I * ((2 * π * (t * ‖ξ‖): ℝ): ℂ)) =
        Complex.exp (2 * π * Complex.I * ((inner ℝ ξ x - t * ‖ξ‖ : ℝ): ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hph_cancel: Complex.exp (Complex.I * ((π * a / 2 - π / 4: ℝ): ℂ)) *
        Complex.exp (-Complex.I * ((π * a / 2 - π / 4: ℝ): ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [hknapp_eq,Circle.smul_def,smul_eq_mul,he_char,hGsplit,hcos_def]
    have hph_Ga: phase * (Gamma a: ℂ) * Complex.exp (-Complex.I * ((π * a / 2 - π / 4: ℝ): ℂ)) =
        ((|Gamma a| : ℝ): ℂ) := by
      dsimp [phase]
      calc ((if 0 < Gamma a then (1: ℝ) else -1: ℝ): ℂ) *
            Complex.exp (Complex.I * ((π * a / 2 - π / 4: ℝ): ℂ)) * (Gamma a: ℂ) *
            Complex.exp (-Complex.I * ((π * a / 2 - π / 4: ℝ): ℂ))
          = (((if 0 < Gamma a then (1: ℝ) else -1) * Gamma a: ℝ): ℂ) *
            (Complex.exp (Complex.I * ((π * a / 2 - π / 4: ℝ): ℂ)) *
              Complex.exp (-Complex.I * ((π * a / 2 - π / 4: ℝ): ℂ))) := by push_cast; ring
        _ = ((|Gamma a| : ℝ): ℂ) := by rw [hsgn,hph_cancel,mul_one]
    have hstep: phase * (Complex.exp (2 * π * Complex.I * ((inner ℝ ξ x: ℝ): ℂ)) *
        ((((Gamma a * π ^ (-a) * (t * ‖ξ‖) ^ (1 / 2 - a): ℝ): ℂ) *
          ((Complex.exp (Complex.I * ((2 * π * (t * ‖ξ‖): ℝ): ℂ)) *
            Complex.exp (-Complex.I * ((π * a / 2 - π / 4: ℝ): ℂ)) +
          Complex.exp (-Complex.I * ((2 * π * (t * ‖ξ‖): ℝ): ℂ)) *
            Complex.exp (Complex.I * ((π * a / 2 - π / 4: ℝ): ℂ))) / 2) +
          ((Gamma a * (G a ((π * (t * ‖ξ‖))^2) -
            π ^ (-a) * (t * ‖ξ‖) ^ (1 / 2 - a) * Real.cos (2 * π * (t * ‖ξ‖) - π * a / 2 + π / 4)): ℝ): ℂ)) *
          (ψR ξ: ℂ))) =
        (phase * (Gamma a: ℂ) * Complex.exp (-Complex.I * ((π * a / 2 - π / 4: ℝ): ℂ))) *
          (((π ^ (-a) / 2 * (t * ‖ξ‖) ^ (1 / 2 - a) * ψR ξ: ℝ): ℂ) *
            (Complex.exp (2 * π * Complex.I * ((inner ℝ ξ x: ℝ): ℂ)) *
              Complex.exp (Complex.I * ((2 * π * (t * ‖ξ‖): ℝ): ℂ)))) +
        phase * ((Gamma a * π ^ (-a) / 2: ℝ): ℂ) *
          Complex.exp (Complex.I * ((π * a / 2 - π / 4: ℝ): ℂ)) *
          (Complex.exp (2 * π * Complex.I * ((inner ℝ ξ x: ℝ): ℂ)) *
            Complex.exp (-Complex.I * ((2 * π * (t * ‖ξ‖): ℝ): ℂ))) *
          (((t * ‖ξ‖) ^ (1 / 2 - a) * ψR ξ: ℝ): ℂ) +
        phase * ((Gamma a * (G a ((π * (t * ‖ξ‖))^2) -
          π ^ (-a) * (t * ‖ξ‖) ^ (1 / 2 - a) * Real.cos (2 * π * (t * ‖ξ‖) - π * a / 2 + π / 4)) * ψR ξ: ℝ): ℂ) *
          Complex.exp (2 * π * Complex.I * ((inner ℝ ξ x: ℝ): ℂ)) := by push_cast; ring
    rw [hstep,hph_Ga,he_plus,he_minus]; push_cast; ring
private lemma h_89 {m: ℕ} {R B: ℝ} (hRpos: 0 < R) (hB: 0 < B) :
    let ψR: Space (m + 1) → ℝ := fun ξ =>
      ∏ i: Fin (m + 1),if i.val = 0 then h_65 ((ξ i + R) / (R / 8)) else h_65 (ξ i / B)
    Integrable ψR volume ∧ ∫ ξ: Space (m + 1),ψR ξ = (R / 8) * B ^ m * (∫ u: ℝ,h_65 u) ^ (m + 1) := by
  intro ψR
  have hA: 0 < R / 8 := by positivity
  have hknapp_eq: ∀ ξ,h_76 R (R / 8) B ξ = (ψR ξ: ℂ) := fun ξ => by
    unfold h_76 ψR
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi: i.val = 0 <;> simp [hi]
  have h1: Integrable (fun ξ => (ψR ξ: ℂ)) volume :=
    (h_79 R (R / 8) B hA hB).integrable.congr (Eventually.of_forall fun ξ => hknapp_eq ξ)
  have hψ_int: Integrable ψR volume := by simpa using Complex.reCLM.integrable_comp h1
  refine ⟨hψ_int, ?_⟩
  let Iφ: ℝ := ∫ u: ℝ,h_65 u
  have hb_int: Integrable h_65 volume :=
    h_66.continuous.integrable_of_hasCompactSupport h_71
  have hb_ofReal: ∫ v: ℝ, (h_65 v: ℂ) = (Iφ: ℂ) := Complex.ofRealCLM.integral_comp_comm hb_int
  have hC: ∫ ξ: Space (m + 1), (ψR ξ: ℂ) = ((R / 8) * B ^ m * Iφ ^ (m + 1): ℝ) := by
    have hprod: (fun ξ: Space (m + 1) => (ψR ξ: ℂ)) = fun ξ =>
        ∏ i: Fin (m + 1),if i.val = 0 then (h_65 ((ξ i + R) / (R / 8)): ℂ) else (h_65 (ξ i / B): ℂ) := by
      ext ξ; rw [← hknapp_eq]; rfl
    rw [hprod,h_56 (fun i u => if i.val = 0 then (h_65 ((u + R) / (R / 8)): ℂ) else (h_65 (u / B): ℂ)),
      Fin.prod_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte,Fin.val_succ,Nat.succ_ne_zero]
    have h0: ∫ u: ℝ, (h_65 ((u + R) / (R / 8)): ℂ) = ((R / 8) * Iφ: ℝ) := by
      rw [integral_add_right_eq_self (fun u: ℝ => (h_65 (u / (R / 8)): ℂ)) R]
      have hc := Measure.integral_comp_mul_left (fun u: ℝ => (h_65 (u / (R / 8)): ℂ)) (R / 8)
      rw [abs_of_pos (inv_pos.mpr hA)] at hc
      simp only [mul_div_cancel_left₀ _ hA.ne'] at hc
      have h1': ∫ u: ℝ, (h_65 (u / (R / 8)): ℂ) = ((R / 8: ℝ): ℂ) * ∫ v: ℝ, (h_65 v: ℂ) := by
        rw [hc,Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,mul_inv_cancel₀ hA.ne',
          Complex.ofReal_one,one_mul]
      rw [h1',hb_ofReal]; push_cast; rfl
    have hj: ∫ u: ℝ, (h_65 (u / B): ℂ) = (B * Iφ: ℝ) := by
      have hc := Measure.integral_comp_mul_left (fun u: ℝ => (h_65 (u / B): ℂ)) B
      rw [abs_of_pos (inv_pos.mpr hB)] at hc
      simp only [mul_div_cancel_left₀ _ hB.ne'] at hc
      have h1': ∫ u: ℝ, (h_65 (u / B): ℂ) = (B: ℂ) * ∫ v: ℝ, (h_65 v: ℂ) := by
        rw [hc,Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,mul_inv_cancel₀ hB.ne',
          Complex.ofReal_one,one_mul]
      rw [h1',hb_ofReal]; push_cast; rfl
    simp only [h0,hj,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    push_cast; ring
  have hre := congrArg Complex.re hC
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ h1,Complex.ofReal_re] at hre
  simpa only [Complex.reCLM_apply,Complex.ofReal_re] using hre
lemma h_90 (n: ℕ) (hn: 2 ≤ n) (α: ℝ) (hGa: Gamma (α + (n: ℝ) / 2) ≠ 0) :
    let a: ℝ := α + (n: ℝ) / 2
    let phase: ℂ := ((if 0 < Gamma a then (1: ℝ) else -1: ℝ): ℂ) *
      Complex.exp (Complex.I * ((π * a / 2 - π / 4: ℝ): ℂ))
    ∃ R₀ c₀: ℝ,4 ≤ R₀ ∧ 0 < c₀ ∧
      ∀ (R B: ℝ),R₀ ≤ R → ∀ (_hRpos: 0 < R) (hB: 0 < B),B ≤ (1 / (20 * √(n: ℝ))) * √R →
        ∀ (t: ℝ),1 / 2 ≤ t → t ≤ 2 → ∀ (x: Space n),
          |x ⟨0,by omega⟩ - t| ≤ 1 / (100 * R) →
          (∀ i: Fin n,i.val ≠ 0 → |x i| ≤ 1 / (100 * (n: ℝ) * B)) →
          c₀ * R ^ (1 / 2 - a) * R * B ^ (n - 1) ≤
            (phase * h_50 α t (h_80 R (R / 8) B (by positivity) hB) x).re := by
  intro a phase
  obtain ⟨m,rfl⟩: ∃ m: ℕ,n = m + 1 := ⟨n - 1,by omega⟩
  have hm1: 1 ≤ m := by omega
  obtain ⟨C_hk,hC_hk,hHk⟩ := h_47 a
  obtain ⟨C_ar,hC_ar,hAR⟩ := h_84 a
  have hGa_pos: 0 < |Gamma a| := abs_pos.mpr hGa
  have hpi_a: 0 < π ^ (-a) := rpow_pos_of_pos pi_pos _
  let kMin: ℝ := min ((7 / 16: ℝ) ^ (1 / 2 - a)) ((5 / 2: ℝ) ^ (1 / 2 - a))
  let kErr: ℝ := max ((7 / 16: ℝ) ^ (-1 / 2 - a)) ((5 / 2: ℝ) ^ (-1 / 2 - a))
  have hkMin_pos: 0 < kMin := lt_min (rpow_pos_of_pos (by norm_num) _) (rpow_pos_of_pos (by norm_num) _)
  have hkErr_pos: 0 < kErr := lt_of_lt_of_le (rpow_pos_of_pos (by norm_num) _) (le_max_left _ _)
  let Iφ: ℝ := ∫ u: ℝ,h_65 u
  have hIφ_ge1: 1 ≤ Iφ := h_74
  let cMain: ℝ := |Gamma a| * π ^ (-a) / 4 * kMin * (1 / 8)
  have hcMain_pos: 0 < cMain := by dsimp [cMain]; positivity
  let cErr: ℝ := |Gamma a| * (π ^ (-a) / 2 * C_ar * (2: ℝ) ^ m + C_hk * kErr * (1 / 4) * (2: ℝ) ^ m)
  have hcErr_nn: 0 ≤ cErr := by dsimp [cErr]; positivity
  let R₀: ℝ := max 4 (2 * cErr / cMain + 1)
  refine ⟨R₀,cMain / 2,le_max_left _ _,half_pos hcMain_pos, ?_⟩
  intro R B hR hRpos hB hBR t ht1 ht2 x hx0 hxi
  have hR4: 4 ≤ R := (le_max_left _ _).trans hR
  have hA: 0 < R / 8 := by positivity
  unfold h_50
  rw [h_81 R (R / 8) B hA hB,Real.fourierInv_eq]
  have hsupp := fun (ξ: Space (m + 1)) hne => h_85 hRpos hB ξ hne
  have hξ_geom := fun (ξ: Space (m + 1)) hne => h_86 hR4 hB hBR ht1 ht2 x hx0 hxi ξ hne
  let ψR: Space (m + 1) → ℝ := fun ξ =>
    ∏ i: Fin (m + 1),if i.val = 0 then h_65 ((ξ i + R) / (R / 8)) else h_65 (ξ i / B)
  have hknapp_eq: ∀ ξ,h_76 R (R / 8) B ξ = (ψR ξ: ℂ) := fun ξ => by
    unfold h_76 ψR
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi: i.val = 0 <;> simp [hi]
  have hψR_nn: ∀ ξ,0 ≤ ψR ξ := fun ξ => Finset.prod_nonneg fun i _ => by
    by_cases hi: i.val = 0 <;> simp [hi,h_67]
  have hψR_le1: ∀ ξ,ψR ξ ≤ 1 := fun ξ => Finset.prod_le_one (fun i _ => by
    by_cases hi: i.val = 0 <;> simp [hi,h_67]) (fun i _ => by
    by_cases hi: i.val = 0 <;> simp [hi,h_68])
  let ePlus: Space (m + 1) → ℂ := fun ξ =>
    if h_76 R (R / 8) B ξ = 0 then 0 else
      ((|Gamma a| * π ^ (-a) / 2 * (t * ‖ξ‖) ^ (1 / 2 - a) * ψR ξ: ℝ): ℂ) *
        Complex.exp (2 * π * Complex.I * ((inner ℝ ξ x + t * ‖ξ‖ : ℝ): ℂ))
  let eMinus: Space (m + 1) → ℂ := fun ξ =>
    if h_76 R (R / 8) B ξ = 0 then 0 else
      phase * ((Gamma a * π ^ (-a) / 2: ℝ): ℂ) *
        Complex.exp (Complex.I * ((π * a / 2 - π / 4: ℝ): ℂ)) *
        Complex.exp (2 * π * Complex.I * ((inner ℝ ξ x - t * ‖ξ‖ : ℝ): ℂ)) *
        (((t * ‖ξ‖) ^ (1 / 2 - a) * ψR ξ: ℝ): ℂ)
  let eRem: Space (m + 1) → ℂ := fun ξ =>
    if h_76 R (R / 8) B ξ = 0 then 0 else
      phase * ((Gamma a * (G a ((π * (t * ‖ξ‖))^2) -
        π ^ (-a) * (t * ‖ξ‖) ^ (1 / 2 - a) * Real.cos (2 * π * (t * ‖ξ‖) - π * a / 2 + π / 4)) * ψR ξ: ℝ): ℂ) *
        Complex.exp (2 * π * Complex.I * ((inner ℝ ξ x: ℝ): ℂ))
  have hpointwise: ∀ ξ: Space (m + 1),
      phase * (𝐞 (inner ℝ ξ x) • ((h_49 (m + 1) α (t * ‖ξ‖): ℂ) * h_76 R (R / 8) B ξ)) =
        ePlus ξ + eMinus ξ + eRem ξ := fun ξ => h_88 hGa x ξ
  let box: Set (Space (m + 1)) :=
    {ξ | ξ 0 ∈ Icc (-9 * R / 8) (-7 * R / 8) ∧ ∀ j: Fin m,ξ j.succ ∈ Icc (-B) B}
  have hbox_meas: MeasurableSet box := by
    have h0: MeasurableSet {ξ: Space (m + 1) | ξ 0 ∈ Icc (-9 * R / 8) (-7 * R / 8)} :=
      measurableSet_Icc.preimage (EuclideanSpace.proj (0: Fin (m + 1))).continuous.measurable
    have hj: MeasurableSet {ξ: Space (m + 1) | ∀ j: Fin m,ξ j.succ ∈ Icc (-B) B} := by
      rw [show {ξ: Space (m + 1) | ∀ j: Fin m,ξ j.succ ∈ Icc (-B) B} =
          ⋂ j: Fin m, {ξ: Space (m + 1) | ξ j.succ ∈ Icc (-B) B} by ext; simp]
      exact MeasurableSet.iInter fun j =>
        measurableSet_Icc.preimage (EuclideanSpace.proj j.succ).continuous.measurable
    exact h0.inter hj
  have hbox_vol: volume box = ofReal ((R / 4) * (2 * B) ^ m) := by
    have hbox_eq: box = {ξ: Space (m + 1) | ∀ i: Fin (m + 1),
        ξ i ∈ Icc (if i.val = 0 then -9 * R / 8 else -B) (if i.val = 0 then -7 * R / 8 else B)} := by
      ext ξ; simp only [box,Set.mem_ofPred_eq,Fin.forall_fin_succ,Fin.val_zero, ↓reduceIte,
        Fin.val_succ,Nat.succ_ne_zero]
    rw [hbox_eq,h_60 _ _ (fun i => by by_cases hi: i.val = 0 <;> simp [hi] <;> linarith),
      Fin.prod_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte,Fin.val_succ,Nat.succ_ne_zero,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin]
    congr 1; ring
  have hbox_fin: volume box < ⊤ := by rw [hbox_vol]; exact ENNReal.ofReal_lt_top
  have hbox_int_bound: ∀ (F: Space (m + 1) → ℂ) (M: ℝ),0 ≤ M →
      (∀ ξ,ξ ∉ box → F ξ = 0) → (∀ ξ ∈ box, ‖F ξ‖ ≤ M) → AEStronglyMeasurable F volume →
      Integrable F volume ∧ ‖∫ ξ,F ξ‖ ≤ M * ((R / 4) * (2 * B) ^ m) := by
    intro F M hM hzero hbound hmeas
    have hint: Integrable F volume := by
      have h1: IntegrableOn (fun _: Space (m + 1) => M) box volume :=
        integrableOn_const hbox_fin.ne
      refine ((integrable_indicator_iff hbox_meas).mpr h1).mono' hmeas (Eventually.of_forall fun ξ => ?_)
      by_cases hξ: ξ ∈ box
      · rw [Set.indicator_of_mem hξ]; exact hbound ξ hξ
      · rw [Set.indicator_of_notMem hξ,hzero ξ hξ,norm_zero]
    refine ⟨hint, ?_⟩
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    have h1 := norm_setIntegral_le_of_norm_le_const hbox_fin (fun ξ hξ => hbound ξ hξ)
    rw [Measure.real,hbox_vol,ENNReal.toReal_ofReal (by positivity)] at h1
    simpa [mul_comm] using h1
  have hsupp_box: ∀ ξ,h_76 R (R / 8) B ξ ≠ 0 → ξ ∈ box := hsupp
  have hne_meas: MeasurableSet {ξ: Space (m + 1) | h_76 R (R / 8) B ξ = 0} :=
    (isClosed_singleton.preimage (h_77 R (R / 8) B).continuous).measurableSet
  have hψR_cont: Continuous ψR := by
    unfold ψR
    refine continuous_finsetProd _ fun i _ => ?_
    by_cases hi: i.val = 0
    · simp only [if_pos hi]
      exact h_66.continuous.comp
        (((EuclideanSpace.proj i).continuous.add continuous_const).div_const _)
    · simp only [if_neg hi]
      exact h_66.continuous.comp ((EuclideanSpace.proj i).continuous.div_const _)
  have heRem_bound: ∀ ξ ∈ box, ‖eRem ξ‖ ≤ |Gamma a| * C_hk * kErr * R ^ (-1 / 2 - a) := by
    intro ξ _
    by_cases h0: h_76 R (R / 8) B ξ = 0
    · simp only [eRem,if_pos h0,norm_zero]; positivity
    · simp only [eRem,if_neg h0]
      have hg := hξ_geom ξ h0
      have hph1: ‖phase‖ = 1 := by
        dsimp [phase]; rw [norm_mul,Complex.norm_real,norm_eq_abs,Complex.norm_exp]
        have: |if 0 < Gamma a then (1: ℝ) else -1| = 1 := by split_ifs <;> norm_num
        simp [this]
      have hexp1: ‖Complex.exp (2 * π * Complex.I * ((inner ℝ ξ x: ℝ): ℂ))‖ = 1 := by
        rw [Complex.norm_exp,show (2 * π * Complex.I * ((inner ℝ ξ x: ℝ): ℂ)).re = 0 by rw [show 2 * π * Complex.I * ((inner ℝ ξ x: ℝ): ℂ) = ((2 * π * inner ℝ ξ x: ℝ): ℂ) * Complex.I by push_cast; ring]; simp]; simp
      rw [norm_mul,norm_mul,hph1,one_mul,hexp1,mul_one,Complex.norm_real,norm_eq_abs,
        abs_mul,abs_mul,abs_of_nonneg (hψR_nn ξ)]
      have hhk := hHk (t * ‖ξ‖) hg.2.2.2.2.2.1
      have hpow: (t * ‖ξ‖) ^ (-1 / 2 - a) ≤ kErr * R ^ (-1 / 2 - a) := by
        have hdiv: (t * ‖ξ‖) / R ∈ Icc (7 / 16: ℝ) (5 / 2) :=
          ⟨(le_div_iff₀ hRpos).mpr (by linarith [hg.2.2.2.1]), (div_le_iff₀ hRpos).mpr (by linarith [hg.2.2.2.2.1])⟩
        rw [show (t * ‖ξ‖) ^ (-1 / 2 - a) = ((t * ‖ξ‖) / R) ^ (-1 / 2 - a) * R ^ (-1 / 2 - a) by
          rw [← Real.mul_rpow (by positivity) hRpos.le,div_mul_cancel₀ _ hRpos.ne']]
        refine mul_le_mul_of_nonneg_right ?_ (rpow_pos_of_pos hRpos _).le
        by_cases hexp: 0 ≤ -1 / 2 - a
        · exact (rpow_le_rpow (by linarith [hdiv.1]) hdiv.2 hexp).trans (le_max_right _ _)
        · exact (rpow_le_rpow_of_nonpos (by norm_num) hdiv.1 (le_of_not_ge hexp)).trans (le_max_left _ _)
      calc |Gamma a| * |G a ((π * (t * ‖ξ‖))^2) - _| * ψR ξ
          ≤ |Gamma a| * (C_hk * (t * ‖ξ‖) ^ (-1 / 2 - a)) * 1 := by
            have := hψR_nn ξ; have := hψR_le1 ξ; gcongr
        _ ≤ |Gamma a| * (C_hk * (kErr * R ^ (-1 / 2 - a))) * 1 := by gcongr
        _ = |Gamma a| * C_hk * kErr * R ^ (-1 / 2 - a) := by ring
  have heRem_int_bd := hbox_int_bound eRem (|Gamma a| * C_hk * kErr * R ^ (-1 / 2 - a)) (by positivity)
    (fun ξ hξ => by simp [eRem,show h_76 R (R / 8) B ξ = 0 from by_contra fun h => hξ (hsupp_box ξ h)])
    heRem_bound
    (Measurable.ite hne_meas measurable_const (by
      refine (measurable_const.mul (Complex.continuous_ofReal.measurable.comp ?_)).mul ?_
      · exact ((measurable_const.mul (((h_7 a).comp ((continuous_const.mul (continuous_const.mul continuous_norm)).pow 2)).measurable.sub
          ((measurable_const.mul ((continuous_const.mul continuous_norm).measurable.pow_const _)).mul
            (Real.continuous_cos.measurable.comp (by fun_prop))))).mul hψR_cont.measurable)
      · exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_id.inner continuous_const)))).measurable) |>.aestronglyMeasurable)
  let kMax: ℝ := max ((7 / 16: ℝ) ^ (1 / 2 - a)) ((5 / 2: ℝ) ^ (1 / 2 - a))
  have hkMax_pos: 0 < kMax := lt_of_lt_of_le (rpow_pos_of_pos (by norm_num) _) (le_max_left _ _)
  have hePlus_int: Integrable ePlus volume := (hbox_int_bound ePlus
    (|Gamma a| * π ^ (-a) / 2 * kMax * R ^ (1 / 2 - a)) (by positivity)
    (fun ξ hξ => by simp [ePlus,show h_76 R (R / 8) B ξ = 0 from by_contra fun h => hξ (hsupp_box ξ h)])
    (fun ξ _ => by
      by_cases h0: h_76 R (R / 8) B ξ = 0
      · simp only [ePlus,if_pos h0,norm_zero]; positivity
      · simp only [ePlus,if_neg h0]
        have hg := hξ_geom ξ h0
        have hexp1: ‖Complex.exp (2 * π * Complex.I * ((inner ℝ ξ x + t * ‖ξ‖ : ℝ): ℂ))‖ = 1 := by
          rw [Complex.norm_exp,show (2 * π * Complex.I * ((inner ℝ ξ x + t * ‖ξ‖ : ℝ): ℂ)).re = 0 by rw [show 2 * π * Complex.I * ((inner ℝ ξ x + t * ‖ξ‖ : ℝ): ℂ) = ((2 * π * (inner ℝ ξ x + t * ‖ξ‖): ℝ): ℂ) * Complex.I by push_cast; ring]; simp]; simp
        rw [norm_mul,hexp1,mul_one,Complex.norm_real,norm_eq_abs,
          abs_of_nonneg (by have := rpow_pos_of_pos (by linarith [hg.2.2.2.1]) (1 / 2 - a); have := hψR_nn ξ; positivity)]
        have hpow: (t * ‖ξ‖) ^ (1 / 2 - a) ≤ kMax * R ^ (1 / 2 - a) := by
          have hdiv: (t * ‖ξ‖) / R ∈ Icc (7 / 16: ℝ) (5 / 2) :=
            ⟨(le_div_iff₀ hRpos).mpr (by linarith [hg.2.2.2.1]), (div_le_iff₀ hRpos).mpr (by linarith [hg.2.2.2.2.1])⟩
          rw [show (t * ‖ξ‖) ^ (1 / 2 - a) = ((t * ‖ξ‖) / R) ^ (1 / 2 - a) * R ^ (1 / 2 - a) by
            rw [← Real.mul_rpow (by positivity) hRpos.le,div_mul_cancel₀ _ hRpos.ne']]
          refine mul_le_mul_of_nonneg_right ?_ (rpow_pos_of_pos hRpos _).le
          by_cases hexp: 0 ≤ 1 / 2 - a
          · exact (rpow_le_rpow (by linarith [hdiv.1]) hdiv.2 hexp).trans (le_max_right _ _)
          · exact (rpow_le_rpow_of_nonpos (by norm_num) hdiv.1 (le_of_not_ge hexp)).trans (le_max_left _ _)
        calc |Gamma a| * π ^ (-a) / 2 * (t * ‖ξ‖) ^ (1 / 2 - a) * ψR ξ
            ≤ |Gamma a| * π ^ (-a) / 2 * (kMax * R ^ (1 / 2 - a)) * 1 := by
              have := hψR_nn ξ; have := hψR_le1 ξ; gcongr
          _ = |Gamma a| * π ^ (-a) / 2 * kMax * R ^ (1 / 2 - a) := by ring)
    (Measurable.ite hne_meas measurable_const
      ((Complex.continuous_ofReal.measurable.comp
        ((measurable_const.mul ((continuous_const.mul continuous_norm).measurable.pow_const _)).mul hψR_cont.measurable)).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_id.inner continuous_const).add (continuous_const.mul continuous_norm))))).measurable)
      |>.aestronglyMeasurable)).1
  have hePlus_re_lb: cMain * R ^ (1 / 2 - a) * R * B ^ m ≤ (∫ ξ,ePlus ξ).re := by
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hePlus_int]
    obtain ⟨hψ_int,hψ_val⟩ := h_89 (m := m) hRpos hB
    have hpt: ∀ ξ: Space (m + 1),
        (|Gamma a| * π ^ (-a) / 4 * kMin * R ^ (1 / 2 - a)) * ψR ξ ≤ Complex.reCLM (ePlus ξ) := by
      intro ξ
      simp only [Complex.reCLM_apply]
      by_cases h0: h_76 R (R / 8) B ξ = 0
      · have hψ0: ψR ξ = 0 := Complex.ofReal_eq_zero.mp (by rw [← hknapp_eq]; exact h0)
        simp [ePlus,h0,hψ0]
      · simp only [ePlus,if_neg h0]
        have hg := hξ_geom ξ h0
        have hre: (((|Gamma a| * π ^ (-a) / 2 * (t * ‖ξ‖) ^ (1 / 2 - a) * ψR ξ: ℝ): ℂ) *
            Complex.exp (2 * π * Complex.I * ((inner ℝ ξ x + t * ‖ξ‖ : ℝ): ℂ))).re =
            (|Gamma a| * π ^ (-a) / 2 * (t * ‖ξ‖) ^ (1 / 2 - a) * ψR ξ) *
              Real.cos (2 * π * (inner ℝ ξ x + t * ‖ξ‖)) := by
          rw [show 2 * π * Complex.I * ((inner ℝ ξ x + t * ‖ξ‖ : ℝ): ℂ) =
            ((2 * π * (inner ℝ ξ x + t * ‖ξ‖): ℝ): ℂ) * Complex.I by push_cast; ring,
            Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,
            Complex.add_im,Complex.I_re,Complex.I_im]; ring
        rw [hre]
        have hcos_half: 1 / 2 ≤ Real.cos (2 * π * (inner ℝ ξ x + t * ‖ξ‖)) := by
          have h1: 1 - (2 * π * (inner ℝ ξ x + t * ‖ξ‖))^2 / 2 ≤
              Real.cos (2 * π * (inner ℝ ξ x + t * ‖ξ‖)) := Real.one_sub_sq_div_two_le_cos
          have h2: (2 * π * (inner ℝ ξ x + t * ‖ξ‖))^2 ≤ (1 / 4)^2 := by
            nlinarith [sq_abs (2 * π * (inner ℝ ξ x + t * ‖ξ‖)),abs_nonneg (2 * π * (inner ℝ ξ x + t * ‖ξ‖)),hg.2.2.2.2.2.2]
          linarith
        have hpow_ge: kMin * R ^ (1 / 2 - a) ≤ (t * ‖ξ‖) ^ (1 / 2 - a) := by
          have hdiv: (t * ‖ξ‖) / R ∈ Icc (7 / 16: ℝ) (5 / 2) :=
            ⟨(le_div_iff₀ hRpos).mpr (by linarith [hg.2.2.2.1]), (div_le_iff₀ hRpos).mpr (by linarith [hg.2.2.2.2.1])⟩
          rw [show (t * ‖ξ‖) ^ (1 / 2 - a) = ((t * ‖ξ‖) / R) ^ (1 / 2 - a) * R ^ (1 / 2 - a) by
            rw [← Real.mul_rpow (by positivity) hRpos.le,div_mul_cancel₀ _ hRpos.ne']]
          refine mul_le_mul_of_nonneg_right ?_ (rpow_pos_of_pos hRpos _).le
          by_cases hexp: 0 ≤ 1 / 2 - a
          · exact (min_le_left _ _).trans (rpow_le_rpow (by norm_num) hdiv.1 hexp)
          · exact (min_le_right _ _).trans (rpow_le_rpow_of_nonpos (by linarith [hdiv.1]) hdiv.2 (le_of_not_ge hexp))
        have hψnn: 0 ≤ ψR ξ := hψR_nn ξ
        have hrnn: 0 ≤ (t * ‖ξ‖) ^ (1 / 2 - a) := (rpow_pos_of_pos (by linarith [hg.2.2.2.1]) _).le
        calc |Gamma a| * π ^ (-a) / 4 * kMin * R ^ (1 / 2 - a) * ψR ξ
            = |Gamma a| * π ^ (-a) / 2 * (kMin * R ^ (1 / 2 - a)) * ψR ξ * (1 / 2) := by ring
          _ ≤ |Gamma a| * π ^ (-a) / 2 * (t * ‖ξ‖) ^ (1 / 2 - a) * ψR ξ *
                Real.cos (2 * π * (inner ℝ ξ x + t * ‖ξ‖)) := by gcongr
    have hmono := integral_mono (hψ_int.const_mul _) (Complex.reCLM.integrable_comp hePlus_int) hpt
    rw [integral_const_mul,hψ_val] at hmono
    have hIpow: (1: ℝ) ≤ Iφ ^ (m + 1) := one_le_pow₀ hIφ_ge1
    calc cMain * R ^ (1 / 2 - a) * R * B ^ m
        = |Gamma a| * π ^ (-a) / 4 * kMin * R ^ (1 / 2 - a) * ((R / 8) * B ^ m * 1) := by
          dsimp [cMain]; ring
      _ ≤ |Gamma a| * π ^ (-a) / 4 * kMin * R ^ (1 / 2 - a) * ((R / 8) * B ^ m * Iφ ^ (m + 1)) := by
          gcongr
      _ ≤ ∫ ξ,Complex.reCLM (ePlus ξ) := hmono
  have heMinus_int: Integrable eMinus volume := (hbox_int_bound eMinus
    (|Gamma a| * π ^ (-a) / 2 * kMax * R ^ (1 / 2 - a)) (by positivity)
    (fun ξ hξ => by simp [eMinus,show h_76 R (R / 8) B ξ = 0 from by_contra fun h => hξ (hsupp_box ξ h)])
    (fun ξ _ => by
      by_cases h0: h_76 R (R / 8) B ξ = 0
      · simp only [eMinus,if_pos h0,norm_zero]; positivity
      · simp only [eMinus,if_neg h0]
        have hg := hξ_geom ξ h0
        have hph1: ‖phase‖ = 1 := by
          dsimp [phase]; rw [norm_mul,Complex.norm_real,norm_eq_abs,Complex.norm_exp]
          have: |if 0 < Gamma a then (1: ℝ) else -1| = 1 := by split_ifs <;> norm_num
          simp [this]
        have he1: ‖Complex.exp (Complex.I * ((π * a / 2 - π / 4: ℝ): ℂ))‖ = 1 := by
          rw [Complex.norm_exp]; simp
        have he2: ‖Complex.exp (2 * π * Complex.I * ((inner ℝ ξ x - t * ‖ξ‖ : ℝ): ℂ))‖ = 1 := by
          rw [Complex.norm_exp,show (2 * π * Complex.I * ((inner ℝ ξ x - t * ‖ξ‖ : ℝ): ℂ)).re = 0 by rw [show 2 * π * Complex.I * ((inner ℝ ξ x - t * ‖ξ‖ : ℝ): ℂ) = ((2 * π * (inner ℝ ξ x - t * ‖ξ‖): ℝ): ℂ) * Complex.I by push_cast; ring]; simp]; simp
        rw [norm_mul,norm_mul,norm_mul,norm_mul,hph1,one_mul,he1,mul_one,he2,mul_one,
          Complex.norm_real,Complex.norm_real,norm_eq_abs,norm_eq_abs,
          abs_div,abs_mul,abs_of_pos (by norm_num: (0: ℝ) < 2),abs_of_pos hpi_a,
          abs_of_nonneg (mul_nonneg (rpow_pos_of_pos (by linarith [hg.2.2.2.1]) _).le (hψR_nn ξ))]
        have hpow: (t * ‖ξ‖) ^ (1 / 2 - a) ≤ kMax * R ^ (1 / 2 - a) := by
          have hdiv: (t * ‖ξ‖) / R ∈ Icc (7 / 16: ℝ) (5 / 2) :=
            ⟨(le_div_iff₀ hRpos).mpr (by linarith [hg.2.2.2.1]), (div_le_iff₀ hRpos).mpr (by linarith [hg.2.2.2.2.1])⟩
          rw [show (t * ‖ξ‖) ^ (1 / 2 - a) = ((t * ‖ξ‖) / R) ^ (1 / 2 - a) * R ^ (1 / 2 - a) by
            rw [← Real.mul_rpow (by positivity) hRpos.le,div_mul_cancel₀ _ hRpos.ne']]
          refine mul_le_mul_of_nonneg_right ?_ (rpow_pos_of_pos hRpos _).le
          by_cases hexp: 0 ≤ 1 / 2 - a
          · exact (rpow_le_rpow (by linarith [hdiv.1]) hdiv.2 hexp).trans (le_max_right _ _)
          · exact (rpow_le_rpow_of_nonpos (by norm_num) hdiv.1 (le_of_not_ge hexp)).trans (le_max_left _ _)
        calc |Gamma a| * π ^ (-a) / 2 * ((t * ‖ξ‖) ^ (1 / 2 - a) * ψR ξ)
            ≤ |Gamma a| * π ^ (-a) / 2 * (kMax * R ^ (1 / 2 - a) * 1) := by
              have := hψR_nn ξ; have := hψR_le1 ξ; gcongr
          _ = |Gamma a| * π ^ (-a) / 2 * kMax * R ^ (1 / 2 - a) := by ring)
    (Measurable.ite hne_meas measurable_const
      ((((measurable_const.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_id.inner continuous_const).sub (continuous_const.mul continuous_norm))))).measurable)).mul
        (Complex.continuous_ofReal.measurable.comp
          (((continuous_const.mul continuous_norm).measurable.pow_const _).mul hψR_cont.measurable))))
      |>.aestronglyMeasurable)).1
  have heMinus_norm_le: ‖∫ ξ,eMinus ξ‖ ≤
      |Gamma a| * (π ^ (-a) / 2 * C_ar * (2: ℝ) ^ m) * R ^ (1 / 2 - a) * B ^ m :=
    h_87 hR4 hRpos hB hBR ht1 ht2 hGa hC_ar hAR x hx0 heMinus_int
  have hsum_int: phase * ∫ ξ: Space (m + 1),
      𝐞 (inner ℝ ξ x) • ((h_49 (m + 1) α (t * ‖ξ‖): ℂ) * h_76 R (R / 8) B ξ) =
      (∫ ξ,ePlus ξ) + (∫ ξ,eMinus ξ) + (∫ ξ,eRem ξ) := by
    have hePM: Integrable (fun ξ => ePlus ξ + eMinus ξ) volume := hePlus_int.add heMinus_int
    rw [← integral_const_mul, ← integral_add hePlus_int heMinus_int,
      ← integral_add hePM heRem_int_bd.1]
    exact integral_congr_ae (Eventually.of_forall hpointwise)
  rw [hsum_int,Complex.add_re,Complex.add_re]
  have hre_minus: |(∫ ξ,eMinus ξ).re| ≤
      |Gamma a| * (π ^ (-a) / 2 * C_ar * (2: ℝ) ^ m) * R ^ (1 / 2 - a) * B ^ m :=
    (Complex.abs_re_le_norm _).trans heMinus_norm_le
  have hre_rem: |(∫ ξ,eRem ξ).re| ≤
      |Gamma a| * (C_hk * kErr * (1 / 4) * (2: ℝ) ^ m) * R ^ (1 / 2 - a) * B ^ m := by
    have h1 := (Complex.abs_re_le_norm _).trans heRem_int_bd.2
    have hpow: R ^ (-1 / 2 - a) * R = R ^ (1 / 2 - a) := by
      rw [← rpow_add_one hRpos.ne',show (-1 / 2: ℝ) - a + 1 = 1 / 2 - a by ring]
    calc |(∫ ξ,eRem ξ).re|
        ≤ |Gamma a| * C_hk * kErr * R ^ (-1 / 2 - a) * (R / 4 * (2 * B) ^ m) := h1
      _ = |Gamma a| * (C_hk * kErr * (1 / 4) * (2: ℝ) ^ m) * (R ^ (-1 / 2 - a) * R) * B ^ m := by
          rw [mul_pow]; ring
      _ = |Gamma a| * (C_hk * kErr * (1 / 4) * (2: ℝ) ^ m) * R ^ (1 / 2 - a) * B ^ m := by rw [hpow]
  have hR_big: cErr ≤ (cMain / 2) * R := by
    have h1: 2 * cErr / cMain + 1 ≤ R := (le_max_right _ _).trans hR
    have h2: 2 * cErr / cMain ≤ R := by linarith only [h1]
    rw [div_le_iff₀ hcMain_pos] at h2
    linarith only [h2]
  have hBm_pos: 0 < R ^ (1 / 2 - a) * B ^ m := mul_pos (rpow_pos_of_pos hRpos _) (pow_pos hB m)
  have herr_sum: (∫ ξ,eMinus ξ).re + (∫ ξ,eRem ξ).re ≥ -((cMain / 2) * R ^ (1 / 2 - a) * R * B ^ m) := by
    have h1: -((∫ ξ,eMinus ξ).re + (∫ ξ,eRem ξ).re) ≤ cErr * R ^ (1 / 2 - a) * B ^ m := by
      have hm := (abs_le.mp hre_minus).1
      have hr' := (abs_le.mp hre_rem).1
      have hce: cErr * R ^ (1 / 2 - a) * B ^ m =
          |Gamma a| * (π ^ (-a) / 2 * C_ar * (2: ℝ) ^ m) * R ^ (1 / 2 - a) * B ^ m +
          |Gamma a| * (C_hk * kErr * (1 / 4) * (2: ℝ) ^ m) * R ^ (1 / 2 - a) * B ^ m := by
        dsimp [cErr]; ring
      linarith only [hm,hr',hce]
    have h2: cErr * (R ^ (1 / 2 - a) * B ^ m) ≤ ((cMain / 2) * R) * (R ^ (1 / 2 - a) * B ^ m) :=
      mul_le_mul_of_nonneg_right hR_big hBm_pos.le
    have h2a: cErr * R ^ (1 / 2 - a) * B ^ m = cErr * (R ^ (1 / 2 - a) * B ^ m) := by ring
    have h2b: ((cMain / 2) * R) * (R ^ (1 / 2 - a) * B ^ m) = (cMain / 2) * R ^ (1 / 2 - a) * R * B ^ m := by ring
    linarith only [h1,h2,h2a,h2b]
  have hgoal: cMain / 2 * R ^ (1 / 2 - a) * R * B ^ m ≤ (∫ ξ,ePlus ξ).re + (∫ ξ,eMinus ξ).re + (∫ ξ,eRem ξ).re := by
    linarith only [hePlus_re_lb,herr_sum]
  simpa [Nat.add_sub_cancel] using hgoal
lemma h_91 {n: ℕ} (α t: ℝ) (f: SchwartzMap (Space n) ℂ) :
    Integrable (fun ξ: Space n => (h_49 n α (t * ‖ξ‖): ℂ) * (𝓕 (f: Space n → ℂ)) ξ) volume := by
  let a: ℝ := α + (n: ℝ) / 2
  obtain ⟨CG,hCG,hG⟩ := h_48 a
  let M: ℕ := Nat.ceil (max (0: ℝ) (1 / 2 - a))
  have hM: max (0: ℝ) (1 / 2 - a) ≤ (M: ℝ) := Nat.le_ceil _
  let Ff: SchwartzMap (Space n) ℂ := 𝓕 f
  have hFf_int: Integrable (fun ξ: Space n => (1 + ‖ξ‖) ^ M * ‖Ff ξ‖) volume := by
    have h1: Integrable (fun ξ: Space n => (1: ℝ) * ‖Ff ξ‖) volume := by
      simpa using Ff.integrable.norm
    have h2: Integrable (fun ξ: Space n => ‖ξ‖ ^ M * ‖Ff ξ‖) volume := by
      simpa [norm_mul,norm_pow,norm_norm] using (SchwartzMap.integrable_pow_mul volume Ff M).norm
    refine ((h1.add h2).const_mul ((2: ℝ) ^ M)).mono' (by fun_prop) (Eventually.of_forall fun ξ => ?_)
    rw [norm_eq_abs,abs_of_nonneg (by positivity)]
    have hpow: (1 + ‖ξ‖) ^ M ≤ 2 ^ M * (1 + ‖ξ‖ ^ M) := by
      by_cases h: ‖ξ‖ ≤ 1
      · calc (1 + ‖ξ‖) ^ M ≤ (2: ℝ) ^ M := pow_le_pow_left₀ (by positivity) (by linarith) M
          _ ≤ 2 ^ M * (1 + ‖ξ‖ ^ M) := by nlinarith [pow_nonneg (norm_nonneg ξ) M,pow_pos (by norm_num: (0: ℝ) < 2) M]
      · push Not at h
        calc (1 + ‖ξ‖) ^ M ≤ (2 * ‖ξ‖) ^ M := pow_le_pow_left₀ (by positivity) (by linarith) M
          _ = 2 ^ M * ‖ξ‖ ^ M := mul_pow 2 ‖ξ‖ M
          _ ≤ 2 ^ M * (1 + ‖ξ‖ ^ M) := by nlinarith [pow_pos (by norm_num: (0: ℝ) < 2) M]
    calc (1 + ‖ξ‖) ^ M * ‖Ff ξ‖ ≤ 2 ^ M * (1 + ‖ξ‖ ^ M) * ‖Ff ξ‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = 2 ^ M * (1 * ‖Ff ξ‖ + ‖ξ‖ ^ M * ‖Ff ξ‖) := by ring
  let Ctot: ℝ := |Gamma a| * CG * (1 + |t|) ^ M
  refine (hFf_int.const_mul Ctot).mono' ?_ ?_
  · refine AEStronglyMeasurable.mul ?_ Ff.continuous.aestronglyMeasurable
    exact (Complex.continuous_ofReal.comp (continuous_const.mul ((h_7 a).comp
      ((continuous_const.mul (continuous_const.mul continuous_norm)).pow 2)))).aestronglyMeasurable
  · refine Eventually.of_forall fun ξ => ?_
    rw [norm_mul,Complex.norm_real,norm_eq_abs]
    have hGe: |h_49 n α (t * ‖ξ‖)| ≤ Ctot * (1 + ‖ξ‖) ^ M := by
      unfold h_49
      rw [abs_mul,show (π * (t * ‖ξ‖))^2 = (π * (|t| * ‖ξ‖))^2 by rw [mul_pow,mul_pow,mul_pow,mul_pow,sq_abs]]
      have hbd := hG (|t| * ‖ξ‖) (by positivity)
      have h1: (1 + |t| * ‖ξ‖) ^ (max (0: ℝ) (1 / 2 - a)) ≤ (1 + |t| * ‖ξ‖) ^ (M: ℝ) :=
        rpow_le_rpow_of_exponent_le (by linarith [mul_nonneg (abs_nonneg t) (norm_nonneg ξ)]) hM
      have h2: (1 + |t| * ‖ξ‖) ^ M ≤ (1 + |t|) ^ M * (1 + ‖ξ‖) ^ M := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by nlinarith [abs_nonneg t,norm_nonneg ξ]) M
      rw [rpow_natCast] at h1
      calc |Gamma a| * |G a ((π * (|t| * ‖ξ‖))^2)|
          ≤ |Gamma a| * (CG * (1 + |t| * ‖ξ‖) ^ (max (0: ℝ) (1 / 2 - a))) :=
            mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
        _ ≤ |Gamma a| * (CG * ((1 + |t|) ^ M * (1 + ‖ξ‖) ^ M)) := by
            gcongr; exact h1.trans h2
        _ = Ctot * (1 + ‖ξ‖) ^ M := by dsimp [Ctot]; ring
    have hFf_eq: 𝓕 (f: Space n → ℂ) ξ = Ff ξ := rfl
    rw [hFf_eq]
    calc |h_49 n α (t * ‖ξ‖)| * ‖Ff ξ‖ ≤ (Ctot * (1 + ‖ξ‖) ^ M) * ‖Ff ξ‖ :=
          mul_le_mul_of_nonneg_right hGe (norm_nonneg _)
      _ = Ctot * ((1 + ‖ξ‖) ^ M * ‖Ff ξ‖) := by ring
lemma h_92 {n: ℕ} (α t: ℝ) (c: ℂ) (f: SchwartzMap (Space n) ℂ) (x: Space n) :
    h_50 α t (c • f) x = c * h_50 α t f x := by
  unfold h_50
  rw [Real.fourierInv_eq,Real.fourierInv_eq, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  have hf: 𝓕 ((c • f: SchwartzMap (Space n) ℂ): Space n → ℂ) ξ = c * 𝓕 (f: Space n → ℂ) ξ := by
    have h1: 𝓕 (c • f: SchwartzMap (Space n) ℂ) = c • 𝓕 f := FourierTransform.fourier_smul c f
    have h2: (𝓕 (c • f: SchwartzMap (Space n) ℂ): SchwartzMap (Space n) ℂ) ξ =
        c * (𝓕 f: SchwartzMap (Space n) ℂ) ξ := by
      rw [h1]; rfl
    simpa only [SchwartzMap.fourier_coe] using h2
  dsimp only
  rw [hf]
  simp only [Circle.smul_def,smul_eq_mul]; ring
lemma h_93 {n: ℕ} {ι: Type*} (s: Finset ι) (α t: ℝ)
    (f: ι → SchwartzMap (Space n) ℂ) (x: Space n) :
    h_50 α t (∑ i ∈ s,f i) x = ∑ i ∈ s,h_50 α t (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [h_50,Real.fourierInv_eq,Real.fourier_eq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha, ← ih]
    set g: SchwartzMap (Space n) ℂ := ∑ i ∈ s,f i
    unfold h_50
    rw [Real.fourierInv_eq,Real.fourierInv_eq,Real.fourierInv_eq]
    have hi1: Integrable (fun ξ: Space n => 𝐞 (inner ℝ ξ x) •
        ((h_49 n α (t * ‖ξ‖): ℂ) * 𝓕 (f a: Space n → ℂ) ξ)) volume := by
      refine (h_91 α t (f a)).norm.mono' ?_ ?_
      · exact (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).aestronglyMeasurable.smul
          (h_91 α t (f a)).aestronglyMeasurable
      · exact Eventually.of_forall fun ξ => by rw [Circle.smul_def,smul_eq_mul,norm_mul,Circle.norm_coe,one_mul]
    have hi2: Integrable (fun ξ: Space n => 𝐞 (inner ℝ ξ x) •
        ((h_49 n α (t * ‖ξ‖): ℂ) * 𝓕 (g: Space n → ℂ) ξ)) volume := by
      refine (h_91 α t g).norm.mono' ?_ ?_
      · exact (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).aestronglyMeasurable.smul
          (h_91 α t g).aestronglyMeasurable
      · exact Eventually.of_forall fun ξ => by rw [Circle.smul_def,smul_eq_mul,norm_mul,Circle.norm_coe,one_mul]
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    have hadd: 𝓕 ((f a + g: SchwartzMap (Space n) ℂ): Space n → ℂ) ξ =
        𝓕 (f a: Space n → ℂ) ξ + 𝓕 (g: Space n → ℂ) ξ := by
      have h1: 𝓕 (f a + g: SchwartzMap (Space n) ℂ) = 𝓕 (f a) + 𝓕 g :=
        FourierTransform.fourier_add (f a) g
      have h2: (𝓕 (f a + g: SchwartzMap (Space n) ℂ): SchwartzMap (Space n) ℂ) ξ =
          (𝓕 (f a): SchwartzMap (Space n) ℂ) ξ + (𝓕 g: SchwartzMap (Space n) ℂ) ξ := by
        rw [h1]; rfl
      simpa only [SchwartzMap.fourier_coe] using h2
    dsimp only
    rw [hadd,mul_add,smul_add]
lemma h_94 :
    ∫⁻ u: ℝ,ofReal ((1 + |u|) ^ (-(2: ℝ))) ≤ ofReal 2 := by
  have h1: Integrable (fun u: ℝ => (1 + |u|) ^ (-(2: ℝ))) volume := by
    have hi: IntegrableOn (fun u: ℝ => (1 + u) ^ (-(2: ℝ))) (Ioi 0) volume := by
      have h2 := integrableOn_Ioi_rpow_of_lt (by norm_num: (-2: ℝ) < -1) zero_lt_one
      have h2i: Integrable ((Ioi (1: ℝ)).indicator (fun v: ℝ => v ^ (-(2: ℝ)))) volume :=
        (integrable_indicator_iff measurableSet_Ioi).mpr h2
      have h3i := h2i.comp_add_right 1
      rw [← integrable_indicator_iff measurableSet_Ioi]
      refine h3i.congr (Eventually.of_forall fun u => ?_)
      dsimp only
      by_cases hu: u ∈ Ioi (0: ℝ)
      · have hu1: u + 1 ∈ Ioi (1: ℝ) := by simp only [mem_Ioi] at hu ⊢; linarith
        rw [Set.indicator_of_mem hu,Set.indicator_of_mem hu1,add_comm u 1]
      · have hu1: u + 1 ∉ Ioi (1: ℝ) := by simp only [mem_Ioi] at hu ⊢; linarith
        rw [Set.indicator_of_notMem hu,Set.indicator_of_notMem hu1]
    have hneg: IntegrableOn (fun u: ℝ => (1 + |u|) ^ (-(2: ℝ))) (Iic 0) volume := by
      have hi_ind: Integrable ((Ioi (0: ℝ)).indicator (fun v: ℝ => (1 + v) ^ (-(2: ℝ)))) volume :=
        (integrable_indicator_iff measurableSet_Ioi).mpr hi
      have h3: IntegrableOn (fun u: ℝ => (1 + |u|) ^ (-(2: ℝ))) (Iio 0) volume := by
        rw [← integrable_indicator_iff measurableSet_Iio]
        refine hi_ind.comp_neg.congr (Eventually.of_forall fun u => ?_)
        by_cases hu: u ∈ Iio (0: ℝ)
        · have hneg': -u ∈ Ioi (0: ℝ) := by simp only [mem_Iio,mem_Ioi] at hu ⊢; linarith
          simp only [Set.indicator_of_mem hu,Set.indicator_of_mem hneg',abs_of_neg (show u < 0 from hu)]
        · have hneg': -u ∉ Ioi (0: ℝ) := by simp only [mem_Iio,mem_Ioi] at hu ⊢; linarith
          simp only [Set.indicator_of_notMem hu,Set.indicator_of_notMem hneg']
      exact h3.congr_set_ae Iio_ae_eq_Iic.symm
    have hpos: IntegrableOn (fun u: ℝ => (1 + |u|) ^ (-(2: ℝ))) (Ioi 0) volume :=
      IntegrableOn.congr_fun hi (fun u hu => by rw [abs_of_pos (show 0 < u from hu)]) measurableSet_Ioi
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0: ℝ))]
    exact hneg.union hpos
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (Eventually.of_forall fun u => by positivity)]
  refine ofReal_le_ofReal ?_
  have hval: ∫ u in Ioi (0: ℝ), (1 + u) ^ (-(2: ℝ)) = 1 := by
    have h2: ∫ v in Ioi (1: ℝ),v ^ (-(2: ℝ)) = 1 := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]; norm_num
    have hshift: ∫ u in Ioi (0: ℝ), (1 + u) ^ (-(2: ℝ)) = ∫ v in Ioi (1: ℝ),v ^ (-(2: ℝ)) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
        ← integral_add_right_eq_self ((Ioi (1: ℝ)).indicator (fun v: ℝ => v ^ (-(2: ℝ)))) 1]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only
      by_cases hu: u ∈ Ioi (0: ℝ)
      · have hu1: u + 1 ∈ Ioi (1: ℝ) := by simp only [mem_Ioi] at hu ⊢; linarith
        rw [Set.indicator_of_mem hu,Set.indicator_of_mem hu1,add_comm u 1]
      · have hu1: u + 1 ∉ Ioi (1: ℝ) := by simp only [mem_Ioi] at hu ⊢; linarith
        rw [Set.indicator_of_notMem hu,Set.indicator_of_notMem hu1]
    exact hshift.trans h2
  have heven: ∫ u: ℝ, (1 + |u|) ^ (-(2: ℝ)) = 2 * ∫ u in Ioi (0: ℝ), (1 + u) ^ (-(2: ℝ)) := by
    have hpos: IntegrableOn (fun u: ℝ => (1 + |u|) ^ (-(2: ℝ))) (Ioi 0) volume := h1.integrableOn
    have hneg: IntegrableOn (fun u: ℝ => (1 + |u|) ^ (-(2: ℝ))) (Iic 0) volume := h1.integrableOn
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0: ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hneg hpos]
    have hsym: ∫ u in Iic (0: ℝ), (1 + |u|) ^ (-(2: ℝ)) = ∫ u in Ioi (0: ℝ), (1 + |u|) ^ (-(2: ℝ)) := by
      rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
        ← integral_indicator measurableSet_Ioi, ← integral_neg_eq_self]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      by_cases hu: u ∈ Ioi (0: ℝ)
      · have hneg': -u ∈ Iio (0: ℝ) := by simp only [mem_Ioi,mem_Iio] at hu ⊢; linarith
        simp only [Set.indicator_of_mem hu,Set.indicator_of_mem hneg',abs_neg]
      · have hneg': -u ∉ Iio (0: ℝ) := by simp only [mem_Ioi,mem_Iio] at hu ⊢; linarith
        simp only [Set.indicator_of_notMem hu,Set.indicator_of_notMem hneg']
    rw [hsym,setIntegral_congr_fun measurableSet_Ioi fun u hu => by rw [abs_of_pos hu]]
    ring
  rw [heven,hval,mul_one]
private lemma lintegral_biUnion_finset_le' {α ι: Type*} [MeasurableSpace α] {μ: Measure α}
    (s: Finset ι) (t: ι → Set α) (f: α → ℝ≥0∞) :
    ∫⁻ x in ⋃ i ∈ s,t i,f x ∂μ ≤ ∑ i ∈ s, ∫⁻ x in t i,f x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert,Finset.sum_insert ha]
    exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)
private lemma h_96 {ι: Type*} (s: Finset ι) (f: ι → ℝ≥0∞) {p: ℝ} (hp: 0 ≤ p) :
    (∏ i ∈ s,f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.one_rpow]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.prod_insert ha,ENNReal.mul_rpow_of_nonneg _ _ hp,ih]
private lemma h_97 (k₀ N: ℕ) {u: ℝ}
    (h1: (2: ℝ) ^ (-(k₀ + N: ℤ)) < |u|) (h2: |u| ≤ (2: ℝ) ^ (-(k₀: ℤ))) :
    ∃ j < N, (2: ℝ) ^ (-(k₀ + j + 1: ℤ)) < |u| ∧ |u| ≤ (2: ℝ) ^ (-(k₀ + j: ℤ)) := by
  induction N with
  | zero => simp at h1 h2; linarith
  | succ n ih =>
    by_cases hmid: |u| ≤ (2: ℝ) ^ (-(k₀ + n: ℤ))
    · by_cases hbot: (2: ℝ) ^ (-(k₀ + n + 1: ℤ)) < |u|
      · exact ⟨n,Nat.lt_succ_self n,hbot,hmid⟩
      · push Not at hbot
        have heq: -((k₀: ℤ) + ((n + 1: ℕ): ℤ)) = -((k₀: ℤ) + (n: ℤ) + 1) := by push_cast; ring
        rw [heq] at h1
        linarith
    · push Not at hmid
      obtain ⟨j,hjn,hj1,hj2⟩ := ih hmid
      exact ⟨j,Nat.lt_succ_of_lt hjn,hj1,hj2⟩
private lemma h_98 {p C2: ℝ} (hp: 1 < p) (hC2: 0 < C2)
    (hdec2: ∀ u: ℝ, ‖h1D u‖ ≤ C2 / (1 + |u|)^2) (k₀ N: ℕ) :
    let r1: ℝ := (2: ℝ) ^ (-(1 / p))
    let cG1: ℝ := C2 / (1 - r1)
    let cShell: ℝ := cG1 + 512 * C2
    let cTail: ℝ := 256 * C2 * (2: ℝ) ^ k₀
    let C_H: ℝ := 2 * cShell ^ p + 2 * cTail ^ p * (2: ℝ) ^ k₀ + 1
    let H: ℝ → ℂ := fun u =>
      ∑ k ∈ Finset.range N,
        ((((2: ℝ) ^ (k₀ + k)) ^ (1 / p) / 8: ℝ): ℂ) *
          Complex.exp (-2 * π * Complex.I * (((2: ℝ) ^ (k₀ + k): ℝ): ℂ) * (u: ℂ)) *
          h1D (((2: ℝ) ^ (k₀ + k) / 8) * u)
    ∫⁻ u: ℝ, (ofReal ‖H u‖) ^ p ≤ ofReal (C_H * ((N: ℝ) + 2)) := by
  intro r1 cG1 cShell cTail C_H H
  have hp0: 0 < p := by linarith
  have hr1_lt: r1 < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos (by positivity))
  have hr1_pos: 0 < r1 := rpow_pos_of_pos two_pos _
  have hcG1_pos: 0 < cG1 := div_pos hC2 (sub_pos.mpr hr1_lt)
  have hgeom_low: ∀ j: ℕ, ∑ k ∈ Finset.range (j + 1), ((2: ℝ) ^ (k₀ + k)) ^ (1 / p) ≤
      ((2: ℝ) ^ (k₀ + j)) ^ (1 / p) / (1 - r1) := by
    intro j
    have hfac: ∀ k ∈ Finset.range (j + 1),
        ((2: ℝ) ^ (k₀ + k)) ^ (1 / p) = ((2: ℝ) ^ (k₀ + j)) ^ (1 / p) * r1 ^ (j - k) := by
      intro k hk
      have hkj: k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp [r1]
      rw [← rpow_natCast ((2: ℝ) ^ (-(1 / p))) (j - k), ← rpow_mul two_pos.le,
        ← rpow_natCast 2 (k₀ + k), ← rpow_mul two_pos.le,
        ← rpow_natCast 2 (k₀ + j), ← rpow_mul two_pos.le,
        ← rpow_add two_pos]
      congr 1
      have hcast: ((j - k: ℕ): ℝ) = (j: ℝ) - (k: ℝ) := Nat.cast_sub hkj
      rw [hcast]; push_cast; ring
    rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum,div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsum_le: ∑ k ∈ Finset.range (j + 1),r1 ^ (j - k) ≤ ∑ i ∈ Finset.range (j + 1),r1 ^ i :=
      le_of_eq (Finset.sum_range_reflect (fun i => r1 ^ i) (j + 1))
    calc ∑ k ∈ Finset.range (j + 1),r1 ^ (j - k)
        ≤ ∑ i ∈ Finset.range (j + 1),r1 ^ i := hsum_le
      _ = (1 - r1 ^ (j + 1)) / (1 - r1) := by
          rw [geom_sum_eq hr1_lt.ne]; field_simp [sub_ne_zero.mpr hr1_lt.ne,sub_ne_zero.mpr hr1_lt.ne']; ring
      _ ≤ 1 / (1 - r1) := div_le_div_of_nonneg_right (by linarith [pow_pos hr1_pos (j + 1)]) (sub_pos.mpr hr1_lt).le
      _ = (1 - r1)⁻¹ := one_div _
  have hH_tri: ∀ u: ℝ, ‖H u‖ ≤ ∑ k ∈ Finset.range N,
      ((2: ℝ) ^ (k₀ + k)) ^ (1 / p) / 8 * ‖h1D (((2: ℝ) ^ (k₀ + k) / 8) * u)‖ := by
    intro u
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul,norm_mul,Complex.norm_real,norm_eq_abs,
      abs_of_pos (by positivity: 0 < ((2: ℝ) ^ (k₀ + k)) ^ (1 / p) / 8),
      h_61,mul_one]
  have hH_inner: ∀ u: ℝ, |u| ≤ (2: ℝ) ^ (-(k₀ + N: ℤ)) →
      ‖H u‖ ≤ cShell * ((2: ℝ) ^ (k₀ + N)) ^ (1 / p) := by
    intro u _
    calc ‖H u‖
        ≤ ∑ k ∈ Finset.range N, ((2: ℝ) ^ (k₀ + k)) ^ (1 / p) / 8 * ‖h1D (((2: ℝ) ^ (k₀ + k) / 8) * u)‖ := hH_tri u
      _ ≤ ∑ k ∈ Finset.range N,C2 * ((2: ℝ) ^ (k₀ + k)) ^ (1 / p) := Finset.sum_le_sum fun k _ => by
          have hd: ‖h1D (((2: ℝ) ^ (k₀ + k) / 8) * u)‖ ≤ C2 :=
            (hdec2 _).trans (div_le_self hC2.le (one_le_pow₀ (by linarith [abs_nonneg (((2: ℝ) ^ (k₀ + k) / 8) * u)])))
          have hrp: 0 < ((2: ℝ) ^ (k₀ + k)) ^ (1 / p) := rpow_pos_of_pos (pow_pos (by norm_num) (k₀ + k)) _
          nlinarith
      _ = C2 * ∑ k ∈ Finset.range N, ((2: ℝ) ^ (k₀ + k)) ^ (1 / p) := (Finset.mul_sum _ _ _).symm
      _ ≤ C2 * ∑ k ∈ Finset.range (N + 1), ((2: ℝ) ^ (k₀ + k)) ^ (1 / p) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.le_succ N)) fun _ _ _ => by positivity) hC2.le
      _ ≤ C2 * (((2: ℝ) ^ (k₀ + N)) ^ (1 / p) / (1 - r1)) := mul_le_mul_of_nonneg_left (hgeom_low N) hC2.le
      _ = cG1 * ((2: ℝ) ^ (k₀ + N)) ^ (1 / p) := by dsimp [cG1]; ring
      _ ≤ cShell * ((2: ℝ) ^ (k₀ + N)) ^ (1 / p) :=
          mul_le_mul_of_nonneg_right (by dsimp [cShell]; linarith) (by positivity)
  have hH_shell: ∀ j ∈ Finset.range N, ∀ u: ℝ,
      (2: ℝ) ^ (-(k₀ + j + 1: ℤ)) < |u| → |u| ≤ (2: ℝ) ^ (-(k₀ + j: ℤ)) →
      ‖H u‖ ≤ cShell * ((2: ℝ) ^ (k₀ + j)) ^ (1 / p) := by
    intro j _ u hu1 _
    have hsplit: ∑ k ∈ Finset.range N, ((2: ℝ) ^ (k₀ + k)) ^ (1 / p) / 8 * ‖h1D (((2: ℝ) ^ (k₀ + k) / 8) * u)‖ =
        (∑ k ∈ (Finset.range N).filter (· ≤ j), ((2: ℝ) ^ (k₀ + k)) ^ (1 / p) / 8 * ‖h1D (((2: ℝ) ^ (k₀ + k) / 8) * u)‖) +
        (∑ k ∈ (Finset.range N).filter (fun k => ¬ k ≤ j), ((2: ℝ) ^ (k₀ + k)) ^ (1 / p) / 8 * ‖h1D (((2: ℝ) ^ (k₀ + k) / 8) * u)‖) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hlow: ∑ k ∈ (Finset.range N).filter (· ≤ j),
        ((2: ℝ) ^ (k₀ + k)) ^ (1 / p) / 8 * ‖h1D (((2: ℝ) ^ (k₀ + k) / 8) * u)‖ ≤
        cG1 * ((2: ℝ) ^ (k₀ + j)) ^ (1 / p) := by
      calc _ ≤ ∑ k ∈ (Finset.range N).filter (· ≤ j),C2 * ((2: ℝ) ^ (k₀ + k)) ^ (1 / p) :=
            Finset.sum_le_sum fun k _ => by
              have hd: ‖h1D (((2: ℝ) ^ (k₀ + k) / 8) * u)‖ ≤ C2 :=
                (hdec2 _).trans (div_le_self hC2.le (one_le_pow₀ (by linarith [abs_nonneg (((2: ℝ) ^ (k₀ + k) / 8) * u)])))
              have hrp: 0 < ((2: ℝ) ^ (k₀ + k)) ^ (1 / p) := rpow_pos_of_pos (pow_pos (by norm_num) (k₀ + k)) _
              nlinarith
        _ ≤ ∑ k ∈ Finset.range (j + 1),C2 * ((2: ℝ) ^ (k₀ + k)) ^ (1 / p) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun k hk =>
              Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2)) fun _ _ _ => by positivity
        _ = C2 * ∑ k ∈ Finset.range (j + 1), ((2: ℝ) ^ (k₀ + k)) ^ (1 / p) := (Finset.mul_sum _ _ _).symm
        _ ≤ C2 * (((2: ℝ) ^ (k₀ + j)) ^ (1 / p) / (1 - r1)) := mul_le_mul_of_nonneg_left (hgeom_low j) hC2.le
        _ = cG1 * ((2: ℝ) ^ (k₀ + j)) ^ (1 / p) := by dsimp [cG1]; ring
    have hhigh: ∑ k ∈ (Finset.range N).filter (fun k => ¬ k ≤ j),
        ((2: ℝ) ^ (k₀ + k)) ^ (1 / p) / 8 * ‖h1D (((2: ℝ) ^ (k₀ + k) / 8) * u)‖ ≤
        512 * C2 * ((2: ℝ) ^ (k₀ + j)) ^ (1 / p) := by
      have hterm: ∀ k ∈ (Finset.range N).filter (fun k => ¬ k ≤ j),
          ((2: ℝ) ^ (k₀ + k)) ^ (1 / p) / 8 * ‖h1D (((2: ℝ) ^ (k₀ + k) / 8) * u)‖ ≤
          256 * C2 * ((2: ℝ) ^ (k₀ + j)) ^ (1 / p) * (1 / 2: ℝ) ^ (k - j) := by
        intro k hk
        have hjk: j < k := Nat.lt_of_not_ge (Finset.mem_filter.mp hk).2
        have harg_ge: (2: ℝ) ^ (k - j) / 16 ≤ |((2: ℝ) ^ (k₀ + k) / 8) * u| := by
          rw [abs_mul,abs_of_pos (by positivity: 0 < (2: ℝ) ^ (k₀ + k) / 8)]
          have hprod: (2: ℝ) ^ (k₀ + k) * (2: ℝ) ^ (-(k₀ + j + 1: ℤ)) = (2: ℝ) ^ (k - j) / 2 := by
            rw [← zpow_natCast (2: ℝ) (k₀ + k), ← zpow_add₀ two_ne_zero,
              show ((k₀ + k: ℕ): ℤ) + -(k₀ + j + 1: ℤ) = ((k - j: ℕ): ℤ) - 1 by omega,
              zpow_sub₀ two_ne_zero,zpow_one,zpow_natCast]
          have h1 := mul_le_mul_of_nonneg_left hu1.le (by positivity: 0 ≤ (2: ℝ) ^ (k₀ + k) / 8)
          calc (2: ℝ) ^ (k - j) / 16 = ((2: ℝ) ^ (k₀ + k) / 8) * (2: ℝ) ^ (-(k₀ + j + 1: ℤ)) := by
                rw [div_mul_eq_mul_div,hprod]; ring
            _ ≤ ((2: ℝ) ^ (k₀ + k) / 8) * |u| := h1
        have hd: ‖h1D (((2: ℝ) ^ (k₀ + k) / 8) * u)‖ ≤ 256 * C2 / ((2: ℝ) ^ (k - j))^2 := by
          refine (hdec2 _).trans ?_
          have h1: (2: ℝ) ^ (k - j) / 16 ≤ 1 + |((2: ℝ) ^ (k₀ + k) / 8) * u| := by linarith
          have h2: ((2: ℝ) ^ (k - j) / 16)^2 ≤ (1 + |((2: ℝ) ^ (k₀ + k) / 8) * u|)^2 :=
            pow_le_pow_left₀ (by positivity) h1 2
          calc C2 / (1 + |((2: ℝ) ^ (k₀ + k) / 8) * u|)^2
              ≤ C2 / ((2: ℝ) ^ (k - j) / 16)^2 := div_le_div_of_nonneg_left hC2.le (by positivity) h2
            _ = 256 * C2 / ((2: ℝ) ^ (k - j))^2 := by ring
        have hpow_rat: ((2: ℝ) ^ (k₀ + k)) ^ (1 / p) / ((2: ℝ) ^ (k - j))^2 ≤
            ((2: ℝ) ^ (k₀ + j)) ^ (1 / p) * (1 / 2: ℝ) ^ (k - j) := by
          have hk_eq: k₀ + k = (k₀ + j) + (k - j) := by omega
          rw [hk_eq,pow_add,Real.mul_rpow (by positivity) (by positivity)]
          have hsub: ((2: ℝ) ^ (k - j)) ^ (1 / p) / ((2: ℝ) ^ (k - j))^2 ≤ (1 / 2: ℝ) ^ (k - j) := by
            have h2d: (1: ℝ) ≤ (2: ℝ) ^ (k - j) := one_le_pow₀ (by norm_num)
            have hle1: ((2: ℝ) ^ (k - j)) ^ (1 / p) ≤ (2: ℝ) ^ (k - j) := by
              simpa using rpow_le_rpow_of_exponent_le h2d (show 1 / p ≤ 1 by rw [div_le_one hp0]; linarith)
            rw [show (1 / 2: ℝ) ^ (k - j) = ((2: ℝ) ^ (k - j))⁻¹ by rw [one_div,inv_pow],
              sq,div_le_iff₀ (by positivity)]
            calc ((2: ℝ) ^ (k - j)) ^ (1 / p) ≤ (2: ℝ) ^ (k - j) := hle1
              _ = ((2: ℝ) ^ (k - j))⁻¹ * ((2: ℝ) ^ (k - j) * (2: ℝ) ^ (k - j)) := by
                  field_simp [(pow_pos (by norm_num: (0: ℝ) < 2) (k - j)).ne']
          calc ((2: ℝ) ^ (k₀ + j)) ^ (1 / p) * ((2: ℝ) ^ (k - j)) ^ (1 / p) / ((2: ℝ) ^ (k - j))^2
              = ((2: ℝ) ^ (k₀ + j)) ^ (1 / p) * (((2: ℝ) ^ (k - j)) ^ (1 / p) / ((2: ℝ) ^ (k - j))^2) := by ring
            _ ≤ ((2: ℝ) ^ (k₀ + j)) ^ (1 / p) * (1 / 2: ℝ) ^ (k - j) :=
                mul_le_mul_of_nonneg_left hsub (by positivity)
        calc ((2: ℝ) ^ (k₀ + k)) ^ (1 / p) / 8 * ‖h1D (((2: ℝ) ^ (k₀ + k) / 8) * u)‖
            ≤ ((2: ℝ) ^ (k₀ + k)) ^ (1 / p) / 8 * (256 * C2 / ((2: ℝ) ^ (k - j))^2) :=
              mul_le_mul_of_nonneg_left hd (by positivity)
          _ ≤ 256 * C2 * (((2: ℝ) ^ (k₀ + k)) ^ (1 / p) / ((2: ℝ) ^ (k - j))^2) := by
              have hpos: 0 ≤ C2 * (((2: ℝ) ^ (k₀ + k)) ^ (1 / p) / ((2: ℝ) ^ (k - j))^2) := by positivity
              calc ((2: ℝ) ^ (k₀ + k)) ^ (1 / p) / 8 * (256 * C2 / ((2: ℝ) ^ (k - j))^2)
                  = 32 * (C2 * (((2: ℝ) ^ (k₀ + k)) ^ (1 / p) / ((2: ℝ) ^ (k - j))^2)) := by ring
                _ ≤ 256 * (C2 * (((2: ℝ) ^ (k₀ + k)) ^ (1 / p) / ((2: ℝ) ^ (k - j))^2)) := by linarith
                _ = 256 * C2 * (((2: ℝ) ^ (k₀ + k)) ^ (1 / p) / ((2: ℝ) ^ (k - j))^2) := by ring
          _ ≤ 256 * C2 * (((2: ℝ) ^ (k₀ + j)) ^ (1 / p) * (1 / 2: ℝ) ^ (k - j)) :=
              mul_le_mul_of_nonneg_left hpow_rat (by positivity)
          _ = 256 * C2 * ((2: ℝ) ^ (k₀ + j)) ^ (1 / p) * (1 / 2: ℝ) ^ (k - j) := by ring
      calc _ ≤ ∑ k ∈ (Finset.range N).filter (fun k => ¬ k ≤ j),
              (256 * C2 * ((2: ℝ) ^ (k₀ + j)) ^ (1 / p)) * (1 / 2: ℝ) ^ (k - j) :=
            Finset.sum_le_sum hterm
        _ = (256 * C2 * ((2: ℝ) ^ (k₀ + j)) ^ (1 / p)) *
              ∑ k ∈ (Finset.range N).filter (fun k => ¬ k ≤ j), (1 / 2: ℝ) ^ (k - j) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (256 * C2 * ((2: ℝ) ^ (k₀ + j)) ^ (1 / p)) * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hinj: ∑ k ∈ (Finset.range N).filter (fun k => ¬ k ≤ j), (1 / 2: ℝ) ^ (k - j) ≤
                ∑ d ∈ Finset.range (N + 1), (1 / 2: ℝ) ^ d := by
              have hsub: ((Finset.range N).filter (fun k => ¬ k ≤ j)).image (fun k => k - j) ⊆
                  Finset.range (N + 1) := by
                intro d hd
                obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hd
                have hkN: k < N := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
                exact Finset.mem_range.mpr (by omega)
              have heq: ∑ k ∈ (Finset.range N).filter (fun k => ¬ k ≤ j), (1 / 2: ℝ) ^ (k - j) =
                  ∑ d ∈ ((Finset.range N).filter (fun k => ¬ k ≤ j)).image (fun k => k - j), (1 / 2: ℝ) ^ d := by
                symm
                refine Finset.sum_image fun k1 hk1 k2 hk2 he => ?_
                have h1: j < k1 := Nat.lt_of_not_ge (Finset.mem_filter.mp hk1).2
                have h2: j < k2 := Nat.lt_of_not_ge (Finset.mem_filter.mp hk2).2
                omega
              rw [heq]
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
            calc _ ≤ ∑ d ∈ Finset.range (N + 1), (1 / 2: ℝ) ^ d := hinj
              _ = ((1 / 2: ℝ) ^ (N + 1) - 1) / ((1 / 2: ℝ) - 1) := geom_sum_eq (by norm_num) _
              _ = 2 * (1 - (1 / 2: ℝ) ^ (N + 1)) := by ring
              _ ≤ 2 := by linarith [pow_pos (by norm_num: (0: ℝ) < 1 / 2) (N + 1)]
        _ = 512 * C2 * ((2: ℝ) ^ (k₀ + j)) ^ (1 / p) := by ring
    calc ‖H u‖ ≤ _ := hH_tri u
      _ = _ := hsplit
      _ ≤ cG1 * ((2: ℝ) ^ (k₀ + j)) ^ (1 / p) + 512 * C2 * ((2: ℝ) ^ (k₀ + j)) ^ (1 / p) :=
          add_le_add hlow hhigh
      _ = cShell * ((2: ℝ) ^ (k₀ + j)) ^ (1 / p) := by dsimp [cShell]; ring
  have hH_outer: ∀ u: ℝ, (2: ℝ) ^ (-(k₀: ℤ)) < |u| →
      ‖H u‖ ≤ cTail / (1 + (2: ℝ) ^ k₀ * |u|)^2 := by
    intro u hu
    have hu_pos: 0 < |u| := lt_trans (zpow_pos two_pos _) hu
    have h1_le: 1 < (2: ℝ) ^ k₀ * |u| := by
      have h1 := mul_lt_mul_of_pos_left hu (pow_pos two_pos k₀)
      rw [← zpow_natCast (2: ℝ) k₀, ← zpow_add₀ two_ne_zero,add_neg_cancel,zpow_zero] at h1
      exact h1
    calc ‖H u‖
        ≤ ∑ k ∈ Finset.range N, ((2: ℝ) ^ (k₀ + k)) ^ (1 / p) / 8 * ‖h1D (((2: ℝ) ^ (k₀ + k) / 8) * u)‖ := hH_tri u
      _ ≤ ∑ k ∈ Finset.range N, (128 * C2 * (2: ℝ) ^ k₀ / (1 + (2: ℝ) ^ k₀ * |u|)^2) * (1 / 2: ℝ) ^ k :=
          Finset.sum_le_sum fun k _ => by
            have hd := hdec2 (((2: ℝ) ^ (k₀ + k) / 8) * u)
            have harg: (1 + (2: ℝ) ^ k₀ * |u|) * (2: ℝ) ^ k / 16 ≤ 1 + |((2: ℝ) ^ (k₀ + k) / 8) * u| := by
              rw [abs_mul,abs_of_pos (by positivity: 0 < (2: ℝ) ^ (k₀ + k) / 8),pow_add]
              have: (2: ℝ) ^ k₀ * |u| > 1 := h1_le
              have h2k: (0: ℝ) < (2: ℝ) ^ k := pow_pos two_pos k
              nlinarith
            have hden: ((1 + (2: ℝ) ^ k₀ * |u|) * (2: ℝ) ^ k / 16)^2 ≤
                (1 + |((2: ℝ) ^ (k₀ + k) / 8) * u|)^2 :=
              pow_le_pow_left₀ (by positivity) harg 2
            have hd': ‖h1D (((2: ℝ) ^ (k₀ + k) / 8) * u)‖ ≤
                256 * C2 / ((1 + (2: ℝ) ^ k₀ * |u|)^2 * ((2: ℝ) ^ k)^2) := by
              refine hd.trans ((div_le_div_of_nonneg_left hC2.le (by positivity) hden).trans ?_)
              exact le_of_eq (by
                have hne1: (1 + (2: ℝ) ^ k₀ * |u|)^2 ≠ 0 := by positivity
                have hne2: ((2: ℝ) ^ k)^2 ≠ 0 := by positivity
                field_simp [hne1,hne2]; ring)
            have hpow_le: ((2: ℝ) ^ (k₀ + k)) ^ (1 / p) ≤ (2: ℝ) ^ k₀ * (2: ℝ) ^ k := by
              have h1: (1: ℝ) ≤ (2: ℝ) ^ (k₀ + k) := one_le_pow₀ (by norm_num)
              have h2 := rpow_le_rpow_of_exponent_le h1 (show 1 / p ≤ 1 by rw [div_le_one hp0]; linarith)
              simpa [pow_add] using h2
            calc ((2: ℝ) ^ (k₀ + k)) ^ (1 / p) / 8 * ‖h1D (((2: ℝ) ^ (k₀ + k) / 8) * u)‖
                ≤ ((2: ℝ) ^ k₀ * (2: ℝ) ^ k) / 8 *
                    (256 * C2 / ((1 + (2: ℝ) ^ k₀ * |u|)^2 * ((2: ℝ) ^ k)^2)) :=
                  mul_le_mul (div_le_div_of_nonneg_right hpow_le (by norm_num)) hd' (norm_nonneg _) (by positivity)
              _ = (32 * C2 * (2: ℝ) ^ k₀ / (1 + (2: ℝ) ^ k₀ * |u|)^2) * (1 / 2: ℝ) ^ k := by
                  rw [show (1 / 2: ℝ) ^ k = ((2: ℝ) ^ k)⁻¹ by rw [one_div,inv_pow]]
                  have hne1: (1 + (2: ℝ) ^ k₀ * |u|)^2 ≠ 0 := by positivity
                  have hne2: (2: ℝ) ^ k ≠ 0 := by positivity
                  field_simp [hne1,hne2]; ring
              _ ≤ (128 * C2 * (2: ℝ) ^ k₀ / (1 + (2: ℝ) ^ k₀ * |u|)^2) * (1 / 2: ℝ) ^ k := by
                  have hpos: 0 ≤ C2 * (2: ℝ) ^ k₀ / (1 + (2: ℝ) ^ k₀ * |u|)^2 * (1 / 2: ℝ) ^ k := by positivity
                  calc (32 * C2 * (2: ℝ) ^ k₀ / (1 + (2: ℝ) ^ k₀ * |u|)^2) * (1 / 2: ℝ) ^ k
                      = 32 * (C2 * (2: ℝ) ^ k₀ / (1 + (2: ℝ) ^ k₀ * |u|)^2 * (1 / 2: ℝ) ^ k) := by ring
                    _ ≤ 128 * (C2 * (2: ℝ) ^ k₀ / (1 + (2: ℝ) ^ k₀ * |u|)^2 * (1 / 2: ℝ) ^ k) := by linarith
                    _ = (128 * C2 * (2: ℝ) ^ k₀ / (1 + (2: ℝ) ^ k₀ * |u|)^2) * (1 / 2: ℝ) ^ k := by ring
      _ = (128 * C2 * (2: ℝ) ^ k₀ / (1 + (2: ℝ) ^ k₀ * |u|)^2) * ∑ k ∈ Finset.range N, (1 / 2: ℝ) ^ k :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (128 * C2 * (2: ℝ) ^ k₀ / (1 + (2: ℝ) ^ k₀ * |u|)^2) * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [geom_sum_eq (by norm_num),show ((1 / 2: ℝ) ^ N - 1) / ((1 / 2: ℝ) - 1) = 2 * (1 - (1 / 2: ℝ) ^ N) by ring]
          linarith [pow_pos (by norm_num: (0: ℝ) < 1 / 2) N]
      _ = cTail / (1 + (2: ℝ) ^ k₀ * |u|)^2 := by dsimp [cTail]; ring
  let S_in: Set ℝ := {u | |u| ≤ (2: ℝ) ^ (-(k₀ + N: ℤ))}
  let S_sh: ℕ → Set ℝ := fun j => {u | (2: ℝ) ^ (-(k₀ + j + 1: ℤ)) < |u| ∧ |u| ≤ (2: ℝ) ^ (-(k₀ + j: ℤ))}
  let S_out: Set ℝ := {u | (2: ℝ) ^ (-(k₀: ℤ)) < |u|}
  have hcover: (Set.univ: Set ℝ) ⊆ S_in ∪ (⋃ j ∈ Finset.range N,S_sh j) ∪ S_out := by
    intro u _
    by_cases h1: |u| ≤ (2: ℝ) ^ (-(k₀ + N: ℤ))
    · exact Or.inl (Or.inl h1)
    · by_cases h2: (2: ℝ) ^ (-(k₀: ℤ)) < |u|
      · exact Or.inr h2
      · push Not at h1 h2
        obtain ⟨j,hjN,hj1,hj2⟩ := h_97 k₀ N h1 h2
        exact Or.inl (Or.inr (Set.mem_biUnion (Finset.mem_range.mpr hjN) ⟨hj1,hj2⟩))
  have hI_in: ∫⁻ u in S_in, (ofReal ‖H u‖) ^ p ≤ ofReal (2 * cShell ^ p) := by
    have hvol: volume S_in = ofReal (2 * (2: ℝ) ^ (-(k₀ + N: ℤ))) := by
      have hEq: S_in = Icc (-((2: ℝ) ^ (-(k₀ + N: ℤ)))) ((2: ℝ) ^ (-(k₀ + N: ℤ))) := by
        ext u; simp [S_in,abs_le]
      rw [hEq,Real.volume_Icc,show (2: ℝ) ^ (-(k₀ + N: ℤ)) - -((2: ℝ) ^ (-(k₀ + N: ℤ))) =
        2 * (2: ℝ) ^ (-(k₀ + N: ℤ)) by ring]
    calc ∫⁻ u in S_in, (ofReal ‖H u‖) ^ p
        ≤ ∫⁻ _u in S_in, ofReal (cShell ^ p * (2: ℝ) ^ (k₀ + N)) := by
          refine setLIntegral_mono' (isClosed_le continuous_abs continuous_const).measurableSet fun u hu => ?_
          rw [ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
          refine ofReal_le_ofReal ?_
          have h1 := rpow_le_rpow (norm_nonneg _) (hH_inner u hu) hp0.le
          rw [Real.mul_rpow (by dsimp [cShell]; positivity) (by positivity),
            ← rpow_mul (by positivity), one_div_mul_cancel hp0.ne', rpow_one] at h1
          exact h1
      _ = ofReal (cShell ^ p * (2: ℝ) ^ (k₀ + N)) * volume S_in := setLIntegral_const _ _
      _ = ofReal (2 * cShell ^ p) := by
          rw [hvol, ← ofReal_mul (by dsimp [cShell]; positivity)]
          congr 1
          rw [← zpow_natCast (2: ℝ) (k₀ + N)]
          calc cShell ^ p * (2: ℝ) ^ ((k₀ + N: ℕ): ℤ) * (2 * (2: ℝ) ^ (-(k₀ + N: ℤ)))
              = 2 * cShell ^ p * ((2: ℝ) ^ ((k₀ + N: ℕ): ℤ) * (2: ℝ) ^ (-(k₀ + N: ℤ))) := by ring
            _ = 2 * cShell ^ p := by
                rw [← zpow_add₀ two_ne_zero, show ((k₀ + N: ℕ): ℤ) + -(k₀ + N: ℤ) = 0 by omega,
                  zpow_zero, mul_one]
  have hI_sh: ∀ j ∈ Finset.range N, ∫⁻ u in S_sh j, (ofReal ‖H u‖) ^ p ≤ ofReal (2 * cShell ^ p) := by
    intro j hj
    have hvol_le: volume (S_sh j) ≤ ofReal (2 * (2: ℝ) ^ (-(k₀ + j: ℤ))) := by
      have hsub: S_sh j ⊆ Icc (-((2: ℝ) ^ (-(k₀ + j: ℤ)))) ((2: ℝ) ^ (-(k₀ + j: ℤ))) := by
        intro u hu; exact abs_le.mp hu.2
      calc volume (S_sh j) ≤ volume (Icc (-((2: ℝ) ^ (-(k₀ + j: ℤ)))) ((2: ℝ) ^ (-(k₀ + j: ℤ)))) :=
            measure_mono hsub
        _ = ofReal (2 * (2: ℝ) ^ (-(k₀ + j: ℤ))) := by
            rw [Real.volume_Icc]; congr 1; ring
    have hmeas: MeasurableSet (S_sh j) :=
      (isOpen_lt continuous_const continuous_abs).measurableSet.inter
        (isClosed_le continuous_abs continuous_const).measurableSet
    calc ∫⁻ u in S_sh j, (ofReal ‖H u‖) ^ p
        ≤ ∫⁻ _u in S_sh j, ofReal (cShell ^ p * (2: ℝ) ^ (k₀ + j)) := by
          refine setLIntegral_mono' hmeas fun u hu => ?_
          rw [ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
          refine ofReal_le_ofReal ?_
          have h1 := rpow_le_rpow (norm_nonneg _) (hH_shell j hj u hu.1 hu.2) hp0.le
          rw [Real.mul_rpow (by dsimp [cShell]; positivity) (by positivity),
            ← rpow_mul (by positivity), one_div_mul_cancel hp0.ne', rpow_one] at h1
          exact h1
      _ = ofReal (cShell ^ p * (2: ℝ) ^ (k₀ + j)) * volume (S_sh j) := setLIntegral_const _ _
      _ ≤ ofReal (cShell ^ p * (2: ℝ) ^ (k₀ + j)) * ofReal (2 * (2: ℝ) ^ (-(k₀ + j: ℤ))) :=
          mul_le_mul_of_nonneg_left hvol_le zero_le
      _ = ofReal (2 * cShell ^ p) := by
          rw [← ofReal_mul (by dsimp [cShell]; positivity)]
          congr 1
          rw [← zpow_natCast (2: ℝ) (k₀ + j)]
          calc cShell ^ p * (2: ℝ) ^ ((k₀ + j: ℕ): ℤ) * (2 * (2: ℝ) ^ (-(k₀ + j: ℤ)))
              = 2 * cShell ^ p * ((2: ℝ) ^ ((k₀ + j: ℕ): ℤ) * (2: ℝ) ^ (-(k₀ + j: ℤ))) := by ring
            _ = 2 * cShell ^ p := by
                rw [← zpow_add₀ two_ne_zero, show ((k₀ + j: ℕ): ℤ) + -(k₀ + j: ℤ) = 0 by omega,
                  zpow_zero, mul_one]
  have hI_out: ∫⁻ u in S_out, (ofReal ‖H u‖) ^ p ≤ ofReal (2 * cTail ^ p * (2: ℝ) ^ k₀) := by
    calc ∫⁻ u in S_out, (ofReal ‖H u‖) ^ p
        ≤ ∫⁻ u in S_out, ofReal (cTail ^ p * (1 + (2: ℝ) ^ k₀ * |u|) ^ (-(2: ℝ))) := by
          refine setLIntegral_mono' (isOpen_lt continuous_const continuous_abs).measurableSet fun u hu => ?_
          rw [ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
          refine ofReal_le_ofReal ?_
          have h1 := rpow_le_rpow (norm_nonneg _) (hH_outer u hu) hp0.le
          have hbase: 1 ≤ 1 + (2: ℝ) ^ k₀ * |u| := by linarith [mul_nonneg (pow_nonneg two_pos.le k₀) (abs_nonneg u)]
          rw [Real.div_rpow (by dsimp [cTail]; positivity) (by positivity), div_eq_mul_inv,
            ← rpow_natCast (1 + (2: ℝ) ^ k₀ * |u|) 2, ← rpow_mul (by positivity),
            ← rpow_neg (by positivity)] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left
            (rpow_le_rpow_of_exponent_le hbase (by push_cast; linarith)) (by dsimp [cTail]; positivity))
      _ ≤ ∫⁻ u: ℝ, ofReal (cTail ^ p * (1 + (2: ℝ) ^ k₀ * |u|) ^ (-(2: ℝ))) :=
          setLIntegral_le_lintegral S_out _
      _ = ofReal (cTail ^ p) * ∫⁻ u: ℝ, ofReal ((1 + |(2: ℝ) ^ k₀ * u|) ^ (-(2: ℝ))) := by
          have hcTail_p: 0 ≤ cTail ^ p := rpow_nonneg (by dsimp [cTail]; positivity) p
          simp_rw [ofReal_mul hcTail_p, abs_mul, abs_of_pos (pow_pos (by norm_num: (0: ℝ) < 2) k₀)]
          exact lintegral_const_mul _ (by fun_prop)
      _ = ofReal (cTail ^ p) * (ofReal (((2: ℝ) ^ k₀)⁻¹) *
            ∫⁻ v: ℝ, ofReal ((1 + |v|) ^ (-(2: ℝ)))) := by
          congr 1
          have hmap := Measure.map_addHaar_smul (μ := (volume: Measure ℝ))
            (pow_pos two_pos k₀).ne'
          rw [Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr (pow_pos two_pos k₀))] at hmap
          have hch: ∫⁻ v, ofReal ((1 + |v|) ^ (-(2: ℝ))) ∂(Measure.map (fun u: ℝ => (2: ℝ) ^ k₀ • u) volume) =
              ∫⁻ u, ofReal ((1 + |(2: ℝ) ^ k₀ * u|) ^ (-(2: ℝ))) := by
            simpa [smul_eq_mul] using lintegral_map_equiv
              (fun v: ℝ => ofReal ((1 + |v|) ^ (-(2: ℝ))))
              (MeasurableEquiv.smul₀ ((2: ℝ) ^ k₀) (pow_pos two_pos k₀).ne')
          rw [hmap, lintegral_smul_measure, smul_eq_mul] at hch
          exact hch.symm
      _ ≤ ofReal (cTail ^ p) * (ofReal ((2: ℝ) ^ k₀) * ofReal 2) := by
          gcongr
          · exact (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))).trans (one_le_pow₀ (by norm_num))
          · exact h_94
      _ = ofReal (2 * cTail ^ p * (2: ℝ) ^ k₀) := by
          rw [← ofReal_mul (by positivity), ← ofReal_mul (by dsimp [cTail]; positivity)]
          congr 1; ring
  calc ∫⁻ u: ℝ, (ofReal ‖H u‖) ^ p
      = ∫⁻ u in (Set.univ: Set ℝ), (ofReal ‖H u‖) ^ p := (setLIntegral_univ _).symm
    _ ≤ ∫⁻ u in (S_in ∪ (⋃ j ∈ Finset.range N, S_sh j) ∪ S_out), (ofReal ‖H u‖) ^ p :=
        lintegral_mono_set hcover
    _ ≤ (∫⁻ u in S_in, (ofReal ‖H u‖) ^ p) +
        (∫⁻ u in (⋃ j ∈ Finset.range N, S_sh j), (ofReal ‖H u‖) ^ p) +
        (∫⁻ u in S_out, (ofReal ‖H u‖) ^ p) :=
        (lintegral_union_le _ _ _).trans (add_le_add (lintegral_union_le _ _ _) le_rfl)
    _ ≤ ofReal (2 * cShell ^ p) +
        (∑ j ∈ Finset.range N, ∫⁻ u in S_sh j, (ofReal ‖H u‖) ^ p) +
        ofReal (2 * cTail ^ p * (2: ℝ) ^ k₀) := by
        gcongr
        exact lintegral_biUnion_finset_le' _ _ _
    _ ≤ ofReal (2 * cShell ^ p) +
        (∑ _j ∈ Finset.range N, ofReal (2 * cShell ^ p)) +
        ofReal (2 * cTail ^ p * (2: ℝ) ^ k₀) := by
        gcongr with j hj; exact hI_sh j hj
    _ = ofReal ((2 * cShell ^ p) * ((N: ℝ) + 1) + 2 * cTail ^ p * (2: ℝ) ^ k₀) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast N, ← ofReal_mul (Nat.cast_nonneg N),
          ← ofReal_add (by dsimp [cShell]; positivity) (by dsimp [cShell]; positivity),
          ← ofReal_add (by dsimp [cShell]; positivity) (by dsimp [cTail]; positivity)]
        congr 1; ring
    _ ≤ ofReal (C_H * ((N: ℝ) + 2)) := by
        refine ofReal_le_ofReal ?_
        have h1: 0 ≤ 2 * cShell ^ p := by dsimp [cShell]; positivity
        have h2: 0 ≤ 2 * cTail ^ p * (2: ℝ) ^ k₀ := by dsimp [cTail]; positivity
        dsimp [C_H]; nlinarith
theorem h_99 (n: ℕ) (hn: 2 ≤ n) (α p: ℝ) (hp: 1 < p)
    (hGa: Gamma (α + (n: ℝ) / 2) ≠ 0) (hB: h_52 n α p) :
    1 / p - ((n: ℝ) - 1) / 2 < α := by
  by_contra hle
  push Not at hle
  obtain ⟨m, rfl⟩: ∃ m: ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1: 1 ≤ m := by omega
  have hp0: 0 < p := by linarith
  let a: ℝ := α + ((m + 1: ℕ): ℝ) / 2
  have hexp_ge: 0 ≤ (1 / 2 - a) + 1 - (1 - 1 / p) := by
    dsimp [a]; push_cast at hle ⊢; linarith
  obtain ⟨C_sb, hSB⟩ := hB
  obtain ⟨R₀, c₀, hR₀4, hc₀, hEval⟩ := h_90 (m + 1) (by omega) α hGa
  obtain ⟨C2, hC2, hdec2⟩ := h_75 2
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt (max R₀ (400 * ((m + 1: ℕ): ℝ))) (by norm_num: (1: ℝ) < 2)
  have h2k_ge: ∀ k: ℕ, R₀ ≤ (2: ℝ) ^ (k₀ + k) ∧ 1 ≤ (1 / (20 * √((m + 1: ℕ): ℝ))) * √((2: ℝ) ^ (k₀ + k)) := by
    intro k
    have hpow: (2: ℝ) ^ k₀ ≤ (2: ℝ) ^ (k₀ + k) := pow_le_pow_right₀ (by norm_num) (Nat.le_add_right k₀ k)
    have hge1: R₀ ≤ (2: ℝ) ^ (k₀ + k) := ((le_max_left _ _).trans hk₀.le).trans hpow
    have hge2: 400 * ((m + 1: ℕ): ℝ) ≤ (2: ℝ) ^ (k₀ + k) := ((le_max_right _ _).trans hk₀.le).trans hpow
    refine ⟨hge1, ?_⟩
    rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]
    have hsq: (20 * √((m + 1: ℕ): ℝ))^2 ≤ (√((2: ℝ) ^ (k₀ + k)))^2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (by positivity)]
      linarith
    nlinarith [sqrt_nonneg ((m + 1: ℕ): ℝ), sqrt_nonneg ((2: ℝ) ^ (k₀ + k))]
  have hh1D_Lp: ∫⁻ v: ℝ, (ofReal ‖h1D v‖) ^ p ≤ ofReal (C2 ^ p * 2) := by
    calc ∫⁻ v: ℝ, (ofReal ‖h1D v‖) ^ p
        ≤ ∫⁻ v: ℝ, ofReal (C2 ^ p * (1 + |v|) ^ (-(2: ℝ))) := by
          refine lintegral_mono fun v => ?_
          rw [ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
          refine ofReal_le_ofReal ?_
          have hd := hdec2 v
          have h1v: 1 ≤ 1 + |v| := by linarith [abs_nonneg v]
          have hpow: (C2 / (1 + |v|)^2) ^ p ≤ C2 ^ p * (1 + |v|) ^ (-(2: ℝ)) := by
            rw [Real.div_rpow hC2.le (by positivity), div_eq_mul_inv, ← rpow_natCast (1 + |v|) 2,
              ← rpow_mul (by positivity), ← rpow_neg (by positivity)]
            exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le h1v (by push_cast; linarith))
              (rpow_pos_of_pos hC2 _).le
          exact (rpow_le_rpow (norm_nonneg _) hd hp0.le).trans hpow
      _ = ofReal (C2 ^ p) * ∫⁻ v: ℝ, ofReal ((1 + |v|) ^ (-(2: ℝ))) := by
          simp_rw [ofReal_mul (rpow_pos_of_pos hC2 _).le]
          exact lintegral_const_mul _ (by fun_prop)
      _ ≤ ofReal (C2 ^ p) * ofReal 2 :=
          mul_le_mul_of_nonneg_left h_94 zero_le
      _ = ofReal (C2 ^ p * 2) := (ofReal_mul (rpow_pos_of_pos hC2 _).le).symm
  let r1: ℝ := (2: ℝ) ^ (-(1 / p))
  have hr1_lt: r1 < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos (by positivity))
  have hr1_pos: 0 < r1 := rpow_pos_of_pos two_pos _
  let cG1: ℝ := C2 / (1 - r1)
  have hcG1_pos: 0 < cG1 := div_pos hC2 (sub_pos.mpr hr1_lt)
  let cShell: ℝ := cG1 + 512 * C2
  let cTail: ℝ := 256 * C2 * (2: ℝ) ^ k₀
  let C_H: ℝ := 2 * cShell ^ p + 2 * cTail ^ p * (2: ℝ) ^ k₀ + 1
  have hCH_pos: 0 < C_H := by dsimp [C_H, cShell, cTail]; positivity
  let δx: ℝ := 1 / (100 * ((m + 1: ℕ): ℝ))
  have hδx: 0 < δx := by dsimp [δx]; positivity
  let Q: Set (Space (m + 1)) := {x | x 0 ∈ Icc 1 2 ∧ ∀ j: Fin m, x j.succ ∈ Icc (-δx) δx}
  have hQ_meas: MeasurableSet Q := by
    have h0: MeasurableSet {x: Space (m + 1) | x 0 ∈ Icc (1: ℝ) 2} :=
      measurableSet_Icc.preimage (EuclideanSpace.proj (0: Fin (m + 1))).continuous.measurable
    have hj: MeasurableSet {x: Space (m + 1) | ∀ j: Fin m, x j.succ ∈ Icc (-δx) δx} := by
      rw [show {x: Space (m + 1) | ∀ j: Fin m, x j.succ ∈ Icc (-δx) δx} =
          ⋂ j: Fin m, {x: Space (m + 1) | x j.succ ∈ Icc (-δx) δx} by ext; simp]
      exact MeasurableSet.iInter fun j =>
        measurableSet_Icc.preimage (EuclideanSpace.proj j.succ).continuous.measurable
    exact h0.inter hj
  have hQ_vol: volume Q = ofReal ((2 * δx) ^ m) := by
    have hQ_eq: Q = {x: Space (m + 1) | ∀ i: Fin (m + 1),
        x i ∈ Icc (if i.val = 0 then (1: ℝ) else -δx) (if i.val = 0 then (2: ℝ) else δx)} := by
      ext x; simp only [Q, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.val_zero, ↓reduceIte,
        Fin.val_succ, Nat.succ_ne_zero]
    have hQ_le: ∀ i: Fin (m + 1), (if i.val = 0 then (1: ℝ) else -δx) ≤ (if i.val = 0 then (2: ℝ) else δx) := fun i => by
      by_cases hi: i.val = 0
      · simp [hi]
      · simp [hi]; linarith
    rw [hQ_eq, h_60 _ _ hQ_le, Fin.prod_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    congr 1; ring
  have hN_ineq: ∀ N: ℕ, 1 ≤ N →
      (c₀ * (N: ℝ)) ^ p * (2 * δx) ^ m ≤ (C_sb: ℝ) * (C_H * ((N: ℝ) + 2) * (C2 ^ p * 2) ^ m) := by
    intro N hN
    let term: ℕ → SchwartzMap (Space (m + 1)) ℂ := fun k =>
      ((((2: ℝ) ^ (k₀ + k)) ^ (-(1 - 1 / p)): ℝ): ℂ) •
        h_80 ((2: ℝ) ^ (k₀ + k)) ((2: ℝ) ^ (k₀ + k) / 8) 1 (by positivity) zero_lt_one
    let F: SchwartzMap (Space (m + 1)) ℂ := ∑ k ∈ Finset.range N, term k
    let phase: ℂ := ((if 0 < Gamma a then (1: ℝ) else -1: ℝ): ℂ) *
      Complex.exp (Complex.I * ((π * a / 2 - π / 4: ℝ): ℂ))
    have hph1: ‖phase‖ = 1 := by
      dsimp [phase]; rw [norm_mul, Complex.norm_real, norm_eq_abs, Complex.norm_exp]
      have: |if 0 < Gamma a then (1: ℝ) else -1| = 1 := by split_ifs <;> norm_num
      simp [this]
    have hLHS: ofReal ((c₀ * (N: ℝ)) ^ p * (2 * δx) ^ m) ≤ ∫⁻ x, (h_51 α F x) ^ p := by
      have hpt: ∀ x ∈ Q, ofReal ((c₀ * (N: ℝ)) ^ p) ≤ (h_51 α F x) ^ p := by
        intro x hx
        have ht0: 0 < x 0 := by linarith [hx.1.1]
        have hle_sup: ofReal ‖h_50 α (x 0) F x‖ ≤ h_51 α F x :=
          le_iSup (fun t: {t: ℝ // 0 < t} => ofReal ‖h_50 α t.val F x‖) ⟨x 0, ht0⟩
        have hnorm_ge: c₀ * (N: ℝ) ≤ ‖h_50 α (x 0) F x‖ := by
          have h1: (phase * h_50 α (x 0) F x).re ≤ ‖h_50 α (x 0) F x‖ := by
            calc (phase * h_50 α (x 0) F x).re ≤ ‖phase * h_50 α (x 0) F x‖ := Complex.re_le_norm _
              _ = ‖h_50 α (x 0) F x‖ := by rw [norm_mul, hph1, one_mul]
          refine le_trans ?_ h1
          dsimp only [F]
          rw [h_93, Finset.mul_sum, Complex.re_sum]
          have hterm_ge: ∀ k ∈ Finset.range N, c₀ ≤ (phase * h_50 α (x 0) (term k) x).re := by
            intro k _
            dsimp only [term]
            rw [h_92, ← mul_assoc, mul_comm phase, mul_assoc, Complex.mul_re]
            simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            set Rk: ℝ := (2: ℝ) ^ (k₀ + k) with hRk_def
            have hRk_ge := h2k_ge k
            have hRk1: 1 ≤ Rk := by linarith [hRk_ge.1]
            have hRk_pos: 0 < Rk := by linarith
            have hev := hEval Rk 1 hRk_ge.1 hRk_pos zero_lt_one hRk_ge.2 (x 0) (by linarith [hx.1.1]) hx.1.2 x
              (by change |x 0 - x 0| ≤ _; rw [sub_self, abs_zero]; positivity)
              (fun i hi => by
                obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (Fin.ne_of_val_ne hi)
                simpa [δx] using abs_le.mpr (hx.2 j))
            simp only [one_pow, mul_one] at hev
            have hpow_ge: 1 ≤ Rk ^ (-(1 - 1 / p)) * (Rk ^ (1 / 2 - a) * Rk) := by
              rw [← rpow_add_one hRk_pos.ne', ← rpow_add hRk_pos]
              exact Real.one_le_rpow hRk1 (by linarith)
            calc c₀ = c₀ * 1 := (mul_one _).symm
              _ ≤ c₀ * (Rk ^ (-(1 - 1 / p)) * (Rk ^ (1 / 2 - a) * Rk)) :=
                  mul_le_mul_of_nonneg_left hpow_ge hc₀.le
              _ = Rk ^ (-(1 - 1 / p)) * (c₀ * Rk ^ (1 / 2 - a) * Rk) := by ring
              _ ≤ Rk ^ (-(1 - 1 / p)) * (phase * h_50 α (x 0) (h_80 Rk (Rk / 8) 1 _ _) x).re :=
                  mul_le_mul_of_nonneg_left hev (rpow_pos_of_pos hRk_pos _).le
          calc c₀ * (N: ℝ) = ∑ _k ∈ Finset.range N, c₀ := by simp [mul_comm]
            _ ≤ ∑ k ∈ Finset.range N, (phase * h_50 α (x 0) (term k) x).re :=
                Finset.sum_le_sum hterm_ge
        rw [← ofReal_rpow_of_nonneg (by positivity) hp0.le]
        exact ENNReal.rpow_le_rpow ((ofReal_le_ofReal hnorm_ge).trans hle_sup) hp0.le
      calc ofReal ((c₀ * (N: ℝ)) ^ p * (2 * δx) ^ m)
          = ofReal ((c₀ * (N: ℝ)) ^ p) * volume Q := by
            rw [hQ_vol, ofReal_mul (by positivity)]
        _ = ∫⁻ _x in Q, ofReal ((c₀ * (N: ℝ)) ^ p) := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ x in Q, (h_51 α F x) ^ p := setLIntegral_mono' hQ_meas hpt
        _ ≤ ∫⁻ x, (h_51 α F x) ^ p := setLIntegral_le_lintegral Q _
    let H: ℝ → ℂ := fun u =>
      ∑ k ∈ Finset.range N,
        ((((2: ℝ) ^ (k₀ + k)) ^ (1 / p) / 8: ℝ): ℂ) *
          Complex.exp (-2 * π * Complex.I * (((2: ℝ) ^ (k₀ + k): ℝ): ℂ) * (u: ℂ)) *
          h1D (((2: ℝ) ^ (k₀ + k) / 8) * u)
    have hF_fac: ∀ x: Space (m + 1), F x = H (x 0) * ∏ j: Fin m, h1D (x j.succ) := by
      intro x
      dsimp only [F]
      rw [sum_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [term]
      rw [smul_apply, h_82, Fin.prod_univ_succ]
      simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, Complex.ofReal_one,
        one_mul, smul_eq_mul]
      set Rk: ℝ := (2: ℝ) ^ (k₀ + k)
      have hRk_pos: 0 < Rk := by dsimp [Rk]; positivity
      have hexp: Rk ^ (-(1 - 1 / p)) * (Rk / 8) = Rk ^ (1 / p) / 8 := by
        rw [mul_div_assoc', ← rpow_add_one hRk_pos.ne']; congr 2; ring
      calc ((Rk ^ (-(1 - 1 / p)): ℝ): ℂ) *
            (((Rk / 8: ℝ): ℂ) * Complex.exp (-2 * π * Complex.I * (Rk: ℂ) * (x 0: ℂ)) *
              h1D (Rk / 8 * x 0) * ∏ j: Fin m, h1D (x j.succ))
          = (((Rk ^ (-(1 - 1 / p)) * (Rk / 8): ℝ): ℂ) *
              Complex.exp (-2 * π * Complex.I * (Rk: ℂ) * (x 0: ℂ)) *
              h1D (Rk / 8 * x 0)) * ∏ j: Fin m, h1D (x j.succ) := by push_cast; ring
        _ = _ := by rw [hexp]
    have hH_Lp: ∫⁻ u: ℝ, (ofReal ‖H u‖) ^ p ≤ ofReal (C_H * ((N: ℝ) + 2)) :=
      h_98 hp hC2 hdec2 k₀ N
    have hRHS: ∫⁻ x, (ofReal ‖F x‖) ^ p ≤ ofReal (C_H * ((N: ℝ) + 2) * (C2 ^ p * 2) ^ m) := by
      have hcongr: (fun x: Space (m + 1) => (ofReal ‖F x‖) ^ p) =
          fun x => ∏ i: Fin (m + 1),
            if i.val = 0 then (ofReal ‖H (x i)‖) ^ p else (ofReal ‖h1D (x i)‖) ^ p := by
        ext x
        rw [hF_fac x, norm_mul, norm_prod, ofReal_mul (norm_nonneg _),
          ENNReal.mul_rpow_of_nonneg _ _ hp0.le, Fin.prod_univ_succ]
        simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero]
        congr 1
        rw [ofReal_prod_of_nonneg (fun j _ => norm_nonneg _),
          h_96 _ _ hp0.le]
      have hmf: ∀ i: Fin (m + 1), Measurable
          (fun u: ℝ => if i.val = 0 then (ofReal ‖H u‖) ^ p else (ofReal ‖h1D u‖) ^ p) := fun i => by
        by_cases hi: i.val = 0
        · simp only [if_pos hi]
          have hH_cont: Continuous H := continuous_finsetSum _ fun k _ =>
            (continuous_const.mul (Complex.continuous_exp.comp
              (continuous_const.mul Complex.continuous_ofReal))).mul
              (h1D.continuous.comp (continuous_const.mul continuous_id))
          exact (ENNReal.continuous_ofReal.comp (continuous_norm.comp hH_cont)).measurable.pow_const p
        · simp only [if_neg hi]
          exact (ENNReal.continuous_ofReal.comp (continuous_norm.comp h1D.continuous)).measurable.pow_const p
      rw [hcongr, h_58 _ hmf, Fin.prod_univ_succ]
      simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      calc (∫⁻ u, (ofReal ‖H u‖) ^ p) * (∫⁻ v, (ofReal ‖h1D v‖) ^ p) ^ m
          ≤ ofReal (C_H * ((N: ℝ) + 2)) * (ofReal (C2 ^ p * 2)) ^ m :=
            mul_le_mul' hH_Lp (pow_le_pow_left' hh1D_Lp m)
        _ = ofReal (C_H * ((N: ℝ) + 2) * (C2 ^ p * 2) ^ m) := by
            rw [← ENNReal.ofReal_pow (by positivity), ← ofReal_mul (by positivity)]
    have hcomb: ofReal ((c₀ * (N: ℝ)) ^ p * (2 * δx) ^ m) ≤
        ofReal ((C_sb: ℝ) * (C_H * ((N: ℝ) + 2) * (C2 ^ p * 2) ^ m)) := by
      calc ofReal ((c₀ * (N: ℝ)) ^ p * (2 * δx) ^ m)
          ≤ ∫⁻ x, (h_51 α F x) ^ p := hLHS
        _ ≤ (C_sb: ℝ≥0∞) * ∫⁻ x, (ofReal ‖F x‖) ^ p := hSB F
        _ ≤ (C_sb: ℝ≥0∞) * ofReal (C_H * ((N: ℝ) + 2) * (C2 ^ p * 2) ^ m) :=
            mul_le_mul_of_nonneg_left hRHS zero_le
        _ = ofReal ((C_sb: ℝ) * (C_H * ((N: ℝ) + 2) * (C2 ^ p * 2) ^ m)) := by
            rw [ofReal_coe_nnreal.symm, ← ofReal_mul (NNReal.coe_nonneg C_sb)]
    exact (ofReal_le_ofReal_iff (by positivity)).mp hcomb
  let Kconst: ℝ := (C_sb: ℝ) * C_H * 3 * (C2 ^ p * 2) ^ m / (c₀ ^ p * (2 * δx) ^ m)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 1 ((max Kconst 1) ^ (1 / (p - 1))))
  have hN1: 1 ≤ N := by
    have: (1: ℝ) < (N: ℝ) := lt_of_le_of_lt (le_max_left _ _) hN_gt
    exact_mod_cast this.le
  have hNpos: (0: ℝ) < (N: ℝ) := by positivity
  have hineq := hN_ineq N hN1
  have hNp: (c₀ * (N: ℝ)) ^ p = c₀ ^ p * (N: ℝ) ^ p := Real.mul_rpow hc₀.le hNpos.le
  have hN2: (N: ℝ) + 2 ≤ 3 * (N: ℝ) := by
    have: (1: ℝ) ≤ (N: ℝ) := by exact_mod_cast hN1
    linarith
  have hbd: (N: ℝ) ^ (p - 1) ≤ Kconst := by
    have hden: 0 < c₀ ^ p * (2 * δx) ^ m := by positivity
    rw [hNp] at hineq
    have h1: (N: ℝ) ^ p ≤ Kconst * (N: ℝ) := by
      dsimp [Kconst]
      rw [div_mul_eq_mul_div, le_div_iff₀ hden]
      have h2: (C_sb: ℝ) * (C_H * ((N: ℝ) + 2) * (C2 ^ p * 2) ^ m) ≤
          (C_sb: ℝ) * C_H * 3 * (C2 ^ p * 2) ^ m * (N: ℝ) := by
        have h3: 0 ≤ (C_sb: ℝ) * C_H * (C2 ^ p * 2) ^ m := by positivity
        nlinarith [hN2]
      linarith
    rw [rpow_sub hNpos, rpow_one, div_le_iff₀ hNpos]
    exact h1
  have hlt: Kconst < (N: ℝ) ^ (p - 1) := by
    have hp1: 0 < p - 1 := by linarith
    have hbase: (max Kconst 1) ^ (1 / (p - 1)) < (N: ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hN_gt
    have hpow := rpow_lt_rpow (by positivity) hbase hp1
    rw [← rpow_mul (by positivity), one_div_mul_cancel hp1.ne', rpow_one] at hpow
    exact lt_of_le_of_lt (le_max_left Kconst 1) hpow
  linarith
private lemma h_100 {m K: ℕ} (hm1: 1 ≤ m) (hK_ge1: 1 ≤ K)
    {R C0_h Cm2: ℝ} (hRpos: 0 < R) (hB_le_A: (K: ℝ) ≤ R / 8)
    (hC0_h: 0 < C0_h) (hCm2: 0 < Cm2)
    (hdec0: ∀ u: ℝ, ‖h1D u‖ ≤ C0_h / (1 + |u|)^0)
    (hdecM2: ∀ u: ℝ, ‖h1D u‖ ≤ Cm2 / (1 + |u|) ^ (m + 2))
    (θ: (Fin m → Fin K) → Space (m + 1))
    (hθ_sep: ∀ q q': Fin m → Fin K, ∀ j: Fin m,
      |((q j: ℕ): ℝ) - ((q' j: ℕ): ℝ)| / (8 * ((m + 1: ℕ): ℝ) * (K: ℝ)) ≤ ‖θ q - θ q'‖)
    (U: (Fin m → Fin K) → (Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)))
    (g: (Fin m → Fin K) → SchwartzMap (Space (m + 1)) ℂ)
    (hg_apply: ∀ q (y: Space (m + 1)),
      g q y = ((((R / 8) * (K: ℝ) ^ m)⁻¹: ℝ): ℂ) *
        h_80 R (R / 8) (K: ℝ) (by positivity) (by positivity) ((U q).symm (y + θ q)))
    (y: Space (m + 1)) :
    ‖(∑ q: Fin m → Fin K, g q) y‖ ≤
      C0_h ^ m * Cm2 * (16 * ((m + 1: ℕ): ℝ) * √((m + 1: ℕ): ℝ)) ^ (m + 2) * (3: ℝ) ^ m * 2 := by
  have hBpos: (0: ℝ) < (K: ℝ) := by positivity
  let normFac: ℝ := (R / 8) * (K: ℝ) ^ m
  have hnormFac_pos: 0 < normFac := by dsimp [normFac]; positivity
  have hg_pt: ∀ q: Fin m → Fin K,
      ‖g q y‖ ≤ C0_h ^ m * Cm2 / (1 + ((K: ℝ) / √((m + 1: ℕ): ℝ)) * ‖y + θ q‖) ^ (m + 2) := by
    intro q
    rw [hg_apply q y, norm_mul, Complex.norm_real, norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnormFac_pos)]
    set z: Space (m + 1) := (U q).symm (y + θ q)
    have hz_norm: ‖z‖ = ‖y + θ q‖ := (U q).symm.norm_map (y + θ q)
    rw [h_82, norm_prod, Fin.prod_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero]
    have h0_norm: ‖((R / 8: ℝ): ℂ) * Complex.exp (-2 * π * Complex.I * (R: ℂ) * (z 0: ℂ)) *
        h1D (R / 8 * z 0)‖ = (R / 8) * ‖h1D (R / 8 * z 0)‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, norm_eq_abs, abs_of_pos (by positivity: 0 < R / 8),
        h_61, mul_one]
    have hj_norm: ∀ j: Fin m, ‖((K: ℝ): ℂ) * h1D ((K: ℝ) * z j.succ)‖ =
        (K: ℝ) * ‖h1D ((K: ℝ) * z j.succ)‖ := fun j => by
      rw [norm_mul, Complex.norm_real, norm_eq_abs, abs_of_pos hBpos]
    rw [h0_norm, Finset.prod_congr rfl fun j _ => hj_norm j, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hcancel: normFac⁻¹ * ((R / 8) * ‖h1D (R / 8 * z 0)‖ * ((K: ℝ) ^ m * ∏ j: Fin m, ‖h1D ((K: ℝ) * z j.succ)‖)) =
        ‖h1D (R / 8 * z 0)‖ * ∏ j: Fin m, ‖h1D ((K: ℝ) * z j.succ)‖ := by
      dsimp [normFac]; field_simp [hRpos.ne', hBpos.ne']
    rw [hcancel]
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i: Fin (m + 1) => |z i|) Finset.univ_nonempty
    have hz_le: ‖z‖ ≤ √((m + 1: ℕ): ℝ) * |z i₀| := by
      have hsq: ‖z‖ ^ 2 ≤ ((m + 1: ℕ): ℝ) * |z i₀| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i: Fin (m + 1), ‖z i‖ ^ 2
            ≤ ∑ _i: Fin (m + 1), |z i₀| ^ 2 := Finset.sum_le_sum fun i _ => by
              rw [norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hi₀ i (Finset.mem_univ i)) 2
          _ = ((m + 1: ℕ): ℝ) * |z i₀| ^ 2 := by simp
      have hsq': ‖z‖ ^ 2 ≤ (√((m + 1: ℕ): ℝ) * |z i₀|)^2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; exact hsq
      nlinarith [norm_nonneg z, mul_nonneg (sqrt_nonneg ((m + 1: ℕ): ℝ)) (abs_nonneg (z i₀))]
    have hcoord_ge: ((K: ℝ) / √((m + 1: ℕ): ℝ)) * ‖y + θ q‖ ≤ (K: ℝ) * |z i₀| := by
      rw [← hz_norm, div_mul_eq_mul_div, div_le_iff₀ (sqrt_pos.mpr (by positivity))]
      calc (K: ℝ) * ‖z‖ ≤ (K: ℝ) * (√((m + 1: ℕ): ℝ) * |z i₀|) := mul_le_mul_of_nonneg_left hz_le hBpos.le
        _ = (K: ℝ) * |z i₀| * √((m + 1: ℕ): ℝ) := by ring
    have h0_le: ∀ w: ℝ, ‖h1D w‖ ≤ C0_h := fun w => by simpa using hdec0 w
    revert hcoord_ge
    refine Fin.cases ?_ ?_ i₀
    · intro hz0_ge
      have h0m2: ‖h1D (R / 8 * z 0)‖ ≤ Cm2 / (1 + ((K: ℝ) / √((m + 1: ℕ): ℝ)) * ‖y + θ q‖) ^ (m + 2) := by
        refine (hdecM2 _).trans (div_le_div_of_nonneg_left hCm2.le (by positivity)
          (pow_le_pow_left₀ (by positivity) ?_ (m + 2)))
        rw [abs_mul, abs_of_pos (by positivity: 0 < R / 8)]
        have: (K: ℝ) * |z 0| ≤ R / 8 * |z 0| := mul_le_mul_of_nonneg_right hB_le_A (abs_nonneg _)
        linarith
      have hprod0: ∏ j: Fin m, ‖h1D ((K: ℝ) * z j.succ)‖ ≤ C0_h ^ m := by
        calc ∏ j: Fin m, ‖h1D ((K: ℝ) * z j.succ)‖
            ≤ ∏ _j: Fin m, C0_h := Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => h0_le _)
          _ = C0_h ^ m := by simp
      calc ‖h1D (R / 8 * z 0)‖ * ∏ j: Fin m, ‖h1D ((K: ℝ) * z j.succ)‖
          ≤ (Cm2 / (1 + ((K: ℝ) / √((m + 1: ℕ): ℝ)) * ‖y + θ q‖) ^ (m + 2)) * C0_h ^ m :=
            mul_le_mul h0m2 hprod0 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
        _ = C0_h ^ m * Cm2 / (1 + ((K: ℝ) / √((m + 1: ℕ): ℝ)) * ‖y + θ q‖) ^ (m + 2) := by ring
    · intro j₀ hj₀_ge
      have hjm2: ‖h1D ((K: ℝ) * z j₀.succ)‖ ≤ Cm2 / (1 + ((K: ℝ) / √((m + 1: ℕ): ℝ)) * ‖y + θ q‖) ^ (m + 2) := by
        refine (hdecM2 _).trans (div_le_div_of_nonneg_left hCm2.le (by positivity)
          (pow_le_pow_left₀ (by positivity) ?_ (m + 2)))
        rw [abs_mul, abs_of_pos hBpos]; linarith
      have hprod_rest: ∏ j ∈ Finset.univ.erase j₀, ‖h1D ((K: ℝ) * z j.succ)‖ ≤ C0_h ^ (m - 1) := by
        calc ∏ j ∈ Finset.univ.erase j₀, ‖h1D ((K: ℝ) * z j.succ)‖
            ≤ ∏ _j ∈ Finset.univ.erase j₀, C0_h :=
              Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => h0_le _)
          _ = C0_h ^ (Finset.univ.erase j₀).card := Finset.prod_const _
          _ = C0_h ^ (m - 1) := by rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      have hC0m: C0_h * C0_h ^ (m - 1) = C0_h ^ m := by rw [← pow_succ', Nat.sub_add_cancel hm1]
      calc ‖h1D (R / 8 * z 0)‖ * (‖h1D ((K: ℝ) * z j₀.succ)‖ * ∏ j ∈ Finset.univ.erase j₀, ‖h1D ((K: ℝ) * z j.succ)‖)
          ≤ C0_h * ((Cm2 / (1 + ((K: ℝ) / √((m + 1: ℕ): ℝ)) * ‖y + θ q‖) ^ (m + 2)) * C0_h ^ (m - 1)) := by
            gcongr; exact h0_le _
        _ = (C0_h * C0_h ^ (m - 1)) * Cm2 / (1 + ((K: ℝ) / √((m + 1: ℕ): ℝ)) * ‖y + θ q‖) ^ (m + 2) := by ring
        _ = C0_h ^ m * Cm2 / (1 + ((K: ℝ) / √((m + 1: ℕ): ℝ)) * ‖y + θ q‖) ^ (m + 2) := by rw [hC0m]
  have: Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  have: Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨q₀, _, hq₀⟩ := Finset.exists_min_image Finset.univ (fun q: Fin m → Fin K => ‖y + θ q‖) Finset.univ_nonempty
  let cheb: (Fin m → Fin K) → ℕ := fun q =>
    Finset.univ.sup (fun j: Fin m => Int.natAbs (((q j: ℕ): ℤ) - ((q₀ j: ℕ): ℤ)))
  have hcheb_le: ∀ q, ((cheb q: ℝ) + 1) / (16 * ((m + 1: ℕ): ℝ) * √((m + 1: ℕ): ℝ)) ≤
      1 + ((K: ℝ) / √((m + 1: ℕ): ℝ)) * ‖y + θ q‖ := by
    intro q
    have hcheb_bd: (cheb q: ℝ) / (16 * ((m + 1: ℕ): ℝ) * √((m + 1: ℕ): ℝ)) ≤
        ((K: ℝ) / √((m + 1: ℕ): ℝ)) * ‖y + θ q‖ := by
      by_cases hcz: cheb q = 0
      · simp only [hcz, Nat.cast_zero, zero_div]; positivity
      · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
          (fun j: Fin m => Int.natAbs (((q j: ℕ): ℤ) - ((q₀ j: ℕ): ℤ)))
        have htri: ‖θ q - θ q₀‖ ≤ 2 * ‖y + θ q‖ := by
          have h1: θ q - θ q₀ = (y + θ q) - (y + θ q₀) := by abel
          rw [h1]
          calc ‖(y + θ q) - (y + θ q₀)‖ ≤ ‖y + θ q‖ + ‖y + θ q₀‖ := norm_sub_le _ _
            _ ≤ ‖y + θ q‖ + ‖y + θ q‖ := add_le_add le_rfl (hq₀ q (Finset.mem_univ q))
            _ = 2 * ‖y + θ q‖ := by ring
        have hsep := hθ_sep q q₀ j
        have hcast: (cheb q: ℝ) = |((q j: ℕ): ℝ) - ((q₀ j: ℕ): ℝ)| := by
          dsimp only [cheb]
          rw [hj]
          have h1: (((((q j: ℕ): ℤ) - ((q₀ j: ℕ): ℤ)).natAbs: ℕ): ℝ) =
              |(((((q j: ℕ): ℤ) - ((q₀ j: ℕ): ℤ)): ℤ): ℝ)| := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          push_cast at h1
          exact h1
        rw [hcast]
        have h2 := hsep.trans htri
        have hsqrt_pos: 0 < √((m + 1: ℕ): ℝ) := sqrt_pos.mpr (by positivity)
        rw [div_le_iff₀ (by positivity)]
        have h2' := (div_le_iff₀ (by positivity)).mp h2
        calc |((q j: ℕ): ℝ) - ((q₀ j: ℕ): ℝ)|
            ≤ 2 * ‖y + θ q‖ * (8 * ((m + 1: ℕ): ℝ) * (K: ℝ)) := h2'
          _ = ((K: ℝ) / √((m + 1: ℕ): ℝ)) * ‖y + θ q‖ *
                (16 * ((m + 1: ℕ): ℝ) * √((m + 1: ℕ): ℝ)) := by
              field_simp [hsqrt_pos.ne']; ring
    have h1_le: (1: ℝ) / (16 * ((m + 1: ℕ): ℝ) * √((m + 1: ℕ): ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hsq1: 1 ≤ √((m + 1: ℕ): ℝ) := by rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _)]; push_cast; linarith
      have hm1': (1: ℝ) ≤ ((m + 1: ℕ): ℝ) := by push_cast; linarith
      nlinarith
    rw [add_div]; linarith
  have hcheb_lt: ∀ q, cheb q < K := by
    intro q
    rw [Finset.sup_lt_iff (by omega: 0 < K)]
    intro j _
    have h1 := (q j).isLt; have h2 := (q₀ j).isLt
    omega
  have hcard_d: ∀ d: ℕ, (Finset.univ.filter (fun q: Fin m → Fin K => cheb q = d)).card ≤ (2 * d + 1) ^ m := by
    intro d
    let enc: (Fin m → Fin K) → (Fin m → Fin (2 * d + 1)) := fun q j =>
      if h: (q j: ℕ) + d - (q₀ j: ℕ) < 2 * d + 1 then ⟨(q j: ℕ) + d - (q₀ j: ℕ), h⟩
      else ⟨0, by omega⟩
    have hinj: Set.InjOn enc (Finset.univ.filter (fun q: Fin m → Fin K => cheb q = d)) := by
      intro q1 hq1 q2 hq2 heq
      have hd1: cheb q1 = d := (Finset.mem_filter.mp hq1).2
      have hd2: cheb q2 = d := (Finset.mem_filter.mp hq2).2
      ext j
      have hb1: Int.natAbs (((q1 j: ℕ): ℤ) - ((q₀ j: ℕ): ℤ)) ≤ d :=
        hd1 ▸ Finset.le_sup (f := fun j: Fin m => Int.natAbs (((q1 j: ℕ): ℤ) - ((q₀ j: ℕ): ℤ))) (Finset.mem_univ j)
      have hb2: Int.natAbs (((q2 j: ℕ): ℤ) - ((q₀ j: ℕ): ℤ)) ≤ d :=
        hd2 ▸ Finset.le_sup (f := fun j: Fin m => Int.natAbs (((q2 j: ℕ): ℤ) - ((q₀ j: ℕ): ℤ))) (Finset.mem_univ j)
      have hlt1: (q1 j: ℕ) + d - (q₀ j: ℕ) < 2 * d + 1 := by omega
      have hlt2: (q2 j: ℕ) + d - (q₀ j: ℕ) < 2 * d + 1 := by omega
      have hj := congrArg (fun f => (f j).val) heq
      simp only [enc, dif_pos hlt1, dif_pos hlt2] at hj
      omega
    calc (Finset.univ.filter (fun q: Fin m → Fin K => cheb q = d)).card
        = ((Finset.univ.filter (fun q: Fin m → Fin K => cheb q = d)).image enc).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ: Finset (Fin m → Fin (2 * d + 1))).card := Finset.card_le_card (Finset.subset_univ _)
      _ = (2 * d + 1) ^ m := by simp
  let A_fac: ℝ := C0_h ^ m * Cm2 * (16 * ((m + 1: ℕ): ℝ) * √((m + 1: ℕ): ℝ)) ^ (m + 2)
  have hsum_d: ∀ d ∈ Finset.range K,
      ∑ q ∈ Finset.univ.filter (fun q: Fin m → Fin K => cheb q = d), ‖g q y‖ ≤
        A_fac * (3: ℝ) ^ m * (1 / ((d: ℝ) + 1)^2) := by
    intro d _
    have hpt_d: ∀ q ∈ Finset.univ.filter (fun q: Fin m → Fin K => cheb q = d),
        ‖g q y‖ ≤ A_fac / ((d: ℝ) + 1) ^ (m + 2) := by
      intro q hq
      have hdq: cheb q = d := (Finset.mem_filter.mp hq).2
      have hlow := hcheb_le q
      rw [hdq] at hlow
      refine (hg_pt q).trans ?_
      have hpow := pow_le_pow_left₀ (by positivity) hlow (m + 2)
      calc C0_h ^ m * Cm2 / (1 + ((K: ℝ) / √((m + 1: ℕ): ℝ)) * ‖y + θ q‖) ^ (m + 2)
          ≤ C0_h ^ m * Cm2 / (((d: ℝ) + 1) / (16 * ((m + 1: ℕ): ℝ) * √((m + 1: ℕ): ℝ))) ^ (m + 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
        _ = A_fac / ((d: ℝ) + 1) ^ (m + 2) := by rw [div_pow, div_div_eq_mul_div]
    calc ∑ q ∈ Finset.univ.filter (fun q: Fin m → Fin K => cheb q = d), ‖g q y‖
        ≤ ((Finset.univ.filter (fun q: Fin m → Fin K => cheb q = d)).card: ℝ) *
            (A_fac / ((d: ℝ) + 1) ^ (m + 2)) := by
          calc _ ≤ ∑ _q ∈ Finset.univ.filter (fun q: Fin m → Fin K => cheb q = d),
                (A_fac / ((d: ℝ) + 1) ^ (m + 2)) := Finset.sum_le_sum hpt_d
            _ = _ := by simp
      _ ≤ ((2 * d + 1: ℕ): ℝ) ^ m * (A_fac / ((d: ℝ) + 1) ^ (m + 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast hcard_d d
      _ ≤ (3 * ((d: ℝ) + 1)) ^ m * (A_fac / ((d: ℝ) + 1) ^ (m + 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine pow_le_pow_left₀ (by positivity) ?_ m
          push_cast; linarith
      _ = A_fac * (3: ℝ) ^ m * (1 / ((d: ℝ) + 1)^2) := by
          rw [mul_pow, pow_add _ m 2]
          field_simp [(by positivity: (0: ℝ) < (d: ℝ) + 1).ne']
  have hbasel: ∑ d ∈ Finset.range K, (1 / ((d: ℝ) + 1)^2) ≤ 2 := by
    have htele: ∀ n: ℕ, ∑ d ∈ Finset.range (n + 1), (1 / ((d: ℝ) + 1)^2) ≤ 2 - 1 / ((n: ℝ) + 1) := by
      intro n
      induction n with
      | zero => simp; norm_num
      | succ r ihr =>
        rw [Finset.sum_range_succ]
        have hstep: 1 / (((r + 1: ℕ): ℝ) + 1)^2 ≤ 1 / ((r: ℝ) + 1) - 1 / (((r + 1: ℕ): ℝ) + 1) := by
          have hr1: (0: ℝ) < (r: ℝ) + 1 := by positivity
          have hr2: (0: ℝ) < ((r + 1: ℕ): ℝ) + 1 := by positivity
          rw [div_sub_div _ _ hr1.ne' hr2.ne', one_mul, mul_one,
            div_le_div_iff₀ (sq_pos_of_pos hr2) (mul_pos hr1 hr2)]
          push_cast; nlinarith
        linarith
    obtain ⟨k, rfl⟩: ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    have h := htele k
    linarith [show (0: ℝ) < 1 / ((k: ℝ) + 1) by positivity]
  calc ‖(∑ q: Fin m → Fin K, g q) y‖ = ‖∑ q: Fin m → Fin K, g q y‖ := by rw [sum_apply]
    _ ≤ ∑ q: Fin m → Fin K, ‖g q y‖ := norm_sum_le _ _
    _ = ∑ d ∈ Finset.range K, ∑ q ∈ Finset.univ.filter (fun q: Fin m → Fin K => cheb q = d), ‖g q y‖ := by
        symm; exact Finset.sum_fiberwise_of_maps_to (fun q _ => Finset.mem_range.mpr (hcheb_lt q)) _
    _ ≤ ∑ d ∈ Finset.range K, (A_fac * (3: ℝ) ^ m * (1 / ((d: ℝ) + 1)^2)) := Finset.sum_le_sum hsum_d
    _ = A_fac * (3: ℝ) ^ m * ∑ d ∈ Finset.range K, (1 / ((d: ℝ) + 1)^2) := (Finset.mul_sum _ _ _).symm
    _ ≤ A_fac * (3: ℝ) ^ m * 2 := mul_le_mul_of_nonneg_left hbasel (by positivity)
    _ = C0_h ^ m * Cm2 * (16 * ((m + 1: ℕ): ℝ) * √((m + 1: ℕ): ℝ)) ^ (m + 2) * (3: ℝ) ^ m * 2 := by
        dsimp [A_fac]
private lemma h_101 {m K: ℕ} (hK_ge1: 1 ≤ K) {R C2_h: ℝ} (hRpos: 0 < R) (hC2_h: 0 < C2_h)
    (hh1D_L1: ∫⁻ u: ℝ, ofReal ‖h1D u‖ ≤ ofReal (C2_h * 2))
    (θ: (Fin m → Fin K) → Space (m + 1))
    (U: (Fin m → Fin K) → (Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)))
    (g: (Fin m → Fin K) → SchwartzMap (Space (m + 1)) ℂ)
    (hg_apply: ∀ q (y: Space (m + 1)),
      g q y = ((((R / 8) * (K: ℝ) ^ m)⁻¹: ℝ): ℂ) *
        h_80 R (R / 8) (K: ℝ) (by positivity) (by positivity) ((U q).symm (y + θ q))) :
    ∫⁻ y: Space (m + 1), ofReal ‖(∑ q: Fin m → Fin K, g q) y‖ ≤
      ofReal (8 * (C2_h * 2) ^ (m + 1) / R) := by
  have hBpos: (0: ℝ) < (K: ℝ) := by positivity
  let normFac: ℝ := (R / 8) * (K: ℝ) ^ m
  have hnormFac_pos: 0 < normFac := by dsimp [normFac]; positivity
  let f0: SchwartzMap (Space (m + 1)) ℂ := h_80 R (R / 8) (K: ℝ) (by positivity) hBpos
  have hg_L1: ∀ q: Fin m → Fin K, ∫⁻ y: Space (m + 1), ofReal ‖g q y‖ ≤
      ofReal (8 * (C2_h * 2) ^ (m + 1) / (R * (K: ℝ) ^ m)) := by
    intro q
    have hch1: ∫⁻ y: Space (m + 1), ofReal ‖g q y‖ =
        ofReal normFac⁻¹ * ∫⁻ z: Space (m + 1), ofReal ‖f0 z‖ := by
      have h1: (fun y: Space (m + 1) => ofReal ‖g q y‖) =
          fun y => ofReal normFac⁻¹ * ofReal ‖f0 ((U q).symm (y + θ q))‖ := by
        ext y
        rw [hg_apply q y, norm_mul, Complex.norm_real, norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnormFac_pos), ofReal_mul (inv_pos.mpr hnormFac_pos).le]
      have hm1: Measurable (fun y: Space (m + 1) => ofReal ‖f0 ((U q).symm (y + θ q))‖) :=
        (ENNReal.continuous_ofReal.comp (continuous_norm.comp
          (f0.continuous.comp ((U q).symm.continuous.comp (continuous_id.add continuous_const))))).measurable
      rw [h1, lintegral_const_mul _ hm1]
      congr 1
      have htr := lintegral_add_right_eq_self
        (μ := (volume: Measure (Space (m + 1))))
        (fun y: Space (m + 1) => ofReal ‖f0 ((U q).symm y)‖) (θ q)
      rw [htr]
      have hmp: MeasurePreserving (U q).symm volume volume := (U q).symm.measurePreserving
      exact hmp.lintegral_comp_emb (U q).symm.toHomeomorph.measurableEmbedding
        (fun z: Space (m + 1) => ofReal ‖f0 z‖)
    have hf0_L1: ∫⁻ z: Space (m + 1), ofReal ‖f0 z‖ ≤ ofReal ((C2_h * 2) ^ (m + 1)) := by
      have hcongr: (fun z: Space (m + 1) => ofReal ‖f0 z‖) =
          fun z => ∏ i: Fin (m + 1),
            if i.val = 0 then ofReal ((R / 8) * ‖h1D ((R / 8) * z i)‖)
            else ofReal ((K: ℝ) * ‖h1D ((K: ℝ) * z i)‖) := by
        ext z
        dsimp only [f0]
        rw [h_82, norm_prod, ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hi: i.val = 0
        · simp only [if_pos hi]
          rw [norm_mul, norm_mul, Complex.norm_real, norm_eq_abs,
            abs_of_pos (by positivity: 0 < R / 8), h_61, mul_one]
        · simp only [if_neg hi, norm_mul, Complex.norm_real, norm_eq_abs, abs_of_pos hBpos]
      have hscale: ∀ c: ℝ, 0 < c → ∫⁻ u: ℝ, ofReal (c * ‖h1D (c * u)‖) =
          ∫⁻ v: ℝ, ofReal ‖h1D v‖ := by
        intro c hc
        simp_rw [ofReal_mul hc.le]
        have hmc: Measurable (fun u: ℝ => ofReal ‖h1D (c * u)‖) :=
          (ENNReal.continuous_ofReal.comp (continuous_norm.comp
            (h1D.continuous.comp (continuous_const.mul continuous_id)))).measurable
        rw [lintegral_const_mul _ hmc]
        have hmap := Measure.map_addHaar_smul (μ := (volume: Measure ℝ)) hc.ne'
        rw [Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr hc)] at hmap
        have hch: ∫⁻ v, ofReal ‖h1D v‖ ∂(Measure.map (fun u: ℝ => c • u) volume) =
            ∫⁻ u, ofReal ‖h1D (c * u)‖ := by
          simpa [smul_eq_mul] using lintegral_map_equiv
            (fun v: ℝ => ofReal ‖h1D v‖) (MeasurableEquiv.smul₀ c hc.ne')
        rw [hmap, lintegral_smul_measure, smul_eq_mul] at hch
        rw [← hch, ← mul_assoc, ← ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ofReal_one, one_mul]
      have hmf: ∀ i: Fin (m + 1), Measurable
          (fun u: ℝ => if i.val = 0 then ofReal ((R / 8) * ‖h1D ((R / 8) * u)‖)
            else ofReal ((K: ℝ) * ‖h1D ((K: ℝ) * u)‖)) := fun i => by
        by_cases hi: i.val = 0
        · simp only [if_pos hi]
          exact (ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_norm.comp
            (h1D.continuous.comp (continuous_const.mul continuous_id))))).measurable
        · simp only [if_neg hi]
          exact (ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_norm.comp
            (h1D.continuous.comp (continuous_const.mul continuous_id))))).measurable
      rw [hcongr, h_58 _ hmf, Fin.prod_univ_succ]
      simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero,
        hscale (R / 8) (by positivity), hscale (K: ℝ) hBpos, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ← pow_succ']
      rw [ENNReal.ofReal_pow (by positivity)]
      exact pow_le_pow_left' hh1D_L1 (m + 1)
    rw [hch1]
    calc ofReal normFac⁻¹ * ∫⁻ z, ofReal ‖f0 z‖
        ≤ ofReal normFac⁻¹ * ofReal ((C2_h * 2) ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left hf0_L1 zero_le
      _ = ofReal (8 * (C2_h * 2) ^ (m + 1) / (R * (K: ℝ) ^ m)) := by
          rw [← ofReal_mul (inv_pos.mpr hnormFac_pos).le]
          congr 1; dsimp [normFac]; field_simp [hRpos.ne', hBpos.ne']
  have htri: ∀ y: Space (m + 1),
      ofReal ‖(∑ q: Fin m → Fin K, g q) y‖ ≤ ∑ q: Fin m → Fin K, ofReal ‖g q y‖ := by
    intro y
    have h1: ‖(∑ q: Fin m → Fin K, g q) y‖ ≤ ∑ q: Fin m → Fin K, ‖g q y‖ := by
      rw [sum_apply]; exact norm_sum_le _ _
    calc ofReal ‖(∑ q: Fin m → Fin K, g q) y‖ ≤ ofReal (∑ q, ‖g q y‖) := ofReal_le_ofReal h1
      _ = ∑ q, ofReal ‖g q y‖ := ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _
  calc ∫⁻ y, ofReal ‖(∑ q: Fin m → Fin K, g q) y‖
      ≤ ∫⁻ y, ∑ q: Fin m → Fin K, ofReal ‖g q y‖ := lintegral_mono htri
    _ = ∑ q: Fin m → Fin K, ∫⁻ y, ofReal ‖g q y‖ :=
        lintegral_finsetSum _ fun q _ => (ENNReal.continuous_ofReal.comp (continuous_norm.comp (g q).continuous)).measurable
    _ ≤ ∑ _q: Fin m → Fin K, ofReal (8 * (C2_h * 2) ^ (m + 1) / (R * (K: ℝ) ^ m)) :=
        Finset.sum_le_sum fun q _ => hg_L1 q
    _ = ofReal (8 * (C2_h * 2) ^ (m + 1) / R) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ofReal_mul (Nat.cast_nonneg _)]
        congr 1; push_cast; field_simp [hRpos.ne', hBpos.ne']
private lemma h_102 {m K: ℕ} {α p R R₀ c₀ c₂ δc: ℝ}
    (hp: 1 ≤ p) (hR0: R₀ ≤ R) (hRpos: 0 < R) (hK_ge1: 1 ≤ K)
    (hK_le: (K: ℝ) ≤ (1 / (20 * √((m + 1: ℕ): ℝ))) * √R)
    (hK_ge_half: c₂ / 2 * √R ≤ (K: ℝ)) (hB_le_A: (K: ℝ) ≤ R / 8)
    (hc₀: 0 < c₀) (hc₂_pos: 0 < c₂) (hδc_pos: 0 < δc)
    (hδc_def: δc = 1 / (100 * ((m + 1: ℕ): ℝ) * √((m + 1: ℕ): ℝ)))
    (θ: (Fin m → Fin K) → Space (m + 1))
    (U: (Fin m → Fin K) → (Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)))
    (hU: ∀ q, U q (EuclideanSpace.single (0: Fin (m + 1)) (1: ℝ)) = θ q)
    (hEval: ∀ (R' B: ℝ), R₀ ≤ R' → ∀ (hR'p: 0 < R') (hBp: 0 < B),
      B ≤ (1 / (20 * √((m + 1: ℕ): ℝ))) * √R' →
      ∀ (t: ℝ), 1 / 2 ≤ t → t ≤ 2 → ∀ (x: Space (m + 1)),
        |x 0 - t| ≤ 1 / (100 * R') →
        (∀ i: Fin (m + 1), i.val ≠ 0 → |x i| ≤ 1 / (100 * ((m + 1: ℕ): ℝ) * B)) →
        c₀ * R' ^ (1 / 2 - (α + ((m + 1: ℕ): ℝ) / 2)) * R' * B ^ m ≤
          ((((if 0 < Gamma (α + ((m + 1: ℕ): ℝ) / 2) then (1: ℝ) else -1: ℝ): ℂ) *
            Complex.exp (Complex.I * ((π * (α + ((m + 1: ℕ): ℝ) / 2) / 2 - π / 4: ℝ): ℂ))) *
            h_50 α t (h_80 R' (R' / 8) B (div_pos hR'p (by norm_num)) hBp) x).re) :
    let normFac: ℝ := (R / 8) * (K: ℝ) ^ m
    let f0: SchwartzMap (Space (m + 1)) ℂ := h_80 R (R / 8) (K: ℝ) (by positivity) (by positivity)
    let g: (Fin m → Fin K) → SchwartzMap (Space (m + 1)) ℂ := fun q =>
      ((normFac⁻¹: ℝ): ℂ) •
        SchwartzMap.compSubConstCLM ℂ (-(θ q))
          (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (U q).symm.toContinuousLinearEquiv f0)
    let F: SchwartzMap (Space (m + 1)) ℂ := ∑ q: Fin m → Fin K, g q
    ofReal ((((c₂ / 2) ^ m * (8 * c₀)) * R ^ (-α)) ^ p * (2 * δc) ^ (m + 1) * R ^ (-((m + 1: ℕ): ℝ))) ≤
      ∫⁻ x, (h_51 α F x) ^ p := by
  intro normFac f0 g F
  have hp0: 0 < p := by linarith
  have hBpos: (0: ℝ) < (K: ℝ) := by positivity
  have hnormFac_pos: 0 < normFac := by dsimp [normFac]; positivity
  let a: ℝ := α + ((m + 1: ℕ): ℝ) / 2
  let cLow: ℝ := (c₂ / 2) ^ m * (8 * c₀)
  have hcLow_pos: 0 < cLow := by dsimp [cLow]; positivity
  let e₀: Space (m + 1) := EuclideanSpace.single (0: Fin (m + 1)) (1: ℝ)
  let Q_R: Set (Space (m + 1)) := {x | ∀ i: Fin (m + 1), x i ∈ Icc (-(δc / R)) (δc / R)}
  have hQR_meas: MeasurableSet Q_R := h_59 _ _
  have hQR_vol: volume Q_R = ofReal ((2 * δc) ^ (m + 1) * R ^ (-((m + 1: ℕ): ℝ))) := by
    rw [h_60 _ _ (fun _ => by linarith [div_pos hδc_pos hRpos])]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      show δc / R - -(δc / R) = (2 * δc) / R by ring]
    congr 1
    rw [div_pow, div_eq_mul_inv, ← rpow_natCast R (m + 1), ← rpow_neg hRpos.le]
  let phase: ℂ := ((if 0 < Gamma a then (1: ℝ) else -1: ℝ): ℂ) *
    Complex.exp (Complex.I * ((π * a / 2 - π / 4: ℝ): ℂ))
  have hph1: ‖phase‖ = 1 := by
    dsimp [phase]; rw [norm_mul, Complex.norm_real, norm_eq_abs, Complex.norm_exp]
    have: |if 0 < Gamma a then (1: ℝ) else -1| = 1 := by split_ifs <;> norm_num
    simp [this]
  have hpt: ∀ x ∈ Q_R, ofReal ((cLow * R ^ (-α)) ^ p) ≤ (h_51 α F x) ^ p := by
    intro x hx
    have hle_sup: ofReal ‖h_50 α 1 F x‖ ≤ h_51 α F x :=
      le_iSup (fun t: {t: ℝ // 0 < t} => ofReal ‖h_50 α t.val F x‖) ⟨1, zero_lt_one⟩
    have hx_norm: ‖x‖ ≤ 1 / (100 * ((m + 1: ℕ): ℝ) * R) := by
      have hsq: ‖x‖ ^ 2 ≤ ((m + 1: ℕ): ℝ) * (δc / R)^2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i: Fin (m + 1), ‖x i‖ ^ 2
            ≤ ∑ _i: Fin (m + 1), (δc / R)^2 := Finset.sum_le_sum fun i _ => by
              rw [norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hx i)) 2
          _ = ((m + 1: ℕ): ℝ) * (δc / R)^2 := by simp
      have h1: ((m + 1: ℕ): ℝ) * (δc / R)^2 = (1 / (100 * ((m + 1: ℕ): ℝ) * R))^2 := by
        rw [hδc_def, div_pow, div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        have hm1pos: ((m + 1: ℕ): ℝ) ≠ 0 := by positivity
        field_simp [hm1pos, hRpos.ne']
      rw [h1] at hsq
      nlinarith [norm_nonneg x, show (0: ℝ) ≤ 1 / (100 * ((m + 1: ℕ): ℝ) * R) by positivity]
    have hnorm_ge: cLow * R ^ (-α) ≤ ‖h_50 α 1 F x‖ := by
      have h1: (phase * h_50 α 1 F x).re ≤ ‖h_50 α 1 F x‖ := by
        calc (phase * h_50 α 1 F x).re ≤ ‖phase * h_50 α 1 F x‖ := Complex.re_le_norm _
          _ = ‖h_50 α 1 F x‖ := by rw [norm_mul, hph1, one_mul]
      refine le_trans ?_ h1
      dsimp only [F]
      rw [h_93, Finset.mul_sum, Complex.re_sum]
      have hterm_ge: ∀ q: Fin m → Fin K, 8 * c₀ * R ^ (1 / 2 - a) ≤ (phase * h_50 α 1 (g q) x).re := by
        intro q
        dsimp only [g]
        rw [h_92, h_64, sub_neg_eq_add]
        have hrot: h_50 α 1
            (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (U q).symm.toContinuousLinearEquiv f0) (x + θ q) =
            h_50 α 1 f0 ((U q).symm (x + θ q)) := by
          have h := h_63 α 1 (U q) f0 ((U q).symm (x + θ q))
          simpa [LinearIsometryEquiv.apply_symm_apply] using h
        rw [hrot, show phase * (((normFac⁻¹: ℝ): ℂ) * h_50 α 1 f0 ((U q).symm (x + θ q))) =
          ((normFac⁻¹: ℝ): ℂ) * (phase * h_50 α 1 f0 ((U q).symm (x + θ q))) by ring]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        set z: Space (m + 1) := (U q).symm (x + θ q)
        have hz_eq: z = e₀ + (U q).symm x := by
          dsimp [z, e₀]; rw [map_add, ← hU q, LinearIsometryEquiv.symm_apply_apply]; exact add_comm _ _
        have hux_norm: ‖(U q).symm x‖ ≤ 1 / (100 * ((m + 1: ℕ): ℝ) * R) := by
          rw [(U q).symm.norm_map]; exact hx_norm
        have hz0: |z 0 - 1| ≤ 1 / (100 * R) := by
          rw [hz_eq, PiLp.add_apply]
          simp only [e₀, PiLp.single_apply, ↓reduceIte, add_sub_cancel_left]
          have hc: |((U q).symm x) 0| ≤ ‖(U q).symm x‖ := by
            simpa [norm_eq_abs] using PiLp.norm_apply_le ((U q).symm x) 0
          refine hc.trans (hux_norm.trans ?_)
          have hm1': (1: ℝ) ≤ ((m + 1: ℕ): ℝ) := by push_cast; linarith
          exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
        have hzi: ∀ i: Fin (m + 1), i.val ≠ 0 → |z i| ≤ 1 / (100 * ((m + 1: ℕ): ℝ) * (K: ℝ)) := by
          intro i hi
          rw [hz_eq, PiLp.add_apply]
          have hi0: i ≠ 0 := fun h => hi (by simp [h])
          simp only [e₀, PiLp.single_apply, if_neg hi0, zero_add]
          have hc: |((U q).symm x) i| ≤ ‖(U q).symm x‖ := by
            simpa [norm_eq_abs] using PiLp.norm_apply_le ((U q).symm x) i
          refine hc.trans (hux_norm.trans ?_)
          exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
        have hev := hEval R (K: ℝ) hR0 hRpos hBpos hK_le 1 (by norm_num) (by norm_num) z hz0 hzi
        calc 8 * c₀ * R ^ (1 / 2 - a)
            = normFac⁻¹ * (c₀ * R ^ (1 / 2 - a) * R * (K: ℝ) ^ m) := by
              dsimp [normFac]; field_simp [hRpos.ne', hBpos.ne']
          _ ≤ normFac⁻¹ * (phase * h_50 α 1 f0 z).re :=
              mul_le_mul_of_nonneg_left hev (inv_pos.mpr hnormFac_pos).le
      have hpow_alpha: (√R) ^ m * R ^ (1 / 2 - a) = R ^ (-α) := by
        rw [sqrt_eq_rpow, ← rpow_natCast (R ^ (1 / 2: ℝ)) m, ← rpow_mul hRpos.le,
          ← rpow_add hRpos]
        congr 1; dsimp [a]; push_cast; ring
      calc cLow * R ^ (-α) = ((c₂ / 2) * √R) ^ m * (8 * c₀ * R ^ (1 / 2 - a)) := by
            rw [mul_pow, ← hpow_alpha]; dsimp [cLow]; ring
        _ ≤ (K: ℝ) ^ m * (8 * c₀ * R ^ (1 / 2 - a)) := by gcongr
        _ = ∑ _q: Fin m → Fin K, (8 * c₀ * R ^ (1 / 2 - a)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
              Finset.card_univ, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
        _ ≤ ∑ q: Fin m → Fin K, (phase * h_50 α 1 (g q) x).re := Finset.sum_le_sum fun q _ => hterm_ge q
    rw [← ofReal_rpow_of_nonneg (by positivity) hp0.le]
    exact ENNReal.rpow_le_rpow ((ofReal_le_ofReal hnorm_ge).trans hle_sup) hp0.le
  calc ofReal ((cLow * R ^ (-α)) ^ p * (2 * δc) ^ (m + 1) * R ^ (-((m + 1: ℕ): ℝ)))
      = ofReal ((cLow * R ^ (-α)) ^ p) * volume Q_R := by
        rw [hQR_vol, ← ofReal_mul (by positivity)]; congr 1; ring
    _ = ∫⁻ _x in Q_R, ofReal ((cLow * R ^ (-α)) ^ p) := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ x in Q_R, (h_51 α F x) ^ p := setLIntegral_mono' hQR_meas hpt
    _ ≤ ∫⁻ x, (h_51 α F x) ^ p := setLIntegral_le_lintegral Q_R _
private lemma h_103 (m K: ℕ) (hK_ge1: 1 ≤ K) :
    ∃ θ: (Fin m → Fin K) → Space (m + 1),
      (∀ q, ‖θ q‖ = 1) ∧
      (∀ q q': Fin m → Fin K, ∀ j: Fin m,
        |((q j: ℕ): ℝ) - ((q' j: ℕ): ℝ)| / (8 * ((m + 1: ℕ): ℝ) * (K: ℝ)) ≤ ‖θ q - θ q'‖) := by
  have hBpos: (0: ℝ) < (K: ℝ) := by exact_mod_cast (by omega: 0 < K)
  let v: (Fin m → Fin K) → Space (m + 1) := fun q =>
    WithLp.toLp 2 (Fin.cons (1: ℝ) (fun j: Fin m => ((q j: ℕ): ℝ) / (4 * (K: ℝ))))
  have hv_norm: ∀ q, 1 ≤ ‖v q‖ ∧ ‖v q‖ ≤ √((m + 1: ℕ): ℝ) := by
    intro q
    have hsq: ‖v q‖ ^ 2 = 1 + ∑ j: Fin m, (((q j: ℕ): ℝ) / (4 * (K: ℝ)))^2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp [v]
    have hsum_nn: 0 ≤ ∑ j: Fin m, (((q j: ℕ): ℝ) / (4 * (K: ℝ)))^2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    have hsum_le: ∑ j: Fin m, (((q j: ℕ): ℝ) / (4 * (K: ℝ)))^2 ≤ (m: ℝ) := by
      calc _ ≤ ∑ _j: Fin m, (1: ℝ) := Finset.sum_le_sum fun j _ => by
            have hq: ((q j: ℕ): ℝ) ≤ (K: ℝ) := by exact_mod_cast (q j).isLt.le
            have hdiv: ((q j: ℕ): ℝ) / (4 * (K: ℝ)) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith
            nlinarith [div_nonneg (Nat.cast_nonneg (q j: ℕ)) (by positivity: (0: ℝ) ≤ 4 * (K: ℝ))]
        _ = (m: ℝ) := by simp
    refine ⟨?_, ?_⟩
    · nlinarith [norm_nonneg (v q), hsq, hsum_nn]
    · rw [Real.le_sqrt (norm_nonneg _) (Nat.cast_nonneg _)]
      push_cast; linarith
  let θ: (Fin m → Fin K) → Space (m + 1) := fun q => (‖v q‖⁻¹) • v q
  have hθ_unit: ∀ q, ‖θ q‖ = 1 := fun q => by
    have hv0: 0 < ‖v q‖ := by linarith [(hv_norm q).1]
    rw [norm_smul, norm_eq_abs, abs_of_pos (inv_pos.mpr hv0), inv_mul_cancel₀ hv0.ne']
  refine ⟨θ, hθ_unit, fun q q' j => ?_⟩
  have h1 := hv_norm q
  have h2 := hv_norm q'
  have hθ0_diff: |θ q 0 - θ q' 0| ≤ ‖θ q - θ q'‖ := by
    simpa [PiLp.sub_apply] using PiLp.norm_apply_le (θ q - θ q') (0: Fin (m + 1))
  have hθ0_q: θ q 0 = ‖v q‖⁻¹ := by simp [θ, v]
  have hθ0_q': θ q' 0 = ‖v q'‖⁻¹ := by simp [θ, v]
  have hnorm_diff: |‖v q‖ - ‖v q'‖| ≤ ((m + 1: ℕ): ℝ) * ‖θ q - θ q'‖ := by
    have hne1: ‖v q‖ ≠ 0 := by linarith [h1.1]
    have hne2: ‖v q'‖ ≠ 0 := by linarith [h2.1]
    have hid: ‖v q‖ - ‖v q'‖ = -(‖v q‖ * ‖v q'‖ * (‖v q‖⁻¹ - ‖v q'‖⁻¹)) := by
      field_simp [hne1, hne2]; ring
    rw [hid, abs_neg, abs_mul, abs_mul, abs_of_pos (by linarith [h1.1]), abs_of_pos (by linarith [h2.1]),
      ← hθ0_q, ← hθ0_q']
    have hprod: ‖v q‖ * ‖v q'‖ ≤ ((m + 1: ℕ): ℝ) := by
      calc ‖v q‖ * ‖v q'‖ ≤ √((m + 1: ℕ): ℝ) * √((m + 1: ℕ): ℝ) :=
            mul_le_mul h1.2 h2.2 (by linarith [h2.1]) (sqrt_nonneg _)
        _ = ((m + 1: ℕ): ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    exact mul_le_mul hprod hθ0_diff (abs_nonneg _) (Nat.cast_nonneg _)
  have hv_eq: v q - v q' = ‖v q‖ • (θ q - θ q') + (‖v q‖ - ‖v q'‖) • θ q' := by
    have hne1: ‖v q‖ ≠ 0 := by linarith [h1.1]
    have hne2: ‖v q'‖ ≠ 0 := by linarith [h2.1]
    dsimp [θ]
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hne1, one_smul, sub_smul, smul_smul, smul_smul,
      mul_inv_cancel₀ hne2, one_smul]
    abel
  have hv_le: ‖v q - v q'‖ ≤ 2 * ((m + 1: ℕ): ℝ) * ‖θ q - θ q'‖ := by
    have hsqn: √((m + 1: ℕ): ℝ) ≤ ((m + 1: ℕ): ℝ) := by
      rw [sqrt_le_iff]; exact ⟨Nat.cast_nonneg _, by push_cast; nlinarith⟩
    calc ‖v q - v q'‖ = ‖‖v q‖ • (θ q - θ q') + (‖v q‖ - ‖v q'‖) • θ q'‖ := by rw [hv_eq]
      _ ≤ ‖‖v q‖ • (θ q - θ q')‖ + ‖(‖v q‖ - ‖v q'‖) • θ q'‖ := norm_add_le _ _
      _ = ‖v q‖ * ‖θ q - θ q'‖ + |‖v q‖ - ‖v q'‖| * 1 := by
          rw [norm_smul, norm_smul, norm_eq_abs, norm_eq_abs,
            abs_of_pos (by linarith [h1.1]), hθ_unit q']
      _ ≤ ((m + 1: ℕ): ℝ) * ‖θ q - θ q'‖ + ((m + 1: ℕ): ℝ) * ‖θ q - θ q'‖ := by
          rw [mul_one]
          exact add_le_add (mul_le_mul_of_nonneg_right (h1.2.trans hsqn) (norm_nonneg _)) hnorm_diff
      _ = 2 * ((m + 1: ℕ): ℝ) * ‖θ q - θ q'‖ := by ring
  have hcoord: |((q j: ℕ): ℝ) - ((q' j: ℕ): ℝ)| / (4 * (K: ℝ)) ≤ ‖v q - v q'‖ := by
    have h := PiLp.norm_apply_le (v q - v q') j.succ
    simp only [v, PiLp.sub_apply, norm_eq_abs, Fin.cons_succ] at h
    rw [← sub_div, abs_div, abs_of_pos (by positivity: (0: ℝ) < 4 * (K: ℝ))] at h
    exact h
  calc |((q j: ℕ): ℝ) - ((q' j: ℕ): ℝ)| / (8 * ((m + 1: ℕ): ℝ) * (K: ℝ))
      = (|((q j: ℕ): ℝ) - ((q' j: ℕ): ℝ)| / (4 * (K: ℝ))) / (2 * ((m + 1: ℕ): ℝ)) := by ring
    _ ≤ ‖v q - v q'‖ / (2 * ((m + 1: ℕ): ℝ)) :=
        div_le_div_of_nonneg_right hcoord (by positivity)
    _ ≤ ‖θ q - θ q'‖ := by
        rw [div_le_iff₀ (by positivity)]; linarith
theorem h_104 (n: ℕ) (hn: 2 ≤ n) (α p: ℝ) (hp: 1 ≤ p)
    (hGa: Gamma (α + (n: ℝ) / 2) ≠ 0) (hB: h_52 n α p) :
    -((n: ℝ) - 1) / p ≤ α := by
  by_contra hlt
  push Not at hlt
  obtain ⟨m, rfl⟩: ∃ m: ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1: 1 ≤ m := by omega
  have hp0: 0 < p := by linarith
  have hδ: 0 < -p * α - (m: ℝ) := by
    rw [lt_div_iff₀ hp0] at hlt
    push_cast at hlt; linarith
  let a: ℝ := α + ((m + 1: ℕ): ℝ) / 2
  obtain ⟨C_sb, hSB⟩ := hB
  obtain ⟨R₀, c₀, hR₀4, hc₀, hEval⟩ := h_90 (m + 1) (by omega) α hGa
  obtain ⟨C0_h, hC0_h, hdec0⟩ := h_75 0
  obtain ⟨Cm2, hCm2, hdecM2⟩ := h_75 (m + 2)
  obtain ⟨C2_h, hC2_h, hdec2⟩ := h_75 2
  have hh1D_L1: ∫⁻ u: ℝ, ofReal ‖h1D u‖ ≤ ofReal (C2_h * 2) := by
    calc ∫⁻ u: ℝ, ofReal ‖h1D u‖
        ≤ ∫⁻ u: ℝ, ofReal (C2_h * (1 + |u|) ^ (-(2: ℝ))) := by
          refine lintegral_mono fun u => ofReal_le_ofReal ?_
          have hd := hdec2 u
          rw [div_eq_mul_inv, ← rpow_natCast (1 + |u|) 2, ← rpow_neg (by positivity)] at hd
          exact hd
      _ = ofReal C2_h * ∫⁻ u: ℝ, ofReal ((1 + |u|) ^ (-(2: ℝ))) := by
          simp_rw [ofReal_mul hC2_h.le]
          exact lintegral_const_mul _ (by fun_prop)
      _ ≤ ofReal C2_h * ofReal 2 := mul_le_mul_of_nonneg_left h_94 zero_le
      _ = ofReal (C2_h * 2) := (ofReal_mul hC2_h.le).symm
  let c₂: ℝ := 1 / (20 * √((m + 1: ℕ): ℝ))
  have hc₂_pos: 0 < c₂ := by dsimp [c₂]; positivity
  let C_inf: ℝ := C0_h ^ m * Cm2 * (16 * ((m + 1: ℕ): ℝ) * √((m + 1: ℕ): ℝ)) ^ (m + 2) * (3: ℝ) ^ m * 2
  have hCinf_pos: 0 < C_inf := by dsimp [C_inf]; positivity
  let C_L1: ℝ := 8 * (C2_h * 2) ^ (m + 1)
  have hCL1_pos: 0 < C_L1 := by dsimp [C_L1]; positivity
  let δc: ℝ := 1 / (100 * ((m + 1: ℕ): ℝ) * √((m + 1: ℕ): ℝ))
  have hδc_pos: 0 < δc := by dsimp [δc]; positivity
  let cLow: ℝ := (c₂ / 2) ^ m * (8 * c₀)
  have hcLow_pos: 0 < cLow := by dsimp [cLow]; positivity
  let R_min: ℝ := max R₀ (max (4 / c₂^2) 100)
  have hR_ineq: ∀ R: ℝ, R_min ≤ R →
      (cLow * R ^ (-α)) ^ p * (2 * δc) ^ (m + 1) * R ^ (-((m + 1: ℕ): ℝ)) ≤
        (C_sb: ℝ) * (C_inf ^ (p - 1) * C_L1 / R) := by
    intro R hR
    have hR0: R₀ ≤ R := (le_max_left _ _).trans hR
    have hR4c: 4 / c₂^2 ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
    have hR100: 100 ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
    have hRpos: 0 < R := by linarith
    let K: ℕ := Nat.floor (c₂ * √R)
    have hc2sq: 2 ≤ c₂ * √R := by
      have h1: 4 ≤ R * c₂^2 := (div_le_iff₀ (sq_pos_of_pos hc₂_pos)).mp hR4c
      have h2: (2: ℝ)^2 ≤ (c₂ * √R)^2 := by
        rw [mul_pow, Real.sq_sqrt hRpos.le]; linarith
      nlinarith [mul_nonneg hc₂_pos.le (sqrt_nonneg R)]
    have hK_ge1: 1 ≤ K := by
      have: (2: ℝ) ≤ (K: ℝ) + 1 := hc2sq.trans (Nat.lt_floor_add_one _).le
      exact_mod_cast (show (1: ℝ) ≤ (K: ℝ) by linarith)
    have hK_le: (K: ℝ) ≤ c₂ * √R := Nat.floor_le (by positivity)
    have hK_ge_half: c₂ / 2 * √R ≤ (K: ℝ) := by
      have h1: c₂ * √R < (K: ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    have hBpos: (0: ℝ) < (K: ℝ) := by positivity
    have hB_le_A: (K: ℝ) ≤ R / 8 := by
      have hc2_le: c₂ ≤ 1 / 20 := by
        dsimp [c₂]
        have h1: (1: ℝ) ≤ √((m + 1: ℕ): ℝ) := by
          rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _)]; push_cast; linarith
        rw [one_div, one_div, inv_le_inv₀ (by positivity) (by norm_num)]
        linarith
      have hsqR: √R ≤ R := by
        rw [sqrt_le_iff]; exact ⟨hRpos.le, by nlinarith⟩
      nlinarith
    obtain ⟨θ, hθ_unit, hθ_sep⟩ := h_103 m K hK_ge1
    let e₀: Space (m + 1) := EuclideanSpace.single (0: Fin (m + 1)) (1: ℝ)
    have he₀_unit: ‖e₀‖ = 1 := by simp [e₀]
    choose U hU using fun q => h_53 e₀ (θ q) he₀_unit (hθ_unit q)
    let f0: SchwartzMap (Space (m + 1)) ℂ := h_80 R (R / 8) (K: ℝ) (by positivity) hBpos
    let normFac: ℝ := (R / 8) * (K: ℝ) ^ m
    have hnormFac_pos: 0 < normFac := by dsimp [normFac]; positivity
    let g: (Fin m → Fin K) → SchwartzMap (Space (m + 1)) ℂ := fun q =>
      ((normFac⁻¹: ℝ): ℂ) •
        SchwartzMap.compSubConstCLM ℂ (-(θ q))
          (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (U q).symm.toContinuousLinearEquiv f0)
    let F: SchwartzMap (Space (m + 1)) ℂ := ∑ q: Fin m → Fin K, g q
    have hg_apply: ∀ q (y: Space (m + 1)), g q y = ((normFac⁻¹: ℝ): ℂ) * f0 ((U q).symm (y + θ q)) := by
      intro q y
      simp only [g, smul_apply, SchwartzMap.compSubConstCLM_apply,
        SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, smul_eq_mul, sub_neg_eq_add]
      rfl
    have hF_inf: ∀ y: Space (m + 1), ‖F y‖ ≤ C_inf := fun y =>
      h_100 hm1 hK_ge1 hRpos hB_le_A hC0_h hCm2 hdec0 hdecM2 θ hθ_sep U g hg_apply y
    have hF_L1: ∫⁻ y: Space (m + 1), ofReal ‖F y‖ ≤ ofReal (C_L1 / R) :=
      h_101 hK_ge1 hRpos hC2_h hh1D_L1 θ U g hg_apply
    have hF_Lp: ∫⁻ y, (ofReal ‖F y‖) ^ p ≤ ofReal (C_inf ^ (p - 1) * C_L1 / R) := by
      calc ∫⁻ y, (ofReal ‖F y‖) ^ p
          ≤ ∫⁻ y, ofReal (C_inf ^ (p - 1)) * ofReal ‖F y‖ := by
            refine lintegral_mono fun y => ?_
            rw [ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
              ← ofReal_mul (rpow_pos_of_pos hCinf_pos _).le]
            refine ofReal_le_ofReal ?_
            by_cases h0: ‖F y‖ = 0
            · simp [h0, Real.zero_rpow hp0.ne']
            · have hpos: 0 < ‖F y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
              calc ‖F y‖ ^ p = ‖F y‖ ^ (p - 1) * ‖F y‖ := by rw [← rpow_add_one hpos.ne', sub_add_cancel]
                _ ≤ C_inf ^ (p - 1) * ‖F y‖ :=
                    mul_le_mul_of_nonneg_right (rpow_le_rpow hpos.le (hF_inf y) (by linarith)) hpos.le
        _ = ofReal (C_inf ^ (p - 1)) * ∫⁻ y, ofReal ‖F y‖ :=
            lintegral_const_mul _ (ENNReal.continuous_ofReal.comp (continuous_norm.comp F.continuous)).measurable
        _ ≤ ofReal (C_inf ^ (p - 1)) * ofReal (C_L1 / R) := mul_le_mul_of_nonneg_left hF_L1 zero_le
        _ = ofReal (C_inf ^ (p - 1) * C_L1 / R) := by
            rw [← ofReal_mul (rpow_pos_of_pos hCinf_pos _).le]; congr 1; ring
    have hLHS: ofReal ((cLow * R ^ (-α)) ^ p * (2 * δc) ^ (m + 1) * R ^ (-((m + 1: ℕ): ℝ))) ≤
        ∫⁻ x, (h_51 α F x) ^ p :=
      h_102 hp hR0 hRpos hK_ge1 hK_le hK_ge_half hB_le_A hc₀ hc₂_pos hδc_pos rfl θ U hU
        (fun R' B hR' hR'p hBp hBR' t ht1 ht2 x hx0 hxi => by
          simpa only [Nat.add_sub_cancel] using hEval R' B hR' hR'p hBp hBR' t ht1 ht2 x hx0 hxi)
    have hcomb: ofReal ((cLow * R ^ (-α)) ^ p * (2 * δc) ^ (m + 1) * R ^ (-((m + 1: ℕ): ℝ))) ≤
        ofReal ((C_sb: ℝ) * (C_inf ^ (p - 1) * C_L1 / R)) := by
      calc _ ≤ ∫⁻ x, (h_51 α F x) ^ p := hLHS
        _ ≤ (C_sb: ℝ≥0∞) * ∫⁻ x, (ofReal ‖F x‖) ^ p := hSB F
        _ ≤ (C_sb: ℝ≥0∞) * ofReal (C_inf ^ (p - 1) * C_L1 / R) := mul_le_mul_of_nonneg_left hF_Lp zero_le
        _ = ofReal ((C_sb: ℝ) * (C_inf ^ (p - 1) * C_L1 / R)) := by
            rw [ofReal_coe_nnreal.symm, ← ofReal_mul (NNReal.coe_nonneg C_sb)]
    exact (ofReal_le_ofReal_iff (by positivity)).mp hcomb
  let Kfin: ℝ := (C_sb: ℝ) * C_inf ^ (p - 1) * C_L1 / (cLow ^ p * (2 * δc) ^ (m + 1))
  let Rbig: ℝ := max R_min ((max Kfin 1 + 1) ^ (1 / (-p * α - (m: ℝ))))
  have hRbig_pos: 0 < Rbig := lt_of_lt_of_le (by dsimp [R_min]; positivity) (le_max_left _ _)
  have hineq := hR_ineq Rbig (le_max_left _ _)
  have hpow_comb: (cLow * Rbig ^ (-α)) ^ p * (2 * δc) ^ (m + 1) * Rbig ^ (-((m + 1: ℕ): ℝ)) * Rbig =
      cLow ^ p * (2 * δc) ^ (m + 1) * Rbig ^ (-p * α - (m: ℝ)) := by
    rw [Real.mul_rpow hcLow_pos.le (rpow_pos_of_pos hRbig_pos _).le,
      ← rpow_mul hRbig_pos.le]
    have hrr: Rbig ^ (-α * p) * Rbig ^ (-((m + 1: ℕ): ℝ)) * Rbig = Rbig ^ (-p * α - (m: ℝ)) := by
      rw [← rpow_add hRbig_pos, ← rpow_add_one hRbig_pos.ne']
      congr 1; push_cast; ring
    calc cLow ^ p * Rbig ^ (-α * p) * (2 * δc) ^ (m + 1) * Rbig ^ (-((m + 1: ℕ): ℝ)) * Rbig
        = cLow ^ p * (2 * δc) ^ (m + 1) * (Rbig ^ (-α * p) * Rbig ^ (-((m + 1: ℕ): ℝ)) * Rbig) := by ring
      _ = _ := by rw [hrr]
  have hle_Kfin: Rbig ^ (-p * α - (m: ℝ)) ≤ Kfin := by
    have hmul := mul_le_mul_of_nonneg_right hineq hRbig_pos.le
    rw [hpow_comb] at hmul
    have hcancel: (C_sb: ℝ) * (C_inf ^ (p - 1) * C_L1 / Rbig) * Rbig =
        (C_sb: ℝ) * C_inf ^ (p - 1) * C_L1 := by field_simp [hRbig_pos.ne']
    rw [hcancel] at hmul
    dsimp [Kfin]
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hmul
  have hgt_Kfin: Kfin < Rbig ^ (-p * α - (m: ℝ)) := by
    have h1: (max Kfin 1 + 1) ^ (1 / (-p * α - (m: ℝ))) ≤ Rbig := le_max_right _ _
    have h2 := rpow_le_rpow (by positivity) h1 hδ.le
    rw [← rpow_mul (by positivity), one_div_mul_cancel hδ.ne', rpow_one] at h2
    linarith only [h2, le_max_left Kfin 1]
  exact not_lt_of_ge hle_Kfin hgt_Kfin
lemma h_105 {n: ℕ} (M: ℕ) (f: SchwartzMap (Space n) ℂ) :
    Integrable (fun ξ: Space n => (1 + ‖ξ‖) ^ M * ‖(𝓕 (f: Space n → ℂ)) ξ‖) volume := by
  let Ff: SchwartzMap (Space n) ℂ := 𝓕 f
  have h1: Integrable (fun ξ: Space n => (1: ℝ) * ‖Ff ξ‖) volume := by
    simpa using Ff.integrable.norm
  have h2: Integrable (fun ξ: Space n => ‖ξ‖ ^ M * ‖Ff ξ‖) volume := by
    simpa [norm_mul, norm_pow, norm_norm] using (SchwartzMap.integrable_pow_mul volume Ff M).norm
  have hcoe: ∀ ξ: Space n, (𝓕 (f: Space n → ℂ)) ξ = Ff ξ := fun _ => rfl
  simp_rw [hcoe]
  refine ((h1.add h2).const_mul ((2: ℝ) ^ M)).mono' (by fun_prop) (Eventually.of_forall fun ξ => ?_)
  rw [norm_eq_abs, abs_of_nonneg (by positivity)]
  have hpow: (1 + ‖ξ‖) ^ M ≤ 2 ^ M * (1 + ‖ξ‖ ^ M) := by
    by_cases h: ‖ξ‖ ≤ 1
    · calc (1 + ‖ξ‖) ^ M ≤ (2: ℝ) ^ M := pow_le_pow_left₀ (by positivity) (by linarith) M
        _ ≤ 2 ^ M * (1 + ‖ξ‖ ^ M) := by nlinarith [pow_nonneg (norm_nonneg ξ) M, pow_pos (by norm_num: (0: ℝ) < 2) M]
    · push Not at h
      calc (1 + ‖ξ‖) ^ M ≤ (2 * ‖ξ‖) ^ M := pow_le_pow_left₀ (by positivity) (by linarith) M
        _ = 2 ^ M * ‖ξ‖ ^ M := mul_pow 2 ‖ξ‖ M
        _ ≤ 2 ^ M * (1 + ‖ξ‖ ^ M) := by nlinarith [pow_pos (by norm_num: (0: ℝ) < 2) M]
  calc (1 + ‖ξ‖) ^ M * ‖Ff ξ‖ ≤ 2 ^ M * (1 + ‖ξ‖ ^ M) * ‖Ff ξ‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = 2 ^ M * (1 * ‖Ff ξ‖ + ‖ξ‖ ^ M * ‖Ff ξ‖) := by ring
lemma h_106 {n: ℕ} (β t: ℝ) (f: SchwartzMap (Space n) ℂ) (x: Space n) :
    HasDerivAt (fun τ: ℝ => h_50 β τ f x)
      (∫ ξ: Space n, 𝐞 (inner ℝ ξ x) •
        (((-2 * π^2 * t * ‖ξ‖ ^ 2 * Gamma (β + (n: ℝ) / 2) *
          G (β + (n: ℝ) / 2 + 1) ((π * (t * ‖ξ‖))^2): ℝ): ℂ) *
          (𝓕 (f: Space n → ℂ)) ξ)) t := by
  let a: ℝ := β + (n: ℝ) / 2
  let F: ℝ → Space n → ℂ := fun τ ξ =>
    𝐞 (inner ℝ ξ x) • ((h_49 n β (τ * ‖ξ‖): ℂ) * (𝓕 (f: Space n → ℂ)) ξ)
  let F': ℝ → Space n → ℂ := fun τ ξ =>
    𝐞 (inner ℝ ξ x) •
      (((-2 * π^2 * τ * ‖ξ‖ ^ 2 * Gamma a *
        G (a + 1) ((π * (τ * ‖ξ‖))^2): ℝ): ℂ) * (𝓕 (f: Space n → ℂ)) ξ)
  have hFeq: (fun τ: ℝ => h_50 β τ f x) = fun τ => ∫ ξ: Space n, F τ ξ := by
    ext τ; unfold h_50; exact Real.fourierInv_eq _ _
  rw [hFeq]
  let T: ℝ := |t| + 1
  have hTpos: 0 < T := by dsimp [T]; positivity
  obtain ⟨CG, hCG, hG⟩ := h_48 (a + 1)
  let M: ℕ := Nat.ceil (max (0: ℝ) (1 / 2 - (a + 1)))
  have hM: max (0: ℝ) (1 / 2 - (a + 1)) ≤ (M: ℝ) := Nat.le_ceil _
  let Cbd: ℝ := 2 * π^2 * T * |Gamma a| * CG * (1 + T) ^ M
  let bound: Space n → ℝ := fun ξ => Cbd * ((1 + ‖ξ‖) ^ (M + 2) * ‖(𝓕 (f: Space n → ℂ)) ξ‖)
  have hbound_int: Integrable bound volume :=
    (h_105 (M + 2) f).const_mul Cbd
  let Ff: SchwartzMap (Space n) ℂ := 𝓕 f
  have hmeas_F: ∀ τ: ℝ, AEStronglyMeasurable (F τ) volume := fun τ => by
    have hcont: Continuous (F τ) := by
      have h1: Continuous (fun ξ: Space n => (𝐞 (inner ℝ ξ x): ℂ)) :=
        continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const))
      have h2: Continuous (fun ξ: Space n => (h_49 n β (τ * ‖ξ‖): ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_const.mul ((h_7 a).comp
          ((continuous_const.mul (continuous_const.mul continuous_norm)).pow 2)))
      have h3: Continuous (fun ξ: Space n => (𝓕 (f: Space n → ℂ)) ξ) := Ff.continuous
      exact (h1.mul (h2.mul h3))
    exact hcont.aestronglyMeasurable
  have hmeas_F': AEStronglyMeasurable (F' t) volume := by
    have hcont: Continuous (F' t) := by
      have h1: Continuous (fun ξ: Space n => (𝐞 (inner ℝ ξ x): ℂ)) :=
        continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const))
      have h2: Continuous (fun ξ: Space n =>
          ((-2 * π^2 * t * ‖ξ‖ ^ 2 * Gamma a * G (a + 1) ((π * (t * ‖ξ‖))^2): ℝ): ℂ)) :=
        Complex.continuous_ofReal.comp ((((continuous_const.mul (continuous_norm.pow 2)).mul continuous_const).mul
          ((h_7 (a + 1)).comp ((continuous_const.mul (continuous_const.mul continuous_norm)).pow 2))))
      have h3: Continuous (fun ξ: Space n => (𝓕 (f: Space n → ℂ)) ξ) := Ff.continuous
      exact (h1.mul (h2.mul h3))
    exact hcont.aestronglyMeasurable
  have hF_int: Integrable (F t) volume := by
    have h1 := h_91 β t f
    refine h1.norm.mono' (hmeas_F t) (Eventually.of_forall fun ξ => ?_)
    dsimp [F]
    rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
  have h_bound: ∀ᵐ ξ ∂volume, ∀ τ ∈ Metric.ball t 1, ‖F' τ ξ‖ ≤ bound ξ := by
    refine Eventually.of_forall fun ξ τ hτ => ?_
    have hτ_le: |τ| ≤ T := by
      rw [Metric.mem_ball, Real.dist_eq] at hτ
      have := abs_sub_abs_le_abs_sub τ t
      dsimp [T]; linarith
    dsimp [F', bound]
    rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul, norm_mul, Complex.norm_real, norm_eq_abs]
    have hGe: |G (a + 1) ((π * (τ * ‖ξ‖))^2)| ≤ CG * (1 + T) ^ M * (1 + ‖ξ‖) ^ M := by
      rw [show (π * (τ * ‖ξ‖))^2 = (π * (|τ| * ‖ξ‖))^2 by rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_abs]]
      have h1 := hG (|τ| * ‖ξ‖) (by positivity)
      have h2: (1 + |τ| * ‖ξ‖) ^ (max (0: ℝ) (1 / 2 - (a + 1))) ≤ (1 + |τ| * ‖ξ‖) ^ (M: ℝ) :=
        rpow_le_rpow_of_exponent_le (by linarith [mul_nonneg (abs_nonneg τ) (norm_nonneg ξ)]) hM
      rw [rpow_natCast] at h2
      have h3: (1 + |τ| * ‖ξ‖) ^ M ≤ (1 + T) ^ M * (1 + ‖ξ‖) ^ M := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg ξ, abs_nonneg τ]) M
      calc |G (a + 1) ((π * (|τ| * ‖ξ‖))^2)|
          ≤ CG * (1 + |τ| * ‖ξ‖) ^ (max (0: ℝ) (1 / 2 - (a + 1))) := h1
        _ ≤ CG * ((1 + T) ^ M * (1 + ‖ξ‖) ^ M) := mul_le_mul_of_nonneg_left (h2.trans h3) hCG.le
        _ = CG * (1 + T) ^ M * (1 + ‖ξ‖) ^ M := by ring
    have hnorm2: ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖)^2 := pow_le_pow_left₀ (norm_nonneg ξ) (by linarith) 2
    have hcoef: |-2 * π^2 * τ * ‖ξ‖ ^ 2 * Gamma a * G (a + 1) ((π * (τ * ‖ξ‖))^2)| ≤
        Cbd * (1 + ‖ξ‖) ^ (M + 2) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos,
        abs_of_pos (sq_pos_of_pos pi_pos), abs_of_nonneg (sq_nonneg ‖ξ‖)]
      calc 2 * π^2 * |τ| * ‖ξ‖ ^ 2 * |Gamma a| * |G (a + 1) ((π * (τ * ‖ξ‖))^2)|
          ≤ 2 * π^2 * T * (1 + ‖ξ‖)^2 * |Gamma a| * (CG * (1 + T) ^ M * (1 + ‖ξ‖) ^ M) := by
            gcongr
        _ = Cbd * (1 + ‖ξ‖) ^ (M + 2) := by
            dsimp [Cbd]; rw [pow_add]; ring
    calc |-2 * π^2 * τ * ‖ξ‖ ^ 2 * Gamma a * G (a + 1) ((π * (τ * ‖ξ‖))^2)| *
          ‖(𝓕 (f: Space n → ℂ)) ξ‖
        ≤ (Cbd * (1 + ‖ξ‖) ^ (M + 2)) * ‖(𝓕 (f: Space n → ℂ)) ξ‖ :=
          mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
      _ = Cbd * ((1 + ‖ξ‖) ^ (M + 2) * ‖(𝓕 (f: Space n → ℂ)) ξ‖) := by ring
  have h_diff: ∀ᵐ ξ ∂volume, ∀ τ ∈ Metric.ball t 1, HasDerivAt (fun s => F s ξ) (F' τ ξ) τ := by
    refine Eventually.of_forall fun ξ τ _ => ?_
    have hsq: HasDerivAt (fun s: ℝ => (π * (s * ‖ξ‖))^2) (2 * π^2 * τ * ‖ξ‖ ^ 2) τ := by
      have h1: HasDerivAt (fun s: ℝ => π * (s * ‖ξ‖)) (π * ‖ξ‖) τ := by
        simpa [mul_assoc] using ((hasDerivAt_id τ).mul_const ‖ξ‖).const_mul π
      exact (h1.pow 2).congr_deriv (by ring)
    have hG_d: HasDerivAt (fun s: ℝ => h_49 n β (s * ‖ξ‖))
        (-2 * π^2 * τ * ‖ξ‖ ^ 2 * Gamma a * G (a + 1) ((π * (τ * ‖ξ‖))^2)) τ := by
      unfold h_49
      have h1 := ((h_6 a ((π * (τ * ‖ξ‖))^2)).comp τ hsq).const_mul (Gamma a)
      exact h1.congr_deriv (by ring)
    have hC := (hG_d.ofReal_comp.mul_const ((𝓕 (f: Space n → ℂ)) ξ)).const_mul (𝐞 (inner ℝ ξ x): ℂ)
    simpa only [F, F', Circle.smul_def, smul_eq_mul] using hC
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t zero_lt_one)
    (Eventually.of_forall hmeas_F) hF_int hmeas_F' h_bound hbound_int h_diff).2
lemma h_107 {n: ℕ} {α: ℝ} (ha: α + (n: ℝ) / 2 ≠ 0) (t: ℝ)
    (f: SchwartzMap (Space n) ℂ) (x: Space n) :
    h_50 α t f x =
      h_50 (α + 1) t f x +
        ((t / (2 * (α + (n: ℝ) / 2)): ℝ): ℂ) * deriv (fun τ: ℝ => h_50 (α + 1) τ f x) t := by
  let a: ℝ := α + (n: ℝ) / 2
  have ha': a ≠ 0 := ha
  have hderiv := h_106 (α + 1) t f x
  rw [hderiv.deriv]
  have ha1: α + 1 + (n: ℝ) / 2 = a + 1 := by dsimp [a]; ring
  have hG1: Gamma (a + 1) = a * Gamma a := Gamma_add_one ha'
  have hint1: Integrable (fun ξ: Space n =>
      𝐞 (inner ℝ ξ x) • ((h_49 n (α + 1) (t * ‖ξ‖): ℂ) * (𝓕 (f: Space n → ℂ)) ξ)) volume := by
    refine (h_91 (α + 1) t f).norm.mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · have h1: Continuous (fun ξ: Space n => (𝐞 (inner ℝ ξ x): ℂ)) :=
        continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const))
      exact (h1.mul ((Complex.continuous_ofReal.comp (continuous_const.mul ((h_7 (α + 1 + (n: ℝ) / 2)).comp
        ((continuous_const.mul (continuous_const.mul continuous_norm)).pow 2)))).mul
        ((𝓕 f: SchwartzMap (Space n) ℂ).continuous))).aestronglyMeasurable
    · rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
  have hint2: Integrable (fun ξ: Space n =>
      ((t / (2 * a): ℝ): ℂ) * (𝐞 (inner ℝ ξ x) •
        (((-2 * π^2 * t * ‖ξ‖ ^ 2 * Gamma (α + 1 + (n: ℝ) / 2) *
          G (α + 1 + (n: ℝ) / 2 + 1) ((π * (t * ‖ξ‖))^2): ℝ): ℂ) *
          (𝓕 (f: Space n → ℂ)) ξ))) volume := by
    obtain ⟨CG, hCG, hG⟩ := h_48 (a + 2)
    let M: ℕ := Nat.ceil (max (0: ℝ) (1 / 2 - (a + 2)))
    have hM: max (0: ℝ) (1 / 2 - (a + 2)) ≤ (M: ℝ) := Nat.le_ceil _
    let Cbd: ℝ := |t / (2 * a)| * (2 * π^2 * |t| * |Gamma (a + 1)| * CG * (1 + |t|) ^ M)
    refine ((h_105 (M + 2) f).const_mul Cbd).mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · have h1: Continuous (fun ξ: Space n => (𝐞 (inner ℝ ξ x): ℂ)) :=
        continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const))
      have h2: Continuous (fun ξ: Space n =>
          ((-2 * π^2 * t * ‖ξ‖ ^ 2 * Gamma (α + 1 + (n: ℝ) / 2) *
            G (α + 1 + (n: ℝ) / 2 + 1) ((π * (t * ‖ξ‖))^2): ℝ): ℂ)) :=
        Complex.continuous_ofReal.comp ((((continuous_const.mul (continuous_norm.pow 2)).mul continuous_const).mul
          ((h_7 (α + 1 + (n: ℝ) / 2 + 1)).comp
            ((continuous_const.mul (continuous_const.mul continuous_norm)).pow 2))))
      exact (continuous_const.mul (h1.mul (h2.mul ((𝓕 f: SchwartzMap (Space n) ℂ).continuous)))).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, norm_eq_abs, Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul,
        norm_mul, Complex.norm_real, norm_eq_abs, ha1, show a + 1 + 1 = a + 2 by ring]
      have hGe: |G (a + 2) ((π * (t * ‖ξ‖))^2)| ≤ CG * (1 + |t|) ^ M * (1 + ‖ξ‖) ^ M := by
        rw [show (π * (t * ‖ξ‖))^2 = (π * (|t| * ‖ξ‖))^2 by rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_abs]]
        have h1 := hG (|t| * ‖ξ‖) (by positivity)
        have h2: (1 + |t| * ‖ξ‖) ^ (max (0: ℝ) (1 / 2 - (a + 2))) ≤ (1 + |t| * ‖ξ‖) ^ (M: ℝ) :=
          rpow_le_rpow_of_exponent_le (by linarith [mul_nonneg (abs_nonneg t) (norm_nonneg ξ)]) hM
        rw [rpow_natCast] at h2
        have h3: (1 + |t| * ‖ξ‖) ^ M ≤ (1 + |t|) ^ M * (1 + ‖ξ‖) ^ M := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith [abs_nonneg t, norm_nonneg ξ]) M
        calc |G (a + 2) ((π * (|t| * ‖ξ‖))^2)| ≤ CG * (1 + |t| * ‖ξ‖) ^ (max (0: ℝ) (1 / 2 - (a + 2))) := h1
          _ ≤ CG * ((1 + |t|) ^ M * (1 + ‖ξ‖) ^ M) := mul_le_mul_of_nonneg_left (h2.trans h3) hCG.le
          _ = CG * (1 + |t|) ^ M * (1 + ‖ξ‖) ^ M := by ring
      have hnorm2: ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖)^2 := pow_le_pow_left₀ (norm_nonneg ξ) (by linarith) 2
      have hcoef: |-2 * π^2 * t * ‖ξ‖ ^ 2 * Gamma (a + 1) * G (a + 2) ((π * (t * ‖ξ‖))^2)| ≤
          2 * π^2 * |t| * |Gamma (a + 1)| * CG * (1 + |t|) ^ M * (1 + ‖ξ‖) ^ (M + 2) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos,
          abs_of_pos (sq_pos_of_pos pi_pos), abs_of_nonneg (sq_nonneg ‖ξ‖)]
        calc 2 * π^2 * |t| * ‖ξ‖ ^ 2 * |Gamma (a + 1)| * |G (a + 2) ((π * (t * ‖ξ‖))^2)|
            ≤ 2 * π^2 * |t| * (1 + ‖ξ‖)^2 * |Gamma (a + 1)| * (CG * (1 + |t|) ^ M * (1 + ‖ξ‖) ^ M) := by gcongr
          _ = 2 * π^2 * |t| * |Gamma (a + 1)| * CG * (1 + |t|) ^ M * (1 + ‖ξ‖) ^ (M + 2) := by
              rw [pow_add]; ring
      calc |t / (2 * a)| * (|-2 * π^2 * t * ‖ξ‖ ^ 2 * Gamma (a + 1) * G (a + 2) ((π * (t * ‖ξ‖))^2)| *
            ‖(𝓕 (f: Space n → ℂ)) ξ‖)
          ≤ |t / (2 * a)| * ((2 * π^2 * |t| * |Gamma (a + 1)| * CG * (1 + |t|) ^ M * (1 + ‖ξ‖) ^ (M + 2)) *
            ‖(𝓕 (f: Space n → ℂ)) ξ‖) := by gcongr
        _ = Cbd * ((1 + ‖ξ‖) ^ (M + 2) * ‖(𝓕 (f: Space n → ℂ)) ξ‖) := by dsimp [Cbd]; ring
  rw [h_50, h_50, Real.fourierInv_eq, Real.fourierInv_eq,
    ← integral_const_mul, ← integral_add hint1 hint2]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  have hrec := h_8 a ((π * (t * ‖ξ‖))^2)
  have hmult: h_49 n α (t * ‖ξ‖) = h_49 n (α + 1) (t * ‖ξ‖) +
      (t / (2 * a)) * (-2 * π^2 * t * ‖ξ‖ ^ 2 * Gamma (α + 1 + (n: ℝ) / 2) *
        G (α + 1 + (n: ℝ) / 2 + 1) ((π * (t * ‖ξ‖))^2)) := by
    unfold h_49
    rw [ha1, show a + 1 + 1 = a + 2 by ring, hG1]
    have hmul: (t / (2 * a)) * (-2 * π^2 * t * ‖ξ‖ ^ 2 * (a * Gamma a) *
        G (a + 2) ((π * (t * ‖ξ‖))^2)) =
        -Gamma a * ((π * (t * ‖ξ‖))^2 * G (a + 2) ((π * (t * ‖ξ‖))^2)) := by
      field_simp [ha']
    rw [hmul, show Gamma a * G a ((π * (t * ‖ξ‖))^2) =
      Gamma a * (a * G (a + 1) ((π * (t * ‖ξ‖))^2) -
        (π * (t * ‖ξ‖))^2 * G (a + 2) ((π * (t * ‖ξ‖))^2)) by rw [← hrec]]
    ring
  dsimp only
  rw [hmult]
  simp only [Circle.smul_def, smul_eq_mul]
  push_cast
  ring
noncomputable def h_108 (a: ℝ) (g: ℝ → ℂ) (t: ℝ): ℂ :=
  g t + ((t / (2 * a): ℝ): ℂ) * deriv g t
noncomputable def h_109: ℝ → ℕ → (ℝ → ℂ) → (ℝ → ℂ)
  | _, 0, g => g
  | a, k + 1, g => h_108 a (h_109 (a + 1) k g)
lemma h_110 {n: ℕ} (k: ℕ) (α: ℝ)
    (hα: ∀ j < k, α + (j: ℝ) + (n: ℝ) / 2 ≠ 0)
    (f: SchwartzMap (Space n) ℂ) (x: Space n) :
    (fun t: ℝ => h_50 α t f x) = h_109 (α + (n: ℝ) / 2) k (fun t: ℝ => h_50 (α + (k: ℝ)) t f x) := by
  induction k generalizing α with
  | zero => simp [h_109]
  | succ k ih =>
    have h0: α + (n: ℝ) / 2 ≠ 0 := by simpa using hα 0 (Nat.zero_lt_succ k)
    have hrec: (fun t: ℝ => h_50 (α + 1) t f x) =
        h_109 (α + 1 + (n: ℝ) / 2) k (fun t: ℝ => h_50 (α + 1 + (k: ℝ)) t f x) := by
      refine ih (α + 1) fun j hj => ?_
      have h := hα (j + 1) (Nat.succ_lt_succ hj)
      convert h using 1; push_cast; ring
    ext t
    rw [h_107 h0 t f x, h_109, h_108]
    have heq: α + (n: ℝ) / 2 + 1 = α + 1 + (n: ℝ) / 2 := by ring
    have heq2: α + ((k + 1: ℕ): ℝ) = α + 1 + (k: ℝ) := by push_cast; ring
    rw [heq, heq2, ← hrec]
lemma h_111 (k: ℕ) (a: ℝ) (ha: ∀ j < k, a + (j: ℝ) ≠ 0) :
    ∃ c: Fin (k + 1) → ℝ, c ⟨k, Nat.lt_succ_self k⟩ ≠ 0 ∧
      ∀ (g: ℝ → ℂ), ContDiffOn ℝ k g (Ioi 0) → ∀ t ∈ Ioi (0: ℝ),
        h_109 a k g t = ∑ j: Fin (k + 1), ((c j * t ^ j.val: ℝ): ℂ) * iteratedDeriv j.val g t := by
  induction k generalizing a with
  | zero =>
    refine ⟨fun _ => 1, one_ne_zero, fun g _ t _ => ?_⟩
    simp [h_109]
  | succ k ih =>
    have ha0: a ≠ 0 := by simpa using ha 0 (Nat.zero_lt_succ k)
    obtain ⟨c0, hc0_ne, hc0_eq⟩ := ih (a + 1) fun j hj => by
      have h := ha (j + 1) (Nat.succ_lt_succ hj)
      convert h using 1; push_cast; ring
    let c: Fin (k + 2) → ℝ := fun j =>
      (if h: j.val ≤ k then c0 ⟨j.val, Nat.lt_succ_of_le h⟩ * (1 + (j.val: ℝ) / (2 * a)) else 0) +
      (if h: 1 ≤ j.val then c0 ⟨j.val - 1, by omega⟩ / (2 * a) else 0)
    have hc_top: c ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ ≠ 0 := by
      have hval: c ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = c0 ⟨k, Nat.lt_succ_self k⟩ / (2 * a) := by
        simp [c]
      rw [hval]
      exact div_ne_zero hc0_ne (mul_ne_zero two_ne_zero ha0)
    refine ⟨c, hc_top, fun g hg t ht => ?_⟩
    have hg_k: ContDiffOn ℝ k g (Ioi 0) := hg.of_le (by exact_mod_cast Nat.le_succ k)
    have hloc: h_109 (a + 1) k g =ᶠ[𝓝 t] fun s =>
        ∑ j: Fin (k + 1), ((c0 j * s ^ j.val: ℝ): ℂ) * iteratedDeriv j.val g s := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      exact hc0_eq g hg_k s hs
    have hiter_diff: ∀ j: Fin (k + 1), HasDerivAt (iteratedDeriv j.val g) (iteratedDeriv (j.val + 1) g t) t := by
      intro j
      have h1: ContDiffOn ℝ (j.val + 1: ℕ) g (Ioi 0) := hg.of_le (by exact_mod_cast j.isLt)
      have h2: ContDiffAt ℝ (j.val + 1: ℕ) g t := h1.contDiffAt (isOpen_Ioi.mem_nhds ht)
      have h3: DifferentiableAt ℝ (iteratedDeriv j.val g) t := by
        rw [← iteratedDerivWithin_univ]
        exact (h2.differentiableWithinAt_iteratedDerivWithin (m := j.val)
          (by exact_mod_cast Nat.lt_succ_self j.val) (by simp)).differentiableAt Filter.univ_mem
      rw [iteratedDeriv_succ]
      exact h3.hasDerivAt
    have hsum_deriv: HasDerivAt
        (fun s: ℝ => ∑ j: Fin (k + 1), ((c0 j * s ^ j.val: ℝ): ℂ) * iteratedDeriv j.val g s)
        (∑ j: Fin (k + 1),
          ((((c0 j * (j.val: ℝ) * t ^ (j.val - 1): ℝ): ℂ) * iteratedDeriv j.val g t) +
           (((c0 j * t ^ j.val: ℝ): ℂ) * iteratedDeriv (j.val + 1) g t))) t := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hp: HasDerivAt (fun s: ℝ => ((c0 j * s ^ j.val: ℝ): ℂ))
          (((c0 j * (j.val: ℝ) * t ^ (j.val - 1): ℝ): ℂ)) t := by
        have h1 := ((hasDerivAt_pow j.val t).const_mul (c0 j)).ofReal_comp
        exact h1.congr_deriv (by push_cast; ring)
      exact hp.mul (hiter_diff j)
    have hderiv_val: deriv (h_109 (a + 1) k g) t =
        ∑ j: Fin (k + 1),
          ((((c0 j * (j.val: ℝ) * t ^ (j.val - 1): ℝ): ℂ) * iteratedDeriv j.val g t) +
           (((c0 j * t ^ j.val: ℝ): ℂ) * iteratedDeriv (j.val + 1) g t)) :=
      (hsum_deriv.congr_of_eventuallyEq hloc).deriv
    rw [h_109, h_108, hc0_eq g hg_k t ht, hderiv_val, Finset.mul_sum]
    have hpart1 :
        (∑ j: Fin (k + 1), ((c0 j * t ^ j.val: ℝ): ℂ) * iteratedDeriv j.val g t) +
        (∑ j: Fin (k + 1), ((t / (2 * a): ℝ): ℂ) *
          (((c0 j * (j.val: ℝ) * t ^ (j.val - 1): ℝ): ℂ) * iteratedDeriv j.val g t)) =
        ∑ j: Fin (k + 2),
          (((if h: j.val ≤ k then c0 ⟨j.val, Nat.lt_succ_of_le h⟩ * (1 + (j.val: ℝ) / (2 * a)) else 0: ℝ) *
            t ^ j.val: ℝ): ℂ) * iteratedDeriv j.val g t := by
      rw [← Finset.sum_add_distrib]
      symm
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, show ¬ (k + 1 ≤ k) by omega, ↓reduceDIte, zero_mul,
        Complex.ofReal_zero, add_zero]
      symm
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj: j.val ≤ k := Nat.lt_succ_iff.mp j.isLt
      have hfin: (⟨j.val, Nat.lt_succ_of_le hj⟩: Fin (k + 1)) = j := Fin.ext rfl
      simp only [Fin.val_castSucc, dif_pos hj, hfin]
      cases hval: j.val with
      | zero =>
        simp
      | succ m =>
        have hpow: t * t ^ m = t ^ (m + 1) := by rw [pow_succ']
        have ha2: (2 * a: ℝ) ≠ 0 := mul_ne_zero two_ne_zero ha0
        have hreal: c0 j * t ^ (m + 1) + (t / (2 * a)) * (c0 j * ((m + 1: ℕ): ℝ) * t ^ m) =
            c0 j * (1 + ((m + 1: ℕ): ℝ) / (2 * a)) * t ^ (m + 1) := by
          rw [← hpow]; field_simp [ha2]
        calc ((c0 j * t ^ (m + 1): ℝ): ℂ) * iteratedDeriv (m + 1) g t +
              ((t / (2 * a): ℝ): ℂ) * (((c0 j * ((m + 1: ℕ): ℝ) * t ^ m: ℝ): ℂ) * iteratedDeriv (m + 1) g t)
            = (((c0 j * t ^ (m + 1) + (t / (2 * a)) * (c0 j * ((m + 1: ℕ): ℝ) * t ^ m): ℝ)): ℂ) *
                iteratedDeriv (m + 1) g t := by push_cast; ring
          _ = ((c0 j * (1 + ((m + 1: ℕ): ℝ) / (2 * a)) * t ^ (m + 1): ℝ): ℂ) *
                iteratedDeriv (m + 1) g t := by rw [hreal]
    have hpart2 :
        (∑ j: Fin (k + 1), ((t / (2 * a): ℝ): ℂ) *
          (((c0 j * t ^ j.val: ℝ): ℂ) * iteratedDeriv (j.val + 1) g t)) =
        ∑ j: Fin (k + 2),
          (((if h: 1 ≤ j.val then c0 ⟨j.val - 1, by omega⟩ / (2 * a) else 0: ℝ) *
            t ^ j.val: ℝ): ℂ) * iteratedDeriv j.val g t := by
      symm
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, show ¬ (1 ≤ 0) by omega, ↓reduceDIte, zero_mul,
        Complex.ofReal_zero, zero_add]
      symm
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.val_succ, show 1 ≤ j.val + 1 by omega, ↓reduceDIte, Nat.add_sub_cancel]
      have hfin: (⟨j.val, by omega⟩: Fin (k + 1)) = j := Fin.ext rfl
      rw [hfin, pow_succ']
      push_cast; ring
    have hsum_split :
        ∑ j: Fin (k + 1),
          ((t / (2 * a): ℝ): ℂ) *
            ((((c0 j * (j.val: ℝ) * t ^ (j.val - 1): ℝ): ℂ) * iteratedDeriv j.val g t) +
             (((c0 j * t ^ j.val: ℝ): ℂ) * iteratedDeriv (j.val + 1) g t)) =
        (∑ j: Fin (k + 1), ((t / (2 * a): ℝ): ℂ) *
          (((c0 j * (j.val: ℝ) * t ^ (j.val - 1): ℝ): ℂ) * iteratedDeriv j.val g t)) +
        (∑ j: Fin (k + 1), ((t / (2 * a): ℝ): ℂ) *
          (((c0 j * t ^ j.val: ℝ): ℂ) * iteratedDeriv (j.val + 1) g t)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsum_split, ← add_assoc, hpart1, hpart2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [c]; push_cast; ring
lemma h_112 (n: ℕ) (hn: 1 ≤ n) {β: ℝ} (hβ: 0 < β) :
    IntegrableOn (fun y: Space n => (1 - ‖y‖ ^ 2) ^ (β - 1)) (Metric.ball (0: Space n) 1) volume := by
  induction n generalizing β with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have hmp := PiLp.volume_preserving_ofLp (ι := Fin 1)
      have hemb := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.measurableEmbedding
      have huniq := volume_preserving_funUnique (Fin 1) ℝ
      have h1: IntervalIntegrable (fun s: ℝ => (1 - s^2) ^ (β - 1)) volume (-1) 1 :=
        h_11 hβ
      have hIoo: IntegrableOn (fun s: ℝ => (1 - s^2) ^ (β - 1)) (Ioo (-1: ℝ) 1) volume :=
        h1.1.mono_set Ioo_subset_Ioc_self
      let e: Space 1 ≃ᵐ ℝ :=
        (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
      have he_mp: MeasurePreserving e volume volume := huniq.comp hmp
      have hpre: e ⁻¹' Ioo (-1: ℝ) 1 = Metric.ball (0: Space 1) 1 := by
        ext y
        simp only [mem_preimage, mem_Ioo, Metric.mem_ball, dist_zero_right, e, MeasurableEquiv.trans_apply,
          MeasurableEquiv.funUnique_apply]
        have hny: ‖y‖ = |y 0| := by
          have hsq: ‖y‖ ^ 2 = (y 0)^2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [norm_eq_abs]
          nlinarith [norm_nonneg y, abs_nonneg (y 0), sq_abs (y 0)]
        rw [hny, abs_lt]
        rfl
      rw [← hpre]
      have hcomp := (he_mp.integrableOn_comp_preimage e.measurableEmbedding (s := Ioo (-1: ℝ) 1)).mpr hIoo
      refine IntegrableOn.congr_fun hcomp (fun y _ => ?_) (measurableSet_Ioo.preimage e.measurable)
      have hsq: ‖y‖ ^ 2 = (y 0)^2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [norm_eq_abs]
      have hey: e y = y 0 := rfl
      dsimp only [Function.comp_apply]
      rw [hsq, hey]
    | succ k =>
      have hm1: 1 ≤ k + 1 := Nat.succ_pos k
      have hinner_int: IntegrableOn (fun v: Space (k + 1) => (1 - ‖v‖ ^ 2) ^ (β - 1))
          (Metric.ball (0: Space (k + 1)) 1) volume := ih hm1 hβ
      let f: Space (k + 2) → ℝ := fun y =>
        (Metric.ball (0: Space (k + 2)) 1).indicator (fun z => (1 - ‖z‖ ^ 2) ^ (β - 1)) y
      rw [← integrable_indicator_iff Metric.isOpen_ball.measurableSet]
      have hf_nn: ∀ y, 0 ≤ f y := fun y => by
        dsimp only [f]
        by_cases hy: y ∈ Metric.ball (0: Space (k + 2)) 1
        · rw [Set.indicator_of_mem hy]
          have h1: 0 < 1 - ‖y‖ ^ 2 := by
            rw [Metric.mem_ball, dist_zero_right] at hy; nlinarith [norm_nonneg y]
          exact (rpow_pos_of_pos h1 _).le
        · rw [Set.indicator_of_notMem hy]
      have hf_meas: Measurable f := by
        have h1: Measurable (fun z: Space (k + 2) => (1 - ‖z‖ ^ 2) ^ (β - 1)) :=
          ((continuous_const.sub (continuous_norm.pow 2)).measurable).pow_const (β - 1)
        exact h1.indicator Metric.isOpen_ball.measurableSet
      refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
      let e: Space (k + 2) ≃ᵐ ℝ × Space (k + 1) :=
        ((MeasurableEquiv.toLp 2 (Fin (k + 2) → ℝ)).symm.trans
          (MeasurableEquiv.piFinSuccAbove (fun _: Fin (k + 2) => ℝ) 0)).trans
          (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)))
      have he_mp: MeasurePreserving e volume volume := by
        have h1 := PiLp.volume_preserving_ofLp (ι := Fin (k + 2))
        have h2 := volume_preserving_piFinSuccAbove (fun _: Fin (k + 2) => ℝ) 0
        have h3 := (MeasurePreserving.id (volume: Measure ℝ)).prod (PiLp.volume_preserving_toLp (ι := Fin (k + 1)))
        exact h3.comp (h2.comp h1)
      have he_norm: ∀ p: ℝ × Space (k + 1), ‖e.symm p‖ ^ 2 = p.1^2 + ‖p.2‖ ^ 2 := by
        intro ⟨s, w⟩
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.norm_sq_eq]
        have h0: (e.symm (s, w)) 0 = s := by
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
        have hsuc: ∀ j: Fin (k + 1), (e.symm (s, w)) j.succ = w j := fun j => by
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
        simp only [norm_eq_abs, sq_abs, h0, hsuc]
      have hlint: ∫⁻ y, ‖f y‖ₑ = ∫⁻ p: ℝ × Space (k + 1), ofReal (f (e.symm p)) := by
        rw [← he_mp.symm.lintegral_comp_emb e.symm.measurableEmbedding]
        refine lintegral_congr fun p => ?_
        rw [Real.enorm_eq_ofReal (hf_nn _)]
      change ∫⁻ y, ‖f y‖ₑ < ⊤
      rw [hlint, Measure.volume_eq_prod,
        lintegral_prod (fun p: ℝ × Space (k + 1) => ofReal (f (e.symm p)))
          (ENNReal.continuous_ofReal.measurable.comp (hf_meas.comp e.symm.measurable)).aemeasurable]
      have hinner_val: ∀ s: ℝ,
          ∫⁻ w: Space (k + 1), ofReal (f (e.symm (s, w))) =
            (Ioo (-1: ℝ) 1).indicator (fun s =>
              ofReal ((1 - s^2) ^ (β - 1 + ((k + 1: ℕ): ℝ) / 2)) *
                ∫⁻ v in Metric.ball (0: Space (k + 1)) 1, ofReal ((1 - ‖v‖ ^ 2) ^ (β - 1))) s := by
        intro s
        by_cases hs: s ∈ Ioo (-1: ℝ) 1
        · rw [Set.indicator_of_mem hs]
          have h1s: 0 < 1 - s^2 := by nlinarith [hs.1, hs.2]
          set r: ℝ := √(1 - s^2)
          have hr: 0 < r := sqrt_pos.mpr h1s
          have hrsq: r^2 = 1 - s^2 := Real.sq_sqrt h1s.le
          have hmap := Measure.map_addHaar_smul (μ := (volume: Measure (Space (k + 1)))) hr.ne'
          rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hr (k + 1)))] at hmap
          have hch: ∫⁻ w: Space (k + 1), ofReal (f (e.symm (s, w))) =
              ofReal (r ^ (k + 1)) * ∫⁻ v: Space (k + 1), ofReal (f (e.symm (s, r • v))) := by
            have h := lintegral_map_equiv (μ := (volume: Measure (Space (k + 1))))
              (fun w: Space (k + 1) => ofReal (f (e.symm (s, w))))
              (MeasurableEquiv.smul₀ r hr.ne')
            simp only [MeasurableEquiv.coe_smul₀] at h
            rw [hmap, lintegral_smul_measure, smul_eq_mul] at h
            have hmul := congrArg (fun z: ℝ≥0∞ => ofReal (r ^ (k + 1)) * z) h.symm
            rw [← mul_assoc, ← ofReal_mul (pow_pos hr _).le,
              mul_inv_cancel₀ (pow_pos hr _).ne', ofReal_one, one_mul] at hmul
            exact hmul.symm
          rw [hch]
          have hpt: ∀ v: Space (k + 1), ofReal (f (e.symm (s, r • v))) =
              ofReal ((1 - s^2) ^ (β - 1)) *
                (Metric.ball (0: Space (k + 1)) 1).indicator
                  (fun v => ofReal ((1 - ‖v‖ ^ 2) ^ (β - 1))) v := by
            intro v
            have hnorm_eq: ‖e.symm (s, r • v)‖ ^ 2 = s^2 + (1 - s^2) * ‖v‖ ^ 2 := by
              rw [he_norm, norm_smul, norm_eq_abs, abs_of_pos hr, mul_pow, hrsq]
            have hiff: e.symm (s, r • v) ∈ Metric.ball (0: Space (k + 2)) 1 ↔
                v ∈ Metric.ball (0: Space (k + 1)) 1 := by
              simp only [Metric.mem_ball, dist_zero_right]
              constructor <;> intro h
              · have h1: ‖e.symm (s, r • v)‖ ^ 2 < 1 := by nlinarith [norm_nonneg (e.symm (s, r • v))]
                rw [hnorm_eq] at h1
                have h2: ‖v‖ ^ 2 < 1 := by nlinarith
                nlinarith [norm_nonneg v]
              · have h1: ‖v‖ ^ 2 < 1 := by nlinarith [norm_nonneg v]
                have h2: ‖e.symm (s, r • v)‖ ^ 2 < 1 := by rw [hnorm_eq]; nlinarith
                nlinarith [norm_nonneg (e.symm (s, r • v))]
            by_cases hv: v ∈ Metric.ball (0: Space (k + 1)) 1
            · rw [Set.indicator_of_mem hv]
              dsimp [f]
              rw [Set.indicator_of_mem (hiff.mpr hv), hnorm_eq,
                show 1 - (s^2 + (1 - s^2) * ‖v‖ ^ 2) = (1 - s^2) * (1 - ‖v‖ ^ 2) by ring]
              have hv1: 0 ≤ 1 - ‖v‖ ^ 2 := by
                rw [Metric.mem_ball, dist_zero_right] at hv; nlinarith [norm_nonneg v]
              rw [Real.mul_rpow h1s.le hv1, ofReal_mul (rpow_pos_of_pos h1s _).le]
            · rw [Set.indicator_of_notMem hv, mul_zero]
              dsimp [f]
              rw [Set.indicator_of_notMem (mt hiff.mp hv), ofReal_zero]
          simp_rw [hpt]
          have hm_ind: Measurable (fun v: Space (k + 1) =>
              (Metric.ball (0: Space (k + 1)) 1).indicator (fun w => ofReal ((1 - ‖w‖ ^ 2) ^ (β - 1))) v) :=
            (ENNReal.continuous_ofReal.measurable.comp
              (((continuous_const.sub (continuous_norm.pow 2)).measurable).pow_const (β - 1))).indicator
              Metric.isOpen_ball.measurableSet
          rw [lintegral_const_mul _ hm_ind,
            lintegral_indicator Metric.isOpen_ball.measurableSet, ← mul_assoc,
            ← ofReal_mul (pow_pos hr _).le]
          congr 2
          dsimp only [r]
          rw [sqrt_eq_rpow, ← rpow_natCast ((1 - s^2) ^ (1 / 2: ℝ)) (k + 1),
            ← rpow_mul h1s.le, ← rpow_add h1s]
          congr 1; ring
        · rw [Set.indicator_of_notMem hs]
          have hzero: ∀ w: Space (k + 1), ofReal (f (e.symm (s, w))) = 0 := by
            intro w
            have hnot: e.symm (s, w) ∉ Metric.ball (0: Space (k + 2)) 1 := by
              rw [Metric.mem_ball, dist_zero_right, not_lt]
              have hs1: 1 ≤ s^2 := by
                rw [mem_Ioo, not_and_or, not_lt, not_lt] at hs
                rcases hs with h1 | h2 <;> nlinarith
              have hsq: 1 ≤ ‖e.symm (s, w)‖ ^ 2 := by rw [he_norm]; nlinarith [sq_nonneg ‖w‖]
              nlinarith [norm_nonneg (e.symm (s, w))]
            simp [f, Set.indicator_of_notMem hnot]
          simp [hzero]
      simp_rw [hinner_val]
      have hm1: Measurable (fun s: ℝ => ofReal ((1 - s^2) ^ (β - 1 + ((k + 1: ℕ): ℝ) / 2))) :=
        ENNReal.continuous_ofReal.measurable.comp
          (((continuous_const.sub (continuous_pow 2)).measurable).pow_const _)
      rw [lintegral_indicator measurableSet_Ioo, lintegral_mul_const _ hm1]
      have h1_lt: ∫⁻ s in Ioo (-1: ℝ) 1, ofReal ((1 - s^2) ^ (β - 1 + ((k + 1: ℕ): ℝ) / 2)) < ⊤ := by
        have hint_s := (h_11 (s := β + ((k + 1: ℕ): ℝ) / 2)
          (by positivity)).1.mono_set Ioo_subset_Ioc_self
        have hle := hint_s.2
        refine lt_of_le_of_lt (setLIntegral_mono_ae (by fun_prop) ?_) hle
        filter_upwards with s hs
        rw [show β - 1 + ((k + 1: ℕ): ℝ) / 2 = β + ((k + 1: ℕ): ℝ) / 2 - 1 by ring,
          Real.enorm_eq_ofReal (rpow_nonneg (by nlinarith [hs.1, hs.2]) _)]
      have h2_lt: ∫⁻ v in Metric.ball (0: Space (k + 1)) 1, ofReal ((1 - ‖v‖ ^ 2) ^ (β - 1)) < ⊤ := by
        refine lt_of_le_of_lt (setLIntegral_mono_ae (by fun_prop) ?_) hinner_int.2
        filter_upwards with v hv
        rw [Metric.mem_ball, dist_zero_right] at hv
        rw [Real.enorm_eq_ofReal (rpow_nonneg (by nlinarith [norm_nonneg v]) _)]
      exact ENNReal.mul_lt_top h1_lt h2_lt
lemma h_113 (n: ℕ) (hn: 1 ≤ n) {β: ℝ} (hβ: 0 < β) :
    ∫ y in Metric.ball (0: Space n) 1, (1 - ‖y‖ ^ 2) ^ (β - 1) =
      π ^ ((n: ℝ) / 2) * Gamma β / Gamma (β + (n: ℝ) / 2) := by
  induction n generalizing β with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      let e: Space 1 ≃ᵐ ℝ :=
        (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
      have he_mp: MeasurePreserving e volume volume :=
        (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (ι := Fin 1))
      have hpre: e ⁻¹' Ioo (-1: ℝ) 1 = Metric.ball (0: Space 1) 1 := by
        ext y
        simp only [mem_preimage, mem_Ioo, Metric.mem_ball, dist_zero_right, e, MeasurableEquiv.trans_apply,
          MeasurableEquiv.funUnique_apply]
        have hny: ‖y‖ = |y 0| := by
          have hsq: ‖y‖ ^ 2 = (y 0)^2 := by rw [EuclideanSpace.norm_sq_eq]; simp [norm_eq_abs]
          nlinarith [norm_nonneg y, abs_nonneg (y 0), sq_abs (y 0)]
        rw [hny, abs_lt]
        rfl
      have hcongr: ∫ y in e ⁻¹' Ioo (-1: ℝ) 1, (1 - ‖y‖ ^ 2) ^ (β - 1) =
          ∫ y in e ⁻¹' Ioo (-1: ℝ) 1, (1 - (e y)^2) ^ (β - 1) := by
        refine setIntegral_congr_fun (measurableSet_Ioo.preimage e.measurable) fun y _ => ?_
        have hsq: ‖y‖ ^ 2 = (y 0)^2 := by rw [EuclideanSpace.norm_sq_eq]; simp [norm_eq_abs]
        have hey: e y = y 0 := rfl
        rw [hsq, hey]
      rw [← hpre, hcongr]
      rw [he_mp.setIntegral_preimage_emb e.measurableEmbedding (fun s: ℝ => (1 - s^2) ^ (β - 1)) (Ioo (-1: ℝ) 1),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num: (-1: ℝ) ≤ 1)]
      have h0 := h_12 hβ 0
      simp only [mul_zero, pow_zero, mul_one, Nat.cast_zero, zero_add, Gamma_one_half_eq] at h0
      rw [h0, sqrt_eq_rpow]
      have hcast: ((1: ℕ): ℝ) / 2 = 1 / 2 := by norm_num
      rw [hcast, add_comm (1 / 2: ℝ) β]
    | succ k =>
      have hm1: 1 ≤ k + 1 := Nat.succ_pos k
      let f: Space (k + 2) → ℝ := fun y =>
        (Metric.ball (0: Space (k + 2)) 1).indicator (fun z => (1 - ‖z‖ ^ 2) ^ (β - 1)) y
      have hf_int: Integrable f volume :=
        (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
          (h_112 (k + 2) (by omega) hβ)
      let e: Space (k + 2) ≃ᵐ ℝ × Space (k + 1) :=
        ((MeasurableEquiv.toLp 2 (Fin (k + 2) → ℝ)).symm.trans
          (MeasurableEquiv.piFinSuccAbove (fun _: Fin (k + 2) => ℝ) 0)).trans
          (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)))
      have he_mp: MeasurePreserving e volume volume :=
        ((MeasurePreserving.id (volume: Measure ℝ)).prod (PiLp.volume_preserving_toLp (ι := Fin (k + 1)))).comp
          ((volume_preserving_piFinSuccAbove (fun _: Fin (k + 2) => ℝ) 0).comp
            (PiLp.volume_preserving_ofLp (ι := Fin (k + 2))))
      have he_norm: ∀ p: ℝ × Space (k + 1), ‖e.symm p‖ ^ 2 = p.1^2 + ‖p.2‖ ^ 2 := by
        intro ⟨s, w⟩
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.norm_sq_eq]
        have h0: (e.symm (s, w)) 0 = s := by
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
        have hsuc: ∀ j: Fin (k + 1), (e.symm (s, w)) j.succ = w j := fun j => by
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
        simp only [norm_eq_abs, sq_abs, h0, hsuc]
      rw [← integral_indicator Metric.isOpen_ball.measurableSet]
      change ∫ y: Space (k + 2), f y = _
      have hf_prod: Integrable (fun p: ℝ × Space (k + 1) => f (e.symm p)) volume :=
        (he_mp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hf_int
      rw [← he_mp.symm.integral_comp e.symm.measurableEmbedding, Measure.volume_eq_prod, integral_prod _ hf_prod]
      have hinner: ∀ s: ℝ, ∫ w: Space (k + 1), f (e.symm (s, w)) =
          (Ioo (-1: ℝ) 1).indicator (fun s =>
            (1 - s^2) ^ (β + ((k + 1: ℕ): ℝ) / 2 - 1) *
              (π ^ (((k + 1: ℕ): ℝ) / 2) * Gamma β / Gamma (β + ((k + 1: ℕ): ℝ) / 2))) s := by
        intro s
        by_cases hs: s ∈ Ioo (-1: ℝ) 1
        · rw [Set.indicator_of_mem hs]
          have h1s: 0 < 1 - s^2 := by nlinarith [hs.1, hs.2]
          set r: ℝ := √(1 - s^2)
          have hr: 0 < r := sqrt_pos.mpr h1s
          have hrsq: r^2 = 1 - s^2 := Real.sq_sqrt h1s.le
          have hch := Measure.integral_comp_smul (μ := (volume: Measure (Space (k + 1))))
            (fun w: Space (k + 1) => f (e.symm (s, w))) r
          rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hr (k + 1))), smul_eq_mul] at hch
          have hch': ∫ w: Space (k + 1), f (e.symm (s, w)) =
              r ^ (k + 1) * ∫ v: Space (k + 1), f (e.symm (s, r • v)) := by
            rw [hch, ← mul_assoc, mul_inv_cancel₀ (pow_pos hr _).ne', one_mul]
          rw [hch']
          have hpt: ∀ v: Space (k + 1), f (e.symm (s, r • v)) =
              (1 - s^2) ^ (β - 1) *
                (Metric.ball (0: Space (k + 1)) 1).indicator (fun v => (1 - ‖v‖ ^ 2) ^ (β - 1)) v := by
            intro v
            have hnorm_eq: ‖e.symm (s, r • v)‖ ^ 2 = s^2 + (1 - s^2) * ‖v‖ ^ 2 := by
              rw [he_norm, norm_smul, norm_eq_abs, abs_of_pos hr, mul_pow, hrsq]
            have hiff: e.symm (s, r • v) ∈ Metric.ball (0: Space (k + 2)) 1 ↔
                v ∈ Metric.ball (0: Space (k + 1)) 1 := by
              simp only [Metric.mem_ball, dist_zero_right]
              constructor <;> intro h
              · have h1: ‖e.symm (s, r • v)‖ ^ 2 < 1 := by nlinarith [norm_nonneg (e.symm (s, r • v))]
                rw [hnorm_eq] at h1
                have h2: ‖v‖ ^ 2 < 1 := by nlinarith
                nlinarith [norm_nonneg v]
              · have h1: ‖v‖ ^ 2 < 1 := by nlinarith [norm_nonneg v]
                have h2: ‖e.symm (s, r • v)‖ ^ 2 < 1 := by rw [hnorm_eq]; nlinarith
                nlinarith [norm_nonneg (e.symm (s, r • v))]
            by_cases hv: v ∈ Metric.ball (0: Space (k + 1)) 1
            · rw [Set.indicator_of_mem hv]; dsimp [f]; rw [Set.indicator_of_mem (hiff.mpr hv), hnorm_eq,
                show 1 - (s^2 + (1 - s^2) * ‖v‖ ^ 2) = (1 - s^2) * (1 - ‖v‖ ^ 2) by ring]
              have hv1: 0 ≤ 1 - ‖v‖ ^ 2 := by rw [Metric.mem_ball, dist_zero_right] at hv; nlinarith [norm_nonneg v]
              rw [Real.mul_rpow h1s.le hv1]
            · rw [Set.indicator_of_notMem hv, mul_zero]; dsimp [f]; rw [Set.indicator_of_notMem (mt hiff.mp hv)]
          simp_rw [hpt]
          rw [integral_const_mul, integral_indicator Metric.isOpen_ball.measurableSet,
            ih hm1 hβ, ← mul_assoc]
          congr 1
          dsimp only [r]
          rw [sqrt_eq_rpow, ← rpow_natCast ((1 - s^2) ^ (1 / 2: ℝ)) (k + 1),
            ← rpow_mul h1s.le, ← rpow_add h1s]
          congr 1; ring
        · rw [Set.indicator_of_notMem hs]
          refine integral_eq_zero_of_ae (Eventually.of_forall fun w => ?_)
          have hnot: e.symm (s, w) ∉ Metric.ball (0: Space (k + 2)) 1 := by
            rw [Metric.mem_ball, dist_zero_right, not_lt]
            have hs1: 1 ≤ s^2 := by
              rw [mem_Ioo, not_and_or, not_lt, not_lt] at hs; rcases hs with h1 | h2 <;> nlinarith
            have hsq: 1 ≤ ‖e.symm (s, w)‖ ^ 2 := by rw [he_norm]; nlinarith [sq_nonneg ‖w‖]
            nlinarith [norm_nonneg (e.symm (s, w))]
          simp [f, Set.indicator_of_notMem hnot]
      simp_rw [hinner]
      rw [integral_indicator measurableSet_Ioo, integral_mul_const,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num: (-1: ℝ) ≤ 1)]
      have h0 := h_12 (s := β + ((k + 1: ℕ): ℝ) / 2) (by positivity) 0
      simp only [mul_zero, pow_zero, mul_one, Nat.cast_zero, zero_add, Gamma_one_half_eq] at h0
      rw [h0]
      have hGne: Gamma (β + ((k + 1: ℕ): ℝ) / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
      have hsum_idx: 1 / 2 + (β + ((k + 1: ℕ): ℝ) / 2) = β + ((k + 2: ℕ): ℝ) / 2 := by push_cast; ring
      have hpi: √π * π ^ (((k + 1: ℕ): ℝ) / 2) = π ^ (((k + 2: ℕ): ℝ) / 2) := by
        rw [sqrt_eq_rpow, ← rpow_add pi_pos]; congr 1; push_cast; ring
      rw [hsum_idx]
      field_simp [hGne]
      exact hpi
lemma h_114 {n: ℕ} (hn: 2 ≤ n) {β: ℝ} (hβ: 0 < β) (ξ: Space n) :
    ∫ y in Metric.ball (0: Space n) 1,
      (((1 - ‖y‖ ^ 2) ^ (β - 1): ℝ): ℂ) * (𝐞 (-(inner ℝ y ξ)): ℂ) =
      ((π ^ ((n: ℝ) / 2) * Gamma β * G (β + (n: ℝ) / 2) ((π * ‖ξ‖)^2): ℝ): ℂ) := by
  obtain ⟨m, rfl⟩: ∃ m: ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1: 1 ≤ m := by omega
  let e₀: Space (m + 1) := EuclideanSpace.single (0: Fin (m + 1)) (1: ℝ)
  have he₀: ‖e₀‖ = 1 := by simp [e₀]
  have hU_ex: ∃ U: Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1), ∀ z: Space (m + 1), inner ℝ (U z) ξ = ‖ξ‖ * z 0 := by
    by_cases hξ: ξ = 0
    · refine ⟨LinearIsometryEquiv.refl ℝ (Space (m + 1)), fun z => by simp [hξ]⟩
    · have hnorm: ‖‖ξ‖⁻¹ • ξ‖ = 1 := by
        rw [norm_smul, norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hξ)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]
      obtain ⟨U, hU⟩ := h_53 e₀ (‖ξ‖⁻¹ • ξ) he₀ hnorm
      refine ⟨U, fun z => ?_⟩
      have hξ_eq: ξ = ‖ξ‖ • U e₀ := by
        rw [hU, smul_inv_smul₀ (norm_ne_zero_iff.mpr hξ)]
      have hin: inner ℝ z e₀ = z 0 := by
        rw [PiLp.inner_apply, Finset.sum_eq_single (0: Fin (m + 1))]
        · simp [e₀]
        · intro j _ hj; simp [e₀, hj]
        · intro h; exact (h (Finset.mem_univ _)).elim
      calc inner ℝ (U z) ξ = inner ℝ (U z) (‖ξ‖ • U e₀) := by rw [← hξ_eq]
        _ = ‖ξ‖ * inner ℝ (U z) (U e₀) := inner_smul_right _ _ _
        _ = ‖ξ‖ * z 0 := by rw [U.inner_map_map, hin]
  obtain ⟨U, hU⟩ := hU_ex
  have hpre_ball: U ⁻¹' Metric.ball (0: Space (m + 1)) 1 = Metric.ball (0: Space (m + 1)) 1 := by
    ext z; simp [Metric.mem_ball]
  have hrot: ∫ y in Metric.ball (0: Space (m + 1)) 1,
        (((1 - ‖y‖ ^ 2) ^ (β - 1): ℝ): ℂ) * (𝐞 (-(inner ℝ y ξ)): ℂ) =
      ∫ z in Metric.ball (0: Space (m + 1)) 1,
        (((1 - ‖z‖ ^ 2) ^ (β - 1): ℝ): ℂ) * (𝐞 (-(‖ξ‖ * z 0)): ℂ) := by
    have hmpU: MeasurePreserving U volume volume := U.measurePreserving
    have h := hmpU.setIntegral_preimage_emb U.toHomeomorph.measurableEmbedding
      (fun y: Space (m + 1) => (((1 - ‖y‖ ^ 2) ^ (β - 1): ℝ): ℂ) * (𝐞 (-(inner ℝ y ξ)): ℂ))
      (Metric.ball (0: Space (m + 1)) 1)
    rw [hpre_ball] at h
    rw [← h]
    refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => ?_
    simp [U.norm_map, hU]
  rw [hrot]
  let f: Space (m + 1) → ℂ := fun z =>
    (Metric.ball (0: Space (m + 1)) 1).indicator
      (fun z => (((1 - ‖z‖ ^ 2) ^ (β - 1): ℝ): ℂ) * (𝐞 (-(‖ξ‖ * z 0)): ℂ)) z
  have hf_int: Integrable f volume := by
    rw [integrable_indicator_iff Metric.isOpen_ball.measurableSet]
    refine (h_112 (m + 1) (by omega) hβ).mono' ?_ ?_
    · have h1: ContinuousOn (fun z: Space (m + 1) => (((1 - ‖z‖ ^ 2) ^ (β - 1): ℝ): ℂ))
          (Metric.ball (0: Space (m + 1)) 1) := by
        intro z hz
        rw [Metric.mem_ball, dist_zero_right] at hz
        have hpos: 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
        exact (Complex.continuous_ofReal.continuousAt.comp
          ((continuousAt_const.sub (continuousAt_id.norm.pow 2)).rpow continuousAt_const (Or.inl hpos.ne'))).continuousWithinAt
      have h2: Continuous (fun z: Space (m + 1) => (𝐞 (-(‖ξ‖ * z 0)): ℂ)) :=
        continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (continuous_neg.comp (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0: Fin (m + 1))).continuous)))
      exact (h1.mul h2.continuousOn).aestronglyMeasurable Metric.isOpen_ball.measurableSet
    · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hpos: 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      rw [norm_mul, Complex.norm_real, norm_eq_abs, Circle.norm_coe, mul_one,
        abs_of_pos (rpow_pos_of_pos hpos _)]
  let e: Space (m + 1) ≃ᵐ ℝ × Space m :=
    ((MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _: Fin (m + 1) => ℝ) 0)).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin m → ℝ)))
  have he_mp: MeasurePreserving e volume volume :=
    ((MeasurePreserving.id (volume: Measure ℝ)).prod (PiLp.volume_preserving_toLp (ι := Fin m))).comp
      ((volume_preserving_piFinSuccAbove (fun _: Fin (m + 1) => ℝ) 0).comp
        (PiLp.volume_preserving_ofLp (ι := Fin (m + 1))))
  have he_norm: ∀ p: ℝ × Space m, ‖e.symm p‖ ^ 2 = p.1^2 + ‖p.2‖ ^ 2 := by
    intro ⟨s, w⟩
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.norm_sq_eq]
    have h0: (e.symm (s, w)) 0 = s := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
    have hsuc: ∀ j: Fin m, (e.symm (s, w)) j.succ = w j := fun j => by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
    simp only [norm_eq_abs, sq_abs, h0, hsuc]
  have he_z0: ∀ p: ℝ × Space m, e.symm p 0 = p.1 := fun ⟨s, w⟩ => by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
  rw [← integral_indicator Metric.isOpen_ball.measurableSet]
  change ∫ z: Space (m + 1), f z = _
  have hf_prod: Integrable (fun p: ℝ × Space m => f (e.symm p)) volume :=
    (he_mp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hf_int
  rw [← he_mp.symm.integral_comp e.symm.measurableEmbedding, Measure.volume_eq_prod, integral_prod _ hf_prod]
  have hinner: ∀ s: ℝ, ∫ w: Space m, f (e.symm (s, w)) =
      (Ioo (-1: ℝ) 1).indicator (fun s =>
        (((1 - s^2) ^ (β + (m: ℝ) / 2 - 1) *
          (π ^ ((m: ℝ) / 2) * Gamma β / Gamma (β + (m: ℝ) / 2)): ℝ): ℂ) *
          (𝐞 (-(‖ξ‖ * s)): ℂ)) s := by
    intro s
    by_cases hs: s ∈ Ioo (-1: ℝ) 1
    · rw [Set.indicator_of_mem hs]
      have h1s: 0 < 1 - s^2 := by nlinarith [hs.1, hs.2]
      set r: ℝ := √(1 - s^2)
      have hr: 0 < r := sqrt_pos.mpr h1s
      have hrsq: r^2 = 1 - s^2 := Real.sq_sqrt h1s.le
      have hch := Measure.integral_comp_smul (μ := (volume: Measure (Space m)))
        (fun w: Space m => f (e.symm (s, w))) r
      rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hr m))] at hch
      have hch': ∫ w: Space m, f (e.symm (s, w)) =
          ((r ^ m: ℝ): ℂ) * ∫ v: Space m, f (e.symm (s, r • v)) := by
        have h1 := congrArg (fun z: ℂ => ((r ^ m: ℝ): ℂ) * z) hch
        rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (pow_pos hr m).ne',
          Complex.ofReal_one, one_mul] at h1
        exact h1.symm
      rw [hch']
      have hpt: ∀ v: Space m, f (e.symm (s, r • v)) =
          ((((1 - s^2) ^ (β - 1): ℝ): ℂ) * (𝐞 (-(‖ξ‖ * s)): ℂ)) *
            (((Metric.ball (0: Space m) 1).indicator (fun v => (1 - ‖v‖ ^ 2) ^ (β - 1)) v: ℝ): ℂ) := by
        intro v
        have hnorm_eq: ‖e.symm (s, r • v)‖ ^ 2 = s^2 + (1 - s^2) * ‖v‖ ^ 2 := by
          rw [he_norm, norm_smul, norm_eq_abs, abs_of_pos hr, mul_pow, hrsq]
        have hiff: e.symm (s, r • v) ∈ Metric.ball (0: Space (m + 1)) 1 ↔ v ∈ Metric.ball (0: Space m) 1 := by
          simp only [Metric.mem_ball, dist_zero_right]
          constructor <;> intro h
          · have h1: ‖e.symm (s, r • v)‖ ^ 2 < 1 := by nlinarith [norm_nonneg (e.symm (s, r • v))]
            rw [hnorm_eq] at h1
            have h2: ‖v‖ ^ 2 < 1 := by nlinarith
            nlinarith [norm_nonneg v]
          · have h1: ‖v‖ ^ 2 < 1 := by nlinarith [norm_nonneg v]
            have h2: ‖e.symm (s, r • v)‖ ^ 2 < 1 := by rw [hnorm_eq]; nlinarith
            nlinarith [norm_nonneg (e.symm (s, r • v))]
        by_cases hv: v ∈ Metric.ball (0: Space m) 1
        · rw [Set.indicator_of_mem hv]; dsimp [f]
          rw [Set.indicator_of_mem (hiff.mpr hv), he_z0, hnorm_eq,
            show 1 - (s^2 + (1 - s^2) * ‖v‖ ^ 2) = (1 - s^2) * (1 - ‖v‖ ^ 2) by ring]
          have hv1: 0 ≤ 1 - ‖v‖ ^ 2 := by rw [Metric.mem_ball, dist_zero_right] at hv; nlinarith [norm_nonneg v]
          rw [Real.mul_rpow h1s.le hv1]; push_cast; ring
        · rw [Set.indicator_of_notMem hv, Complex.ofReal_zero, mul_zero]
          dsimp [f]; rw [Set.indicator_of_notMem (mt hiff.mp hv)]
      simp_rw [hpt]
      rw [integral_const_mul, integral_complex_ofReal, integral_indicator Metric.isOpen_ball.measurableSet,
        h_113 m hm1 hβ]
      have hpow: r ^ m * (1 - s^2) ^ (β - 1) = (1 - s^2) ^ (β + (m: ℝ) / 2 - 1) := by
        dsimp only [r]
        rw [sqrt_eq_rpow, ← rpow_natCast ((1 - s^2) ^ (1 / 2: ℝ)) m,
          ← rpow_mul h1s.le, ← rpow_add h1s]
        congr 1; ring
      rw [← mul_assoc, mul_right_comm ((r ^ m: ℝ): ℂ), ← mul_assoc, ← Complex.ofReal_mul]
      congr 1
      rw [← Complex.ofReal_mul]
      congr 1
      rw [mul_right_comm, hpow]
    · rw [Set.indicator_of_notMem hs]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun w => ?_)
      have hnot: e.symm (s, w) ∉ Metric.ball (0: Space (m + 1)) 1 := by
        rw [Metric.mem_ball, dist_zero_right, not_lt]
        have hs1: 1 ≤ s^2 := by
          rw [mem_Ioo, not_and_or, not_lt, not_lt] at hs; rcases hs with h1 | h2 <;> nlinarith
        have hsq: 1 ≤ ‖e.symm (s, w)‖ ^ 2 := by rw [he_norm]; nlinarith [sq_nonneg ‖w‖]
        nlinarith [norm_nonneg (e.symm (s, w))]
      simp [f, Set.indicator_of_notMem hnot]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num: (-1: ℝ) ≤ 1)]
  have hpull: ∫ s in (-1: ℝ)..1,
      (((1 - s^2) ^ (β + (m: ℝ) / 2 - 1) *
        (π ^ ((m: ℝ) / 2) * Gamma β / Gamma (β + (m: ℝ) / 2)): ℝ): ℂ) *
        (𝐞 (-(‖ξ‖ * s)): ℂ) =
      ((π ^ ((m: ℝ) / 2) * Gamma β / Gamma (β + (m: ℝ) / 2): ℝ): ℂ) *
        ∫ s in (-1: ℝ)..1, (((1 - s^2) ^ (β + (m: ℝ) / 2 - 1): ℝ): ℂ) * (𝐞 (-(‖ξ‖ * s)): ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    push_cast; ring
  rw [hpull]
  have h1D_eq: ∫ s in (-1: ℝ)..1,
      (((1 - s^2) ^ (β + (m: ℝ) / 2 - 1): ℝ): ℂ) * (𝐞 (-(‖ξ‖ * s)): ℂ) =
      ((∫ s in (-1: ℝ)..1, (1 - s^2) ^ (β + (m: ℝ) / 2 - 1) * Real.cos (2 * π * ‖ξ‖ * s): ℝ): ℂ) := by
    have he_exp: ∀ s: ℝ, (𝐞 (-(‖ξ‖ * s)): ℂ) =
        (Real.cos (2 * π * ‖ξ‖ * s): ℂ) - Complex.I * (Real.sin (2 * π * ‖ξ‖ * s): ℂ) := fun s => by
      rw [Real.fourierChar_apply,
        show ((2 * π * -(‖ξ‖ * s): ℝ): ℂ) * Complex.I = ((-(2 * π * ‖ξ‖ * s): ℝ): ℂ) * Complex.I by
          push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        cos_neg, sin_neg]
      push_cast; ring
    have hsplit: ∀ s: ℝ, (((1 - s^2) ^ (β + (m: ℝ) / 2 - 1): ℝ): ℂ) * (𝐞 (-(‖ξ‖ * s)): ℂ) =
        (((1 - s^2) ^ (β + (m: ℝ) / 2 - 1) * Real.cos (2 * π * ‖ξ‖ * s): ℝ): ℂ) -
        Complex.I * (((1 - s^2) ^ (β + (m: ℝ) / 2 - 1) * Real.sin (2 * π * ‖ξ‖ * s): ℝ): ℂ) := fun s => by
      rw [he_exp]; push_cast; ring
    simp_rw [hsplit]
    have hw: IntervalIntegrable (fun s: ℝ => (1 - s^2) ^ (β + (m: ℝ) / 2 - 1)) volume (-1) 1 :=
      h_11 (by positivity)
    have hcos_r: IntervalIntegrable (fun s: ℝ =>
        (1 - s^2) ^ (β + (m: ℝ) / 2 - 1) * Real.cos (2 * π * ‖ξ‖ * s)) volume (-1) 1 :=
      hw.mul_continuousOn (by fun_prop)
    have hsin_r: IntervalIntegrable (fun s: ℝ =>
        (1 - s^2) ^ (β + (m: ℝ) / 2 - 1) * Real.sin (2 * π * ‖ξ‖ * s)) volume (-1) 1 :=
      hw.mul_continuousOn (by fun_prop)
    have hcos_int: IntervalIntegrable (fun s: ℝ =>
        (((1 - s^2) ^ (β + (m: ℝ) / 2 - 1) * Real.cos (2 * π * ‖ξ‖ * s): ℝ): ℂ)) volume (-1) 1 :=
      ⟨Complex.ofRealCLM.integrable_comp hcos_r.1, Complex.ofRealCLM.integrable_comp hcos_r.2⟩
    have hsin_int: IntervalIntegrable (fun s: ℝ =>
        Complex.I * (((1 - s^2) ^ (β + (m: ℝ) / 2 - 1) * Real.sin (2 * π * ‖ξ‖ * s): ℝ): ℂ)) volume (-1) 1 :=
      ⟨(Complex.ofRealCLM.integrable_comp hsin_r.1).const_mul Complex.I,
       (Complex.ofRealCLM.integrable_comp hsin_r.2).const_mul Complex.I⟩
    rw [intervalIntegral.integral_sub hcos_int hsin_int, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
    have hsin_zero: ∫ s in (-1: ℝ)..1, (1 - s^2) ^ (β + (m: ℝ) / 2 - 1) * Real.sin (2 * π * ‖ξ‖ * s) = 0 := by
      have hneg := intervalIntegral.integral_comp_neg (a := (-1: ℝ)) (b := 1)
        (fun s: ℝ => (1 - s^2) ^ (β + (m: ℝ) / 2 - 1) * Real.sin (2 * π * ‖ξ‖ * s))
      simp only [neg_neg, neg_sq, mul_neg, sin_neg, mul_neg, intervalIntegral.integral_neg] at hneg
      linarith
    rw [hsin_zero, Complex.ofReal_zero, mul_zero, sub_zero]
  rw [h1D_eq]
  have hm_ge1: (1: ℝ) ≤ (m: ℝ) := by exact_mod_cast hm1
  have hpois := h_13 (a := β + ((m + 1: ℕ): ℝ) / 2) (by push_cast; linarith) ‖ξ‖
  have ha32: β + ((m + 1: ℕ): ℝ) / 2 - 3 / 2 = β + (m: ℝ) / 2 - 1 := by push_cast; ring
  have ha12: β + ((m + 1: ℕ): ℝ) / 2 - 1 / 2 = β + (m: ℝ) / 2 := by push_cast; ring
  rw [ha32, ha12] at hpois
  have hsq: √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hGm: Gamma (β + (m: ℝ) / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hint_val: ∫ s in (-1: ℝ)..1, (1 - s^2) ^ (β + (m: ℝ) / 2 - 1) * Real.cos (2 * π * ‖ξ‖ * s) =
      √π * Gamma (β + (m: ℝ) / 2) * G (β + ((m + 1: ℕ): ℝ) / 2) ((π * ‖ξ‖)^2) := by
    field_simp [hsq, hGm] at hpois ⊢; linarith
  rw [hint_val, ← Complex.ofReal_mul]
  congr 1
  have hpi: π ^ ((m: ℝ) / 2) * √π = π ^ (((m + 1: ℕ): ℝ) / 2) := by
    rw [sqrt_eq_rpow, ← rpow_add pi_pos]; congr 1; push_cast; ring
  field_simp [hGm]
  rw [hpi]; ring
private lemma h_115 {n: ℕ} (hn: 2 ≤ n) {β t: ℝ} (hβ: 0 < β)
    (f: SchwartzMap (Space n) ℂ) (x: Space n) :
    Integrable (Function.uncurry fun y ξ: Space n =>
        (((1 - ‖y‖ ^ 2) ^ (β - 1): ℝ): ℂ) * (𝐞 (inner ℝ ξ (x - t • y)) • (𝓕 f: SchwartzMap (Space n) ℂ) ξ))
      ((volume.restrict (Metric.ball (0: Space n) 1)).prod volume) := by
  let Ff: SchwartzMap (Space n) ℂ := 𝓕 f
  have h1: Integrable (fun y: Space n => (1 - ‖y‖ ^ 2) ^ (β - 1))
      (volume.restrict (Metric.ball (0: Space n) 1)) :=
    h_112 n (by omega) hβ
  have h2: Integrable (fun ξ: Space n => ‖Ff ξ‖) volume := Ff.integrable.norm
  have hprod: Integrable (fun p: Space n × Space n => (1 - ‖p.1‖ ^ 2) ^ (β - 1) * ‖Ff p.2‖)
      ((volume.restrict (Metric.ball (0: Space n) 1)).prod volume) := h1.mul_prod h2
  refine hprod.mono' ?_ ?_
  · have hc1: AEStronglyMeasurable (fun p: Space n × Space n => (((1 - ‖p.1‖ ^ 2) ^ (β - 1): ℝ): ℂ))
        ((volume.restrict (Metric.ball (0: Space n) 1)).prod volume) := by
      have hmeas: Measurable (fun p: Space n × Space n => (((1 - ‖p.1‖ ^ 2) ^ (β - 1): ℝ): ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          ((((continuous_const.sub (continuous_norm.pow 2)).measurable).pow_const (β - 1)).comp measurable_fst)
      exact hmeas.aestronglyMeasurable
    have hc2: Continuous (fun p: Space n × Space n => (𝐞 (inner ℝ p.2 (x - t • p.1)): ℂ) * Ff p.2) :=
      (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        (continuous_snd.inner (continuous_const.sub (continuous_fst.const_smul t))))).mul
        (Ff.continuous.comp continuous_snd)
    exact hc1.mul hc2.aestronglyMeasurable
  · have hae: ∀ᵐ p: Space n × Space n ∂((volume.restrict (Metric.ball (0: Space n) 1)).prod (volume: Measure (Space n))),
        p.1 ∈ Metric.ball (0: Space n) 1 := by
      have h := Measure.ae_prod_iff_ae_ae
        (μ := volume.restrict (Metric.ball (0: Space n) 1)) (ν := (volume: Measure (Space n)))
        (p := fun p: Space n × Space n => p.1 ∈ Metric.ball (0: Space n) 1)
        (Metric.isOpen_ball.measurableSet.preimage measurable_fst)
      rw [h]
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
      exact Eventually.of_forall fun _ => hy
    filter_upwards [hae] with ⟨y, ξ⟩ hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hpos: 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
    dsimp [Function.uncurry]
    rw [norm_mul, Complex.norm_real, norm_eq_abs, Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul,
      abs_of_pos (rpow_pos_of_pos hpos _)]
lemma h_116 {n: ℕ} (hn: 2 ≤ n) {β t: ℝ} (hβ: 0 < β) (ht: 0 < t)
    (f: SchwartzMap (Space n) ℂ) (x: Space n) :
    h_50 β t f x =
      ((Gamma (β + (n: ℝ) / 2) / (π ^ ((n: ℝ) / 2) * Gamma β): ℝ): ℂ) *
        ∫ y in Metric.ball (0: Space n) 1, (((1 - ‖y‖ ^ 2) ^ (β - 1): ℝ): ℂ) * f (x - t • y) := by
  let cβ: ℝ := Gamma (β + (n: ℝ) / 2) / (π ^ ((n: ℝ) / 2) * Gamma β)
  let Ff: SchwartzMap (Space n) ℂ := 𝓕 f
  have hinv: ∀ z: Space n, f z = ∫ ξ: Space n, 𝐞 (inner ℝ ξ z) • Ff ξ := fun z => by
    have h1: (𝓕⁻ (𝓕 f): SchwartzMap (Space n) ℂ) z = f z := by
      rw [FourierTransform.fourierInv_fourier_eq]
    rw [← h1, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  let g: Space n → Space n → ℂ := fun y ξ =>
    (((1 - ‖y‖ ^ 2) ^ (β - 1): ℝ): ℂ) * (𝐞 (inner ℝ ξ (x - t • y)) • Ff ξ)
  have hg_int: Integrable (Function.uncurry g) ((volume.restrict (Metric.ball (0: Space n) 1)).prod volume) :=
    h_115 hn hβ f x
  have hswap := integral_integral_swap hg_int
  have hlhs: ∫ y in Metric.ball (0: Space n) 1, (((1 - ‖y‖ ^ 2) ^ (β - 1): ℝ): ℂ) * f (x - t • y) =
      ∫ y in Metric.ball (0: Space n) 1, ∫ ξ: Space n, g y ξ := by
    refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y _ => ?_
    rw [hinv (x - t • y), ← integral_const_mul]
  rw [hlhs, hswap, ← integral_const_mul]
  unfold h_50
  rw [Real.fourierInv_eq]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  have hfactor: ∀ y: Space n, g y ξ =
      (𝐞 (inner ℝ ξ x) • Ff ξ) * ((((1 - ‖y‖ ^ 2) ^ (β - 1): ℝ): ℂ) * (𝐞 (-(inner ℝ y (t • ξ))): ℂ)) := fun y => by
    dsimp [g]
    have hin: inner ℝ ξ (x - t • y) = inner ℝ ξ x + -(inner ℝ y (t • ξ)) := by
      rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_comm ξ y]; ring
    rw [hin, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]
    have hadd: (𝐞 (inner ℝ ξ x + -(inner ℝ y (t • ξ))): ℂ) =
        (𝐞 (inner ℝ ξ x): ℂ) * (𝐞 (-(inner ℝ y (t • ξ))): ℂ) := by
      rw [Real.fourierChar_apply, Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hadd]; ring
  simp_rw [hfactor]
  rw [integral_const_mul, h_114 hn hβ (t • ξ)]
  have hnorm_t: ‖t • ξ‖ = t * ‖ξ‖ := by rw [norm_smul, norm_eq_abs, abs_of_pos ht]
  rw [hnorm_t]
  have hpiG: π ^ ((n: ℝ) / 2) * Gamma β ≠ 0 :=
    mul_ne_zero (rpow_pos_of_pos pi_pos _).ne' (Gamma_pos_of_pos hβ).ne'
  have hcoef: cβ * (π ^ ((n: ℝ) / 2) * Gamma β * G (β + (n: ℝ) / 2) ((π * (t * ‖ξ‖))^2)) =
      h_49 n β (t * ‖ξ‖) := by
    dsimp [cβ, h_49]; field_simp [hpiG]
  have hcoef': (cβ: ℂ) * ((π ^ ((n: ℝ) / 2) * Gamma β * G (β + (n: ℝ) / 2) ((π * (t * ‖ξ‖))^2): ℝ): ℂ) =
      (h_49 n β (t * ‖ξ‖): ℂ) := by
    rw [← Complex.ofReal_mul, hcoef]
  have hFf_eq: Ff ξ = (𝓕 (f: Space n → ℂ)) ξ := by
    dsimp [Ff]; rw [SchwartzMap.fourier_coe]
  rw [hFf_eq]
  simp only [Circle.smul_def, smul_eq_mul]
  rw [← hcoef']
  dsimp only [cβ]
  ring
noncomputable def h_117 {n: ℕ} (y: Space n): ℝ :=
  Real.smoothTransition (2 - 2 * ‖y‖ ^ 2)
lemma h_118 {n: ℕ}: ContDiff ℝ (⊤ : ℕ∞) (h_117 (n := n)) := by
  unfold h_117
  have hnormsq: ContDiff ℝ (⊤ : ℕ∞) (fun y: Space n => ‖y‖ ^ 2) := by
    have heq: (fun y: Space n => ‖y‖ ^ 2) = fun y => ∑ i: Fin n, (y i)^2 := by
      ext y; rw [EuclideanSpace.norm_sq_eq]; simp [norm_eq_abs]
    rw [heq]
    exact ContDiff.sum fun i _ => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.pow 2
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul hnormsq))
lemma h_119 {n: ℕ} (y: Space n): 0 ≤ h_117 y :=
  Real.smoothTransition.nonneg _
lemma h_120 {n: ℕ} (y: Space n): h_117 y ≤ 1 :=
  Real.smoothTransition.le_one _
lemma h_121 {n: ℕ} {y: Space n} (hy: ‖y‖ ≤ 1 / 2): h_117 y = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hsq: ‖y‖ ^ 2 ≤ (1 / 2)^2 := pow_le_pow_left₀ (norm_nonneg y) hy 2
  nlinarith
lemma h_122 {n: ℕ} {y: Space n} (hy: 1 ≤ ‖y‖): h_117 y = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hsq: (1: ℝ) ≤ ‖y‖ ^ 2 := by nlinarith
  nlinarith
lemma h_123 {n: ℕ}: HasCompactSupport (h_117 (n := n)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0: Space n) 1) ?_
  intro y hy
  rw [Function.mem_support] at hy
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  push Not at hlt
  exact hy (h_122 hlt.le)
lemma h_124 {E: Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j: ℕ) {F: E → ℝ} (hF: ContDiff ℝ (⊤ : ℕ∞) F) (p d: E) :
    ∀ t: ℝ, iteratedDeriv j (fun s: ℝ => F (p + s • d)) t =
      iteratedFDeriv ℝ j F (p + t • d) (fun _: Fin j => d) := by
  induction j with
  | zero =>
    intro t; simp [iteratedFDeriv_zero_apply]
  | succ j ih =>
    intro t
    rw [iteratedDeriv_succ]
    have heq: iteratedDeriv j (fun s: ℝ => F (p + s • d)) =
        fun s: ℝ => iteratedFDeriv ℝ j F (p + s • d) (fun _: Fin j => d) := funext ih
    rw [heq]
    let ev: ContinuousMultilinearMap ℝ (fun _: Fin j => E) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _: Fin j => E) ℝ (fun _: Fin j => d)
    have hline: HasDerivAt (fun s: ℝ => p + s • d) d t := by
      simpa using (hasDerivAt_id t).smul_const d
    have hdiff: DifferentiableAt ℝ (iteratedFDeriv ℝ j F) (p + t • d) :=
      (hF.differentiable_iteratedFDeriv (m := j) (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top j))) (p + t • d)
    have hcomp: HasDerivAt (fun s: ℝ => ev (iteratedFDeriv ℝ j F (p + s • d)))
        (ev (fderiv ℝ (iteratedFDeriv ℝ j F) (p + t • d) d)) t :=
      ev.hasFDerivAt.comp_hasDerivAt t (hdiff.hasFDerivAt.comp_hasDerivAt t hline)
    change deriv (fun s: ℝ => ev (iteratedFDeriv ℝ j F (p + s • d))) t = _
    rw [hcomp.deriv]
    change fderiv ℝ (iteratedFDeriv ℝ j F) (p + t • d) d (fun _: Fin j => d) = _
    rw [iteratedFDeriv_succ_apply_left]
    rfl
noncomputable def h_125 {n: ℕ} (χ: Space n → ℝ) (hχ_diff: ContDiff ℝ (⊤ : ℕ∞) χ)
    (Rχ: ℝ) (_hRχ: 0 < Rχ) (hχ_supp: ∀ w: Space n, Rχ ≤ ‖w‖ → χ w = 0)
    (ε: ℝ) (hε: 0 < ε): SchwartzMap (Space n) ℂ :=
  have hcs: HasCompactSupport (fun y: Space n => (χ (ε⁻¹ • y): ℂ)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0: Space n) (ε * Rχ)) fun y hy => by
      rw [Function.mem_support] at hy
      replace hy: χ (ε⁻¹ • y) ≠ 0 := fun h => hy (by simp [h])
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hlt; push Not at hlt
      refine hy (hχ_supp (ε⁻¹ • y) ?_)
      rw [norm_smul, norm_eq_abs, abs_of_pos (inv_pos.mpr hε), inv_mul_eq_div, le_div_iff₀ hε]
      linarith
  have hlin: ContDiff ℝ (⊤ : ℕ∞) (fun y: Space n => ε⁻¹ • y) :=
    (ε⁻¹ • ContinuousLinearMap.id ℝ (Space n)).contDiff
  have hcd: ContDiff ℝ (⊤ : ℕ∞) (fun y: Space n => (χ (ε⁻¹ • y): ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hχ_diff.comp hlin)
  hcs.toSchwartzMap hcd
lemma h_126 {n: ℕ} (χ: Space n → ℝ) (hχ_diff: ContDiff ℝ (⊤ : ℕ∞) χ)
    (Rχ: ℝ) (_hRχ: 0 < Rχ) (hχ_supp: ∀ w: Space n, Rχ ≤ ‖w‖ → χ w = 0)
    (ε: ℝ) (hε: 0 < ε) (y: Space n) :
    h_125 χ hχ_diff Rχ _hRχ hχ_supp ε hε y = (χ (ε⁻¹ • y): ℂ) := rfl
lemma h_127 {n: ℕ} (χ: Space n → ℝ) (Rχ: ℝ)
    (hχ_supp: ∀ w: Space n, Rχ ≤ ‖w‖ → χ w = 0) (j: ℕ) {w: Space n} (hw: Rχ < ‖w‖) :
    iteratedFDeriv ℝ j χ w = 0 := by
  have hev: χ =ᶠ[𝓝 w] 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hw] with y hy
    exact hχ_supp y hy.le
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev j).eq_of_nhds]
  simp
lemma h_128 {n: ℕ} (χ: Space n → ℝ) (hχ_diff: ContDiff ℝ (⊤ : ℕ∞) χ)
    (Rχ: ℝ) (_hRχ: 0 < Rχ) (hχ_supp: ∀ w: Space n, Rχ ≤ ‖w‖ → χ w = 0) (j: ℕ) :
    ∃ M: ℝ, 0 ≤ M ∧ ∀ w: Space n, ‖iteratedFDeriv ℝ j χ w‖ ≤ M := by
  have hcont: Continuous (iteratedFDeriv ℝ j χ) :=
    hχ_diff.continuous_iteratedFDeriv (m := j) (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0: Space n) (Rχ + 1)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun w => ?_⟩
  by_cases hw: ‖w‖ ≤ Rχ + 1
  · exact (hM w (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)).trans (le_max_left _ _)
  · push Not at hw
    rw [h_127 χ Rχ hχ_supp j (by linarith), norm_zero]
    exact le_max_right _ _
lemma h_129 {n: ℕ} (hn: 2 ≤ n) {β: ℝ} (hβ: 2 ≤ β)
    (χ: Space n → ℝ) (hχ_diff: ContDiff ℝ (⊤ : ℕ∞) χ) (Rχ: ℝ) (hRχ: 0 < Rχ)
    (hχ_supp: ∀ w: Space n, Rχ ≤ ‖w‖ → χ w = 0)
    (ε: ℝ) (hε: 0 < ε) (x: Space n) :
    let g := h_125 χ hχ_diff Rχ hRχ hχ_supp ε hε
    let cβ := Gamma (β + (n: ℝ) / 2) / (π ^ ((n: ℝ) / 2) * Gamma β)
    (∀ j: ℕ, ∀ t ∈ Ioi (0: ℝ),
      HasDerivAt (fun τ: ℝ =>
          ((cβ * ε ^ (-(j: ℤ)): ℝ): ℂ) *
            ((∫ z in Metric.ball (0: Space n) 1,
                (1 - ‖z‖ ^ 2) ^ (β - 1) *
                  iteratedFDeriv ℝ j χ (ε⁻¹ • (x - τ • z)) (fun _: Fin j => -z): ℝ): ℂ))
        (((cβ * ε ^ (-((j + 1: ℕ): ℤ)): ℝ): ℂ) *
          ((∫ z in Metric.ball (0: Space n) 1,
              (1 - ‖z‖ ^ 2) ^ (β - 1) *
                iteratedFDeriv ℝ (j + 1) χ (ε⁻¹ • (x - t • z)) (fun _: Fin (j + 1) => -z): ℝ): ℂ)) t) ∧
    (∀ j: ℕ, ∀ t ∈ Ioi (0: ℝ),
      iteratedDeriv j (fun τ: ℝ => h_50 β τ g x) t =
        ((cβ * ε ^ (-(j: ℤ)): ℝ): ℂ) *
          ((∫ z in Metric.ball (0: Space n) 1,
              (1 - ‖z‖ ^ 2) ^ (β - 1) *
                iteratedFDeriv ℝ j χ (ε⁻¹ • (x - t • z)) (fun _: Fin j => -z): ℝ): ℂ)) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (fun τ: ℝ => h_50 β τ g x) (Ioi 0) := by
  intro g cβ
  have hβ0: 0 < β := by linarith
  have hβ1: 1 ≤ β - 1 := by linarith
  have hvol_fin: volume (Metric.ball (0: Space n) 1) < ⊤ := measure_ball_lt_top
  have hstep: ∀ j: ℕ, ∀ t: ℝ,
      HasDerivAt (fun τ: ℝ =>
          ∫ z in Metric.ball (0: Space n) 1,
            (1 - ‖z‖ ^ 2) ^ (β - 1) *
              iteratedFDeriv ℝ j χ (ε⁻¹ • (x - τ • z)) (fun _: Fin j => -z))
        (ε⁻¹ * ∫ z in Metric.ball (0: Space n) 1,
            (1 - ‖z‖ ^ 2) ^ (β - 1) *
              iteratedFDeriv ℝ (j + 1) χ (ε⁻¹ • (x - t • z)) (fun _: Fin (j + 1) => -z)) t := by
    intro j t
    obtain ⟨Mj, hMj_nn, hMj⟩ := h_128 χ hχ_diff Rχ hRχ hχ_supp j
    obtain ⟨Mj1, hMj1_nn, hMj1⟩ := h_128 χ hχ_diff Rχ hRχ hχ_supp (j + 1)
    let F: ℝ → Space n → ℝ := fun τ z =>
      (1 - ‖z‖ ^ 2) ^ (β - 1) * iteratedFDeriv ℝ j χ (ε⁻¹ • (x - τ • z)) (fun _: Fin j => -z)
    let F': ℝ → Space n → ℝ := fun τ z =>
      ε⁻¹ * ((1 - ‖z‖ ^ 2) ^ (β - 1) *
        iteratedFDeriv ℝ (j + 1) χ (ε⁻¹ • (x - τ • z)) (fun _: Fin (j + 1) => -z))
    have hF_meas: ∀ τ: ℝ, AEStronglyMeasurable (F τ) (volume.restrict (Metric.ball (0: Space n) 1)) := fun τ => by
      have hc1: ContinuousOn (fun z: Space n => (1 - ‖z‖ ^ 2) ^ (β - 1)) (Metric.ball (0: Space n) 1) := by
        intro z hz
        rw [Metric.mem_ball, dist_zero_right] at hz
        have hpos: 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
        exact ((continuousAt_const.sub (continuousAt_id.norm.pow 2)).rpow continuousAt_const
          (Or.inl hpos.ne')).continuousWithinAt
      have harg: Continuous (fun z: Space n => ε⁻¹ • (x - τ • z)) :=
        (continuous_const.sub (continuous_id.const_smul τ)).const_smul ε⁻¹
      have hc2: Continuous (fun z: Space n => iteratedFDeriv ℝ j χ (ε⁻¹ • (x - τ • z)) (fun _: Fin j => -z)) := by
        have hifd: Continuous (fun z: Space n => iteratedFDeriv ℝ j χ (ε⁻¹ • (x - τ • z))) :=
          (hχ_diff.continuous_iteratedFDeriv (m := j) (WithTop.coe_le_coe.mpr le_top)).comp harg
        have hvec: Continuous (fun z: Space n => (fun _: Fin j => -z)) :=
          continuous_pi fun _ => continuous_neg
        exact continuous_eval.comp (hifd.prodMk hvec)
      exact (hc1.mul hc2.continuousOn).aestronglyMeasurable Metric.isOpen_ball.measurableSet
    have hF'_meas: AEStronglyMeasurable (F' t) (volume.restrict (Metric.ball (0: Space n) 1)) := by
      have hc1: ContinuousOn (fun z: Space n => (1 - ‖z‖ ^ 2) ^ (β - 1)) (Metric.ball (0: Space n) 1) := by
        intro z hz
        rw [Metric.mem_ball, dist_zero_right] at hz
        have hpos: 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
        exact ((continuousAt_const.sub (continuousAt_id.norm.pow 2)).rpow continuousAt_const
          (Or.inl hpos.ne')).continuousWithinAt
      have harg: Continuous (fun z: Space n => ε⁻¹ • (x - t • z)) :=
        (continuous_const.sub (continuous_id.const_smul t)).const_smul ε⁻¹
      have hc2: Continuous (fun z: Space n => iteratedFDeriv ℝ (j + 1) χ (ε⁻¹ • (x - t • z)) (fun _: Fin (j + 1) => -z)) := by
        have hifd: Continuous (fun z: Space n => iteratedFDeriv ℝ (j + 1) χ (ε⁻¹ • (x - t • z))) :=
          (hχ_diff.continuous_iteratedFDeriv (m := j + 1) (WithTop.coe_le_coe.mpr le_top)).comp harg
        have hvec: Continuous (fun z: Space n => (fun _: Fin (j + 1) => -z)) :=
          continuous_pi fun _ => continuous_neg
        exact continuous_eval.comp (hifd.prodMk hvec)
      exact (continuousOn_const.mul (hc1.mul hc2.continuousOn)).aestronglyMeasurable Metric.isOpen_ball.measurableSet
    have hF_int: Integrable (F t) (volume.restrict (Metric.ball (0: Space n) 1)) := by
      refine (integrableOn_const (C := Mj) hvol_fin.ne).mono' (hF_meas t) ?_
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hw1: 0 ≤ 1 - ‖z‖ ^ 2 ∧ 1 - ‖z‖ ^ 2 ≤ 1 := ⟨by nlinarith [norm_nonneg z], by nlinarith [sq_nonneg ‖z‖]⟩
      have hpow1: (1 - ‖z‖ ^ 2) ^ (β - 1) ≤ 1 := rpow_le_one hw1.1 hw1.2 (by linarith)
      dsimp [F]
      rw [abs_mul, abs_of_nonneg (rpow_nonneg hw1.1 _)]
      have hml := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ j χ (ε⁻¹ • (x - t • z))) (fun _: Fin j => -z)
      simp only [norm_neg, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hml
      have hzp: ‖z‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg z) hz.le
      have hml': |iteratedFDeriv ℝ j χ (ε⁻¹ • (x - t • z)) (fun _: Fin j => -z)| ≤ Mj := by
        rw [← norm_eq_abs]
        exact hml.trans ((mul_le_of_le_one_right (norm_nonneg _) hzp).trans (hMj _))
      calc (1 - ‖z‖ ^ 2) ^ (β - 1) * |iteratedFDeriv ℝ j χ (ε⁻¹ • (x - t • z)) (fun _: Fin j => -z)|
          ≤ 1 * Mj := mul_le_mul hpow1 hml' (abs_nonneg _) zero_le_one
        _ = Mj := one_mul _
    have h_bound: ∀ᵐ z ∂(volume.restrict (Metric.ball (0: Space n) 1)),
        ∀ τ ∈ Metric.ball t 1, ‖F' τ z‖ ≤ ε⁻¹ * Mj1 := by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz τ _
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hw1: 0 ≤ 1 - ‖z‖ ^ 2 ∧ 1 - ‖z‖ ^ 2 ≤ 1 := ⟨by nlinarith [norm_nonneg z], by nlinarith [sq_nonneg ‖z‖]⟩
      have hpow1: (1 - ‖z‖ ^ 2) ^ (β - 1) ≤ 1 := rpow_le_one hw1.1 hw1.2 (by linarith)
      dsimp [F']
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hε),
        abs_of_nonneg (rpow_nonneg hw1.1 _)]
      have hml := ContinuousMultilinearMap.le_opNorm
        (iteratedFDeriv ℝ (j + 1) χ (ε⁻¹ • (x - τ • z))) (fun _: Fin (j + 1) => -z)
      simp only [norm_neg, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hml
      have hzp: ‖z‖ ^ (j + 1) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz.le
      have hml': |iteratedFDeriv ℝ (j + 1) χ (ε⁻¹ • (x - τ • z)) (fun _: Fin (j + 1) => -z)| ≤ Mj1 := by
        rw [← norm_eq_abs]
        exact hml.trans ((mul_le_of_le_one_right (norm_nonneg _) hzp).trans (hMj1 _))
      calc ε⁻¹ * ((1 - ‖z‖ ^ 2) ^ (β - 1) * |iteratedFDeriv ℝ (j + 1) χ (ε⁻¹ • (x - τ • z)) (fun _: Fin (j + 1) => -z)|)
          ≤ ε⁻¹ * (1 * Mj1) := mul_le_mul_of_nonneg_left (mul_le_mul hpow1 hml' (abs_nonneg _) zero_le_one) (inv_pos.mpr hε).le
        _ = ε⁻¹ * Mj1 := by rw [one_mul]
    have h_diff: ∀ᵐ z ∂(volume.restrict (Metric.ball (0: Space n) 1)),
        ∀ τ ∈ Metric.ball t 1, HasDerivAt (fun s => F s z) (F' τ z) τ := by
      refine Eventually.of_forall fun z τ _ => ?_
      let ev: ContinuousMultilinearMap ℝ (fun _: Fin j => Space n) ℝ →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _: Fin j => Space n) ℝ (fun _: Fin j => -z)
      have hline: HasDerivAt (fun s: ℝ => ε⁻¹ • (x - s • z)) (ε⁻¹ • (-z)) τ := by
        have heq: (fun s: ℝ => ε⁻¹ • (x - s • z)) = fun s: ℝ => ε⁻¹ • x - s • (ε⁻¹ • z) :=
          funext fun s => by rw [smul_sub, smul_comm]
        rw [heq]
        simpa [smul_neg] using ((hasDerivAt_id τ).smul_const (ε⁻¹ • z)).const_sub (ε⁻¹ • x)
      have hdiff: DifferentiableAt ℝ (iteratedFDeriv ℝ j χ) (ε⁻¹ • (x - τ • z)) :=
        (hχ_diff.differentiable_iteratedFDeriv (m := j) (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top j))) _
      have hcomp := (ev.hasFDerivAt.comp_hasDerivAt τ (hdiff.hasFDerivAt.comp_hasDerivAt τ hline)).const_mul
        ((1 - ‖z‖ ^ 2) ^ (β - 1))
      refine hcomp.congr_deriv ?_
      dsimp [F', ev]
      change (1 - ‖z‖ ^ 2) ^ (β - 1) *
        (fderiv ℝ (iteratedFDeriv ℝ j χ) (ε⁻¹ • (x - τ • z)) (ε⁻¹ • (-z)) (fun _: Fin j => -z)) = _
      rw [map_smul, smul_apply, smul_eq_mul, iteratedFDeriv_succ_apply_left]
      change (1 - ‖z‖ ^ 2) ^ (β - 1) *
          (ε⁻¹ * (fderiv ℝ (iteratedFDeriv ℝ j χ) (ε⁻¹ • (x - τ • z)) (-z) (fun _: Fin j => -z))) =
        ε⁻¹ * ((1 - ‖z‖ ^ 2) ^ (β - 1) *
          (fderiv ℝ (iteratedFDeriv ℝ j χ) (ε⁻¹ • (x - τ • z)) (-z) (fun _: Fin j => -z)))
      ring
    have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t zero_lt_one)
      (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound (integrableOn_const (C := ε⁻¹ * Mj1) hvol_fin.ne) h_diff).2
    simpa [F, F', integral_const_mul] using hres
  have hpart1: ∀ j: ℕ, ∀ t ∈ Ioi (0: ℝ),
      HasDerivAt (fun τ: ℝ =>
          ((cβ * ε ^ (-(j: ℤ)): ℝ): ℂ) *
            ((∫ z in Metric.ball (0: Space n) 1,
                (1 - ‖z‖ ^ 2) ^ (β - 1) *
                  iteratedFDeriv ℝ j χ (ε⁻¹ • (x - τ • z)) (fun _: Fin j => -z): ℝ): ℂ))
        (((cβ * ε ^ (-((j + 1: ℕ): ℤ)): ℝ): ℂ) *
          ((∫ z in Metric.ball (0: Space n) 1,
              (1 - ‖z‖ ^ 2) ^ (β - 1) *
                iteratedFDeriv ℝ (j + 1) χ (ε⁻¹ • (x - t • z)) (fun _: Fin (j + 1) => -z): ℝ): ℂ)) t := by
    intro j t _
    have h1 := ((hstep j t).ofReal_comp).const_mul ((cβ * ε ^ (-(j: ℤ)): ℝ): ℂ)
    refine h1.congr_deriv ?_
    have hz: ε ^ (-((j + 1: ℕ): ℤ)) = ε ^ (-(j: ℤ)) * ε⁻¹ := by
      rw [show -((j + 1: ℕ): ℤ) = -(j: ℤ) - 1 by omega, zpow_sub₀ hε.ne', zpow_one, div_eq_mul_inv]
    rw [hz]; push_cast; ring
  have hpart2: ∀ j: ℕ, ∀ t ∈ Ioi (0: ℝ),
      iteratedDeriv j (fun τ: ℝ => h_50 β τ g x) t =
        ((cβ * ε ^ (-(j: ℤ)): ℝ): ℂ) *
          ((∫ z in Metric.ball (0: Space n) 1,
              (1 - ‖z‖ ^ 2) ^ (β - 1) *
                iteratedFDeriv ℝ j χ (ε⁻¹ • (x - t • z)) (fun _: Fin j => -z): ℝ): ℂ) := by
    intro j
    induction j with
    | zero =>
      intro t ht
      rw [iteratedDeriv_zero, h_116 hn hβ0 ht g x]
      simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one, iteratedFDeriv_zero_apply]
      congr 1
      rw [← integral_complex_ofReal]
      refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => ?_
      rw [h_126]; push_cast; rfl
    | succ j ih =>
      intro t ht
      rw [iteratedDeriv_succ]
      have hloc: iteratedDeriv j (fun τ: ℝ => h_50 β τ g x) =ᶠ[𝓝 t] fun τ =>
          ((cβ * ε ^ (-(j: ℤ)): ℝ): ℂ) *
            ((∫ z in Metric.ball (0: Space n) 1,
                (1 - ‖z‖ ^ 2) ^ (β - 1) *
                  iteratedFDeriv ℝ j χ (ε⁻¹ • (x - τ • z)) (fun _: Fin j => -z): ℝ): ℂ) := by
        filter_upwards [isOpen_Ioi.mem_nhds ht] with τ hτ
        exact ih τ hτ
      exact ((hpart1 j t ht).congr_of_eventuallyEq hloc).deriv
  have hpart3: ContDiffOn ℝ (⊤ : ℕ∞) (fun τ: ℝ => h_50 β τ g x) (Ioi 0) := by
    rw [contDiffOn_infty]
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, contDiffOn_zero]
      intro t ht
      have hloc: (fun τ: ℝ => h_50 β τ g x) =ᶠ[𝓝 t] fun τ =>
          ((cβ * ε ^ (-(0: ℤ)): ℝ): ℂ) *
            ((∫ z in Metric.ball (0: Space n) 1,
                (1 - ‖z‖ ^ 2) ^ (β - 1) *
                  iteratedFDeriv ℝ 0 χ (ε⁻¹ • (x - τ • z)) (fun _: Fin 0 => -z): ℝ): ℂ) := by
        filter_upwards [isOpen_Ioi.mem_nhds ht] with τ hτ
        simpa using hpart2 0 τ hτ
      exact ((hpart1 0 t ht).continuousAt.congr hloc.symm).continuousWithinAt
    | succ k ih =>
      simp only [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun t ht => ?_, fun h => absurd h (by simp), ?_⟩
      · have hloc: (fun τ: ℝ => h_50 β τ g x) =ᶠ[𝓝 t] fun τ =>
            ((cβ * ε ^ (-(0: ℤ)): ℝ): ℂ) *
              ((∫ z in Metric.ball (0: Space n) 1,
                  (1 - ‖z‖ ^ 2) ^ (β - 1) *
                    iteratedFDeriv ℝ 0 χ (ε⁻¹ • (x - τ • z)) (fun _: Fin 0 => -z): ℝ): ℂ) := by
          filter_upwards [isOpen_Ioi.mem_nhds ht] with τ hτ
          simpa using hpart2 0 τ hτ
        exact ((hpart1 0 t ht).congr_of_eventuallyEq hloc).differentiableAt.differentiableWithinAt
      ·
        suffices hgen: ∀ (m j: ℕ), ContDiffOn ℝ m (fun τ: ℝ =>
            ((cβ * ε ^ (-(j: ℤ)): ℝ): ℂ) *
              ((∫ z in Metric.ball (0: Space n) 1,
                  (1 - ‖z‖ ^ 2) ^ (β - 1) *
                    iteratedFDeriv ℝ j χ (ε⁻¹ • (x - τ • z)) (fun _: Fin j => -z): ℝ): ℂ)) (Ioi 0) by
          refine (hgen k 1).congr fun t ht => ?_
          simpa [iteratedDeriv_one] using hpart2 1 t ht
        intro m
        induction m with
        | zero =>
          intro j
          simp only [Nat.cast_zero, contDiffOn_zero]
          exact fun t ht => (hpart1 j t ht).continuousAt.continuousWithinAt
        | succ m ihm =>
          intro j
          simp only [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
          refine ⟨fun t ht => (hpart1 j t ht).differentiableAt.differentiableWithinAt, fun h => absurd h (by simp), ?_⟩
          refine (ihm (j + 1)).congr fun t ht => (hpart1 j t ht).deriv
  exact ⟨hpart1, hpart2, hpart3⟩
noncomputable def h_130 {n: ℕ} (β: ℝ) (χ: Space n → ℝ) (Rχ: ℝ) (j: ℕ)
    (δ: ℝ) (θ: Space n): ℝ :=
  ∫ w in Metric.ball (0: Space n) Rχ,
    (max 0 (2 * inner ℝ θ w - δ * ‖w‖ ^ 2)) ^ (β - 1) *
      iteratedFDeriv ℝ j χ w (fun _: Fin j => -(θ - δ • w))
lemma h_131 {n: ℕ} (hn: 2 ≤ n) {β: ℝ} (hβ: 2 ≤ β)
    (χ: Space n → ℝ) (hχ_diff: ContDiff ℝ (⊤ : ℕ∞) χ) (Rχ: ℝ) (hRχ: 0 < Rχ)
    (hχ_supp: ∀ w: Space n, Rχ ≤ ‖w‖ → χ w = 0)
    (ε: ℝ) (hε: 0 < ε) (x: Space n) (hx: x ≠ 0) (j: ℕ) :
    let g := h_125 χ hχ_diff Rχ hRχ hχ_supp ε hε
    let cβ := Gamma (β + (n: ℝ) / 2) / (π ^ ((n: ℝ) / 2) * Gamma β)
    let s := ‖x‖
    let θ := s⁻¹ • x
    let δ := ε / s
    ((s ^ j: ℝ): ℂ) * iteratedDeriv j (fun τ: ℝ => h_50 β τ g x) s =
      ((cβ * δ ^ (β - 1 + (n: ℝ) - (j: ℝ)) * h_130 β χ Rχ j δ θ: ℝ): ℂ) := by
  intro g cβ s θ δ
  have hs: 0 < s := norm_pos_iff.mpr hx
  have hδ: 0 < δ := div_pos hε hs
  have hθ: ‖θ‖ = 1 := by
    dsimp [θ]; rw [norm_smul, norm_eq_abs, abs_of_pos (inv_pos.mpr hs), inv_mul_cancel₀ hs.ne']
  have hβ1: 0 < β - 1 := by linarith
  have hider := (h_129 hn hβ χ hχ_diff Rχ hRχ hχ_supp ε hε x).2.1 j s hs
  rw [hider]
  have hfull: ∫ z in Metric.ball (0: Space n) 1,
        (1 - ‖z‖ ^ 2) ^ (β - 1) * iteratedFDeriv ℝ j χ (ε⁻¹ • (x - s • z)) (fun _: Fin j => -z) =
      ∫ z: Space n,
        (max 0 (1 - ‖z‖ ^ 2)) ^ (β - 1) * iteratedFDeriv ℝ j χ (ε⁻¹ • (x - s • z)) (fun _: Fin j => -z) := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz: z ∈ Metric.ball (0: Space n) 1
    · rw [Set.indicator_of_mem hz]
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hpos: 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      dsimp only
      rw [max_eq_right hpos]
    · rw [Set.indicator_of_notMem hz]
      rw [Metric.mem_ball, dist_zero_right, not_lt] at hz
      have hnp: 1 - ‖z‖ ^ 2 ≤ 0 := by nlinarith
      dsimp only
      rw [max_eq_left hnp, Real.zero_rpow hβ1.ne', zero_mul]
  have hchg: ∫ z: Space n,
        (max 0 (1 - ‖z‖ ^ 2)) ^ (β - 1) * iteratedFDeriv ℝ j χ (ε⁻¹ • (x - s • z)) (fun _: Fin j => -z) =
      δ ^ (β - 1 + (n: ℝ)) * h_130 β χ Rχ j δ θ := by
    let H: Space n → ℝ := fun z =>
      (max 0 (1 - ‖z‖ ^ 2)) ^ (β - 1) * iteratedFDeriv ℝ j χ (ε⁻¹ • (x - s • z)) (fun _: Fin j => -z)
    have h1: ∫ z: Space n, H z = ∫ y: Space n, H (θ + y) :=
      (integral_add_left_eq_self H θ).symm
    have h2 := Measure.integral_comp_smul (μ := (volume: Measure (Space n)))
      (fun y: Space n => H (θ + y)) (-δ)
    rw [finrank_euclideanSpace_fin, abs_inv, abs_pow, abs_neg, abs_of_pos hδ, smul_eq_mul] at h2
    have h3: ∫ y: Space n, H (θ + y) = δ ^ n * ∫ w: Space n, H (θ + (-δ) • w) := by
      rw [h2, ← mul_assoc, mul_inv_cancel₀ (pow_pos hδ n).ne', one_mul]
    rw [h1, h3]
    have harg: ∀ w: Space n, θ + (-δ) • w = θ - δ • w := fun w => by
      rw [neg_smul, sub_eq_add_neg]
    have hpt: ∀ w: Space n, H (θ + (-δ) • w) =
        δ ^ (β - 1) * ((Metric.ball (0: Space n) Rχ).indicator
          (fun w => (max 0 (2 * inner ℝ θ w - δ * ‖w‖ ^ 2)) ^ (β - 1) *
            iteratedFDeriv ℝ j χ w (fun _: Fin j => -(θ - δ • w))) w) := by
      intro w
      rw [harg]
      have harg_w: ε⁻¹ • (x - s • (θ - δ • w)) = w := by
        have hst: s • θ = x := smul_inv_smul₀ hs.ne' x
        have hsd: s * δ = ε := mul_div_cancel₀ ε hs.ne'
        rw [smul_sub s θ, hst, smul_smul, hsd, sub_sub_cancel, inv_smul_smul₀ hε.ne']
      have hnorm_id: 1 - ‖θ - δ • w‖ ^ 2 = δ * (2 * inner ℝ θ w - δ * ‖w‖ ^ 2) := by
        rw [norm_sub_sq_real, hθ, norm_smul, norm_eq_abs, abs_of_pos hδ, inner_smul_right]
        ring
      have hmax: max 0 (1 - ‖θ - δ • w‖ ^ 2) = δ * max 0 (2 * inner ℝ θ w - δ * ‖w‖ ^ 2) := by
        rw [hnorm_id, mul_max_of_nonneg _ _ hδ.le, mul_zero]
      dsimp [H]
      rw [harg_w, hmax, Real.mul_rpow hδ.le (le_max_left _ _)]
      by_cases hw: w ∈ Metric.ball (0: Space n) Rχ
      · rw [Set.indicator_of_mem hw]; ring
      · rw [Set.indicator_of_notMem hw, mul_zero]
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hw
        by_cases hlt: Rχ < ‖w‖
        · rw [h_127 χ Rχ hχ_supp j hlt]; simp
        ·
          have heq: ‖w‖ = Rχ := le_antisymm (le_of_not_gt hlt) hw
          have hzero: iteratedFDeriv ℝ j χ w = 0 := by
            have hseq: Filter.Tendsto (fun k: ℕ => ((1 + 1 / ((k: ℝ) + 1)) • w)) atTop (𝓝 w) := by
              have h1: Filter.Tendsto (fun k: ℕ => (1: ℝ) + 1 / ((k: ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
                tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
              simpa using h1.smul_const w
            have hcont: Filter.Tendsto (fun k: ℕ => iteratedFDeriv ℝ j χ ((1 + 1 / ((k: ℝ) + 1)) • w)) atTop
                (𝓝 (iteratedFDeriv ℝ j χ w)) :=
              (hχ_diff.continuous_iteratedFDeriv (m := j) (WithTop.coe_le_coe.mpr le_top)).continuousAt.tendsto.comp hseq
            have hconst: (fun k: ℕ => iteratedFDeriv ℝ j χ ((1 + 1 / ((k: ℝ) + 1)) • w)) = fun _ => 0 := by
              funext k
              refine h_127 χ Rχ hχ_supp j ?_
              rw [norm_smul, norm_eq_abs, abs_of_pos (by positivity), heq]
              have: 0 < 1 / ((k: ℝ) + 1) := by positivity
              nlinarith
            rw [hconst] at hcont
            exact tendsto_nhds_unique hcont tendsto_const_nhds
          rw [hzero]; simp
    simp_rw [hpt]
    rw [integral_const_mul, integral_indicator Metric.isOpen_ball.measurableSet, ← mul_assoc]
    congr 1
    rw [← rpow_natCast δ n, ← rpow_add hδ, add_comm (n: ℝ) (β - 1)]
  rw [hfull, hchg]
  have hpow: s ^ j * (cβ * ε ^ (-(j: ℤ)) * δ ^ (β - 1 + (n: ℝ))) =
      cβ * δ ^ (β - 1 + (n: ℝ) - (j: ℝ)) := by
    have h1: s ^ j * ε ^ (-(j: ℤ)) = δ ^ (-(j: ℝ)) := by
      dsimp [δ]
      rw [Real.div_rpow hε.le hs.le, rpow_neg hε.le, rpow_neg hs.le,
        rpow_natCast, rpow_natCast, zpow_neg, zpow_natCast, div_inv_eq_mul, mul_comm]
    rw [rpow_sub hδ, div_eq_mul_inv, ← rpow_neg hδ.le]
    calc s ^ j * (cβ * ε ^ (-(j: ℤ)) * δ ^ (β - 1 + (n: ℝ)))
        = cβ * (δ ^ (β - 1 + (n: ℝ)) * (s ^ j * ε ^ (-(j: ℤ)))) := by ring
      _ = cβ * (δ ^ (β - 1 + (n: ℝ)) * δ ^ (-(j: ℝ))) := by rw [h1]
  calc ((s ^ j: ℝ): ℂ) * (((cβ * ε ^ (-(j: ℤ)): ℝ): ℂ) *
        ((δ ^ (β - 1 + (n: ℝ)) * h_130 β χ Rχ j δ θ: ℝ): ℂ))
      = (((s ^ j * (cβ * ε ^ (-(j: ℤ)) * δ ^ (β - 1 + (n: ℝ)))) * h_130 β χ Rχ j δ θ: ℝ): ℂ) := by
        push_cast; ring
    _ = ((cβ * δ ^ (β - 1 + (n: ℝ) - (j: ℝ)) * h_130 β χ Rχ j δ θ: ℝ): ℂ) := by
        rw [hpow]
noncomputable def h_132 {n: ℕ} (hn: 1 ≤ n) (β: ℝ) (u: ℝ): ℝ :=
  ∫ w: Space n, (max 0 (w ⟨0, by omega⟩ + u)) ^ (β - 1) * h_117 w
lemma h_133 {n: ℕ} (hn: 1 ≤ n) {β: ℝ} (hβ: 2 ≤ β) (k: ℕ) :
    let e₀: Space n := EuclideanSpace.single ⟨0, by omega⟩ (1: ℝ)
    (∀ u: ℝ, iteratedDeriv k (h_132 hn β) u =
      ∫ w: Space n, (max 0 (w ⟨0, by omega⟩ + u)) ^ (β - 1) *
        iteratedFDeriv ℝ k (h_117 (n := n)) w (fun _: Fin k => -e₀)) ∧
    ContDiff ℝ (⊤ : ℕ∞) (h_132 hn β) := by
  intro e₀
  have he₀: ‖e₀‖ = 1 := by simp [e₀]
  have hβ1: 1 ≤ β - 1 := by linarith
  have hstep: ∀ (j: ℕ) (u: ℝ),
      HasDerivAt (fun v: ℝ => ∫ y: Space n, (max 0 (y ⟨0, by omega⟩)) ^ (β - 1) *
          iteratedFDeriv ℝ j (h_117 (n := n)) (y - v • e₀) (fun _: Fin j => -e₀))
        (∫ y: Space n, (max 0 (y ⟨0, by omega⟩)) ^ (β - 1) *
          iteratedFDeriv ℝ (j + 1) (h_117 (n := n)) (y - u • e₀) (fun _: Fin (j + 1) => -e₀)) u := by
    intro j u
    let R: ℝ := |u| + 3
    have hRpos: 0 < R := by dsimp [R]; positivity
    obtain ⟨Mj, hMj_nn, hMj⟩ := h_128 (h_117 (n := n)) h_118 1 zero_lt_one
      (fun _ hw => h_122 hw) j
    obtain ⟨Mj1, hMj1_nn, hMj1⟩ := h_128 (h_117 (n := n)) h_118 1 zero_lt_one
      (fun _ hw => h_122 hw) (j + 1)
    let F: ℝ → Space n → ℝ := fun v y =>
      (max 0 (y ⟨0, by omega⟩)) ^ (β - 1) *
        iteratedFDeriv ℝ j (h_117 (n := n)) (y - v • e₀) (fun _: Fin j => -e₀)
    let F': ℝ → Space n → ℝ := fun v y =>
      (max 0 (y ⟨0, by omega⟩)) ^ (β - 1) *
        iteratedFDeriv ℝ (j + 1) (h_117 (n := n)) (y - v • e₀) (fun _: Fin (j + 1) => -e₀)
    have hsupp: ∀ v ∈ Metric.ball u 1, ∀ y: Space n, R < ‖y‖ →
        iteratedFDeriv ℝ j (h_117 (n := n)) (y - v • e₀) = 0 ∧
        iteratedFDeriv ℝ (j + 1) (h_117 (n := n)) (y - v • e₀) = 0 := by
      intro v hv y hy
      rw [Metric.mem_ball, Real.dist_eq] at hv
      have hv_abs: |v| ≤ |u| + 1 := by linarith [abs_sub_abs_le_abs_sub v u]
      have hve: ‖v • e₀‖ ≤ |u| + 1 := by
        rw [norm_smul, norm_eq_abs, he₀, mul_one]; exact hv_abs
      have hnorm_gt: 1 < ‖y - v • e₀‖ := by
        have := norm_sub_norm_le y (v • e₀)
        dsimp [R] at hy; linarith
      exact ⟨h_127 _ 1 (fun _ hw => h_122 hw) j hnorm_gt,
        h_127 _ 1 (fun _ hw => h_122 hw) (j + 1) hnorm_gt⟩
    have hF_cont: ∀ v: ℝ, Continuous (F v) := fun v => by
      have hc1: Continuous (fun y: Space n => (max 0 (y ⟨0, by omega⟩)) ^ (β - 1)) :=
        (continuous_const.max (EuclideanSpace.proj (𝕜 := ℝ) (⟨0, by omega⟩: Fin n)).continuous).rpow_const
          (fun _ => Or.inr (by linarith))
      have hc2: Continuous (fun y: Space n => iteratedFDeriv ℝ j (h_117 (n := n)) (y - v • e₀) (fun _: Fin j => -e₀)) :=
        (ContinuousMultilinearMap.apply ℝ (fun _: Fin j => Space n) ℝ (fun _: Fin j => -e₀)).continuous.comp
          ((h_118.continuous_iteratedFDeriv (m := j) (WithTop.coe_le_coe.mpr le_top)).comp (continuous_id.sub continuous_const))
      exact hc1.mul hc2
    have hF'_cont: Continuous (F' u) := by
      have hc1: Continuous (fun y: Space n => (max 0 (y ⟨0, by omega⟩)) ^ (β - 1)) :=
        (continuous_const.max (EuclideanSpace.proj (𝕜 := ℝ) (⟨0, by omega⟩: Fin n)).continuous).rpow_const
          (fun _ => Or.inr (by linarith))
      have hc2: Continuous (fun y: Space n => iteratedFDeriv ℝ (j + 1) (h_117 (n := n)) (y - u • e₀) (fun _: Fin (j + 1) => -e₀)) :=
        (ContinuousMultilinearMap.apply ℝ (fun _: Fin (j + 1) => Space n) ℝ (fun _: Fin (j + 1) => -e₀)).continuous.comp
          ((h_118.continuous_iteratedFDeriv (m := j + 1) (WithTop.coe_le_coe.mpr le_top)).comp (continuous_id.sub continuous_const))
      exact hc1.mul hc2
    let bound: Space n → ℝ := (Metric.closedBall (0: Space n) R).indicator (fun _ => R ^ (β - 1) * Mj1)
    have hbound_int: Integrable bound volume :=
      (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
        (integrableOn_const measure_closedBall_lt_top.ne)
    have hF_int: Integrable (F u) volume := by
      have hdom: Integrable ((Metric.closedBall (0: Space n) R).indicator (fun _ => R ^ (β - 1) * Mj)) volume :=
        (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
          (integrableOn_const measure_closedBall_lt_top.ne)
      refine hdom.mono' (hF_cont u).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
      by_cases hy: y ∈ Metric.closedBall (0: Space n) R
      · rw [Set.indicator_of_mem hy]
        rw [Metric.mem_closedBall, dist_zero_right] at hy
        have hy0: max 0 (y ⟨0, by omega⟩) ≤ R :=
          max_le hRpos.le ((le_abs_self _).trans (le_trans (by simpa [norm_eq_abs] using PiLp.norm_apply_le y (⟨0, by omega⟩: Fin n)) hy))
        have hml := ContinuousMultilinearMap.le_opNorm
          (iteratedFDeriv ℝ j (h_117 (n := n)) (y - u • e₀)) (fun _: Fin j => -e₀)
        simp only [norm_neg, he₀, Finset.prod_const, one_pow, mul_one] at hml
        dsimp [F]
        rw [abs_mul, abs_of_nonneg (rpow_nonneg (le_max_left _ _) _), ← norm_eq_abs]
        exact mul_le_mul (rpow_le_rpow (le_max_left _ _) hy0 (by linarith)) (hml.trans (hMj _)) (norm_nonneg _)
          (rpow_pos_of_pos hRpos _).le
      · rw [Set.indicator_of_notMem hy]
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
        dsimp [F]; rw [(hsupp u (Metric.mem_ball_self zero_lt_one) y hy).1]; simp
    have h_bound: ∀ᵐ y ∂volume, ∀ v ∈ Metric.ball u 1, ‖F' v y‖ ≤ bound y := by
      refine Eventually.of_forall fun y v hv => ?_
      by_cases hy: y ∈ Metric.closedBall (0: Space n) R
      · dsimp [bound]; rw [Set.indicator_of_mem hy]
        rw [Metric.mem_closedBall, dist_zero_right] at hy
        have hy0: max 0 (y ⟨0, by omega⟩) ≤ R :=
          max_le hRpos.le ((le_abs_self _).trans (le_trans (by simpa [norm_eq_abs] using PiLp.norm_apply_le y (⟨0, by omega⟩: Fin n)) hy))
        have hml := ContinuousMultilinearMap.le_opNorm
          (iteratedFDeriv ℝ (j + 1) (h_117 (n := n)) (y - v • e₀)) (fun _: Fin (j + 1) => -e₀)
        simp only [norm_neg, he₀, Finset.prod_const, one_pow, mul_one] at hml
        dsimp [F']
        rw [abs_mul, abs_of_nonneg (rpow_nonneg (le_max_left _ _) _), ← norm_eq_abs]
        exact mul_le_mul (rpow_le_rpow (le_max_left _ _) hy0 (by linarith)) (hml.trans (hMj1 _)) (norm_nonneg _)
          (rpow_pos_of_pos hRpos _).le
      · dsimp [bound]; rw [Set.indicator_of_notMem hy]
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
        dsimp [F']; rw [(hsupp v hv y hy).2]; simp
    have h_diff: ∀ᵐ y ∂volume, ∀ v ∈ Metric.ball u 1, HasDerivAt (fun s => F s y) (F' v y) v := by
      refine Eventually.of_forall fun y v _ => ?_
      let ev: ContinuousMultilinearMap ℝ (fun _: Fin j => Space n) ℝ →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _: Fin j => Space n) ℝ (fun _: Fin j => -e₀)
      have hline: HasDerivAt (fun s: ℝ => y - s • e₀) (-e₀) v := by
        simpa using ((hasDerivAt_id v).smul_const e₀).const_sub y
      have hdiff: DifferentiableAt ℝ (iteratedFDeriv ℝ j (h_117 (n := n))) (y - v • e₀) :=
        (h_118.differentiable_iteratedFDeriv (m := j) (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top j))) _
      have hcomp := (ev.hasFDerivAt.comp_hasDerivAt v (hdiff.hasFDerivAt.comp_hasDerivAt v hline)).const_mul
        ((max 0 (y ⟨0, by omega⟩)) ^ (β - 1))
      refine hcomp.congr_deriv ?_
      dsimp [F', ev]
      change (max 0 (y ⟨0, by omega⟩)) ^ (β - 1) *
        (fderiv ℝ (iteratedFDeriv ℝ j (h_117 (n := n))) (y - v • e₀) (-e₀) (fun _: Fin j => -e₀)) = _
      rw [iteratedFDeriv_succ_apply_left]
      rfl
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds u zero_lt_one)
      (Eventually.of_forall fun v => (hF_cont v).aestronglyMeasurable) hF_int hF'_cont.aestronglyMeasurable
      h_bound hbound_int h_diff).2
  have htrans: ∀ (j: ℕ) (u: ℝ),
      (∫ y: Space n, (max 0 (y ⟨0, by omega⟩)) ^ (β - 1) *
          iteratedFDeriv ℝ j (h_117 (n := n)) (y - u • e₀) (fun _: Fin j => -e₀)) =
      (∫ w: Space n, (max 0 (w ⟨0, by omega⟩ + u)) ^ (β - 1) *
          iteratedFDeriv ℝ j (h_117 (n := n)) w (fun _: Fin j => -e₀)) := by
    intro j u
    rw [← integral_add_right_eq_self _ (u • e₀)]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp [e₀, PiLp.add_apply, add_sub_cancel_right]
  have hider: ∀ j: ℕ, ∀ u: ℝ, iteratedDeriv j (h_132 hn β) u =
      ∫ y: Space n, (max 0 (y ⟨0, by omega⟩)) ^ (β - 1) *
        iteratedFDeriv ℝ j (h_117 (n := n)) (y - u • e₀) (fun _: Fin j => -e₀) := by
    intro j
    induction j with
    | zero =>
      intro u
      rw [iteratedDeriv_zero, htrans 0 u]
      simp [h_132, iteratedFDeriv_zero_apply]
    | succ j ih =>
      intro u
      rw [iteratedDeriv_succ]
      have heq: iteratedDeriv j (h_132 hn β) = fun v =>
          ∫ y: Space n, (max 0 (y ⟨0, by omega⟩)) ^ (β - 1) *
            iteratedFDeriv ℝ j (h_117 (n := n)) (y - v • e₀) (fun _: Fin j => -e₀) := funext ih
      rw [heq]
      exact (hstep j u).deriv
  refine ⟨fun u => (hider k u).trans (htrans k u), ?_⟩
  rw [contDiff_infty]
  intro m
  suffices hgen: ∀ (m j: ℕ), ContDiff ℝ m (fun u: ℝ =>
      ∫ y: Space n, (max 0 (y ⟨0, by omega⟩)) ^ (β - 1) *
        iteratedFDeriv ℝ j (h_117 (n := n)) (y - u • e₀) (fun _: Fin j => -e₀)) by
    have h0: h_132 hn β = fun u =>
        ∫ y: Space n, (max 0 (y ⟨0, by omega⟩)) ^ (β - 1) *
          iteratedFDeriv ℝ 0 (h_117 (n := n)) (y - u • e₀) (fun _: Fin 0 => -e₀) :=
      funext fun u => by simpa using hider 0 u
    rw [h0]; exact hgen m 0
  intro m
  induction m with
  | zero =>
    intro j; simp only [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun u => (hstep j u).continuousAt
  | succ m ihm =>
    intro j; simp only [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun u => (hstep j u).differentiableAt, fun h => absurd h (by simp), ?_⟩
    have hdeq: deriv (fun u: ℝ => ∫ y: Space n, (max 0 (y ⟨0, by omega⟩)) ^ (β - 1) *
        iteratedFDeriv ℝ j (h_117 (n := n)) (y - u • e₀) (fun _: Fin j => -e₀)) =
        fun u => ∫ y: Space n, (max 0 (y ⟨0, by omega⟩)) ^ (β - 1) *
          iteratedFDeriv ℝ (j + 1) (h_117 (n := n)) (y - u • e₀) (fun _: Fin (j + 1) => -e₀) :=
      funext fun u => (hstep j u).deriv
    rw [hdeq]; exact ihm (j + 1)
lemma h_134 {n: ℕ} (hn: 1 ≤ n) {β: ℝ} (hβ: 2 ≤ β) (k: ℕ) :
    ∃ u₀: ℝ, iteratedDeriv k (h_132 hn β) u₀ ≠ 0 := by
  have hdiff: ContDiff ℝ (⊤ : ℕ∞) (h_132 hn β) := (h_133 hn hβ k).2
  have hzero_left: ∀ u: ℝ, u ≤ -1 → h_132 hn β u = 0 := by
    intro u hu
    unfold h_132
    refine integral_eq_zero_of_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    by_cases hw: 1 ≤ ‖w‖
    · rw [h_122 hw, mul_zero]; rfl
    · push Not at hw
      have hw0: w ⟨0, by omega⟩ ≤ 1 :=
        (le_abs_self _).trans (le_trans (by simpa [norm_eq_abs] using PiLp.norm_apply_le w (⟨0, by omega⟩: Fin n)) hw.le)
      rw [max_eq_left (by linarith), Real.zero_rpow (by linarith: β - 1 ≠ 0), zero_mul]; rfl
  have hpos_one: 0 < h_132 hn β 1 := by
    unfold h_132
    let B: Set (Space n) := {w: Space n | ∀ i: Fin n, w i ∈ Icc (-(1 / (2 * √(n: ℝ)))) (1 / (2 * √(n: ℝ)))}
    have hB_meas: MeasurableSet B := h_59 _ _
    have hB_vol: volume B = ofReal ((1 / √(n: ℝ)) ^ n) := by
      rw [h_60 _ _ (fun _ => by linarith [div_pos one_pos (mul_pos two_pos (sqrt_pos.mpr (by positivity: (0: ℝ) < (n: ℝ))))])]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1; ring
    have hB_pos: 0 < volume.real B := by
      rw [Measure.real, hB_vol, ENNReal.toReal_ofReal (by positivity)]
      exact pow_pos (div_pos one_pos (sqrt_pos.mpr (by positivity))) n
    have hint: Integrable (fun w: Space n => (max 0 (w ⟨0, by omega⟩ + 1)) ^ (β - 1) * h_117 w) volume := by
      have hcont: Continuous (fun w: Space n => (max 0 (w ⟨0, by omega⟩ + 1)) ^ (β - 1) * h_117 w) :=
        ((continuous_const.max ((EuclideanSpace.proj (𝕜 := ℝ) (⟨0, by omega⟩: Fin n)).continuous.add continuous_const)).rpow_const
          (fun _ => Or.inr (by linarith))).mul h_118.continuous
      exact hcont.integrable_of_hasCompactSupport (h_123.mul_left)
    have hpt: ∀ w ∈ B, (1 / 2: ℝ) ^ (β - 1) ≤ (max 0 (w ⟨0, by omega⟩ + 1)) ^ (β - 1) * h_117 w := by
      intro w hw
      have hw_norm: ‖w‖ ≤ 1 / 2 := by
        have hsq: ‖w‖ ^ 2 ≤ (1 / 2: ℝ)^2 := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ i: Fin n, ‖w i‖ ^ 2
              ≤ ∑ _i: Fin n, (1 / (2 * √(n: ℝ)))^2 := Finset.sum_le_sum fun i _ => by
                rw [norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hw i)) 2
            _ = (n: ℝ) * (1 / (2 * √(n: ℝ)))^2 := by simp
            _ = (1 / 2: ℝ)^2 := by
                rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
                have hn0: (n: ℝ) ≠ 0 := by positivity
                field_simp [hn0]
        nlinarith [norm_nonneg w]
      have hw0: 1 / 2 ≤ w ⟨0, by omega⟩ + 1 := by
        have h1: |w ⟨0, by omega⟩| ≤ 1 / 2 :=
          le_trans (by simpa [norm_eq_abs] using PiLp.norm_apply_le w (⟨0, by omega⟩: Fin n)) hw_norm
        linarith [(abs_le.mp h1).1]
      rw [h_121 hw_norm, mul_one, max_eq_right (by linarith)]
      exact rpow_le_rpow (by norm_num) hw0 (by linarith)
    have hlow: (1 / 2: ℝ) ^ (β - 1) * volume.real B ≤
        ∫ w in B, (max 0 (w ⟨0, by omega⟩ + 1)) ^ (β - 1) * h_117 w := by
      calc (1 / 2: ℝ) ^ (β - 1) * volume.real B
          = ∫ _w in B, (1 / 2: ℝ) ^ (β - 1) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ w in B, (max 0 (w ⟨0, by omega⟩ + 1)) ^ (β - 1) * h_117 w :=
            setIntegral_mono_on (integrableOn_const (by rw [hB_vol]; exact ENNReal.ofReal_lt_top.ne))
              hint.integrableOn hB_meas hpt
    have hle := setIntegral_le_integral (s := B) hint (Eventually.of_forall fun w =>
      mul_nonneg (rpow_nonneg (le_max_left _ _) _) (h_119 w))
    have hprod_pos: 0 < (1 / 2: ℝ) ^ (β - 1) * volume.real B :=
      mul_pos (rpow_pos_of_pos (by norm_num) _) hB_pos
    linarith
  by_contra hall
  push Not at hall
  have hvanish: ∀ m: ℕ, (∀ u: ℝ, iteratedDeriv m (h_132 hn β) u = 0) → ∀ u: ℝ, h_132 hn β u = 0 := by
    intro m
    induction m with
    | zero => intro h u; simpa using h u
    | succ m ih =>
      intro h
      have hderiv_zero: ∀ u: ℝ, deriv (iteratedDeriv m (h_132 hn β)) u = 0 := by
        intro u; rw [← iteratedDeriv_succ]; exact h u
      have hdiff_m: Differentiable ℝ (iteratedDeriv m (h_132 hn β)) :=
        hdiff.differentiable_iteratedDeriv m (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top m))
      have hconst := is_const_of_deriv_eq_zero hdiff_m hderiv_zero
      have hat_neg2: iteratedDeriv m (h_132 hn β) (-2) = 0 := by
        have hev: h_132 hn β =ᶠ[𝓝 (-2: ℝ)] 0 := by
          filter_upwards [isOpen_Iio.mem_nhds (by norm_num: (-2: ℝ) ∈ Iio (-1: ℝ))] with v hv
          exact hzero_left v hv.le
        rw [Filter.EventuallyEq.iteratedDeriv_eq m hev]; simp
      exact ih fun u => (hconst u (-2)).trans hat_neg2
  have h1 := hvanish k hall 1
  linarith
lemma h_135 {n: ℕ} {β: ℝ} (hβ: 2 ≤ β)
    (χ: Space n → ℝ) (hχ_diff: ContDiff ℝ (⊤ : ℕ∞) χ) (Rχ: ℝ) (hRχ: 0 < Rχ)
    (hχ_supp: ∀ w: Space n, Rχ ≤ ‖w‖ → χ w = 0) (j: ℕ) :
    Continuous (fun p: ℝ × Space n => h_130 β χ Rχ j p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨δ₀, θ₀⟩
  obtain ⟨Mj, hMj_nn, hMj⟩ := h_128 χ hχ_diff Rχ hRχ hχ_supp j
  let S: ℝ := (|δ₀| + 1) * Rχ + (‖θ₀‖ + 1) + 1
  let B: ℝ := (2 * (‖θ₀‖ + 1) * Rχ + (|δ₀| + 1) * Rχ^2 + 1) ^ (β - 1) * (Mj * S ^ j)
  let F: ℝ × Space n → Space n → ℝ := fun p w =>
    (max 0 (2 * inner ℝ p.2 w - p.1 * ‖w‖ ^ 2)) ^ (β - 1) *
      iteratedFDeriv ℝ j χ w (fun _: Fin j => -(p.2 - p.1 • w))
  have hvol_fin: volume (Metric.ball (0: Space n) Rχ) < ⊤ := measure_ball_lt_top
  refine continuousAt_of_dominated (bound := fun _: Space n => B) ?_ ?_ (integrableOn_const hvol_fin.ne) ?_
  · refine Eventually.of_forall fun p => ?_
    have hc1: Continuous (fun w: Space n => (max 0 (2 * inner ℝ p.2 w - p.1 * ‖w‖ ^ 2)) ^ (β - 1)) :=
      (continuous_const.max ((continuous_const.mul (continuous_inner.comp (continuous_const.prodMk continuous_id))).sub
        (continuous_const.mul (continuous_norm.pow 2)))).rpow_const (fun _ => Or.inr (by linarith))
    have hc2: Continuous (fun w: Space n => iteratedFDeriv ℝ j χ w (fun _: Fin j => -(p.2 - p.1 • w))) :=
      continuous_eval.comp
        ((hχ_diff.continuous_iteratedFDeriv (m := j) (WithTop.coe_le_coe.mpr le_top)).prodMk
          (continuous_pi fun _ => (continuous_const.sub (continuous_id.const_smul p.1)).neg))
    exact (hc1.mul hc2).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds (δ₀, θ₀) zero_lt_one] with p hp
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with w hw
    rw [Metric.mem_ball] at hp
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hp1: |p.1| ≤ |δ₀| + 1 := by
      have h: dist p.1 δ₀ ≤ 1 := le_trans (le_max_left _ _) (by simpa [Prod.dist_eq] using hp.le)
      rw [Real.dist_eq] at h; linarith [abs_sub_abs_le_abs_sub p.1 δ₀]
    have hp2: ‖p.2‖ ≤ ‖θ₀‖ + 1 := by
      have h: dist p.2 θ₀ ≤ 1 := le_trans (le_max_right _ _) (by simpa [Prod.dist_eq] using hp.le)
      rw [dist_eq_norm] at h; linarith [norm_sub_norm_le p.2 θ₀]
    have hinner: |2 * inner ℝ p.2 w - p.1 * ‖w‖ ^ 2| ≤ 2 * (‖θ₀‖ + 1) * Rχ + (|δ₀| + 1) * Rχ^2 := by
      have h1: |inner ℝ p.2 w| ≤ (‖θ₀‖ + 1) * Rχ :=
        (abs_real_inner_le_norm p.2 w).trans (mul_le_mul hp2 hw.le (norm_nonneg w) (by positivity))
      have h2: |p.1 * ‖w‖ ^ 2| ≤ (|δ₀| + 1) * Rχ^2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg ‖w‖)]
        exact mul_le_mul hp1 (pow_le_pow_left₀ (norm_nonneg w) hw.le 2) (sq_nonneg _) (by positivity)
      calc |2 * inner ℝ p.2 w - p.1 * ‖w‖ ^ 2|
          ≤ |2 * inner ℝ p.2 w| + |p.1 * ‖w‖ ^ 2| := abs_sub _ _
        _ = 2 * |inner ℝ p.2 w| + |p.1 * ‖w‖ ^ 2| := by rw [abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * ((‖θ₀‖ + 1) * Rχ) + (|δ₀| + 1) * Rχ^2 := by linarith
        _ = 2 * (‖θ₀‖ + 1) * Rχ + (|δ₀| + 1) * Rχ^2 := by ring
    have hmax_le: max 0 (2 * inner ℝ p.2 w - p.1 * ‖w‖ ^ 2) ≤ 2 * (‖θ₀‖ + 1) * Rχ + (|δ₀| + 1) * Rχ^2 + 1 :=
      max_le (by positivity) (by linarith [(abs_le.mp hinner).2])
    have hv_le: ‖-(p.2 - p.1 • w)‖ ≤ S := by
      rw [norm_neg]
      calc ‖p.2 - p.1 • w‖ ≤ ‖p.2‖ + ‖p.1 • w‖ := norm_sub_le _ _
        _ = ‖p.2‖ + |p.1| * ‖w‖ := by rw [norm_smul, norm_eq_abs]
        _ ≤ (‖θ₀‖ + 1) + (|δ₀| + 1) * Rχ := add_le_add hp2 (mul_le_mul hp1 hw.le (norm_nonneg w) (by positivity))
        _ ≤ S := by dsimp [S]; linarith
    have hml := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ j χ w) (fun _: Fin j => -(p.2 - p.1 • w))
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hml
    have hml': |iteratedFDeriv ℝ j χ w (fun _: Fin j => -(p.2 - p.1 • w))| ≤ Mj * S ^ j := by
      rw [← norm_eq_abs]
      exact hml.trans (mul_le_mul (hMj w) (pow_le_pow_left₀ (norm_nonneg _) hv_le j) (by positivity) hMj_nn)
    dsimp [F, B]
    rw [abs_mul, abs_of_nonneg (rpow_nonneg (le_max_left _ _) _)]
    exact mul_le_mul (rpow_le_rpow (le_max_left _ _) hmax_le (by linarith)) hml' (abs_nonneg _) (by positivity)
  · refine Eventually.of_forall fun w => ?_
    have hc1: Continuous (fun p: ℝ × Space n => (max 0 (2 * inner ℝ p.2 w - p.1 * ‖w‖ ^ 2)) ^ (β - 1)) :=
      (continuous_const.max ((continuous_const.mul (continuous_inner.comp (continuous_snd.prodMk continuous_const))).sub
        (continuous_fst.mul continuous_const))).rpow_const (fun _ => Or.inr (by linarith))
    have hc2: Continuous (fun p: ℝ × Space n => iteratedFDeriv ℝ j χ w (fun _: Fin j => -(p.2 - p.1 • w))) :=
      (iteratedFDeriv ℝ j χ w).cont.comp
        (continuous_pi fun _ => (continuous_snd.sub (continuous_fst.smul continuous_const)).neg)
    exact (hc1.mul hc2).continuousAt
private lemma h_136 {n: ℕ} (hn: 2 ≤ n) {ρ₁ δ₀ η ε: ℝ}
    (hδ₀_le: δ₀ ≤ min (1 / 2) (ρ₁ / 2))
    (hη_le: η ≤ min (1 / (2 * √(n: ℝ))) (min (ρ₁ / (4 * √(n: ℝ))) (1 / (4 * √(n: ℝ)))))
    (hη_pos: 0 < η) (hε: 0 < ε) (hε_le: ε ≤ δ₀) (x: Space n)
    (hx0: x ⟨0, by omega⟩ ∈ Icc (1: ℝ) 2)
    (hxi: ∀ i: Fin n, i.val ≠ 0 → x i ∈ Icc (-η) η) :
    let e₀: Space n := EuclideanSpace.single ⟨0, by omega⟩ (1: ℝ)
    1 ≤ ‖x‖ ∧ ‖x‖ ≤ 3 ∧ ‖‖x‖⁻¹ • x - e₀‖ < ρ₁ ∧ ‖‖x‖⁻¹ • x - e₀‖ ≤ 1 ∧
      |ε / ‖x‖| < ρ₁ ∧ ε / ‖x‖ ≤ 1 ∧ ε / ‖x‖ ≤ δ₀ := by
  intro e₀
  have he₀: ‖e₀‖ = 1 := by simp [e₀]
  set s: ℝ := ‖x‖
  have hs_ge1: 1 ≤ s := by
    have h1: 1 ≤ |x ⟨0, by omega⟩| := by rw [abs_of_pos (by linarith [hx0.1])]; exact hx0.1
    exact h1.trans (by simpa [norm_eq_abs] using PiLp.norm_apply_le x (⟨0, by omega⟩: Fin n))
  have hs_pos: 0 < s := by linarith
  have htrans_sq: ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩: Fin n), (x i)^2 ≤ (n: ℝ) * η^2 := by
    calc ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩: Fin n), (x i)^2
        ≤ ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩: Fin n), η^2 := Finset.sum_le_sum fun i hi => by
          have hi0: i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
          rw [← sq_abs (x i)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hxi i hi0)) 2
      _ ≤ ∑ _i: Fin n, η^2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => sq_nonneg _
      _ = (n: ℝ) * η^2 := by simp
  have hn_eta: √(n: ℝ) * η ≤ min (1 / 2) (min (ρ₁ / 4) (1 / 4)) := by
    have hsqn: 0 < √(n: ℝ) := sqrt_pos.mpr (by positivity)
    refine le_min ?_ (le_min ?_ ?_)
    · calc √(n: ℝ) * η ≤ √(n: ℝ) * (1 / (2 * √(n: ℝ))) := mul_le_mul_of_nonneg_left (hη_le.trans (min_le_left _ _)) hsqn.le
        _ = 1 / 2 := by field_simp [hsqn.ne']
    · calc √(n: ℝ) * η ≤ √(n: ℝ) * (ρ₁ / (4 * √(n: ℝ))) :=
            mul_le_mul_of_nonneg_left (hη_le.trans ((min_le_right _ _).trans (min_le_left _ _))) hsqn.le
        _ = ρ₁ / 4 := by field_simp [hsqn.ne']
    · calc √(n: ℝ) * η ≤ √(n: ℝ) * (1 / (4 * √(n: ℝ))) :=
            mul_le_mul_of_nonneg_left (hη_le.trans ((min_le_right _ _).trans (min_le_right _ _))) hsqn.le
        _ = 1 / 4 := by field_simp [hsqn.ne']
  have hs_le3: s ≤ 3 := by
    have hsq: s^2 ≤ 9 := by
      dsimp [s]
      rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩: Fin n))]
      simp only [norm_eq_abs, sq_abs]
      have h1: (x ⟨0, by omega⟩)^2 ≤ 4 := by nlinarith [hx0.1, hx0.2]
      have h2: (n: ℝ) * η^2 ≤ (1 / 2: ℝ)^2 := by
        have := hn_eta.trans (min_le_left _ _)
        have hsq': (√(n: ℝ) * η)^2 ≤ (1 / 2: ℝ)^2 := pow_le_pow_left₀ (by positivity) this 2
        rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq'
      linarith
    nlinarith [norm_nonneg x]
  set θ: Space n := s⁻¹ • x
  set δ: ℝ := ε / s
  have hδ_pos: 0 < δ := div_pos hε hs_pos
  have hδ_le: δ ≤ δ₀ := (div_le_self hε.le hs_ge1).trans hε_le
  have hθ_dist: ‖θ - e₀‖ ≤ 2 * (√(n: ℝ) * η) := by
    have hs_ge_x0: 0 ≤ s - x ⟨0, by omega⟩ := by
      have h1: x ⟨0, by omega⟩ ≤ |x ⟨0, by omega⟩| := le_abs_self _
      have h2: |x ⟨0, by omega⟩| ≤ s := by simpa [norm_eq_abs] using PiLp.norm_apply_le x (⟨0, by omega⟩: Fin n)
      linarith
    have hdiff: s - x ⟨0, by omega⟩ ≤ (n: ℝ) * η^2 / 2 := by
      have hsq_diff: s^2 - (x ⟨0, by omega⟩)^2 ≤ (n: ℝ) * η^2 := by
        dsimp [s]
        rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩: Fin n))]
        simp only [norm_eq_abs, sq_abs, add_sub_cancel_left]
        exact htrans_sq
      have hsum_ge: 2 ≤ s + x ⟨0, by omega⟩ := by linarith [hx0.1]
      nlinarith [hs_ge_x0]
    have hθ_unit: ‖θ‖ = 1 := by
      dsimp [θ]; rw [norm_smul, norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos), inv_mul_cancel₀ hs_pos.ne']
    have hin: inner ℝ θ e₀ = x ⟨0, by omega⟩ / s := by
      dsimp [θ]
      rw [inner_smul_left, PiLp.inner_apply, Finset.sum_eq_single (⟨0, by omega⟩: Fin n)]
      · simp [e₀, div_eq_inv_mul]
      · intro j _ hj; simp [e₀, hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hsq_θ: ‖θ - e₀‖ ^ 2 ≤ (2 * (√(n: ℝ) * η))^2 := by
      rw [norm_sub_sq_real, hθ_unit, he₀, hin]
      have h1: 2 - 2 * (x ⟨0, by omega⟩ / s) = 2 * (s - x ⟨0, by omega⟩) / s := by
        field_simp [hs_pos.ne']
      have h2: 2 * (s - x ⟨0, by omega⟩) / s ≤ (n: ℝ) * η^2 := by
        have h3: 2 * (s - x ⟨0, by omega⟩) ≤ (n: ℝ) * η^2 := by linarith
        exact (div_le_self (by linarith [hs_ge_x0]) hs_ge1).trans h3
      have h4: (2 * (√(n: ℝ) * η))^2 = 4 * ((n: ℝ) * η^2) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
      nlinarith [show 0 ≤ (n: ℝ) * η^2 by positivity]
    have hsq := sqrt_le_sqrt hsq_θ
    rwa [sqrt_sq (norm_nonneg _), sqrt_sq (by positivity)] at hsq
  have hθ_lt_ρ₁: ‖θ - e₀‖ < ρ₁ := by
    have h1 := hn_eta.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hρ₁: 0 < ρ₁ := by
      have: 0 < √(n: ℝ) * η := mul_pos (sqrt_pos.mpr (by positivity)) hη_pos
      linarith
    linarith
  have hθ_le1: ‖θ - e₀‖ ≤ 1 := by
    have h1 := hn_eta.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hδ_lt_ρ₁: |δ| < ρ₁ := by
    rw [abs_of_pos hδ_pos]
    have h1 := hδ_le.trans (hδ₀_le.trans (min_le_right _ _))
    linarith
  have hδ_le1: δ ≤ 1 := hδ_le.trans ((hδ₀_le.trans (min_le_left _ _)).trans (by norm_num))
  exact ⟨hs_ge1, hs_le3, hθ_lt_ρ₁, hθ_le1, hδ_lt_ρ₁, hδ_le1, hδ_le⟩
lemma h_137 (n: ℕ) (hn: 2 ≤ n) (α: ℝ) (hpole: ∀ j: ℕ, α + (n: ℝ) / 2 ≠ -(j: ℝ)) :
    ∃ (χ: Space n → ℝ) (hχ_diff: ContDiff ℝ (⊤ : ℕ∞) χ) (Rχ: ℝ) (hRχ: 0 < Rχ)
      (hχ_supp: ∀ w: Space n, Rχ ≤ ‖w‖ → χ w = 0)
      (_hχ_bd: ∀ w: Space n, |χ w| ≤ 1)
      (σ δ₀ η c₀: ℝ), |σ| = 1 ∧ 0 < δ₀ ∧ 0 < η ∧ 0 < c₀ ∧
        ∀ (ε: ℝ) (hε: 0 < ε), ε ≤ δ₀ →
          ∀ x: Space n, x ⟨0, by omega⟩ ∈ Icc (1: ℝ) 2 →
            (∀ i: Fin n, i.val ≠ 0 → x i ∈ Icc (-η) η) →
            c₀ * ε ^ (α + (n: ℝ) - 1) ≤
              σ * (h_50 α ‖x‖ (h_125 χ hχ_diff Rχ hRχ hχ_supp ε hε) x).re := by
  let k: ℕ := Nat.ceil (max (0: ℝ) (2 - α))
  let β: ℝ := α + (k: ℝ)
  have hβ2: 2 ≤ β := by
    have hk: max (0: ℝ) (2 - α) ≤ (k: ℝ) := Nat.le_ceil _
    dsimp [β]; linarith [le_max_right (0: ℝ) (2 - α)]
  have hβ0: 0 < β := by linarith
  have hα_ne: ∀ j < k, α + (j: ℝ) + (n: ℝ) / 2 ≠ 0 := by
    intro j _ h0
    exact hpole j (by linarith)
  obtain ⟨c, hc_top, hc_eq⟩ := h_111 k (α + (n: ℝ) / 2) fun j hj h0 =>
    hα_ne j hj (by linarith)
  obtain ⟨u₀, hu₀⟩ := h_134 (n := n) (by omega) hβ2 k
  let e₀: Space n := EuclideanSpace.single ⟨0, by omega⟩ (1: ℝ)
  have he₀: ‖e₀‖ = 1 := by simp [e₀]
  let χ: Space n → ℝ := fun w => h_117 (w - u₀ • e₀)
  have hχ_diff: ContDiff ℝ (⊤ : ℕ∞) χ := h_118.comp (contDiff_id.sub contDiff_const)
  let Rχ: ℝ := |u₀| + 2
  have hRχ: 0 < Rχ := by dsimp [Rχ]; positivity
  have hχ_supp: ∀ w: Space n, Rχ ≤ ‖w‖ → χ w = 0 := fun w hw => by
    apply h_122
    have h1 := norm_sub_norm_le w (u₀ • e₀)
    have h2: ‖u₀ • e₀‖ = |u₀| := by rw [norm_smul, norm_eq_abs, he₀, mul_one]
    dsimp [Rχ] at hw; linarith
  have hχ_bd: ∀ w: Space n, |χ w| ≤ 1 := fun w => by
    rw [abs_of_nonneg (h_119 _)]; exact h_120 _
  have hK0_eq: h_130 β χ Rχ k 0 e₀ = 2 ^ (β - 1) * iteratedDeriv k (h_132 (n := n) (by omega) β) u₀ := by
    rw [(h_133 (n := n) (by omega) hβ2 k).1 u₀]
    unfold h_130
    have hfull: ∫ w in Metric.ball (0: Space n) Rχ,
          (max 0 (2 * inner ℝ e₀ w - 0 * ‖w‖ ^ 2)) ^ (β - 1) *
            iteratedFDeriv ℝ k χ w (fun _: Fin k => -(e₀ - (0: ℝ) • w)) =
        ∫ w: Space n,
          (max 0 (2 * w ⟨0, by omega⟩)) ^ (β - 1) *
            iteratedFDeriv ℝ k χ w (fun _: Fin k => -e₀) := by
      rw [← integral_indicator Metric.isOpen_ball.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      have hin: inner ℝ e₀ w = w ⟨0, by omega⟩ := by
        rw [PiLp.inner_apply, Finset.sum_eq_single (⟨0, by omega⟩: Fin n)]
        · simp [e₀]
        · intro j _ hj; simp [e₀, hj]
        · intro h; exact (h (Finset.mem_univ _)).elim
      by_cases hw: w ∈ Metric.ball (0: Space n) Rχ
      · rw [Set.indicator_of_mem hw, hin]; simp
      · rw [Set.indicator_of_notMem hw]
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hw
        have hgt: 1 < ‖w - u₀ • e₀‖ := by
          have := norm_sub_norm_le w (u₀ • e₀)
          have h2: ‖u₀ • e₀‖ = |u₀| := by rw [norm_smul, norm_eq_abs, he₀, mul_one]
          dsimp [Rχ] at hw; linarith
        have hev: χ =ᶠ[𝓝 w] 0 := by
          filter_upwards [(isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hgt] with y hy
          exact h_122 hy.le
        dsimp only
        rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev k).eq_of_nhds]; simp
    rw [hfull]
    rw [← integral_add_right_eq_self _ (u₀ • e₀), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    have hcoord: (v + u₀ • e₀) ⟨0, by omega⟩ = v ⟨0, by omega⟩ + u₀ := by
      simp [e₀, PiLp.add_apply]
    have hmax: (max 0 (2 * (v ⟨0, by omega⟩ + u₀))) ^ (β - 1) =
        2 ^ (β - 1) * (max 0 (v ⟨0, by omega⟩ + u₀)) ^ (β - 1) := by
      rw [show max 0 (2 * (v ⟨0, by omega⟩ + u₀)) = 2 * max 0 (v ⟨0, by omega⟩ + u₀) by
          rw [mul_max_of_nonneg _ _ (by norm_num: (0: ℝ) ≤ 2), mul_zero],
        Real.mul_rpow (by norm_num) (le_max_left _ _)]
    have hifd: iteratedFDeriv ℝ k χ (v + u₀ • e₀) = iteratedFDeriv ℝ k (h_117 (n := n)) v := by
      have hcomp: χ = fun y => h_117 (y + (-(u₀ • e₀))) := by
        ext y; simp [χ, sub_eq_add_neg]
      rw [hcomp, iteratedFDeriv_comp_add_right]
      simp
    dsimp only
    rw [hcoord, hmax, hifd]; ring
  let cβ: ℝ := Gamma (β + (n: ℝ) / 2) / (π ^ ((n: ℝ) / 2) * Gamma β)
  have hcβ_pos: 0 < cβ := div_pos (Gamma_pos_of_pos (by positivity))
    (mul_pos (rpow_pos_of_pos pi_pos _) (Gamma_pos_of_pos hβ0))
  let L0: ℝ := cβ * c ⟨k, Nat.lt_succ_self k⟩ * h_130 β χ Rχ k 0 e₀
  have hL0_ne: L0 ≠ 0 := by
    dsimp [L0]
    rw [hK0_eq]
    exact mul_ne_zero (mul_ne_zero hcβ_pos.ne' hc_top)
      (mul_ne_zero (rpow_pos_of_pos two_pos _).ne' hu₀)
  let σ: ℝ := if 0 < L0 then 1 else -1
  have hσ_abs: |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hσL0: σ * L0 = |L0| := by
    dsimp [σ]; split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · push Not at h; rw [neg_one_mul, abs_of_nonpos h]
  have hL0_pos: 0 < |L0| := abs_pos.mpr hL0_ne
  have hcont_k := (h_135 hβ2 χ hχ_diff Rχ hRχ hχ_supp k).continuousAt (x := ((0: ℝ), e₀))
  rw [Metric.continuousAt_iff] at hcont_k
  have heps_k: 0 < |L0| / (4 * (cβ * |c ⟨k, Nat.lt_succ_self k⟩|)) :=
    div_pos hL0_pos (mul_pos (by norm_num) (mul_pos hcβ_pos (abs_pos.mpr hc_top)))
  obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := hcont_k _ heps_k
  have hlower_bd: ∃ Mlow: ℝ, 0 ≤ Mlow ∧ ∀ (j: Fin (k + 1)), j.val < k →
      ∀ δ: ℝ, |δ| ≤ 1 → ∀ θ: Space n, ‖θ - e₀‖ ≤ 1 →
        cβ * |c j| * |h_130 β χ Rχ j.val δ θ| ≤ Mlow := by
    have hfin: ∀ j: Fin (k + 1), ∃ Mj: ℝ, 0 ≤ Mj ∧
        ∀ p ∈ Metric.closedBall ((0: ℝ), e₀) 1, cβ * |c j| * |h_130 β χ Rχ j.val p.1 p.2| ≤ Mj := by
      intro j
      have hcont := h_135 hβ2 χ hχ_diff Rχ hRχ hχ_supp j.val
      obtain ⟨M, hM⟩ := (isCompact_closedBall ((0: ℝ), e₀) 1).exists_bound_of_continuousOn hcont.continuousOn
      refine ⟨cβ * |c j| * max M 0, by positivity, fun p hp => ?_⟩
      have h1: |h_130 β χ Rχ j.val p.1 p.2| ≤ max M 0 :=
        le_trans (by simpa [norm_eq_abs] using hM p hp) (le_max_left _ _)
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    choose Mj hMj_nn hMj using hfin
    refine ⟨∑ j: Fin (k + 1), Mj j, Finset.sum_nonneg fun j _ => hMj_nn j, fun j _ δ hδ θ hθ => ?_⟩
    have hmem: (δ, θ) ∈ Metric.closedBall ((0: ℝ), e₀) 1 := by
      rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
      exact ⟨by simpa [Real.dist_eq] using hδ, by simpa [dist_eq_norm] using hθ⟩
    exact (hMj j (δ, θ) hmem).trans (Finset.single_le_sum (fun i _ => hMj_nn i) (Finset.mem_univ j))
  obtain ⟨Mlow, hMlow_nn, hMlow⟩ := hlower_bd
  let δ₀: ℝ := min (1 / 2) (min (ρ₁ / 2) (|L0| / (4 * ((k: ℝ) * Mlow + 1))))
  have hδ₀_pos: 0 < δ₀ := by dsimp [δ₀]; positivity
  let η: ℝ := min (1 / (2 * √(n: ℝ))) (min (ρ₁ / (4 * √(n: ℝ))) (1 / (4 * √(n: ℝ))))
  have hη_pos: 0 < η := by dsimp [η]; positivity
  let sMin: ℝ := min ((1: ℝ) ^ (-(α + (n: ℝ) - 1))) ((3: ℝ) ^ (-(α + (n: ℝ) - 1)))
  have hsMin_pos: 0 < sMin := lt_min (rpow_pos_of_pos zero_lt_one _) (rpow_pos_of_pos (by norm_num) _)
  let c₀: ℝ := (|L0| / 2) * sMin
  have hc₀_pos: 0 < c₀ := mul_pos (by linarith) hsMin_pos
  refine ⟨χ, hχ_diff, Rχ, hRχ, hχ_supp, hχ_bd, σ, δ₀, η, c₀, hσ_abs, hδ₀_pos, hη_pos, hc₀_pos, ?_⟩
  intro ε hε hε_le x hx0 hxi
  have hδ₀_min: δ₀ ≤ min (1 / 2) (ρ₁ / 2) := le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨hs_ge1, hs_le3, hθ_lt_ρ₁, hθ_le1, hδ_lt_ρ₁, hδ_le1, hδ_le⟩ :=
    h_136 hn hδ₀_min le_rfl hη_pos hε hε_le x hx0 hxi
  set s: ℝ := ‖x‖
  have hs_pos: 0 < s := by linarith only [hs_ge1]
  have hx_ne: x ≠ 0 := norm_pos_iff.mp hs_pos
  set θ: Space n := s⁻¹ • x
  set δ: ℝ := ε / s
  have hδ_pos: 0 < δ := div_pos hε hs_pos
  let g := h_125 χ hχ_diff Rχ hRχ hχ_supp ε hε
  have hiter_eq := congrFun (h_110 k α hα_ne g x) s
  have hcd: ContDiffOn ℝ k (fun τ: ℝ => h_50 β τ g x) (Ioi 0) :=
    ((h_129 hn hβ2 χ hχ_diff Rχ hRχ hχ_supp ε hε x).2.2).of_le
      (WithTop.coe_le_coe.mpr le_top)
  rw [hc_eq _ hcd s hs_pos] at hiter_eq
  have hsum_eq: h_50 α s g x =
      ((∑ j: Fin (k + 1), cβ * c j * δ ^ (β - 1 + (n: ℝ) - (j.val: ℝ)) *
          h_130 β χ Rχ j.val δ θ: ℝ): ℂ) := by
    rw [hiter_eq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hk := h_131 hn hβ2 χ hχ_diff Rχ hRχ hχ_supp ε hε x hx_ne j.val
    calc ((c j * s ^ j.val: ℝ): ℂ) * iteratedDeriv j.val (fun τ: ℝ => h_50 β τ g x) s
        = (c j: ℂ) * (((s ^ j.val: ℝ): ℂ) * iteratedDeriv j.val (fun τ: ℝ => h_50 β τ g x) s) := by
          push_cast; ring
      _ = (c j: ℂ) * ((cβ * δ ^ (β - 1 + (n: ℝ) - (j.val: ℝ)) * h_130 β χ Rχ j.val δ θ: ℝ): ℂ) := by
          rw [hk]
      _ = ((cβ * c j * δ ^ (β - 1 + (n: ℝ) - (j.val: ℝ)) * h_130 β χ Rχ j.val δ θ: ℝ): ℂ) := by
          push_cast; ring
  rw [hsum_eq, Complex.ofReal_re]
  rw [Fin.sum_univ_castSucc]
  have htop_exp: β - 1 + (n: ℝ) - (k: ℝ) = α + (n: ℝ) - 1 := by dsimp [β]; ring
  simp only [Fin.val_last, htop_exp]
  have htop_close: |cβ * c ⟨k, Nat.lt_succ_self k⟩ * h_130 β χ Rχ k δ θ - L0| ≤ |L0| / 4 := by
    have hdist: dist (δ, θ) ((0: ℝ), e₀) < ρ₁ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Real.dist_eq] using hδ_lt_ρ₁, by simpa [dist_eq_norm] using hθ_lt_ρ₁⟩
    have hk_cl := hρ₁ hdist
    rw [Real.dist_eq] at hk_cl
    dsimp [L0]
    rw [show cβ * c ⟨k, Nat.lt_succ_self k⟩ * h_130 β χ Rχ k δ θ -
          cβ * c ⟨k, Nat.lt_succ_self k⟩ * h_130 β χ Rχ k 0 e₀ =
        (cβ * c ⟨k, Nat.lt_succ_self k⟩) * (h_130 β χ Rχ k δ θ - h_130 β χ Rχ k 0 e₀) by ring,
      abs_mul, abs_mul, abs_of_pos hcβ_pos]
    have hden_pos: 0 < cβ * |c ⟨k, Nat.lt_succ_self k⟩| := mul_pos hcβ_pos (abs_pos.mpr hc_top)
    calc cβ * |c ⟨k, Nat.lt_succ_self k⟩| * |h_130 β χ Rχ k δ θ - h_130 β χ Rχ k 0 e₀|
        ≤ cβ * |c ⟨k, Nat.lt_succ_self k⟩| * (|L0| / (4 * (cβ * |c ⟨k, Nat.lt_succ_self k⟩|))) :=
          mul_le_mul_of_nonneg_left hk_cl.le hden_pos.le
      _ = |L0| / 4 := by field_simp [hden_pos.ne']
  have hlow_sum: |∑ j: Fin k, cβ * c j.castSucc * δ ^ (β - 1 + (n: ℝ) - (j.val: ℝ)) *
      h_130 β χ Rχ j.val δ θ| ≤ (|L0| / 4) * δ ^ (α + (n: ℝ) - 1) := by
    calc |∑ j: Fin k, cβ * c j.castSucc * δ ^ (β - 1 + (n: ℝ) - (j.val: ℝ)) *
            h_130 β χ Rχ j.val δ θ|
        ≤ ∑ j: Fin k, |cβ * c j.castSucc * δ ^ (β - 1 + (n: ℝ) - (j.val: ℝ)) *
            h_130 β χ Rχ j.val δ θ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j: Fin k, Mlow * δ * δ ^ (α + (n: ℝ) - 1) := Finset.sum_le_sum fun j _ => by
            have hj_lt: j.castSucc.val < k := j.isLt
            have hpow_le: δ ^ (β - 1 + (n: ℝ) - (j.val: ℝ)) ≤ δ * δ ^ (α + (n: ℝ) - 1) := by
              have h1: β - 1 + (n: ℝ) - (j.val: ℝ) = (α + (n: ℝ) - 1) + ((k: ℝ) - (j.val: ℝ)) := by
                dsimp [β]; ring
              have hkj: (1: ℝ) ≤ (k: ℝ) - (j.val: ℝ) := by
                have hlt: j.val + 1 ≤ k := j.isLt
                have hlt': (j.val: ℝ) + 1 ≤ (k: ℝ) := by exact_mod_cast hlt
                linarith only [hlt']
              rw [h1, rpow_add hδ_pos, mul_comm δ]
              refine mul_le_mul_of_nonneg_left ?_ (rpow_pos_of_pos hδ_pos _).le
              calc δ ^ ((k: ℝ) - (j.val: ℝ)) ≤ δ ^ (1: ℝ) :=
                    rpow_le_rpow_of_exponent_ge hδ_pos hδ_le1 hkj
                _ = δ := rpow_one δ
            rw [show cβ * c j.castSucc * δ ^ (β - 1 + (n: ℝ) - (j.val: ℝ)) * h_130 β χ Rχ j.val δ θ =
                (cβ * c j.castSucc * h_130 β χ Rχ j.val δ θ) * δ ^ (β - 1 + (n: ℝ) - (j.val: ℝ)) by ring,
              abs_mul, abs_mul, abs_mul, abs_of_pos hcβ_pos, abs_of_pos (rpow_pos_of_pos hδ_pos _)]
            have hmb := hMlow j.castSucc hj_lt δ (by rw [abs_of_pos hδ_pos]; exact hδ_le1) θ hθ_le1
            calc cβ * |c j.castSucc| * |h_130 β χ Rχ j.val δ θ| * δ ^ (β - 1 + (n: ℝ) - (j.val: ℝ))
                ≤ Mlow * (δ * δ ^ (α + (n: ℝ) - 1)) :=
                  mul_le_mul hmb hpow_le (rpow_pos_of_pos hδ_pos _).le hMlow_nn
              _ = Mlow * δ * δ ^ (α + (n: ℝ) - 1) := by ring
      _ = ((k: ℝ) * Mlow * δ) * δ ^ (α + (n: ℝ) - 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (|L0| / 4) * δ ^ (α + (n: ℝ) - 1) := by
            refine mul_le_mul_of_nonneg_right ?_ (rpow_pos_of_pos hδ_pos _).le
            have hδ_m := hδ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
            have hden_pos: 0 < (k: ℝ) * Mlow + 1 := by positivity
            calc (k: ℝ) * Mlow * δ
                ≤ ((k: ℝ) * Mlow + 1) * (|L0| / (4 * ((k: ℝ) * Mlow + 1))) :=
                  mul_le_mul (by linarith only []) hδ_m hδ_pos.le hden_pos.le
              _ = |L0| / 4 := by
                  rw [← mul_div_assoc, mul_comm ((k: ℝ) * Mlow + 1) |L0|, mul_div_mul_right |L0| 4 hden_pos.ne']
  have htop_signed: (3 * |L0| / 4) * δ ^ (α + (n: ℝ) - 1) ≤
      σ * (cβ * c ⟨k, Nat.lt_succ_self k⟩ * δ ^ (α + (n: ℝ) - 1) * h_130 β χ Rχ k δ θ) := by
    have hdiff: abs (σ * (cβ * c ⟨k, Nat.lt_succ_self k⟩ * h_130 β χ Rχ k δ θ) - |L0|) ≤ |L0| / 4 := by
      rw [← hσL0, ← mul_sub, abs_mul, hσ_abs, one_mul, hσL0]; exact htop_close
    have h1: 3 * |L0| / 4 ≤ σ * (cβ * c ⟨k, Nat.lt_succ_self k⟩ * h_130 β χ Rχ k δ θ) := by
      linarith only [(abs_le.mp hdiff).1]
    have h2 := mul_le_mul_of_nonneg_right h1 (rpow_pos_of_pos hδ_pos (α + (n: ℝ) - 1)).le
    calc (3 * |L0| / 4) * δ ^ (α + (n: ℝ) - 1)
        ≤ σ * (cβ * c ⟨k, Nat.lt_succ_self k⟩ * h_130 β χ Rχ k δ θ) * δ ^ (α + (n: ℝ) - 1) := h2
      _ = σ * (cβ * c ⟨k, Nat.lt_succ_self k⟩ * δ ^ (α + (n: ℝ) - 1) * h_130 β χ Rχ k δ θ) := by ring
  have hlow_signed: -((|L0| / 4) * δ ^ (α + (n: ℝ) - 1)) ≤
      σ * ∑ j: Fin k, cβ * c j.castSucc * δ ^ (β - 1 + (n: ℝ) - (j.val: ℝ)) *
        h_130 β χ Rχ j.val δ θ := by
    have h1: |σ * ∑ j: Fin k, cβ * c j.castSucc * δ ^ (β - 1 + (n: ℝ) - (j.val: ℝ)) *
        h_130 β χ Rχ j.val δ θ| ≤ (|L0| / 4) * δ ^ (α + (n: ℝ) - 1) := by
      rw [abs_mul, hσ_abs, one_mul]; exact hlow_sum
    exact (abs_le.mp h1).1
  have hδ_lb: sMin * ε ^ (α + (n: ℝ) - 1) ≤ δ ^ (α + (n: ℝ) - 1) := by
    dsimp [δ]
    rw [Real.div_rpow hε.le hs_pos.le, div_eq_mul_inv, ← rpow_neg hs_pos.le, mul_comm (ε ^ _)]
    refine mul_le_mul_of_nonneg_right ?_ (rpow_pos_of_pos hε _).le
    by_cases hexp: 0 ≤ -(α + (n: ℝ) - 1)
    · exact (min_le_left _ _).trans (rpow_le_rpow zero_le_one hs_ge1 hexp)
    · exact (min_le_right _ _).trans (rpow_le_rpow_of_nonpos hs_pos hs_le3 (le_of_not_ge hexp))
  have hcomb: (|L0| / 2) * δ ^ (α + (n: ℝ) - 1) ≤
      σ * ((∑ j: Fin k, cβ * c j.castSucc * δ ^ (β - 1 + (n: ℝ) - (j.val: ℝ)) *
            h_130 β χ Rχ j.val δ θ) +
          cβ * c ⟨k, Nat.lt_succ_self k⟩ * δ ^ (α + (n: ℝ) - 1) * h_130 β χ Rχ k δ θ) := by
    rw [mul_add]; linarith only [htop_signed, hlow_signed]
  calc c₀ * ε ^ (α + (n: ℝ) - 1) = (|L0| / 2) * (sMin * ε ^ (α + (n: ℝ) - 1)) := by dsimp [c₀]; ring
    _ ≤ (|L0| / 2) * δ ^ (α + (n: ℝ) - 1) := mul_le_mul_of_nonneg_left hδ_lb (by linarith only [hL0_pos])
    _ ≤ _ := hcomb
lemma h_138 (n: ℕ) (hn: 2 ≤ n) (α p: ℝ) (hp: 1 ≤ p)
    (hpole: ∀ j: ℕ, α + (n: ℝ) / 2 ≠ -(j: ℝ)) (hB: h_52 n α p) :
    1 - (n: ℝ) + (n: ℝ) / p ≤ α := by
  by_contra hlt
  push Not at hlt
  have hp0: 0 < p := by linarith
  have hgap: 0 < (n: ℝ) - p * (α + (n: ℝ) - 1) := by
    have h1: α + (n: ℝ) - 1 < (n: ℝ) / p := by linarith
    rw [lt_div_iff₀ hp0] at h1
    linarith
  obtain ⟨C_sb, hSB⟩ := hB
  obtain ⟨χ, hχ_diff, Rχ, hRχ, hχ_supp, hχ_bd, σ, δ₀, η, c₀, hσ_abs, hδ₀, hη, hc₀, hEval⟩ :=
    h_137 n hn α hpole
  let Ω: Set (Space n) := {x | x ⟨0, by omega⟩ ∈ Icc (1: ℝ) 2 ∧ ∀ i: Fin n, i.val ≠ 0 → x i ∈ Icc (-η) η}
  have hΩ_meas: MeasurableSet Ω := by
    have h0: MeasurableSet {x: Space n | x ⟨0, by omega⟩ ∈ Icc (1: ℝ) 2} :=
      measurableSet_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (⟨0, by omega⟩: Fin n)).continuous.measurable
    have hi: MeasurableSet {x: Space n | ∀ i: Fin n, i.val ≠ 0 → x i ∈ Icc (-η) η} := by
      rw [show {x: Space n | ∀ i: Fin n, i.val ≠ 0 → x i ∈ Icc (-η) η} =
          ⋂ i: Fin n, if i.val = 0 then univ else {x: Space n | x i ∈ Icc (-η) η} by
        ext x; simp only [Set.mem_ofPred_eq, mem_iInter]; constructor
        · intro h i
          split_ifs with hi0
          · trivial
          · exact h i hi0
        · intro h i hi0; have := h i; rwa [if_neg hi0] at this]
      exact MeasurableSet.iInter fun i => by
        split_ifs
        · exact MeasurableSet.univ
        · exact measurableSet_Icc.preimage (EuclideanSpace.proj i).continuous.measurable
    exact h0.inter hi
  have hΩ_vol: volume Ω = ofReal ((2 * η) ^ (n - 1)) := by
    obtain ⟨m, rfl⟩: ∃ m: ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    have hΩ_eq: Ω = {x: Space (m + 1) | ∀ i: Fin (m + 1),
        x i ∈ Icc (if i.val = 0 then (1: ℝ) else -η) (if i.val = 0 then (2: ℝ) else η)} := by
      ext x; simp only [Ω, Set.mem_ofPred_eq]; constructor
      · intro h i; by_cases hi: i.val = 0
        · simp only [if_pos hi]
          have hi': i = ⟨0, by omega⟩ := Fin.ext hi
          rw [hi']; exact h.1
        · simp only [if_neg hi]; exact h.2 i hi
      · intro h; refine ⟨?_, fun i hi => ?_⟩
        · simpa using h ⟨0, by omega⟩
        · simpa [hi] using h i
    have hΩ_le: ∀ i: Fin (m + 1),
        (if i.val = 0 then (1: ℝ) else -η) ≤ (if i.val = 0 then (2: ℝ) else η) := fun i => by
      by_cases hi: i.val = 0
      · simp [hi]
      · simp [hi]; linarith
    rw [hΩ_eq, h_60 _ _ hΩ_le, Fin.prod_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    congr 1; ring
  have hε_ineq: ∀ ε: ℝ, 0 < ε → ε ≤ δ₀ →
      (c₀ * ε ^ (α + (n: ℝ) - 1)) ^ p * (2 * η) ^ (n - 1) ≤ (C_sb: ℝ) * ((2 * Rχ) ^ n * ε ^ n) := by
    intro ε hε hε_le
    let g := h_125 χ hχ_diff Rχ hRχ hχ_supp ε hε
    have hLHS: ofReal ((c₀ * ε ^ (α + (n: ℝ) - 1)) ^ p * (2 * η) ^ (n - 1)) ≤
        ∫⁻ x, (h_51 α g x) ^ p := by
      have hpt: ∀ x ∈ Ω, ofReal ((c₀ * ε ^ (α + (n: ℝ) - 1)) ^ p) ≤ (h_51 α g x) ^ p := by
        intro x hx
        have hs_pos: 0 < ‖x‖ := by
          have h1: 1 ≤ |x ⟨0, by omega⟩| := by rw [abs_of_pos (by linarith [hx.1.1])]; exact hx.1.1
          have h2: |x ⟨0, by omega⟩| ≤ ‖x‖ := by simpa [norm_eq_abs] using PiLp.norm_apply_le x (⟨0, by omega⟩: Fin n)
          linarith
        have hle_sup: ofReal ‖h_50 α ‖x‖ g x‖ ≤ h_51 α g x :=
          le_iSup (fun t: {t: ℝ // 0 < t} => ofReal ‖h_50 α t.val g x‖) ⟨‖x‖, hs_pos⟩
        have hnorm_ge: c₀ * ε ^ (α + (n: ℝ) - 1) ≤ ‖h_50 α ‖x‖ g x‖ := by
          have hev := hEval ε hε hε_le x hx.1 hx.2
          have hre: σ * (h_50 α ‖x‖ g x).re ≤ ‖h_50 α ‖x‖ g x‖ := by
            calc σ * (h_50 α ‖x‖ g x).re ≤ |σ * (h_50 α ‖x‖ g x).re| := le_abs_self _
              _ = |(h_50 α ‖x‖ g x).re| := by rw [abs_mul, hσ_abs, one_mul]
              _ ≤ ‖h_50 α ‖x‖ g x‖ := Complex.abs_re_le_norm _
          exact hev.trans hre
        rw [← ofReal_rpow_of_nonneg (by positivity) hp0.le]
        exact ENNReal.rpow_le_rpow ((ofReal_le_ofReal hnorm_ge).trans hle_sup) hp0.le
      calc ofReal ((c₀ * ε ^ (α + (n: ℝ) - 1)) ^ p * (2 * η) ^ (n - 1))
          = ofReal ((c₀ * ε ^ (α + (n: ℝ) - 1)) ^ p) * volume Ω := by
            rw [hΩ_vol, ofReal_mul (by positivity)]
        _ = ∫⁻ _x in Ω, ofReal ((c₀ * ε ^ (α + (n: ℝ) - 1)) ^ p) := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in Ω, (h_51 α g x) ^ p := setLIntegral_mono' hΩ_meas hpt
        _ ≤ ∫⁻ x, (h_51 α g x) ^ p := setLIntegral_le_lintegral Ω _
    let Q: Set (Space n) := {y | ∀ i: Fin n, y i ∈ Icc (-(ε * Rχ)) (ε * Rχ)}
    have hQ_meas: MeasurableSet Q := h_59 _ _
    have hQ_vol: volume Q = ofReal ((2 * Rχ) ^ n * ε ^ n) := by
      rw [h_60 _ _ (fun _ => by linarith [mul_pos hε hRχ])]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1; rw [show ε * Rχ - -(ε * Rχ) = (2 * Rχ) * ε by ring, mul_pow]
    have hRHS: ∫⁻ y, (ofReal ‖g y‖) ^ p ≤ ofReal ((2 * Rχ) ^ n * ε ^ n) := by
      calc ∫⁻ y, (ofReal ‖g y‖) ^ p
          ≤ ∫⁻ y, Q.indicator 1 y := by
            refine lintegral_mono fun y => ?_
            by_cases hy: y ∈ Q
            · rw [Set.indicator_of_mem hy]
              have h1: ‖g y‖ ≤ 1 := by
                dsimp [g]; rw [h_126, Complex.norm_real, norm_eq_abs]; exact hχ_bd _
              calc (ofReal ‖g y‖) ^ p ≤ (ofReal 1) ^ p :=
                    ENNReal.rpow_le_rpow (ofReal_le_ofReal h1) hp0.le
                _ = 1 := by simp
            · rw [Set.indicator_of_notMem hy]
              have hgt: ε * Rχ < ‖y‖ := by
                simp only [Q, Set.mem_ofPred_eq, not_forall] at hy
                obtain ⟨i, hi⟩ := hy
                have h1: ε * Rχ < |y i| := by
                  rw [mem_Icc, not_and_or, not_le, not_le] at hi
                  rcases hi with h | h
                  · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
                  · exact lt_of_lt_of_le h (le_abs_self _)
                exact h1.trans_le (by simpa [norm_eq_abs] using PiLp.norm_apply_le y i)
              have h0: g y = 0 := by
                dsimp [g]; rw [h_126, Complex.ofReal_eq_zero]
                refine hχ_supp (ε⁻¹ • y) ?_
                rw [norm_smul, norm_eq_abs, abs_of_pos (inv_pos.mpr hε), inv_mul_eq_div, le_div_iff₀ hε]
                linarith
              simp [h0, ENNReal.zero_rpow_of_pos hp0]
        _ = volume Q := lintegral_indicator_one hQ_meas
        _ = ofReal ((2 * Rχ) ^ n * ε ^ n) := hQ_vol
    have hcomb: ofReal ((c₀ * ε ^ (α + (n: ℝ) - 1)) ^ p * (2 * η) ^ (n - 1)) ≤
        ofReal ((C_sb: ℝ) * ((2 * Rχ) ^ n * ε ^ n)) := by
      calc _ ≤ ∫⁻ x, (h_51 α g x) ^ p := hLHS
        _ ≤ (C_sb: ℝ≥0∞) * ∫⁻ y, (ofReal ‖g y‖) ^ p := hSB g
        _ ≤ (C_sb: ℝ≥0∞) * ofReal ((2 * Rχ) ^ n * ε ^ n) := mul_le_mul_of_nonneg_left hRHS zero_le
        _ = ofReal ((C_sb: ℝ) * ((2 * Rχ) ^ n * ε ^ n)) := by
            rw [ofReal_coe_nnreal.symm, ← ofReal_mul (NNReal.coe_nonneg C_sb)]
    exact (ofReal_le_ofReal_iff (by positivity)).mp hcomb
  let Kfin: ℝ := (C_sb: ℝ) * (2 * Rχ) ^ n / (c₀ ^ p * (2 * η) ^ (n - 1))
  let ε: ℝ := min δ₀ ((max Kfin 1 + 1) ^ (-(1 / ((n: ℝ) - p * (α + (n: ℝ) - 1)))))
  have hε_pos: 0 < ε := lt_min hδ₀ (rpow_pos_of_pos (by positivity) _)
  have hineq := hε_ineq ε hε_pos (min_le_left _ _)
  rw [Real.mul_rpow hc₀.le (rpow_pos_of_pos hε_pos _).le, ← rpow_mul hε_pos.le] at hineq
  have hle_Kfin: ε ^ (-((n: ℝ) - p * (α + (n: ℝ) - 1))) ≤ Kfin := by
    have hden: 0 < c₀ ^ p * (2 * η) ^ (n - 1) := by positivity
    have h1: ε ^ (p * (α + (n: ℝ) - 1)) ≤ Kfin * ε ^ n := by
      dsimp [Kfin]
      rw [div_mul_eq_mul_div, le_div_iff₀ hden]
      have: (α + (n: ℝ) - 1) * p = p * (α + (n: ℝ) - 1) := by ring
      rw [this] at hineq
      linarith
    rw [show -((n: ℝ) - p * (α + (n: ℝ) - 1)) = p * (α + (n: ℝ) - 1) - (n: ℝ) by ring,
      rpow_sub hε_pos, rpow_natCast, div_le_iff₀ (pow_pos hε_pos n)]
    exact h1
  have hgt_Kfin: Kfin < ε ^ (-((n: ℝ) - p * (α + (n: ℝ) - 1))) := by
    have hle_eps: ε ≤ (max Kfin 1 + 1) ^ (-(1 / ((n: ℝ) - p * (α + (n: ℝ) - 1)))) := min_le_right _ _
    have hpow := rpow_le_rpow_of_nonpos hε_pos hle_eps (by linarith: -((n: ℝ) - p * (α + (n: ℝ) - 1)) ≤ 0)
    rw [← rpow_mul (by positivity), neg_mul_neg, one_div_mul_cancel hgap.ne', rpow_one] at hpow
    linarith [le_max_left Kfin 1]
  linarith
private lemma h_139 {n: ℕ} {ι: Type*} (s: Finset ι)
    (f: ι → SchwartzMap (Space n) ℂ) (y: Space n) :
    (∑ i ∈ s, f i) y = ∑ i ∈ s, f i y := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    change (f a) y + (∑ i ∈ s, f i) y = _
    rw [ih]
theorem h_140 (n: ℕ) (hn: 2 ≤ n) (α p: ℝ) (hp1: 1 < p) (hp2: p < 2)
    (hpole: ∀ j: ℕ, α + (n: ℝ) / 2 ≠ -(j: ℝ)) (hB: h_52 n α p) :
    1 - (n: ℝ) + (n: ℝ) / p < α := by
  have hle := h_138 n hn α p hp1.le hpole hB
  by_contra hnot
  have heq: α = 1 - (n: ℝ) + (n: ℝ) / p := le_antisymm (le_of_not_gt hnot) hle
  have hp0: 0 < p := by linarith
  have hexp_eq: α + (n: ℝ) - 1 = (n: ℝ) / p := by rw [heq]; ring
  obtain ⟨C_sb, hSB⟩ := hB
  obtain ⟨χ, hχ_diff, Rχ, hRχ, hχ_supp, hχ_bd, σ, δ₀, η, c₀, hσ_abs, hδ₀, hη, hc₀, hEval⟩ :=
    h_137 n hn α hpole
  have hnp_gt1: 1 < (n: ℝ) / p := by
    rw [one_lt_div hp0]
    have: (2: ℝ) ≤ (n: ℝ) := by exact_mod_cast hn
    linarith
  let r: ℝ := (2: ℝ) ^ (-((n: ℝ) / p))
  have hr_pos: 0 < r := rpow_pos_of_pos two_pos _
  have hr_lt_half: r < 1 / 2 := by
    dsimp [r]
    rw [show (1 / 2: ℝ) = (2: ℝ) ^ (-(1: ℝ)) by norm_num]
    exact rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  let Ω: Set (Space n) := {x | x ⟨0, by omega⟩ ∈ Icc (1: ℝ) 2 ∧ ∀ i: Fin n, i.val ≠ 0 → x i ∈ Icc (-η) η}
  have hΩ_meas: MeasurableSet Ω := by
    have h0: MeasurableSet {x: Space n | x ⟨0, by omega⟩ ∈ Icc (1: ℝ) 2} :=
      measurableSet_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (⟨0, by omega⟩: Fin n)).continuous.measurable
    have hi: MeasurableSet {x: Space n | ∀ i: Fin n, i.val ≠ 0 → x i ∈ Icc (-η) η} := by
      rw [show {x: Space n | ∀ i: Fin n, i.val ≠ 0 → x i ∈ Icc (-η) η} =
          ⋂ i: Fin n, if i.val = 0 then univ else {x: Space n | x i ∈ Icc (-η) η} by
        ext x; simp only [Set.mem_ofPred_eq, mem_iInter]; constructor
        · intro h i
          split_ifs with hi0
          · trivial
          · exact h i hi0
        · intro h i hi0; have := h i; rwa [if_neg hi0] at this]
      exact MeasurableSet.iInter fun i => by
        split_ifs
        · exact MeasurableSet.univ
        · exact measurableSet_Icc.preimage (EuclideanSpace.proj i).continuous.measurable
    exact h0.inter hi
  have hΩ_vol: volume Ω = ofReal ((2 * η) ^ (n - 1)) := by
    obtain ⟨m, rfl⟩: ∃ m: ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    have hΩ_eq: Ω = {x: Space (m + 1) | ∀ i: Fin (m + 1),
        x i ∈ Icc (if i.val = 0 then (1: ℝ) else -η) (if i.val = 0 then (2: ℝ) else η)} := by
      ext x; simp only [Ω, Set.mem_ofPred_eq]; constructor
      · intro h i; by_cases hi: i.val = 0
        · simp only [if_pos hi]
          have hi': i = ⟨0, by omega⟩ := Fin.ext hi
          rw [hi']; exact h.1
        · simp only [if_neg hi]; exact h.2 i hi
      · intro h; refine ⟨?_, fun i hi => ?_⟩
        · simpa using h ⟨0, by omega⟩
        · simpa [hi] using h i
    have hΩ_le: ∀ i: Fin (m + 1),
        (if i.val = 0 then (1: ℝ) else -η) ≤ (if i.val = 0 then (2: ℝ) else η) := fun i => by
      by_cases hi: i.val = 0
      · simp [hi]
      · simp [hi]; linarith
    rw [hΩ_eq, h_60 _ _ hΩ_le, Fin.prod_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    congr 1; ring
  have hN_ineq: ∀ N: ℕ, 1 ≤ N →
      (c₀ * (N: ℝ)) ^ p * (2 * η) ^ (n - 1) ≤ (C_sb: ℝ) * (((N: ℝ) + 1) * (2: ℝ) ^ p * (2 * Rχ) ^ n) := by
    intro N hN
    let ε: ℕ → ℝ := fun j => δ₀ / (2: ℝ) ^ j
    have hε_pos: ∀ j: ℕ, 0 < ε j := fun j => by dsimp [ε]; positivity
    have hε_le: ∀ j: ℕ, ε j ≤ δ₀ := fun j =>
      div_le_self hδ₀.le (one_le_pow₀ (by norm_num: (1: ℝ) ≤ 2))
    let term: ℕ → SchwartzMap (Space n) ℂ := fun j =>
      (((ε j) ^ (-((n: ℝ) / p)): ℝ): ℂ) • h_125 χ hχ_diff Rχ hRχ hχ_supp (ε j) (hε_pos j)
    let F: SchwartzMap (Space n) ℂ := ∑ j ∈ Finset.range N, term j
    have hLHS: ofReal ((c₀ * (N: ℝ)) ^ p * (2 * η) ^ (n - 1)) ≤ ∫⁻ x, (h_51 α F x) ^ p := by
      have hpt: ∀ x ∈ Ω, ofReal ((c₀ * (N: ℝ)) ^ p) ≤ (h_51 α F x) ^ p := by
        intro x hx
        have hs_pos: 0 < ‖x‖ := by
          have h1: 1 ≤ |x ⟨0, by omega⟩| := by rw [abs_of_pos (by linarith [hx.1.1])]; exact hx.1.1
          have h2: |x ⟨0, by omega⟩| ≤ ‖x‖ := by simpa [norm_eq_abs] using PiLp.norm_apply_le x (⟨0, by omega⟩: Fin n)
          linarith
        have hle_sup: ofReal ‖h_50 α ‖x‖ F x‖ ≤ h_51 α F x :=
          le_iSup (fun t: {t: ℝ // 0 < t} => ofReal ‖h_50 α t.val F x‖) ⟨‖x‖, hs_pos⟩
        have hnorm_ge: c₀ * (N: ℝ) ≤ ‖h_50 α ‖x‖ F x‖ := by
          have hre: σ * (h_50 α ‖x‖ F x).re ≤ ‖h_50 α ‖x‖ F x‖ := by
            calc σ * (h_50 α ‖x‖ F x).re ≤ |σ * (h_50 α ‖x‖ F x).re| := le_abs_self _
              _ = |(h_50 α ‖x‖ F x).re| := by rw [abs_mul, hσ_abs, one_mul]
              _ ≤ ‖h_50 α ‖x‖ F x‖ := Complex.abs_re_le_norm _
          refine le_trans ?_ hre
          dsimp only [F]
          rw [h_93, Complex.re_sum, Finset.mul_sum]
          calc c₀ * (N: ℝ) = ∑ _j ∈ Finset.range N, c₀ := by simp [mul_comm]
            _ ≤ ∑ j ∈ Finset.range N, σ * (h_50 α ‖x‖ (term j) x).re := Finset.sum_le_sum fun j _ => by
                dsimp only [term]
                rw [h_92, Complex.mul_re]
                simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
                have hev := hEval (ε j) (hε_pos j) (hε_le j) x hx.1 hx.2
                rw [hexp_eq] at hev
                have hcancel: (ε j) ^ (-((n: ℝ) / p)) * (c₀ * (ε j) ^ ((n: ℝ) / p)) = c₀ := by
                  rw [mul_left_comm, ← rpow_add (hε_pos j), neg_add_cancel, rpow_zero, mul_one]
                have hmul := mul_le_mul_of_nonneg_left hev (rpow_pos_of_pos (hε_pos j) (-((n: ℝ) / p))).le
                rw [hcancel, mul_left_comm] at hmul
                exact hmul
        rw [← ofReal_rpow_of_nonneg (by positivity) hp0.le]
        exact ENNReal.rpow_le_rpow ((ofReal_le_ofReal hnorm_ge).trans hle_sup) hp0.le
      calc ofReal ((c₀ * (N: ℝ)) ^ p * (2 * η) ^ (n - 1))
          = ofReal ((c₀ * (N: ℝ)) ^ p) * volume Ω := by
            rw [hΩ_vol, ofReal_mul (by positivity)]
        _ = ∫⁻ _x in Ω, ofReal ((c₀ * (N: ℝ)) ^ p) := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in Ω, (h_51 α F x) ^ p := setLIntegral_mono' hΩ_meas hpt
        _ ≤ ∫⁻ x, (h_51 α F x) ^ p := setLIntegral_le_lintegral Ω _
    have hgeom: ∀ j: ℕ, ∑ i ∈ Finset.range (j + 1), (ε i) ^ (-((n: ℝ) / p)) ≤
        2 * (ε j) ^ (-((n: ℝ) / p)) := by
      intro j
      have hfac: ∀ i ∈ Finset.range (j + 1),
          (ε i) ^ (-((n: ℝ) / p)) = (ε j) ^ (-((n: ℝ) / p)) * r ^ (j - i) := by
        intro i hi
        have hij: i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        dsimp [ε, r]
        rw [Real.div_rpow hδ₀.le (by positivity), Real.div_rpow hδ₀.le (by positivity),
          ← rpow_natCast ((2: ℝ) ^ (-((n: ℝ) / p))) (j - i), ← rpow_mul two_pos.le,
          ← rpow_natCast 2 i, ← rpow_mul two_pos.le,
          ← rpow_natCast 2 j, ← rpow_mul two_pos.le,
          div_eq_mul_inv (δ₀ ^ _), div_eq_mul_inv (δ₀ ^ _), ← rpow_neg two_pos.le, ← rpow_neg two_pos.le,
          mul_assoc, ← rpow_add two_pos]
        congr 2
        have hcast: ((j - i: ℕ): ℝ) = (j: ℝ) - (i: ℝ) := Nat.cast_sub hij
        rw [hcast]; ring
      rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
      have hsum_le: ∑ i ∈ Finset.range (j + 1), r ^ (j - i) ≤ 2 := by
        have hrefl: ∑ i ∈ Finset.range (j + 1), r ^ (j - i) = ∑ i ∈ Finset.range (j + 1), r ^ i := by
          simpa using Finset.sum_range_reflect (fun i => r ^ i) (j + 1)
        rw [hrefl, geom_sum_eq (by linarith)]
        rw [show (r ^ (j + 1) - 1) / (r - 1) = (1 - r ^ (j + 1)) / (1 - r) by field_simp [show r - 1 ≠ 0 by linarith, show 1 - r ≠ 0 by linarith]; ring]
        have h1: 1 - r ^ (j + 1) ≤ 1 := by linarith [pow_pos hr_pos (j + 1)]
        have h2: 1 / 2 ≤ 1 - r := by linarith
        calc (1 - r ^ (j + 1)) / (1 - r) ≤ 1 / (1 - r) := div_le_div_of_nonneg_right h1 (by linarith)
          _ ≤ 1 / (1 / 2) := div_le_div_of_nonneg_left zero_le_one (by norm_num) h2
          _ = 2 := by norm_num
      calc (ε j) ^ (-((n: ℝ) / p)) * ∑ i ∈ Finset.range (j + 1), r ^ (j - i)
          ≤ (ε j) ^ (-((n: ℝ) / p)) * 2 := mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 2 * (ε j) ^ (-((n: ℝ) / p)) := mul_comm _ _
    let shell: ℕ → Set (Space n) := fun j => {y | Rχ * ε (j + 1) ≤ ‖y‖ ∧ ‖y‖ < Rχ * ε j}
    let core: Set (Space n) := {y | ‖y‖ < Rχ * ε N}
    have hcube_vol: ∀ ρ: ℝ, 0 < ρ → volume (Metric.ball (0: Space n) ρ) ≤ ofReal ((2 * ρ) ^ n) := by
      intro ρ hρ
      let Qρ: Set (Space n) := {y | ∀ i: Fin n, y i ∈ Icc (-ρ) ρ}
      have hsub: Metric.ball (0: Space n) ρ ⊆ Qρ := fun y hy i => by
        rw [Metric.mem_ball, dist_zero_right] at hy
        exact abs_le.mp (le_trans (by simpa [norm_eq_abs] using PiLp.norm_apply_le y i) hy.le)
      have hQρ_vol: volume Qρ = ofReal ((2 * ρ) ^ n) := by
        rw [h_60 _ _ (fun _ => by linarith)]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1; ring
      exact (measure_mono hsub).trans hQρ_vol.le
    have hpt_bound: ∀ y: Space n,
        (ofReal ‖F y‖) ^ p ≤
          core.indicator (fun _ => ofReal ((2 * (ε (N - 1)) ^ (-((n: ℝ) / p))) ^ p)) y +
          ∑ j ∈ Finset.range N, (shell j).indicator (fun _ => ofReal ((2 * (ε j) ^ (-((n: ℝ) / p))) ^ p)) y := by
      intro y
      by_cases hy0: Rχ * ε 0 ≤ ‖y‖
      ·
        have hF0: F y = 0 := by
          dsimp only [F]
          rw [h_139]
          refine Finset.sum_eq_zero fun j _ => ?_
          change (((ε j) ^ (-((n: ℝ) / p)): ℝ): ℂ) * h_125 χ hχ_diff Rχ hRχ hχ_supp (ε j) (hε_pos j) y = 0
          rw [h_126]
          have hge: Rχ ≤ ‖(ε j)⁻¹ • y‖ := by
            rw [norm_smul, norm_eq_abs, abs_of_pos (inv_pos.mpr (hε_pos j)), inv_mul_eq_div,
              le_div_iff₀ (hε_pos j)]
            have h1: ε j ≤ ε 0 := by simpa [ε] using hε_le j
            nlinarith
          rw [hχ_supp _ hge, Complex.ofReal_zero, mul_zero]
        simp [hF0, ENNReal.zero_rpow_of_pos hp0]
      · push Not at hy0
        by_cases hyc: y ∈ core
        · refine le_trans ?_ (le_add_right le_rfl)
          rw [Set.indicator_of_mem hyc, ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
          refine ofReal_le_ofReal (rpow_le_rpow (norm_nonneg _) ?_ hp0.le)
          have hsum_le: ‖F y‖ ≤ ∑ i ∈ Finset.range ((N - 1) + 1), (ε i) ^ (-((n: ℝ) / p)) := by
            rw [Nat.sub_add_cancel hN]
            dsimp only [F]
            rw [h_139]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            change ‖(((ε i) ^ (-((n: ℝ) / p)): ℝ): ℂ) * h_125 χ hχ_diff Rχ hRχ hχ_supp (ε i) (hε_pos i) y‖ ≤ _
            rw [h_126, norm_mul, Complex.norm_real,
              Complex.norm_real, norm_eq_abs, norm_eq_abs, abs_of_pos (rpow_pos_of_pos (hε_pos i) _)]
            exact mul_le_of_le_one_right (rpow_pos_of_pos (hε_pos i) _).le (hχ_bd _)
          exact hsum_le.trans (hgeom (N - 1))
        ·
          simp only [core, Set.mem_ofPred_eq, not_lt] at hyc
          have hex: ∃ j ∈ Finset.range N, y ∈ shell j := by
            have hne: ({j ∈ Finset.range N | ‖y‖ < Rχ * ε j}).Nonempty :=
              ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hN, hy0⟩⟩
            let j := Finset.max' _ hne
            have hj_mem := Finset.max'_mem _ hne
            have hj_lt: j < N := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
            have hj_ub: ‖y‖ < Rχ * ε j := (Finset.mem_filter.mp hj_mem).2
            refine ⟨j, Finset.mem_range.mpr hj_lt, ?_, hj_ub⟩
            by_cases h1: j + 1 = N
            · rw [h1]; exact hyc
            · have hnot: j + 1 ∉ {i ∈ Finset.range N | ‖y‖ < Rχ * ε i} := fun hm => by
                have := Finset.le_max' _ (j + 1) hm; omega
              simp only [Finset.mem_filter, Finset.mem_range, not_and, not_lt] at hnot
              exact hnot (by omega)
          obtain ⟨j, hj_range, hyj⟩ := hex
          have hle_sum: (shell j).indicator (fun _ => ofReal ((2 * (ε j) ^ (-((n: ℝ) / p))) ^ p)) y ≤
              ∑ i ∈ Finset.range N, (shell i).indicator (fun _ => ofReal ((2 * (ε i) ^ (-((n: ℝ) / p))) ^ p)) y :=
            Finset.single_le_sum (f := fun i => (shell i).indicator (fun _ => ofReal ((2 * (ε i) ^ (-((n: ℝ) / p))) ^ p)) y)
              (fun _ _ => zero_le) hj_range
          refine le_trans ?_ (hle_sum.trans (le_add_left le_rfl))
          rw [Set.indicator_of_mem hyj, ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
          refine ofReal_le_ofReal (rpow_le_rpow (norm_nonneg _) ?_ hp0.le)
          have hnorm_le: ‖F y‖ ≤ ∑ i ∈ Finset.range (j + 1), (ε i) ^ (-((n: ℝ) / p)) := by
            dsimp only [F]
            rw [h_139]
            have hdrop: ∑ i ∈ Finset.range N, term i y = ∑ i ∈ Finset.range (j + 1), term i y := by
              symm
              refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj_range))) fun i hi hnot => ?_
              have hij: j + 1 ≤ i := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hnot)
              change (((ε i) ^ (-((n: ℝ) / p)): ℝ): ℂ) * h_125 χ hχ_diff Rχ hRχ hχ_supp (ε i) (hε_pos i) y = 0
              rw [h_126]
              have hge: Rχ ≤ ‖(ε i)⁻¹ • y‖ := by
                rw [norm_smul, norm_eq_abs, abs_of_pos (inv_pos.mpr (hε_pos i)), inv_mul_eq_div,
                  le_div_iff₀ (hε_pos i)]
                have hε_mono: ε i ≤ ε (j + 1) :=
                  div_le_div_of_nonneg_left hδ₀.le (by positivity) (pow_le_pow_right₀ (by norm_num) hij)
                nlinarith [hyj.1]
              rw [hχ_supp _ hge, Complex.ofReal_zero, mul_zero]
            rw [hdrop]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            change ‖(((ε i) ^ (-((n: ℝ) / p)): ℝ): ℂ) * h_125 χ hχ_diff Rχ hRχ hχ_supp (ε i) (hε_pos i) y‖ ≤ _
            rw [h_126, norm_mul, Complex.norm_real,
              Complex.norm_real, norm_eq_abs, norm_eq_abs, abs_of_pos (rpow_pos_of_pos (hε_pos i) _)]
            exact mul_le_of_le_one_right (rpow_pos_of_pos (hε_pos i) _).le (hχ_bd _)
          exact hnorm_le.trans (hgeom j)
    have hcore_meas: MeasurableSet core := (isOpen_lt continuous_norm continuous_const).measurableSet
    have hshell_meas: ∀ j: ℕ, MeasurableSet (shell j) := fun j =>
      (isClosed_le continuous_const continuous_norm).measurableSet.inter
        (isOpen_lt continuous_norm continuous_const).measurableSet
    have hRHS: ∫⁻ y, (ofReal ‖F y‖) ^ p ≤ ofReal (((N: ℝ) + 1) * (2: ℝ) ^ p * (2 * Rχ) ^ n) := by
      calc ∫⁻ y, (ofReal ‖F y‖) ^ p
          ≤ ∫⁻ y, (core.indicator (fun _ => ofReal ((2 * (ε (N - 1)) ^ (-((n: ℝ) / p))) ^ p)) y +
              ∑ j ∈ Finset.range N, (shell j).indicator (fun _ => ofReal ((2 * (ε j) ^ (-((n: ℝ) / p))) ^ p)) y) :=
            lintegral_mono hpt_bound
        _ = (∫⁻ y, core.indicator (fun _ => ofReal ((2 * (ε (N - 1)) ^ (-((n: ℝ) / p))) ^ p)) y) +
            ∑ j ∈ Finset.range N, ∫⁻ y, (shell j).indicator (fun _ => ofReal ((2 * (ε j) ^ (-((n: ℝ) / p))) ^ p)) y := by
            rw [lintegral_add_left (measurable_const.indicator hcore_meas),
              lintegral_finsetSum _ fun j _ => measurable_const.indicator (hshell_meas j)]
        _ = ofReal ((2 * (ε (N - 1)) ^ (-((n: ℝ) / p))) ^ p) * volume core +
            ∑ j ∈ Finset.range N, ofReal ((2 * (ε j) ^ (-((n: ℝ) / p))) ^ p) * volume (shell j) := by
            rw [lintegral_indicator_const hcore_meas]
            congr 1
            exact Finset.sum_congr rfl fun j _ => lintegral_indicator_const (hshell_meas j) _
        _ ≤ ofReal ((2: ℝ) ^ p * (2 * Rχ) ^ n) +
            ∑ _j ∈ Finset.range N, ofReal ((2: ℝ) ^ p * (2 * Rχ) ^ n) := by
            refine add_le_add ?_ (Finset.sum_le_sum fun j _ => ?_)
            · have hsub: core ⊆ Metric.ball (0: Space n) (Rχ * ε (N - 1)) := fun y hy => by
                rw [Metric.mem_ball, dist_zero_right]
                have hε_le': ε N ≤ ε (N - 1) :=
                  div_le_div_of_nonneg_left hδ₀.le (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.sub_le N 1))
                exact lt_of_lt_of_le hy (mul_le_mul_of_nonneg_left hε_le' hRχ.le)
              calc ofReal ((2 * (ε (N - 1)) ^ (-((n: ℝ) / p))) ^ p) * volume core
                  ≤ ofReal ((2 * (ε (N - 1)) ^ (-((n: ℝ) / p))) ^ p) *
                      ofReal ((2 * (Rχ * ε (N - 1))) ^ n) :=
                    mul_le_mul_of_nonneg_left ((measure_mono hsub).trans (hcube_vol _ (mul_pos hRχ (hε_pos _)))) zero_le
                _ = ofReal ((2: ℝ) ^ p * (2 * Rχ) ^ n) := by
                    rw [← ofReal_mul (by positivity)]
                    congr 1
                    rw [Real.mul_rpow (by norm_num) (by positivity), ← rpow_mul (hε_pos _).le,
                      neg_mul, div_mul_cancel₀ _ hp0.ne', show 2 * (Rχ * ε (N - 1)) = (2 * Rχ) * ε (N - 1) by ring,
                      mul_pow, ← rpow_natCast (ε (N - 1)) n]
                    calc (2: ℝ) ^ p * (ε (N - 1)) ^ (-(n: ℝ)) * ((2 * Rχ) ^ n * (ε (N - 1)) ^ (n: ℝ))
                        = (2: ℝ) ^ p * (2 * Rχ) ^ n * ((ε (N - 1)) ^ (-(n: ℝ)) * (ε (N - 1)) ^ (n: ℝ)) := by ring
                      _ = (2: ℝ) ^ p * (2 * Rχ) ^ n := by
                          rw [← rpow_add (hε_pos _), neg_add_cancel, rpow_zero, mul_one]
            · have hsub: shell j ⊆ Metric.ball (0: Space n) (Rχ * ε j) := fun y hy => by
                rw [Metric.mem_ball, dist_zero_right]; exact hy.2
              calc ofReal ((2 * (ε j) ^ (-((n: ℝ) / p))) ^ p) * volume (shell j)
                  ≤ ofReal ((2 * (ε j) ^ (-((n: ℝ) / p))) ^ p) *
                      ofReal ((2 * (Rχ * ε j)) ^ n) :=
                    mul_le_mul_of_nonneg_left ((measure_mono hsub).trans (hcube_vol _ (mul_pos hRχ (hε_pos _)))) zero_le
                _ = ofReal ((2: ℝ) ^ p * (2 * Rχ) ^ n) := by
                    rw [← ofReal_mul (by positivity)]
                    congr 1
                    rw [Real.mul_rpow (by norm_num) (by positivity), ← rpow_mul (hε_pos _).le,
                      neg_mul, div_mul_cancel₀ _ hp0.ne', show 2 * (Rχ * ε j) = (2 * Rχ) * ε j by ring,
                      mul_pow, ← rpow_natCast (ε j) n]
                    calc (2: ℝ) ^ p * (ε j) ^ (-(n: ℝ)) * ((2 * Rχ) ^ n * (ε j) ^ (n: ℝ))
                        = (2: ℝ) ^ p * (2 * Rχ) ^ n * ((ε j) ^ (-(n: ℝ)) * (ε j) ^ (n: ℝ)) := by ring
                      _ = (2: ℝ) ^ p * (2 * Rχ) ^ n := by
                          rw [← rpow_add (hε_pos _), neg_add_cancel, rpow_zero, mul_one]
        _ = ofReal (((N: ℝ) + 1) * (2: ℝ) ^ p * (2 * Rχ) ^ n) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ofReal_mul (Nat.cast_nonneg _), ← ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    have hcomb: ofReal ((c₀ * (N: ℝ)) ^ p * (2 * η) ^ (n - 1)) ≤
        ofReal ((C_sb: ℝ) * (((N: ℝ) + 1) * (2: ℝ) ^ p * (2 * Rχ) ^ n)) := by
      calc _ ≤ ∫⁻ x, (h_51 α F x) ^ p := hLHS
        _ ≤ (C_sb: ℝ≥0∞) * ∫⁻ y, (ofReal ‖F y‖) ^ p := hSB F
        _ ≤ (C_sb: ℝ≥0∞) * ofReal (((N: ℝ) + 1) * (2: ℝ) ^ p * (2 * Rχ) ^ n) := mul_le_mul_of_nonneg_left hRHS zero_le
        _ = ofReal ((C_sb: ℝ) * (((N: ℝ) + 1) * (2: ℝ) ^ p * (2 * Rχ) ^ n)) := by
            rw [ofReal_coe_nnreal.symm, ← ofReal_mul (NNReal.coe_nonneg C_sb)]
    exact (ofReal_le_ofReal_iff (by positivity)).mp hcomb
  let Kconst: ℝ := (C_sb: ℝ) * 2 * (2: ℝ) ^ p * (2 * Rχ) ^ n / (c₀ ^ p * (2 * η) ^ (n - 1))
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 1 ((max Kconst 1) ^ (1 / (p - 1))))
  have hN1: 1 ≤ N := by
    have: (1: ℝ) < (N: ℝ) := lt_of_le_of_lt (le_max_left _ _) hN_gt
    exact_mod_cast this.le
  have hNpos: (0: ℝ) < (N: ℝ) := by positivity
  have hineq := hN_ineq N hN1
  rw [Real.mul_rpow hc₀.le hNpos.le] at hineq
  have hbd: (N: ℝ) ^ (p - 1) ≤ Kconst := by
    have hden: 0 < c₀ ^ p * (2 * η) ^ (n - 1) := by positivity
    have hN2: (N: ℝ) + 1 ≤ 2 * (N: ℝ) := by
      have: (1: ℝ) ≤ (N: ℝ) := by exact_mod_cast hN1
      linarith
    have h1: (N: ℝ) ^ p ≤ Kconst * (N: ℝ) := by
      dsimp [Kconst]
      rw [div_mul_eq_mul_div, le_div_iff₀ hden]
      have h2: (C_sb: ℝ) * (((N: ℝ) + 1) * (2: ℝ) ^ p * (2 * Rχ) ^ n) ≤
          (C_sb: ℝ) * 2 * (2: ℝ) ^ p * (2 * Rχ) ^ n * (N: ℝ) := by
        have: 0 ≤ (C_sb: ℝ) * (2: ℝ) ^ p * (2 * Rχ) ^ n := by positivity
        nlinarith [hN2]
      linarith
    rw [rpow_sub hNpos, rpow_one, div_le_iff₀ hNpos]
    exact h1
  have hlt: Kconst < (N: ℝ) ^ (p - 1) := by
    have hp1': 0 < p - 1 := by linarith
    have hbase: (max Kconst 1) ^ (1 / (p - 1)) < (N: ℝ) := lt_of_le_of_lt (le_max_right _ _) hN_gt
    have hpow := rpow_lt_rpow (by positivity) hbase hp1'
    rw [← rpow_mul (by positivity), one_div_mul_cancel hp1'.ne', rpow_one] at hpow
    exact lt_of_le_of_lt (le_max_left Kconst 1) hpow
  linarith
theorem h_141 (n: ℕ) (hn: 2 ≤ n) (α: ℝ)
    (hpole: ∀ j: ℕ, α + (n: ℝ) / 2 ≠ -(j: ℝ)) (hB: h_52 n α 1): False := by
  have hα1: 1 ≤ α := by
    have h := h_138 n hn α 1 le_rfl hpole hB
    simpa using h
  have hα0: 0 < α := by linarith
  obtain ⟨C_sb, hSB⟩ := hB
  let φ: SchwartzMap (Space n) ℂ :=
    h_125 (h_117 (n := n)) h_118 1 zero_lt_one
      (fun _ hw => h_122 hw) 1 zero_lt_one
  have hφ_apply: ∀ y: Space n, φ y = (h_117 y: ℂ) := fun y => by
    dsimp [φ]; rw [h_126, inv_one, one_smul]
  let Q1: Set (Space n) := {y | ∀ i: Fin n, y i ∈ Icc (-1: ℝ) 1}
  have hQ1_meas: MeasurableSet Q1 := h_59 _ _
  have hQ1_vol: volume Q1 = ofReal ((2: ℝ) ^ n) := by
    rw [h_60 _ _ (fun _ => by norm_num)]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1; norm_num
  have hφ_L1: ∫⁻ y, (ofReal ‖φ y‖) ^ (1: ℝ) ≤ ofReal ((2: ℝ) ^ n) := by
    simp only [ENNReal.rpow_one]
    calc ∫⁻ y, ofReal ‖φ y‖
        ≤ ∫⁻ y, Q1.indicator 1 y := by
          refine lintegral_mono fun y => ?_
          by_cases hy: y ∈ Q1
          · rw [Set.indicator_of_mem hy, hφ_apply, Complex.norm_real, norm_eq_abs,
              abs_of_nonneg (h_119 y)]
            exact (ofReal_le_ofReal (h_120 y)).trans (by simp)
          · rw [Set.indicator_of_notMem hy]
            have hgt: 1 < ‖y‖ := by
              simp only [Q1, Set.mem_ofPred_eq, not_forall] at hy; obtain ⟨i, hi⟩ := hy
              have h1: 1 < |y i| := by
                rw [mem_Icc, not_and_or, not_le, not_le] at hi
                rcases hi with h | h
                · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
                · exact lt_of_lt_of_le h (le_abs_self _)
              exact h1.trans_le (by simpa [norm_eq_abs] using PiLp.norm_apply_le y i)
            rw [hφ_apply, h_122 hgt.le]; simp
      _ = volume Q1 := lintegral_indicator_one hQ1_meas
      _ = ofReal ((2: ℝ) ^ n) := hQ1_vol
  let cα: ℝ := Gamma (α + (n: ℝ) / 2) / (π ^ ((n: ℝ) / 2) * Gamma α)
  have hcα_pos: 0 < cα := div_pos (Gamma_pos_of_pos (by positivity))
    (mul_pos (rpow_pos_of_pos pi_pos _) (Gamma_pos_of_pos hα0))
  let c1: ℝ := cα * (7 / 16: ℝ) ^ (α - 1) * (1 / (4 * √(n: ℝ))) ^ n
  have hc1_pos: 0 < c1 := by dsimp [c1]; positivity
  have hpt_lb: ∀ x: Space n, 2 ≤ ‖x‖ → ofReal (c1 * ‖x‖ ^ (-(n: ℝ))) ≤ h_51 α φ x := by
    intro x hx
    have hx_pos: 0 < ‖x‖ := by linarith
    have ht_pos: 0 < 2 * ‖x‖ := by linarith
    have hle_sup: ofReal ‖h_50 α (2 * ‖x‖) φ x‖ ≤ h_51 α φ x :=
      le_iSup (fun t: {t: ℝ // 0 < t} => ofReal ‖h_50 α t.val φ x‖) ⟨2 * ‖x‖, ht_pos⟩
    refine (ofReal_le_ofReal ?_).trans hle_sup
    rw [h_116 hn hα0 ht_pos φ x]
    have hreal: ∫ y in Metric.ball (0: Space n) 1, (((1 - ‖y‖ ^ 2) ^ (α - 1): ℝ): ℂ) * φ (x - (2 * ‖x‖) • y) =
        ((∫ y in Metric.ball (0: Space n) 1, (1 - ‖y‖ ^ 2) ^ (α - 1) * h_117 (x - (2 * ‖x‖) • y): ℝ): ℂ) := by
      rw [← integral_complex_ofReal]
      refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y _ => ?_
      rw [hφ_apply]; push_cast; rfl
    rw [hreal, ← Complex.ofReal_mul, Complex.norm_real, norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    let ctr: Space n := (2 * ‖x‖)⁻¹ • x
    let ρ: ℝ := 1 / (8 * √(n: ℝ) * ‖x‖)
    have hρ_pos: 0 < ρ := by dsimp [ρ]; positivity
    let Cx: Set (Space n) := {y | ∀ i: Fin n, y i ∈ Icc (ctr i - ρ) (ctr i + ρ)}
    have hCx_meas: MeasurableSet Cx := h_59 _ _
    have hCx_vol: volume Cx = ofReal ((1 / (4 * √(n: ℝ))) ^ n * ‖x‖ ^ (-(n: ℝ))) := by
      rw [h_60 _ _ (fun _ => by linarith)]
      simp only [show ∀ i: Fin n, (ctr i + ρ) - (ctr i - ρ) = 2 * ρ by intro i; ring,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      have h2ρ: 2 * ρ = (1 / (4 * √(n: ℝ))) * ‖x‖⁻¹ := by dsimp [ρ]; field_simp [hx_pos.ne']; ring
      rw [h2ρ, mul_pow, inv_pow, ← rpow_natCast ‖x‖ n, ← rpow_neg hx_pos.le]
    have hCx_sub: Cx ⊆ Metric.ball (0: Space n) 1 := by
      intro y hy
      have hdiff: ‖y - ctr‖ ≤ 1 / (8 * ‖x‖) := by
        have hsq: ‖y - ctr‖ ^ 2 ≤ (1 / (8 * ‖x‖))^2 := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ i: Fin n, ‖(y - ctr) i‖ ^ 2
              ≤ ∑ _i: Fin n, ρ^2 := Finset.sum_le_sum fun i _ => by
                rw [norm_eq_abs, PiLp.sub_apply]
                have hi := hy i
                exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩) 2
            _ = (n: ℝ) * ρ^2 := by simp
            _ = (1 / (8 * ‖x‖))^2 := by
                dsimp [ρ]; rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
                have hn0: (n: ℝ) ≠ 0 := by positivity
                field_simp [hn0, hx_pos.ne']
        have hsq' := sqrt_le_sqrt hsq
        rwa [sqrt_sq (norm_nonneg _), sqrt_sq (by positivity)] at hsq'
      have hctr: ‖ctr‖ = 1 / 2 := by
        dsimp [ctr]; rw [norm_smul, norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)]
        field_simp [hx_pos.ne']
      rw [Metric.mem_ball, dist_zero_right]
      have h1: ‖y‖ ≤ ‖ctr‖ + ‖y - ctr‖ := by simpa [add_sub_cancel] using norm_add_le ctr (y - ctr)
      have h2: 1 / (8 * ‖x‖) ≤ 1 / 16 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      linarith
    have hCx_val: ∀ y ∈ Cx, (7 / 16: ℝ) ^ (α - 1) ≤ (1 - ‖y‖ ^ 2) ^ (α - 1) * h_117 (x - (2 * ‖x‖) • y) := by
      intro y hy
      have hdiff: ‖y - ctr‖ ≤ 1 / (8 * ‖x‖) := by
        have hsq: ‖y - ctr‖ ^ 2 ≤ (1 / (8 * ‖x‖))^2 := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ i: Fin n, ‖(y - ctr) i‖ ^ 2
              ≤ ∑ _i: Fin n, ρ^2 := Finset.sum_le_sum fun i _ => by
                rw [norm_eq_abs, PiLp.sub_apply]
                have hi := hy i
                exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩) 2
            _ = (n: ℝ) * ρ^2 := by simp
            _ = (1 / (8 * ‖x‖))^2 := by
                dsimp [ρ]; rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
                have hn0: (n: ℝ) ≠ 0 := by positivity
                field_simp [hn0, hx_pos.ne']
        have hsq' := sqrt_le_sqrt hsq
        rwa [sqrt_sq (norm_nonneg _), sqrt_sq (by positivity)] at hsq'
      have hctr: ‖ctr‖ = 1 / 2 := by
        dsimp [ctr]; rw [norm_smul, norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)]; field_simp [hx_pos.ne']
      have hy_le: ‖y‖ ≤ 3 / 4 := by
        have h1: ‖y‖ ≤ ‖ctr‖ + ‖y - ctr‖ := by simpa [add_sub_cancel] using norm_add_le ctr (y - ctr)
        have h2: 1 / (8 * ‖x‖) ≤ 1 / 16 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
        linarith
      have harg_le: ‖x - (2 * ‖x‖) • y‖ ≤ 1 / 2 := by
        have heq: x - (2 * ‖x‖) • y = (-(2 * ‖x‖)) • (y - ctr) := by
          dsimp [ctr]; rw [smul_sub, neg_smul, neg_smul, smul_inv_smul₀ ht_pos.ne']; abel
        rw [heq, norm_smul, norm_eq_abs, abs_neg, abs_of_pos ht_pos]
        calc (2 * ‖x‖) * ‖y - ctr‖ ≤ (2 * ‖x‖) * (1 / (8 * ‖x‖)) := mul_le_mul_of_nonneg_left hdiff ht_pos.le
          _ = 1 / 4 := by field_simp [hx_pos.ne']; ring
          _ ≤ 1 / 2 := by norm_num
      rw [h_121 harg_le, mul_one]
      have h1y: 7 / 16 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
      exact rpow_le_rpow (by norm_num) h1y (by linarith)
    have hint_ball: IntegrableOn (fun y: Space n => (1 - ‖y‖ ^ 2) ^ (α - 1) * h_117 (x - (2 * ‖x‖) • y))
        (Metric.ball (0: Space n) 1) volume := by
      refine (h_112 n (by omega) hα0).mono' ?_ ?_
      · have h1: ContinuousOn (fun y: Space n => (1 - ‖y‖ ^ 2) ^ (α - 1)) (Metric.ball (0: Space n) 1) := by
          intro y hy; rw [Metric.mem_ball, dist_zero_right] at hy
          have hpos: 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
          exact ((continuousAt_const.sub (continuousAt_id.norm.pow 2)).rpow continuousAt_const
            (Or.inl hpos.ne')).continuousWithinAt
        have h2: Continuous (fun y: Space n => h_117 (x - (2 * ‖x‖) • y)) :=
          h_118.continuous.comp (continuous_const.sub (continuous_id.const_smul (2 * ‖x‖)))
        exact (h1.mul h2.continuousOn).aestronglyMeasurable Metric.isOpen_ball.measurableSet
      · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
        rw [Metric.mem_ball, dist_zero_right] at hy
        have hpos: 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
        rw [norm_eq_abs, abs_mul, abs_of_pos (rpow_pos_of_pos hpos _), abs_of_nonneg (h_119 _)]
        exact mul_le_of_le_one_right (rpow_pos_of_pos hpos _).le (h_120 _)
    have hint_ge: (7 / 16: ℝ) ^ (α - 1) * ((1 / (4 * √(n: ℝ))) ^ n * ‖x‖ ^ (-(n: ℝ))) ≤
        ∫ y in Metric.ball (0: Space n) 1, (1 - ‖y‖ ^ 2) ^ (α - 1) * h_117 (x - (2 * ‖x‖) • y) := by
      have h1: (7 / 16: ℝ) ^ (α - 1) * volume.real Cx ≤
          ∫ y in Cx, (1 - ‖y‖ ^ 2) ^ (α - 1) * h_117 (x - (2 * ‖x‖) • y) := by
        calc (7 / 16: ℝ) ^ (α - 1) * volume.real Cx
            = ∫ _y in Cx, (7 / 16: ℝ) ^ (α - 1) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ y in Cx, (1 - ‖y‖ ^ 2) ^ (α - 1) * h_117 (x - (2 * ‖x‖) • y) :=
              setIntegral_mono_on (integrableOn_const (by rw [hCx_vol]; exact ENNReal.ofReal_lt_top.ne))
                (hint_ball.mono_set hCx_sub) hCx_meas hCx_val
      have h2: ∫ y in Cx, (1 - ‖y‖ ^ 2) ^ (α - 1) * h_117 (x - (2 * ‖x‖) • y) ≤
          ∫ y in Metric.ball (0: Space n) 1, (1 - ‖y‖ ^ 2) ^ (α - 1) * h_117 (x - (2 * ‖x‖) • y) := by
        refine setIntegral_mono_set hint_ball ?_ (Eventually.of_forall hCx_sub)
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
        rw [Metric.mem_ball, dist_zero_right] at hy
        exact mul_nonneg (rpow_nonneg (by nlinarith [norm_nonneg y]) _) (h_119 _)
      rw [Measure.real, hCx_vol, ENNReal.toReal_ofReal (by positivity)] at h1
      exact h1.trans h2
    calc c1 * ‖x‖ ^ (-(n: ℝ))
        = cα * ((7 / 16: ℝ) ^ (α - 1) * ((1 / (4 * √(n: ℝ))) ^ n * ‖x‖ ^ (-(n: ℝ)))) := by dsimp [c1]; ring
      _ ≤ cα * ∫ y in Metric.ball (0: Space n) 1, (1 - ‖y‖ ^ 2) ^ (α - 1) * h_117 (x - (2 * ‖x‖) • y) :=
          mul_le_mul_of_nonneg_left hint_ge hcα_pos.le
  let Q: ℕ → Set (Space n) := fun k => {x | ∀ i: Fin n, x i ∈ Ioc ((2: ℝ) ^ (k + 1)) ((2: ℝ) ^ (k + 2))}
  have hQ_meas: ∀ k: ℕ, MeasurableSet (Q k) := fun k => by
    rw [show Q k = ⋂ i: Fin n, {x: Space n | x i ∈ Ioc ((2: ℝ) ^ (k + 1)) ((2: ℝ) ^ (k + 2))} by ext; simp [Q]]
    exact MeasurableSet.iInter fun i => measurableSet_Ioc.preimage (EuclideanSpace.proj i).continuous.measurable
  have hQ_disj: Pairwise (Function.onFun Disjoint Q) := by
    intro j k hjk
    rw [Function.onFun, Set.disjoint_left]
    intro x hxj hxk
    have h0j := hxj ⟨0, by omega⟩
    have h0k := hxk ⟨0, by omega⟩
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hle: (2: ℝ) ^ (j + 2) ≤ (2: ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [h0j.2, h0k.1]
    · have hle: (2: ℝ) ^ (k + 2) ≤ (2: ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [h0k.2, h0j.1]
  have hQ_vol: ∀ k: ℕ, volume (Q k) = ofReal (((2: ℝ) ^ (k + 1)) ^ n) := fun k => by
    have hchi: (fun x: Space n => (Q k).indicator (1: Space n → ℝ≥0∞) x) =
        fun x => ∏ i: Fin n, (Ioc ((2: ℝ) ^ (k + 1)) ((2: ℝ) ^ (k + 2))).indicator (1: ℝ → ℝ≥0∞) (x i) := by
      ext x
      by_cases hx: x ∈ Q k
      · rw [Set.indicator_of_mem hx]; symm; exact Finset.prod_eq_one fun i _ => Set.indicator_of_mem (hx i) (1: ℝ → ℝ≥0∞)
      · rw [Set.indicator_of_notMem hx]; symm
        simp only [Q, Set.mem_ofPred_eq, not_forall] at hx; obtain ⟨i, hi⟩ := hx
        exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi (1: ℝ → ℝ≥0∞))
    rw [← lintegral_indicator_one (hQ_meas k), hchi,
      h_58 (fun _ => (Ioc ((2: ℝ) ^ (k + 1)) ((2: ℝ) ^ (k + 2))).indicator (1: ℝ → ℝ≥0∞))
        (fun _ => measurable_const.indicator measurableSet_Ioc)]
    simp only [lintegral_indicator_one measurableSet_Ioc, Real.volume_Ioc, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    rw [show (2: ℝ) ^ (k + 2) - (2: ℝ) ^ (k + 1) = (2: ℝ) ^ (k + 1) by rw [pow_succ]; ring,
      ← ENNReal.ofReal_pow (by positivity)]
  let c2: ℝ := c1 / (2 * √(n: ℝ)) ^ n
  have hc2_pos: 0 < c2 := by dsimp [c2]; positivity
  have hQ_int: ∀ k: ℕ, ofReal c2 ≤ ∫⁻ x in Q k, h_51 α φ x := fun k => by
    have hpt: ∀ x ∈ Q k, ofReal (c2 * ((2: ℝ) ^ (k + 1)) ^ (-(n: ℝ))) ≤ h_51 α φ x := by
      intro x hx
      have hx_ge2: 2 ≤ ‖x‖ := by
        have h0 := (hx ⟨0, by omega⟩).1
        have h2: (2: ℝ) ≤ (2: ℝ) ^ (k + 1) := by
          calc (2: ℝ) = (2: ℝ)^1 := (pow_one 2).symm
            _ ≤ (2: ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_pos k)
        have h1: (2: ℝ) ≤ |x ⟨0, by omega⟩| := (h2.trans h0.le).trans (le_abs_self _)
        exact h1.trans (by simpa [norm_eq_abs] using PiLp.norm_apply_le x (⟨0, by omega⟩: Fin n))
      have hx_le: ‖x‖ ≤ 2 * √(n: ℝ) * (2: ℝ) ^ (k + 1) := by
        have hsq: ‖x‖ ^ 2 ≤ (2 * √(n: ℝ) * (2: ℝ) ^ (k + 1))^2 := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ i: Fin n, ‖x i‖ ^ 2
              ≤ ∑ _i: Fin n, ((2: ℝ) ^ (k + 2))^2 := Finset.sum_le_sum fun i _ => by
                rw [norm_eq_abs, abs_of_pos (lt_trans (by positivity) (hx i).1)]
                exact pow_le_pow_left₀ (lt_trans (by positivity) (hx i).1).le (hx i).2 2
            _ = (n: ℝ) * ((2: ℝ) ^ (k + 2))^2 := by simp
            _ = (2 * √(n: ℝ) * (2: ℝ) ^ (k + 1))^2 := by
                rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), pow_succ]; ring
        nlinarith [norm_nonneg x, show 0 ≤ 2 * √(n: ℝ) * (2: ℝ) ^ (k + 1) by positivity]
      refine (ofReal_le_ofReal ?_).trans (hpt_lb x hx_ge2)
      have hpow: (2 * √(n: ℝ) * (2: ℝ) ^ (k + 1)) ^ (-(n: ℝ)) ≤ ‖x‖ ^ (-(n: ℝ)) :=
        rpow_le_rpow_of_nonpos (by linarith) hx_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      calc c2 * ((2: ℝ) ^ (k + 1)) ^ (-(n: ℝ))
          = c1 * ((2 * √(n: ℝ) * (2: ℝ) ^ (k + 1)) ^ (-(n: ℝ))) := by
            have hn_pos: (0: ℝ) < (n: ℝ) := by exact_mod_cast (by omega: 0 < n)
            dsimp [c2]
            rw [Real.mul_rpow (by positivity) (by positivity),
              rpow_neg (by positivity: (0: ℝ) ≤ 2 * √(n: ℝ)),
              rpow_natCast (2 * √(n: ℝ)) n, div_eq_mul_inv]
            ring
        _ ≤ c1 * ‖x‖ ^ (-(n: ℝ)) := mul_le_mul_of_nonneg_left hpow hc1_pos.le
    calc ofReal c2
        = ofReal (c2 * ((2: ℝ) ^ (k + 1)) ^ (-(n: ℝ))) * volume (Q k) := by
          rw [hQ_vol k, ← ofReal_mul (by positivity)]
          congr 1
          rw [mul_assoc, ← rpow_natCast ((2: ℝ) ^ (k + 1)) n, ← rpow_add (by positivity),
            neg_add_cancel, rpow_zero, mul_one]
      _ = ∫⁻ _x in Q k, ofReal (c2 * ((2: ℝ) ^ (k + 1)) ^ (-(n: ℝ))) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in Q k, h_51 α φ x := setLIntegral_mono' (hQ_meas k) hpt
  obtain ⟨N, hN⟩ := exists_nat_gt ((C_sb: ℝ) * (2: ℝ) ^ n / c2)
  have hsum_le: ofReal ((N: ℝ) * c2) ≤ ofReal ((C_sb: ℝ) * (2: ℝ) ^ n) := by
    calc ofReal ((N: ℝ) * c2)
        = ∑ _k ∈ Finset.range N, ofReal c2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ofReal_mul (Nat.cast_nonneg N)]
      _ ≤ ∑ k ∈ Finset.range N, ∫⁻ x in Q k, h_51 α φ x := Finset.sum_le_sum fun k _ => hQ_int k
      _ = ∫⁻ x in ⋃ k ∈ Finset.range N, Q k, h_51 α φ x := by
          rw [lintegral_biUnion_finset (fun j _ k _ hjk => hQ_disj hjk) (fun k _ => hQ_meas k)]
      _ ≤ ∫⁻ x, (h_51 α φ x) ^ (1: ℝ) := by
          simp only [ENNReal.rpow_one]; exact setLIntegral_le_lintegral _ _
      _ ≤ (C_sb: ℝ≥0∞) * ∫⁻ y, (ofReal ‖φ y‖) ^ (1: ℝ) := hSB φ
      _ ≤ (C_sb: ℝ≥0∞) * ofReal ((2: ℝ) ^ n) := mul_le_mul_of_nonneg_left hφ_L1 zero_le
      _ = ofReal ((C_sb: ℝ) * (2: ℝ) ^ n) := by
          rw [ofReal_coe_nnreal.symm, ← ofReal_mul (NNReal.coe_nonneg C_sb)]
  have hreal_le := (ofReal_le_ofReal_iff (by positivity)).mp hsum_le
  have hgt: (C_sb: ℝ) * (2: ℝ) ^ n < (N: ℝ) * c2 := (div_lt_iff₀ hc2_pos).mp hN
  linarith
noncomputable def h_142 (n: ℕ): ℝ :=
  2 * (n: ℝ) / ((n: ℝ) - 1)
theorem necessity_H1 :
    ∀ (n: ℕ) (α p: ℝ), 2 ≤ n → 1 ≤ p → (∀ j: ℕ, α + (n: ℝ) / 2 ≠ -(j: ℝ)) →
      h_52 n α p →
        1 < p ∧
          ((p < 2 ∧ 1 - (n: ℝ) + (n: ℝ) / p < α) ∨
           (2 ≤ p ∧ p ≤ h_142 n ∧ 1 / p - ((n: ℝ) - 1) / 2 < α) ∨
           (h_142 n < p ∧ -((n: ℝ) - 1) / p ≤ α)) := by
  intro n α p hn hp hpole hSB
  have hGa: Gamma (α + (n: ℝ) / 2) ≠ 0 := by
    rw [ne_eq, Gamma_eq_zero_iff]
    rintro ⟨j, hj⟩
    exact hpole j hj
  have hp1: 1 < p := by
    rcases lt_or_eq_of_le hp with hlt | rfl
    · exact hlt
    · exact (h_141 n hn α hpole hSB).elim
  refine ⟨hp1, ?_⟩
  by_cases hp2: p < 2
  · exact Or.inl ⟨hp2, h_140 n hn α p hp1 hp2 hpole hSB⟩
  · push Not at hp2
    by_cases hpc: p ≤ h_142 n
    · exact Or.inr (Or.inl ⟨hp2, hpc, h_99 n hn α p hp1 hGa hSB⟩)
    · push Not at hpc
      exact Or.inr (Or.inr ⟨hpc, h_104 n hn α p hp hGa hSB⟩)
end Arxiv2611H1

theorem OMA.solution: OMA.R_arxiv_2611_05154_R1.H1 :=
  Arxiv2611H1.necessity_H1
