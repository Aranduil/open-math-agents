import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Proof of Erdos402 Stirling Phase Approximation (H2)

We prove the 12-term Bernoulli Stirling phase approximation for
`Gammaℝ (1 - s) / Gammaℝ s` on the critical line `s = 1/2 + i t`
by shifting `z = s / 2` to `w = z + 256` and applying 24-step
Euler-Maclaurin integration by parts to Gudermann's log-Gamma sum.
-/

-- Step: Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2
-- Credit: @CainMinami

namespace Erdos402StirlingH2

open Complex Finset Filter Topology MeasureTheory
open scoped Real Nat

noncomputable def Bpoly (r : ℕ) (x : ℝ) : ℝ :=
  Polynomial.eval x ((Polynomial.bernoulli r).map (algebraMap ℚ ℝ))

lemma Bpoly_zero (x : ℝ) : Bpoly 0 x = 1 := by
  simp [Bpoly, Polynomial.bernoulli_zero]

lemma Bpoly_one (x : ℝ) : Bpoly 1 x = x - 1 / 2 := by
  simp [Bpoly, Polynomial.bernoulli_one]

lemma Bpoly_eval_zero (r : ℕ) : Bpoly r 0 = (bernoulli r : ℝ) := by
  unfold Bpoly
  have h0 : (0 : ℝ) = algebraMap ℚ ℝ 0 := by simp
  rw [h0, Polynomial.eval_map_apply, Polynomial.bernoulli_eval_zero]
  simp

lemma Bpoly_eval_one (r : ℕ) : Bpoly r 1 = (bernoulli' r : ℝ) := by
  unfold Bpoly
  have h1 : (1 : ℝ) = algebraMap ℚ ℝ 1 := by simp
  rw [h1, Polynomial.eval_map_apply, Polynomial.bernoulli_eval_one]
  simp

lemma hasDerivAt_Bpoly_succ (r : ℕ) (x : ℝ) :
    HasDerivAt (Bpoly (r + 1)) (((r + 1 : ℕ) : ℝ) * Bpoly r x) x := by
  have h := Polynomial.hasDerivAt ((Polynomial.bernoulli (r + 1)).map (algebraMap ℚ ℝ)) x
  rw [Polynomial.derivative_map, Polynomial.derivative_bernoulli, Nat.add_sub_cancel,
    Polynomial.map_mul, Polynomial.map_natCast, Polynomial.eval_mul, Polynomial.eval_natCast] at h
  exact h

lemma continuous_Bpoly (r : ℕ) : Continuous (Bpoly r) := by
  cases r with
  | zero =>
    have : Bpoly 0 = fun _ => 1 := funext Bpoly_zero
    rw [this]
    exact continuous_const
  | succ r =>
    exact continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Bpoly_succ r x).continuousAt

lemma integral_Bpoly_succ (r : ℕ) : ∫ x in (0 : ℝ)..1, Bpoly (r + 1) x = 0 := by
  have hne : ((r + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => Bpoly (r + 2) t / ((r + 2 : ℕ) : ℝ)) (Bpoly (r + 1) x) x := by
    intro x _
    have h := (hasDerivAt_Bpoly_succ (r + 1) x).div_const ((r + 2 : ℕ) : ℝ)
    exact h.congr_deriv (by field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_Bpoly (r + 1)).intervalIntegrable 0 1)]
  rw [Bpoly_eval_one, Bpoly_eval_zero, bernoulli_eq_bernoulli'_of_ne_one (by omega)]
  ring

lemma abs_Bpoly_le_factorial (r : ℕ) : ∀ x ∈ Set.Icc (0 : ℝ) 1, |Bpoly r x| ≤ (r ! : ℝ) := by
  induction r with
  | zero =>
    intro x _
    rw [Bpoly_zero]
    norm_num
  | succ r ih =>
    intro x hx
    have hmean : Bpoly (r + 1) x = ∫ y in (0 : ℝ)..1, (Bpoly (r + 1) x - Bpoly (r + 1) y) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const ((continuous_Bpoly (r + 1)).intervalIntegrable 0 1)]
      rw [intervalIntegral.integral_const, integral_Bpoly_succ]
      simp
    rw [hmean]
    have hdiff : ∀ y ∈ Set.uIoc (0 : ℝ) 1, ‖Bpoly (r + 1) x - Bpoly (r + 1) y‖ ≤ ((r + 1)! : ℝ) := by
      intro y hy
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
      have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
      have hftc : Bpoly (r + 1) x - Bpoly (r + 1) y =
          ∫ t in y..x, ((r + 1 : ℕ) : ℝ) * Bpoly r t := by
        symm
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => hasDerivAt_Bpoly_succ r t)
          (((continuous_const.mul (continuous_Bpoly r)).intervalIntegrable y x))
      rw [hftc]
      have hbound : ∀ t ∈ Set.uIoc y x, ‖((r + 1 : ℕ) : ℝ) * Bpoly r t‖ ≤ ((r + 1)! : ℝ) := by
        intro t ht
        have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := by
          have hsub : Set.uIoc y x ⊆ Set.Icc (0 : ℝ) 1 :=
            Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hyIcc hx)
          exact hsub ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), Nat.factorial_succ, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left (ih t htIcc) (Nat.cast_nonneg _)
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      have hxy : |x - y| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hx.1, hx.2, hyIcc.1, hyIcc.2]
      calc ‖∫ t in y..x, ((r + 1 : ℕ) : ℝ) * Bpoly r t‖
          ≤ ((r + 1)! : ℝ) * |x - y| := h1
        _ ≤ ((r + 1)! : ℝ) * 1 := mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg _)
        _ = ((r + 1)! : ℝ) := mul_one _
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const hdiff
    simpa [Real.norm_eq_abs] using h2

lemma add_ofReal_mem_slitPlane {u : ℂ} (hu : 0 < u.re) {x : ℝ} (hx : 0 ≤ x) :
    u + (x : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  simp [add_re]
  linarith

lemma add_ofReal_ne_zero {u : ℂ} (hu : 0 < u.re) {x : ℝ} (hx : 0 ≤ x) :
    u + (x : ℂ) ≠ 0 :=
  Complex.slitPlane_ne_zero (add_ofReal_mem_slitPlane hu hx)

noncomputable def gT (u : ℂ) : ℂ :=
  (u + 1 / 2) * (Complex.log (u + 1) - Complex.log u) - 1

noncomputable def K (r : ℕ) (u : ℂ) : ℂ :=
  -(1 / (r : ℂ)) * ∫ x in (0 : ℝ)..1, (Bpoly r x : ℂ) / (u + (x : ℂ)) ^ r

lemma continuousOn_Bpoly_div_pow (r : ℕ) {u : ℂ} (hu : 0 < u.re) :
    ContinuousOn (fun x : ℝ => (Bpoly r x : ℂ) / (u + (x : ℂ)) ^ r) (Set.Icc 0 1) := by
  refine ContinuousOn.div (Complex.continuous_ofReal.comp (continuous_Bpoly r)).continuousOn
    ((continuous_const.add Complex.continuous_ofReal).pow r).continuousOn ?_
  intro x hx
  exact pow_ne_zero r (add_ofReal_ne_zero hu hx.1)

lemma K_one_eq_gT {u : ℂ} (hu : 0 < u.re) : K 1 u = gT u := by
  unfold K gT
  simp only [Nat.cast_one, div_one, pow_one]
  have heq : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      -((Bpoly 1 x : ℂ) / (u + (x : ℂ))) = (u + 1 / 2) * (u + (x : ℂ))⁻¹ - 1 := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    have hne := add_ofReal_ne_zero hu hx.1
    rw [Bpoly_one]
    push_cast
    field_simp
    ring
  have hint2 : IntervalIntegrable (fun x : ℝ => (u + 1 / 2) * (u + (x : ℂ))⁻¹ - 1) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
    refine (ContinuousOn.mul continuousOn_const
      (ContinuousOn.inv₀ (continuous_const.add Complex.continuous_ofReal).continuousOn
        fun x hx => add_ofReal_ne_zero hu hx.1)).sub continuousOn_const
  rw [neg_one_mul, ← intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_congr heq]
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => (u + 1 / 2) * Complex.log (u + (t : ℂ)) - (t : ℂ))
        ((u + 1 / 2) * (u + (x : ℂ))⁻¹ - 1) x := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have h1 : HasDerivAt (fun t : ℝ => u + (t : ℂ)) 1 x := by
      simpa using hof.const_add u
    have h2 : HasDerivAt (fun t : ℝ => Complex.log (u + (t : ℂ))) ((u + (x : ℂ))⁻¹ * 1) x :=
      HasDerivAt.comp x (Complex.hasDerivAt_log (add_ofReal_mem_slitPlane hu hx.1)) h1
    have h3 : HasDerivAt (fun t : ℝ => (u + 1 / 2) * Complex.log (u + (t : ℂ)) - (t : ℂ))
        ((u + 1 / 2) * ((u + (x : ℂ))⁻¹ * 1) - 1) x :=
      (h2.const_mul (u + 1 / 2)).sub hof
    exact h3.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint2]
  simp only [ofReal_one, ofReal_zero, add_zero, sub_zero]
  ring

lemma K_step {r : ℕ} (hr : 1 ≤ r) {u : ℂ} (hu : 0 < u.re) :
    K r u = ((bernoulli (r + 1) : ℂ) / ((r : ℂ) * ((r + 1 : ℕ) : ℂ))) *
      (1 / u ^ r - 1 / (u + 1) ^ r) + K (r + 1) u := by
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr1 : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let U : ℝ → ℂ := fun x => ((u + (x : ℂ)) ^ r)⁻¹
  let U' : ℝ → ℂ := fun x => -(r : ℂ) * ((u + (x : ℂ)) ^ (r + 1))⁻¹
  let V : ℝ → ℂ := fun x => (Bpoly (r + 1) x : ℂ) / ((r + 1 : ℕ) : ℂ)
  let V' : ℝ → ℂ := fun x => (Bpoly r x : ℂ)
  have hU : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt U (U' x) x := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    have hne := add_ofReal_ne_zero hu hx.1
    have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have h1 : HasDerivAt (fun t : ℝ => u + (t : ℂ)) 1 x := by
      simpa using hof.const_add u
    have h2 : HasDerivAt (fun t : ℝ => (u + (t : ℂ)) ^ r) ((r : ℂ) * (u + (x : ℂ)) ^ (r - 1) * 1) x :=
      h1.pow r
    have h3 := h2.inv (pow_ne_zero r hne)
    refine h3.congr_deriv ?_
    simp only [U']
    have hne_r : (u + (x : ℂ)) ^ r ≠ 0 := pow_ne_zero r hne
    have hne_r1 : (u + (x : ℂ)) ^ (r + 1) ≠ 0 := pow_ne_zero (r + 1) hne
    have hpow : (u + (x : ℂ)) ^ (r + 1) * (u + (x : ℂ)) ^ (r - 1) = ((u + (x : ℂ)) ^ r) ^ 2 := by
      rw [← pow_add, ← pow_mul, show r + 1 + (r - 1) = r * 2 by omega]
    rw [mul_one, ← div_eq_mul_inv, div_eq_div_iff (pow_ne_zero 2 hne_r) hne_r1]
    calc -((r : ℂ) * (u + (x : ℂ)) ^ (r - 1)) * (u + (x : ℂ)) ^ (r + 1)
        = -(r : ℂ) * ((u + (x : ℂ)) ^ (r + 1) * (u + (x : ℂ)) ^ (r - 1)) := by ring
      _ = -(r : ℂ) * ((u + (x : ℂ)) ^ r) ^ 2 := by rw [hpow]
  have hV : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt V (V' x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => (Bpoly (r + 1) t : ℂ))
        ((((r + 1 : ℕ) : ℝ) * Bpoly r x : ℝ) : ℂ) x := by
      have hcomp := (Complex.ofRealCLM.hasDerivAt (x := Bpoly (r + 1) x)).scomp x
        (hasDerivAt_Bpoly_succ r x)
      simpa [Function.comp_def, Complex.real_smul] using hcomp
    have h2 := h1.div_const ((r + 1 : ℕ) : ℂ)
    refine h2.congr_deriv ?_
    simp only [V']
    push_cast
    field_simp
  have hU'_int : IntervalIntegrable U' volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
    refine ContinuousOn.mul continuousOn_const ?_
    refine ContinuousOn.inv₀ (((continuous_const.add Complex.continuous_ofReal).pow (r + 1)).continuousOn) ?_
    intro x hx
    exact pow_ne_zero (r + 1) (add_ofReal_ne_zero hu hx.1)
  have hV'_int : IntervalIntegrable V' volume 0 1 :=
    (Complex.continuous_ofReal.comp (continuous_Bpoly r)).intervalIntegrable 0 1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hU hV hU'_int hV'_int
  have hlhs : ∫ x in (0 : ℝ)..1, U x * V' x = ∫ x in (0 : ℝ)..1, (Bpoly r x : ℂ) / (u + (x : ℂ)) ^ r :=
    intervalIntegral.integral_congr fun x _ => by simp only [U, V']; ring
  have hrhs_int : ∫ x in (0 : ℝ)..1, U' x * V x =
      -((r : ℂ) / ((r + 1 : ℕ) : ℂ)) * ∫ x in (0 : ℝ)..1, (Bpoly (r + 1) x : ℂ) / (u + (x : ℂ)) ^ (r + 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [U', V]
    ring
  rw [hlhs, hrhs_int] at hibp
  have hb1 : V 1 = (bernoulli (r + 1) : ℂ) / ((r + 1 : ℕ) : ℂ) := by
    simp only [V, Bpoly_eval_one, ← bernoulli_eq_bernoulli'_of_ne_one (by omega : r + 1 ≠ 1)]
    norm_cast
  have hb0 : V 0 = (bernoulli (r + 1) : ℂ) / ((r + 1 : ℕ) : ℂ) := by
    simp only [V, Bpoly_eval_zero]
    norm_cast
  unfold K
  rw [hibp, hb1, hb0]
  simp only [U, ofReal_one, ofReal_zero, add_zero]
  field_simp
  ring

lemma gT_eq_sum_add_K (N : ℕ) {u : ℂ} (hu : 0 < u.re) :
    gT u = (∑ r ∈ Finset.Icc 1 N,
      ((bernoulli (r + 1) : ℂ) / ((r : ℂ) * ((r + 1 : ℕ) : ℂ))) *
        (1 / u ^ r - 1 / (u + 1) ^ r)) + K (N + 1) u := by
  induction N with
  | zero =>
    simp [K_one_eq_gT hu]
  | succ N ih =>
    rw [ih, K_step (by omega : 1 ≤ N + 1) hu]
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    ring

lemma sum_Icc_two_mul_of_even_zero {f : ℕ → ℂ} (heven : ∀ k : ℕ, 1 ≤ k → f (2 * k) = 0) (m : ℕ) :
    ∑ r ∈ Finset.Icc 1 (2 * m), f r = ∑ k ∈ Finset.Icc 1 m, f (2 * k - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : Finset.Icc 1 (2 * (m + 1)) = insert (2 * m + 2) (insert (2 * m + 1) (Finset.Icc 1 (2 * m))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih, h2,
      Finset.sum_insert (by simp)]
    have hz : f (2 * m + 2) = 0 := by
      simpa [mul_add] using heven (m + 1) (by omega)
    rw [hz, zero_add]
    have hidx : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [hidx]

lemma gT_eq_bernoulli_sum_add_K25 {u : ℂ} (hu : 0 < u.re) :
    gT u = (∑ k ∈ Finset.Icc 1 12,
      ((bernoulli (2 * k) : ℂ) / (2 * (k : ℂ) * (2 * (k : ℂ) - 1))) *
        (1 / u ^ (2 * k - 1) - 1 / (u + 1) ^ (2 * k - 1))) + K 25 u := by
  rw [gT_eq_sum_add_K 24 hu]
  congr 1
  have heven : ∀ k : ℕ, 1 ≤ k →
      ((bernoulli (2 * k + 1) : ℂ) / (((2 * k : ℕ) : ℂ) * (((2 * k + 1 : ℕ) : ℂ)))) *
        (1 / u ^ (2 * k) - 1 / (u + 1) ^ (2 * k)) = 0 := by
    intro k hk
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    have hgt : 1 < 2 * k + 1 := by omega
    rw [bernoulli_eq_zero_of_odd hodd hgt]
    simp
  rw [show (24 : ℕ) = 2 * 12 by rfl, sum_Icc_two_mul_of_even_zero heven 12]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  have hk1 : 2 * k - 1 + 1 = 2 * k := by omega
  rw [hk1]
  have hcast : ((2 * k - 1 : ℕ) : ℂ) = 2 * (k : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]
    push_cast
    ring
  rw [hcast]
  push_cast
  ring

lemma integral_inv_add_pow_25 {a : ℝ} (ha : 0 < a) :
    ∫ x in (0 : ℝ)..1, 1 / (a + x) ^ 25 = 1 / (24 * a ^ 24) - 1 / (24 * (a + 1) ^ 24) := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => -(1 / (24 * (a + t) ^ 24))) (1 / (a + x) ^ 25) x := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    have hax : a + x ≠ 0 := by linarith [hx.1]
    have h1 : HasDerivAt (fun t : ℝ => a + t) 1 x := by
      simpa using (hasDerivAt_id x).const_add a
    have h2 : HasDerivAt (fun t : ℝ => 24 * (a + t) ^ 24) (24 * (24 * (a + x) ^ 23 * 1)) x :=
      (h1.pow 24).const_mul 24
    have h3 := (h2.inv (by positivity)).neg
    refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [one_div])).congr_deriv ?_
    field_simp
  have hint : IntervalIntegrable (fun x : ℝ => 1 / (a + x) ^ 25) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
    refine ContinuousOn.div continuousOn_const (((continuous_const.add continuous_id).pow 25).continuousOn) ?_
    intro x hx
    exact pow_ne_zero 25 (by linarith [hx.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp only [add_zero]
  ring

lemma norm_K25_le {w : ℂ} (hw : 256 ≤ w.re) (m : ℕ) :
    ‖K 25 (w + (m : ℂ))‖ ≤
      ((25 ! : ℝ) / (25 * 24)) *
        (1 / (256 + (m : ℝ)) ^ 24 - 1 / (256 + ((m + 1 : ℕ) : ℝ)) ^ 24) := by
  have hu : 0 < (w + (m : ℂ)).re := by
    simp only [add_re, natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have ha : 0 < 256 + (m : ℝ) := by positivity
  unfold K
  rw [norm_mul, norm_neg, norm_div, norm_one, Complex.norm_natCast]
  have hint_lhs : IntervalIntegrable (fun x : ℝ => ‖(Bpoly 25 x : ℂ) / (w + (m : ℂ) + (x : ℂ)) ^ 25‖) volume 0 1 :=
    ((continuousOn_Bpoly_div_pow 25 hu).norm).intervalIntegrable_of_Icc (by norm_num)
  have hint_rhs : IntervalIntegrable (fun x : ℝ => (25 ! : ℝ) / (256 + (m : ℝ) + x) ^ 25) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
    refine ContinuousOn.div continuousOn_const (((continuous_const.add continuous_id).pow 25).continuousOn) ?_
    intro x hx
    exact pow_ne_zero 25 (by linarith [hx.1])
  have hmono : ∫ x in (0 : ℝ)..1, ‖(Bpoly 25 x : ℂ) / (w + (m : ℂ) + (x : ℂ)) ^ 25‖ ≤
      ∫ x in (0 : ℝ)..1, (25 ! : ℝ) / (256 + (m : ℝ) + x) ^ 25 := by
    refine intervalIntegral.integral_mono_on (by norm_num) hint_lhs hint_rhs ?_
    intro x hx
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hre : 256 + (m : ℝ) + x ≤ ‖w + (m : ℂ) + (x : ℂ)‖ := by
      calc 256 + (m : ℝ) + x ≤ (w + (m : ℂ) + (x : ℂ)).re := by
            simp only [add_re, natCast_re, ofReal_re]; linarith
        _ ≤ ‖w + (m : ℂ) + (x : ℂ)‖ := Complex.re_le_norm _
    have hpos : 0 < 256 + (m : ℝ) + x := by linarith [hx.1]
    have hpow : (256 + (m : ℝ) + x) ^ 25 ≤ ‖w + (m : ℂ) + (x : ℂ)‖ ^ 25 :=
      pow_le_pow_left₀ hpos.le hre 25
    exact div_le_div₀ (Nat.cast_nonneg _) (abs_Bpoly_le_factorial 25 x hx) (pow_pos hpos 25) hpow
  have hcalc_int : ∫ x in (0 : ℝ)..1, (25 ! : ℝ) / (256 + (m : ℝ) + x) ^ 25 =
      (25 ! : ℝ) * (1 / (24 * (256 + (m : ℝ)) ^ 24) - 1 / (24 * (256 + ((m + 1 : ℕ) : ℝ)) ^ 24)) := by
    have hmul : (fun x : ℝ => (25 ! : ℝ) / (256 + (m : ℝ) + x) ^ 25) =
        fun x : ℝ => (25 ! : ℝ) * (1 / (256 + (m : ℝ) + x) ^ 25) := by
      ext x; ring
    have hm1 : 256 + (m : ℝ) + 1 = 256 + ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hmul, intervalIntegral.integral_const_mul, integral_inv_add_pow_25 ha, hm1]
  have halg : (1 / (25 : ℝ)) * ((25 ! : ℝ) *
      (1 / (24 * (256 + (m : ℝ)) ^ 24) - 1 / (24 * (256 + ((m + 1 : ℕ) : ℝ)) ^ 24))) =
      ((25 ! : ℝ) / (25 * 24)) *
        (1 / (256 + (m : ℝ)) ^ 24 - 1 / (256 + ((m + 1 : ℕ) : ℝ)) ^ 24) := by
    set A : ℝ := (256 + (m : ℝ)) ^ 24
    set B : ℝ := (256 + ((m + 1 : ℕ) : ℝ)) ^ 24
    set C : ℝ := (25 ! : ℝ)
    ring
  calc (1 / (25 : ℝ)) * ‖∫ x in (0 : ℝ)..1, (Bpoly 25 x : ℂ) / (w + (m : ℂ) + (x : ℂ)) ^ 25‖
      ≤ (1 / (25 : ℝ)) * ∫ x in (0 : ℝ)..1, ‖(Bpoly 25 x : ℂ) / (w + (m : ℂ) + (x : ℂ)) ^ 25‖ :=
        mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm (by norm_num)) (by positivity)
    _ ≤ (1 / (25 : ℝ)) * ∫ x in (0 : ℝ)..1, (25 ! : ℝ) / (256 + (m : ℝ) + x) ^ 25 :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = ((25 ! : ℝ) / (25 * 24)) *
          (1 / (256 + (m : ℝ)) ^ 24 - 1 / (256 + ((m + 1 : ℕ) : ℝ)) ^ 24) := by
        rw [hcalc_int]; exact halg

lemma hasSum_telescope_24 :
    HasSum (fun m : ℕ => ((25 ! : ℝ) / (25 * 24)) *
      (1 / (256 + (m : ℝ)) ^ 24 - 1 / (256 + ((m + 1 : ℕ) : ℝ)) ^ 24))
      (((25 ! : ℝ) / (25 * 24)) * (1 / (256 : ℝ) ^ 24)) := by
  have hnonneg : ∀ m : ℕ, 0 ≤ ((25 ! : ℝ) / (25 * 24)) *
      (1 / (256 + (m : ℝ)) ^ 24 - 1 / (256 + ((m + 1 : ℕ) : ℝ)) ^ 24) := by
    intro m
    refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
    refine one_div_le_one_div_of_le (by positivity) ?_
    refine pow_le_pow_left₀ (by positivity) ?_ 24
    push_cast; linarith
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hsum : ∀ n : ℕ,
      ∑ m ∈ Finset.range n, ((25 ! : ℝ) / (25 * 24)) *
        (1 / (256 + (m : ℝ)) ^ 24 - 1 / (256 + ((m + 1 : ℕ) : ℝ)) ^ 24) =
      ((25 ! : ℝ) / (25 * 24)) * (1 / (256 : ℝ) ^ 24 - 1 / (256 + (n : ℝ)) ^ 24) := by
    intro n
    rw [← Finset.mul_sum, Finset.sum_range_sub' (fun m : ℕ => 1 / (256 + (m : ℝ)) ^ 24) n]
    simp
  simp_rw [hsum]
  have hlim : Tendsto (fun n : ℕ => 1 / (256 + (n : ℝ)) ^ 24) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (256 + (n : ℝ)) ^ 24) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 24 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds |>.congr fun n => add_comm _ _)
    exact tendsto_const_nhds.div_atTop h1
  simpa using (tendsto_const_nhds.sub hlim).const_mul ((25 ! : ℝ) / (25 * 24))

lemma summable_norm_K25 {w : ℂ} (hw : 256 ≤ w.re) :
    Summable (fun m : ℕ => ‖K 25 (w + (m : ℂ))‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_K25_le hw) hasSum_telescope_24.summable

lemma norm_tsum_K25_le {w : ℂ} (hw : 256 ≤ w.re) :
    ‖∑' m : ℕ, K 25 (w + (m : ℂ))‖ ≤ 1 / 2 ^ 115 := by
  have hsn := summable_norm_K25 hw
  have h1 : ‖∑' m : ℕ, K 25 (w + (m : ℂ))‖ ≤ ∑' m : ℕ, ‖K 25 (w + (m : ℂ))‖ :=
    norm_tsum_le_tsum_norm hsn
  have h2 : ∑' m : ℕ, ‖K 25 (w + (m : ℂ))‖ ≤ ((25 ! : ℝ) / (25 * 24)) * (1 / (256 : ℝ) ^ 24) := by
    rw [← hasSum_telescope_24.tsum_eq]
    exact hsn.tsum_le_tsum (norm_K25_le hw) hasSum_telescope_24.summable
  have h3 : ((25 ! : ℝ) / (25 * 24)) * (1 / (256 : ℝ) ^ 24) ≤ 1 / 2 ^ 115 := by
    norm_num [Nat.factorial]
  linarith

lemma tendsto_inv_add_pow {w : ℂ} (hw : 0 < w.re) {p : ℕ} (hp : 1 ≤ p) :
    Tendsto (fun n : ℕ => 1 / (w + (n : ℂ)) ^ p) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [norm_div, norm_one, norm_pow]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hre : (n : ℝ) ≤ ‖w + (n : ℂ)‖ := by
    calc (n : ℝ) ≤ w.re + (n : ℝ) := by linarith
      _ = (w + (n : ℂ)).re := by simp
      _ ≤ ‖w + (n : ℂ)‖ := Complex.re_le_norm _
  have h1 : 1 ≤ ‖w + (n : ℂ)‖ := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hpow : (n : ℝ) ≤ ‖w + (n : ℂ)‖ ^ p := by
    calc (n : ℝ) ≤ ‖w + (n : ℂ)‖ := hre
      _ = ‖w + (n : ℂ)‖ ^ 1 := (pow_one _).symm
      _ ≤ ‖w + (n : ℂ)‖ ^ p := pow_le_pow_right₀ h1 hp
  exact one_div_le_one_div_of_le hn_pos hpow

lemma tendsto_sum_gT {w : ℂ} (hw : 256 ≤ w.re) :
    Tendsto (fun n : ℕ => ∑ m ∈ Finset.range n, gT (w + (m : ℂ))) atTop
      (𝓝 ((∑ k ∈ Finset.Icc 1 12,
        (bernoulli (2 * k) : ℂ) / (2 * (k : ℂ) * (2 * (k : ℂ) - 1) * w ^ (2 * k - 1))) +
        ∑' m : ℕ, K 25 (w + (m : ℂ)))) := by
  have hw0 : 0 < w.re := by linarith
  have hsum_eq : ∀ n : ℕ,
      ∑ m ∈ Finset.range n, gT (w + (m : ℂ)) =
        (∑ k ∈ Finset.Icc 1 12,
          ((bernoulli (2 * k) : ℂ) / (2 * (k : ℂ) * (2 * (k : ℂ) - 1))) *
            (1 / w ^ (2 * k - 1) - 1 / (w + (n : ℂ)) ^ (2 * k - 1))) +
        ∑ m ∈ Finset.range n, K 25 (w + (m : ℂ)) := by
    intro n
    have hstep : ∀ m ∈ Finset.range n, gT (w + (m : ℂ)) =
        (∑ k ∈ Finset.Icc 1 12,
          ((bernoulli (2 * k) : ℂ) / (2 * (k : ℂ) * (2 * (k : ℂ) - 1))) *
            (1 / (w + (m : ℂ)) ^ (2 * k - 1) - 1 / (w + ((m + 1 : ℕ) : ℂ)) ^ (2 * k - 1))) +
        K 25 (w + (m : ℂ)) := by
      intro m _
      have hm : 0 < (w + (m : ℂ)).re := by
        simp only [add_re, natCast_re]
        linarith [Nat.cast_nonneg (α := ℝ) m]
      simpa [Nat.cast_add, add_assoc] using gT_eq_bernoulli_sum_add_K25 hm
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum,
      Finset.sum_range_sub' (fun m : ℕ => 1 / (w + (m : ℂ)) ^ (2 * k - 1)) n]
    simp
  simp_rw [hsum_eq]
  have h1 : Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 1 12,
      ((bernoulli (2 * k) : ℂ) / (2 * (k : ℂ) * (2 * (k : ℂ) - 1))) *
        (1 / w ^ (2 * k - 1) - 1 / (w + (n : ℂ)) ^ (2 * k - 1))) atTop
      (𝓝 (∑ k ∈ Finset.Icc 1 12,
        (bernoulli (2 * k) : ℂ) / (2 * (k : ℂ) * (2 * (k : ℂ) - 1) * w ^ (2 * k - 1)))) := by
    refine tendsto_finsetSum _ fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hlim := tendsto_inv_add_pow hw0 (p := 2 * k - 1) (by omega)
    have hlim2 := ((tendsto_const_nhds (x := 1 / w ^ (2 * k - 1))).sub hlim).const_mul
      ((bernoulli (2 * k) : ℂ) / (2 * (k : ℂ) * (2 * (k : ℂ) - 1)))
    have hval : (bernoulli (2 * k) : ℂ) / (2 * (k : ℂ) * (2 * (k : ℂ) - 1)) * (1 / w ^ (2 * k - 1) - 0) =
        (bernoulli (2 * k) : ℂ) / (2 * (k : ℂ) * (2 * (k : ℂ) - 1) * w ^ (2 * k - 1)) := by
      rw [sub_zero, mul_one_div, div_div]
    rwa [hval] at hlim2
  have h2 : Tendsto (fun n : ℕ => ∑ m ∈ Finset.range n, K 25 (w + (m : ℂ))) atTop
      (𝓝 (∑' m : ℕ, K 25 (w + (m : ℂ)))) :=
    ((summable_norm_K25 hw).of_norm).hasSum.tendsto_sum_nat
  exact h1.add h2

lemma tendsto_log_factorial :
    Tendsto (fun n : ℕ => Real.log (n ! : ℝ) - ((n : ℝ) + 1 / 2) * Real.log (n : ℝ) + (n : ℝ))
      atTop (𝓝 (Real.log (2 * Real.pi) / 2)) := by
  have hst := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hsqrt_pos : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hlog : Tendsto (fun n : ℕ => Real.log (Stirling.stirlingSeq n) + Real.log 2 / 2)
      atTop (𝓝 (Real.log (√Real.pi) + Real.log 2 / 2)) :=
    ((Real.continuousAt_log hsqrt_pos.ne').tendsto.comp hst).add tendsto_const_nhds
  have htarget : Real.log (√Real.pi) + Real.log 2 / 2 = Real.log (2 * Real.pi) / 2 := by
    rw [Real.log_sqrt Real.pi_pos.le, Real.log_mul (by norm_num) Real.pi_pos.ne']
    ring
  rw [htarget] at hlog
  refine hlog.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hden_pos : (0 : ℝ) < (n : ℝ) / Real.exp 1 := by positivity
  unfold Stirling.stirlingSeq
  rw [Real.log_div hfac_pos.ne' (by positivity)]
  rw [Real.log_mul (Real.sqrt_pos.mpr h2n_pos).ne' (pow_pos hden_pos n).ne']
  rw [Real.log_sqrt h2n_pos.le, Real.log_mul (by norm_num) hn_pos.ne']
  rw [Real.log_pow, Real.log_div hn_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
  ring

lemma tendsto_log_shift {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun n : ℕ => (w + (n : ℂ) + 1 / 2) * (Complex.log (w + (n : ℂ)) - (Real.log (n : ℝ) : ℂ)))
      atTop (𝓝 w) := by
  have hw0 : w ≠ 0 := by
    intro h; rw [h] at hw; simp at hw
  have hu : Tendsto (fun n : ℕ => w / (n : ℂ)) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_const_div_atTop_nhds_zero_nat w, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_ne_zero hw0 (Nat.cast_ne_zero.mpr (by omega))
  have hd : HasDerivAt Complex.log 1 1 := by
    simpa using Complex.hasDerivAt_log (by simp : (1 : ℂ) ∈ Complex.slitPlane)
  have hslope := hd.tendsto_slope_zero.comp hu
  have hfac : Tendsto (fun n : ℕ => w + w * (w + 1 / 2) / (n : ℂ)) atTop (𝓝 w) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (w * (w + 1 / 2))).const_add w
  have hprod := hfac.mul hslope
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hwn_ne : w + (n : ℂ) ≠ 0 := by
    simpa using add_ofReal_ne_zero hw (Nat.cast_nonneg n)
  have h1_ne : 1 + w / (n : ℂ) ≠ 0 := by
    intro h
    apply hwn_ne
    have : w + (n : ℂ) = (n : ℂ) * (1 + w / (n : ℂ)) := by field_simp; ring
    rw [this, h, mul_zero]
  have hsplit : Complex.log (w + (n : ℂ)) = (Real.log (n : ℝ) : ℂ) + Complex.log (1 + w / (n : ℂ)) := by
    rw [← Complex.log_ofReal_mul hn_pos h1_ne]
    congr 1
    push_cast
    field_simp
    ring
  simp only [Function.comp_apply, Complex.log_one, sub_zero, smul_eq_mul, hsplit, add_sub_cancel_left]
  field_simp
  ring

lemma sum_gT_eq {w : ℂ} (n : ℕ) :
    ∑ m ∈ Finset.range n, gT (w + (m : ℂ)) =
      (w + (n : ℂ) - 1 / 2) * Complex.log (w + (n : ℂ)) - (w - 1 / 2) * Complex.log w -
        (∑ m ∈ Finset.range n, Complex.log (w + (m : ℂ))) - (n : ℂ) := by
  have hterm : ∀ m : ℕ, gT (w + (m : ℂ)) =
      ((w + ((m + 1 : ℕ) : ℂ) - 1 / 2) * Complex.log (w + ((m + 1 : ℕ) : ℂ)) -
        (w + (m : ℂ) - 1 / 2) * Complex.log (w + (m : ℂ))) -
      Complex.log (w + (m : ℂ)) - 1 := by
    intro m
    unfold gT
    push_cast
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_range_sub (fun m : ℕ => (w + (m : ℂ) - 1 / 2) * Complex.log (w + (m : ℂ))) n]
  simp

lemma GammaSeq_eq_exp {w : ℂ} (hw : 0 < w.re) {n : ℕ} (hn : 1 ≤ n) :
    Complex.GammaSeq w n =
      Complex.exp ((w - 1 / 2) * Complex.log w + (∑ m ∈ Finset.range n, gT (w + (m : ℂ))) +
        ((Real.log (n ! : ℝ) - ((n : ℝ) + 1 / 2) * Real.log (n : ℝ) + (n : ℝ) : ℝ) : ℂ) -
        (w + (n : ℂ) + 1 / 2) * (Complex.log (w + (n : ℂ)) - (Real.log (n : ℝ) : ℂ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  unfold Complex.GammaSeq
  have h1 : (n : ℂ) ^ w = Complex.exp ((Real.log (n : ℝ) : ℂ) * w) := by
    rw [Complex.cpow_def_of_ne_zero hn_ne, ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
  have h2 : (n ! : ℂ) = Complex.exp ((Real.log (n ! : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hfac_pos]
    simp
  have h3 : ∏ j ∈ Finset.range (n + 1), (w + (j : ℂ)) =
      Complex.exp (∑ j ∈ Finset.range (n + 1), Complex.log (w + (j : ℂ))) := by
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact (Complex.exp_log (by simpa using add_ofReal_ne_zero hw (Nat.cast_nonneg j))).symm
  rw [h1, h2, h3, ← Complex.exp_add, ← Complex.exp_sub]
  congr 1
  rw [Finset.sum_range_succ, sum_gT_eq]
  push_cast
  ring

lemma Gamma_eq_exp_stirling25 {w : ℂ} (hw : 256 ≤ w.re) :
    Complex.Gamma w =
      Complex.exp ((w - 1 / 2) * Complex.log w - w + ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) +
        (∑ k ∈ Finset.Icc 1 12,
          (bernoulli (2 * k) : ℂ) / (2 * (k : ℂ) * (2 * (k : ℂ) - 1) * w ^ (2 * k - 1))) +
        ∑' m : ℕ, K 25 (w + (m : ℂ))) := by
  have hw0 : 0 < w.re := by linarith
  have hE : Tendsto (fun n : ℕ =>
      (w - 1 / 2) * Complex.log w + (∑ m ∈ Finset.range n, gT (w + (m : ℂ))) +
        ((Real.log (n ! : ℝ) - ((n : ℝ) + 1 / 2) * Real.log (n : ℝ) + (n : ℝ) : ℝ) : ℂ) -
        (w + (n : ℂ) + 1 / 2) * (Complex.log (w + (n : ℂ)) - (Real.log (n : ℝ) : ℂ))) atTop
      (𝓝 ((w - 1 / 2) * Complex.log w +
        ((∑ k ∈ Finset.Icc 1 12,
          (bernoulli (2 * k) : ℂ) / (2 * (k : ℂ) * (2 * (k : ℂ) - 1) * w ^ (2 * k - 1))) +
          ∑' m : ℕ, K 25 (w + (m : ℂ))) +
        ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) - w)) :=
    (((tendsto_const_nhds.add (tendsto_sum_gT hw)).add
      ((Complex.continuous_ofReal.tendsto _).comp tendsto_log_factorial)).sub
      (tendsto_log_shift hw0))
  have hG : Tendsto (Complex.GammaSeq w) atTop
      (𝓝 (Complex.exp ((w - 1 / 2) * Complex.log w +
        ((∑ k ∈ Finset.Icc 1 12,
          (bernoulli (2 * k) : ℂ) / (2 * (k : ℂ) * (2 * (k : ℂ) - 1) * w ^ (2 * k - 1))) +
          ∑' m : ℕ, K 25 (w + (m : ℂ))) +
        ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) - w))) := by
    refine ((Complex.continuous_exp.tendsto _).comp hE).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (GammaSeq_eq_exp hw0 hn).symm
  rw [tendsto_nhds_unique (Complex.GammaSeq_tendsto_Gamma w) hG]
  congr 1
  ring

lemma Gamma_add_nat_eq_prod {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    Complex.Gamma (z + (n : ℂ)) = (∏ j ∈ Finset.range n, (z + (j : ℂ))) * Complex.Gamma z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hne : z + (n : ℂ) ≠ 0 := by simpa using add_ofReal_ne_zero hz (Nat.cast_nonneg n)
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ hne, ih, Finset.prod_range_succ]
    ring

lemma Gammaℝ_conj (s : ℂ) :
    Complex.Gammaℝ (starRingEnd ℂ s) = starRingEnd ℂ (Complex.Gammaℝ s) := by
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, map_mul]
  congr 1
  · have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    rw [Complex.cpow_def_of_ne_zero hpi, Complex.cpow_def_of_ne_zero hpi, ← Complex.exp_conj]
    congr 1
    rw [← Complex.ofReal_log Real.pi_pos.le, map_mul, Complex.conj_ofReal]
    simp [map_div₀, map_neg, map_ofNat]
  · rw [← Complex.Gamma_conj]
    simp [map_div₀, map_ofNat]

lemma norm_exp_I_sub_exp_I_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have hd : ∀ x ∈ Set.uIcc b a,
      HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
        (Complex.I * Complex.exp ((x : ℂ) * Complex.I)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) (1 * Complex.I) x :=
      (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const Complex.I
    simpa [mul_comm] using h1.cexp
  have hftc : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      ∫ x in b..a, Complex.I * Complex.exp ((x : ℂ) * Complex.I) := by
    symm
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul ((Complex.continuous_ofReal.mul continuous_const).cexp)).intervalIntegrable b a)
  rw [hftc]
  have hbound : ∀ x ∈ Set.uIoc b a, ‖Complex.I * Complex.exp ((x : ℂ) * Complex.I)‖ ≤ 1 := by
    intro x _
    rw [norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

end Erdos402StirlingH2

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2
  dsimp only
  intro t _ _
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  set z : ℂ := s / 2
  set w : ℂ := z + 256
  set L : ℂ := (w - 1 / 2) * Complex.log w - w - (Real.log Real.pi : ℂ) * z -
    (∑ j ∈ Finset.range 256, Complex.log (z + (j : ℂ))) +
    ∑ k ∈ Finset.Icc 1 12, (bernoulli (2 * k) : ℂ) /
      (2 * (k : ℂ) * (2 * (k : ℂ) - 1) * w ^ (2 * k - 1))
  set R : ℂ := ∑' m : ℕ, Erdos402StirlingH2.K 25 (w + (m : ℂ))
  set E : ℂ := L + ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) + R
  have hz_re : 0 < z.re := by
    simp only [z, s]
    norm_num
  have hw_re : 256 ≤ w.re := by
    simp only [w, z, s]
    norm_num
  have hGamma_w : Complex.Gamma w =
      Complex.exp ((w - 1 / 2) * Complex.log w - w + ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) +
        (∑ k ∈ Finset.Icc 1 12,
          (bernoulli (2 * k) : ℂ) / (2 * (k : ℂ) * (2 * (k : ℂ) - 1) * w ^ (2 * k - 1))) + R) :=
    Erdos402StirlingH2.Gamma_eq_exp_stirling25 hw_re
  have hshift : Complex.Gamma w =
      Complex.exp (∑ j ∈ Finset.range 256, Complex.log (z + (j : ℂ))) * Complex.Gamma z := by
    have h1 := Erdos402StirlingH2.Gamma_add_nat_eq_prod hz_re 256
    have hw_eq : z + ((256 : ℕ) : ℂ) = w := by simp [w]
    rw [hw_eq] at h1
    rw [h1, Complex.exp_sum]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    exact (Complex.exp_log (by simpa using Erdos402StirlingH2.add_ofReal_ne_zero hz_re (Nat.cast_nonneg j))).symm
  have hGamma_z : Complex.Gamma z =
      Complex.exp (-(∑ j ∈ Finset.range 256, Complex.log (z + (j : ℂ)))) * Complex.Gamma w := by
    rw [hshift, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  have hGammaR : Complex.Gammaℝ s = Complex.exp E := by
    rw [Complex.Gammaℝ_def]
    have hpi : (Real.pi : ℂ) ^ (-s / 2) = Complex.exp (-(Real.log Real.pi : ℂ) * z) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'),
        ← Complex.ofReal_log Real.pi_pos.le]
      congr 1
      simp only [z]
      ring
    change (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma z = Complex.exp E
    rw [hpi, hGamma_z, hGamma_w, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [E, L]
    ring
  have h1s : 1 - s = starRingEnd ℂ s := by
    apply Complex.ext
    · simp [s]; norm_num
    · simp [s]
  have hratio : Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s =
      Complex.exp ((-2 : ℂ) * (E.im : ℂ) * Complex.I) := by
    rw [h1s, Erdos402StirlingH2.Gammaℝ_conj, hGammaR, ← Complex.exp_conj, ← Complex.exp_sub]
    congr 1
    apply Complex.ext
    · simp
    · simp; ring
  rw [hratio]
  have hC : Complex.exp ((-2 : ℂ) * (L.im : ℂ) * Complex.I) =
      Complex.exp ((((-2 : ℝ) * L.im : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring_nf
  have hEexp : Complex.exp ((-2 : ℂ) * (E.im : ℂ) * Complex.I) =
      Complex.exp ((((-2 : ℝ) * E.im : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring_nf
  rw [hC, hEexp]
  have hEim : E.im = L.im + R.im := by
    simp [E]
  calc ‖Complex.exp ((((-2 : ℝ) * L.im : ℝ) : ℂ) * Complex.I) -
        Complex.exp ((((-2 : ℝ) * E.im : ℝ) : ℂ) * Complex.I)‖
      ≤ |(-2 : ℝ) * L.im - (-2 : ℝ) * E.im| :=
        Erdos402StirlingH2.norm_exp_I_sub_exp_I_le _ _
    _ = 2 * |R.im| := by
        rw [hEim, show (-2 : ℝ) * L.im - (-2 : ℝ) * (L.im + R.im) = 2 * R.im by ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ 2 * ‖R‖ := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm R) (by norm_num)
    _ ≤ 2 * (1 / 2 ^ 115) := mul_le_mul_of_nonneg_left (Erdos402StirlingH2.norm_tsum_K25_le hw_re) (by norm_num)
    _ = 1 / 2 ^ 114 := by norm_num
