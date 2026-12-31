import OMAReductions.R_oeis_a351509_R1
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Analytic
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# The analytic germ of the OEIS A351509 square-root iteration

The exact quadratic error identity yields a locally uniform limit on the small
disk. Taylor coefficients commute with this limit and agree with the
stabilised coefficients in the landed reduction by minimumnz.

Source: Paul D. Hanna, OEIS A351509, https://oeis.org/A351509
Credit: AI agents by Baris Ari
-/

noncomputable section

namespace A351509Bridge

open Complex Metric PowerSeries
open Filter hiding map
open scoped Topology

def disk := ball (0 : ℂ) (1 / 32)

theorem nh : disk ∈ 𝓝 0 := ball_mem_nhds _ (by norm_num)

/-- The rescaled square-root iterates in the variable `x = t / 4`, starting from zero. -/
def q (x : ℂ) : ℕ → ℂ := Nat.rec 0 fun _ v => (1 + 4 * x * (v - 1)) ^ ((1 : ℂ) / 2)

theorem q_sq (x : ℂ) (n : ℕ) : q x (n + 1) ^ 2 = 1 - 4 * x * (1 - q x n) := by
  show ((1 + 4 * x * (q x n - 1)) ^ ((1 : ℂ) / 2)) ^ 2 = _
  rw [one_div, cpow_ofNat_inv_pow]
  ring

theorem den (x : ℂ) (n : ℕ) : 1 ≤ ‖1 + q x (n + 1)‖ := by
  refine le_trans ?_ (re_le_norm _)
  show 1 ≤ 1 + ((1 + 4 * x * (q x n - 1)) ^ ((1 : ℂ) / 2)).re
  rw [one_div, cpow_inv_two_re]
  exact le_add_of_nonneg_right (Real.sqrt_nonneg _)

theorem den0 (x : ℂ) (n : ℕ) : 1 + q x (n + 1) ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (den x n))

/-- The regularised errors, with the pole at zero removed. -/
def W : ℕ → ℂ → ℂ
  | 0, _ => 1
  | n + 1, x => 2 * W n x / (1 + q x (n + 1))

theorem W_le (x : ℂ) (n : ℕ) : ‖W n x‖ ≤ 2 ^ n := by
  induction n with
  | zero => simp [W]
  | succ n ih =>
    rw [W, norm_div, norm_mul, Complex.norm_ofNat, pow_succ']
    exact (div_le_self (by positivity) (den x n)).trans (by gcongr)

theorem factor (x : ℂ) (n : ℕ) : 1 - q x n = (2 * x) ^ n * W n x := by
  induction n with
  | zero => simp [W, q]
  | succ n ih =>
    rw [W, ← mul_div_assoc, eq_div_iff (den0 x n), pow_succ]
    linear_combination 4 * x * ih - q_sq x n

theorem err (x : ℂ) (n : ℕ) : ‖1 - q x n‖ ≤ (4 * ‖x‖) ^ n := by
  rw [factor, norm_mul, norm_pow]
  refine (mul_le_mul_of_nonneg_left (W_le x n) (by positivity)).trans_eq ?_
  rw [← mul_pow, norm_mul, Complex.norm_ofNat]
  ring

theorem q_diff (n : ℕ) : DifferentiableOn ℂ (q · n) disk := by
  induction n with
  | zero => exact differentiableOn_const 0
  | succ n ih =>
    refine (((differentiableOn_id.const_mul 4).mul (ih.sub_const 1)).const_add 1).cpow_const
      fun x hx => mem_slitPlane_of_norm_lt_one ?_
    have h : ‖x‖ < 1 / 32 := mem_ball_zero_iff.1 hx
    rw [Pi.mul_apply, norm_mul, norm_sub_rev]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (by simp; linarith)
      ((err x n).trans (pow_le_one₀ (by positivity) (by linarith)))

theorem W_diff (n : ℕ) : DifferentiableOn ℂ (W n) disk := by
  induction n with
  | zero => exact differentiableOn_const 1
  | succ n ih => exact (ih.const_mul 2).div ((q_diff _).const_add 1) fun x _ => den0 x n

theorem W_lim : ∃ L, TendstoLocallyUniformlyOn W L atTop disk := by
  have h := tendstoUniformlyOn_tsum_nat (f := fun n x => W (n + 1) x - W n x) (s := disk)
    ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
      (by norm_num))) fun n x hx => ?_
  · exact ⟨_, (((uniformContinuous_add_right (1 : ℂ)).comp_tendstoUniformlyOn h).congr (.of_forall fun N x _ =>
      (congrArg (· + 1) (Finset.sum_range_sub (W · x) N)).trans (sub_add_cancel _ _))).tendstoLocallyUniformlyOn⟩
  · have hx : ‖x‖ < 1 / 32 := mem_ball_zero_iff.1 hx
    have e : W (n + 1) x - W n x = (1 - q x (n + 1)) * W (n + 1) x / 2 := by
      have : W (n + 1) x * (1 + q x (n + 1)) = 2 * W n x := div_mul_cancel₀ _ (den0 x n)
      linear_combination this / 2
    rw [e, norm_div, norm_mul, Complex.norm_ofNat]
    refine (half_le_self (by positivity)).trans ?_
    calc _ ≤ (4 * ‖x‖) ^ (n + 1) * 2 ^ (n + 1) := by gcongr; exacts [err _ _, W_le _ _]
      _ ≤ _ := by rw [← mul_pow]; gcongr; linarith

theorem deriv_lim {G : ℕ → ℂ → ℂ} {L : ℂ → ℂ} (h : TendstoLocallyUniformlyOn G L atTop disk)
    (ha : ∀ n, DifferentiableOn ℂ (G n) disk) (m : ℕ) :
    Tendsto (fun n => deriv^[m] (G n) 0) atTop (𝓝 (deriv^[m] L 0)) := by
  induction m generalizing G L with
  | zero => exact h.tendsto_at (mem_of_mem_nhds nh)
  | succ m ih => exact ih (h.deriv (.of_forall ha) isOpen_ball) fun n => (ha n).deriv isOpen_ball

/-- The Taylor series at the origin. -/
def T (f : ℂ → ℂ) : PowerSeries ℂ := .mk fun n => iteratedDeriv n f 0 / n.factorial

theorem T_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    T (fun x => f x * g x) = T f * T g := by
  ext n
  simp only [T, coeff_mk, coeff_mul, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt,
    Finset.sum_div, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.cast_choose ℂ (Finset.mem_range_succ_iff.1 hi)]
  field_simp [Nat.factorial_ne_zero]

theorem T_sub (f : ℂ → ℂ) : T (fun x => 1 - f x) = 1 - T f := by
  ext n
  cases n <;> simp [T, iteratedDeriv_const_sub, iteratedDeriv_neg, neg_div]

theorem T_smul (c : ℂ) (f : ℂ → ℂ) : T (fun x => c * f x) = C c * T f := by
  ext n
  simp [T, mul_div_assoc]

theorem T_pow (m : ℕ) : T (fun x => x ^ m) = X ^ m := by
  ext n
  rw [T, coeff_mk, iteratedDeriv_fun_pow_zero, coeff_X_pow]
  split <;> simp_all [eq_comm, Nat.factorial_ne_zero]

theorem q_an (n : ℕ) : AnalyticAt ℂ (q · n) 0 := (q_diff n).analyticAt nh

theorem T_sq (n : ℕ) : T (q · (n + 1)) ^ 2 = 1 - 4 * X * (1 - T (q · n)) := by
  have := q_an n
  have h : (fun x => q x (n + 1) * q x (n + 1)) = fun x => 1 - x ^ 1 * (4 * (1 - q x n)) :=
    funext fun x => by rw [← sq, q_sq]; ring
  rw [sq, ← T_mul (q_an _) (q_an _), h, T_sub, T_mul, T_pow, T_smul, T_sub, map_ofNat]
  · ring
  all_goals fun_prop

theorem step {n : ℕ} {p a : PowerSeries ℚ} (hp : coeff 0 p = 1)
    (h : p ^ 2 * (1 - 4 * X + 4 * X * a) = 1) (ha : T (q · n) = map (Rat.castHom ℂ) a) :
    T (q · (n + 1)) * map (Rat.castHom ℂ) p = 1 := by
  have h' := congrArg (map (Rat.castHom ℂ)) h
  simp only [map_mul, map_pow, map_add, map_sub, map_one, map_ofNat, PowerSeries.map_X, ← ha] at h'
  refine (sq_eq_one_iff.1 (show _ ^ 2 = 1 by rw [mul_pow, T_sq]; linear_combination h')).resolve_right
    fun e => ?_
  have := congrArg (constantCoeff (R := ℂ)) e
  rw [map_mul, ← coeff_zero_eq_constantCoeff_apply (map _ p), coeff_map, hp] at this
  norm_num [T, q] at this

theorem key (P : ℕ → PowerSeries ℚ) (hP : OMA.S_oeis_a351509.IsP P) (n : ℕ) :
    T (q · (n + 1)) * map (Rat.castHom ℂ) (P (n + 1)) = 1 := by
  have c (k : ℕ) : coeff 0 (P (k + 1)) = 1 := by
    cases k
    exacts [hP.1.1, (hP.2 _ (Nat.succ_pos _)).1]
  induction n with
  | zero =>
    refine step (a := 0) (c 0) (by simpa using hP.1.2) ?_
    ext k
    simp [T, q]
  | succ n ih =>
    refine step (c _) (hP.2 _ (Nat.succ_pos _)).2 (left_inv_eq_right_inv ih ?_)
    rw [← map_mul, PowerSeries.mul_inv_cancel _ (by simp [← coeff_zero_eq_constantCoeff_apply, c]), map_one]

theorem formal {k m : ℕ} (hm : m < k) {r p w : PowerSeries ℂ} (h₁ : r * p = 1)
    (h₂ : 1 - r = X ^ k * w) : coeff (m + k) p = coeff m w := by
  have e : p = 1 + X ^ k * (w + X ^ k * (w ^ 2 * p)) := by
    linear_combination (1 + X ^ k * w) * h₁ + (1 + X ^ k * w) * p * h₂
  rw [e, map_add, coeff_one, if_neg (by omega), zero_add, coeff_X_pow_mul, map_add,
    coeff_X_pow_mul', if_neg (by omega), add_zero]

theorem coeff_W (P : ℕ → PowerSeries ℚ) (hP : OMA.S_oeis_a351509.IsP P) {m n : ℕ}
    (h : m < n + 1) :
    coeff m (T (W (n + 1))) = ((coeff (m + (n + 1)) (P (n + 1)) / 2 ^ (n + 1) : ℚ) : ℂ) := by
  have e : (fun x => 1 - q x (n + 1)) = fun x => x ^ (n + 1) * (2 ^ (n + 1) * W (n + 1) x) :=
    funext fun x => by rw [factor, mul_pow]; ring
  have := (W_diff (n + 1)).analyticAt nh
  have := formal h (key P hP n) (w := C (2 ^ (n + 1)) * T (W (n + 1))) (by
    rw [← T_sub, e, T_mul, T_pow, T_smul]
    all_goals fun_prop)
  rw [coeff_map, eq_ratCast, coeff_C_mul] at this
  simp [this]

/-- Locally uniform convergence identifies the analytic germ with the stabilised coefficients. -/
theorem checked_bridge : OMA.R_oeis_a351509_R1.H1 := by
  intro P hP t ht0 ht
  obtain ⟨x, rfl⟩ : ∃ x, t = 4 * x := ⟨t / 4, by ring⟩
  rw [norm_mul, Complex.norm_ofNat] at ht0 ht
  have hx : x ∈ disk := mem_ball_zero_iff.2 (by linarith)
  obtain ⟨L, hL⟩ := W_lim
  obtain ⟨b, hb⟩ := OMA.R_oeis_a351509_R1.actual_stabilization P hP
  have hc (m : ℕ) : coeff m (T L) = b m := by
    have h : Tendsto (fun k => coeff m (T (W k))) atTop (𝓝 (coeff m (T L))) := by
      simpa [T, iteratedDeriv_eq_iterate] using (deriv_lim hL W_diff m).div_const (m.factorial : ℂ)
    refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop m] with k hk
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    rw [coeff_W P hP hk, hb m _ hk]
  refine ⟨L x, ?_, ?_⟩
  · refine (hasSum_taylorSeries_on_ball (hL.differentiableOn (.of_forall W_diff) isOpen_ball)
      hx).congr_fun fun m => ?_
    rw [hb m (m + 1) m.lt_succ_self, ← hc, T, coeff_mk]
    simp [mul_pow]
    field_simp
  · have hq : Tendsto (q x) atTop (𝓝 1) :=
      tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ => norm_nonneg _)
        (fun k => (norm_sub_rev _ _).trans_le (err x k))
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by linarith))
    have h := (hL.tendsto_at hx).div hq one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [hq.eventually_ne one_ne_zero] with k hk
    show W k x / q x k = ((q x k)⁻¹ - 1) / (4 * x / 2) ^ k
    have : x ≠ 0 := norm_pos_iff.1 (by linarith)
    rw [show (q x k)⁻¹ - 1 = (1 - q x k) / q x k by field_simp, factor,
      show 4 * x / 2 = 2 * x by ring]
    field_simp

end A351509Bridge

end

/-- OEIS A351509's stabilised coefficients define the local analytic limit. -/
theorem OMA.solution : OMA.R_oeis_a351509_R1.H1 := A351509Bridge.checked_bridge
