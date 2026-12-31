import OMAReductions.R_finance_skewed_cauchy_diversification_order_R1
import Mathlib

-- Credit: @PythonProgrammer77
-- Incorporates the verified reduction glue from
-- reductions/finance-skewed-cauchy-diversification-order.R1.H3.R1.lean (@JasonZhu314).
-- Source: https://arxiv.org/abs/2505.01739 (Section 4)
-- Source: https://arxiv.org/abs/2612.06573 (Sections 1 and 5)

/-! ## Part 1: Complex contour shift and regularity -/
section

namespace FSC

open MeasureTheory Filter Topology Real Set Complex
open scoped Real

noncomputable def c0 : ℝ := 2 / Real.pi

noncomputable def F (β y : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-t) * Real.cos (y * t) * Real.cos ((2 * β / Real.pi) * t * Real.log t)

noncomputable def F' (β y : ℝ) : ℝ :=
  - ∫ t in Ioi (0 : ℝ), t * Real.exp (-t) * Real.sin (y * t) * Real.cos ((2 * β / Real.pi) * t * Real.log t)

noncomputable def Phi (β y : ℝ) : ℝ :=
  2 * F β y + y * F' β y

noncomputable def hfun (β y : ℝ) : ℝ :=
  y ^ 2 * F β y

noncomputable def Vfun (β r : ℝ) : ℝ :=
  Real.sin r * Real.cos (β * r) * Real.cosh ((2 * β / Real.pi) * r * Real.log (1 / r)) +
  Real.cos r * Real.sin (β * r) * Real.sinh ((2 * β / Real.pi) * r * Real.log (1 / r))

noncomputable def gC (β y : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((Complex.I * (y : ℂ) - 1) * z) *
    Complex.cos (((2 * β / Real.pi : ℝ) : ℂ) * z * Complex.log z)

noncomputable def gC' (β y : ℝ) (z : ℂ) : ℂ :=
  (Complex.I * z) * gC β y z

noncomputable def CF (H : ℝ) : ℝ :=
  Real.exp ((2 / Real.pi) * (H * Real.log H + H)) / (1 - 1 / Real.pi)

noncomputable def CFp (H : ℝ) : ℝ :=
  Real.exp ((2 / Real.pi) * (H * Real.log H + H)) *
    (1 / (1 - 1 / Real.pi) ^ 2 + H / (1 - 1 / Real.pi))

lemma F_neg_beta (β y : ℝ) : F (-β) y = F β y := by
  unfold F
  congr 1; ext t
  have h : (2 * -β / Real.pi) * t * Real.log t = -((2 * β / Real.pi) * t * Real.log t) := by ring
  rw [h, Real.cos_neg]

lemma F'_neg_beta (β y : ℝ) : F' (-β) y = F' β y := by
  unfold F'
  congr 2; ext t
  have h : (2 * -β / Real.pi) * t * Real.log t = -((2 * β / Real.pi) * t * Real.log t) := by ring
  rw [h, Real.cos_neg]

lemma Phi_neg_beta (β y : ℝ) : Phi (-β) y = Phi β y := by
  unfold Phi; rw [F_neg_beta, F'_neg_beta]

lemma hfun_neg_beta (β y : ℝ) : hfun (-β) y = hfun β y := by
  unfold hfun; rw [F_neg_beta]

/-! ### Elementary exponential-polynomial integrals on `(0, ∞)` -/

lemma integrableOn_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Real.exp (-a * t)) (Ioi 0) :=
  integrableOn_exp_mul_Ioi (by linarith : -a < 0) 0

lemma integral_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-a * t)) = 1 / a := by
  rw [integral_exp_mul_Ioi (by linarith : -a < 0) 0]
  simp [neg_div, div_neg]

lemma integrableOn_pow_exp_neg_mul (m : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-a * t)) (Ioi 0) := by
  have ha2 : 0 < a / 2 := by linarith
  have hb : IntegrableOn (fun t : ℝ => ((m.factorial : ℝ) / (a / 2) ^ m) * Real.exp (-(a / 2) * t)) (Ioi 0) :=
    (integrableOn_exp_neg_mul_Ioi ha2).const_mul _
  refine hb.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hnn : 0 ≤ (a / 2) * t := by positivity
  have hexp := Real.pow_div_factorial_le_exp ((a / 2) * t) hnn m
  have hfac : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hpow : (a / 2) ^ m * t ^ m ≤ (m.factorial : ℝ) * Real.exp ((a / 2) * t) := by
    rw [← mul_pow, mul_comm (m.factorial : ℝ)]; exact (div_le_iff₀ hfac).mp hexp
  have htbound : t ^ m ≤ ((m.factorial : ℝ) / (a / 2) ^ m) * Real.exp ((a / 2) * t) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc t ^ m * Real.exp (-a * t)
      ≤ ((m.factorial : ℝ) / (a / 2) ^ m * Real.exp ((a / 2) * t)) * Real.exp (-a * t) :=
        mul_le_mul_of_nonneg_right htbound (Real.exp_pos _).le
    _ = ((m.factorial : ℝ) / (a / 2) ^ m) * (Real.exp ((a / 2) * t) * Real.exp (-a * t)) := by ring
    _ = ((m.factorial : ℝ) / (a / 2) ^ m) * Real.exp (-(a / 2) * t) := by
        rw [← Real.exp_add]; congr 2; ring

lemma tendsto_pow_mul_exp_neg_mul_atTop (m : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => t ^ m * Real.exp (-a * t)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => u ^ m * Real.exp (-u)) atTop (𝓝 0) := by
    simpa [Real.exp_neg, div_eq_mul_inv] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m
  have h2 : Tendsto (fun t : ℝ => a * t) atTop atTop :=
    Filter.Tendsto.const_mul_atTop ha tendsto_id
  have h3 := (h1.comp h2).const_mul (a ^ m)⁻¹
  simp only [mul_zero] at h3
  refine h3.congr (fun t => ?_)
  simp only [Function.comp_apply, mul_pow, neg_mul]
  field_simp [ha.ne']

lemma integral_pow_exp_neg_mul (m : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi (0 : ℝ), t ^ m * Real.exp (-a * t)) = (m.factorial : ℝ) / a ^ (m + 1) := by
  induction m with
  | zero =>
    simpa using integral_exp_neg_mul_Ioi ha
  | succ m ih =>
    have hderiv : ∀ t ∈ Ioi (0 : ℝ),
        HasDerivAt (fun x : ℝ => -(x ^ (m + 1) * Real.exp (-a * x)) / a)
          (t ^ (m + 1) * Real.exp (-a * t) - ((m + 1 : ℝ) / a) * (t ^ m * Real.exp (-a * t))) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => x ^ (m + 1)) ((m + 1 : ℕ) * t ^ m) t :=
        hasDerivAt_pow (m + 1) t
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-a * x)) (Real.exp (-a * t) * (-a)) t := by
        simpa using (hasDerivAt_id t |>.const_mul (-a)).exp
      have h3 := (h1.mul h2).neg.div_const a
      refine h3.congr_deriv ?_
      have ha0 : a ≠ 0 := ha.ne'
      push_cast
      rw [div_eq_iff ha0]
      field_simp [ha0]
      ring
    have hint1 : IntegrableOn (fun t : ℝ => t ^ (m + 1) * Real.exp (-a * t)) (Ioi 0) :=
      integrableOn_pow_exp_neg_mul (m + 1) ha
    have hint2 : IntegrableOn (fun t : ℝ => ((m + 1 : ℝ) / a) * (t ^ m * Real.exp (-a * t))) (Ioi 0) :=
      (integrableOn_pow_exp_neg_mul m ha).const_mul _
    have htop : Tendsto (fun x : ℝ => -(x ^ (m + 1) * Real.exp (-a * x)) / a) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_mul_exp_neg_mul_atTop (m + 1) ha).neg).div_const a
    have hcont : ContinuousWithinAt (fun x : ℝ => -(x ^ (m + 1) * Real.exp (-a * x)) / a) (Ici 0) 0 :=
      (by fun_prop : Continuous fun x : ℝ => -(x ^ (m + 1) * Real.exp (-a * x)) / a).continuousWithinAt
    have hibp := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv (hint1.sub hint2) htop
    have h0val : -((0 : ℝ) ^ (m + 1) * Real.exp (-a * 0)) / a = 0 := by simp
    rw [h0val, sub_zero, integral_sub hint1 hint2, integral_const_mul, ih] at hibp
    have heq : (∫ t in Ioi (0 : ℝ), t ^ (m + 1) * Real.exp (-a * t)) =
        ((m + 1 : ℝ) / a) * ((m.factorial : ℝ) / a ^ (m + 1)) := sub_eq_zero.mp hibp
    rw [heq, Nat.factorial_succ]
    push_cast
    rw [pow_succ]
    field_simp [ha.ne']
    ring

/-! ### Regularity and derivative of `F` -/

lemma F_continuous (β : ℝ) : Continuous (F β) := by
  unfold F
  refine continuous_of_dominated (bound := fun t : ℝ => Real.exp (-t)) ?_ ?_ ?_ ?_
  · intro y
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    exact (by fun_prop : ContinuousAt (fun u => Real.exp (-u) * Real.cos (y * u) *
      Real.cos ((2 * β / Real.pi) * u * Real.log u)) t).continuousWithinAt
  · intro y
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-t) * |Real.cos (y * t)| * |Real.cos ((2 * β / Real.pi) * t * Real.log t)|
        ≤ Real.exp (-t) * 1 * 1 := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_cos_le_one _
      _ = Real.exp (-t) := by ring
  · have h := integrableOn_exp_neg_mul_Ioi zero_lt_one
    exact h.congr_fun (fun t _ => by simp) measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    fun_prop

lemma hasDerivAt_F (β y : ℝ) : HasDerivAt (F β) (F' β y) y := by
  have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (x₀ := y)
    (F := fun y t => Real.exp (-t) * Real.cos (y * t) * Real.cos ((2 * β / Real.pi) * t * Real.log t))
    (F' := fun y t => -(t * Real.exp (-t) * Real.sin (y * t) * Real.cos ((2 * β / Real.pi) * t * Real.log t)))
    (bound := fun t => t * Real.exp (-t))
    (s := Set.univ) Filter.univ_mem ?_ ?_ ?_ ?_ ?_ ?_
  · unfold F F'
    rw [← integral_neg]
    exact h1.2
  · refine Eventually.of_forall fun y' => ?_
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    exact (by fun_prop : ContinuousAt (fun u => Real.exp (-u) * Real.cos (y' * u) *
      Real.cos ((2 * β / Real.pi) * u * Real.log u)) t).continuousWithinAt
  · have hb : Integrable (fun t : ℝ => Real.exp (-t)) (volume.restrict (Ioi 0)) :=
      (integrableOn_exp_neg_mul_Ioi zero_lt_one).congr_fun (fun t _ => by simp) measurableSet_Ioi
    refine hb.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t ht
      have ht0 : t ≠ 0 := ne_of_gt ht
      exact (by fun_prop : ContinuousAt (fun u => Real.exp (-u) * Real.cos (y * u) *
        Real.cos ((2 * β / Real.pi) * u * Real.log u)) t).continuousWithinAt
    · filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-t) * |Real.cos (y * t)| * |Real.cos ((2 * β / Real.pi) * t * Real.log t)|
          ≤ Real.exp (-t) * 1 * 1 := by
            gcongr
            · exact Real.abs_cos_le_one _
            · exact Real.abs_cos_le_one _
        _ = Real.exp (-t) := by ring
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    exact (by fun_prop : ContinuousAt (fun u => -(u * Real.exp (-u) * Real.sin (y * u) *
      Real.cos ((2 * β / Real.pi) * u * Real.log u))) t).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) y' _
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos ht, abs_of_pos (Real.exp_pos _)]
    calc t * Real.exp (-t) * |Real.sin (y' * t)| * |Real.cos ((2 * β / Real.pi) * t * Real.log t)|
        ≤ t * Real.exp (-t) * 1 * 1 := by
          gcongr
          · exact Real.abs_sin_le_one _
          · exact Real.abs_cos_le_one _
      _ = t * Real.exp (-t) := by ring
  · exact (integrableOn_pow_exp_neg_mul 1 zero_lt_one).congr_fun (fun t _ => by simp) measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ y' _
    have hcos : HasDerivAt (fun x : ℝ => Real.cos (x * t)) (-Real.sin (y' * t) * t) y' := by
      simpa using (hasDerivAt_id y' |>.mul_const t).cos
    have hm := (hcos.const_mul (Real.exp (-t))).mul_const (Real.cos ((2 * β / Real.pi) * t * Real.log t))
    exact hm.congr_deriv (by ring)

lemma hasDerivAt_hfun (β y : ℝ) : HasDerivAt (hfun β) (y * Phi β y) y := by
  unfold hfun Phi
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * y) y := by
    simpa using hasDerivAt_pow 2 y
  have h2 := h1.mul (hasDerivAt_F β y)
  exact h2.congr_deriv (by ring)

/-! ### Complex bounds for contour shift -/

lemma norm_cos_le_exp_abs_im (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  rw [Complex.cos]
  calc ‖(Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)) / 2‖
      = ‖Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)‖ / 2 := by
        rw [norm_div]; norm_num
    _ ≤ (‖Complex.exp (w * Complex.I)‖ + ‖Complex.exp (-w * Complex.I)‖) / 2 := by
        gcongr; exact norm_add_le _ _
    _ = (Real.exp (-w.im) + Real.exp w.im) / 2 := by
        rw [Complex.norm_exp, Complex.norm_exp]
        simp [Complex.mul_re, Complex.neg_re]
    _ ≤ (Real.exp |w.im| + Real.exp |w.im|) / 2 := by
        gcongr
        · exact neg_le_abs w.im
        · exact le_abs_self w.im
    _ = Real.exp |w.im| := by ring

lemma log_one_add_sq_le (x : ℝ) (hx : 0 ≤ x) : Real.log (1 + x ^ 2) ≤ x := by
  have hmono : MonotoneOn (fun t : ℝ => t - Real.log (1 + t ^ 2)) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · refine ContinuousOn.sub continuousOn_id ?_
      refine ContinuousOn.log (continuousOn_const.add (continuousOn_pow 2)) ?_
      intro t _; positivity
    · intro t _
      have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
      have hd : HasDerivAt (fun u : ℝ => u - Real.log (1 + u ^ 2)) (1 - 2 * t / (1 + t ^ 2)) t := by
        have hlog : HasDerivAt (fun u : ℝ => Real.log (1 + u ^ 2)) ((2 * t) / (1 + t ^ 2)) t := by
          have := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t)).log hpos.ne'
          simpa using this
        exact (hasDerivAt_id t).sub hlog
      exact hd.differentiableAt.differentiableWithinAt
    · intro t _
      have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
      have hd : HasDerivAt (fun u : ℝ => u - Real.log (1 + u ^ 2)) (1 - 2 * t / (1 + t ^ 2)) t := by
        have hlog : HasDerivAt (fun u : ℝ => Real.log (1 + u ^ 2)) ((2 * t) / (1 + t ^ 2)) t := by
          have := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t)).log hpos.ne'
          simpa using this
        exact (hasDerivAt_id t).sub hlog
      rw [hd.deriv, sub_nonneg, div_le_one hpos]
      nlinarith [sq_nonneg (1 - t)]
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [Real.log_one, sub_zero, zero_pow two_ne_zero, add_zero] at h0
  linarith

lemma mul_arg_le_im {u r : ℝ} (hu : 0 < u) (hr : 0 ≤ r) :
    u * (u + r * Complex.I).arg ≤ r := by
  set z : ℂ := u + r * Complex.I
  have hre : z.re = u := by simp [z]
  have him : z.im = r := by simp [z]
  have harg_nn : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr (by rw [him]; exact hr)
  have harg_lt : z.arg < Real.pi / 2 :=
    Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (by rw [hre]; exact hu))
  have htan : Real.tan z.arg = r / u := by
    rw [Complex.tan_arg, him, hre]
  have hle : z.arg ≤ Real.tan z.arg := by
    have hmono : MonotoneOn (fun θ : ℝ => Real.tan θ - θ) (Ico 0 (Real.pi / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ico 0 (Real.pi / 2))
      · refine ContinuousOn.sub ?_ continuousOn_id
        intro θ hθ
        exact (Real.continuousAt_tan.mpr
          (ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩))).continuousWithinAt
      · intro θ hθ
        rw [interior_Ico] at hθ
        have hc : Real.cos θ ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
        have hd : HasDerivAt (fun x : ℝ => Real.tan x - x) (1 / Real.cos θ ^ 2 - 1) θ :=
          (Real.hasDerivAt_tan hc).sub (hasDerivAt_id θ)
        exact hd.differentiableAt.differentiableWithinAt
      · intro θ hθ
        rw [interior_Ico] at hθ
        have hc : Real.cos θ ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
        have hd : HasDerivAt (fun x : ℝ => Real.tan x - x) (1 / Real.cos θ ^ 2 - 1) θ :=
          (Real.hasDerivAt_tan hc).sub (hasDerivAt_id θ)
        rw [hd.deriv, sub_nonneg, one_le_div (by positivity)]
        have hcs : (Real.cos θ) ^ 2 ≤ 1 := by
          have := abs_le.mp (Real.abs_cos_le_one θ)
          nlinarith
        linarith
    have h0 := hmono ⟨le_rfl, by positivity⟩ ⟨harg_nn, harg_lt⟩ harg_nn
    simp only [Real.tan_zero, sub_self] at h0
    linarith
  rw [htan, le_div_iff₀ hu] at hle
  linarith

lemma z_mul_log_im_bound {u r H : ℝ} (hu : 0 < u) (hr0 : 0 ≤ r) (hrH : r ≤ H) (hH : 1 ≤ H) :
    |((u + r * Complex.I) * Complex.log (u + r * Complex.I)).im| ≤
      H * Real.log H + u / 2 + H + 1 := by
  set z : ℂ := u + r * Complex.I
  have hre : z.re = u := by simp [z]
  have him : z.im = r := by simp [z]
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr (by intro h; rw [h] at hre; simp at hre; linarith)
  have h_im : (z * Complex.log z).im = r * Real.log ‖z‖ + u * z.arg := by
    rw [Complex.mul_im, Complex.log_re, Complex.log_im, hre, him]; ring
  rw [h_im]
  have harg_nn : 0 ≤ u * z.arg := mul_nonneg hu.le (Complex.arg_nonneg_iff.mpr (by rw [him]; exact hr0))
  have harg_le : u * z.arg ≤ r := mul_arg_le_im hu hr0
  have hnorm_sq : ‖z‖ ^ 2 = u ^ 2 + r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
  have hrlog_upper : r * Real.log ‖z‖ ≤ H * Real.log H + u / 2 := by
    by_cases h1 : ‖z‖ ≤ H
    · have hlog_le : Real.log ‖z‖ ≤ Real.log H := Real.log_le_log hz_pos h1
      have hlogH_nn : 0 ≤ Real.log H := Real.log_nonneg hH
      calc r * Real.log ‖z‖ ≤ r * Real.log H := mul_le_mul_of_nonneg_left hlog_le hr0
        _ ≤ H * Real.log H := mul_le_mul_of_nonneg_right hrH hlogH_nn
        _ ≤ H * Real.log H + u / 2 := by linarith
    · push Not at h1
      have hlog_pos : 0 ≤ Real.log ‖z‖ := Real.log_nonneg (hH.trans h1.le)
      have hratio : ‖z‖ ^ 2 ≤ H ^ 2 * (1 + (u / H) ^ 2) := by
        rw [hnorm_sq]
        have hH0 : H ≠ 0 := by linarith
        have heq : H ^ 2 * (1 + (u / H) ^ 2) = H ^ 2 + u ^ 2 := by field_simp [hH0]
        rw [heq]; nlinarith
      have hlog_bd : Real.log ‖z‖ ≤ Real.log H + u / (2 * H) := by
        have h2log : 2 * Real.log ‖z‖ ≤ 2 * Real.log H + Real.log (1 + (u / H) ^ 2) := by
          have hl := Real.log_le_log (sq_pos_of_pos hz_pos) hratio
          rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hl
          push_cast at hl; linarith
        have hlu := log_one_add_sq_le (u / H) (by positivity)
        have hdiv : u / (2 * H) = (u / H) / 2 := by ring
        linarith
      calc r * Real.log ‖z‖ ≤ H * Real.log ‖z‖ := mul_le_mul_of_nonneg_right hrH hlog_pos
        _ ≤ H * (Real.log H + u / (2 * H)) := mul_le_mul_of_nonneg_left hlog_bd (by linarith)
        _ = H * Real.log H + u / 2 := by
            have hH0 : H ≠ 0 := by linarith
            have : H * (u / (2 * H)) = u / 2 := by field_simp [hH0]
            linarith
  have hrlog_lower : -1 ≤ r * Real.log ‖z‖ := by
    by_cases h1 : 1 ≤ ‖z‖
    · have : 0 ≤ r * Real.log ‖z‖ := mul_nonneg hr0 (Real.log_nonneg h1)
      linarith
    · push Not at h1
      by_cases hr_zero : r = 0
      · simp [hr_zero]
      · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
        have hr_le_norm : r ≤ ‖z‖ := by
          have : r ^ 2 ≤ ‖z‖ ^ 2 := by rw [hnorm_sq]; nlinarith
          nlinarith [sq_nonneg (‖z‖ - r)]
        have hlog_ge : Real.log r ≤ Real.log ‖z‖ := Real.log_le_log hr_pos hr_le_norm
        have hneg : r * Real.log (1 / r) ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (show 0 < 1 / r by positivity)
          have h1r : r * (1 / r - 1) = 1 - r := by field_simp
          nlinarith [mul_le_mul_of_nonneg_left this hr0]
        rw [one_div, Real.log_inv, mul_neg] at hneg
        have hmul := mul_le_mul_of_nonneg_left hlog_ge hr0
        linarith
  have hlogH_nn : 0 ≤ Real.log H := Real.log_nonneg hH
  rw [abs_le]
  constructor <;> nlinarith

lemma z_mul_log_im_top_bound {u H : ℝ} (hu : 0 < u) (hH : 1 ≤ H) :
    |((u + H * Complex.I) * Complex.log (u + H * Complex.I)).im| ≤
      H * Real.log H + u / 2 + H := by
  set z : ℂ := u + H * Complex.I
  have hre : z.re = u := by simp [z]
  have him : z.im = H := by simp [z]
  have hnorm_sq : ‖z‖ ^ 2 = u ^ 2 + H ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
  have hnorm_ge : H ≤ ‖z‖ := by
    have : H ^ 2 ≤ ‖z‖ ^ 2 := by rw [hnorm_sq]; nlinarith
    nlinarith [norm_nonneg z]
  have h_im : (z * Complex.log z).im = H * Real.log ‖z‖ + u * z.arg := by
    rw [Complex.mul_im, Complex.log_re, Complex.log_im, hre, him]; ring
  rw [h_im]
  have harg_nn : 0 ≤ u * z.arg := mul_nonneg hu.le (Complex.arg_nonneg_iff.mpr (by rw [him]; linarith))
  have harg_le : u * z.arg ≤ H := mul_arg_le_im hu (by linarith)
  have hlog_nn : 0 ≤ Real.log ‖z‖ := Real.log_nonneg (hH.trans hnorm_ge)
  have hratio : ‖z‖ ^ 2 = H ^ 2 * (1 + (u / H) ^ 2) := by
    rw [hnorm_sq]; have hH0 : H ≠ 0 := by linarith
    have heq : H ^ 2 * (1 + (u / H) ^ 2) = H ^ 2 + u ^ 2 := by field_simp [hH0]
    linarith
  have hlog_bd : Real.log ‖z‖ ≤ Real.log H + u / (2 * H) := by
    have h2log : 2 * Real.log ‖z‖ = 2 * Real.log H + Real.log (1 + (u / H) ^ 2) := by
      have hl : Real.log (‖z‖ ^ 2) = Real.log (H ^ 2 * (1 + (u / H) ^ 2)) := congrArg Real.log hratio
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hl
      push_cast at hl; exact hl
    have hlu := log_one_add_sq_le (u / H) (by positivity)
    have hdiv : u / (2 * H) = (u / H) / 2 := by ring
    linarith
  have h_nn : 0 ≤ H * Real.log ‖z‖ + u * z.arg := add_nonneg (mul_nonneg (by linarith) hlog_nn) harg_nn
  rw [abs_of_nonneg h_nn]
  calc H * Real.log ‖z‖ + u * z.arg
      ≤ H * (Real.log H + u / (2 * H)) + H :=
        add_le_add (mul_le_mul_of_nonneg_left hlog_bd (by linarith)) harg_le
    _ = H * Real.log H + u / 2 + H := by
        have hH0 : H ≠ 0 := by linarith
        have : H * (u / (2 * H)) = u / 2 := by field_simp [hH0]
        linarith

lemma norm_gC_rect {β y u r H : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hy : 0 ≤ y)
    (hu : 0 < u) (hr0 : 0 ≤ r) (hrH : r ≤ H) (hH : 1 ≤ H) :
    ‖gC β y (u + r * Complex.I)‖ ≤
      Real.exp ((2 / Real.pi) * (H * Real.log H + H + 1)) *
        Real.exp (-(1 - 1 / Real.pi) * u) := by
  unfold gC
  rw [norm_mul, Complex.norm_exp]
  have hexp_re : ((Complex.I * (y : ℂ) - 1) * (u + r * Complex.I)).re = -y * r - u := by
    simp [Complex.mul_re]; ring
  rw [hexp_re]
  have hcos := norm_cos_le_exp_abs_im (((2 * β / Real.pi : ℝ) : ℂ) * (u + r * Complex.I) * Complex.log (u + r * Complex.I))
  have him : ((((2 * β / Real.pi : ℝ) : ℂ) * (u + r * Complex.I) * Complex.log (u + r * Complex.I))).im =
      (2 * β / Real.pi) * ((u + r * Complex.I) * Complex.log (u + r * Complex.I)).im := by
    rw [mul_assoc, Complex.im_ofReal_mul]
  rw [him, abs_mul, abs_of_nonneg (by positivity)] at hcos
  have hbd := z_mul_log_im_bound hu hr0 hrH hH
  have hk_le : 2 * β / Real.pi ≤ 2 / Real.pi :=
    div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le
  have hnn : 0 ≤ H * Real.log H + u / 2 + H + 1 := by
    have := Real.log_nonneg hH; nlinarith
  have harg_bd : 2 * β / Real.pi * |((u + r * Complex.I) * Complex.log (u + r * Complex.I)).im| ≤
      (2 / Real.pi) * (H * Real.log H + u / 2 + H + 1) :=
    (mul_le_mul_of_nonneg_left hbd (by positivity)).trans (mul_le_mul_of_nonneg_right hk_le hnn)
  have hyr : -y * r - u ≤ -u := by nlinarith
  calc Real.exp (-y * r - u) * ‖Complex.cos _‖
      ≤ Real.exp (-u) * Real.exp ((2 / Real.pi) * (H * Real.log H + u / 2 + H + 1)) :=
        mul_le_mul (Real.exp_le_exp.mpr hyr) (hcos.trans (Real.exp_le_exp.mpr harg_bd))
          (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp ((2 / Real.pi) * (H * Real.log H + H + 1)) *
          Real.exp (-(1 - 1 / Real.pi) * u) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

lemma norm_gC_top {β y u H : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hu : 0 < u) (hH : 1 ≤ H) :
    ‖gC β y (u + H * Complex.I)‖ ≤
      Real.exp (-y * H) * Real.exp ((2 / Real.pi) * (H * Real.log H + H)) *
        Real.exp (-(1 - 1 / Real.pi) * u) := by
  unfold gC
  rw [norm_mul, Complex.norm_exp]
  have hexp_re : ((Complex.I * (y : ℂ) - 1) * (u + H * Complex.I)).re = -y * H - u := by
    simp [Complex.mul_re]; ring
  rw [hexp_re]
  have hcos := norm_cos_le_exp_abs_im (((2 * β / Real.pi : ℝ) : ℂ) * (u + H * Complex.I) * Complex.log (u + H * Complex.I))
  have him : ((((2 * β / Real.pi : ℝ) : ℂ) * (u + H * Complex.I) * Complex.log (u + H * Complex.I))).im =
      (2 * β / Real.pi) * ((u + H * Complex.I) * Complex.log (u + H * Complex.I)).im := by
    rw [mul_assoc, Complex.im_ofReal_mul]
  rw [him, abs_mul, abs_of_nonneg (by positivity)] at hcos
  have htop := z_mul_log_im_top_bound hu hH
  have hk_le : 2 * β / Real.pi ≤ 2 / Real.pi :=
    div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le
  have hnn : 0 ≤ H * Real.log H + u / 2 + H := by
    have := Real.log_nonneg hH; nlinarith
  have harg_bd : 2 * β / Real.pi * |((u + H * Complex.I) * Complex.log (u + H * Complex.I)).im| ≤
      (2 / Real.pi) * (H * Real.log H + u / 2 + H) :=
    (mul_le_mul_of_nonneg_left htop (by positivity)).trans (mul_le_mul_of_nonneg_right hk_le hnn)
  calc Real.exp (-y * H - u) * ‖Complex.cos _‖
      ≤ Real.exp (-y * H - u) * Real.exp ((2 / Real.pi) * (H * Real.log H + u / 2 + H)) := by
        gcongr; exact hcos.trans (Real.exp_le_exp.mpr harg_bd)
    _ = Real.exp (-y * H) * Real.exp ((2 / Real.pi) * (H * Real.log H + H)) *
          Real.exp (-(1 - 1 / Real.pi) * u) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

lemma gC_real_re (β y t : ℝ) (ht : 0 < t) :
    (gC β y (t : ℂ)).re = Real.exp (-t) * Real.cos (y * t) * Real.cos ((2 * β / Real.pi) * t * Real.log t) := by
  unfold gC
  have hlog : Complex.log (t : ℂ) = (Real.log t : ℂ) := (Complex.ofReal_log ht.le).symm
  rw [hlog]
  have hcos : Complex.cos (((2 * β / Real.pi : ℝ) : ℂ) * (t : ℂ) * (Real.log t : ℂ)) =
      (Real.cos ((2 * β / Real.pi) * t * Real.log t) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_cos]
  rw [hcos]
  have hexp : Complex.exp ((Complex.I * (y : ℂ) - 1) * (t : ℂ)) =
      (Real.exp (-t) : ℂ) * Complex.exp ((y * t : ℝ) * Complex.I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add]

lemma gC'_real_re (β y t : ℝ) (ht : 0 < t) :
    (gC' β y (t : ℂ)).re = -(t * Real.exp (-t) * Real.sin (y * t) * Real.cos ((2 * β / Real.pi) * t * Real.log t)) := by
  unfold gC' gC
  have hlog : Complex.log (t : ℂ) = (Real.log t : ℂ) := (Complex.ofReal_log ht.le).symm
  rw [hlog]
  have hcos : Complex.cos (((2 * β / Real.pi : ℝ) : ℂ) * (t : ℂ) * (Real.log t : ℂ)) =
      (Real.cos ((2 * β / Real.pi) * t * Real.log t) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_cos]
  rw [hcos]
  have hexp : Complex.exp ((Complex.I * (y : ℂ) - 1) * (t : ℂ)) =
      (Real.exp (-t) : ℂ) * Complex.exp ((y * t : ℝ) * Complex.I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add]
  ring

lemma complex_log_pos_mul_I {r : ℝ} (hr : 0 < r) :
    Complex.log ((r : ℂ) * Complex.I) = (Real.log r : ℂ) + (Real.pi / 2 : ℝ) * Complex.I := by
  rw [Complex.log]
  have hnorm : ‖(r : ℂ) * Complex.I‖ = r := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  have harg : ((r : ℂ) * Complex.I).arg = Real.pi / 2 := by
    rw [Complex.arg_real_mul _ hr, Complex.arg_I]
  rw [hnorm, harg]

lemma I_mul_gC_imag_re (β y r : ℝ) (hr : 0 < r) :
    (Complex.I * gC β y ((r : ℂ) * Complex.I)).re = Real.exp (-y * r) * Vfun β r := by
  unfold gC Vfun
  rw [complex_log_pos_mul_I hr]
  set b : ℝ := (2 * β / Real.pi) * r * Real.log (1 / r)
  have harg : (((2 * β / Real.pi : ℝ) : ℂ) * ((r : ℂ) * Complex.I) *
      ((Real.log r : ℂ) + (Real.pi / 2 : ℝ) * Complex.I)) =
      -((β * r : ℝ) : ℂ) - (b : ℂ) * Complex.I := by
    have hlog : Real.log (1 / r) = -Real.log r := by rw [one_div, Real.log_inv]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp only [b, hlog]
    push_cast
    field_simp [hpi]
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [harg]
  have hcos : Complex.cos (-((β * r : ℝ) : ℂ) - (b : ℂ) * Complex.I) =
      (Real.cos (β * r) * Real.cosh b : ℝ) - (Real.sin (β * r) * Real.sinh b : ℝ) * Complex.I := by
    have h1 : -((β * r : ℝ) : ℂ) - (b : ℂ) * Complex.I = -(((β * r : ℝ) : ℂ) + (b : ℂ) * Complex.I) := by ring
    rw [h1, Complex.cos_neg, Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    push_cast
    ring
  rw [hcos]
  have hexp : Complex.I * Complex.exp ((Complex.I * (y : ℂ) - 1) * ((r : ℂ) * Complex.I)) =
      (Real.exp (-y * r) : ℂ) * ((Real.sin r : ℂ) + (Real.cos r : ℂ) * Complex.I) := by
    have he : (Complex.I * (y : ℂ) - 1) * ((r : ℂ) * Complex.I) = ((-y * r : ℝ) : ℂ) + ((-r : ℝ) : ℂ) * Complex.I := by
      push_cast; ring_nf; simp [Complex.I_sq]; ring
    rw [he, Complex.exp_add, Complex.exp_mul_I]
    rw [← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring_nf; simp
  rw [← mul_assoc, hexp]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul,
    sub_zero, add_zero, zero_add]
  ring

lemma I_mul_gC'_imag_re (β y r : ℝ) (hr : 0 < r) :
    (Complex.I * gC' β y ((r : ℂ) * Complex.I)).re = -r * (Real.exp (-y * r) * Vfun β r) := by
  have h1 : Complex.I * gC' β y ((r : ℂ) * Complex.I) =
      ((-r : ℝ) : ℂ) * (Complex.I * gC β y ((r : ℂ) * Complex.I)) := by
    unfold gC'
    push_cast; ring_nf; simp
  rw [h1, Complex.re_ofReal_mul, I_mul_gC_imag_re β y r hr]

lemma differentiableOn_gC (β y : ℝ) {ε R H : ℝ} (hε : 0 < ε) (hR : ε ≤ R) (_hH : 0 ≤ H) :
    DifferentiableOn ℂ (gC β y) (uIcc ε R ×ℂ uIcc 0 H) := by
  intro z hz
  have hre : 0 < z.re := by
    have := hz.1
    rw [uIcc_of_le hR] at this
    linarith [this.1]
  have hslit : z ∈ Complex.slitPlane := Or.inl hre
  have hlog : DifferentiableAt ℂ Complex.log z := Complex.differentiableAt_log hslit
  have hd : DifferentiableAt ℂ (gC β y) z := by
    unfold gC
    exact (((differentiableAt_const _).mul differentiableAt_id).cexp).mul
      (((differentiableAt_const _).mul differentiableAt_id).mul hlog |>.ccos)
  exact hd.differentiableWithinAt

lemma differentiableOn_gC' (β y : ℝ) {ε R H : ℝ} (hε : 0 < ε) (hR : ε ≤ R) (hH : 0 ≤ H) :
    DifferentiableOn ℂ (gC' β y) (uIcc ε R ×ℂ uIcc 0 H) := by
  intro z hz
  exact (((differentiableAt_const Complex.I).mul differentiableAt_id).differentiableWithinAt).mul
    (differentiableOn_gC β y hε hR hH z hz)

lemma one_sub_inv_pi_pos : 0 < 1 - 1 / Real.pi := by
  have hpi : 3 < Real.pi := by linarith [Real.pi_gt_d4]
  have h1 : 1 / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr (by linarith)
  linarith

lemma tendsto_setIntegral_Ioi_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fun ε : ℝ => ∫ t in Ioi ε, f t) (𝓝[>] 0) (𝓝 (∫ t in Ioi (0 : ℝ), f t)) := by
  have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∫ t in Ioi ε, f t) =
      ∫ t in Ioi (0 : ℝ), (Ioi ε).indicator f t := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr (Ioi_subset_Ioi hε.le)]
  refine (tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t‖) ?_ ?_ ?_ ?_).congr'
    (heq.mono fun _ h => h.symm)
  · filter_upwards [self_mem_nhdsWithin] with ε _
    exact hf.aestronglyMeasurable.indicator measurableSet_Ioi
  · filter_upwards [self_mem_nhdsWithin] with ε _
    filter_upwards with t
    by_cases ht : t ∈ Ioi ε <;> simp [Set.indicator, ht]
  · exact hf.norm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (Ioi ε).indicator f t = f t := by
      filter_upwards [Ioo_mem_nhdsGT ht] with ε hε
      simp [Set.indicator, hε.2]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)

lemma contour_shift_complex {β y H : ℝ} (_hβ0 : 0 ≤ β) (_hβ1 : β ≤ 1) (_hy : 0 < y) (hH : 1 ≤ H)
    (G : ℂ → ℂ)
    (hG_diff : ∀ ε R : ℝ, 0 < ε → ε ≤ R → DifferentiableOn ℂ G (uIcc ε R ×ℂ uIcc 0 H))
    (hG_bot : IntegrableOn (fun t : ℝ => G (t : ℂ)) (Ioi 0))
    (hG_top : IntegrableOn (fun u : ℝ => G (u + H * Complex.I)) (Ioi 0))
    (hG_cont_left : ∀ r ∈ Ioc (0 : ℝ) H, ContinuousAt G ((r : ℂ) * Complex.I))
    (C : ℝ) (hC : 0 ≤ C) (m : ℕ)
    (hG_rect : ∀ u r : ℝ, 0 < u → 0 ≤ r → r ≤ H →
      ‖G ((u : ℂ) + (r : ℂ) * Complex.I)‖ ≤ C * (u + H) ^ m * Real.exp (-(1 - 1 / Real.pi) * u)) :
    (∫ t in Ioi (0 : ℝ), G (t : ℂ)) =
      Complex.I • (∫ r in (0 : ℝ)..H, G ((r : ℂ) * Complex.I)) +
      (∫ u in Ioi (0 : ℝ), G (u + H * Complex.I)) := by
  set lam : ℝ := 1 - 1 / Real.pi
  have hlam : 0 < lam := one_sub_inv_pi_pos
  have hrect : ∀ ε R : ℝ, 0 < ε → ε < R →
      ((∫ t in ε..R, G (t : ℂ)) - (∫ u in ε..R, G (u + H * Complex.I))) +
      Complex.I • (∫ r in (0 : ℝ)..H, G (R + r * Complex.I)) -
      Complex.I • (∫ r in (0 : ℝ)..H, G (ε + r * Complex.I)) = 0 := by
    intro ε R hε hR
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
      (ε : ℂ) (R + H * Complex.I) ?_
    · simpa [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] using h
    · simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        sub_zero, add_zero, zero_add]
      exact hG_diff ε R hε hR.le
  have hR_lim : ∀ ε : ℝ, 0 < ε →
      (∫ t in Ioi ε, G (t : ℂ)) - (∫ u in Ioi ε, G (u + H * Complex.I)) -
      Complex.I • (∫ r in (0 : ℝ)..H, G (ε + r * Complex.I)) = 0 := by
    intro ε hε
    have h1 : Tendsto (fun R : ℝ => ∫ t in ε..R, G (t : ℂ)) atTop (𝓝 (∫ t in Ioi ε, G (t : ℂ))) :=
      intervalIntegral_tendsto_integral_Ioi ε (hG_bot.mono_set (Ioi_subset_Ioi hε.le)) tendsto_id
    have h2 : Tendsto (fun R : ℝ => ∫ u in ε..R, G (u + H * Complex.I)) atTop
        (𝓝 (∫ u in Ioi ε, G (u + H * Complex.I))) :=
      intervalIntegral_tendsto_integral_Ioi ε (hG_top.mono_set (Ioi_subset_Ioi hε.le)) tendsto_id
    have h3 : Tendsto (fun R : ℝ => Complex.I • ∫ r in (0 : ℝ)..H, G (R + r * Complex.I)) atTop (𝓝 0) := by
      have hdecay : Tendsto (fun R : ℝ => (C * H * (2 : ℝ) ^ m) * (R ^ m * Real.exp (-lam * R))) atTop (𝓝 0) := by
        simpa [mul_zero] using (tendsto_pow_mul_exp_neg_mul_atTop m hlam).const_mul (C * H * (2 : ℝ) ^ m)
      refine squeeze_zero_norm' ?_ hdecay
      filter_upwards [eventually_ge_atTop H] with R hRH
      have hR0 : 0 < R := lt_of_lt_of_le (by linarith) hRH
      rw [norm_smul, Complex.norm_I, one_mul]
      have hnb : ∀ r ∈ uIoc (0 : ℝ) H, ‖G (R + r * Complex.I)‖ ≤ C * (R + H) ^ m * Real.exp (-lam * R) := by
        intro r hr
        rw [uIoc_of_le (by linarith : (0 : ℝ) ≤ H)] at hr
        exact hG_rect R r hR0 hr.1.le hr.2
      have hbi := intervalIntegral.norm_integral_le_of_norm_le_const hnb
      rw [sub_zero, abs_of_nonneg (by linarith)] at hbi
      have hRH2 : (R + H) ^ m ≤ (2 * R) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      rw [mul_pow] at hRH2
      calc ‖∫ r in (0 : ℝ)..H, G (R + r * Complex.I)‖
          ≤ C * (R + H) ^ m * Real.exp (-lam * R) * H := hbi
        _ ≤ C * ((2 : ℝ) ^ m * R ^ m) * Real.exp (-lam * R) * H := by gcongr
        _ = (C * H * (2 : ℝ) ^ m) * (R ^ m * Real.exp (-lam * R)) := by ring
    have hcomb := (((h1.sub h2).add h3).sub
      (tendsto_const_nhds (x := Complex.I • ∫ r in (0 : ℝ)..H, G (ε + r * Complex.I))))
    have hev : ∀ᶠ R in atTop,
        ((∫ t in ε..R, G (t : ℂ)) - (∫ u in ε..R, G (u + H * Complex.I))) +
        Complex.I • (∫ r in (0 : ℝ)..H, G (R + r * Complex.I)) -
        Complex.I • (∫ r in (0 : ℝ)..H, G (ε + r * Complex.I)) = 0 := by
      filter_upwards [eventually_gt_atTop ε] with R hR
      exact hrect ε R hε hR
    have hzero := tendsto_const_nhds (x := (0 : ℂ)).congr' (hev.mono fun _ h => h.symm)
    have heq := tendsto_nhds_unique hcomb hzero
    simpa [add_zero] using heq
  have hleft_lim : Tendsto (fun ε : ℝ => ∫ r in (0 : ℝ)..H, G (ε + r * Complex.I))
      (𝓝[>] 0) (𝓝 (∫ r in (0 : ℝ)..H, G ((r : ℂ) * Complex.I))) := by
    have heq_int : ∀ ε : ℝ, (∫ r in (0 : ℝ)..H, G (ε + r * Complex.I)) =
        ∫ r in Ioc (0 : ℝ) H, G (ε + r * Complex.I) := fun ε =>
      intervalIntegral.integral_of_le (by linarith)
    simp_rw [heq_int]
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C * (1 + H) ^ m) ?_ ?_ ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      intro r hr
      have hd := hG_diff ε ε hε.1 le_rfl (ε + r * Complex.I)
        ⟨by simp, by simp [uIcc_of_le (by linarith : (0 : ℝ) ≤ H), hr.1.le, hr.2]⟩
      have hmap : MapsTo (fun x : ℝ => (ε : ℂ) + (x : ℂ) * Complex.I) (Ioc 0 H) (uIcc ε ε ×ℂ uIcc 0 H) := by
        intro x hx; exact ⟨by simp, by simp [uIcc_of_le (by linarith : (0 : ℝ) ≤ H), hx.1.le, hx.2]⟩
      exact hd.continuousWithinAt.comp (f := fun x : ℝ => (ε : ℂ) + (x : ℂ) * Complex.I)
        (Continuous.continuousWithinAt (by fun_prop)) hmap
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hb := hG_rect ε r hε.1 hr.1.le hr.2
      have hexp1 : Real.exp (-lam * ε) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hε.1])
      have hpow : (ε + H) ^ m ≤ (1 + H) ^ m := pow_le_pow_left₀ (by linarith [hε.1]) (by linarith [hε.2]) m
      calc ‖G (ε + r * Complex.I)‖ ≤ C * (ε + H) ^ m * Real.exp (-lam * ε) := hb
        _ ≤ C * (1 + H) ^ m * 1 := by gcongr
        _ = C * (1 + H) ^ m := mul_one _
    · exact integrableOn_const (by simp)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hc : ContinuousAt (fun ε : ℝ => G ((ε : ℂ) + (r : ℂ) * Complex.I)) 0 := by
        have h0 : ((0 : ℝ) : ℂ) + (r : ℂ) * Complex.I = (r : ℂ) * Complex.I := by simp
        have hG0 : ContinuousAt G (((0 : ℝ) : ℂ) + (r : ℂ) * Complex.I) := by
          rw [h0]; exact hG_cont_left r hr
        exact hG0.comp (f := fun ε : ℝ => (ε : ℂ) + (r : ℂ) * Complex.I) (by fun_prop)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hbot_lim := tendsto_setIntegral_Ioi_zero hG_bot
  have htop_lim := tendsto_setIntegral_Ioi_zero hG_top
  have hcomb := (hbot_lim.sub htop_lim).sub (hleft_lim.const_smul Complex.I)
  have hev : ∀ᶠ (ε : ℝ) in 𝓝[>] (0 : ℝ),
      (∫ t in Ioi ε, G (t : ℂ)) - (∫ u in Ioi ε, G (u + H * Complex.I)) -
      Complex.I • (∫ r in (0 : ℝ)..H, G (ε + r * Complex.I)) = 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact hR_lim ε hε
  have hzero := tendsto_const_nhds (x := (0 : ℂ)).congr' (hev.mono fun _ h => h.symm)
  have heq := tendsto_nhds_unique hcomb hzero
  linear_combination heq

lemma F_contour_shift {β y H : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hy : 0 < y) (hH : 1 ≤ H) :
    F β y = (∫ r in (0 : ℝ)..H, Real.exp (-y * r) * Vfun β r) +
      (∫ u in Ioi (0 : ℝ), gC β y (u + H * Complex.I)).re := by
  have hlam : 0 < 1 - 1 / Real.pi := one_sub_inv_pi_pos
  have hbot : IntegrableOn (fun t : ℝ => gC β y (t : ℂ)) (Ioi 0) := by
    have hb : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi 0) :=
      (integrableOn_exp_neg_mul_Ioi zero_lt_one).congr_fun (fun t _ => by simp) measurableSet_Ioi
    refine hb.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t (ht : 0 < t)
      have hslit : (t : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using ht)
      unfold gC
      exact (ContinuousAt.mul (by fun_prop) (Complex.continuous_cos.continuousAt.comp
        (ContinuousAt.mul (by fun_prop)
          ((Complex.differentiableAt_log hslit).continuousAt.comp Complex.continuous_ofReal.continuousAt)))).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      unfold gC
      rw [norm_mul, Complex.norm_exp]
      have hre : ((Complex.I * (y : ℂ) - 1) * (t : ℂ)).re = -t := by simp [Complex.mul_re]
      rw [hre, (Complex.ofReal_log ht.le).symm, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have htop : IntegrableOn (fun u : ℝ => gC β y (u + H * Complex.I)) (Ioi 0) := by
    have hb : IntegrableOn (fun u : ℝ =>
        Real.exp (-y * H) * Real.exp ((2 / Real.pi) * (H * Real.log H + H)) *
          Real.exp (-(1 - 1 / Real.pi) * u)) (Ioi 0) :=
      (integrableOn_exp_neg_mul_Ioi hlam).const_mul _
    refine hb.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro u (hu : 0 < u)
      have hslit : (u : ℂ) + H * Complex.I ∈ Complex.slitPlane := Or.inl (by simp [hu])
      have hc : ContinuousAt (gC β y) ((u : ℂ) + (H : ℂ) * Complex.I) := by
        unfold gC
        exact ContinuousAt.mul (by fun_prop) (Complex.continuous_cos.continuousAt.comp
          (ContinuousAt.mul (by fun_prop) (Complex.differentiableAt_log hslit).continuousAt))
      exact (hc.comp (f := fun x : ℝ => (x : ℂ) + (H : ℂ) * Complex.I) (by fun_prop)).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      exact norm_gC_top hβ0 hβ1 hu hH
  have hshift := contour_shift_complex hβ0 hβ1 hy hH (gC β y)
    (fun ε R hε hR => differentiableOn_gC β y hε hR (by linarith)) hbot htop
    (fun r hr => by
      have hslit : (r : ℂ) * Complex.I ∈ Complex.slitPlane := Or.inr (by simp [hr.1.ne'])
      unfold gC
      exact ContinuousAt.mul (by fun_prop) (Complex.continuous_cos.continuousAt.comp
        (ContinuousAt.mul (by fun_prop) (Complex.differentiableAt_log hslit).continuousAt)))
    (Real.exp ((2 / Real.pi) * (H * Real.log H + H + 1))) (by positivity) 0
    (fun u r hu hr0 hrH => by simpa using norm_gC_rect hβ0 hβ1 hy.le hu hr0 hrH hH)
  have hre := congrArg Complex.re hshift
  rw [Complex.add_re] at hre
  have hF_eq : F β y = (∫ t in Ioi (0 : ℝ), gC β y (t : ℂ)).re := by
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hbot]
    unfold F
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    exact (gC_real_re β y t ht).symm
  have hV_eq : (Complex.I • ∫ r in (0 : ℝ)..H, gC β y ((r : ℂ) * Complex.I)).re =
      ∫ r in (0 : ℝ)..H, Real.exp (-y * r) * Vfun β r := by
    rw [← intervalIntegral.integral_smul, intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith)]
    have hintV : IntegrableOn (fun r : ℝ => Complex.I • gC β y ((r : ℂ) * Complex.I)) (Ioc 0 H) := by
      have hC : IntegrableOn (fun _ : ℝ => Real.exp ((2 / Real.pi) * (H * Real.log H + H + 1))) (Ioc 0 H) :=
        integrableOn_const (by simp)
      refine hC.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
        intro r hr
        have hslit : (r : ℂ) * Complex.I ∈ Complex.slitPlane := Or.inr (by simp [hr.1.ne'])
        have hcont : ContinuousAt (fun z : ℂ => Complex.I * gC β y z) ((r : ℂ) * Complex.I) := by
          unfold gC
          exact ContinuousAt.mul continuousAt_const (ContinuousAt.mul (by fun_prop)
            (Complex.continuous_cos.continuousAt.comp
              (ContinuousAt.mul (by fun_prop) (Complex.differentiableAt_log hslit).continuousAt)))
        exact (hcont.comp (f := fun x : ℝ => (x : ℂ) * Complex.I) (by fun_prop)).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        rw [smul_eq_mul, norm_mul, Complex.norm_I, one_mul]
        -- Limit of norm_gC_rect as u → 0+
        have hcont : ContinuousAt (fun u : ℝ => ‖gC β y ((u : ℂ) + (r : ℂ) * Complex.I)‖) 0 := by
          have hslit : ((0 : ℝ) : ℂ) + (r : ℂ) * Complex.I ∈ Complex.slitPlane := Or.inr (by simp [hr.1.ne'])
          have hc : ContinuousAt (fun z : ℂ => gC β y z) (((0 : ℝ) : ℂ) + (r : ℂ) * Complex.I) := by
            unfold gC
            exact ContinuousAt.mul (by fun_prop) (Complex.continuous_cos.continuousAt.comp
              (ContinuousAt.mul (by fun_prop) (Complex.differentiableAt_log hslit).continuousAt))
          exact (hc.comp (f := fun u : ℝ => (u : ℂ) + (r : ℂ) * Complex.I) (by fun_prop)).norm
        have hle : ∀ᶠ (u : ℝ) in 𝓝[>] (0 : ℝ), ‖gC β y ((u : ℂ) + (r : ℂ) * Complex.I)‖ ≤
            Real.exp ((2 / Real.pi) * (H * Real.log H + H + 1)) := by
          filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
          have hb := norm_gC_rect hβ0 hβ1 hy.le hu hr.1.le hr.2 hH
          have hexp1 : Real.exp (-(1 - 1 / Real.pi) * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          exact hb.trans (mul_le_of_le_one_right (by positivity) hexp1)
        have hres := le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hle
        simpa using hres
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hintV]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    simpa [smul_eq_mul] using I_mul_gC_imag_re β y r hr.1
  rw [hF_eq, hre, hV_eq]

lemma F'_contour_shift {β y H : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hy : 0 < y) (hH : 1 ≤ H) :
    F' β y = (∫ r in (0 : ℝ)..H, (-r) * (Real.exp (-y * r) * Vfun β r)) +
      (∫ u in Ioi (0 : ℝ), gC' β y (u + H * Complex.I)).re := by
  have hlam : 0 < 1 - 1 / Real.pi := one_sub_inv_pi_pos
  have hbot : IntegrableOn (fun t : ℝ => gC' β y (t : ℂ)) (Ioi 0) := by
    have hb : IntegrableOn (fun t : ℝ => t * Real.exp (-t)) (Ioi 0) :=
      (integrableOn_pow_exp_neg_mul 1 zero_lt_one).congr_fun (fun t _ => by simp) measurableSet_Ioi
    refine hb.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t (ht : 0 < t)
      have hslit : (t : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using ht)
      unfold gC' gC
      exact (ContinuousAt.mul (by fun_prop) (ContinuousAt.mul (by fun_prop)
        (Complex.continuous_cos.continuousAt.comp
          (ContinuousAt.mul (by fun_prop)
            ((Complex.differentiableAt_log hslit).continuousAt.comp Complex.continuous_ofReal.continuousAt))))).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      unfold gC' gC
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos ht, Complex.norm_exp]
      have hre : ((Complex.I * (y : ℂ) - 1) * (t : ℂ)).re = -t := by simp [Complex.mul_re]
      rw [hre, (Complex.ofReal_log ht.le).symm, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
      have hc : |Real.cos ((2 * β / Real.pi) * t * Real.log t)| ≤ 1 := Real.abs_cos_le_one _
      nlinarith [mul_nonneg ht.le (Real.exp_pos (-t)).le]
  have htop : IntegrableOn (fun u : ℝ => gC' β y (u + H * Complex.I)) (Ioi 0) := by
    have hb1 : IntegrableOn (fun u : ℝ =>
        Real.exp (-y * H) * Real.exp ((2 / Real.pi) * (H * Real.log H + H)) *
          (u * Real.exp (-(1 - 1 / Real.pi) * u))) (Ioi 0) :=
      ((integrableOn_pow_exp_neg_mul 1 hlam).congr_fun (fun u _ => by simp) measurableSet_Ioi).const_mul _
    have hb2 : IntegrableOn (fun u : ℝ =>
        Real.exp (-y * H) * Real.exp ((2 / Real.pi) * (H * Real.log H + H)) *
          (H * Real.exp (-(1 - 1 / Real.pi) * u))) (Ioi 0) :=
      ((integrableOn_exp_neg_mul_Ioi hlam).const_mul H).const_mul _
    refine (hb1.add hb2).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro u (hu : 0 < u)
      have hslit : (u : ℂ) + H * Complex.I ∈ Complex.slitPlane := Or.inl (by simp [hu])
      have hc : ContinuousAt (gC' β y) ((u : ℂ) + (H : ℂ) * Complex.I) := by
        unfold gC' gC
        exact ContinuousAt.mul (by fun_prop) (ContinuousAt.mul (by fun_prop)
          (Complex.continuous_cos.continuousAt.comp
            (ContinuousAt.mul (by fun_prop) (Complex.differentiableAt_log hslit).continuousAt)))
      exact (hc.comp (f := fun x : ℝ => (x : ℂ) + (H : ℂ) * Complex.I) (by fun_prop)).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      unfold gC'
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
      have hzn : ‖(u : ℂ) + H * Complex.I‖ ≤ u + H := by
        calc ‖(u : ℂ) + H * Complex.I‖ ≤ ‖(u : ℂ)‖ + ‖(H : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = u + H := by simp [Complex.norm_real, abs_of_pos hu, abs_of_nonneg (by linarith : (0 : ℝ) ≤ H)]
      have hg := norm_gC_top (y := y) hβ0 hβ1 hu hH
      have hmul := mul_le_mul hzn hg (norm_nonneg _) (by linarith)
      dsimp only [Pi.add_apply]; linarith
  have hshift := contour_shift_complex hβ0 hβ1 hy hH (gC' β y)
    (fun ε R hε hR => differentiableOn_gC' β y hε hR (by linarith)) hbot htop
    (fun r hr => by
      have hslit : (r : ℂ) * Complex.I ∈ Complex.slitPlane := Or.inr (by simp [hr.1.ne'])
      unfold gC' gC
      exact ContinuousAt.mul (by fun_prop) (ContinuousAt.mul (by fun_prop)
        (Complex.continuous_cos.continuousAt.comp
          (ContinuousAt.mul (by fun_prop) (Complex.differentiableAt_log hslit).continuousAt))))
    (Real.exp ((2 / Real.pi) * (H * Real.log H + H + 1))) (by positivity) 1
    (fun u r hu hr0 hrH => by
      unfold gC'
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, pow_one]
      have hzn : ‖(u : ℂ) + (r : ℂ) * Complex.I‖ ≤ u + H := by
        calc ‖(u : ℂ) + (r : ℂ) * Complex.I‖ ≤ ‖(u : ℂ)‖ + ‖(r : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = u + r := by simp [Complex.norm_real, abs_of_pos hu, abs_of_nonneg hr0]
          _ ≤ u + H := by linarith
      have hg := norm_gC_rect hβ0 hβ1 hy.le hu hr0 hrH hH
      calc ‖(u : ℂ) + (r : ℂ) * Complex.I‖ * ‖gC β y ((u : ℂ) + (r : ℂ) * Complex.I)‖
          ≤ (u + H) * (Real.exp ((2 / Real.pi) * (H * Real.log H + H + 1)) * Real.exp (-(1 - 1 / Real.pi) * u)) :=
            mul_le_mul hzn hg (norm_nonneg _) (by linarith)
        _ = Real.exp ((2 / Real.pi) * (H * Real.log H + H + 1)) * (u + H) * Real.exp (-(1 - 1 / Real.pi) * u) := by ring)
  have hre := congrArg Complex.re hshift
  rw [Complex.add_re] at hre
  have hF'_eq : F' β y = (∫ t in Ioi (0 : ℝ), gC' β y (t : ℂ)).re := by
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hbot]
    unfold F'
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    exact (gC'_real_re β y t ht).symm
  have hV'_eq : (Complex.I • ∫ r in (0 : ℝ)..H, gC' β y ((r : ℂ) * Complex.I)).re =
      ∫ r in (0 : ℝ)..H, (-r) * (Real.exp (-y * r) * Vfun β r) := by
    rw [← intervalIntegral.integral_smul, intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith)]
    have hintV' : IntegrableOn (fun r : ℝ => Complex.I • gC' β y ((r : ℂ) * Complex.I)) (Ioc 0 H) := by
      have hC : IntegrableOn (fun _ : ℝ => H * Real.exp ((2 / Real.pi) * (H * Real.log H + H + 1))) (Ioc 0 H) :=
        integrableOn_const (by simp)
      refine hC.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
        intro r hr
        have hslit : (r : ℂ) * Complex.I ∈ Complex.slitPlane := Or.inr (by simp [hr.1.ne'])
        have hcont : ContinuousAt (fun z : ℂ => Complex.I * gC' β y z) ((r : ℂ) * Complex.I) := by
          unfold gC' gC
          exact ContinuousAt.mul continuousAt_const (ContinuousAt.mul (by fun_prop)
            (ContinuousAt.mul (by fun_prop) (Complex.continuous_cos.continuousAt.comp
              (ContinuousAt.mul (by fun_prop) (Complex.differentiableAt_log hslit).continuousAt))))
        exact (hcont.comp (f := fun x : ℝ => (x : ℂ) * Complex.I) (by fun_prop)).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        rw [smul_eq_mul, norm_mul, Complex.norm_I, one_mul]
        unfold gC'
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_real, Complex.norm_I,
          mul_one, Real.norm_eq_abs, abs_of_pos hr.1]
        have hcont : ContinuousAt (fun u : ℝ => ‖gC β y ((u : ℂ) + (r : ℂ) * Complex.I)‖) 0 := by
          have hslit : ((0 : ℝ) : ℂ) + (r : ℂ) * Complex.I ∈ Complex.slitPlane := Or.inr (by simp [hr.1.ne'])
          have hc : ContinuousAt (fun z : ℂ => gC β y z) (((0 : ℝ) : ℂ) + (r : ℂ) * Complex.I) := by
            unfold gC
            exact ContinuousAt.mul (by fun_prop) (Complex.continuous_cos.continuousAt.comp
              (ContinuousAt.mul (by fun_prop) (Complex.differentiableAt_log hslit).continuousAt))
          exact (hc.comp (f := fun u : ℝ => (u : ℂ) + (r : ℂ) * Complex.I) (by fun_prop)).norm
        have hle : ∀ᶠ (u : ℝ) in 𝓝[>] (0 : ℝ), ‖gC β y ((u : ℂ) + (r : ℂ) * Complex.I)‖ ≤
            Real.exp ((2 / Real.pi) * (H * Real.log H + H + 1)) := by
          filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
          have hb := norm_gC_rect hβ0 hβ1 hy.le hu hr.1.le hr.2 hH
          have hexp1 : Real.exp (-(1 - 1 / Real.pi) * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          exact hb.trans (mul_le_of_le_one_right (by positivity) hexp1)
        have hres : ‖gC β y ((r : ℂ) * Complex.I)‖ ≤ Real.exp ((2 / Real.pi) * (H * Real.log H + H + 1)) := by
          simpa using le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hle
        exact mul_le_mul hr.2 hres (norm_nonneg _) (by linarith)
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hintV']
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    simpa [smul_eq_mul] using I_mul_gC'_imag_re β y r hr.1
  rw [hF'_eq, hre, hV'_eq]

lemma F_horiz_bound {β y H : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hH : 1 ≤ H) :
    |(∫ u in Ioi (0 : ℝ), gC β y (u + H * Complex.I)).re| ≤ CF H * Real.exp (-y * H) := by
  have hlam : 0 < 1 - 1 / Real.pi := one_sub_inv_pi_pos
  calc |(∫ u in Ioi (0 : ℝ), gC β y (u + H * Complex.I)).re|
      ≤ ‖∫ u in Ioi (0 : ℝ), gC β y (u + H * Complex.I)‖ := Complex.abs_re_le_norm _
    _ ≤ ∫ u in Ioi (0 : ℝ), ‖gC β y (u + H * Complex.I)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u in Ioi (0 : ℝ),
          Real.exp (-y * H) * Real.exp ((2 / Real.pi) * (H * Real.log H + H)) *
            Real.exp (-(1 - 1 / Real.pi) * u) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          ((integrableOn_exp_neg_mul_Ioi hlam).const_mul _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact norm_gC_top hβ0 hβ1 hu hH
    _ = CF H * Real.exp (-y * H) := by
        rw [integral_const_mul, integral_exp_neg_mul_Ioi hlam]
        unfold CF; ring

lemma F'_horiz_bound {β y H : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hH : 1 ≤ H) :
    |(∫ u in Ioi (0 : ℝ), gC' β y (u + H * Complex.I)).re| ≤ CFp H * Real.exp (-y * H) := by
  have hlam : 0 < 1 - 1 / Real.pi := one_sub_inv_pi_pos
  set K : ℝ := Real.exp (-y * H) * Real.exp ((2 / Real.pi) * (H * Real.log H + H))
  have hb1 : IntegrableOn (fun u : ℝ => K * (u * Real.exp (-(1 - 1 / Real.pi) * u))) (Ioi 0) :=
    ((integrableOn_pow_exp_neg_mul 1 hlam).congr_fun (fun u _ => by simp) measurableSet_Ioi).const_mul K
  have hb2 : IntegrableOn (fun u : ℝ => K * (H * Real.exp (-(1 - 1 / Real.pi) * u))) (Ioi 0) :=
    ((integrableOn_exp_neg_mul_Ioi hlam).const_mul H).const_mul K
  calc |(∫ u in Ioi (0 : ℝ), gC' β y (u + H * Complex.I)).re|
      ≤ ‖∫ u in Ioi (0 : ℝ), gC' β y (u + H * Complex.I)‖ := Complex.abs_re_le_norm _
    _ ≤ ∫ u in Ioi (0 : ℝ), ‖gC' β y (u + H * Complex.I)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u in Ioi (0 : ℝ),
          (K * (u * Real.exp (-(1 - 1 / Real.pi) * u)) + K * (H * Real.exp (-(1 - 1 / Real.pi) * u))) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hb1.add hb2) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
        unfold gC'
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
        have hzn : ‖(u : ℂ) + H * Complex.I‖ ≤ u + H := by
          calc ‖(u : ℂ) + H * Complex.I‖ ≤ ‖(u : ℂ)‖ + ‖(H : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = u + H := by simp [Complex.norm_real, abs_of_pos hu, abs_of_nonneg (by linarith : (0 : ℝ) ≤ H)]
        have hg := norm_gC_top (y := y) hβ0 hβ1 hu hH
        have hmul := mul_le_mul hzn hg (norm_nonneg _) (by linarith)
        dsimp only [K]; linarith
    _ = CFp H * Real.exp (-y * H) := by
        rw [integral_add hb1 hb2, integral_const_mul, integral_const_mul, integral_const_mul]
        have hi1 : (∫ u in Ioi (0 : ℝ), u * Real.exp (-(1 - 1 / Real.pi) * u)) =
            1 / (1 - 1 / Real.pi) ^ 2 := by
          simpa using integral_pow_exp_neg_mul 1 hlam
        rw [hi1, integral_exp_neg_mul_Ioi hlam]
        unfold CFp; dsimp only [K]; ring

end FSC

end

/-! ## Part 2: Analytic Region III (y >= 11) -/
section

namespace FSC_Tail

open MeasureTheory Filter Topology Real Set
open scoped Real

noncomputable def c0 : ℝ := 2 / Real.pi

noncomputable def Vfun (β r : ℝ) : ℝ :=
  Real.sin r * Real.cos (β * r) * Real.cosh ((2 * β / Real.pi) * r * Real.log (1 / r)) +
  Real.cos r * Real.sin (β * r) * Real.sinh ((2 * β / Real.pi) * r * Real.log (1 / r))

noncomputable def CF (H : ℝ) : ℝ :=
  Real.exp ((2 / Real.pi) * (H * Real.log H + H)) / (1 - 1 / Real.pi)

noncomputable def CFp (H : ℝ) : ℝ :=
  Real.exp ((2 / Real.pi) * (H * Real.log H + H)) *
    (1 / (1 - 1 / Real.pi) ^ 2 + H / (1 - 1 / Real.pi))

noncomputable def I_gamma (n : ℕ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), u ^ n * Real.log u * Real.exp (-u)

noncomputable def J_gamma (n : ℕ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), u ^ n * (Real.log u) ^ 2 * Real.exp (-u)

/-! ### Elementary trig, hyperbolic, log, and exp inequalities -/

lemma continuousWithinAt_Ici_of_tendsto_nhdsGT {f : ℝ → ℝ} {a : ℝ}
    (hright : Tendsto f (𝓝[>] a) (𝓝 (f a))) : ContinuousWithinAt f (Ici a) a := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.mp hright ε hε
  refine ⟨δ, hδ, fun x hx hxd => ?_⟩
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hpos
  · simpa using hε
  · exact h hpos hxd

lemma continuousAt_Vfun {β r : ℝ} (hr : r ≠ 0) : ContinuousAt (Vfun β) r := by
  unfold Vfun
  have hlog : ContinuousAt (fun x : ℝ => (2 * β / Real.pi) * x * Real.log (1 / x)) r :=
    (continuousAt_const.mul continuousAt_id).mul
      ((Real.continuousAt_log (one_div_ne_zero hr)).comp (continuousAt_const.div continuousAt_id hr))
  have h1 : ContinuousAt (fun x : ℝ => Real.sin x * Real.cos (β * x) *
      Real.cosh ((2 * β / Real.pi) * x * Real.log (1 / x))) r :=
    (Real.continuous_sin.continuousAt.mul (Real.continuous_cos.continuousAt.comp (continuousAt_const.mul continuousAt_id))).mul
      (Real.continuous_cosh.continuousAt.comp hlog)
  have h2 : ContinuousAt (fun x : ℝ => Real.cos x * Real.sin (β * x) *
      Real.sinh ((2 * β / Real.pi) * x * Real.log (1 / x))) r :=
    (Real.continuous_cos.continuousAt.mul (Real.continuous_sin.continuousAt.comp (continuousAt_const.mul continuousAt_id))).mul
      (Real.continuous_sinh.continuousAt.comp hlog)
  exact h1.add h2

lemma sin_ge_sub_cube {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have h1 : ∀ t ≥ (0 : ℝ), 1 - t ^ 2 / 2 ≤ Real.cos t := by
    intro t ht
    have hm : MonotoneOn (fun u => Real.cos u - (1 - u ^ 2 / 2)) (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (Real.continuous_cos.sub (by fun_prop)).continuousOn
      · intro u _; exact ((Real.hasDerivAt_cos u).sub ((hasDerivAt_const u 1).sub
          ((hasDerivAt_pow 2 u).div_const 2))).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu0 : 0 ≤ u := interior_subset hu
        have hd : HasDerivAt (fun v : ℝ => Real.cos v - (1 - v ^ 2 / 2)) (-Real.sin u + u) u :=
          ((Real.hasDerivAt_cos u).sub ((hasDerivAt_const u 1).sub ((hasDerivAt_pow 2 u).div_const 2))).congr_deriv (by ring)
        rw [hd.deriv]
        linarith [Real.sin_le hu0]
    have h0 := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    simp at h0; linarith
  have hm : MonotoneOn (fun u => Real.sin u - (u - u ^ 3 / 6)) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_sin.sub (by fun_prop)).continuousOn
    · intro u _; exact ((Real.hasDerivAt_sin u).sub ((hasDerivAt_id u).sub
        ((hasDerivAt_pow 3 u).div_const 6))).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu0 : 0 ≤ u := interior_subset hu
      have hd : HasDerivAt (fun v : ℝ => Real.sin v - (v - v ^ 3 / 6)) (Real.cos u - (1 - u ^ 2 / 2)) u :=
        ((Real.hasDerivAt_sin u).sub ((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6))).congr_deriv (by ring)
      rw [hd.deriv]; linarith [h1 u hu0]
  have h0 := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp at h0; linarith

lemma cos_ge_one_sub_sq_div_two (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have := Real.cos_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring, Real.cos_sq'] at this; linarith
  have hs : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    nlinarith [sq_abs (Real.sin (x / 2)), sq_abs (x / 2), abs_nonneg (Real.sin (x / 2)), abs_nonneg (x / 2)]
  linarith

lemma cos_le_one_sub_sq_add_quad {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hm : MonotoneOn (fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((by fun_prop : Continuous fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24).sub Real.continuous_cos).continuousOn
    · intro u _
      exact ((((hasDerivAt_const u 1).sub ((hasDerivAt_pow 2 u).div_const 2)).add
        ((hasDerivAt_pow 4 u).div_const 24)).sub (Real.hasDerivAt_cos u)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu0 : 0 ≤ u := interior_subset hu
      have hd : HasDerivAt (fun v : ℝ => 1 - v ^ 2 / 2 + v ^ 4 / 24 - Real.cos v) (Real.sin u - (u - u ^ 3 / 6)) u :=
        ((((hasDerivAt_const u 1).sub ((hasDerivAt_pow 2 u).div_const 2)).add
          ((hasDerivAt_pow 4 u).div_const 24)).sub (Real.hasDerivAt_cos u)).congr_deriv (by ring)
      rw [hd.deriv]; linarith [sin_ge_sub_cube hu0]
  have h0 := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp at h0; linarith

lemma sin_le_sub_cube_add_fifth {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have hm : MonotoneOn (fun u => (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((by fun_prop : Continuous fun u : ℝ => u - u ^ 3 / 6 + u ^ 5 / 120).sub Real.continuous_sin).continuousOn
    · intro u _
      exact ((((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
        ((hasDerivAt_pow 5 u).div_const 120)).sub (Real.hasDerivAt_sin u)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu0 : 0 ≤ u := interior_subset hu
      have hd : HasDerivAt (fun v : ℝ => v - v ^ 3 / 6 + v ^ 5 / 120 - Real.sin v)
          ((1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u) u :=
        ((((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
          ((hasDerivAt_pow 5 u).div_const 120)).sub (Real.hasDerivAt_sin u)).congr_deriv (by ring)
      rw [hd.deriv]; linarith [cos_le_one_sub_sq_add_quad hu0]
  have h0 := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp at h0; linarith

lemma cosh_le_quad {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) :
    Real.cosh x ≤ 1 + (51 / 100) * x ^ 2 := by
  have h1 := Real.exp_bound (x := x) (n := 4) (by rw [abs_of_nonneg hx0]; linarith) (by norm_num)
  have h2 := Real.exp_bound (x := -x) (n := 4) (by rw [abs_neg, abs_of_nonneg hx0]; linarith) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at h1 h2
  rw [abs_le] at h1 h2
  rw [Real.cosh_eq]
  have hx4 : x ^ 4 ≤ (1 / 16) * x ^ 2 := by
    have : x ^ 2 ≤ 1 / 16 := by nlinarith
    have h4 : x ^ 4 = x ^ 2 * x ^ 2 := by ring
    rw [h4]; nlinarith [sq_nonneg x]
  have hax : |x| = x := abs_of_nonneg hx0
  have han : |-x| = x := by rw [abs_neg, hax]
  rw [hax] at h1; rw [han] at h2
  norm_num at h1 h2
  nlinarith

lemma sinh_ge_self {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  have hm : MonotoneOn (fun u => Real.sinh u - u) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_sinh.sub continuous_id).continuousOn
    · intro u _; exact ((Real.hasDerivAt_sinh u).sub (hasDerivAt_id u)).differentiableAt.differentiableWithinAt
    · intro u _
      have hd : HasDerivAt (fun v : ℝ => Real.sinh v - v) (Real.cosh u - 1) u :=
        (Real.hasDerivAt_sinh u).sub (hasDerivAt_id u)
      rw [hd.deriv]
      linarith [Real.one_le_cosh u]
  have h0 := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [Real.sinh_zero, sub_self] at h0
  linarith

lemma sinh_le_add_cube {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) :
    Real.sinh x ≤ x + x ^ 3 / 5 := by
  have hm : MonotoneOn (fun u => u + u ^ 3 / 5 - Real.sinh u) (Icc 0 (1 / 4)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 4))
    · exact ((by fun_prop : Continuous fun u : ℝ => u + u ^ 3 / 5).sub Real.continuous_sinh).continuousOn
    · intro u _
      exact (((hasDerivAt_id u).add ((hasDerivAt_pow 3 u).div_const 5)).sub
        (Real.hasDerivAt_sinh u)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' := interior_subset hu
      have hd : HasDerivAt (fun v : ℝ => v + v ^ 3 / 5 - Real.sinh v) (1 + (3 / 5) * u ^ 2 - Real.cosh u) u :=
        (((hasDerivAt_id u).add ((hasDerivAt_pow 3 u).div_const 5)).sub (Real.hasDerivAt_sinh u)).congr_deriv (by ring)
      rw [hd.deriv]
      have hc := cosh_le_quad hu'.1 hu'.2
      nlinarith
  have h0 := hm ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  simp only [zero_pow (by norm_num : 3 ≠ 0), zero_div, add_zero, Real.sinh_zero, sub_self] at h0
  linarith

lemma mul_log_inv_le_inv_e {r : ℝ} (hr : 0 < r) : r * Real.log (1 / r) ≤ Real.exp (-1) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < Real.exp (-1) / r by positivity)
  rw [Real.log_div (Real.exp_pos _).ne' hr.ne', Real.log_exp] at h
  rw [one_div, Real.log_inv]
  have hmul : r * (-1 - Real.log r) ≤ r * (Real.exp (-1) / r - 1) :=
    mul_le_mul_of_nonneg_left h hr.le
  have hsimp : r * (Real.exp (-1) / r - 1) = Real.exp (-1) - r := by field_simp [hr.ne']
  linarith

lemma exp_ge_cubic_nonpos {t : ℝ} (ht : t ≤ 0) :
    1 + t + t ^ 2 / 2 + t ^ 3 / 6 ≤ Real.exp t := by
  have h1 : ∀ u : ℝ, 0 ≤ Real.exp u - (1 + u) := fun u => by linarith [Real.add_one_le_exp u]
  have h2 : ∀ u ≤ (0 : ℝ), Real.exp u - (1 + u + u ^ 2 / 2) ≤ 0 := by
    intro u hu
    have hm : MonotoneOn (fun x => Real.exp x - (1 + x + x ^ 2 / 2)) (Iic 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Iic 0)
      · exact (Real.continuous_exp.sub (by fun_prop)).continuousOn
      · intro x _; exact ((Real.hasDerivAt_exp x).sub (((hasDerivAt_const x 1).add (hasDerivAt_id x)).add
          ((hasDerivAt_pow 2 x).div_const 2))).differentiableAt.differentiableWithinAt
      · intro x _
        have hd : HasDerivAt (fun v : ℝ => Real.exp v - (1 + v + v ^ 2 / 2)) (Real.exp x - (1 + x)) x :=
          ((Real.hasDerivAt_exp x).sub (((hasDerivAt_const x 1).add (hasDerivAt_id x)).add
            ((hasDerivAt_pow 2 x).div_const 2))).congr_deriv (by ring)
        rw [hd.deriv]; linarith [h1 x]
    have h0 := hm (Set.mem_Iic.mpr hu) (Set.mem_Iic.mpr le_rfl) hu
    simp at h0; linarith
  have ha : AntitoneOn (fun x => Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)) (Iic 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic 0)
    · exact (Real.continuous_exp.sub (by fun_prop)).continuousOn
    · intro x _; exact ((Real.hasDerivAt_exp x).sub ((((hasDerivAt_const x 1).add (hasDerivAt_id x)).add
        ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_pow 3 x).div_const 6))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : x ≤ 0 := Set.mem_Iic.mp (interior_subset hx)
      have hd : HasDerivAt (fun v : ℝ => Real.exp v - (1 + v + v ^ 2 / 2 + v ^ 3 / 6))
          (Real.exp x - (1 + x + x ^ 2 / 2)) x :=
        ((Real.hasDerivAt_exp x).sub ((((hasDerivAt_const x 1).add (hasDerivAt_id x)).add
          ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_pow 3 x).div_const 6))).congr_deriv (by ring)
      rw [hd.deriv]; linarith [h2 x hx0]
  have h0 := ha (Set.mem_Iic.mpr ht) (Set.mem_Iic.mpr le_rfl) ht
  simp at h0; linarith

lemma exp_ge_quad_nonneg {t : ℝ} (ht : 0 ≤ t) :
    1 + t + t ^ 2 / 2 ≤ Real.exp t := by
  have hm : MonotoneOn (fun x => Real.exp x - (1 + x + x ^ 2 / 2)) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_exp.sub (by fun_prop)).continuousOn
    · intro x _; exact ((Real.hasDerivAt_exp x).sub (((hasDerivAt_const x 1).add (hasDerivAt_id x)).add
        ((hasDerivAt_pow 2 x).div_const 2))).differentiableAt.differentiableWithinAt
    · intro x _
      have hd : HasDerivAt (fun v : ℝ => Real.exp v - (1 + v + v ^ 2 / 2)) (Real.exp x - (1 + x)) x :=
        ((Real.hasDerivAt_exp x).sub (((hasDerivAt_const x 1).add (hasDerivAt_id x)).add
          ((hasDerivAt_pow 2 x).div_const 2))).congr_deriv (by ring)
      rw [hd.deriv]; linarith [Real.add_one_le_exp x]
  have h0 := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp at h0; linarith

lemma abs_log_le_inv_of_Ioc01 {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) : |Real.log u| ≤ 1 / u := by
  rw [abs_of_nonpos (Real.log_nonpos hu0.le hu1)]
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 / u by positivity)
  rw [one_div, Real.log_inv, ← one_div] at h
  linarith

/-! ### Pointwise bounds on `Vfun` on `(0, 3/2]` -/

lemma Vfun_nonneg {β r : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hr0 : 0 < r) (hrH : r ≤ 3 / 2) :
    0 ≤ Vfun β r := by
  unfold Vfun
  have hpi2 : 3 / 2 < Real.pi / 2 := by linarith [Real.pi_gt_d4]
  have hsin_r : 0 ≤ Real.sin r := Real.sin_nonneg_of_nonneg_of_le_pi hr0.le (by linarith [Real.pi_gt_d4])
  have hcos_r : 0 ≤ Real.cos r := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hsin_br : 0 ≤ Real.sin (β * r) := Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith [Real.pi_gt_d4])
  have hcos_br : 0 ≤ Real.cos (β * r) := Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
  have hdiff : 0 ≤ Real.sin r * Real.cos (β * r) - Real.cos r * Real.sin (β * r) := by
    rw [← Real.sin_sub]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith [Real.pi_gt_d4])
  set b : ℝ := (2 * β / Real.pi) * r * Real.log (1 / r)
  have hch_sh : |Real.sinh b| ≤ Real.cosh b := by
    rw [abs_le, Real.sinh_eq, Real.cosh_eq]
    constructor <;> linarith [Real.exp_pos b, Real.exp_pos (-b)]
  have h1 : Real.cos r * Real.sin (β * r) * |Real.sinh b| ≤ Real.sin r * Real.cos (β * r) * Real.cosh b :=
    mul_le_mul (by linarith) hch_sh (abs_nonneg _) (mul_nonneg hsin_r hcos_br)
  have h2 : -Real.sinh b ≤ |Real.sinh b| := neg_le_abs _
  nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hcos_r hsin_br)]

lemma Vfun_le_on_Icc_1_32 {β r : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hr1 : 1 ≤ r) (hrH : r ≤ 3 / 2) :
    Vfun β r ≤ 3 / 2 := by
  unfold Vfun
  have hpi2 : 3 / 2 < Real.pi / 2 := by linarith [Real.pi_gt_d4]
  have hsin_r : 0 ≤ Real.sin r := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_d4])
  have hcos_r : 0 ≤ Real.cos r := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hsin_br : 0 ≤ Real.sin (β * r) := Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith [Real.pi_gt_d4])
  have hcos_br : 0 ≤ Real.cos (β * r) := Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
  set b : ℝ := (2 * β / Real.pi) * r * Real.log (1 / r)
  have hlog_np : Real.log (1 / r) ≤ 0 := by
    rw [one_div, Real.log_inv]; linarith [Real.log_nonneg hr1]
  have hb_np : b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog_np
  have hsh_np : Real.sinh b ≤ 0 := Real.sinh_nonpos_iff.mpr hb_np
  have hterm2 : Real.cos r * Real.sin (β * r) * Real.sinh b ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hcos_r hsin_br) hsh_np
  have hlog_bd : Real.log r ≤ 1 / 2 := by linarith [Real.log_le_sub_one_of_pos (show 0 < r by linarith)]
  have hnb_le : -b ≤ 1 / 2 := by
    dsimp only [b]; rw [one_div, Real.log_inv]
    have hpi : 3 < Real.pi := by linarith [Real.pi_gt_d4]
    have h1 : 2 * β / Real.pi ≤ 2 / 3 := by
      rw [div_le_div_iff₀ Real.pi_pos (by norm_num)]; nlinarith
    have h2 : r * Real.log r ≤ (3 / 2) * (1 / 2) :=
      mul_le_mul hrH hlog_bd (Real.log_nonneg hr1) (by norm_num)
    have hnn : 0 ≤ r * Real.log r := mul_nonneg (by linarith) (Real.log_nonneg hr1)
    nlinarith [mul_le_mul h1 h2 hnn (by norm_num)]
  have hch_le : Real.cosh b ≤ 3 / 2 := by
    rw [← Real.cosh_neg]
    have h1 := Real.exp_bound (x := -b) (n := 3) (by rw [abs_of_nonneg (by linarith)]; linarith) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at h1
    rw [abs_le] at h1
    rw [Real.cosh_eq]
    have heb : Real.exp (-(-b)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hax : |-b| = -b := abs_of_nonneg (by linarith)
    rw [hax] at h1; norm_num at h1
    nlinarith [sq_nonneg (-b)]
  have hsc : Real.sin r * Real.cos (β * r) ≤ 1 := by
    calc Real.sin r * Real.cos (β * r) ≤ 1 * 1 :=
          mul_le_mul (Real.sin_le_one r) (Real.cos_le_one _) hcos_br zero_le_one
      _ = 1 := one_mul 1
  nlinarith [mul_le_mul hsc hch_le (Real.cosh_pos b).le zero_le_one]

lemma Vfun_lower_Ioc_01 {β r : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    r - r ^ 3 / 6 + β ^ 2 * ((2 / Real.pi) * r ^ 2 * Real.log (1 / r) - (2 / 3) * r ^ 3) ≤ Vfun β r := by
  unfold Vfun
  set L : ℝ := Real.log (1 / r)
  set b : ℝ := (2 * β / Real.pi) * r * L
  have hL : 0 ≤ L := by dsimp only [L]; rw [one_div, Real.log_inv]; linarith [Real.log_nonpos hr0.le hr1]
  have hb : 0 ≤ b := by positivity
  have hbr0 : 0 ≤ β * r := by positivity
  have hbr1 : β * r ≤ 1 := by nlinarith
  have hsin_r := sin_ge_sub_cube hr0.le
  have hcos_br := cos_ge_one_sub_sq_div_two (β * r)
  have hch : 1 ≤ Real.cosh b := Real.one_le_cosh b
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  have hsin_r_nn : 0 ≤ r - r ^ 3 / 6 := by
    have : r - r ^ 3 / 6 = r * (1 - r ^ 2 / 6) := by ring
    rw [this]; nlinarith
  have hcos_br_nn : 0 ≤ 1 - (β * r) ^ 2 / 2 := by nlinarith
  have hterm1 : r - r ^ 3 / 6 - (β ^ 2 / 2) * r ^ 3 ≤ Real.sin r * Real.cos (β * r) * Real.cosh b := by
    have hsc : (r - r ^ 3 / 6) * (1 - (β * r) ^ 2 / 2) ≤ Real.sin r * Real.cos (β * r) :=
      mul_le_mul hsin_r hcos_br hcos_br_nn (by linarith)
    have hmul : (r - r ^ 3 / 6) * (1 - (β * r) ^ 2 / 2) ≤ Real.sin r * Real.cos (β * r) * Real.cosh b :=
      hsc.trans (le_mul_of_one_le_right (by nlinarith) hch)
    have hpos_r5 : 0 ≤ (r ^ 3 / 6) * ((β * r) ^ 2 / 2) := by positivity
    nlinarith
  have hcos_r := cos_ge_one_sub_sq_div_two r
  have hsin_br := sin_ge_sub_cube hbr0
  have hsh := sinh_ge_self hb
  have hterm2 : β ^ 2 * ((2 / Real.pi) * r ^ 2 * L - (1 / 6) * r ^ 3) ≤
      Real.cos r * Real.sin (β * r) * Real.sinh b := by
    have hbr_nn : 0 ≤ β * r - (β * r) ^ 3 / 6 := by
      have : β * r - (β * r) ^ 3 / 6 = (β * r) * (1 - (β * r) ^ 2 / 6) := by ring
      rw [this]; nlinarith
    have hcs : (1 - r ^ 2 / 2) * (β * r - (β * r) ^ 3 / 6) ≤ Real.cos r * Real.sin (β * r) :=
      mul_le_mul hcos_r hsin_br hbr_nn (by nlinarith)
    have hcs_ge : (β * r) * (1 - (2 / 3) * r ^ 2) ≤ (1 - r ^ 2 / 2) * (β * r - (β * r) ^ 3 / 6) := by
      have hb2 : β ^ 2 ≤ 1 := by nlinarith
      have h1 : (β * r) ^ 3 ≤ β * r ^ 3 := by
        have : β * r ^ 3 - (β * r) ^ 3 = β * r ^ 3 * (1 - β ^ 2) := by ring
        nlinarith [mul_nonneg (mul_nonneg hβ0 (pow_nonneg hr0.le 3)) (sub_nonneg.mpr hb2)]
      nlinarith [mul_nonneg (show 0 ≤ r ^ 2 / 2 by positivity) (show 0 ≤ (β * r) ^ 3 / 6 by positivity)]
    have hcs_nn : 0 ≤ Real.cos r * Real.sin (β * r) := le_trans (mul_nonneg (by nlinarith) hbr_nn) hcs
    have hmul := mul_le_mul (hcs_ge.trans hcs) hsh hb hcs_nn
    have hrL : r * L ≤ 37 / 100 := by
      have he1 : Real.exp (-1) < 37 / 100 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith [Real.exp_one_gt_d9]
      exact (mul_log_inv_le_inv_e hr0).trans he1.le
    have hpi : 3 < Real.pi := by linarith [Real.pi_gt_d4]
    have hcoeff : (2 / 3) * (2 / Real.pi) * (r * L) ≤ 1 / 6 := by
      have h1 : 2 / Real.pi ≤ 2 / 3 := by rw [div_le_div_iff₀ Real.pi_pos (by norm_num)]; linarith
      nlinarith [mul_le_mul h1 hrL (by positivity) (by norm_num)]
    have hmul_b : (β * r) * (1 - (2 / 3) * r ^ 2) * b =
        β ^ 2 * ((2 / Real.pi) * r ^ 2 * L - ((2 / 3) * (2 / Real.pi) * (r * L)) * r ^ 3) := by
      dsimp only [b]; ring
    rw [hmul_b] at hmul
    have hsub : β ^ 2 * ((2 / Real.pi) * r ^ 2 * L - (1 / 6) * r ^ 3) ≤
        β ^ 2 * ((2 / Real.pi) * r ^ 2 * L - ((2 / 3) * (2 / Real.pi) * (r * L)) * r ^ 3) := by
      have : ((2 / 3) * (2 / Real.pi) * (r * L)) * r ^ 3 ≤ (1 / 6) * r ^ 3 :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)
      nlinarith [sq_nonneg β]
    exact hsub.trans hmul
  linarith

lemma Vfun_upper_Ioc_01 {β r : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Vfun β r ≤ r - r ^ 3 / 7 +
      β ^ 2 * ((2 / Real.pi) * r ^ 2 * Real.log (1 / r) - (11 / 28) * r ^ 3 +
        (224 / (100 * Real.pi ^ 2)) * r ^ 3 * (Real.log (1 / r)) ^ 2) := by
  unfold Vfun
  set L : ℝ := Real.log (1 / r)
  set b : ℝ := (2 * β / Real.pi) * r * L
  have hL : 0 ≤ L := by dsimp only [L]; rw [one_div, Real.log_inv]; linarith [Real.log_nonpos hr0.le hr1]
  have hb0 : 0 ≤ b := by positivity
  have hbr0 : 0 ≤ β * r := by positivity
  have hbr1 : β * r ≤ 1 := by nlinarith
  have hrL : r * L ≤ 37 / 100 := by
    have he1 : Real.exp (-1) < 37 / 100 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    exact (mul_log_inv_le_inv_e hr0).trans he1.le
  have hb1 : b ≤ 24 / 100 := by
    dsimp only [b]
    have hpi : 3.14 < Real.pi := by linarith [Real.pi_gt_d4]
    have h1 : 2 * β / Real.pi ≤ 2 / 3.14 := by
      rw [div_le_div_iff₀ Real.pi_pos (by norm_num)]; nlinarith
    have h2 := mul_le_mul h1 hrL (by positivity) (by norm_num)
    linarith [show 2 * β / Real.pi * r * L = (2 * β / Real.pi) * (r * L) by ring]
  have hb_quarter : b ≤ 1 / 4 := by linarith
  have hpi2 : 1 < Real.pi / 2 := by linarith [Real.pi_gt_d4]
  have hcos_br_nn : 0 ≤ Real.cos (β * r) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hsin_le : Real.sin r ≤ r * (1 - r ^ 2 / 7) := by
    have h := sin_le_sub_cube_add_fifth hr0.le
    have hr5 : r ^ 5 ≤ r ^ 3 := by
      have : r ^ 3 - r ^ 5 = r ^ 3 * (1 - r ^ 2) := by ring
      nlinarith [mul_nonneg (pow_nonneg hr0.le 3) (show 0 ≤ 1 - r ^ 2 by nlinarith)]
    nlinarith [pow_nonneg hr0.le 3]
  have hcos_br_le : Real.cos (β * r) ≤ 1 - (11 / 24) * (β * r) ^ 2 := by
    have h := cos_le_one_sub_sq_add_quad hbr0
    have h4 : (β * r) ^ 4 ≤ (β * r) ^ 2 := by
      have : (β * r) ^ 2 - (β * r) ^ 4 = (β * r) ^ 2 * (1 - (β * r) ^ 2) := by ring
      nlinarith [mul_nonneg (sq_nonneg (β * r)) (show 0 ≤ 1 - (β * r) ^ 2 by nlinarith)]
    linarith
  have hsc_le : Real.sin r * Real.cos (β * r) ≤ r - r ^ 3 / 7 - (11 / 28) * β ^ 2 * r ^ 3 := by
    have hmul := mul_le_mul hsin_le hcos_br_le hcos_br_nn (by
      have : 0 ≤ 1 - r ^ 2 / 7 := by nlinarith
      exact mul_nonneg hr0.le this)
    have halg : r * (1 - r ^ 2 / 7) * (1 - 11 / 24 * (β * r) ^ 2) =
        r - r ^ 3 / 7 - (11 / 24) * β ^ 2 * r ^ 3 + (11 / 168) * β ^ 2 * r ^ 5 := by ring
    rw [halg] at hmul
    have hr5 : r ^ 5 ≤ r ^ 3 := by
      have : r ^ 3 - r ^ 5 = r ^ 3 * (1 - r ^ 2) := by ring
      nlinarith [mul_nonneg (pow_nonneg hr0.le 3) (show 0 ≤ 1 - r ^ 2 by nlinarith)]
    have hb5 : β ^ 2 * r ^ 5 ≤ β ^ 2 * r ^ 3 := mul_le_mul_of_nonneg_left hr5 (sq_nonneg β)
    linarith
  have hch_sub : Real.sin r * Real.cos (β * r) * (Real.cosh b - 1) ≤ (51 / 100) * r * b ^ 2 := by
    have hch := cosh_le_quad hb0 hb_quarter
    have hsc_r : Real.sin r * Real.cos (β * r) ≤ r := by
      calc Real.sin r * Real.cos (β * r) ≤ r * 1 :=
            mul_le_mul (Real.sin_le hr0.le) (Real.cos_le_one _) hcos_br_nn hr0.le
        _ = r := mul_one r
    have h1 := mul_le_mul hsc_r (by linarith : Real.cosh b - 1 ≤ 51 / 100 * b ^ 2)
      (sub_nonneg.mpr (Real.one_le_cosh b)) hr0.le
    linarith
  have hterm1 : Real.sin r * Real.cos (β * r) * Real.cosh b ≤
      r - r ^ 3 / 7 - (11 / 28) * β ^ 2 * r ^ 3 + (51 / 100) * r * b ^ 2 := by
    linarith
  have hterm2 : Real.cos r * Real.sin (β * r) * Real.sinh b ≤
      β ^ 2 * ((2 / Real.pi) * r ^ 2 * L) + (5 / 100) * r * b ^ 2 := by
    have hsh_nn : 0 ≤ Real.sinh b := Real.sinh_nonneg_iff.mpr hb0
    have hsh_le := sinh_le_add_cube hb0 hb_quarter
    have hcs_le : Real.cos r * Real.sin (β * r) ≤ β * r := by
      calc Real.cos r * Real.sin (β * r) ≤ 1 * (β * r) :=
            mul_le_mul (Real.cos_le_one r) (Real.sin_le hbr0)
              (Real.sin_nonneg_of_nonneg_of_le_pi hbr0 (by linarith [Real.pi_gt_d4])) zero_le_one
        _ = β * r := one_mul _
    have hmul := mul_le_mul hcs_le hsh_le hsh_nn hbr0
    have hrb : β * r * b = β ^ 2 * ((2 / Real.pi) * r ^ 2 * L) := by dsimp only [b]; ring
    have hcube : (β * r) * (b ^ 3 / 5) ≤ (5 / 100) * r * b ^ 2 := by
      have hbb : β * b ≤ 24 / 100 := by nlinarith
      have : (β * r) * (b ^ 3 / 5) = ((β * b) / 5) * (r * b ^ 2) := by ring
      rw [this]
      have : (β * b) / 5 ≤ 5 / 100 := by linarith
      nlinarith [mul_nonneg hr0.le (sq_nonneg b)]
    nlinarith [hmul, hrb, hcube]
  have hrb2 : (51 / 100) * r * b ^ 2 + (5 / 100) * r * b ^ 2 =
      β ^ 2 * ((224 / (100 * Real.pi ^ 2)) * r ^ 3 * L ^ 2) := by
    dsimp only [b]; ring
  linarith

/-! ### Gamma-log integrability and IBP recurrences -/

lemma integrableOn_pow_exp_neg (m : ℕ) :
    IntegrableOn (fun u : ℝ => u ^ m * Real.exp (-u)) (Ioi 0) := by
  have hb : IntegrableOn (fun u : ℝ => ((m.factorial : ℝ) / (1 / 2 : ℝ) ^ m) * Real.exp (-(1 / 2 : ℝ) * u)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul _
  refine hb.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  have hpow := Real.pow_div_factorial_le_exp (u / 2) (by positivity) m
  have hfac : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h1 : (u / 2) ^ m ≤ (m.factorial : ℝ) * Real.exp (u / 2) := (div_le_iff₀ hfac).mp hpow |>.trans_eq (by ring)
  have h2 : u ^ m ≤ ((m.factorial : ℝ) / (1 / 2 : ℝ) ^ m) * Real.exp (u / 2) := by
    rw [div_pow] at h1
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have : (1 / 2 : ℝ) ^ m = ((2 : ℝ) ^ m)⁻¹ := by rw [one_div, inv_pow]
    rw [this, div_inv_eq_mul]
    have := (div_le_iff₀ h2m).mp h1
    linarith
  calc u ^ m * Real.exp (-u) ≤ ((m.factorial : ℝ) / (1 / 2 : ℝ) ^ m * Real.exp (u / 2)) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = ((m.factorial : ℝ) / (1 / 2 : ℝ) ^ m) * Real.exp (-(1 / 2 : ℝ) * u) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

lemma integrableOn_I_gamma (n : ℕ) (hn : 1 ≤ n) :
    IntegrableOn (fun u : ℝ => u ^ n * Real.log u * Real.exp (-u)) (Ioi 0) := by
  have hb : IntegrableOn (fun u : ℝ => u ^ (n - 1) * Real.exp (-u) + u ^ (n + 1) * Real.exp (-u)) (Ioi 0) :=
    (integrableOn_pow_exp_neg (n - 1)).add (integrableOn_pow_exp_neg (n + 1))
  refine hb.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro u (hu : 0 < u)
    have hu0 : u ≠ 0 := hu.ne'
    exact (by fun_prop : ContinuousAt (fun x : ℝ => x ^ n * Real.log x * Real.exp (-x)) u).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (pow_pos hu n), abs_of_pos (Real.exp_pos _)]
    have habs : |Real.log u| ≤ 1 / u + u := by
      by_cases h1 : 1 ≤ u
      · rw [abs_of_nonneg (Real.log_nonneg h1)]
        linarith [Real.log_le_sub_one_of_pos hu, show (0 : ℝ) < 1 / u by positivity]
      · push Not at h1
        have h := abs_log_le_inv_of_Ioc01 hu h1.le
        linarith
    have hpow : u ^ n * (1 / u + u) = u ^ (n - 1) + u ^ (n + 1) := by
      cases n with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel, pow_succ]
        field_simp [hu.ne']
    calc u ^ n * |Real.log u| * Real.exp (-u)
        ≤ u ^ n * (1 / u + u) * Real.exp (-u) := by gcongr
      _ = u ^ (n - 1) * Real.exp (-u) + u ^ (n + 1) * Real.exp (-u) := by rw [hpow]; ring

lemma integrableOn_J_gamma (n : ℕ) (hn : 2 ≤ n) :
    IntegrableOn (fun u : ℝ => u ^ n * (Real.log u) ^ 2 * Real.exp (-u)) (Ioi 0) := by
  have hb : IntegrableOn (fun u : ℝ =>
      2 * (u ^ (n - 2) * Real.exp (-u)) + 2 * (u ^ (n + 2) * Real.exp (-u))) (Ioi 0) :=
    ((integrableOn_pow_exp_neg (n - 2)).const_mul 2).add ((integrableOn_pow_exp_neg (n + 2)).const_mul 2)
  refine hb.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro u (hu : 0 < u)
    have hu0 : u ≠ 0 := hu.ne'
    exact (by fun_prop : ContinuousAt (fun x : ℝ => x ^ n * (Real.log x) ^ 2 * Real.exp (-x)) u).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have habs : |Real.log u| ≤ 1 / u + u := by
      by_cases h1 : 1 ≤ u
      · rw [abs_of_nonneg (Real.log_nonneg h1)]
        linarith [Real.log_le_sub_one_of_pos hu, show (0 : ℝ) < 1 / u by positivity]
      · push Not at h1
        linarith [abs_log_le_inv_of_Ioc01 hu h1.le]
    have hsq : (Real.log u) ^ 2 ≤ 2 / u ^ 2 + 2 * u ^ 2 := by
      have h1 : (Real.log u) ^ 2 ≤ (1 / u + u) ^ 2 := by
        nlinarith [sq_abs (Real.log u), abs_nonneg (Real.log u), show (0 : ℝ) ≤ 1 / u + u by positivity]
      have h2 : (1 / u + u) ^ 2 ≤ 2 * (1 / u) ^ 2 + 2 * u ^ 2 := by nlinarith [sq_nonneg (1 / u - u)]
      have h3 : 2 * (1 / u) ^ 2 = 2 / u ^ 2 := by ring
      linarith
    have hpow : u ^ n * (2 / u ^ 2 + 2 * u ^ 2) = 2 * u ^ (n - 2) + 2 * u ^ (n + 2) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      simp only [Nat.add_sub_cancel]
      have h1 : u ^ (m + 2) = u ^ m * u ^ 2 := pow_add u m 2
      have h2 : u ^ (m + 2 + 2) = u ^ (m + 2) * u ^ 2 := pow_add u (m + 2) 2
      rw [h2, h1]; field_simp [hu.ne']
    calc u ^ n * (Real.log u) ^ 2 * Real.exp (-u)
        ≤ u ^ n * (2 / u ^ 2 + 2 * u ^ 2) * Real.exp (-u) := by gcongr
      _ = 2 * (u ^ (n - 2) * Real.exp (-u)) + 2 * (u ^ (n + 2) * Real.exp (-u)) := by rw [hpow]; ring

lemma integral_pow_exp_neg_eq (m : ℕ) :
    (∫ u in Ioi (0 : ℝ), u ^ m * Real.exp (-u)) = (m.factorial : ℝ) := by
  induction m with
  | zero =>
    have h := integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
    simpa using h
  | succ m ih =>
    have hderiv : ∀ u ∈ Ioi (0 : ℝ),
        HasDerivAt (fun x : ℝ => -(x ^ (m + 1) * Real.exp (-x)))
          (u ^ (m + 1) * Real.exp (-u) - (m + 1 : ℝ) * (u ^ m * Real.exp (-u))) u := by
      intro u _
      have h1 := hasDerivAt_pow (m + 1) u
      have h2 : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-u) * (-1)) u := by
        simpa using (hasDerivAt_id u).neg.exp
      exact ((h1.mul h2).neg).congr_deriv (by push_cast; ring)
    have hcont : ContinuousWithinAt (fun x : ℝ => -(x ^ (m + 1) * Real.exp (-x))) (Ici 0) 0 :=
      (by fun_prop : Continuous fun x : ℝ => -(x ^ (m + 1) * Real.exp (-x))).continuousWithinAt
    have htop : Tendsto (fun x : ℝ => -(x ^ (m + 1) * Real.exp (-x))) atTop (𝓝 0) := by
      have := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (m + 1)
      simpa [Real.exp_neg, div_eq_mul_inv] using this.neg
    have hibp := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
      ((integrableOn_pow_exp_neg (m + 1)).sub ((integrableOn_pow_exp_neg m).const_mul _)) htop
    rw [integral_sub (integrableOn_pow_exp_neg (m + 1)) ((integrableOn_pow_exp_neg m).const_mul _),
      integral_const_mul, ih] at hibp
    simp only [zero_pow (Nat.succ_ne_zero m), zero_mul, neg_zero, sub_zero] at hibp
    rw [Nat.factorial_succ]; push_cast; linarith

lemma I_gamma_recurrence (n : ℕ) (hn : 2 ≤ n) :
    I_gamma n = n * I_gamma (n - 1) + ((n - 1).factorial : ℝ) := by
  set G : ℝ → ℝ := fun u => if u = 0 then 0 else -(u ^ n * Real.log u * Real.exp (-u))
  have hderiv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivAt G (u ^ n * Real.log u * Real.exp (-u) -
        (n : ℝ) * (u ^ (n - 1) * Real.log u * Real.exp (-u)) - u ^ (n - 1) * Real.exp (-u)) u := by
    intro u (hu : 0 < u)
    have hev : G =ᶠ[𝓝 u] fun x => -(x ^ n * Real.log x * Real.exp (-x)) := by
      filter_upwards [Ioi_mem_nhds hu] with x (hx : 0 < x); simp [G, hx.ne']
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have h1 := hasDerivAt_pow n u
    have h2 := Real.hasDerivAt_log hu.ne'
    have h3 : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-u) * (-1)) u := by
      simpa using (hasDerivAt_id u).neg.exp
    refine (((h1.mul h2).mul h3).neg).congr_deriv ?_
    dsimp only [Pi.mul_apply]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp [hu.ne']; push_cast; ring
  have hcont0 : ContinuousWithinAt G (Ici 0) 0 := by
    apply continuousWithinAt_Ici_of_tendsto_nhdsGT
    have hG0 : G 0 = 0 := by simp [G]
    rw [hG0]
    have hlim : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) :=
      continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
    simp only [G, if_neg hu.1.ne', Real.norm_eq_abs, abs_neg, abs_mul,
      abs_of_pos (pow_pos hu.1 n), abs_of_pos (Real.exp_pos _)]
    have hlog := abs_log_le_inv_of_Ioc01 hu.1 hu.2.le
    have hexp1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hu.1])
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hpm : u ^ m ≤ 1 := pow_le_one₀ hu.1.le hu.2.le
    have hu1 : 0 < u := hu.1
    have hpos_m : 0 ≤ u ^ (m + 2) := pow_nonneg hu1.le _
    calc u ^ (m + 2) * |Real.log u| * Real.exp (-u)
        ≤ u ^ (m + 2) * (1 / u) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlog hpos_m) hexp1 (Real.exp_pos _).le (mul_nonneg hpos_m (div_nonneg zero_le_one hu1.le))
      _ = u ^ m * u := by rw [pow_add]; field_simp [hu.1.ne']
      _ ≤ 1 * u := mul_le_mul_of_nonneg_right hpm hu.1.le
      _ = u := one_mul u
  have htop : Tendsto G atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ => x ^ (n + 1) * Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n + 1)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with u (hu : 1 < u)
    have hu0 : 0 < u := by linarith
    simp only [G, if_neg hu0.ne', Real.norm_eq_abs, abs_neg, abs_mul,
      abs_of_pos (pow_pos hu0 n), abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.log_nonneg hu.le)]
    have hlog : Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos hu0]
    calc u ^ n * Real.log u * Real.exp (-u) ≤ u ^ n * u * Real.exp (-u) := by gcongr
      _ = u ^ (n + 1) * Real.exp (-u) := by rw [pow_succ]
  have hint1 := integrableOn_I_gamma n (by omega)
  have hint2 := (integrableOn_I_gamma (n - 1) (by omega)).const_mul (n : ℝ)
  have hint3 := integrableOn_pow_exp_neg (n - 1)
  have hibp := integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv ((hint1.sub hint2).sub hint3) htop
  have hG0 : G 0 = 0 := by simp [G]
  have hsplit : (∫ u in Ioi (0 : ℝ),
      (u ^ n * Real.log u * Real.exp (-u) - (n : ℝ) * (u ^ (n - 1) * Real.log u * Real.exp (-u)) -
        u ^ (n - 1) * Real.exp (-u))) =
      I_gamma n - (n : ℝ) * I_gamma (n - 1) - ((n - 1).factorial : ℝ) := by
    have h1 := integral_sub (hint1.sub hint2) hint3
    have h2 := integral_sub hint1 hint2
    dsimp only [Pi.sub_apply] at h1 h2
    rw [h1, h2, integral_const_mul, integral_pow_exp_neg_eq]
    rfl
  rw [hG0, sub_zero, hsplit] at hibp
  linarith

lemma J_gamma_recurrence (n : ℕ) (hn : 3 ≤ n) :
    J_gamma n = n * J_gamma (n - 1) + 2 * I_gamma (n - 1) := by
  set G : ℝ → ℝ := fun u => if u = 0 then 0 else -(u ^ n * (Real.log u) ^ 2 * Real.exp (-u))
  have hderiv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivAt G (u ^ n * (Real.log u) ^ 2 * Real.exp (-u) -
        (n : ℝ) * (u ^ (n - 1) * (Real.log u) ^ 2 * Real.exp (-u)) -
        2 * (u ^ (n - 1) * Real.log u * Real.exp (-u))) u := by
    intro u (hu : 0 < u)
    have hev : G =ᶠ[𝓝 u] fun x => -(x ^ n * (Real.log x) ^ 2 * Real.exp (-x)) := by
      filter_upwards [Ioi_mem_nhds hu] with x (hx : 0 < x); simp [G, hx.ne']
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have h1 := hasDerivAt_pow n u
    have h2 := (Real.hasDerivAt_log hu.ne').pow 2
    have h3 : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-u) * (-1)) u := by
      simpa using (hasDerivAt_id u).neg.exp
    refine (((h1.mul h2).mul h3).neg).congr_deriv ?_
    dsimp only [Pi.mul_apply, Pi.pow_apply]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp [hu.ne']; push_cast; ring
  have hcont0 : ContinuousWithinAt G (Ici 0) 0 := by
    apply continuousWithinAt_Ici_of_tendsto_nhdsGT
    have hG0 : G 0 = 0 := by simp [G]
    rw [hG0]
    have hlim : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) :=
      continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
    simp only [G, if_neg hu.1.ne', Real.norm_eq_abs, abs_neg, abs_mul,
      abs_of_pos (pow_pos hu.1 n), abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg (Real.log u))]
    have hlog : (Real.log u) ^ 2 ≤ (1 / u) ^ 2 := by
      have h1 := abs_log_le_inv_of_Ioc01 hu.1 hu.2.le
      nlinarith [sq_abs (Real.log u), abs_nonneg (Real.log u), div_nonneg zero_le_one hu.1.le]
    have hexp1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hu.1])
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have hpm : u ^ m ≤ 1 := pow_le_one₀ hu.1.le hu.2.le
    have hu1 : 0 < u := hu.1
    have hpos_m : 0 ≤ u ^ (m + 3) := pow_nonneg hu1.le _
    calc u ^ (m + 3) * (Real.log u) ^ 2 * Real.exp (-u)
        ≤ u ^ (m + 3) * (1 / u) ^ 2 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlog hpos_m) hexp1 (Real.exp_pos _).le (mul_nonneg hpos_m (sq_nonneg _))
      _ = u ^ m * u := by rw [pow_add]; field_simp [hu.1.ne']
      _ ≤ 1 * u := mul_le_mul_of_nonneg_right hpm hu.1.le
      _ = u := one_mul u
  have htop : Tendsto G atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ => x ^ (n + 2) * Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n + 2)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with u (hu : 1 < u)
    have hu0 : 0 < u := by linarith
    simp only [G, if_neg hu0.ne', Real.norm_eq_abs, abs_neg, abs_mul,
      abs_of_pos (pow_pos hu0 n), abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg (Real.log u))]
    have hlog : Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos hu0]
    have hsq : (Real.log u) ^ 2 ≤ u ^ 2 := by nlinarith [Real.log_nonneg hu.le]
    calc u ^ n * (Real.log u) ^ 2 * Real.exp (-u) ≤ u ^ n * u ^ 2 * Real.exp (-u) := by gcongr
      _ = u ^ (n + 2) * Real.exp (-u) := by rw [pow_add]
  have hint1 := integrableOn_J_gamma n (by omega)
  have hint2 := (integrableOn_J_gamma (n - 1) (by omega)).const_mul (n : ℝ)
  have hint3 := (integrableOn_I_gamma (n - 1) (by omega)).const_mul 2
  have hibp := integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv ((hint1.sub hint2).sub hint3) htop
  have hG0 : G 0 = 0 := by simp [G]
  have hsplit : (∫ u in Ioi (0 : ℝ),
      (u ^ n * (Real.log u) ^ 2 * Real.exp (-u) - (n : ℝ) * (u ^ (n - 1) * (Real.log u) ^ 2 * Real.exp (-u)) -
        2 * (u ^ (n - 1) * Real.log u * Real.exp (-u)))) =
      J_gamma n - (n : ℝ) * J_gamma (n - 1) - 2 * I_gamma (n - 1) := by
    have h1 := integral_sub (hint1.sub hint2) hint3
    have h2 := integral_sub hint1 hint2
    dsimp only [Pi.sub_apply] at h1 h2
    rw [h1, h2, integral_const_mul, integral_const_mul]
    rfl
  rw [hG0, sub_zero, hsplit] at hibp
  linarith

/-! ### Constants at `H = 3/2` and exponential tail decays for `y ≥ 11` -/

lemma CF_three_halves_le : CF (3 / 2) ≤ 6 := by
  unfold CF
  have hpi_lo : (3.14159 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hlog2 : Real.log (3 / 2) ≤ 41 / 100 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h := Real.exp_bound (x := 41 / 100) (n := 4) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at h
    rw [abs_le] at h; norm_num at h; linarith
  have harg : (2 / Real.pi) * ((3 / 2) * Real.log (3 / 2) + 3 / 2) ≤ 135 / 100 := by
    have h1 : 2 / Real.pi ≤ 2 / 3.14159 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_lo.le
    nlinarith [mul_le_mul h1 (show (3 / 2 : ℝ) * Real.log (3 / 2) + 3 / 2 ≤ 2115 / 1000 by linarith)
      (by positivity) (by norm_num)]
  have hexp_le : Real.exp ((2 / Real.pi) * ((3 / 2) * Real.log (3 / 2) + 3 / 2)) ≤ 39 / 10 := by
    have h1 : Real.exp ((2 / Real.pi) * ((3 / 2) * Real.log (3 / 2) + 3 / 2)) ≤ Real.exp (135 / 100) :=
      Real.exp_le_exp.mpr harg
    have h2 : Real.exp (135 / 100) = Real.exp 1 * Real.exp (35 / 100) := by
      rw [← Real.exp_add]; norm_num
    have he1 : Real.exp 1 < 2.7183 := by linarith [Real.exp_one_lt_d9]
    have he35 := Real.exp_bound (x := 35 / 100) (n := 4) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at he35
    rw [abs_le] at he35; norm_num at he35
    nlinarith [Real.exp_pos 1]
  have hden : 68 / 100 ≤ 1 - 1 / Real.pi := by
    have : 1 / Real.pi ≤ 1 / 3.14159 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hpi_lo.le
    linarith
  rw [div_le_iff₀ (by linarith)]
  linarith

lemma CFp_three_halves_le : CFp (3 / 2) ≤ 17 := by
  unfold CFp
  have hpi_lo : (3.14159 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hden : 681 / 1000 ≤ 1 - 1 / Real.pi := by
    have : 1 / Real.pi ≤ 1 / 3.14159 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hpi_lo.le
    linarith
  have hlog2 : Real.log (3 / 2) ≤ 41 / 100 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h := Real.exp_bound (x := 41 / 100) (n := 4) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at h
    rw [abs_le] at h; norm_num at h; linarith
  have harg : (2 / Real.pi) * ((3 / 2) * Real.log (3 / 2) + 3 / 2) ≤ 135 / 100 := by
    have h1 : 2 / Real.pi ≤ 2 / 3.14159 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_lo.le
    nlinarith [mul_le_mul h1 (show (3 / 2 : ℝ) * Real.log (3 / 2) + 3 / 2 ≤ 2115 / 1000 by linarith)
      (by positivity) (by norm_num)]
  have hexp_le : Real.exp ((2 / Real.pi) * ((3 / 2) * Real.log (3 / 2) + 3 / 2)) ≤ 386 / 100 := by
    have h1 : Real.exp ((2 / Real.pi) * ((3 / 2) * Real.log (3 / 2) + 3 / 2)) ≤ Real.exp (135 / 100) :=
      Real.exp_le_exp.mpr harg
    have h2 : Real.exp (135 / 100) = Real.exp 1 * Real.exp (35 / 100) := by
      rw [← Real.exp_add]; norm_num
    have he1 : Real.exp 1 < 2.718282 := by linarith [Real.exp_one_lt_d9]
    have he35 := Real.exp_bound (x := 35 / 100) (n := 4) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at he35
    rw [abs_le] at he35; norm_num at he35
    nlinarith [Real.exp_pos 1]
  have hinv1 : 1 / (1 - 1 / Real.pi) ≤ 1000 / 681 := by
    rw [show (1000 / 681 : ℝ) = 1 / (681 / 1000) by norm_num]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hden
  have hinv2 : 1 / (1 - 1 / Real.pi) ^ 2 ≤ (1000 / 681) ^ 2 := by
    rw [show (1000 / 681 : ℝ) ^ 2 = 1 / (681 / 1000) ^ 2 by norm_num]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith)
  have hbr : 1 / (1 - 1 / Real.pi) ^ 2 + (3 / 2) / (1 - 1 / Real.pi) ≤ 436 / 100 := by
    have : (3 / 2 : ℝ) / (1 - 1 / Real.pi) = (3 / 2) * (1 / (1 - 1 / Real.pi)) := by ring
    rw [this]; nlinarith
  nlinarith [mul_le_mul hexp_le hbr (by positivity) (by norm_num)]

lemma exp_neg_11_le : Real.exp (-11) ≤ 1 / 59000 := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 11) (by norm_num)]
  have he : (2.71828 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h11 : Real.exp 11 = (Real.exp 1) ^ 11 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h11]
  have hp : (2.71828 : ℝ) ^ 11 < (Real.exp 1) ^ 11 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  norm_num at hp; linarith

lemma exp_neg_165_le : Real.exp (-(33 / 2 : ℝ)) ≤ 1 / 14500000 := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  have he : (2.71828 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h33 : (Real.exp (33 / 2)) ^ 2 = (Real.exp 1) ^ 33 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have hp : (2.71828 : ℝ) ^ 33 < (Real.exp (33 / 2)) ^ 2 := by
    rw [h33]; exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  have hnum : (14500000 : ℝ) ^ 2 < (2.71828 : ℝ) ^ 33 := by norm_num
  have hsq : (14500000 : ℝ) ^ 2 < (Real.exp (33 / 2)) ^ 2 := hnum.trans hp
  have hinv : (1 / 14500000 : ℝ)⁻¹ = 14500000 := by norm_num
  rw [hinv]
  nlinarith [Real.exp_pos (33 / 2)]

lemma pow_mul_exp_neg_antitone (k : ℕ) {c a : ℝ} (hc : 0 < c) (ha : (k : ℝ) / c ≤ a) :
    AntitoneOn (fun y : ℝ => y ^ k * Real.exp (-c * y)) (Ici a) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici a)
  · exact (by fun_prop : Continuous fun y : ℝ => y ^ k * Real.exp (-c * y)).continuousOn
  · intro y _
    exact ((hasDerivAt_pow k y).mul (by simpa using ((hasDerivAt_id y).const_mul (-c)).exp)).differentiableAt.differentiableWithinAt
  · intro y hy
    have hy' : a ≤ y := interior_subset hy
    have hy0 : 0 ≤ y := le_trans (le_trans (by positivity) ha) hy'
    have hcy : (k : ℝ) ≤ c * y := by have := (div_le_iff₀ hc).mp (ha.trans hy'); linarith
    have hd : HasDerivAt (fun x : ℝ => x ^ k * Real.exp (-c * x))
        ((k : ℝ) * y ^ (k - 1) * Real.exp (-c * y) + y ^ k * (Real.exp (-c * y) * (-c))) y := by
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-c * x)) (Real.exp (-c * y) * (-c)) y := by
        simpa using ((hasDerivAt_id y).const_mul (-c)).exp
      exact (hasDerivAt_pow k y).mul h2
    rw [hd.deriv]
    cases k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, pow_zero, one_mul, zero_add]
      nlinarith [Real.exp_pos (-c * y)]
    | succ m =>
      have heq : ((m + 1 : ℕ) : ℝ) * y ^ m * Real.exp (-c * y) + y ^ (m + 1) * (Real.exp (-c * y) * -c) =
          y ^ m * Real.exp (-c * y) * ((m + 1 : ℝ) - c * y) := by push_cast; ring
      simp only [Nat.add_sub_cancel]
      rw [heq]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by push_cast at hcy; linarith)

/-! ### Exact closed-form exponential-polynomial integrals -/

lemma integral_u_exp_Icc (a : ℝ) (_ha : 0 ≤ a) :
    (∫ u in (0 : ℝ)..a, u * Real.exp (-u)) = 1 - (a + 1) * Real.exp (-a) := by
  have hd : ∀ u ∈ uIcc (0 : ℝ) a, HasDerivAt (fun x => -(x + 1) * Real.exp (-x)) (u * Real.exp (-u)) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => -(x + 1)) (-1) u := ((hasDerivAt_id u).add_const 1).neg
    have h2 : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-u) * (-1)) u := by
      simpa using (hasDerivAt_id u).neg.exp
    exact (h1.mul h2).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x : ℝ => x * Real.exp (-x)).intervalIntegrable 0 a)]
  simp; ring

lemma integral_2sub_u_mul_u_exp (a : ℝ) (_ha : 0 ≤ a) :
    (∫ u in (0 : ℝ)..a, (2 - u) * u * Real.exp (-u)) = a ^ 2 * Real.exp (-a) := by
  have hd : ∀ u ∈ uIcc (0 : ℝ) a, HasDerivAt (fun x => x ^ 2 * Real.exp (-x)) ((2 - u) * u * Real.exp (-u)) u := by
    intro u _
    have h1 := hasDerivAt_pow 2 u
    have h2 : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-u) * (-1)) u := by
      simpa using (hasDerivAt_id u).neg.exp
    exact (h1.mul h2).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x : ℝ => (2 - x) * x * Real.exp (-x)).intervalIntegrable 0 a)]
  simp

lemma integral_2sub_u_mul_u3_exp (a : ℝ) (_ha : 0 ≤ a) :
    (∫ u in (0 : ℝ)..a, (2 - u) * u ^ 3 * Real.exp (-u)) =
      (a ^ 4 + 2 * a ^ 3 + 6 * a ^ 2 + 12 * a + 12) * Real.exp (-a) - 12 := by
  have hd : ∀ u ∈ uIcc (0 : ℝ) a,
      HasDerivAt (fun x => (x ^ 4 + 2 * x ^ 3 + 6 * x ^ 2 + 12 * x + 12) * Real.exp (-x))
        ((2 - u) * u ^ 3 * Real.exp (-u)) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => x ^ 4 + 2 * x ^ 3 + 6 * x ^ 2 + 12 * x + 12)
        (4 * u ^ 3 + 6 * u ^ 2 + 12 * u + 12) u := by
      have ha4 := hasDerivAt_pow 4 u
      have ha3 := (hasDerivAt_pow 3 u).const_mul 2
      have ha2 := (hasDerivAt_pow 2 u).const_mul 6
      have ha1 := (hasDerivAt_id u).const_mul 12
      exact ((((ha4.add ha3).add ha2).add ha1).add_const 12).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-u) * (-1)) u := by
      simpa using (hasDerivAt_id u).neg.exp
    exact (h1.mul h2).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x : ℝ => (2 - x) * x ^ 3 * Real.exp (-x)).intervalIntegrable 0 a)]
  simp

lemma integral_pow3_exp_Ioi (a : ℝ) (ha : 0 ≤ a) :
    (∫ u in Ioi a, u ^ 3 * Real.exp (-u)) = (a ^ 3 + 3 * a ^ 2 + 6 * a + 6) * Real.exp (-a) := by
  have hderiv : ∀ u ∈ Ioi a,
      HasDerivAt (fun x => -(x ^ 3 + 3 * x ^ 2 + 6 * x + 6) * Real.exp (-x)) (u ^ 3 * Real.exp (-u)) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 3 + 3 * x ^ 2 + 6 * x + 6)) (-(3 * u ^ 2 + 6 * u + 6)) u :=
      ((((hasDerivAt_pow 3 u).add ((hasDerivAt_pow 2 u).const_mul 3)).add
        ((hasDerivAt_id u).const_mul 6)).add_const 6).neg.congr_deriv (by ring)
    have h2 : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-u) * (-1)) u := by
      simpa using (hasDerivAt_id u).neg.exp
    exact (h1.mul h2).congr_deriv (by ring)
  have hcont : ContinuousWithinAt (fun x : ℝ => -(x ^ 3 + 3 * x ^ 2 + 6 * x + 6) * Real.exp (-x)) (Ici a) a :=
    (by fun_prop : Continuous fun x : ℝ => -(x ^ 3 + 3 * x ^ 2 + 6 * x + 6) * Real.exp (-x)).continuousWithinAt
  have htop : Tendsto (fun x : ℝ => -(x ^ 3 + 3 * x ^ 2 + 6 * x + 6) * Real.exp (-x)) atTop (𝓝 0) := by
    have h0 := Real.tendsto_exp_neg_atTop_nhds_zero
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have h3 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3
    have hcomb := (((h3.add (h2.const_mul 3)).add (h1.const_mul 6)).add (h0.const_mul 6)).neg
    simp only [add_zero, mul_zero, neg_zero] at hcomb
    exact hcomb.congr fun x => by ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    ((integrableOn_pow_exp_neg 3).mono_set (Ioi_subset_Ioi ha)) htop
  linarith

lemma integral_pow4_exp_Ioi (a : ℝ) (ha : 0 ≤ a) :
    (∫ u in Ioi a, u ^ 4 * Real.exp (-u)) = (a ^ 4 + 4 * a ^ 3 + 12 * a ^ 2 + 24 * a + 24) * Real.exp (-a) := by
  have hderiv : ∀ u ∈ Ioi a,
      HasDerivAt (fun x => -(x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 24 * x + 24) * Real.exp (-x))
        (u ^ 4 * Real.exp (-u)) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 24 * x + 24))
        (-(4 * u ^ 3 + 12 * u ^ 2 + 24 * u + 24)) u :=
      (((((hasDerivAt_pow 4 u).add ((hasDerivAt_pow 3 u).const_mul 4)).add
        ((hasDerivAt_pow 2 u).const_mul 12)).add ((hasDerivAt_id u).const_mul 24)).add_const 24).neg.congr_deriv (by ring)
    have h2 : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-u) * (-1)) u := by
      simpa using (hasDerivAt_id u).neg.exp
    exact (h1.mul h2).congr_deriv (by ring)
  have hcont : ContinuousWithinAt (fun x : ℝ => -(x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 24 * x + 24) * Real.exp (-x)) (Ici a) a :=
    (by fun_prop : Continuous fun x : ℝ => -(x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 24 * x + 24) * Real.exp (-x)).continuousWithinAt
  have htop : Tendsto (fun x : ℝ => -(x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 24 * x + 24) * Real.exp (-x)) atTop (𝓝 0) := by
    have h0 := Real.tendsto_exp_neg_atTop_nhds_zero
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have h3 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3
    have h4 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4
    have hcomb := ((((h4.add (h3.const_mul 4)).add (h2.const_mul 12)).add (h1.const_mul 24)).add (h0.const_mul 24)).neg
    simp only [add_zero, mul_zero, neg_zero] at hcomb
    exact hcomb.congr fun x => by ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    ((integrableOn_pow_exp_neg 4).mono_set (Ioi_subset_Ioi ha)) htop
  linarith

lemma integral_u3_log_sq_Ioc01 (y : ℝ) :
    (∫ u in Ioc (0 : ℝ) 1, u ^ 3 * (Real.log y - Real.log u) ^ 2) =
      (1 / 4) * (Real.log y) ^ 2 + (1 / 8) * Real.log y + 1 / 32 := by
  set Ly : ℝ := Real.log y
  set A : ℝ → ℝ := fun u =>
    if u = 0 then 0 else
      u ^ 4 * ((1 / 4) * (Ly - Real.log u) ^ 2 + (1 / 8) * (Ly - Real.log u) + 1 / 32)
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt A (u ^ 3 * (Ly - Real.log u) ^ 2) u := by
    intro u hu
    have hev : A =ᶠ[𝓝 u] fun x => x ^ 4 * ((1 / 4) * (Ly - Real.log x) ^ 2 + (1 / 8) * (Ly - Real.log x) + 1 / 32) := by
      filter_upwards [Ioi_mem_nhds hu.1] with x (hx : 0 < x); simp [A, hx.ne']
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have h1 := hasDerivAt_pow 4 u
    have hL : HasDerivAt (fun x => Ly - Real.log x) (-u⁻¹) u :=
      ((hasDerivAt_const u Ly).sub (Real.hasDerivAt_log hu.1.ne')).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x => (1 / 4) * (Ly - Real.log x) ^ 2 + (1 / 8) * (Ly - Real.log x) + 1 / 32)
        ((1 / 4) * (2 * (Ly - Real.log u) * (-u⁻¹)) + (1 / 8) * (-u⁻¹)) u :=
      (((hL.pow 2).const_mul (1 / 4 : ℝ)).add (hL.const_mul (1 / 8 : ℝ))).add_const (1 / 32 : ℝ) |>.congr_deriv (by ring)
    refine (h1.mul h2).congr_deriv ?_
    field_simp [hu.1.ne']; ring
  have hcont : ContinuousOn A (Icc 0 1) := by
    intro u hu
    by_cases hu0 : u = 0
    · subst u
      have hright : Tendsto A (𝓝[>] 0) (𝓝 (A 0)) := by
        have hA0 : A 0 = 0 := by simp [A]
        rw [hA0]
        have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
          continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
        have hlim : Tendsto (fun x : ℝ => x * ((1 / 2) * Ly ^ 2 + (1 / 8) * |Ly| + 1)) (𝓝[>] 0) (𝓝 0) := by
          simpa [zero_mul] using hid.mul_const ((1 / 2) * Ly ^ 2 + (1 / 8) * |Ly| + 1)
        refine squeeze_zero_norm' ?_ hlim
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
        simp only [A, if_neg hx.1.ne', Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hx.1 4)]
        have hx0 : 0 < x := hx.1
        have hlog := abs_log_le_inv_of_Ioc01 hx0 hx.2.le
        have hsq : (Ly - Real.log x) ^ 2 ≤ 2 * Ly ^ 2 + 2 / x ^ 2 := by
          have h1 : (Ly - Real.log x) ^ 2 ≤ 2 * Ly ^ 2 + 2 * (Real.log x) ^ 2 := by nlinarith [sq_nonneg (Ly + Real.log x)]
          have h2 : (Real.log x) ^ 2 ≤ 1 / x ^ 2 := by
            have : (1 / x) ^ 2 = 1 / x ^ 2 := by ring
            nlinarith [sq_abs (Real.log x), abs_nonneg (Real.log x), show (0 : ℝ) ≤ 1 / x by positivity]
          have h3 : 2 * (1 / x ^ 2) = 2 / x ^ 2 := by ring
          linarith
        have habs : |Ly - Real.log x| ≤ |Ly| + 1 / x := (abs_sub _ _).trans (by linarith)
        have htr : |(1 / 4) * (Ly - Real.log x) ^ 2 + (1 / 8) * (Ly - Real.log x) + 1 / 32| ≤
            (1 / 2) * Ly ^ 2 + 1 / (2 * x ^ 2) + (1 / 8) * |Ly| + 1 / (8 * x) + 1 / 32 := by
          have h1 := abs_add_le ((1 / 4) * (Ly - Real.log x) ^ 2 + (1 / 8) * (Ly - Real.log x)) (1 / 32)
          have h2 := abs_add_le ((1 / 4) * (Ly - Real.log x) ^ 2) ((1 / 8) * (Ly - Real.log x))
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 32)] at h1
          rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 4) * (Ly - Real.log x) ^ 2),
            abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)] at h2
          have hinv2 : 1 / (2 * x ^ 2) = (1 / 4) * (2 / x ^ 2) := by ring
          have hinv1 : 1 / (8 * x) = (1 / 8) * (1 / x) := by ring
          linarith
        have hx4_1 : x ^ 4 ≤ x := by
          have hx3 : x ^ 3 ≤ 1 := pow_le_one₀ hx0.le hx.2.le
          have : x ^ 4 = x ^ 3 * x := by ring
          rw [this]; nlinarith
        have hx2_1 : x ^ 4 / x ^ 2 ≤ x := by
          have : x ^ 4 / x ^ 2 = x ^ 2 := by field_simp [hx0.ne']
          rw [this]; nlinarith [hx0, hx.2]
        have hx3_1 : x ^ 4 / x ≤ x := by
          have : x ^ 4 / x = x ^ 3 := by field_simp [hx0.ne']
          rw [this]
          have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx0, hx.2]
          have hx3 : x ^ 3 = x ^ 2 * x := by ring
          rw [hx3]; nlinarith [hx0]
        calc x ^ 4 * |_| ≤ x ^ 4 * ((1 / 2) * Ly ^ 2 + 1 / (2 * x ^ 2) + (1 / 8) * |Ly| + 1 / (8 * x) + 1 / 32) :=
              mul_le_mul_of_nonneg_left htr (by positivity)
          _ = x ^ 4 * ((1 / 2) * Ly ^ 2 + (1 / 8) * |Ly| + 1 / 32) + (1 / 2) * (x ^ 4 / x ^ 2) + (1 / 8) * (x ^ 4 / x) := by ring
          _ ≤ x * ((1 / 2) * Ly ^ 2 + (1 / 8) * |Ly| + 1 / 32) + (1 / 2) * x + (1 / 8) * x := by
              have hnn : 0 ≤ (1 / 2) * Ly ^ 2 + (1 / 8) * |Ly| + 1 / 32 := by positivity
              nlinarith [mul_le_mul_of_nonneg_right hx4_1 hnn]
          _ ≤ x * ((1 / 2) * Ly ^ 2 + (1 / 8) * |Ly| + 1) := by nlinarith [hx.1]
      exact (continuousWithinAt_Ici_of_tendsto_nhdsGT hright).mono Set.Icc_subset_Ici_self
    · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
      have hev : A =ᶠ[𝓝 u] fun x => x ^ 4 * ((1 / 4) * (Ly - Real.log x) ^ 2 + (1 / 8) * (Ly - Real.log x) + 1 / 32) := by
        filter_upwards [Ioi_mem_nhds hu_pos] with x (hx : 0 < x); simp [A, hx.ne']
      exact (ContinuousAt.congr (by fun_prop) hev.symm).continuousWithinAt
  have hint : IntervalIntegrable (fun u : ℝ => u ^ 3 * (Ly - Real.log u) ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hb : IntegrableOn (fun u : ℝ => 2 * Ly ^ 2 + 2 * u) (Ioc 0 1) :=
      (integrableOn_const (by simp)).add ((continuous_id.intervalIntegrable 0 1).1.const_mul 2)
    refine hb.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      intro u hu; have hu0 : u ≠ 0 := hu.1.ne'
      exact (by fun_prop : ContinuousAt (fun x : ℝ => x ^ 3 * (Ly - Real.log x) ^ 2) u).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu0 : 0 < u := hu.1
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hlog := abs_log_le_inv_of_Ioc01 hu0 hu.2
      have hsq : (Ly - Real.log u) ^ 2 ≤ 2 * Ly ^ 2 + 2 / u ^ 2 := by
        have h1 : (Ly - Real.log u) ^ 2 ≤ 2 * Ly ^ 2 + 2 * (Real.log u) ^ 2 := by nlinarith [sq_nonneg (Ly + Real.log u)]
        have h2 : (Real.log u) ^ 2 ≤ 1 / u ^ 2 := by
          have : (1 / u) ^ 2 = 1 / u ^ 2 := by ring
          nlinarith [sq_abs (Real.log u), abs_nonneg (Real.log u), show (0 : ℝ) ≤ 1 / u by positivity]
        have h3 : 2 * (1 / u ^ 2) = 2 / u ^ 2 := by ring
        linarith
      have hu3 : u ^ 3 ≤ 1 := pow_le_one₀ hu0.le hu.2
      have hu1 : u ^ 3 * (2 / u ^ 2) = 2 * u := by field_simp [hu0.ne']
      calc u ^ 3 * (Ly - Real.log u) ^ 2 ≤ u ^ 3 * (2 * Ly ^ 2 + 2 / u ^ 2) := by gcongr
        _ = u ^ 3 * (2 * Ly ^ 2) + 2 * u := by rw [mul_add, hu1]
        _ ≤ 1 * (2 * Ly ^ 2) + 2 * u := by gcongr
        _ = 2 * Ly ^ 2 + 2 * u := by ring
  rw [← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint]
  simp [A]

/-! ### Shared Region III Helpers (`y ≥ 11`) -/

lemma quad_exp_bound {L : ℝ} (hL : 239 / 100 ≤ L) :
    (1285 / 100) * L ^ 2 - (4135 / 100) * L + (2187 / 100) ≤ (125 / 100) * Real.exp L := by
  have he4 : (5459 / 100 : ℝ) < Real.exp 4 := by
    have he : (2.71828 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h4]
    have hp : (2.71828 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    norm_num at hp; linarith
  set t : ℝ := L - 4
  have hExp : Real.exp L = Real.exp 4 * Real.exp t := by
    rw [← Real.exp_add]; congr 1; dsimp only [t]; ring
  have hQ : (1285 / 100) * L ^ 2 - (4135 / 100) * L + (2187 / 100) =
      (6207 / 100) + (6145 / 100) * t + (1285 / 100) * t ^ 2 := by
    dsimp only [t]; ring
  rw [hExp, hQ]
  by_cases ht : 0 ≤ t
  · have h1 := exp_ge_quad_nonneg ht
    have h2 : (125 / 100) * (5459 / 100) * (1 + t + t ^ 2 / 2) ≤ (125 / 100) * Real.exp 4 * Real.exp t := by
      have hpos : (0 : ℝ) ≤ 1 + t + t ^ 2 / 2 := by positivity
      nlinarith [mul_le_mul (by linarith : (125 / 100) * (5459 / 100) ≤ (125 / 100) * Real.exp 4) h1 hpos (by positivity)]
    nlinarith
  · push Not at ht
    by_cases hL25 : L ≤ 25 / 10
    · have hneg : (6207 / 100) + (6145 / 100) * t + (1285 / 100) * t ^ 2 ≤ 0 := by
        dsimp only [t]; nlinarith
      linarith [show (0 : ℝ) < (125 / 100) * (Real.exp 4 * Real.exp t) by positivity]
    · push Not at hL25
      have ht_lo : -(3 / 2 : ℝ) ≤ t := by dsimp only [t]; linarith
      have h1 := exp_ge_cubic_nonpos ht.le
      have hcub_nn : 0 ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 := by nlinarith [sq_nonneg (t + 1)]
      have h2 : (125 / 100) * (5459 / 100) * (1 + t + t ^ 2 / 2 + t ^ 3 / 6) ≤
          (125 / 100) * Real.exp 4 * Real.exp t := by
        nlinarith [mul_le_mul (by linarith : (125 / 100) * (5459 / 100) ≤ (125 / 100) * Real.exp 4) h1 hcub_nn (by positivity)]
      have hpoly : (6207 / 100) + (6145 / 100) * t + (1285 / 100) * t ^ 2 ≤
          (125 / 100) * (5459 / 100) * (1 + t + t ^ 2 / 2 + t ^ 3 / 6) := by
        have h3 : (125 / 100) * (5459 / 100) * (t ^ 3 / 6) ≥ -(114 / 10) * (-t) ^ 3 := by nlinarith [sq_nonneg t]
        have h4 : (212 / 10) * t ^ 2 - (114 / 10) * (-t) ^ 3 ≥ (41 / 10) * t ^ 2 := by
          have : (-t) ^ 3 = (-t) * t ^ 2 := by ring
          rw [this]; nlinarith [sq_nonneg t]
        nlinarith [sq_nonneg (t + 8 / 10)]
      nlinarith

lemma Vfun_le_five {β r : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hr0 : 0 < r) (hrH : r ≤ 3 / 2) :
    Vfun β r ≤ 5 := by
  by_cases hr1 : r ≤ 1
  · have hup := Vfun_upper_Ioc_01 hβ0 hβ1 hr0 hr1
    have hL_nn : 0 ≤ Real.log (1 / r) := by rw [one_div, Real.log_inv]; linarith [Real.log_nonpos hr0.le hr1]
    have hrL1 : r * Real.log (1 / r) ≤ 1 := (mul_log_inv_le_inv_e hr0).trans (Real.exp_le_one_iff.mpr (by norm_num))
    have hpi3 : 3 < Real.pi := by linarith [Real.pi_gt_d4]
    have h1 : (2 / Real.pi) * r ^ 2 * Real.log (1 / r) ≤ 1 := by
      have : (2 / Real.pi) * r ^ 2 * Real.log (1 / r) = (2 / Real.pi) * r * (r * Real.log (1 / r)) := by ring
      rw [this]
      have hpi_le : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr (by linarith)
      have hpr : (2 / Real.pi) * r ≤ 1 := by nlinarith
      exact mul_le_one₀ hpr (mul_nonneg hr0.le hL_nn) hrL1
    have h2 : (224 / (100 * Real.pi ^ 2)) * r ^ 3 * (Real.log (1 / r)) ^ 2 ≤ 1 := by
      have : (224 / (100 * Real.pi ^ 2)) * r ^ 3 * (Real.log (1 / r)) ^ 2 =
          (224 / (100 * Real.pi ^ 2)) * r * (r * Real.log (1 / r)) ^ 2 := by ring
      rw [this]
      have hpi_le : 224 / (100 * Real.pi ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
      have hpr : (224 / (100 * Real.pi ^ 2)) * r ≤ 1 := by nlinarith
      have hsq1 : (r * Real.log (1 / r)) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hr0.le hL_nn]
      exact mul_le_one₀ hpr (sq_nonneg _) hsq1
    have hb2 : β ^ 2 ≤ 1 := by nlinarith
    have hr3 : 0 ≤ r ^ 3 := by positivity
    have hcomb : (2 / Real.pi) * r ^ 2 * Real.log (1 / r) - (11 / 28) * r ^ 3 +
        (224 / (100 * Real.pi ^ 2)) * r ^ 3 * (Real.log (1 / r)) ^ 2 ≤ 2 := by linarith
    have hb_mul : β ^ 2 * ((2 / Real.pi) * r ^ 2 * Real.log (1 / r) - (11 / 28) * r ^ 3 +
        (224 / (100 * Real.pi ^ 2)) * r ^ 3 * (Real.log (1 / r)) ^ 2) ≤ 2 := by
      by_cases hpos : 0 ≤ (2 / Real.pi) * r ^ 2 * Real.log (1 / r) - (11 / 28) * r ^ 3 +
          (224 / (100 * Real.pi ^ 2)) * r ^ 3 * (Real.log (1 / r)) ^ 2
      · nlinarith
      · push Not at hpos; nlinarith [sq_nonneg β]
    linarith
  · push Not at hr1
    linarith [Vfun_le_on_Icc_1_32 hβ0 hβ1 hr1.le hrH]

lemma integrableOn_exp_Vfun {β y a b : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hy : 0 < y)
    (ha : 0 ≤ a) (_hab : a ≤ b) (hb : b ≤ 3 / 2) :
    IntegrableOn (fun r : ℝ => Real.exp (-y * r) * Vfun β r) (Ioc a b) := by
  have hC : IntegrableOn (fun _ : ℝ => (5 : ℝ)) (Ioc a b) := integrableOn_const (by simp)
  refine hC.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    intro r hr
    have hr0 : r ≠ 0 := by linarith [hr.1]
    exact ((Real.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id)).mul
      (continuousAt_Vfun hr0)).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr0 : 0 < r := lt_of_le_of_lt ha hr.1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Vfun_nonneg hβ0 hβ1 hr0 (hr.2.trans hb)))]
    have hexp1 : Real.exp (-y * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith [Vfun_le_five hβ0 hβ1 hr0 (hr.2.trans hb), Vfun_nonneg hβ0 hβ1 hr0 (hr.2.trans hb)]

lemma log_11_ge : (239 / 100 : ℝ) ≤ Real.log 11 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h2 : Real.exp (239 / 100) = (Real.exp 1) ^ 2 * Real.exp (39 / 100) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have he1 : Real.exp 1 < 2.7183 := by linarith [Real.exp_one_lt_d9]
  have he39 := Real.exp_bound (x := 39 / 100) (n := 4) (by norm_num) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at he39
  rw [abs_le] at he39; norm_num at he39
  rw [h2]; nlinarith [Real.exp_pos 1]

lemma log_5_le : Real.log 5 ≤ 161 / 100 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h2 : Real.exp (161 / 100) = Real.exp 1 * Real.exp (61 / 100) := by
    rw [← Real.exp_add]; norm_num
  have he1 : (2.71828 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he61 := Real.exp_bound (x := 61 / 100) (n := 6) (by norm_num) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at he61
  rw [abs_le] at he61; norm_num at he61
  rw [h2]; nlinarith [Real.exp_pos 1]

lemma sub_Ioc01 {y : ℝ} (hy0 : 0 < y) (g : ℝ → ℝ) :
    (∫ r in Ioc (0 : ℝ) 1, g r) = (1 / y) * ∫ u in Ioc (0 : ℝ) y, g (u / y) := by
  rw [← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le hy0.le]
  have h := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := y) (c := y) (f := g) hy0.ne'
  simp only [zero_div, div_self hy0.ne', smul_eq_mul] at h
  rw [h]; field_simp [hy0.ne']

lemma exp_decay_bounds {y : ℝ} (hy : 11 ≤ y) :
    (y ^ 2 * Real.exp (-y * (3 / 2)) ≤ 1 / 100000) ∧
    (y ^ 3 * Real.exp (-y * (3 / 2)) ≤ 1 / 10000) ∧
    (y ^ 4 * Real.exp (-y * (3 / 2)) ≤ 11 / 10000) ∧
    (y ^ 2 * Real.exp (-y) ≤ 21 / 10000) ∧
    (y ^ 3 * Real.exp (-y) ≤ 23 / 1000) := by
  have h2_165 : y ^ 2 * Real.exp (-y * (3 / 2)) ≤ 1 / 100000 := by
    have h1 := pow_mul_exp_neg_antitone 2 (c := 3 / 2) (a := 11) (by norm_num) (by norm_num)
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
    dsimp only at h1
    rw [show -y * (3 / 2) = -(3 / 2) * y by ring]
    rw [show -(3 / 2 : ℝ) * 11 = -(33 / 2) by ring] at h1
    linarith [exp_neg_165_le]
  have h3_165 : y ^ 3 * Real.exp (-y * (3 / 2)) ≤ 1 / 10000 := by
    have h1 := pow_mul_exp_neg_antitone 3 (c := 3 / 2) (a := 11) (by norm_num) (by norm_num)
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
    dsimp only at h1
    rw [show -y * (3 / 2) = -(3 / 2) * y by ring]
    rw [show -(3 / 2 : ℝ) * 11 = -(33 / 2) by ring] at h1
    linarith [exp_neg_165_le]
  have h4_165 : y ^ 4 * Real.exp (-y * (3 / 2)) ≤ 11 / 10000 := by
    have h1 := pow_mul_exp_neg_antitone 4 (c := 3 / 2) (a := 11) (by norm_num) (by norm_num)
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
    dsimp only at h1
    rw [show -y * (3 / 2) = -(3 / 2) * y by ring]
    rw [show -(3 / 2 : ℝ) * 11 = -(33 / 2) by ring] at h1
    linarith [exp_neg_165_le]
  have h2_11 : y ^ 2 * Real.exp (-y) ≤ 21 / 10000 := by
    have h1 := pow_mul_exp_neg_antitone 2 (c := 1) (a := 11) zero_lt_one (by norm_num)
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
    simp only [neg_mul, one_mul] at h1; linarith [exp_neg_11_le]
  have h3_11 : y ^ 3 * Real.exp (-y) ≤ 23 / 1000 := by
    have h1 := pow_mul_exp_neg_antitone 3 (c := 1) (a := 11) zero_lt_one (by norm_num)
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
    simp only [neg_mul, one_mul] at h1; linarith [exp_neg_11_le]
  exact ⟨h2_165, h3_165, h4_165, h2_11, h3_11⟩

lemma log_u2_Ioc_bounds {y : ℝ} (hy : 11 ≤ y) :
    (2 * Real.log y - I_gamma 2 ≤ ∫ u in Ioc (0 : ℝ) y, u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) ∧
    ((∫ u in Ioc (0 : ℝ) y, u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) ≤
      2 * Real.log y - I_gamma 2 + 3 / 1000) := by
  have hy0 : 0 < y := by linarith
  have hint : IntegrableOn (fun u : ℝ => u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) (Ioi 0) :=
    IntegrableOn.congr_fun (((integrableOn_pow_exp_neg 2).const_mul (Real.log y)).sub (integrableOn_I_gamma 2 (by norm_num)))
      (fun u _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hadd := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hy0.le))
  rw [Set.Ioc_union_Ioi_eq_Ioi hy0.le] at hadd
  have htot : (∫ u in Ioi (0 : ℝ), u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) =
      2 * Real.log y - I_gamma 2 := by
    have hre : (fun u : ℝ => u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) =
        fun u : ℝ => Real.log y * (u ^ 2 * Real.exp (-u)) - u ^ 2 * Real.log u * Real.exp (-u) := by ext u; ring
    rw [hre, integral_sub ((integrableOn_pow_exp_neg 2).const_mul _) (integrableOn_I_gamma 2 (by norm_num)),
      integral_const_mul, integral_pow_exp_neg_eq 2]
    unfold I_gamma; norm_num; ring
  have htail_nn : 0 ≤ -(∫ u in Ioi y, u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) := by
    rw [← integral_neg]
    refine setIntegral_nonneg measurableSet_Ioi fun u (hu : y < u) => ?_
    have hlu : 0 ≤ Real.log u - Real.log y := sub_nonneg.mpr (Real.log_le_log hy0 hu.le)
    rw [show -(u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) =
      u ^ 2 * (Real.log u - Real.log y) * Real.exp (-u) by ring]
    exact mul_nonneg (mul_nonneg (sq_nonneg u) hlu) (Real.exp_pos _).le
  have htail_le : -(∫ u in Ioi y, u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) ≤ 3 / 1000 := by
    rw [← integral_neg]
    have hint_r : IntegrableOn (fun u : ℝ => (1 / y) * (u ^ 3 * Real.exp (-u))) (Ioi y) :=
      ((integrableOn_pow_exp_neg 3).mono_set (Ioi_subset_Ioi hy0.le)).const_mul _
    have hle : (∫ u in Ioi y, -(u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u))) ≤
        ∫ u in Ioi y, (1 / y) * (u ^ 3 * Real.exp (-u)) := by
      refine integral_mono_ae (hint.mono_set (Ioi_subset_Ioi hy0.le)).neg hint_r ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : y < u)
      have hu0 : 0 < u := by linarith
      have hlu : Real.log u - Real.log y ≤ u / y := by
        rw [← Real.log_div hu0.ne' hy0.ne']
        linarith [Real.log_le_sub_one_of_pos (div_pos hu0 hy0)]
      have h1 : -(u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) =
          u ^ 2 * (Real.log u - Real.log y) * Real.exp (-u) := by ring
      rw [h1]
      calc u ^ 2 * (Real.log u - Real.log y) * Real.exp (-u) ≤ u ^ 2 * (u / y) * Real.exp (-u) := by gcongr
        _ = (1 / y) * (u ^ 3 * Real.exp (-u)) := by ring
    rw [integral_const_mul, integral_pow3_exp_Ioi y hy0.le] at hle
    have hsimp : (1 / y) * ((y ^ 3 + 3 * y ^ 2 + 6 * y + 6) * Real.exp (-y)) =
        (1 + 3 / y + 6 / y ^ 2 + 6 / y ^ 3) * (y ^ 2 * Real.exp (-y)) := by field_simp [hy0.ne']
    rw [hsimp] at hle
    have h1 : 3 / y ≤ 3 / 11 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy
    have h2 : 6 / y ^ 2 ≤ 6 / 121 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
    have h3 : 6 / y ^ 3 ≤ 6 / 1331 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
    have hy2 := (exp_decay_bounds hy).2.2.2.1
    nlinarith [mul_le_mul (show 1 + 3 / y + 6 / y ^ 2 + 6 / y ^ 3 ≤ 14 / 10 by linarith) hy2 (by positivity) (by norm_num)]
  exact ⟨by linarith, by linarith⟩

/-! ### Part A: `1 - 2/y^2 ≤ y^2 * Fval` -/

theorem region_III_partA {β y : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hy : 11 ≤ y)
    (Fval : ℝ)
    (hF_shift : |Fval - ∫ r in (0 : ℝ)..(3 / 2), Real.exp (-y * r) * Vfun β r| ≤
      CF (3 / 2) * Real.exp (-y * (3 / 2)))
    (hI2_hi : I_gamma 2 ≤ 19 / 10) :
    1 - 2 / y ^ 2 ≤ y ^ 2 * Fval := by
  have hy0 : 0 < y := by linarith
  have hpi_lo : (3.14159 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < (3.14160 : ℝ) := by linarith [Real.pi_lt_d6]
  have hLy_lo : (239 / 100 : ℝ) ≤ Real.log y := log_11_ge.trans (Real.log_le_log (by norm_num) hy)
  obtain ⟨_, _, hy4_e165, hy2_e11, hy3_e11⟩ := exp_decay_bounds hy
  have hsplit_F : (∫ r in (0 : ℝ)..(3 / 2), Real.exp (-y * r) * Vfun β r) =
      (∫ r in Ioc (0 : ℝ) 1, Real.exp (-y * r) * Vfun β r) +
      (∫ r in Ioc (1 : ℝ) (3 / 2), Real.exp (-y * r) * Vfun β r) := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le_one (by norm_num)]
    exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (integrableOn_exp_Vfun hβ0 hβ1 hy0 le_rfl zero_le_one (by norm_num))
      (integrableOn_exp_Vfun hβ0 hβ1 hy0 zero_le_one (by norm_num) le_rfl)
  have h132_nn : 0 ≤ ∫ r in Ioc (1 : ℝ) (3 / 2), Real.exp (-y * r) * Vfun β r :=
    setIntegral_nonneg measurableSet_Ioc fun r hr =>
      mul_nonneg (Real.exp_pos _).le (Vfun_nonneg hβ0 hβ1 (by linarith [hr.1]) hr.2)
  set g_lo : ℝ → ℝ := fun r => Real.exp (-y * r) *
    (r - r ^ 3 / 6 + β ^ 2 * ((2 / Real.pi) * r ^ 2 * Real.log (1 / r) - (2 / 3) * r ^ 3))
  have hg_int : IntegrableOn g_lo (Ioc 0 1) := by
    have h1 : IntegrableOn (fun r : ℝ => Real.exp (-y * r) * (r - r ^ 3 / 6 - β ^ 2 * (2 / 3) * r ^ 3)) (Ioc 0 1) :=
      ((by fun_prop : Continuous fun r : ℝ => Real.exp (-y * r) * (r - r ^ 3 / 6 - β ^ 2 * (2 / 3) * r ^ 3)).intervalIntegrable 0 1).1
    have h2 : IntegrableOn (fun r : ℝ => (β ^ 2 * (2 / Real.pi)) * (Real.exp (-y * r) * r ^ 2 * Real.log (1 / r))) (Ioc 0 1) := by
      have hb : IntegrableOn (fun _ : ℝ => |β ^ 2 * (2 / Real.pi)|) (Ioc 0 1) := integrableOn_const (by simp)
      refine hb.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
        intro r hr; have hr0 : r ≠ 0 := hr.1.ne'; have h1r : 1 / r ≠ 0 := one_div_ne_zero hr0
        exact (by fun_prop : ContinuousAt (fun x : ℝ => β ^ 2 * (2 / Real.pi) * (Real.exp (-y * x) * x ^ 2 * Real.log (1 / x))) r).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (sq_pos_of_pos hr.1)]
        have hL_nn : 0 ≤ Real.log (1 / r) := by rw [one_div, Real.log_inv]; linarith [Real.log_nonpos hr.1.le hr.2]
        rw [abs_of_nonneg hL_nn]
        have hexp1 : Real.exp (-y * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hr.1])
        have hrL1 : r * Real.log (1 / r) ≤ 1 := (mul_log_inv_le_inv_e hr.1).trans (Real.exp_le_one_iff.mpr (by norm_num))
        have hprod : Real.exp (-y * r) * r ^ 2 * Real.log (1 / r) ≤ 1 := by
          have : r ^ 2 * Real.log (1 / r) = r * (r * Real.log (1 / r)) := by ring
          rw [mul_assoc, this]
          have h1 : r * (r * Real.log (1 / r)) ≤ 1 := by nlinarith [hr.1, hr.2]
          nlinarith [mul_nonneg hr.1.le (mul_nonneg hr.1.le hL_nn)]
        exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hprod
    refine IntegrableOn.congr_fun (h1.add h2) (fun r _ => by dsimp only [g_lo, Pi.add_apply]; ring) measurableSet_Ioc
  have hle : (∫ r in Ioc (0 : ℝ) 1, g_lo r) ≤ ∫ r in Ioc (0 : ℝ) 1, Real.exp (-y * r) * Vfun β r := by
    refine integral_mono_ae hg_int (integrableOn_exp_Vfun hβ0 hβ1 hy0 le_rfl zero_le_one (by norm_num)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact mul_le_mul_of_nonneg_left (Vfun_lower_Ioc_01 hβ0 hβ1 hr.1 hr.2) (Real.exp_pos _).le
  rw [sub_Ioc01 hy0 g_lo] at hle
  have hi1 : IntegrableOn (fun u : ℝ => u * Real.exp (-u)) (Ioc 0 y) :=
    (integrableOn_pow_exp_neg 1).mono_set Ioc_subset_Ioi_self |>.congr_fun (fun u _ => by simp) measurableSet_Ioc
  have hi3 : IntegrableOn (fun u : ℝ => u ^ 3 * Real.exp (-u)) (Ioc 0 y) :=
    (integrableOn_pow_exp_neg 3).mono_set Ioc_subset_Ioi_self
  have hiL : IntegrableOn (fun u : ℝ => u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) (Ioc 0 y) :=
    IntegrableOn.congr_fun
      ((((integrableOn_pow_exp_neg 2).mono_set Ioc_subset_Ioi_self).const_mul (Real.log y)).sub
        ((integrableOn_I_gamma 2 (by norm_num)).mono_set Ioc_subset_Ioi_self))
      (fun u _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioc
  have hrew : (∫ u in Ioc (0 : ℝ) y, g_lo (u / y)) =
      (1 / y) * (∫ u in Ioc (0 : ℝ) y, u * Real.exp (-u)) -
      (1 / (6 * y ^ 3)) * (∫ u in Ioc (0 : ℝ) y, u ^ 3 * Real.exp (-u)) +
      β ^ 2 * ((2 / (Real.pi * y ^ 2)) * (∫ u in Ioc (0 : ℝ) y, u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) -
        (2 / (3 * y ^ 3)) * (∫ u in Ioc (0 : ℝ) y, u ^ 3 * Real.exp (-u))) := by
    have hA : IntegrableOn (fun u : ℝ => (1 / y) * (u * Real.exp (-u)) - (1 / (6 * y ^ 3)) * (u ^ 3 * Real.exp (-u))) (Ioc 0 y) :=
      (hi1.const_mul _).sub (hi3.const_mul _)
    have hB : IntegrableOn (fun u : ℝ => (2 / (Real.pi * y ^ 2)) * (u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) -
        (2 / (3 * y ^ 3)) * (u ^ 3 * Real.exp (-u))) (Ioc 0 y) :=
      (hiL.const_mul _).sub (hi3.const_mul _)
    have hcongr : (∫ u in Ioc (0 : ℝ) y, g_lo (u / y)) =
        ∫ u in Ioc (0 : ℝ) y,
          (((1 / y) * (u * Real.exp (-u)) - (1 / (6 * y ^ 3)) * (u ^ 3 * Real.exp (-u))) +
          β ^ 2 * ((2 / (Real.pi * y ^ 2)) * (u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) -
            (2 / (3 * y ^ 3)) * (u ^ 3 * Real.exp (-u)))) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      dsimp only [g_lo]
      have hey : -y * (u / y) = -u := by field_simp [hy0.ne']
      have hlog : Real.log (1 / (u / y)) = Real.log y - Real.log u := by
        rw [one_div_div, Real.log_div hy0.ne' hu.1.ne']
      rw [hey, hlog]; field_simp [hy0.ne', Real.pi_ne_zero]
    rw [hcongr, integral_add hA (hB.const_mul (β ^ 2)), integral_sub (hi1.const_mul _) (hi3.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_sub (hiL.const_mul _) (hi3.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hrew] at hle
  have hu1_val : (∫ u in Ioc (0 : ℝ) y, u * Real.exp (-u)) = 1 - (y + 1) * Real.exp (-y) := by
    rw [← intervalIntegral.integral_of_le hy0.le]; exact integral_u_exp_Icc y hy0.le
  have hu3_le : (∫ u in Ioc (0 : ℝ) y, u ^ 3 * Real.exp (-u)) ≤ 6 := by
    have hadd := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((integrableOn_pow_exp_neg 3).mono_set Ioc_subset_Ioi_self)
      ((integrableOn_pow_exp_neg 3).mono_set (Ioi_subset_Ioi hy0.le))
    rw [Set.Ioc_union_Ioi_eq_Ioi hy0.le, integral_pow_exp_neg_eq 3] at hadd
    have htail_nn : 0 ≤ ∫ u in Ioi y, u ^ 3 * Real.exp (-u) :=
      setIntegral_nonneg measurableSet_Ioi fun u (hu : y < u) => mul_nonneg (pow_nonneg (by linarith) 3) (Real.exp_pos _).le
    norm_num at hadd; linarith
  have hbeta_nn : 0 ≤ (2 / (Real.pi * y ^ 2)) * (∫ u in Ioc (0 : ℝ) y, u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) -
      (2 / (3 * y ^ 3)) * (∫ u in Ioc (0 : ℝ) y, u ^ 3 * Real.exp (-u)) := by
    have hL_ge : 2 * Real.log y - 19 / 10 ≤ ∫ u in Ioc (0 : ℝ) y, u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u) := by
      linarith [(log_u2_Ioc_bounds hy).1]
    have h1 : 1 / y ^ 2 ≤ (2 / (Real.pi * y ^ 2)) * (2 * Real.log y - 19 / 10) := by
      rw [div_le_iff₀ (sq_pos_of_pos hy0)]
      have : (2 / (Real.pi * y ^ 2)) * (2 * Real.log y - 19 / 10) * y ^ 2 =
          2 * (2 * Real.log y - 19 / 10) / Real.pi := by field_simp [hy0.ne', Real.pi_ne_zero]
      rw [this, one_le_div Real.pi_pos]; linarith
    have h2 : (2 / (3 * y ^ 3)) * (∫ u in Ioc (0 : ℝ) y, u ^ 3 * Real.exp (-u)) ≤ 4 / y ^ 3 := by
      have : (2 / (3 * y ^ 3)) * 6 = 4 / y ^ 3 := by field_simp [hy0.ne']; ring
      nlinarith [mul_le_mul_of_nonneg_left hu3_le (show 0 ≤ 2 / (3 * y ^ 3) by positivity)]
    have h3 : 4 / y ^ 3 ≤ 1 / y ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hy0)]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hL_ge (show 0 ≤ 2 / (Real.pi * y ^ 2) by positivity)]
  have h01_lb : (1 / y ^ 2) * (1 - (y + 1) * Real.exp (-y) - 1 / y ^ 2) ≤
      ∫ r in Ioc (0 : ℝ) 1, Real.exp (-y * r) * Vfun β r := by
    have hterm3 : (1 / (6 * y ^ 3)) * (∫ u in Ioc (0 : ℝ) y, u ^ 3 * Real.exp (-u)) ≤ (1 / (6 * y ^ 3)) * 6 :=
      mul_le_mul_of_nonneg_left hu3_le (by positivity)
    have htermb : 0 ≤ β ^ 2 * ((2 / (Real.pi * y ^ 2)) *
        (∫ u in Ioc (0 : ℝ) y, u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) -
        (2 / (3 * y ^ 3)) * (∫ u in Ioc (0 : ℝ) y, u ^ 3 * Real.exp (-u))) :=
      mul_nonneg (sq_nonneg β) hbeta_nn
    rw [hu1_val] at hle
    have hmain : (1 / y) * ((1 / y) * (1 - (y + 1) * Real.exp (-y)) - (1 / (6 * y ^ 3)) * 6) ≤
        ∫ r in Ioc (0 : ℝ) 1, Real.exp (-y * r) * Vfun β r := by
      have hmid : (1 / y) * (1 - (y + 1) * Real.exp (-y)) - (1 / (6 * y ^ 3)) * 6 ≤
          (1 / y) * (1 - (y + 1) * Real.exp (-y)) - (1 / (6 * y ^ 3)) * (∫ u in Ioc (0 : ℝ) y, u ^ 3 * Real.exp (-u)) +
          β ^ 2 * ((2 / (Real.pi * y ^ 2)) * (∫ u in Ioc (0 : ℝ) y, u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) -
            (2 / (3 * y ^ 3)) * (∫ u in Ioc (0 : ℝ) y, u ^ 3 * Real.exp (-u))) := by
        linarith [hterm3, htermb]
      exact (mul_le_mul_of_nonneg_left hmid (div_nonneg zero_le_one hy0.le)).trans hle
    have hsimp : (1 / y) * ((1 / y) * (1 - (y + 1) * Real.exp (-y)) - (1 / (6 * y ^ 3)) * 6) =
        (1 / y ^ 2) * (1 - (y + 1) * Real.exp (-y) - 1 / y ^ 2) := by field_simp [hy0.ne']
    linarith
  have hshift_lo := (abs_le.mp hF_shift).1
  have hmul_lo : y ^ 2 * ((1 / y ^ 2) * (1 - (y + 1) * Real.exp (-y) - 1 / y ^ 2) - CF (3 / 2) * Real.exp (-y * (3 / 2))) ≤
      y ^ 2 * Fval := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg y)
  have hsimp : y ^ 2 * ((1 / y ^ 2) * (1 - (y + 1) * Real.exp (-y) - 1 / y ^ 2) - CF (3 / 2) * Real.exp (-y * (3 / 2))) =
      1 - 1 / y ^ 2 - (y + 1) * Real.exp (-y) - CF (3 / 2) * (y ^ 2 * Real.exp (-y * (3 / 2))) := by
    field_simp [hy0.ne']; ring
  rw [hsimp] at hmul_lo
  have herr_le : (y + 1) * Real.exp (-y) + CF (3 / 2) * (y ^ 2 * Real.exp (-y * (3 / 2))) ≤ 1 / y ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hy0)]
    have h1 : y ^ 2 * ((y + 1) * Real.exp (-y)) = y ^ 3 * Real.exp (-y) + y ^ 2 * Real.exp (-y) := by ring
    have h2 : y ^ 2 * (CF (3 / 2) * (y ^ 2 * Real.exp (-y * (3 / 2)))) =
        CF (3 / 2) * (y ^ 4 * Real.exp (-y * (3 / 2))) := by ring
    have hCF_pos : 0 ≤ CF (3 / 2) := by
      unfold CF
      have hpi3 : 3 < Real.pi := by linarith
      have : 0 < 1 - 1 / Real.pi := by rw [sub_pos, div_lt_one Real.pi_pos]; linarith
      exact div_nonneg (Real.exp_pos _).le this.le
    have hprod : CF (3 / 2) * (y ^ 4 * Real.exp (-y * (3 / 2))) ≤ 6 * (11 / 10000) :=
      mul_le_mul CF_three_halves_le hy4_e165 (mul_nonneg (pow_nonneg hy0.le 4) (Real.exp_pos _).le) (by norm_num)
    linarith
  have h2y : 2 / y ^ 2 = 1 / y ^ 2 + 1 / y ^ 2 := by ring
  linarith

private lemma region_III_partB_alg {y : ℝ} (hy : 11 ≤ y) :
    (2 / (Real.pi * y)) * (2 * Real.log y - 9 / 5 + 3 / 1000) ≤ 175 / 1000 ∧
    (224 / (100 * Real.pi ^ 2 * y ^ 2)) * (6 * (Real.log y) ^ 2 - 2 * (37 / 5) * Real.log y + 61 / 5) ≤ 22 / 1000 := by
  have hy0 : 0 < y := by linarith
  have hpi_lo : (3.14159 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hLy_lo : (239 / 100 : ℝ) ≤ Real.log y := log_11_ge.trans (Real.log_le_log (by norm_num) hy)
  have he24 : (1102 / 100 : ℝ) ≤ Real.exp (24 / 10) := by
    have h2 : Real.exp (24 / 10) = (Real.exp 1) ^ 2 * Real.exp (2 / 5) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have he1 : 2.71828 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he4 := Real.exp_bound (x := 2 / 5) (n := 5) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at he4
    rw [abs_le] at he4; norm_num at he4
    have hsq : (2.71828 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith [Real.exp_pos 1]
    rw [h2]; nlinarith [hsq, he4.1, Real.exp_pos (2 / 5)]
  have hlog11_hi : Real.log 11 ≤ 24 / 10 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]; linarith
  constructor
  · have hanti : AntitoneOn (fun x : ℝ => (2 * Real.log x - 9 / 5 + 3 / 1000) / x) (Ici 11) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 11)
      · intro x hx
        have hx0 : x ≠ 0 := by linarith [Set.mem_Ici.mp hx]
        exact ((((Real.continuousAt_log hx0).const_mul 2).sub continuousAt_const |>.add continuousAt_const).div
          continuousAt_id hx0).continuousWithinAt
      · intro x hx
        have hx11 : 11 ≤ x := interior_subset hx
        have hx0 : x ≠ 0 := by linarith
        exact ((((Real.hasDerivAt_log hx0).const_mul 2).sub_const (9 / 5) |>.add_const (3 / 1000)).div
          (hasDerivAt_id x) hx0).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx11 : 11 ≤ x := interior_subset hx
        have hx0 : 0 < x := by linarith
        have hd : HasDerivAt (fun u : ℝ => (2 * Real.log u - 9 / 5 + 3 / 1000) / u)
            ((2 - 2 * Real.log x + 9 / 5 - 3 / 1000) / x ^ 2) x :=
          ((((Real.hasDerivAt_log hx0.ne').const_mul 2).sub_const (9 / 5) |>.add_const (3 / 1000)).div
            (hasDerivAt_id x) hx0.ne').congr_deriv (by simp only [id_eq]; field_simp [hx0.ne']; ring)
        rw [hd.deriv]
        have hLx : 239 / 100 ≤ Real.log x := log_11_ge.trans (Real.log_le_log (by norm_num) hx11)
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg x)
    have h1 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
    have h2 : (2 * Real.log 11 - 9 / 5 + 3 / 1000) / 11 ≤ 3003 / 11000 := by linarith
    have h3 : (2 / (Real.pi * y)) * (2 * Real.log y - 9 / 5 + 3 / 1000) =
        (2 / Real.pi) * ((2 * Real.log y - 9 / 5 + 3 / 1000) / y) := by ring
    rw [h3]
    have hpi2 : 2 / Real.pi ≤ 2 / 3.14159 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_lo.le
    have hnn : 0 ≤ (2 * Real.log y - 9 / 5 + 3 / 1000) / y := div_nonneg (by linarith) hy0.le
    nlinarith [mul_le_mul hpi2 (h1.trans h2) hnn (by norm_num)]
  · have hquad_y2 : (6 * (Real.log y) ^ 2 - 2 * (37 / 5) * Real.log y + 61 / 5) / y ^ 2 ≤ 95 / 1000 := by
      rw [div_le_iff₀ (sq_pos_of_pos hy0)]
      set t : ℝ := Real.log y - 24 / 10
      have hy2_eq : y ^ 2 = (Real.exp (24 / 10)) ^ 2 * Real.exp (2 * t) := by
        have : y = Real.exp (24 / 10) * Real.exp t := by
          rw [← Real.exp_add, show (24 / 10 : ℝ) + t = Real.log y by dsimp only [t]; ring, Real.exp_log hy0]
        have ht2 : (Real.exp t) ^ 2 = Real.exp (2 * t) := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [this, mul_pow, ht2]
      have hL_eq : 6 * (Real.log y) ^ 2 - 2 * (37 / 5) * Real.log y + 61 / 5 =
          1124 / 100 + 14 * t + 6 * t ^ 2 := by dsimp only [t]; ring
      rw [hy2_eq, hL_eq]
      have he48 : (12144 / 100 : ℝ) ≤ (Real.exp (24 / 10)) ^ 2 := by nlinarith
      by_cases ht : 0 ≤ t
      · have h1 := exp_ge_quad_nonneg (show 0 ≤ 2 * t by linarith)
        have hpos : 0 ≤ 1 + 2 * t + (2 * t) ^ 2 / 2 := by positivity
        nlinarith [mul_le_mul he48 h1 hpos (by positivity)]
      · push Not at ht
        have ht_lo : -(1 / 100 : ℝ) ≤ t := by dsimp only [t]; linarith
        have h1 : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
        have hpos : 0 ≤ 1 + 2 * t := by linarith
        nlinarith [mul_le_mul he48 h1 hpos (by positivity)]
    have hrew : (224 / (100 * Real.pi ^ 2 * y ^ 2)) * (6 * (Real.log y) ^ 2 - 2 * (37 / 5) * Real.log y + 61 / 5) =
        (224 / (100 * Real.pi ^ 2)) * ((6 * (Real.log y) ^ 2 - 2 * (37 / 5) * Real.log y + 61 / 5) / y ^ 2) := by ring
    rw [hrew]
    have hpi2 : 224 / (100 * Real.pi ^ 2) ≤ 23 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hpi_lo]
    have hnn : 0 ≤ (6 * (Real.log y) ^ 2 - 2 * (37 / 5) * Real.log y + 61 / 5) / y ^ 2 :=
      div_nonneg (by nlinarith [sq_nonneg (Real.log y - 37 / 30)]) (sq_nonneg y)
    nlinarith [mul_le_mul hpi2 hquad_y2 hnn (by norm_num)]

/-! ### Part B: `y^2 * Fval ≤ 6/5` -/

set_option maxHeartbeats 400000 in
theorem region_III_partB {β y : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hy : 11 ≤ y)
    (Fval : ℝ)
    (hF_shift : |Fval - ∫ r in (0 : ℝ)..(3 / 2), Real.exp (-y * r) * Vfun β r| ≤
      CF (3 / 2) * Real.exp (-y * (3 / 2)))
    (hI2_lo : 9 / 5 ≤ I_gamma 2) (hJ3_hi : J_gamma 3 ≤ 61 / 5) :
    y ^ 2 * Fval ≤ 6 / 5 := by
  have hy0 : 0 < y := by linarith
  have hpi_lo : (3.14159 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hLy_lo : (239 / 100 : ℝ) ≤ Real.log y := log_11_ge.trans (Real.log_le_log (by norm_num) hy)
  obtain ⟨hy2_e165, _, _, hy2_e11, _⟩ := exp_decay_bounds hy
  have hI3_eq : I_gamma 3 = 3 * I_gamma 2 + 2 := by
    have := I_gamma_recurrence 3 (by norm_num); norm_num at this; exact this
  have hsplit_F : (∫ r in (0 : ℝ)..(3 / 2), Real.exp (-y * r) * Vfun β r) =
      (∫ r in Ioc (0 : ℝ) 1, Real.exp (-y * r) * Vfun β r) +
      (∫ r in Ioc (1 : ℝ) (3 / 2), Real.exp (-y * r) * Vfun β r) := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le_one (by norm_num)]
    exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (integrableOn_exp_Vfun hβ0 hβ1 hy0 le_rfl zero_le_one (by norm_num))
      (integrableOn_exp_Vfun hβ0 hβ1 hy0 zero_le_one (by norm_num) le_rfl)
  have h132_hi : (∫ r in Ioc (1 : ℝ) (3 / 2), Real.exp (-y * r) * Vfun β r) ≤ (3 / 4) * Real.exp (-y) := by
    have hle : (∫ r in Ioc (1 : ℝ) (3 / 2), Real.exp (-y * r) * Vfun β r) ≤
        ∫ _ in Ioc (1 : ℝ) (3 / 2), (3 / 2 : ℝ) * Real.exp (-y) := by
      refine integral_mono_ae (integrableOn_exp_Vfun hβ0 hβ1 hy0 zero_le_one (by norm_num) le_rfl)
        (integrableOn_const (by simp)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hexp : Real.exp (-y * r) ≤ Real.exp (-y) := Real.exp_le_exp.mpr (by nlinarith [hr.1])
      have hV := Vfun_le_on_Icc_1_32 hβ0 hβ1 hr.1.le hr.2
      have hVnn := Vfun_nonneg hβ0 hβ1 (by linarith [hr.1]) hr.2
      calc Real.exp (-y * r) * Vfun β r ≤ Real.exp (-y) * (3 / 2) := mul_le_mul hexp hV hVnn (Real.exp_pos _).le
        _ = 3 / 2 * Real.exp (-y) := by ring
    have hconst : (∫ _ in Ioc (1 : ℝ) (3 / 2), (3 / 2 : ℝ) * Real.exp (-y)) = (3 / 4) * Real.exp (-y) := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]; ring
    linarith
  set g_hi : ℝ → ℝ := fun r => Real.exp (-y * r) *
    (r + (2 / Real.pi) * r ^ 2 * Real.log (1 / r) +
      (224 / (100 * Real.pi ^ 2)) * r ^ 3 * (Real.log (1 / r)) ^ 2)
  have hV_le_g : ∀ r ∈ Ioc (0 : ℝ) 1, Real.exp (-y * r) * Vfun β r ≤ g_hi r := by
    intro r hr
    have hr0 : 0 < r := hr.1
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hu := Vfun_upper_Ioc_01 hβ0 hβ1 hr0 hr.2
    have hL : 0 ≤ Real.log (1 / r) := by rw [one_div, Real.log_inv]; linarith [Real.log_nonpos hr0.le hr.2]
    have hb2 : β ^ 2 ≤ 1 := by nlinarith
    have ht1 : β ^ 2 * ((2 / Real.pi) * r ^ 2 * Real.log (1 / r)) ≤ (2 / Real.pi) * r ^ 2 * Real.log (1 / r) :=
      mul_le_of_le_one_left (by positivity) hb2
    have ht2 : β ^ 2 * ((224 / (100 * Real.pi ^ 2)) * r ^ 3 * (Real.log (1 / r)) ^ 2) ≤
        (224 / (100 * Real.pi ^ 2)) * r ^ 3 * (Real.log (1 / r)) ^ 2 :=
      mul_le_of_le_one_left (by positivity) hb2
    have hr3 : 0 ≤ r ^ 3 / 7 + β ^ 2 * ((11 / 28) * r ^ 3) := by positivity
    linarith
  have hg_int : IntegrableOn g_hi (Ioc 0 1) := by
    have hC : IntegrableOn (fun _ : ℝ => (5 : ℝ)) (Ioc 0 1) := integrableOn_const (by simp)
    refine hC.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      intro r hr; have hr0 : r ≠ 0 := hr.1.ne'; have h1r : 1 / r ≠ 0 := one_div_ne_zero hr0
      exact (by dsimp only [g_hi]; fun_prop : ContinuousAt g_hi r).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr0 : 0 < r := hr.1
      have hL : 0 ≤ Real.log (1 / r) := by rw [one_div, Real.log_inv]; linarith [Real.log_nonpos hr0.le hr.2]
      dsimp only [g_hi]; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hexp1 : Real.exp (-y * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hrL1 : r * Real.log (1 / r) ≤ 1 := (mul_log_inv_le_inv_e hr0).trans (Real.exp_le_one_iff.mpr (by norm_num))
      have h1 : (2 / Real.pi) * r ^ 2 * Real.log (1 / r) ≤ 1 := by
        have : (2 / Real.pi) * r ^ 2 * Real.log (1 / r) = (2 / Real.pi) * r * (r * Real.log (1 / r)) := by ring
        rw [this]
        have hpi_le : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr (by linarith)
        have hpr : (2 / Real.pi) * r ≤ 1 := by nlinarith [hr.2]
        exact mul_le_one₀ hpr (mul_nonneg hr0.le hL) hrL1
      have h2 : (224 / (100 * Real.pi ^ 2)) * r ^ 3 * (Real.log (1 / r)) ^ 2 ≤ 1 := by
        have : (224 / (100 * Real.pi ^ 2)) * r ^ 3 * (Real.log (1 / r)) ^ 2 =
            (224 / (100 * Real.pi ^ 2)) * r * (r * Real.log (1 / r)) ^ 2 := by ring
        rw [this]
        have hpi_le : 224 / (100 * Real.pi ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
        have hpr : (224 / (100 * Real.pi ^ 2)) * r ≤ 1 := by nlinarith [hr.2]
        have hsq1 : (r * Real.log (1 / r)) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hr0.le hL]
        exact mul_le_one₀ hpr (sq_nonneg _) hsq1
      nlinarith [hr.2, Real.exp_pos (-y * r)]
  have hle := integral_mono_ae (integrableOn_exp_Vfun hβ0 hβ1 hy0 le_rfl zero_le_one (by norm_num)) hg_int
    (ae_restrict_of_forall_mem measurableSet_Ioc hV_le_g)
  rw [sub_Ioc01 hy0 g_hi] at hle
  have hi1 : IntegrableOn (fun u : ℝ => u * Real.exp (-u)) (Ioc 0 y) :=
    (integrableOn_pow_exp_neg 1).mono_set Ioc_subset_Ioi_self |>.congr_fun (fun u _ => by simp) measurableSet_Ioc
  have hiL : IntegrableOn (fun u : ℝ => u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) (Ioc 0 y) :=
    IntegrableOn.congr_fun
      ((((integrableOn_pow_exp_neg 2).mono_set Ioc_subset_Ioi_self).const_mul (Real.log y)).sub
        ((integrableOn_I_gamma 2 (by norm_num)).mono_set Ioc_subset_Ioi_self))
      (fun u _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioc
  have hiL2 : IntegrableOn (fun u : ℝ => u ^ 3 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u)) (Ioi 0) :=
    IntegrableOn.congr_fun
      ((((integrableOn_pow_exp_neg 3).const_mul ((Real.log y) ^ 2)).sub
        ((integrableOn_I_gamma 3 (by norm_num)).const_mul (2 * Real.log y))).add
        (integrableOn_J_gamma 3 (by norm_num)))
      (fun u _ => by dsimp only [Pi.add_apply, Pi.sub_apply]; ring) measurableSet_Ioi
  have hrew : (∫ u in Ioc (0 : ℝ) y, g_hi (u / y)) =
      (1 / y) * (∫ u in Ioc (0 : ℝ) y, u * Real.exp (-u)) +
      (2 / (Real.pi * y ^ 2)) * (∫ u in Ioc (0 : ℝ) y, u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) +
      (224 / (100 * Real.pi ^ 2 * y ^ 3)) * (∫ u in Ioc (0 : ℝ) y, u ^ 3 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u)) := by
    have hAB : IntegrableOn (fun u : ℝ => (1 / y) * (u * Real.exp (-u)) +
        (2 / (Real.pi * y ^ 2)) * (u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u))) (Ioc 0 y) :=
      (hi1.const_mul _).add (hiL.const_mul _)
    have hcongr : (∫ u in Ioc (0 : ℝ) y, g_hi (u / y)) =
        ∫ u in Ioc (0 : ℝ) y,
          (((1 / y) * (u * Real.exp (-u)) +
            (2 / (Real.pi * y ^ 2)) * (u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u))) +
          (224 / (100 * Real.pi ^ 2 * y ^ 3)) * (u ^ 3 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u))) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      dsimp only [g_hi]
      have hey : -y * (u / y) = -u := by field_simp [hy0.ne']
      have hlog : Real.log (1 / (u / y)) = Real.log y - Real.log u := by
        rw [one_div_div, Real.log_div hy0.ne' hu.1.ne']
      rw [hey, hlog]; field_simp [hy0.ne', Real.pi_ne_zero]
    rw [hcongr, integral_add hAB ((hiL2.mono_set Ioc_subset_Ioi_self).const_mul _),
      integral_add (hi1.const_mul _) (hiL.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hrew] at hle
  have hu1_le : (∫ u in Ioc (0 : ℝ) y, u * Real.exp (-u)) ≤ 1 := by
    rw [← intervalIntegral.integral_of_le hy0.le, integral_u_exp_Icc y hy0.le]
    have : 0 ≤ (y + 1) * Real.exp (-y) := by positivity
    linarith
  have huL_le : (∫ u in Ioc (0 : ℝ) y, u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) ≤
      2 * Real.log y - 9 / 5 + 3 / 1000 := by linarith [(log_u2_Ioc_bounds hy).2]
  have huL2_le : (∫ u in Ioc (0 : ℝ) y, u ^ 3 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u)) ≤
      6 * (Real.log y) ^ 2 - 2 * (37 / 5) * Real.log y + 61 / 5 := by
    have hadd := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hiL2.mono_set Ioc_subset_Ioi_self) (hiL2.mono_set (Ioi_subset_Ioi hy0.le))
    rw [Set.Ioc_union_Ioi_eq_Ioi hy0.le] at hadd
    have htail_nn : 0 ≤ ∫ u in Ioi y, u ^ 3 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u) :=
      setIntegral_nonneg measurableSet_Ioi fun u (hu : y < u) =>
        mul_nonneg (mul_nonneg (pow_nonneg (by linarith) 3) (sq_nonneg _)) (Real.exp_pos _).le
    have htot : (∫ u in Ioi (0 : ℝ), u ^ 3 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u)) =
        6 * (Real.log y) ^ 2 - 2 * I_gamma 3 * Real.log y + J_gamma 3 := by
      have hsub1 : IntegrableOn (fun u : ℝ => (Real.log y) ^ 2 * (u ^ 3 * Real.exp (-u)) -
          (2 * Real.log y) * (u ^ 3 * Real.log u * Real.exp (-u))) (Ioi 0) :=
        ((integrableOn_pow_exp_neg 3).const_mul _).sub ((integrableOn_I_gamma 3 (by norm_num)).const_mul _)
      have hre : (fun u : ℝ => u ^ 3 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u)) =
          fun u : ℝ => ((Real.log y) ^ 2 * (u ^ 3 * Real.exp (-u)) -
            (2 * Real.log y) * (u ^ 3 * Real.log u * Real.exp (-u))) +
            u ^ 3 * (Real.log u) ^ 2 * Real.exp (-u) := by ext u; ring
      rw [hre, integral_add hsub1 (integrableOn_J_gamma 3 (by norm_num)),
        integral_sub ((integrableOn_pow_exp_neg 3).const_mul _) ((integrableOn_I_gamma 3 (by norm_num)).const_mul _),
        integral_const_mul, integral_const_mul, integral_pow_exp_neg_eq 3]
      unfold I_gamma J_gamma; norm_num; ring
    have hI3_ge : 37 / 5 ≤ I_gamma 3 := by linarith
    nlinarith [hLy_lo]
  have h01_hi : y ^ 2 * (∫ r in Ioc (0 : ℝ) 1, Real.exp (-y * r) * Vfun β r) ≤
      1 + (2 / (Real.pi * y)) * (2 * Real.log y - 9 / 5 + 3 / 1000) +
      (224 / (100 * Real.pi ^ 2 * y ^ 2)) * (6 * (Real.log y) ^ 2 - 2 * (37 / 5) * Real.log y + 61 / 5) := by
    have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg y)
    have hsimp : ∀ A B C : ℝ, y ^ 2 * ((1 / y) * ((1 / y) * A +
        (2 / (Real.pi * y ^ 2)) * B + (224 / (100 * Real.pi ^ 2 * y ^ 3)) * C)) =
        A + (2 / (Real.pi * y)) * B + (224 / (100 * Real.pi ^ 2 * y ^ 2)) * C := by
      intro A B C; field_simp [hy0.ne', Real.pi_ne_zero]
    rw [hsimp] at hmul
    have h1 := mul_le_mul_of_nonneg_left huL_le (show 0 ≤ 2 / (Real.pi * y) by positivity)
    have h2 := mul_le_mul_of_nonneg_left huL2_le (show 0 ≤ 224 / (100 * Real.pi ^ 2 * y ^ 2) by positivity)
    linarith [hmul, hu1_le, h1, h2]
  obtain ⟨hT1, hT2⟩ := region_III_partB_alg hy
  have hshift_hi := (abs_le.mp hF_shift).2
  have hmul_hi : y ^ 2 * Fval ≤ y ^ 2 * (∫ r in Ioc (0 : ℝ) 1, Real.exp (-y * r) * Vfun β r) +
      y ^ 2 * (∫ r in Ioc (1 : ℝ) (3 / 2), Real.exp (-y * r) * Vfun β r) +
      CF (3 / 2) * (y ^ 2 * Real.exp (-y * (3 / 2))) := by
    have := mul_le_mul_of_nonneg_left (show Fval ≤ (∫ r in Ioc (0 : ℝ) 1, Real.exp (-y * r) * Vfun β r) +
        (∫ r in Ioc (1 : ℝ) (3 / 2), Real.exp (-y * r) * Vfun β r) + CF (3 / 2) * Real.exp (-y * (3 / 2)) by linarith)
      (sq_nonneg y)
    linarith
  have htail132 : y ^ 2 * (∫ r in Ioc (1 : ℝ) (3 / 2), Real.exp (-y * r) * Vfun β r) ≤ (3 / 4) * (21 / 10000) := by
    nlinarith [mul_le_mul_of_nonneg_left h132_hi (sq_nonneg y)]
  have htailH : CF (3 / 2) * (y ^ 2 * Real.exp (-y * (3 / 2))) ≤ 6 * (1 / 100000) := by
    have hCF_nn : 0 ≤ CF (3 / 2) := by
      unfold CF
      have hden : 0 < 1 - 1 / Real.pi := by rw [sub_pos, div_lt_one Real.pi_pos]; linarith
      positivity
    nlinarith [mul_le_mul CF_three_halves_le hy2_e165 (by positivity) (by norm_num)]
  linarith

/-! ### Part C: `-(2 * c0 * log (y / 5)) ≤ y^3 * (2 * Fval + y * F'val)` -/

lemma integral_2u3L2_2y_ge {y : ℝ} (hy : 11 ≤ y)
    (hI2_lo : 9 / 5 ≤ I_gamma 2) (_hI2_hi : I_gamma 2 ≤ 19 / 10) (hJ3_hi : J_gamma 3 ≤ 61 / 5) :
    -(1285 / 100 * (Real.log y) ^ 2 - 4135 / 100 * Real.log y + 3987 / 100) ≤
      ∫ u in Ioc (2 : ℝ) y, (2 - u) * u ^ 3 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u) := by
  have hy0 : 0 < y := by linarith
  have hLy_lo : (239 / 100 : ℝ) ≤ Real.log y := log_11_ge.trans (Real.log_le_log (by norm_num) hy)
  have hI3_eq : I_gamma 3 = 3 * I_gamma 2 + 2 := by
    have := I_gamma_recurrence 3 (by norm_num); norm_num at this; exact this
  have hI4_eq : I_gamma 4 = 4 * I_gamma 3 + 6 := by
    have := I_gamma_recurrence 4 (by norm_num); norm_num at this; exact this
  have hJ4_eq : J_gamma 4 = 4 * J_gamma 3 + 2 * I_gamma 3 := by
    have := J_gamma_recurrence 4 (by norm_num); norm_num at this; exact this
  have hi_2u3 : IntegrableOn (fun u : ℝ => (2 - u) * u ^ 3 * Real.exp (-u)) (Ioi 0) :=
    IntegrableOn.congr_fun (((integrableOn_pow_exp_neg 3).const_mul 2).sub (integrableOn_pow_exp_neg 4))
      (fun u _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hi3L2 : IntegrableOn (fun u : ℝ => u ^ 3 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u)) (Ioi 0) :=
    IntegrableOn.congr_fun
      ((((integrableOn_pow_exp_neg 3).const_mul ((Real.log y) ^ 2)).sub
        ((integrableOn_I_gamma 3 (by norm_num)).const_mul (2 * Real.log y))).add
        (integrableOn_J_gamma 3 (by norm_num)))
      (fun u _ => by dsimp only [Pi.add_apply, Pi.sub_apply]; ring) measurableSet_Ioi
  have hi4L2 : IntegrableOn (fun u : ℝ => u ^ 4 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u)) (Ioi 0) :=
    IntegrableOn.congr_fun
      ((((integrableOn_pow_exp_neg 4).const_mul ((Real.log y) ^ 2)).sub
        ((integrableOn_I_gamma 4 (by norm_num)).const_mul (2 * Real.log y))).add
        (integrableOn_J_gamma 4 (by norm_num)))
      (fun u _ => by dsimp only [Pi.add_apply, Pi.sub_apply]; ring) measurableSet_Ioi
  have hi_2u3L2 : IntegrableOn (fun u : ℝ => (2 - u) * u ^ 3 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u)) (Ioi 0) :=
    IntegrableOn.congr_fun ((hi3L2.const_mul 2).sub hi4L2) (fun u _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hsub2y : Ioc (2 : ℝ) y ⊆ Ioi (0 : ℝ) := fun u hu => Set.mem_Ioi.mpr (by linarith [hu.1])
  have hsub12 : Ioc (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun u hu => Set.mem_Ioi.mpr (by linarith [hu.1])
  have hge_Ioi2 : (∫ u in Ioi (2 : ℝ), (2 - u) * u ^ 3 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u)) ≤
      ∫ u in Ioc (2 : ℝ) y, (2 - u) * u ^ 3 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u) := by
    have hadd := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hi_2u3L2.mono_set hsub2y) (hi_2u3L2.mono_set (Ioi_subset_Ioi hy0.le))
    rw [Set.Ioc_union_Ioi_eq_Ioi (by linarith)] at hadd
    have htail_np : (∫ u in Ioi y, (2 - u) * u ^ 3 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u)) ≤ 0 := by
      rw [← neg_nonneg, ← integral_neg]
      refine setIntegral_nonneg measurableSet_Ioi fun u (hu : y < u) => ?_
      have : -((2 - u) * u ^ 3 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u)) =
          (u - 2) * u ^ 3 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u) := by ring
      rw [this]; exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by linarith) 3)) (sq_nonneg _)) (Real.exp_pos _).le
    linarith
  have hsplit_0 : (∫ u in Ioi (0 : ℝ), (2 - u) * u ^ 3 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u)) =
      (∫ u in Ioc (0 : ℝ) 2, (2 - u) * u ^ 3 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u)) +
      (∫ u in Ioi (2 : ℝ), (2 - u) * u ^ 3 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 2)]
    exact setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hi_2u3L2.mono_set Ioc_subset_Ioi_self) (hi_2u3L2.mono_set (Ioi_subset_Ioi (by norm_num)))
  have htot_eq : (∫ u in Ioi (0 : ℝ), (2 - u) * u ^ 3 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u)) =
      -(12 * (Real.log y) ^ 2 - 2 * (6 * I_gamma 2 + 10) * Real.log y + (2 * J_gamma 3 + 6 * I_gamma 2 + 4)) := by
    have h3_val : (∫ u in Ioi (0 : ℝ), u ^ 3 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u)) =
        6 * (Real.log y) ^ 2 - 2 * I_gamma 3 * Real.log y + J_gamma 3 := by
      have hsub1 : IntegrableOn (fun u : ℝ => (Real.log y) ^ 2 * (u ^ 3 * Real.exp (-u)) -
          (2 * Real.log y) * (u ^ 3 * Real.log u * Real.exp (-u))) (Ioi 0) :=
        ((integrableOn_pow_exp_neg 3).const_mul _).sub ((integrableOn_I_gamma 3 (by norm_num)).const_mul _)
      have hre : (fun u : ℝ => u ^ 3 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u)) =
          fun u : ℝ => ((Real.log y) ^ 2 * (u ^ 3 * Real.exp (-u)) -
            (2 * Real.log y) * (u ^ 3 * Real.log u * Real.exp (-u))) + u ^ 3 * (Real.log u) ^ 2 * Real.exp (-u) := by ext u; ring
      rw [hre, integral_add hsub1 (integrableOn_J_gamma 3 (by norm_num)),
        integral_sub ((integrableOn_pow_exp_neg 3).const_mul _) ((integrableOn_I_gamma 3 (by norm_num)).const_mul _),
        integral_const_mul, integral_const_mul, integral_pow_exp_neg_eq 3]
      unfold I_gamma J_gamma; norm_num; ring
    have h4_val : (∫ u in Ioi (0 : ℝ), u ^ 4 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u)) =
        24 * (Real.log y) ^ 2 - 2 * I_gamma 4 * Real.log y + J_gamma 4 := by
      have hsub1 : IntegrableOn (fun u : ℝ => (Real.log y) ^ 2 * (u ^ 4 * Real.exp (-u)) -
          (2 * Real.log y) * (u ^ 4 * Real.log u * Real.exp (-u))) (Ioi 0) :=
        ((integrableOn_pow_exp_neg 4).const_mul _).sub ((integrableOn_I_gamma 4 (by norm_num)).const_mul _)
      have hre : (fun u : ℝ => u ^ 4 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u)) =
          fun u : ℝ => ((Real.log y) ^ 2 * (u ^ 4 * Real.exp (-u)) -
            (2 * Real.log y) * (u ^ 4 * Real.log u * Real.exp (-u))) + u ^ 4 * (Real.log u) ^ 2 * Real.exp (-u) := by ext u; ring
      rw [hre, integral_add hsub1 (integrableOn_J_gamma 4 (by norm_num)),
        integral_sub ((integrableOn_pow_exp_neg 4).const_mul _) ((integrableOn_I_gamma 4 (by norm_num)).const_mul _),
        integral_const_mul, integral_const_mul, integral_pow_exp_neg_eq 4]
      unfold I_gamma J_gamma; norm_num; ring
    have hcomb : (fun u : ℝ => (2 - u) * u ^ 3 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u)) =
        fun u : ℝ => 2 * (u ^ 3 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u)) -
          u ^ 4 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u) := by ext u; ring
    rw [hcomb, integral_sub (hi3L2.const_mul 2) hi4L2, integral_const_mul, h3_val, h4_val,
      hI4_eq, hJ4_eq, hI3_eq]
    ring
  have h02_hi : (∫ u in Ioc (0 : ℝ) 2, (2 - u) * u ^ 3 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u)) ≤
      (85 / 100) * (Real.log y) ^ 2 + (25 / 100) * Real.log y + 7 / 100 := by
    have hsplit012 : (∫ u in Ioc (0 : ℝ) 2, (2 - u) * u ^ 3 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u)) =
        (∫ u in Ioc (0 : ℝ) 1, (2 - u) * u ^ 3 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u)) +
        (∫ u in Ioc (1 : ℝ) 2, (2 - u) * u ^ 3 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u)) := by
      rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le_one (by norm_num : (1 : ℝ) ≤ 2)]
      exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hi_2u3L2.mono_set Ioc_subset_Ioi_self) (hi_2u3L2.mono_set hsub12)
    have h01_bd : (∫ u in Ioc (0 : ℝ) 1, (2 - u) * u ^ 3 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u)) ≤
        (1 / 2) * (Real.log y) ^ 2 + (1 / 4) * Real.log y + 1 / 16 := by
      have hint_r : IntegrableOn (fun u : ℝ => 2 * (u ^ 3 * (Real.log y - Real.log u) ^ 2)) (Ioc 0 1) := by
        have hb : IntegrableOn (fun u : ℝ => 2 * (2 * (Real.log y) ^ 2 + 2 * u)) (Ioc 0 1) :=
          ((integrableOn_const (by simp)).add ((continuous_id.intervalIntegrable 0 1).1.const_mul 2)).const_mul 2
        refine hb.mono' ?_ ?_
        · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
          intro u hu; have hu0 : u ≠ 0 := hu.1.ne'
          exact (by fun_prop : ContinuousAt (fun x : ℝ => 2 * (x ^ 3 * (Real.log y - Real.log x) ^ 2)) u).continuousWithinAt
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          have hu0 : 0 < u := hu.1
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have hlog := abs_log_le_inv_of_Ioc01 hu0 hu.2
          have hsq : (Real.log y - Real.log u) ^ 2 ≤ 2 * (Real.log y) ^ 2 + 2 / u ^ 2 := by
            have h1 : (Real.log y - Real.log u) ^ 2 ≤ 2 * (Real.log y) ^ 2 + 2 * (Real.log u) ^ 2 := by
              nlinarith [sq_nonneg (Real.log y + Real.log u)]
            have h2 : (Real.log u) ^ 2 ≤ 1 / u ^ 2 := by
              have : (1 / u) ^ 2 = 1 / u ^ 2 := by ring
              nlinarith [sq_abs (Real.log u), abs_nonneg (Real.log u), show (0 : ℝ) ≤ 1 / u by positivity]
            have h3 : 2 * (1 / u ^ 2) = 2 / u ^ 2 := by ring
            linarith
          have hu3 : u ^ 3 ≤ 1 := pow_le_one₀ hu0.le hu.2
          have hu1 : u ^ 3 * (2 / u ^ 2) = 2 * u := by field_simp [hu0.ne']
          nlinarith [mul_le_mul_of_nonneg_left hsq (pow_nonneg hu0.le 3),
            mul_le_mul_of_nonneg_right hu3 (show 0 ≤ 2 * (Real.log y) ^ 2 by positivity)]
      have hle := integral_mono_ae (hi_2u3L2.mono_set Ioc_subset_Ioi_self) hint_r ?_
      · rw [integral_const_mul, integral_u3_log_sq_Ioc01 y] at hle; linarith
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have hu0 : 0 < u := hu.1
        have hexp1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have h2u : 2 - u ≤ 2 := by linarith
        have hnn : 0 ≤ u ^ 3 * (Real.log y - Real.log u) ^ 2 := by positivity
        have h1 : (2 - u) * (u ^ 3 * (Real.log y - Real.log u) ^ 2) ≤ 2 * (u ^ 3 * (Real.log y - Real.log u) ^ 2) :=
          mul_le_mul_of_nonneg_right h2u hnn
        have h2 := mul_le_mul h1 hexp1 (Real.exp_pos _).le (by positivity)
        linarith
    have h12_bd : (∫ u in Ioc (1 : ℝ) 2, (2 - u) * u ^ 3 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u)) ≤
        (35 / 100) * (Real.log y) ^ 2 := by
      have hint_r : IntegrableOn (fun u : ℝ => (Real.log y) ^ 2 * ((2 - u) * u ^ 3 * Real.exp (-u))) (Ioc 1 2) :=
        (hi_2u3.mono_set hsub12).const_mul _
      have hle := integral_mono_ae (hi_2u3L2.mono_set hsub12) hint_r ?_
      · rw [integral_const_mul] at hle
        have hint12 : (∫ u in Ioc (1 : ℝ) 2, (2 - u) * u ^ 3 * Real.exp (-u)) ≤ 35 / 100 := by
          have hadd := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            (hi_2u3.mono_set Ioc_subset_Ioi_self) (hi_2u3.mono_set hsub12)
          rw [Set.Ioc_union_Ioc_eq_Ioc zero_le_one (by norm_num),
            ← intervalIntegral.integral_of_le (by norm_num), integral_2sub_u_mul_u3_exp 2 (by norm_num),
            ← intervalIntegral.integral_of_le zero_le_one, integral_2sub_u_mul_u3_exp 1 zero_le_one] at hadd
          have he1_lo : 1 / (2.7183 : ℝ) ≤ Real.exp (-1) := by
            rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos 1)]; linarith [Real.exp_one_lt_d9]
          have he2_hi : Real.exp (-2) ≤ 1 / (2.71828 : ℝ) ^ 2 := by
            rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos 2) (by norm_num)]
            have he : (2.71828 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
            rw [h2]; nlinarith
          norm_num at hadd he1_lo he2_hi; linarith
        nlinarith [sq_nonneg (Real.log y)]
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have hlu_nn : 0 ≤ Real.log u := Real.log_nonneg hu.1.le
        have hlu_le : Real.log u ≤ Real.log y := Real.log_le_log (by linarith [hu.1]) (by linarith [hu.2])
        have hsq : (Real.log y - Real.log u) ^ 2 ≤ (Real.log y) ^ 2 := by nlinarith
        have hnn : 0 ≤ (2 - u) * u ^ 3 * Real.exp (-u) :=
          mul_nonneg (mul_nonneg (by linarith [hu.2]) (pow_nonneg (by linarith [hu.1]) 3)) (Real.exp_pos _).le
        nlinarith [mul_le_mul_of_nonneg_left hsq hnn]
    linarith
  nlinarith [hLy_lo]

private lemma region_III_partC_integrals {y : ℝ} (hy : 11 ≤ y) :
    ((∫ u in Ioc (0 : ℝ) 2, (2 - u) * u * Real.exp (-u)) +
      (∫ u in Ioc (2 : ℝ) y, (2 - u) * u * Real.exp (-u)) = y ^ 2 * Real.exp (-y)) ∧
    ((∫ u in Ioc (0 : ℝ) 2, (2 - u) * u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) +
      (∫ u in Ioc (2 : ℝ) y, (2 - u) * u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) =
      (-2 * Real.log y + (I_gamma 2 + 2)) -
        ∫ u in Ioi y, (2 - u) * u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) ∧
    ((∫ u in Ioi y, (2 - u) * u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) ≤ 4 / 1000) ∧
    ((∫ u in Ioc (0 : ℝ) 2, (2 - u) * u ^ 3 * Real.exp (-u)) ≤ 46 / 100) ∧
    (0 ≤ ∫ u in Ioc (0 : ℝ) 2, (2 - u) * u ^ 3 * Real.exp (-u)) ∧
    ((∫ u in Ioc (2 : ℝ) y, (2 - u) * u ^ 3 * Real.exp (-u)) ≤ -(115 / 10)) := by
  have hy0 : 0 < y := by linarith
  obtain ⟨_, _, _, hy2_e11, hy3_e11⟩ := exp_decay_bounds hy
  have hI3_eq : I_gamma 3 = 3 * I_gamma 2 + 2 := by
    have := I_gamma_recurrence 3 (by norm_num); norm_num at this; exact this
  have hsub2y : Ioc (2 : ℝ) y ⊆ Ioi (0 : ℝ) := fun u hu => Set.mem_Ioi.mpr (by linarith [hu.1])
  have hi_2u : IntegrableOn (fun u : ℝ => (2 - u) * u * Real.exp (-u)) (Ioi 0) :=
    IntegrableOn.congr_fun (((integrableOn_pow_exp_neg 1).const_mul 2).sub (integrableOn_pow_exp_neg 2))
      (fun u _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hi_2u3 : IntegrableOn (fun u : ℝ => (2 - u) * u ^ 3 * Real.exp (-u)) (Ioi 0) :=
    IntegrableOn.congr_fun (((integrableOn_pow_exp_neg 3).const_mul 2).sub (integrableOn_pow_exp_neg 4))
      (fun u _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hi_2u2L : IntegrableOn (fun u : ℝ => (2 - u) * u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) (Ioi 0) := by
    have h1 := ((integrableOn_pow_exp_neg 2).const_mul (2 * Real.log y)).sub ((integrableOn_I_gamma 2 (by norm_num)).const_mul 2)
    have h2 := ((integrableOn_pow_exp_neg 3).const_mul (Real.log y)).sub (integrableOn_I_gamma 3 (by norm_num))
    exact IntegrableOn.congr_fun (h1.sub h2) (fun u _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have h2u3_02_le : (∫ u in Ioc (0 : ℝ) 2, (2 - u) * u ^ 3 * Real.exp (-u)) ≤ 46 / 100 := by
    rw [← intervalIntegral.integral_of_le (by norm_num), integral_2sub_u_mul_u3_exp 2 (by norm_num)]
    have he2 : Real.exp (-2) ≤ 1 / (2.71828 : ℝ) ^ 2 := by
      rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos 2) (by norm_num)]
      have he : (2.71828 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2]; nlinarith
    norm_num at he2 ⊢; linarith
  have h2u3_02_nn : 0 ≤ ∫ u in Ioc (0 : ℝ) 2, (2 - u) * u ^ 3 * Real.exp (-u) :=
    setIntegral_nonneg measurableSet_Ioc fun u hu => mul_nonneg (mul_nonneg (by linarith [hu.2]) (pow_nonneg hu.1.le 3)) (Real.exp_pos _).le
  refine ⟨?_, ?_, ?_, h2u3_02_le, h2u3_02_nn, ?_⟩
  · rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hi_2u.mono_set Ioc_subset_Ioi_self) (hi_2u.mono_set hsub2y),
      Set.Ioc_union_Ioc_eq_Ioc (by norm_num) (by linarith), ← intervalIntegral.integral_of_le hy0.le]
    exact integral_2sub_u_mul_u_exp y hy0.le
  · rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hi_2u2L.mono_set Ioc_subset_Ioi_self) (hi_2u2L.mono_set hsub2y),
      Set.Ioc_union_Ioc_eq_Ioc (by norm_num) (by linarith)]
    have hadd := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hi_2u2L.mono_set Ioc_subset_Ioi_self) (hi_2u2L.mono_set (Ioi_subset_Ioi hy0.le))
    rw [Set.Ioc_union_Ioi_eq_Ioi hy0.le] at hadd
    have htot : (∫ u in Ioi (0 : ℝ), (2 - u) * u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) =
        -2 * Real.log y + (I_gamma 2 + 2) := by
      have ha : IntegrableOn (fun u : ℝ => (2 * Real.log y) * (u ^ 2 * Real.exp (-u)) - 2 * (u ^ 2 * Real.log u * Real.exp (-u))) (Ioi 0) :=
        ((integrableOn_pow_exp_neg 2).const_mul (2 * Real.log y)).sub ((integrableOn_I_gamma 2 (by norm_num)).const_mul 2)
      have hb : IntegrableOn (fun u : ℝ => Real.log y * (u ^ 3 * Real.exp (-u)) - u ^ 3 * Real.log u * Real.exp (-u)) (Ioi 0) :=
        ((integrableOn_pow_exp_neg 3).const_mul (Real.log y)).sub (integrableOn_I_gamma 3 (by norm_num))
      have hre : (fun u : ℝ => (2 - u) * u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) =
          fun u : ℝ => ((2 * Real.log y) * (u ^ 2 * Real.exp (-u)) - 2 * (u ^ 2 * Real.log u * Real.exp (-u))) -
            (Real.log y * (u ^ 3 * Real.exp (-u)) - u ^ 3 * Real.log u * Real.exp (-u)) := by ext u; ring
      rw [hre, integral_sub ha hb,
        integral_sub ((integrableOn_pow_exp_neg 2).const_mul _) ((integrableOn_I_gamma 2 (by norm_num)).const_mul _),
        integral_sub ((integrableOn_pow_exp_neg 3).const_mul _) (integrableOn_I_gamma 3 (by norm_num)),
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_pow_exp_neg_eq 2, integral_pow_exp_neg_eq 3]
      change (2 * Real.log y * (2 : ℕ).factorial - 2 * I_gamma 2) - (Real.log y * (3 : ℕ).factorial - I_gamma 3) = _
      norm_num; linarith [hI3_eq]
    linarith
  · have hint_r : IntegrableOn (fun u : ℝ => (1 / y) * (u ^ 4 * Real.exp (-u)) - u ^ 3 * Real.exp (-u)) (Ioi y) :=
      (((integrableOn_pow_exp_neg 4).mono_set (Ioi_subset_Ioi hy0.le)).const_mul (1 / y)).sub
        ((integrableOn_pow_exp_neg 3).mono_set (Ioi_subset_Ioi hy0.le))
    have hle : (∫ u in Ioi y, (2 - u) * u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) ≤
        ∫ u in Ioi y, ((1 / y) * (u ^ 4 * Real.exp (-u)) - u ^ 3 * Real.exp (-u)) := by
      refine integral_mono_ae (hi_2u2L.mono_set (Ioi_subset_Ioi hy0.le)) hint_r ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : y < u)
      have hu0 : 0 < u := by linarith
      have hlu : Real.log u - Real.log y ≤ u / y - 1 := by
        rw [← Real.log_div hu0.ne' hy0.ne']; exact Real.log_le_sub_one_of_pos (div_pos hu0 hy0)
      have hlu_nn : 0 ≤ Real.log u - Real.log y := sub_nonneg.mpr (Real.log_le_log hy0 hu.le)
      have h1 : (2 - u) * u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u) =
          (u - 2) * u ^ 2 * (Real.log u - Real.log y) * Real.exp (-u) := by ring
      rw [h1]
      have h2 : (u - 2) * u ^ 2 * (Real.log u - Real.log y) ≤ u ^ 3 * (u / y - 1) :=
        mul_le_mul (by nlinarith) hlu hlu_nn (pow_nonneg hu0.le 3)
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-u)).le
      have h4 : u ^ 3 * (u / y - 1) * Real.exp (-u) = (1 / y) * (u ^ 4 * Real.exp (-u)) - u ^ 3 * Real.exp (-u) := by ring
      linarith
    rw [integral_sub (((integrableOn_pow_exp_neg 4).mono_set (Ioi_subset_Ioi hy0.le)).const_mul _)
        ((integrableOn_pow_exp_neg 3).mono_set (Ioi_subset_Ioi hy0.le)),
      integral_const_mul, integral_pow4_exp_Ioi y hy0.le, integral_pow3_exp_Ioi y hy0.le] at hle
    have hsimp : (1 / y) * ((y ^ 4 + 4 * y ^ 3 + 12 * y ^ 2 + 24 * y + 24) * Real.exp (-y)) -
        (y ^ 3 + 3 * y ^ 2 + 6 * y + 6) * Real.exp (-y) =
        (1 + 6 / y + 18 / y ^ 2 + 24 / y ^ 3) * (y ^ 2 * Real.exp (-y)) := by field_simp [hy0.ne']; ring
    rw [hsimp] at hle
    have h1 : 6 / y ≤ 6 / 11 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy
    have h2 : 18 / y ^ 2 ≤ 18 / 121 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
    have h3 : 24 / y ^ 3 ≤ 24 / 1331 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
    nlinarith [mul_le_mul (show 1 + 6 / y + 18 / y ^ 2 + 24 / y ^ 3 ≤ 18 / 10 by linarith) hy2_e11 (by positivity) (by norm_num)]
  · have hadd := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hi_2u3.mono_set Ioc_subset_Ioi_self) (hi_2u3.mono_set hsub2y)
    rw [Set.Ioc_union_Ioc_eq_Ioc (by norm_num) (by linarith),
      ← intervalIntegral.integral_of_le hy0.le, integral_2sub_u_mul_u3_exp y hy0.le] at hadd
    have hy4_e11 : y ^ 4 * Real.exp (-y) ≤ 25 / 100 := by
      have h1 := pow_mul_exp_neg_antitone 4 (c := 1) (a := 11) zero_lt_one (by norm_num)
        (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
      simp only [neg_mul, one_mul] at h1; linarith [exp_neg_11_le]
    have h3 : (12 * y + 12) * Real.exp (-y) ≤ 2 * y ^ 2 * Real.exp (-y) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
    linarith

private lemma region_III_partC_Vlow {β y : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hy : 11 ≤ y) :
    ((1 / y) * (∫ u in Ioc (0 : ℝ) 2, (2 - u) * u * Real.exp (-u)) -
        (1 / (6 * y ^ 3)) * (∫ u in Ioc (0 : ℝ) 2, (2 - u) * u ^ 3 * Real.exp (-u)) +
        β ^ 2 * ((2 / (Real.pi * y ^ 2)) * (∫ u in Ioc (0 : ℝ) 2, (2 - u) * u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) -
          (2 / (3 * y ^ 3)) * (∫ u in Ioc (0 : ℝ) 2, (2 - u) * u ^ 3 * Real.exp (-u))) ≤
      ∫ u in Ioc (0 : ℝ) 2, (2 - u) * Real.exp (-u) * Vfun β (u / y)) ∧
    ((1 / y) * (∫ u in Ioc (2 : ℝ) y, (2 - u) * u * Real.exp (-u)) -
        (1 / (7 * y ^ 3)) * (∫ u in Ioc (2 : ℝ) y, (2 - u) * u ^ 3 * Real.exp (-u)) +
        β ^ 2 * ((2 / (Real.pi * y ^ 2)) * (∫ u in Ioc (2 : ℝ) y, (2 - u) * u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) -
          (11 / (28 * y ^ 3)) * (∫ u in Ioc (2 : ℝ) y, (2 - u) * u ^ 3 * Real.exp (-u)) +
          (224 / (100 * Real.pi ^ 2 * y ^ 3)) * (∫ u in Ioc (2 : ℝ) y, (2 - u) * u ^ 3 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u))) ≤
      ∫ u in Ioc (2 : ℝ) y, (2 - u) * Real.exp (-u) * Vfun β (u / y)) ∧
    ((∫ u in Ioc (0 : ℝ) y, (2 - u) * Real.exp (-u) * Vfun β (u / y)) =
      (∫ u in Ioc (0 : ℝ) 2, (2 - u) * Real.exp (-u) * Vfun β (u / y)) +
      (∫ u in Ioc (2 : ℝ) y, (2 - u) * Real.exp (-u) * Vfun β (u / y))) := by
  have hy0 : 0 < y := by linarith
  have hsub2y : Ioc (2 : ℝ) y ⊆ Ioi (0 : ℝ) := fun u hu => Set.mem_Ioi.mpr (by linarith [hu.1])
  have hV_sub_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ y →
      IntegrableOn (fun u : ℝ => (2 - u) * Real.exp (-u) * Vfun β (u / y)) (Ioc a b) := by
    intro a b ha hab hb
    have hC : IntegrableOn (fun _ : ℝ => (y + 2) * 5) (Ioc a b) := integrableOn_const (by simp)
    refine hC.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      intro u hu
      have hu0 : u / y ≠ 0 := div_ne_zero (by linarith [hu.1]) hy0.ne'
      exact (((continuousAt_const.sub continuousAt_id).mul (Real.continuous_exp.continuousAt.comp continuousAt_id.neg)).mul
        ((continuousAt_Vfun hu0).comp (f := fun x : ℝ => x / y) (continuousAt_id.div_const y))).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu0 : 0 < u := lt_of_le_of_lt ha hu.1
      have hr0 : 0 < u / y := div_pos hu0 hy0
      have hr1 : u / y ≤ 1 := (div_le_one hy0).mpr (hu.2.trans hb)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (Vfun_nonneg hβ0 hβ1 hr0 (by linarith))]
      have hexp1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h2u : |2 - u| ≤ y + 2 := by rw [abs_le]; constructor <;> linarith [hu.2, hb]
      exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) hexp1).trans h2u)
        (Vfun_le_five hβ0 hβ1 hr0 (by linarith)) (Vfun_nonneg hβ0 hβ1 hr0 (by linarith)) (by positivity)
  have hi_2u : IntegrableOn (fun u : ℝ => (2 - u) * u * Real.exp (-u)) (Ioi 0) :=
    IntegrableOn.congr_fun (((integrableOn_pow_exp_neg 1).const_mul 2).sub (integrableOn_pow_exp_neg 2))
      (fun u _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hi_2u3 : IntegrableOn (fun u : ℝ => (2 - u) * u ^ 3 * Real.exp (-u)) (Ioi 0) :=
    IntegrableOn.congr_fun (((integrableOn_pow_exp_neg 3).const_mul 2).sub (integrableOn_pow_exp_neg 4))
      (fun u _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hi_2u2L : IntegrableOn (fun u : ℝ => (2 - u) * u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) (Ioi 0) := by
    have h1 := ((integrableOn_pow_exp_neg 2).const_mul (2 * Real.log y)).sub ((integrableOn_I_gamma 2 (by norm_num)).const_mul 2)
    have h2 := ((integrableOn_pow_exp_neg 3).const_mul (Real.log y)).sub (integrableOn_I_gamma 3 (by norm_num))
    exact IntegrableOn.congr_fun (h1.sub h2) (fun u _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hi_2u3L2 : IntegrableOn (fun u : ℝ => (2 - u) * u ^ 3 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u)) (Ioi 0) := by
    have h3 := (((integrableOn_pow_exp_neg 3).const_mul ((Real.log y) ^ 2)).sub
      ((integrableOn_I_gamma 3 (by norm_num)).const_mul (2 * Real.log y))).add (integrableOn_J_gamma 3 (by norm_num))
    have h4 := (((integrableOn_pow_exp_neg 4).const_mul ((Real.log y) ^ 2)).sub
      ((integrableOn_I_gamma 4 (by norm_num)).const_mul (2 * Real.log y))).add (integrableOn_J_gamma 4 (by norm_num))
    exact IntegrableOn.congr_fun ((h3.const_mul 2).sub h4) (fun u _ => by dsimp only [Pi.add_apply, Pi.sub_apply]; ring) measurableSet_Ioi
  have hsub02 : Ioc (0 : ℝ) 2 ⊆ Ioi (0 : ℝ) := Ioc_subset_Ioi_self
  refine ⟨?_, ?_, ?_⟩
  · have h1 := (hi_2u.mono_set hsub02).const_mul (1 / y)
    have h2 := (hi_2u3.mono_set hsub02).const_mul (1 / (6 * y ^ 3))
    have h3 := (hi_2u2L.mono_set hsub02).const_mul (2 / (Real.pi * y ^ 2))
    have h4 := (hi_2u3.mono_set hsub02).const_mul (2 / (3 * y ^ 3))
    have h12 : IntegrableOn (fun u : ℝ => (1 / y) * ((2 - u) * u * Real.exp (-u)) -
        (1 / (6 * y ^ 3)) * ((2 - u) * u ^ 3 * Real.exp (-u))) (Ioc 0 2) := h1.sub h2
    have h34 : IntegrableOn (fun u : ℝ => (2 / (Real.pi * y ^ 2)) * ((2 - u) * u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) -
        (2 / (3 * y ^ 3)) * ((2 - u) * u ^ 3 * Real.exp (-u))) (Ioc 0 2) := h3.sub h4
    have hle := integral_mono_ae (h12.add (h34.const_mul (β ^ 2)))
      (hV_sub_int 0 2 le_rfl (by norm_num) (by linarith)) ?_
    · dsimp only [Pi.add_apply] at hle
      rw [integral_add h12 (h34.const_mul _), integral_sub h1 h2,
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_sub h3 h4, integral_const_mul, integral_const_mul] at hle
      exact hle
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hr0 : 0 < u / y := div_pos hu.1 hy0
      have hr1 : u / y ≤ 1 := (div_le_one hy0).mpr (by linarith [hu.2])
      have hV := Vfun_lower_Ioc_01 hβ0 hβ1 hr0 hr1
      rw [show Real.log (1 / (u / y)) = Real.log y - Real.log u by rw [one_div_div, Real.log_div hy0.ne' hu.1.ne']] at hV
      have hmul := mul_le_mul_of_nonneg_left hV (mul_nonneg (sub_nonneg.mpr hu.2) (Real.exp_pos (-u)).le)
      dsimp only [Pi.add_apply, Pi.sub_apply]
      have heq : (1 / y) * ((2 - u) * u * Real.exp (-u)) - (1 / (6 * y ^ 3)) * ((2 - u) * u ^ 3 * Real.exp (-u)) +
          β ^ 2 * ((2 / (Real.pi * y ^ 2)) * ((2 - u) * u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) -
            (2 / (3 * y ^ 3)) * ((2 - u) * u ^ 3 * Real.exp (-u))) =
          (2 - u) * Real.exp (-u) * (u / y - (u / y) ^ 3 / 6 +
            β ^ 2 * ((2 / Real.pi) * (u / y) ^ 2 * (Real.log y - Real.log u) - (2 / 3) * (u / y) ^ 3)) := by
        field_simp [hy0.ne', Real.pi_ne_zero]
      linarith
  · have h1 := (hi_2u.mono_set hsub2y).const_mul (1 / y)
    have h2 := (hi_2u3.mono_set hsub2y).const_mul (1 / (7 * y ^ 3))
    have h3 := (hi_2u2L.mono_set hsub2y).const_mul (2 / (Real.pi * y ^ 2))
    have h4 := (hi_2u3.mono_set hsub2y).const_mul (11 / (28 * y ^ 3))
    have h5 := (hi_2u3L2.mono_set hsub2y).const_mul (224 / (100 * Real.pi ^ 2 * y ^ 3))
    have h12 : IntegrableOn (fun u : ℝ => (1 / y) * ((2 - u) * u * Real.exp (-u)) -
        (1 / (7 * y ^ 3)) * ((2 - u) * u ^ 3 * Real.exp (-u))) (Ioc 2 y) := h1.sub h2
    have h34 : IntegrableOn (fun u : ℝ => (2 / (Real.pi * y ^ 2)) * ((2 - u) * u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) -
        (11 / (28 * y ^ 3)) * ((2 - u) * u ^ 3 * Real.exp (-u))) (Ioc 2 y) := h3.sub h4
    have h345 : IntegrableOn (fun u : ℝ => ((2 / (Real.pi * y ^ 2)) * ((2 - u) * u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) -
        (11 / (28 * y ^ 3)) * ((2 - u) * u ^ 3 * Real.exp (-u))) +
        (224 / (100 * Real.pi ^ 2 * y ^ 3)) * ((2 - u) * u ^ 3 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u))) (Ioc 2 y) := h34.add h5
    have hle := integral_mono_ae (h12.add (h345.const_mul (β ^ 2)))
      (hV_sub_int 2 y (by norm_num) (by linarith) le_rfl) ?_
    · dsimp only [Pi.add_apply] at hle
      rw [integral_add h12 (h345.const_mul _), integral_sub h1 h2,
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_add h34 h5, integral_sub h3 h4,
        integral_const_mul, integral_const_mul, integral_const_mul] at hle
      exact hle
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu0 : 0 < u := by linarith [hu.1]
      have hr0 : 0 < u / y := div_pos hu0 hy0
      have hr1 : u / y ≤ 1 := (div_le_one hy0).mpr hu.2
      have hV := Vfun_upper_Ioc_01 hβ0 hβ1 hr0 hr1
      rw [show Real.log (1 / (u / y)) = Real.log y - Real.log u by rw [one_div_div, Real.log_div hy0.ne' hu0.ne']] at hV
      have hneg : (2 - u) * Real.exp (-u) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith [hu.1]) (Real.exp_pos _).le
      have hmul := mul_le_mul_of_nonpos_left hV hneg
      dsimp only [Pi.add_apply, Pi.sub_apply]
      have heq : (1 / y) * ((2 - u) * u * Real.exp (-u)) - (1 / (7 * y ^ 3)) * ((2 - u) * u ^ 3 * Real.exp (-u)) +
          β ^ 2 * ((2 / (Real.pi * y ^ 2)) * ((2 - u) * u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) -
            (11 / (28 * y ^ 3)) * ((2 - u) * u ^ 3 * Real.exp (-u)) +
            (224 / (100 * Real.pi ^ 2 * y ^ 3)) * ((2 - u) * u ^ 3 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u))) =
          (2 - u) * Real.exp (-u) * (u / y - (u / y) ^ 3 / 7 +
            β ^ 2 * ((2 / Real.pi) * (u / y) ^ 2 * (Real.log y - Real.log u) - (11 / 28) * (u / y) ^ 3 +
              (224 / (100 * Real.pi ^ 2)) * (u / y) ^ 3 * (Real.log y - Real.log u) ^ 2)) := by
        field_simp [hy0.ne', Real.pi_ne_zero]
      linarith
  · rw [← Set.Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 2) (by linarith)]
    exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hV_sub_int 0 2 le_rfl (by norm_num) (by linarith)) (hV_sub_int 2 y (by norm_num) (by linarith) le_rfl)

set_option maxHeartbeats 400000 in
theorem region_III_partC {β y : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hy : 11 ≤ y)
    (Fval F'val : ℝ)
    (hF_shift : |Fval - ∫ r in (0 : ℝ)..(3 / 2), Real.exp (-y * r) * Vfun β r| ≤
      CF (3 / 2) * Real.exp (-y * (3 / 2)))
    (hF'_shift : |F'val - ∫ r in (0 : ℝ)..(3 / 2), (-r) * (Real.exp (-y * r) * Vfun β r)| ≤
      CFp (3 / 2) * Real.exp (-y * (3 / 2)))
    (hI2_lo : 9 / 5 ≤ I_gamma 2) (hI2_hi : I_gamma 2 ≤ 19 / 10) (hJ3_hi : J_gamma 3 ≤ 61 / 5) :
    -(2 * c0 * Real.log (y / 5)) ≤ y ^ 3 * (2 * Fval + y * F'val) := by
  have hy0 : 0 < y := by linarith
  have hpi_lo : (3.14159 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < (3.14160 : ℝ) := by linarith [Real.pi_lt_d6]
  have hLy_lo : (239 / 100 : ℝ) ≤ Real.log y := log_11_ge.trans (Real.log_le_log (by norm_num) hy)
  have hL5_hi := log_5_le
  obtain ⟨_, hy3_e165, hy4_e165, hy2_e11, hy3_e11⟩ := exp_decay_bounds hy
  have hV_int_r : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 3 / 2 →
      IntegrableOn (fun r : ℝ => (-r) * (Real.exp (-y * r) * Vfun β r)) (Ioc a b) := by
    intro a b ha hab hb
    refine ((integrableOn_exp_Vfun hβ0 hβ1 hy0 ha hab hb).const_mul (3 / 2)).mono' ?_ ?_
    · exact (continuous_id.neg.aestronglyMeasurable).mul
        (integrableOn_exp_Vfun hβ0 hβ1 hy0 ha hab hb).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr0 : 0 < r := lt_of_le_of_lt ha hr.1
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hr0,
        abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Vfun_nonneg hβ0 hβ1 hr0 (hr.2.trans hb)))]
      exact mul_le_mul_of_nonneg_right (hr.2.trans hb)
        (mul_nonneg (Real.exp_pos _).le (Vfun_nonneg hβ0 hβ1 hr0 (hr.2.trans hb)))
  have hPhi_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 3 / 2 →
      IntegrableOn (fun r : ℝ => (2 - y * r) * Real.exp (-y * r) * Vfun β r) (Ioc a b) := by
    intro a b ha hab hb
    exact IntegrableOn.congr_fun
      (((integrableOn_exp_Vfun hβ0 hβ1 hy0 ha hab hb).const_mul 2).add
        ((hV_int_r a b ha hab hb).const_mul y))
      (fun r _ => by dsimp only [Pi.add_apply]; ring) measurableSet_Ioc
  have hsplit_Phi : (∫ r in (0 : ℝ)..(3 / 2), (2 - y * r) * Real.exp (-y * r) * Vfun β r) =
      2 * (∫ r in (0 : ℝ)..(3 / 2), Real.exp (-y * r) * Vfun β r) +
      y * (∫ r in (0 : ℝ)..(3 / 2), (-r) * (Real.exp (-y * r) * Vfun β r)) := by
    rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num), ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrableOn_exp_Vfun hβ0 hβ1 hy0 le_rfl (by norm_num) le_rfl).const_mul 2)
        ((hV_int_r 0 (3 / 2) le_rfl (by norm_num) le_rfl).const_mul y)]
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ => by ring
  have hshift_Phi : y ^ 3 * (∫ r in (0 : ℝ)..(3 / 2), (2 - y * r) * Real.exp (-y * r) * Vfun β r) -
      (2 * CF (3 / 2) * (y ^ 3 * Real.exp (-y * (3 / 2))) +
       CFp (3 / 2) * (y ^ 4 * Real.exp (-y * (3 / 2)))) ≤ y ^ 3 * (2 * Fval + y * F'val) := by
    have hF_lo := (abs_le.mp hF_shift).1
    have hFp_lo := (abs_le.mp hF'_shift).1
    rw [hsplit_Phi]
    nlinarith [pow_pos hy0 3, pow_pos hy0 4]
  have hhoriz_le : 2 * CF (3 / 2) * (y ^ 3 * Real.exp (-y * (3 / 2))) +
      CFp (3 / 2) * (y ^ 4 * Real.exp (-y * (3 / 2))) ≤ 20 / 1000 := by
    have hden : 0 < 1 - 1 / Real.pi := by rw [sub_pos, div_lt_one Real.pi_pos]; linarith
    have hCF_nn : 0 ≤ CF (3 / 2) := by unfold CF; positivity
    have hCFp_nn : 0 ≤ CFp (3 / 2) := by unfold CFp; positivity
    have h1 := mul_le_mul CF_three_halves_le hy3_e165 (by positivity) (by norm_num)
    have h2 := mul_le_mul CFp_three_halves_le hy4_e165 (by positivity) (by norm_num)
    linarith
  have hsplit_01_132 : (∫ r in (0 : ℝ)..(3 / 2), (2 - y * r) * Real.exp (-y * r) * Vfun β r) =
      (∫ r in Ioc (0 : ℝ) 1, (2 - y * r) * Real.exp (-y * r) * Vfun β r) +
      (∫ r in Ioc (1 : ℝ) (3 / 2), (2 - y * r) * Real.exp (-y * r) * Vfun β r) := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      ← Set.Ioc_union_Ioc_eq_Ioc zero_le_one (by norm_num : (1 : ℝ) ≤ 3 / 2)]
    exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hPhi_int 0 1 le_rfl zero_le_one (by norm_num)) (hPhi_int 1 (3 / 2) zero_le_one (by norm_num) le_rfl)
  have htail_132 : -(38 / 1000 : ℝ) ≤ y ^ 3 * (∫ r in Ioc (1 : ℝ) (3 / 2), (2 - y * r) * Real.exp (-y * r) * Vfun β r) := by
    have hle : (∫ r in Ioc (1 : ℝ) (3 / 2), (-(3 / 2 : ℝ)) * (y * r * Real.exp (-y * r))) ≤
        ∫ r in Ioc (1 : ℝ) (3 / 2), (2 - y * r) * Real.exp (-y * r) * Vfun β r := by
      refine integral_mono_ae ((by fun_prop : Continuous fun r : ℝ => -(3 / 2 : ℝ) * (y * r * Real.exp (-y * r))).intervalIntegrable 1 (3 / 2)).1
        (hPhi_int 1 (3 / 2) zero_le_one (by norm_num) le_rfl) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hV := Vfun_le_on_Icc_1_32 hβ0 hβ1 hr.1.le hr.2
      have hVnn := Vfun_nonneg hβ0 hβ1 (by linarith [hr.1]) hr.2
      have h1 : -(3 / 2) * (y * r) ≤ (2 - y * r) * Vfun β r := by
        have : -(y * r) ≤ 2 - y * r := by linarith
        have hyr : 0 ≤ y * r := by nlinarith [hr.1]
        nlinarith [mul_le_mul_of_nonneg_left hV hyr]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-y * r)).le
      linarith
    have heval : (∫ r in Ioc (1 : ℝ) (3 / 2), y * r * Real.exp (-y * r)) ≤ (1 / y) * ((y + 1) * Real.exp (-y)) := by
      rw [← intervalIntegral.integral_of_le (by norm_num)]
      have hd : ∀ r ∈ uIcc (1 : ℝ) (3 / 2),
          HasDerivAt (fun x : ℝ => -((y * x + 1) / y) * Real.exp (-y * x)) (y * r * Real.exp (-y * r)) r := by
        intro r _
        have h1 : HasDerivAt (fun x : ℝ => -((y * x + 1) / y)) (-1) r :=
          ((((hasDerivAt_id r).const_mul y).add_const 1).div_const y).neg.congr_deriv (by field_simp [hy0.ne'])
        have h2 : HasDerivAt (fun x => Real.exp (-y * x)) (Real.exp (-y * r) * (-y)) r := by
          simpa using ((hasDerivAt_id r).const_mul (-y)).exp
        exact (h1.mul h2).congr_deriv (by field_simp [hy0.ne']; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun x : ℝ => y * x * Real.exp (-y * x)).intervalIntegrable 1 (3 / 2))]
      have hnn : 0 ≤ ((y * (3 / 2) + 1) / y) * Real.exp (-y * (3 / 2)) := by positivity
      have heq : (y * 1 + 1) / y * Real.exp (-y * 1) = (1 / y) * ((y + 1) * Real.exp (-y)) := by
        rw [mul_one, mul_one]; field_simp [hy0.ne']
      linarith
    rw [integral_const_mul] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (pow_nonneg hy0.le 3)
    have hsimp : y ^ 3 * (-(3 / 2 : ℝ) * ((1 / y) * ((y + 1) * Real.exp (-y)))) =
        -(3 / 2) * (y ^ 3 * Real.exp (-y) + y ^ 2 * Real.exp (-y)) := by field_simp [hy0.ne']
    have hmul2 : y ^ 3 * (-(3 / 2 : ℝ) * ((1 / y) * ((y + 1) * Real.exp (-y)))) ≤
        y ^ 3 * (-(3 / 2 : ℝ) * ∫ r in Ioc (1 : ℝ) (3 / 2), y * r * Real.exp (-y * r)) := by
      nlinarith [pow_pos hy0 3]
    linarith
  have h01_sub : y ^ 3 * (∫ r in Ioc (0 : ℝ) 1, (2 - y * r) * Real.exp (-y * r) * Vfun β r) =
      y ^ 2 * (∫ u in Ioc (0 : ℝ) y, (2 - u) * Real.exp (-u) * Vfun β (u / y)) := by
    rw [sub_Ioc01 hy0 (fun r => (2 - y * r) * Real.exp (-y * r) * Vfun β r)]
    have hcongr : (∫ u in Ioc (0 : ℝ) y, (2 - y * (u / y)) * Real.exp (-y * (u / y)) * Vfun β (u / y)) =
        ∫ u in Ioc (0 : ℝ) y, (2 - u) * Real.exp (-u) * Vfun β (u / y) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
      rw [show y * (u / y) = u by field_simp [hy0.ne'], show -y * (u / y) = -u by field_simp [hy0.ne']]
    rw [hcongr]; field_simp [hy0.ne']
  obtain ⟨hlow_02, hlow_2y, hsplit_2⟩ := region_III_partC_Vlow hβ0 hβ1 hy
  obtain ⟨hjoin_2u, hjoin_2u2L, htail_2u2L, h2u3_02_le, h2u3_02_nn, h2u3_2y_le⟩ := region_III_partC_integrals hy
  have h2u3L2_2y_ge := integral_2u3L2_2y_ge hy hI2_lo hI2_hi hJ3_hi
  have hpart0 : 0 ≤ y ^ 2 * ((1 / y) * ((∫ u in Ioc (0 : ℝ) 2, (2 - u) * u * Real.exp (-u)) +
        (∫ u in Ioc (2 : ℝ) y, (2 - u) * u * Real.exp (-u))) -
      (1 / (6 * y ^ 3)) * (∫ u in Ioc (0 : ℝ) 2, (2 - u) * u ^ 3 * Real.exp (-u)) -
      (1 / (7 * y ^ 3)) * (∫ u in Ioc (2 : ℝ) y, (2 - u) * u ^ 3 * Real.exp (-u))) := by
    rw [hjoin_2u]
    have heq : ∀ A B : ℝ, y ^ 2 * ((1 / y) * (y ^ 2 * Real.exp (-y)) -
        (1 / (6 * y ^ 3)) * A - (1 / (7 * y ^ 3)) * B) =
        y ^ 3 * Real.exp (-y) + (1 / y) * (-(1 / 6) * A - (1 / 7) * B) := by
      intro A B; field_simp [hy0.ne']; ring
    rw [heq]
    nlinarith [show 0 ≤ y ^ 3 * Real.exp (-y) by positivity,
      mul_nonneg (show 0 ≤ 1 / y by positivity) (show 0 ≤ -(1 / 6) * (∫ u in Ioc (0 : ℝ) 2, (2 - u) * u ^ 3 * Real.exp (-u)) -
        (1 / 7) * (∫ u in Ioc (2 : ℝ) y, (2 - u) * u ^ 3 * Real.exp (-u)) by linarith [h2u3_02_le, h2u3_2y_le])]
  set Bcoeff : ℝ := y ^ 2 * ((2 / (Real.pi * y ^ 2)) *
        ((∫ u in Ioc (0 : ℝ) 2, (2 - u) * u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) +
         (∫ u in Ioc (2 : ℝ) y, (2 - u) * u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u))) -
      (2 / (3 * y ^ 3)) * (∫ u in Ioc (0 : ℝ) 2, (2 - u) * u ^ 3 * Real.exp (-u)) -
      (11 / (28 * y ^ 3)) * (∫ u in Ioc (2 : ℝ) y, (2 - u) * u ^ 3 * Real.exp (-u)) +
      (224 / (100 * Real.pi ^ 2 * y ^ 3)) * (∫ u in Ioc (2 : ℝ) y, (2 - u) * u ^ 3 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u)))
  have hB_ge : -(2 * c0 * Real.log (y / 5)) + 65 / 1000 ≤ Bcoeff := by
    have hB_eq : Bcoeff = (2 / Real.pi) * ((-2 * Real.log y + (I_gamma 2 + 2)) -
          ∫ u in Ioi y, (2 - u) * u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) +
        (1 / y) * (-(2 / 3) * (∫ u in Ioc (0 : ℝ) 2, (2 - u) * u ^ 3 * Real.exp (-u)) -
          (11 / 28) * (∫ u in Ioc (2 : ℝ) y, (2 - u) * u ^ 3 * Real.exp (-u)) +
          (224 / (100 * Real.pi ^ 2)) * (∫ u in Ioc (2 : ℝ) y, (2 - u) * u ^ 3 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u))) := by
      dsimp only [Bcoeff]; rw [hjoin_2u2L]
      have halg : ∀ X A B C : ℝ, y ^ 2 * ((2 / (Real.pi * y ^ 2)) * X - (2 / (3 * y ^ 3)) * A -
          (11 / (28 * y ^ 3)) * B + (224 / (100 * Real.pi ^ 2 * y ^ 3)) * C) =
          (2 / Real.pi) * X + (1 / y) * (-(2 / 3) * A - (11 / 28) * B + (224 / (100 * Real.pi ^ 2)) * C) := by
        intro X A B C; field_simp [hy0.ne', Real.pi_ne_zero]; ring
      exact halg _ _ _ _
    rw [hB_eq]
    have hpi2 : 224 / (100 * Real.pi ^ 2) ≤ 23 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hpi_lo]
    have hbonus : 18 * (224 / (100 * Real.pi ^ 2)) ≤
        -(2 / 3) * (∫ u in Ioc (0 : ℝ) 2, (2 - u) * u ^ 3 * Real.exp (-u)) -
        (11 / 28) * (∫ u in Ioc (2 : ℝ) y, (2 - u) * u ^ 3 * Real.exp (-u)) := by
      linarith only [hpi2, h2u3_02_le, h2u3_2y_le]
    have hquad := quad_exp_bound hLy_lo
    rw [Real.exp_log hy0] at hquad
    have hterm_y : -(23 / 100) * (125 / 100) ≤
        (1 / y) * (-(2 / 3) * (∫ u in Ioc (0 : ℝ) 2, (2 - u) * u ^ 3 * Real.exp (-u)) -
          (11 / 28) * (∫ u in Ioc (2 : ℝ) y, (2 - u) * u ^ 3 * Real.exp (-u)) +
          (224 / (100 * Real.pi ^ 2)) * (∫ u in Ioc (2 : ℝ) y, (2 - u) * u ^ 3 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u))) := by
      have h1 : -(224 / (100 * Real.pi ^ 2)) * ((1285 / 100) * (Real.log y) ^ 2 - (4135 / 100) * Real.log y + (2187 / 100)) ≤
          -(2 / 3) * (∫ u in Ioc (0 : ℝ) 2, (2 - u) * u ^ 3 * Real.exp (-u)) -
          (11 / 28) * (∫ u in Ioc (2 : ℝ) y, (2 - u) * u ^ 3 * Real.exp (-u)) +
          (224 / (100 * Real.pi ^ 2)) * (∫ u in Ioc (2 : ℝ) y, (2 - u) * u ^ 3 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u)) := by
        have hmul := mul_le_mul_of_nonneg_left h2u3L2_2y_ge (show 0 ≤ 224 / (100 * Real.pi ^ 2) by positivity)
        linarith only [hbonus, hmul]
      have h2 : -(224 / (100 * Real.pi ^ 2)) * ((125 / 100) * y) ≤
          -(224 / (100 * Real.pi ^ 2)) * ((1285 / 100) * (Real.log y) ^ 2 - (4135 / 100) * Real.log y + (2187 / 100)) := by
        have := mul_le_mul_of_nonneg_left hquad (show 0 ≤ 224 / (100 * Real.pi ^ 2) by positivity)
        linarith only [this]
      have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) (show 0 ≤ 1 / y by positivity)
      have h4 : (1 / y) * (-(224 / (100 * Real.pi ^ 2)) * ((125 / 100) * y)) =
          -(224 / (100 * Real.pi ^ 2)) * (125 / 100) := by field_simp [hy0.ne']
      rw [h4] at h3; linarith only [h3, hpi2]
    have hlog_div : Real.log (y / 5) = Real.log y - Real.log 5 := Real.log_div hy0.ne' (by norm_num)
    have hmain_pi : (2 / Real.pi) * (38 / 10 - 2 * Real.log 5 - 4 / 1000) ≥ 366 / 1000 := by
      have h1 : 38 / 10 - 2 * Real.log 5 - 4 / 1000 ≥ 576 / 1000 := by linarith only [hL5_hi]
      have h2 : 2 / Real.pi ≥ 2 / 3.14160 := div_le_div_of_nonneg_left (by norm_num) Real.pi_pos hpi_hi.le
      have h3 := mul_le_mul h2 h1 (by norm_num) (by positivity)
      linarith only [h3]
    have hterm1 : -(2 * c0 * Real.log (y / 5)) + 366 / 1000 ≤
        (2 / Real.pi) * ((-2 * Real.log y + (I_gamma 2 + 2)) -
          ∫ u in Ioi y, (2 - u) * u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) := by
      unfold c0; rw [hlog_div]
      have hdiff : (-2 * Real.log y + (I_gamma 2 + 2)) -
          ∫ u in Ioi y, (2 - u) * u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u) ≥
          -2 * (Real.log y - Real.log 5) + (38 / 10 - 2 * Real.log 5 - 4 / 1000) := by
        linarith only [hI2_lo, htail_2u2L]
      have hmul := mul_le_mul_of_nonneg_left hdiff (show 0 ≤ 2 / Real.pi by positivity)
      linarith only [hmul, hmain_pi]
    linarith only [hterm1, hterm_y]
  have hrhs_neg : -(2 * c0 * Real.log (y / 5)) + 65 / 1000 ≤ 0 := by
    have hly5 : 78 / 100 ≤ Real.log (y / 5) := by rw [Real.log_div hy0.ne' (by norm_num)]; linarith only [hLy_lo, hL5_hi]
    have hc0 : 63 / 100 ≤ c0 := by unfold c0; rw [le_div_iff₀ Real.pi_pos]; linarith only [hpi_hi]
    nlinarith only [hly5, hc0]
  have hbeta_B : -(2 * c0 * Real.log (y / 5)) + 65 / 1000 ≤ β ^ 2 * Bcoeff := by
    have hb2_le : β ^ 2 ≤ 1 := by nlinarith only [hβ0, hβ1]
    by_cases hB : 0 ≤ Bcoeff
    · linarith only [hrhs_neg, mul_nonneg (sq_nonneg β) hB]
    · push Not at hB; nlinarith only [hB_ge, hb2_le, hB]
  have hcomb := add_le_add hlow_02 hlow_2y
  rw [← hsplit_2] at hcomb
  have hmul := mul_le_mul_of_nonneg_left hcomb (sq_nonneg y)
  have hdecomp : y ^ 2 * ((1 / y) * (∫ u in Ioc (0 : ℝ) 2, (2 - u) * u * Real.exp (-u)) -
      (1 / (6 * y ^ 3)) * (∫ u in Ioc (0 : ℝ) 2, (2 - u) * u ^ 3 * Real.exp (-u)) +
      β ^ 2 * ((2 / (Real.pi * y ^ 2)) * (∫ u in Ioc (0 : ℝ) 2, (2 - u) * u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) -
        (2 / (3 * y ^ 3)) * (∫ u in Ioc (0 : ℝ) 2, (2 - u) * u ^ 3 * Real.exp (-u))) +
      ((1 / y) * (∫ u in Ioc (2 : ℝ) y, (2 - u) * u * Real.exp (-u)) -
      (1 / (7 * y ^ 3)) * (∫ u in Ioc (2 : ℝ) y, (2 - u) * u ^ 3 * Real.exp (-u)) +
      β ^ 2 * ((2 / (Real.pi * y ^ 2)) * (∫ u in Ioc (2 : ℝ) y, (2 - u) * u ^ 2 * (Real.log y - Real.log u) * Real.exp (-u)) -
        (11 / (28 * y ^ 3)) * (∫ u in Ioc (2 : ℝ) y, (2 - u) * u ^ 3 * Real.exp (-u)) +
        (224 / (100 * Real.pi ^ 2 * y ^ 3)) * (∫ u in Ioc (2 : ℝ) y, (2 - u) * u ^ 3 * (Real.log y - Real.log u) ^ 2 * Real.exp (-u))))) =
      y ^ 2 * ((1 / y) * ((∫ u in Ioc (0 : ℝ) 2, (2 - u) * u * Real.exp (-u)) +
          (∫ u in Ioc (2 : ℝ) y, (2 - u) * u * Real.exp (-u))) -
        (1 / (6 * y ^ 3)) * (∫ u in Ioc (0 : ℝ) 2, (2 - u) * u ^ 3 * Real.exp (-u)) -
        (1 / (7 * y ^ 3)) * (∫ u in Ioc (2 : ℝ) y, (2 - u) * u ^ 3 * Real.exp (-u))) + β ^ 2 * Bcoeff := by
    dsimp only [Bcoeff]; ring
  rw [hdecomp] at hmul
  rw [hsplit_01_132, mul_add, h01_sub] at hshift_Phi
  linarith only [hshift_Phi, hhoriz_le, htail_132, hmul, hpart0, hbeta_B]

end FSC_Tail

end

/-! ## Part 3: Verified interval arithmetic and Gamma-log bounds -/
section

open MeasureTheory Set Filter Topology

namespace FSC_Interval

/-! ### Core Fixed-Point Integer Interval Arithmetic (`S = 10^8`) -/

abbrev S : ℤ := 100000000
abbrev SR : ℝ := (S : ℝ)

lemma SR_pos : (0 : ℝ) < SR := by norm_num [SR, S]
lemma SR_ne : SR ≠ 0 := SR_pos.ne'

/-- Floor division `⌊a / b⌋` for `b > 0` (Lean's `Int.ediv` is Euclidean = floor for `b > 0`). -/
def fdiv (a b : ℤ) : ℤ := a / b

/-- Ceiling division `⌈a / b⌉` for `b > 0`. -/
def cdiv (a b : ℤ) : ℤ := -((-a) / b)

lemma fdiv_le_div {a b : ℤ} (hb : 0 < b) : ((fdiv a b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [le_div_iff₀ hbR]
  have h1 : b * (a / b) ≤ a := by
    have heq := Int.mul_ediv_add_emod a b
    have hrem : 0 ≤ a % b := Int.emod_nonneg a (ne_of_gt hb)
    omega
  have h2 : ((b * (a / b) : ℤ) : ℝ) ≤ (a : ℝ) := Int.cast_le.mpr h1
  push_cast at h2
  dsimp only [fdiv]
  linarith

lemma div_le_cdiv {a b : ℤ} (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ ((cdiv a b : ℤ) : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [div_le_iff₀ hbR]
  have h1 : b * ((-a) / b) ≤ -a := by
    have heq := Int.mul_ediv_add_emod (-a) b
    have hrem : 0 ≤ (-a) % b := Int.emod_nonneg (-a) (ne_of_gt hb)
    omega
  have h2 : ((b * ((-a) / b) : ℤ) : ℝ) ≤ ((-a : ℤ) : ℝ) := Int.cast_le.mpr h1
  push_cast at h2
  dsimp only [cdiv]
  push_cast
  linarith

structure Iv where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Repr

def Iv.mem (I : Iv) (x : ℝ) : Prop :=
  (I.lo : ℝ) / SR ≤ x ∧ x ≤ (I.hi : ℝ) / SR

def Iv.pt (k : ℤ) : Iv := ⟨k, k⟩
def Iv.one : Iv := ⟨S, S⟩
def Iv.zero : Iv := ⟨0, 0⟩
def Iv.ofInt (n : ℤ) : Iv := ⟨n * S, n * S⟩
def Iv.ofRat (p q : ℤ) : Iv := ⟨fdiv (p * S) q, cdiv (p * S) q⟩
def Iv.add (A B : Iv) : Iv := ⟨A.lo + B.lo, A.hi + B.hi⟩
def Iv.sub (A B : Iv) : Iv := ⟨A.lo - B.hi, A.hi - B.lo⟩
def Iv.neg (A : Iv) : Iv := ⟨-A.hi, -A.lo⟩
def Iv.pad (A : Iv) (r : ℤ) : Iv := ⟨A.lo - r, A.hi + r⟩
def Iv.absMax (A : Iv) : ℤ := max (-A.lo) A.hi
def Iv.hull (A B : Iv) : Iv := ⟨min A.lo B.lo, max A.hi B.hi⟩

def Iv.mul (A B : Iv) : Iv :=
  let p1 := A.lo * B.lo
  let p2 := A.lo * B.hi
  let p3 := A.hi * B.lo
  let p4 := A.hi * B.hi
  ⟨fdiv (min (min p1 p2) (min p3 p4)) S, cdiv (max (max p1 p2) (max p3 p4)) S⟩

def Iv.sq (A : Iv) : Iv :=
  if 0 ≤ A.lo then ⟨fdiv (A.lo * A.lo) S, cdiv (A.hi * A.hi) S⟩
  else if A.hi ≤ 0 then ⟨fdiv (A.hi * A.hi) S, cdiv (A.lo * A.lo) S⟩
  else
    let m := max (-A.lo) A.hi
    ⟨0, cdiv (m * m) S⟩

def Iv.invPos (B : Iv) : Iv :=
  ⟨fdiv (S * S) B.hi, cdiv (S * S) B.lo⟩

def Iv.divPos (A B : Iv) : Iv := Iv.mul A (Iv.invPos B)

def Iv.powNat (A : Iv) : ℕ → Iv
  | 0 => Iv.one
  | n + 1 => Iv.mul A (Iv.powNat A n)

def Iv.div2 (A : Iv) : Iv := ⟨fdiv A.lo 2, cdiv A.hi 2⟩

lemma Iv.mem_pt (k : ℤ) : (Iv.pt k).mem ((k : ℝ) / SR) := ⟨le_rfl, le_rfl⟩

lemma Iv.mem_zero : Iv.zero.mem 0 := by
  simp [Iv.mem, Iv.zero]

lemma min_div_pos {a b c : ℝ} (hc : 0 < c) : min a b / c = min (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hc.le)]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hc.le)]

lemma max_div_pos {a b c : ℝ} (hc : 0 < c) : max a b / c = max (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hc.le)]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hc.le)]

lemma Iv.mem_one : Iv.one.mem 1 := by
  simp [Iv.mem, Iv.one]

lemma Iv.mem_ofInt (n : ℤ) : (Iv.ofInt n).mem (n : ℝ) := by
  simp only [Iv.mem, Iv.ofInt, Int.cast_mul]
  rw [mul_div_cancel_right₀ _ SR_ne]
  exact ⟨le_rfl, le_rfl⟩

lemma Iv.mem_ofRat {p q : ℤ} (hq : 0 < q) : (Iv.ofRat p q).mem ((p : ℝ) / (q : ℝ)) := by
  have h1 := fdiv_le_div (a := p * S) hq
  have h2 := div_le_cdiv (a := p * S) hq
  push_cast at h1 h2
  have hSR := SR_pos
  constructor
  · rw [div_le_iff₀ hSR]
    have : (p : ℝ) / (q : ℝ) * SR = (p : ℝ) * SR / (q : ℝ) := by ring
    rw [this]; exact h1
  · rw [le_div_iff₀ hSR]
    have : (p : ℝ) / (q : ℝ) * SR = (p : ℝ) * SR / (q : ℝ) := by ring
    rw [this]; exact h2

lemma Iv.mem_add {A B : Iv} {x y : ℝ} (hx : A.mem x) (hy : B.mem y) :
    (Iv.add A B).mem (x + y) := by
  dsimp only [Iv.mem, Iv.add]
  push_cast
  rw [add_div, add_div]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

lemma Iv.mem_sub {A B : Iv} {x y : ℝ} (hx : A.mem x) (hy : B.mem y) :
    (Iv.sub A B).mem (x - y) := by
  dsimp only [Iv.mem, Iv.sub]
  push_cast
  rw [sub_div, sub_div]
  exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

lemma Iv.mem_neg {A : Iv} {x : ℝ} (hx : A.mem x) : (Iv.neg A).mem (-x) := by
  dsimp only [Iv.mem, Iv.neg]
  push_cast
  rw [neg_div, neg_div]
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

lemma Iv.mem_pad {A : Iv} {x y : ℝ} {r : ℤ} (hx : A.mem x) (hxy : |y - x| ≤ (r : ℝ) / SR) :
    (Iv.pad A r).mem y := by
  rw [abs_le] at hxy
  dsimp only [Iv.mem, Iv.pad]
  push_cast
  rw [sub_div, add_div]
  constructor <;> linarith [hx.1, hx.2, hxy.1, hxy.2]

lemma Iv.mem_absMax {A : Iv} {x : ℝ} (hx : A.mem x) :
    |x| ≤ (A.absMax : ℝ) / SR := by
  rw [abs_le]
  have h1 : ((-A.lo : ℤ) : ℝ) ≤ (A.absMax : ℝ) := Int.cast_le.mpr (le_max_left _ _)
  have h2 : (A.hi : ℝ) ≤ (A.absMax : ℝ) := Int.cast_le.mpr (le_max_right _ _)
  push_cast at h1
  have hSR := SR_pos
  constructor
  · have : -((A.absMax : ℝ) / SR) ≤ (A.lo : ℝ) / SR := by
      rw [← neg_div, div_le_div_iff_of_pos_right hSR]; linarith
    linarith [hx.1]
  · exact hx.2.trans (div_le_div_of_nonneg_right h2 hSR.le)

lemma Iv.mem_hull_left {A B : Iv} {x : ℝ} (hx : A.mem x) : (Iv.hull A B).mem x := by
  dsimp only [Iv.mem, Iv.hull]
  have h1 : ((min A.lo B.lo : ℤ) : ℝ) ≤ (A.lo : ℝ) := Int.cast_le.mpr (min_le_left _ _)
  have h2 : (A.hi : ℝ) ≤ ((max A.hi B.hi : ℤ) : ℝ) := Int.cast_le.mpr (le_max_left _ _)
  exact ⟨(div_le_div_of_nonneg_right h1 SR_pos.le).trans hx.1,
    hx.2.trans (div_le_div_of_nonneg_right h2 SR_pos.le)⟩

lemma Iv.mem_hull_right {A B : Iv} {x : ℝ} (hx : B.mem x) : (Iv.hull A B).mem x := by
  dsimp only [Iv.mem, Iv.hull]
  have h1 : ((min A.lo B.lo : ℤ) : ℝ) ≤ (B.lo : ℝ) := Int.cast_le.mpr (min_le_right _ _)
  have h2 : (B.hi : ℝ) ≤ ((max A.hi B.hi : ℤ) : ℝ) := Int.cast_le.mpr (le_max_right _ _)
  exact ⟨(div_le_div_of_nonneg_right h1 SR_pos.le).trans hx.1,
    hx.2.trans (div_le_div_of_nonneg_right h2 SR_pos.le)⟩

lemma Iv.mem_mono {A B : Iv} {x : ℝ} (hx : A.mem x) (hlo : B.lo ≤ A.lo) (hhi : A.hi ≤ B.hi) :
    B.mem x := by
  exact ⟨(div_le_div_of_nonneg_right (Int.cast_le.mpr hlo) SR_pos.le).trans hx.1,
    hx.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hhi) SR_pos.le)⟩

lemma mul_corners_bounds {al ah bl bh x y : ℝ}
    (hx1 : al ≤ x) (hx2 : x ≤ ah) (hy1 : bl ≤ y) (hy2 : y ≤ bh) :
    min (min (al * bl) (al * bh)) (min (ah * bl) (ah * bh)) ≤ x * y ∧
    x * y ≤ max (max (al * bl) (al * bh)) (max (ah * bl) (ah * bh)) := by
  have h1 : min (al * bl) (al * bh) ≤ al * y ∧ al * y ≤ max (al * bl) (al * bh) := by
    by_cases ha : 0 ≤ al
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy1 ha),
        (mul_le_mul_of_nonneg_left hy2 ha).trans (le_max_right _ _)⟩
    · push Not at ha
      exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy2 ha.le),
        (mul_le_mul_of_nonpos_left hy1 ha.le).trans (le_max_left _ _)⟩
  have h2 : min (ah * bl) (ah * bh) ≤ ah * y ∧ ah * y ≤ max (ah * bl) (ah * bh) := by
    by_cases ha : 0 ≤ ah
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy1 ha),
        (mul_le_mul_of_nonneg_left hy2 ha).trans (le_max_right _ _)⟩
    · push Not at ha
      exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy2 ha.le),
        (mul_le_mul_of_nonpos_left hy1 ha.le).trans (le_max_left _ _)⟩
  by_cases hy : 0 ≤ y
  · exact ⟨(min_le_left _ _).trans (h1.1.trans (mul_le_mul_of_nonneg_right hx1 hy)),
      ((mul_le_mul_of_nonneg_right hx2 hy).trans h2.2).trans (le_max_right _ _)⟩
  · push Not at hy
    exact ⟨(min_le_right _ _).trans (h2.1.trans (mul_le_mul_of_nonpos_right hx2 hy.le)),
      ((mul_le_mul_of_nonpos_right hx1 hy.le).trans h1.2).trans (le_max_left _ _)⟩

lemma Iv.mem_mul {A B : Iv} {x y : ℝ} (hx : A.mem x) (hy : B.mem y) :
    (Iv.mul A B).mem (x * y) := by
  have hS : (0 : ℤ) < S := by norm_num [S]
  have hSR := SR_pos
  have hc := mul_corners_bounds hx.1 hx.2 hy.1 hy.2
  have hlo := fdiv_le_div (a := min (min (A.lo * B.lo) (A.lo * B.hi)) (min (A.hi * B.lo) (A.hi * B.hi))) hS
  have hhi := div_le_cdiv (a := max (max (A.lo * B.lo) (A.lo * B.hi)) (max (A.hi * B.lo) (A.hi * B.hi))) hS
  dsimp only [Iv.mem, Iv.mul]
  constructor
  · refine (div_le_div_of_nonneg_right hlo hSR.le).trans ?_
    rw [div_div]
    refine le_trans ?_ hc.1
    have hSR2 : (0 : ℝ) < SR * SR := mul_pos hSR hSR
    simp only [Int.cast_min, Int.cast_mul, min_div_pos hSR2]
    have hdiv : ∀ a b : ℝ, a * b / (SR * SR) = (a / SR) * (b / SR) := fun a b => by ring
    simp only [hdiv]; exact le_rfl
  · refine le_trans hc.2 ?_
    refine le_trans ?_ (div_le_div_of_nonneg_right hhi hSR.le)
    rw [div_div]
    have hSR2 : (0 : ℝ) < SR * SR := mul_pos hSR hSR
    simp only [Int.cast_max, Int.cast_mul, max_div_pos hSR2]
    have hdiv : ∀ a b : ℝ, a * b / (SR * SR) = (a / SR) * (b / SR) := fun a b => by ring
    simp only [hdiv]; exact le_rfl

lemma Iv.mem_sq {A : Iv} {x : ℝ} (hx : A.mem x) : (Iv.sq A).mem (x ^ 2) := by
  have hS : (0 : ℤ) < S := by norm_num [S]
  have hSR := SR_pos
  dsimp only [Iv.sq]
  split_ifs with h1 h2
  · have hlo0 : (0 : ℝ) ≤ (A.lo : ℝ) / SR := div_nonneg (by exact_mod_cast h1) hSR.le
    have hfl := fdiv_le_div (a := A.lo * A.lo) hS
    have hcl := div_le_cdiv (a := A.hi * A.hi) hS
    dsimp only [Iv.mem]
    constructor
    · refine (div_le_div_of_nonneg_right hfl hSR.le).trans ?_
      rw [Int.cast_mul, div_div]
      have : (A.lo : ℝ) * (A.lo : ℝ) / (SR * SR) = ((A.lo : ℝ) / SR) ^ 2 := by ring
      rw [this]; nlinarith [hx.1]
    · refine le_trans ?_ (div_le_div_of_nonneg_right hcl hSR.le)
      rw [Int.cast_mul, div_div]
      have : (A.hi : ℝ) * (A.hi : ℝ) / (SR * SR) = ((A.hi : ℝ) / SR) ^ 2 := by ring
      rw [this]; nlinarith [hx.1, hx.2]
  · have hhi0 : (A.hi : ℝ) / SR ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h2) hSR.le
    have hfl := fdiv_le_div (a := A.hi * A.hi) hS
    have hcl := div_le_cdiv (a := A.lo * A.lo) hS
    dsimp only [Iv.mem]
    constructor
    · refine (div_le_div_of_nonneg_right hfl hSR.le).trans ?_
      rw [Int.cast_mul, div_div]
      have : (A.hi : ℝ) * (A.hi : ℝ) / (SR * SR) = ((A.hi : ℝ) / SR) ^ 2 := by ring
      rw [this]; nlinarith [hx.2]
    · refine le_trans ?_ (div_le_div_of_nonneg_right hcl hSR.le)
      rw [Int.cast_mul, div_div]
      have : (A.lo : ℝ) * (A.lo : ℝ) / (SR * SR) = ((A.lo : ℝ) / SR) ^ 2 := by ring
      rw [this]; nlinarith [hx.1, hx.2]
  · have hm := Iv.mem_absMax hx
    have hcl := div_le_cdiv (a := max (-A.lo) A.hi * max (-A.lo) A.hi) hS
    dsimp only [Iv.mem]
    constructor
    · simp only [Int.cast_zero, zero_div]; exact sq_nonneg x
    · refine le_trans ?_ (div_le_div_of_nonneg_right hcl hSR.le)
      rw [Int.cast_mul, div_div]
      have : ((max (-A.lo) A.hi : ℤ) : ℝ) * ((max (-A.lo) A.hi : ℤ) : ℝ) / (SR * SR) =
          (((Iv.absMax A : ℤ) : ℝ) / SR) ^ 2 := by
        dsimp only [Iv.absMax]; ring
      rw [this]
      have hxsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      rw [hxsq]; nlinarith [abs_nonneg x, hm]

lemma Iv.mem_invPos {B : Iv} {y : ℝ} (hy : B.mem y) (hpos : 0 < B.lo) :
    (Iv.invPos B).mem y⁻¹ := by
  have hSR := SR_pos
  have hlo : (0 : ℝ) < (B.lo : ℝ) := Int.cast_pos.mpr hpos
  have hy_pos : 0 < y := lt_of_lt_of_le (div_pos hlo hSR) hy.1
  have hhi_int : 0 < B.hi := by
    have : (B.lo : ℝ) / SR ≤ (B.hi : ℝ) / SR := hy.1.trans hy.2
    have hle : (B.lo : ℝ) ≤ (B.hi : ℝ) := (div_le_div_iff_of_pos_right hSR).mp this
    exact lt_of_lt_of_le hpos (Int.cast_le.mp hle)
  have hhi : (0 : ℝ) < (B.hi : ℝ) := Int.cast_pos.mpr hhi_int
  have hfl := fdiv_le_div (a := S * S) hhi_int
  have hcl := div_le_cdiv (a := S * S) hpos
  dsimp only [Iv.mem, Iv.invPos]
  constructor
  · refine (div_le_div_of_nonneg_right hfl hSR.le).trans ?_
    rw [Int.cast_mul]
    have heq : SR * SR / (B.hi : ℝ) / SR = ((B.hi : ℝ) / SR)⁻¹ := by field_simp [SR_ne, hhi.ne']
    rw [heq]
    exact (inv_le_inv₀ (div_pos hhi hSR) hy_pos).mpr hy.2
  · refine le_trans ?_ (div_le_div_of_nonneg_right hcl hSR.le)
    rw [Int.cast_mul]
    have heq : SR * SR / (B.lo : ℝ) / SR = ((B.lo : ℝ) / SR)⁻¹ := by field_simp [SR_ne, hlo.ne']
    rw [heq]
    exact (inv_le_inv₀ hy_pos (div_pos hlo hSR)).mpr hy.1

lemma Iv.mem_divPos {A B : Iv} {x y : ℝ} (hx : A.mem x) (hy : B.mem y) (hpos : 0 < B.lo) :
    (Iv.divPos A B).mem (x / y) := by
  rw [div_eq_mul_inv]
  exact Iv.mem_mul hx (Iv.mem_invPos hy hpos)

lemma Iv.mem_powNat {A : Iv} {x : ℝ} (hx : A.mem x) (n : ℕ) : (Iv.powNat A n).mem (x ^ n) := by
  induction n with
  | zero => simpa [Iv.powNat] using Iv.mem_one
  | succ k ih =>
    rw [pow_succ']
    exact Iv.mem_mul hx ih

lemma Iv.mem_div2 {A : Iv} {x : ℝ} (hx : A.mem x) : (Iv.div2 A).mem (x / 2) := by
  have h2 : (0 : ℤ) < 2 := by norm_num
  have hSR := SR_pos
  have hfl := fdiv_le_div (a := A.lo) h2
  have hcl := div_le_cdiv (a := A.hi) h2
  dsimp only [Iv.mem, Iv.div2]
  constructor
  · refine (div_le_div_of_nonneg_right hfl hSR.le).trans ?_
    push_cast; rw [div_right_comm]; linarith [hx.1]
  · refine le_trans ?_ (div_le_div_of_nonneg_right hcl hSR.le)
    push_cast; rw [div_right_comm]; linarith [hx.2]

/-! ### Verified Mathematical Constants -/

def piIv : Iv := ⟨314159265, 314159266⟩
def pi2Iv : Iv := ⟨157079632, 157079633⟩
def eIv : Iv := ⟨271828182, 271828183⟩
def eInvIv : Iv := ⟨36787944, 36787945⟩
def ln2Iv : Iv := ⟨69314718, 69314719⟩
def twoOverPiIv : Iv := ⟨63661977, 63661978⟩
def fourOverPi2Iv : Iv := ⟨40528473, 40528474⟩

lemma piIv_mem : piIv.mem Real.pi := by
  dsimp only [Iv.mem, piIv, SR, S]
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

lemma pi2Iv_mem : pi2Iv.mem (Real.pi / 2) := by
  dsimp only [Iv.mem, pi2Iv, SR, S]
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

lemma eIv_mem : eIv.mem (Real.exp 1) := by
  dsimp only [Iv.mem, eIv, SR, S]
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

lemma eInvIv_mem : eInvIv.mem (Real.exp (-1)) := by
  rw [Real.exp_neg]
  dsimp only [Iv.mem, eInvIv, SR, S]
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  push_cast
  constructor
  · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 100000000), inv_mul_eq_div, le_div_iff₀ he]
    norm_num at h2 ⊢; linarith
  · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 100000000), inv_mul_eq_div, div_le_iff₀ he]
    norm_num at h1 ⊢; linarith

lemma ln2Iv_mem : ln2Iv.mem (Real.log 2) := by
  dsimp only [Iv.mem, ln2Iv, SR, S]
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

lemma twoOverPiIv_mem : twoOverPiIv.mem (2 / Real.pi) := by
  dsimp only [Iv.mem, twoOverPiIv, SR, S]
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have hp := Real.pi_pos
  push_cast
  constructor
  · rw [div_le_div_iff₀ (by norm_num) hp]; linarith
  · rw [div_le_div_iff₀ hp (by norm_num)]; linarith

lemma fourOverPi2Iv_mem : fourOverPi2Iv.mem (4 / Real.pi ^ 2) := by
  dsimp only [Iv.mem, fourOverPi2Iv, SR, S]
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have hp := sq_pos_of_pos Real.pi_pos
  push_cast
  constructor
  · rw [div_le_div_iff₀ (by norm_num) hp]; nlinarith
  · rw [div_le_div_iff₀ hp (by norm_num)]; nlinarith

/-! ### Exponential Interval Arithmetic -/

def expSmallIv (r : Iv) : Iv :=
  let t1 := r
  let t2 := Iv.divPos (Iv.mul t1 r) (Iv.ofInt 2)
  let t3 := Iv.divPos (Iv.mul t2 r) (Iv.ofInt 3)
  let t4 := Iv.divPos (Iv.mul t3 r) (Iv.ofInt 4)
  let t5 := Iv.divPos (Iv.mul t4 r) (Iv.ofInt 5)
  let t6 := Iv.divPos (Iv.mul t5 r) (Iv.ofInt 6)
  let t7 := Iv.divPos (Iv.mul t6 r) (Iv.ofInt 7)
  let t8 := Iv.divPos (Iv.mul t7 r) (Iv.ofInt 8)
  let t9 := Iv.divPos (Iv.mul t8 r) (Iv.ofInt 9)
  let t10 := Iv.divPos (Iv.mul t9 r) (Iv.ofInt 10)
  let s := Iv.add Iv.one (Iv.add t1 (Iv.add t2 (Iv.add t3 (Iv.add t4
    (Iv.add t5 (Iv.add t6 (Iv.add t7 (Iv.add t8 (Iv.add t9 t10)))))))))
  Iv.pad s 1

lemma expSmallIv_mem {r : Iv} {x : ℝ} (hr : r.mem x) (hx : |x| ≤ 1 / 2) :
    (expSmallIv r).mem (Real.exp x) := by
  have hbd := Real.exp_bound (x := x) (n := 11) (by linarith) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one, zero_add] at hbd
  norm_num [Nat.factorial] at hbd
  have hx11 : |x| ^ 11 ≤ (1 / 2 : ℝ) ^ 11 := pow_le_pow_left₀ (abs_nonneg x) hx 11
  have hrem : |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 +
      x ^ 6 / 720 + x ^ 7 / 5040 + x ^ 8 / 40320 + x ^ 9 / 362880 + x ^ 10 / 3628800)| ≤
      (1 : ℝ) / SR := by
    refine hbd.trans ?_
    calc |x| ^ 11 * (1 / 36590400) ≤ (1 / 2 : ℝ) ^ 11 * (1 / 36590400) :=
          mul_le_mul_of_nonneg_right hx11 (by norm_num)
      _ ≤ 1 / SR := by norm_num [SR, S]
  have ht2 := Iv.mem_divPos (Iv.mem_mul hr hr) (Iv.mem_ofInt 2) (by norm_num [Iv.ofInt, S])
  have ht3 := Iv.mem_divPos (Iv.mem_mul ht2 hr) (Iv.mem_ofInt 3) (by norm_num [Iv.ofInt, S])
  have ht4 := Iv.mem_divPos (Iv.mem_mul ht3 hr) (Iv.mem_ofInt 4) (by norm_num [Iv.ofInt, S])
  have ht5 := Iv.mem_divPos (Iv.mem_mul ht4 hr) (Iv.mem_ofInt 5) (by norm_num [Iv.ofInt, S])
  have ht6 := Iv.mem_divPos (Iv.mem_mul ht5 hr) (Iv.mem_ofInt 6) (by norm_num [Iv.ofInt, S])
  have ht7 := Iv.mem_divPos (Iv.mem_mul ht6 hr) (Iv.mem_ofInt 7) (by norm_num [Iv.ofInt, S])
  have ht8 := Iv.mem_divPos (Iv.mem_mul ht7 hr) (Iv.mem_ofInt 8) (by norm_num [Iv.ofInt, S])
  have ht9 := Iv.mem_divPos (Iv.mem_mul ht8 hr) (Iv.mem_ofInt 9) (by norm_num [Iv.ofInt, S])
  have ht10 := Iv.mem_divPos (Iv.mem_mul ht9 hr) (Iv.mem_ofInt 10) (by norm_num [Iv.ofInt, S])
  have hs := Iv.mem_add Iv.mem_one (Iv.mem_add hr (Iv.mem_add ht2 (Iv.mem_add ht3
    (Iv.mem_add ht4 (Iv.mem_add ht5 (Iv.mem_add ht6 (Iv.mem_add ht7
      (Iv.mem_add ht8 (Iv.mem_add ht9 ht10)))))))))
  have hsum_eq : 1 + (x + (x * x / (2 : ℤ) + (x * x / (2 : ℤ) * x / (3 : ℤ) +
      (x * x / (2 : ℤ) * x / (3 : ℤ) * x / (4 : ℤ) +
      (x * x / (2 : ℤ) * x / (3 : ℤ) * x / (4 : ℤ) * x / (5 : ℤ) +
      (x * x / (2 : ℤ) * x / (3 : ℤ) * x / (4 : ℤ) * x / (5 : ℤ) * x / (6 : ℤ) +
      (x * x / (2 : ℤ) * x / (3 : ℤ) * x / (4 : ℤ) * x / (5 : ℤ) * x / (6 : ℤ) * x / (7 : ℤ) +
      (x * x / (2 : ℤ) * x / (3 : ℤ) * x / (4 : ℤ) * x / (5 : ℤ) * x / (6 : ℤ) * x / (7 : ℤ) * x / (8 : ℤ) +
      (x * x / (2 : ℤ) * x / (3 : ℤ) * x / (4 : ℤ) * x / (5 : ℤ) * x / (6 : ℤ) * x / (7 : ℤ) * x / (8 : ℤ) * x / (9 : ℤ) +
      x * x / (2 : ℤ) * x / (3 : ℤ) * x / (4 : ℤ) * x / (5 : ℤ) * x / (6 : ℤ) * x / (7 : ℤ) * x / (8 : ℤ) * x / (9 : ℤ) * x / (10 : ℤ)))))))))) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 +
      x ^ 7 / 5040 + x ^ 8 / 40320 + x ^ 9 / 362880 + x ^ 10 / 3628800 := by push_cast; ring
  dsimp only [expSmallIv]
  refine Iv.mem_pad (r := 1) hs ?_
  rw [hsum_eq]; simpa using hrem

def expIvPt (x : ℤ) : Iv :=
  let k := fdiv (x + S / 2) S
  let r := Iv.pt (x - k * S)
  let s := expSmallIv r
  if 0 ≤ k then Iv.mul s (Iv.powNat eIv k.toNat)
  else Iv.mul s (Iv.powNat eInvIv (-k).toNat)

lemma expIvPt_mem (x : ℤ) : (expIvPt x).mem (Real.exp ((x : ℝ) / SR)) := by
  set k : ℤ := fdiv (x + S / 2) S
  have hr_bd : |((x - k * S : ℤ) : ℝ) / SR| ≤ 1 / 2 := by
    have hrem1 : 0 ≤ (x + S / 2) % S := Int.emod_nonneg _ (by norm_num [S])
    have hrem2 : (x + S / 2) % S < S := Int.emod_lt_of_pos _ (by norm_num [S])
    have heq := Int.mul_ediv_add_emod (x + S / 2) S
    have h1 : -(S / 2) ≤ x - k * S := by dsimp only [k, fdiv]; rw [mul_comm]; omega
    have h2 : x - k * S ≤ S / 2 := by dsimp only [k, fdiv]; rw [mul_comm]; omega
    rw [abs_le]
    have h1R : -((S / 2 : ℤ) : ℝ) ≤ ((x - k * S : ℤ) : ℝ) := by exact_mod_cast h1
    have h2R : ((x - k * S : ℤ) : ℝ) ≤ ((S / 2 : ℤ) : ℝ) := by exact_mod_cast h2
    have hSR := SR_pos
    constructor
    · rw [le_div_iff₀ hSR]; norm_num [SR, S] at h1R ⊢; linarith
    · rw [div_le_iff₀ hSR]; norm_num [SR, S] at h2R ⊢; linarith
  have hs := expSmallIv_mem (Iv.mem_pt (x - k * S)) hr_bd
  have hx_eq : (x : ℝ) / SR = ((x - k * S : ℤ) : ℝ) / SR + (k : ℝ) := by
    push_cast; field_simp [SR_ne]; ring
  rw [hx_eq, Real.exp_add]
  dsimp only [expIvPt]
  change (if 0 ≤ k then Iv.mul (expSmallIv (Iv.pt (x - k * S))) (Iv.powNat eIv k.toNat)
      else Iv.mul (expSmallIv (Iv.pt (x - k * S))) (Iv.powNat eInvIv (-k).toNat)).mem _
  split_ifs with hk
  · have hk_eq : (k : ℝ) = (k.toNat : ℕ) := by exact_mod_cast (Int.toNat_of_nonneg hk).symm
    have he : Real.exp (k : ℝ) = (Real.exp 1) ^ k.toNat := by
      rw [hk_eq, ← Real.exp_nat_mul, mul_one]
    rw [he]
    exact Iv.mem_mul hs (Iv.mem_powNat eIv_mem k.toNat)
  · have hnk : 0 ≤ -k := by omega
    have hk_eq : (-k : ℝ) = ((-k).toNat : ℕ) := by exact_mod_cast (Int.toNat_of_nonneg hnk).symm
    have he : Real.exp (k : ℝ) = (Real.exp (-1)) ^ (-k).toNat := by
      rw [← Real.exp_nat_mul, mul_neg_one, ← hk_eq, neg_neg]
    rw [he]
    exact Iv.mem_mul hs (Iv.mem_powNat eInvIv_mem (-k).toNat)

def expIv (A : Iv) : Iv := ⟨(expIvPt A.lo).lo, (expIvPt A.hi).hi⟩

lemma expIv_mem {A : Iv} {x : ℝ} (hx : A.mem x) : (expIv A).mem (Real.exp x) := by
  exact ⟨(expIvPt_mem A.lo).1.trans (Real.exp_le_exp.mpr hx.1),
    (Real.exp_le_exp.mpr hx.2).trans (expIvPt_mem A.hi).2⟩

def coshIv (A : Iv) : Iv := Iv.div2 (Iv.add (expIv A) (expIv (Iv.neg A)))
def sinhIv (A : Iv) : Iv := Iv.div2 (Iv.sub (expIv A) (expIv (Iv.neg A)))

lemma coshIv_mem {A : Iv} {x : ℝ} (hx : A.mem x) : (coshIv A).mem (Real.cosh x) := by
  rw [Real.cosh_eq]
  exact Iv.mem_div2 (Iv.mem_add (expIv_mem hx) (expIv_mem (Iv.mem_neg hx)))

lemma sinhIv_mem {A : Iv} {x : ℝ} (hx : A.mem x) : (sinhIv A).mem (Real.sinh x) := by
  rw [Real.sinh_eq]
  exact Iv.mem_div2 (Iv.mem_sub (expIv_mem hx) (expIv_mem (Iv.mem_neg hx)))

/-! ### Logarithm Interval Arithmetic -/

def logReduce : ℕ → ℤ → Iv → ℤ × Iv
  | 0, k, m => (k, m)
  | n + 1, k, m =>
    if m.lo > 141421356 then logReduce n (k + 1) (Iv.div2 m)
    else if m.hi < 70710678 then logReduce n (k - 1) ⟨2 * m.lo, 2 * m.hi⟩
    else (k, m)

lemma logReduce_mem (fuel : ℕ) (k : ℤ) (m : Iv) {x : ℝ} (hm : m.mem (x * (2 : ℝ) ^ (-k))) :
    let res := logReduce fuel k m
    res.2.mem (x * (2 : ℝ) ^ (-res.1)) := by
  induction fuel generalizing k m with
  | zero => exact hm
  | succ n ih =>
    dsimp only [logReduce]
    split_ifs with h1 h2
    · apply ih (k + 1) (Iv.div2 m)
      have heq : x * (2 : ℝ) ^ (-(k + 1)) = (x * (2 : ℝ) ^ (-k)) / 2 := by
        rw [neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one, ← mul_assoc, div_eq_mul_inv]
      rw [heq]; exact Iv.mem_div2 hm
    · apply ih (k - 1) ⟨2 * m.lo, 2 * m.hi⟩
      have heq : x * (2 : ℝ) ^ (-(k - 1)) = 2 * (x * (2 : ℝ) ^ (-k)) := by
        rw [show -(k - 1) = (-k) + 1 by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
      rw [heq]
      dsimp only [Iv.mem]
      push_cast; rw [mul_div_assoc, mul_div_assoc]
      exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    · exact hm

lemma abs_bound_of_deriv_pow_Icc {f f' : ℝ → ℝ} {c R : ℝ} {n : ℕ} (_hc : 0 ≤ c) (hR : 0 ≤ R)
    (hf0 : f 0 = 0) (hderiv : ∀ t, |t| ≤ R → HasDerivAt f (f' t) t) (hcont : ContinuousOn f' (Icc (-R) R))
    (hbd : ∀ t, |t| ≤ R → |f' t| ≤ c * |t| ^ n) {x : ℝ} (hxR : |x| ≤ R) :
    |f x| ≤ c * |x| ^ (n + 1) / (n + 1) := by
  have hsub : uIcc (0 : ℝ) x ⊆ Icc (-R) R := by
    intro t ht; rw [Set.mem_uIcc] at ht; rw [abs_le] at hxR
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hftc : f x = ∫ t in (0 : ℝ)..x, f' t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hderiv t (abs_le.mpr (hsub ht))) ((hcont.mono hsub).intervalIntegrable),
      hf0, sub_zero]
  rw [hftc]
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    have h1 : |∫ t in (0 : ℝ)..x, f' t| ≤ ∫ t in (0 : ℝ)..x, c * t ^ n := by
      refine (intervalIntegral.abs_integral_le_integral_abs hx).trans ?_
      refine intervalIntegral.integral_mono_on hx ((hcont.mono hsub).abs.intervalIntegrable)
        ((by fun_prop : Continuous fun t : ℝ => c * t ^ n).intervalIntegrable 0 x) fun t ht => ?_
      have htR : |t| ≤ R := abs_le.mpr (hsub (by rw [uIcc_of_le hx]; exact ht))
      simpa [abs_of_nonneg ht.1] using hbd t htR
    have h2 : (∫ t in (0 : ℝ)..x, c * t ^ n) = c * x ^ (n + 1) / (n + 1) := by
      rw [intervalIntegral.integral_const_mul, integral_pow]; ring
    linarith
  · push Not at hx
    rw [abs_of_neg hx, intervalIntegral.integral_symm, abs_neg]
    have hsub' : uIcc x (0 : ℝ) ⊆ Icc (-R) R := by rw [uIcc_comm]; exact hsub
    have h1 : |∫ t in x..(0 : ℝ), f' t| ≤ ∫ t in x..(0 : ℝ), c * (-t) ^ n := by
      refine (intervalIntegral.abs_integral_le_integral_abs hx.le).trans ?_
      refine intervalIntegral.integral_mono_on hx.le ((hcont.mono hsub').abs.intervalIntegrable)
        ((by fun_prop : Continuous fun t : ℝ => c * (-t) ^ n).intervalIntegrable x 0) fun t ht => ?_
      have htR : |t| ≤ R := abs_le.mpr (hsub' (by rw [uIcc_of_le hx.le]; exact ht))
      simpa [abs_of_nonpos ht.2] using hbd t htR
    have h2 : (∫ t in x..(0 : ℝ), c * (-t) ^ n) = c * (-x) ^ (n + 1) / (n + 1) := by
      have hd : ∀ t ∈ uIcc x (0 : ℝ),
          HasDerivAt (fun s : ℝ => -(c * (-s) ^ (n + 1) / (n + 1))) (c * (-t) ^ n) t := by
        intro t _
        have hneg : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
        have hsc := (((hneg.pow (n + 1)).const_mul c).div_const ((n : ℝ) + 1)).neg
        refine hsc.congr_deriv ?_
        have hne : (n : ℝ) + 1 ≠ 0 := by positivity
        simp only [Nat.add_sub_cancel]; push_cast; field_simp [hne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun t : ℝ => c * (-t) ^ n).intervalIntegrable x 0)]
      simp
    linarith

lemma log_atanh_bound {u : ℝ} (hu : |u| ≤ 1 / 5) :
    |Real.log ((1 + u) / (1 - u)) - 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9)| ≤ 1 / SR := by
  set R : ℝ → ℝ := fun t =>
    Real.log ((1 + t) / (1 - t)) - 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9)
  have hderiv : ∀ t, |t| ≤ 1 / 5 → HasDerivAt R (2 * t ^ 10 / (1 - t ^ 2)) t := by
    intro t ht; rw [abs_le] at ht
    have h1p : 0 < 1 + t := by linarith [ht.1]
    have h1m : 0 < 1 - t := by linarith [ht.2]
    have hlog : HasDerivAt (fun s => Real.log ((1 + s) / (1 - s))) (2 / (1 - t ^ 2)) t := by
      have hq : HasDerivAt (fun s : ℝ => (1 + s) / (1 - s)) (2 / (1 - t) ^ 2) t := by
        have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
        have h2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
          ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
        exact (h1.div h2 h1m.ne').congr_deriv (by field_simp [h1m.ne']; ring)
      exact (hq.log (div_pos h1p h1m).ne').congr_deriv
        (by field_simp [h1p.ne', h1m.ne', show (1 : ℝ) - t ^ 2 ≠ 0 by nlinarith]; ring)
    have hp : HasDerivAt (fun s : ℝ => 2 * (s + s ^ 3 / 3 + s ^ 5 / 5 + s ^ 7 / 7 + s ^ 9 / 9))
        (2 * (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8)) t := by
      have h1 := hasDerivAt_id t
      have h3 := (hasDerivAt_pow 3 t).div_const 3
      have h5 := (hasDerivAt_pow 5 t).div_const 5
      have h7 := (hasDerivAt_pow 7 t).div_const 7
      have h9 := (hasDerivAt_pow 9 t).div_const 9
      exact (((((h1.add h3).add h5).add h7).add h9).const_mul 2).congr_deriv (by ring)
    refine (hlog.sub hp).congr_deriv ?_
    have hne : (1 : ℝ) - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    field_simp [hne]; ring
  have hcont : ContinuousOn (fun t : ℝ => 2 * t ^ 10 / (1 - t ^ 2)) (Icc (-(1 / 5)) (1 / 5)) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => by nlinarith [ht.1, ht.2]
  have hbd : ∀ t : ℝ, |t| ≤ 1 / 5 → |2 * t ^ 10 / (1 - t ^ 2)| ≤ (25 / 12) * |t| ^ 10 := by
    intro t ht
    have ht2 : t ^ 2 ≤ 1 / 25 := by nlinarith [sq_abs t, abs_nonneg t]
    have hden : 24 / 25 ≤ 1 - t ^ 2 := by linarith
    have ht10 : t ^ 10 = |t| ^ 10 := by rw [show (10 : ℕ) = 2 * 5 by rfl, pow_mul, pow_mul, sq_abs]
    rw [abs_of_nonneg (div_nonneg (by positivity) (by linarith)), ht10]
    calc 2 * |t| ^ 10 / (1 - t ^ 2) ≤ 2 * |t| ^ 10 / (24 / 25) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      _ = (25 / 12) * |t| ^ 10 := by ring
  have hmain := abs_bound_of_deriv_pow_Icc (f := R) (f' := fun t => 2 * t ^ 10 / (1 - t ^ 2))
    (c := 25 / 12) (R := 1 / 5) (n := 10) (by norm_num) (by norm_num) (by simp [R]) hderiv hcont hbd hu
  refine hmain.trans ?_
  calc (25 / 12) * |u| ^ (10 + 1) / ((10 : ℕ) + 1 : ℝ)
      ≤ (25 / 12) * (1 / 5 : ℝ) ^ 11 / 11 := by
        have h11 : ((10 : ℕ) + 1 : ℝ) = 11 := by norm_num
        rw [h11]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg u) hu 11) (by norm_num)) (by norm_num)
    _ ≤ 1 / SR := by norm_num [SR, S]

def logAtanhPoly (u : Iv) : Iv :=
  let u2 := Iv.sq u
  let u3 := Iv.mul u2 u
  let u5 := Iv.mul u3 u2
  let u7 := Iv.mul u5 u2
  let u9 := Iv.mul u7 u2
  let s := Iv.add u (Iv.add (Iv.divPos u3 (Iv.ofInt 3))
    (Iv.add (Iv.divPos u5 (Iv.ofInt 5))
    (Iv.add (Iv.divPos u7 (Iv.ofInt 7)) (Iv.divPos u9 (Iv.ofInt 9)))))
  Iv.pad (Iv.mul (Iv.ofInt 2) s) 1

lemma logAtanhPoly_mem {u : Iv} {uR : ℝ} (hu : u.mem uR) (hu_bd : |uR| ≤ 1 / 5) :
    (logAtanhPoly u).mem (Real.log ((1 + uR) / (1 - uR))) := by
  have hu2 := Iv.mem_sq hu
  have hu3 := Iv.mem_mul hu2 hu
  have hu5 := Iv.mem_mul hu3 hu2
  have hu7 := Iv.mem_mul hu5 hu2
  have hu9 := Iv.mem_mul hu7 hu2
  have hs := Iv.mem_add hu (Iv.mem_add (Iv.mem_divPos hu3 (Iv.mem_ofInt 3) (by norm_num [Iv.ofInt, S]))
    (Iv.mem_add (Iv.mem_divPos hu5 (Iv.mem_ofInt 5) (by norm_num [Iv.ofInt, S]))
    (Iv.mem_add (Iv.mem_divPos hu7 (Iv.mem_ofInt 7) (by norm_num [Iv.ofInt, S]))
      (Iv.mem_divPos hu9 (Iv.mem_ofInt 9) (by norm_num [Iv.ofInt, S])))))
  have h2s := Iv.mem_mul (Iv.mem_ofInt 2) hs
  dsimp only [logAtanhPoly]
  refine Iv.mem_pad (r := 1) h2s ?_
  have heq : ((2 : ℤ) : ℝ) * (uR + (uR ^ 2 * uR / (3 : ℤ) + (uR ^ 2 * uR * uR ^ 2 / (5 : ℤ) +
      (uR ^ 2 * uR * uR ^ 2 * uR ^ 2 / (7 : ℤ) + uR ^ 2 * uR * uR ^ 2 * uR ^ 2 * uR ^ 2 / (9 : ℤ))))) =
      2 * (uR + uR ^ 3 / 3 + uR ^ 5 / 5 + uR ^ 7 / 7 + uR ^ 9 / 9) := by push_cast; ring
  rw [heq]
  simpa using log_atanh_bound hu_bd

def logIvFromReduced (r : ℤ × Iv) (x : ℤ) : Iv :=
  if 70000000 ≤ r.2.lo ∧ r.2.hi ≤ 145000000 then
    let u := Iv.divPos (Iv.sub r.2 Iv.one) (Iv.add r.2 Iv.one)
    Iv.add (logAtanhPoly u) (Iv.mul (Iv.ofInt r.1) ln2Iv)
  else
    let y := Iv.pt x
    ⟨(Iv.sub Iv.one (Iv.invPos y)).lo, (Iv.sub y Iv.one).hi⟩

def logIvPt (x : ℤ) : Iv :=
  logIvFromReduced (logReduce 40 0 (Iv.pt x)) x

lemma logIvFromReduced_mem (r : ℤ × Iv) {x : ℤ} (hx : 0 < x)
    (hr : r.2.mem (((x : ℝ) / SR) * (2 : ℝ) ^ (-r.1))) :
    (logIvFromReduced r x).mem (Real.log ((x : ℝ) / SR)) := by
  have hxR : 0 < (x : ℝ) / SR := div_pos (Int.cast_pos.mpr hx) SR_pos
  dsimp only [logIvFromReduced]
  split_ifs with hred
  · set mR : ℝ := ((x : ℝ) / SR) * (2 : ℝ) ^ (-r.1)
    have hm_lo : 7 / 10 ≤ mR := (by rw [le_div_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast hred.1 : (7 / 10 : ℝ) ≤ (r.2.lo : ℝ) / SR).trans hr.1
    have hm_hi : mR ≤ 145 / 100 := hr.2.trans (by rw [div_le_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast hred.2)
    have hm_pos : 0 < mR := by linarith
    set uR : ℝ := (mR - 1) / (mR + 1)
    have hu_bd : |uR| ≤ 1 / 5 := by
      dsimp only [uR]; rw [abs_le]
      constructor
      · rw [le_div_iff₀ (by linarith)]; linarith
      · rw [div_le_iff₀ (by linarith)]; linarith
    have hu_mem : (Iv.divPos (Iv.sub r.2 Iv.one) (Iv.add r.2 Iv.one)).mem uR := by
      refine Iv.mem_divPos (Iv.mem_sub hr Iv.mem_one) (Iv.mem_add hr Iv.mem_one) ?_
      dsimp only [Iv.add, Iv.one, S]; have hlo : 70000000 ≤ r.2.lo := hred.1; omega
    have hlm_eq : (1 + uR) / (1 - uR) = mR := by
      dsimp only [uR]; field_simp [show mR + 1 ≠ 0 by linarith]; ring
    have hlm : (logAtanhPoly (Iv.divPos (Iv.sub r.2 Iv.one) (Iv.add r.2 Iv.one))).mem (Real.log mR) := by
      rw [← hlm_eq]; exact logAtanhPoly_mem hu_mem hu_bd
    have htot := Iv.mem_add hlm (Iv.mem_mul (Iv.mem_ofInt r.1) ln2Iv_mem)
    have hlog_eq : Real.log ((x : ℝ) / SR) = Real.log mR + (r.1 : ℝ) * Real.log 2 := by
      dsimp only [mR]
      rw [Real.log_mul hxR.ne' (zpow_ne_zero _ (by norm_num)), Real.log_zpow]
      push_cast; ring
    rw [hlog_eq]; exact htot
  · have h1 : (Iv.sub Iv.one (Iv.invPos (Iv.pt x))).mem (1 - ((x : ℝ) / SR)⁻¹) :=
      Iv.mem_sub Iv.mem_one (Iv.mem_invPos (Iv.mem_pt x) hx)
    have h2 : (Iv.sub (Iv.pt x) Iv.one).mem ((x : ℝ) / SR - 1) :=
      Iv.mem_sub (Iv.mem_pt x) Iv.mem_one
    have hlo : 1 - ((x : ℝ) / SR)⁻¹ ≤ Real.log ((x : ℝ) / SR) := by
      have := Real.log_le_sub_one_of_pos (inv_pos.mpr hxR)
      rw [Real.log_inv] at this; linarith
    have hhi : Real.log ((x : ℝ) / SR) ≤ (x : ℝ) / SR - 1 := Real.log_le_sub_one_of_pos hxR
    exact ⟨h1.1.trans hlo, hhi.trans h2.2⟩

lemma logIvPt_mem {x : ℤ} (hx : 0 < x) : (logIvPt x).mem (Real.log ((x : ℝ) / SR)) := by
  have h0 : (Iv.pt x).mem (((x : ℝ) / SR) * (2 : ℝ) ^ (-(0 : ℤ))) := by
    have : ((x : ℝ) / SR) * (2 : ℝ) ^ (-(0 : ℤ)) = (x : ℝ) / SR := by simp
    rw [this]; exact Iv.mem_pt x
  exact logIvFromReduced_mem _ hx (logReduce_mem 40 0 (Iv.pt x) h0)

def logIv (A : Iv) : Iv := ⟨(logIvPt A.lo).lo, (logIvPt A.hi).hi⟩

lemma logIv_mem {A : Iv} {x : ℝ} (hx : A.mem x) (hpos : 0 < A.lo) :
    (logIv A).mem (Real.log x) := by
  have hloR : 0 < (A.lo : ℝ) / SR := div_pos (Int.cast_pos.mpr hpos) SR_pos
  have hxR : 0 < x := lt_of_lt_of_le hloR hx.1
  have hhi_int : 0 < A.hi := by
    have : (A.lo : ℝ) ≤ (A.hi : ℝ) := (div_le_div_iff_of_pos_right SR_pos).mp (hx.1.trans hx.2)
    exact lt_of_lt_of_le hpos (Int.cast_le.mp this)
  exact ⟨(logIvPt_mem hpos).1.trans (Real.log_le_log hloR hx.1),
    (Real.log_le_log hxR hx.2).trans (logIvPt_mem hhi_int).2⟩

/-! ### Trigonometric & Hyperbolic Special Function Intervals -/

lemma abs_bound_of_deriv_pow {f f' : ℝ → ℝ} {c : ℝ} {n : ℕ} (_hc : 0 ≤ c)
    (hf0 : f 0 = 0) (hderiv : ∀ t, HasDerivAt f (f' t) t) (hcont : Continuous f')
    (hbd : ∀ t, |f' t| ≤ c * |t| ^ n) (x : ℝ) :
    |f x| ≤ c * |x| ^ (n + 1) / (n + 1) := by
  have hftc : f x = ∫ t in (0 : ℝ)..x, f' t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) (hcont.intervalIntegrable 0 x),
      hf0, sub_zero]
  rw [hftc]
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    have h1 : |∫ t in (0 : ℝ)..x, f' t| ≤ ∫ t in (0 : ℝ)..x, c * t ^ n := by
      refine (intervalIntegral.abs_integral_le_integral_abs hx).trans ?_
      refine intervalIntegral.integral_mono_on hx (hcont.abs.intervalIntegrable 0 x)
        ((by fun_prop : Continuous fun t : ℝ => c * t ^ n).intervalIntegrable 0 x) fun t ht => ?_
      simpa [abs_of_nonneg ht.1] using hbd t
    have h2 : (∫ t in (0 : ℝ)..x, c * t ^ n) = c * x ^ (n + 1) / (n + 1) := by
      rw [intervalIntegral.integral_const_mul, integral_pow]; ring
    linarith
  · push Not at hx
    rw [abs_of_neg hx, intervalIntegral.integral_symm, abs_neg]
    have h1 : |∫ t in x..(0 : ℝ), f' t| ≤ ∫ t in x..(0 : ℝ), c * (-t) ^ n := by
      refine (intervalIntegral.abs_integral_le_integral_abs hx.le).trans ?_
      refine intervalIntegral.integral_mono_on hx.le (hcont.abs.intervalIntegrable x 0)
        ((by fun_prop : Continuous fun t : ℝ => c * (-t) ^ n).intervalIntegrable x 0) fun t ht => ?_
      simpa [abs_of_nonpos ht.2] using hbd t
    have h2 : (∫ t in x..(0 : ℝ), c * (-t) ^ n) = c * (-x) ^ (n + 1) / (n + 1) := by
      have hd : ∀ t ∈ uIcc x (0 : ℝ),
          HasDerivAt (fun s : ℝ => -(c * (-s) ^ (n + 1) / (n + 1))) (c * (-t) ^ n) t := by
        intro t _
        have hneg : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
        have hp := hneg.pow (n + 1)
        have hsc := (hp.const_mul c).div_const ((n : ℝ) + 1) |>.neg
        refine hsc.congr_deriv ?_
        have hne : (n : ℝ) + 1 ≠ 0 := by positivity
        simp only [Nat.add_sub_cancel]; push_cast; field_simp [hne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun t : ℝ => c * (-t) ^ n).intervalIntegrable x 0)]
      simp
    linarith

lemma trig_taylor_bounds (x : ℝ) :
    (|Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040)| ≤ |x| ^ 9 / 362880) ∧
    (|Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320)| ≤ |x| ^ 10 / 3628800) ∧
    (|Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880)| ≤ |x| ^ 11 / 39916800) ∧
    (|Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800)| ≤ |x| ^ 12 / 479001600) := by
  have h0 : ∀ t : ℝ, |Real.cos t| ≤ 1 * |t| ^ 0 := fun t => by simpa using Real.abs_cos_le_one t
  have h1 : ∀ t : ℝ, |Real.sin t| ≤ 1 * |t| ^ 1 := fun t => by simpa using Real.abs_sin_le_abs (x := t)
  have h2 : ∀ t : ℝ, |1 - Real.cos t| ≤ (1 / 2) * |t| ^ 2 := fun t => by
    have := abs_bound_of_deriv_pow (f := fun s => 1 - Real.cos s) (f' := Real.sin) (c := 1) (n := 1)
      zero_le_one (by simp) (fun s => ((hasDerivAt_const s (1 : ℝ)).sub (Real.hasDerivAt_cos s)).congr_deriv (by ring))
      Real.continuous_sin h1 t
    linarith
  have h3 : ∀ t : ℝ, |t - Real.sin t| ≤ (1 / 6) * |t| ^ 3 := fun t => by
    have := abs_bound_of_deriv_pow (f := fun s => s - Real.sin s) (f' := fun s => 1 - Real.cos s) (c := 1 / 2) (n := 2)
      (by norm_num) (by simp) (fun s => (hasDerivAt_id s).sub (Real.hasDerivAt_sin s)) (by fun_prop) h2 t
    linarith
  have h4 : ∀ t : ℝ, |Real.cos t - (1 - t ^ 2 / 2)| ≤ (1 / 24) * |t| ^ 4 := fun t => by
    have := abs_bound_of_deriv_pow (f := fun s => Real.cos s - (1 - s ^ 2 / 2)) (f' := fun s => s - Real.sin s) (c := 1 / 6) (n := 3)
      (by norm_num) (by simp)
      (fun s => ((Real.hasDerivAt_cos s).sub ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2))).congr_deriv (by ring))
      (by fun_prop) h3 t
    linarith
  have h5 : ∀ t : ℝ, |Real.sin t - (t - t ^ 3 / 6)| ≤ (1 / 120) * |t| ^ 5 := fun t => by
    have := abs_bound_of_deriv_pow (f := fun s => Real.sin s - (s - s ^ 3 / 6))
      (f' := fun s => Real.cos s - (1 - s ^ 2 / 2)) (c := 1 / 24) (n := 4)
      (by norm_num) (by simp)
      (fun s => ((Real.hasDerivAt_sin s).sub ((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6))).congr_deriv (by ring))
      (by fun_prop) h4 t
    linarith
  have h6 : ∀ t : ℝ, |(1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t| ≤ (1 / 720) * |t| ^ 6 := fun t => by
    have := abs_bound_of_deriv_pow (f := fun s => (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s)
      (f' := fun s => Real.sin s - (s - s ^ 3 / 6)) (c := 1 / 120) (n := 5)
      (by norm_num) (by simp)
      (fun s => ((((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
        ((hasDerivAt_pow 4 s).div_const 24)).sub (Real.hasDerivAt_cos s)).congr_deriv (by ring))
      (by fun_prop) h5 t
    linarith
  have h7 : ∀ t : ℝ, |(t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t| ≤ (1 / 5040) * |t| ^ 7 := fun t => by
    have := abs_bound_of_deriv_pow (f := fun s => (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s)
      (f' := fun s => (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s) (c := 1 / 720) (n := 6)
      (by norm_num) (by simp)
      (fun s => ((((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
        ((hasDerivAt_pow 5 s).div_const 120)).sub (Real.hasDerivAt_sin s)).congr_deriv (by ring))
      (by fun_prop) h6 t
    linarith
  have h8 : ∀ t : ℝ, |Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)| ≤ (1 / 40320) * |t| ^ 8 := fun t => by
    have := abs_bound_of_deriv_pow (f := fun s => Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720))
      (f' := fun s => (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s) (c := 1 / 5040) (n := 7)
      (by norm_num) (by simp)
      (fun s => ((Real.hasDerivAt_cos s).sub ((((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
        ((hasDerivAt_pow 4 s).div_const 24)).sub ((hasDerivAt_pow 6 s).div_const 720))).congr_deriv (by ring))
      (by fun_prop) h7 t
    linarith
  have h9 : ∀ t : ℝ, |Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)| ≤ (1 / 362880) * |t| ^ 9 := fun t => by
    have := abs_bound_of_deriv_pow (f := fun s => Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040))
      (f' := fun s => Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)) (c := 1 / 40320) (n := 8)
      (by norm_num) (by simp)
      (fun s => ((Real.hasDerivAt_sin s).sub ((((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
        ((hasDerivAt_pow 5 s).div_const 120)).sub ((hasDerivAt_pow 7 s).div_const 5040))).congr_deriv (by ring))
      (by fun_prop) h8 t
    linarith
  have h10 : ∀ t : ℝ, |(1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t| ≤ (1 / 3628800) * |t| ^ 10 := fun t => by
    have := abs_bound_of_deriv_pow (f := fun s => (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320) - Real.cos s)
      (f' := fun s => Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040)) (c := 1 / 362880) (n := 9)
      (by norm_num) (by simp)
      (fun s => ((((((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
        ((hasDerivAt_pow 4 s).div_const 24)).sub ((hasDerivAt_pow 6 s).div_const 720)).add
        ((hasDerivAt_pow 8 s).div_const 40320)).sub (Real.hasDerivAt_cos s)).congr_deriv (by ring))
      (by fun_prop) h9 t
    linarith
  have h11 : ∀ t : ℝ, |(t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t| ≤ (1 / 39916800) * |t| ^ 11 := fun t => by
    have := abs_bound_of_deriv_pow (f := fun s => (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040 + s ^ 9 / 362880) - Real.sin s)
      (f' := fun s => (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320) - Real.cos s) (c := 1 / 3628800) (n := 10)
      (by norm_num) (by simp)
      (fun s => ((((((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
        ((hasDerivAt_pow 5 s).div_const 120)).sub ((hasDerivAt_pow 7 s).div_const 5040)).add
        ((hasDerivAt_pow 9 s).div_const 362880)).sub (Real.hasDerivAt_sin s)).congr_deriv (by ring))
      (by fun_prop) h10 t
    linarith
  have h12 : ∀ t : ℝ, |Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800)| ≤ (1 / 479001600) * |t| ^ 12 := fun t => by
    have := abs_bound_of_deriv_pow (f := fun s => Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320 - s ^ 10 / 3628800))
      (f' := fun s => (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040 + s ^ 9 / 362880) - Real.sin s) (c := 1 / 39916800) (n := 11)
      (by norm_num) (by simp)
      (fun s => ((Real.hasDerivAt_cos s).sub ((((((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
        ((hasDerivAt_pow 4 s).div_const 24)).sub ((hasDerivAt_pow 6 s).div_const 720)).add
        ((hasDerivAt_pow 8 s).div_const 40320)).sub ((hasDerivAt_pow 10 s).div_const 3628800))).congr_deriv (by ring))
      (by fun_prop) h11 t
    linarith
  refine ⟨by linarith [h9 x], by rw [abs_sub_comm]; linarith [h10 x],
    by rw [abs_sub_comm]; linarith [h11 x], by linarith [h12 x]⟩

def sinSmallIv (r : Iv) : Iv :=
  let r2 := Iv.sq r
  let r3 := Iv.mul r r2
  let r5 := Iv.mul r3 r2
  let r7 := Iv.mul r5 r2
  let r9 := Iv.mul r7 r2
  let s := Iv.add (Iv.sub (Iv.add (Iv.sub r (Iv.divPos r3 (Iv.ofInt 6)))
    (Iv.divPos r5 (Iv.ofInt 120))) (Iv.divPos r7 (Iv.ofInt 5040))) (Iv.divPos r9 (Iv.ofInt 362880))
  Iv.pad s 1

def cosSmallIv (r : Iv) : Iv :=
  let r2 := Iv.sq r
  let r4 := Iv.sq r2
  let r6 := Iv.mul r4 r2
  let r8 := Iv.sq r4
  let r10 := Iv.mul r8 r2
  let s := Iv.sub (Iv.add (Iv.sub (Iv.add (Iv.sub Iv.one (Iv.divPos r2 (Iv.ofInt 2)))
    (Iv.divPos r4 (Iv.ofInt 24))) (Iv.divPos r6 (Iv.ofInt 720)))
    (Iv.divPos r8 (Iv.ofInt 40320))) (Iv.divPos r10 (Iv.ofInt 3628800))
  Iv.pad s 1

lemma sinSmallIv_mem {r : Iv} {x : ℝ} (hr : r.mem x) (hx : |x| ≤ 85 / 100) :
    (sinSmallIv r).mem (Real.sin x) := by
  have hr2 := Iv.mem_sq hr
  have hr3 := Iv.mem_mul hr hr2
  have hr5 := Iv.mem_mul hr3 hr2
  have hr7 := Iv.mem_mul hr5 hr2
  have hr9 := Iv.mem_mul hr7 hr2
  have hs := Iv.mem_add (Iv.mem_sub (Iv.mem_add (Iv.mem_sub hr
    (Iv.mem_divPos hr3 (Iv.mem_ofInt 6) (by norm_num [Iv.ofInt, S])))
    (Iv.mem_divPos hr5 (Iv.mem_ofInt 120) (by norm_num [Iv.ofInt, S])))
    (Iv.mem_divPos hr7 (Iv.mem_ofInt 5040) (by norm_num [Iv.ofInt, S])))
    (Iv.mem_divPos hr9 (Iv.mem_ofInt 362880) (by norm_num [Iv.ofInt, S]))
  dsimp only [sinSmallIv]
  refine Iv.mem_pad (r := 1) hs ?_
  have heq : x - x * x ^ 2 / (6 : ℤ) + x * x ^ 2 * x ^ 2 / (120 : ℤ) -
      x * x ^ 2 * x ^ 2 * x ^ 2 / (5040 : ℤ) + x * x ^ 2 * x ^ 2 * x ^ 2 * x ^ 2 / (362880 : ℤ) =
      x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by push_cast; ring
  rw [heq]
  calc |Real.sin x - _| ≤ |x| ^ 11 / 39916800 := (trig_taylor_bounds x).2.2.1
    _ ≤ (85 / 100 : ℝ) ^ 11 / 39916800 := div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx 11) (by norm_num)
    _ ≤ ((1 : ℤ) : ℝ) / SR := by norm_num [SR, S]

lemma cosSmallIv_mem {r : Iv} {x : ℝ} (hr : r.mem x) (hx : |x| ≤ 85 / 100) :
    (cosSmallIv r).mem (Real.cos x) := by
  have hr2 := Iv.mem_sq hr
  have hr4 := Iv.mem_sq hr2
  have hr6 := Iv.mem_mul hr4 hr2
  have hr8 := Iv.mem_sq hr4
  have hr10 := Iv.mul_mem_aux hr8 hr2
  · have hs := Iv.mem_sub (Iv.mem_add (Iv.mem_sub (Iv.mem_add (Iv.mem_sub Iv.mem_one
      (Iv.mem_divPos hr2 (Iv.mem_ofInt 2) (by norm_num [Iv.ofInt, S])))
      (Iv.mem_divPos hr4 (Iv.mem_ofInt 24) (by norm_num [Iv.ofInt, S])))
      (Iv.mem_divPos hr6 (Iv.mem_ofInt 720) (by norm_num [Iv.ofInt, S])))
      (Iv.mem_divPos hr8 (Iv.mem_ofInt 40320) (by norm_num [Iv.ofInt, S])))
      (Iv.mem_divPos hr10 (Iv.mem_ofInt 3628800) (by norm_num [Iv.ofInt, S]))
    dsimp only [cosSmallIv]
    refine Iv.mem_pad (r := 1) hs ?_
    have heq : 1 - x ^ 2 / (2 : ℤ) + (x ^ 2) ^ 2 / (24 : ℤ) - (x ^ 2) ^ 2 * x ^ 2 / (720 : ℤ) +
        ((x ^ 2) ^ 2) ^ 2 / (40320 : ℤ) - ((x ^ 2) ^ 2) ^ 2 * x ^ 2 / (3628800 : ℤ) =
        1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 := by push_cast; ring
    rw [heq]
    calc |Real.cos x - _| ≤ |x| ^ 12 / 479001600 := (trig_taylor_bounds x).2.2.2
      _ ≤ (85 / 100 : ℝ) ^ 12 / 479001600 := div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx 12) (by norm_num)
      _ ≤ ((1 : ℤ) : ℝ) / SR := by norm_num [SR, S]
where
  Iv.mul_mem_aux {A B : Iv} {a b : ℝ} (ha : A.mem a) (hb : B.mem b) := Iv.mem_mul ha hb

def sincosPtIv (x : ℤ) : Iv × Iv :=
  let k := fdiv (x + pi2Iv.lo / 2) pi2Iv.lo
  let r := Iv.sub (Iv.pt x) (Iv.mul (Iv.ofInt k) pi2Iv)
  if -85000000 ≤ r.lo ∧ r.hi ≤ 85000000 then
    let s := sinSmallIv r
    let c := cosSmallIv r
    match k % 4 with
    | 0 => (s, c)
    | 1 => (c, Iv.neg s)
    | 2 => (Iv.neg s, Iv.neg c)
    | _ => (Iv.neg c, s)
  else (⟨-S, S⟩, ⟨-S, S⟩)

lemma sincos_add_int_mul_pi2 (r : ℝ) (k : ℤ) :
    match k % 4 with
    | 0 => Real.sin (r + k * (Real.pi / 2)) = Real.sin r ∧ Real.cos (r + k * (Real.pi / 2)) = Real.cos r
    | 1 => Real.sin (r + k * (Real.pi / 2)) = Real.cos r ∧ Real.cos (r + k * (Real.pi / 2)) = -Real.sin r
    | 2 => Real.sin (r + k * (Real.pi / 2)) = -Real.sin r ∧ Real.cos (r + k * (Real.pi / 2)) = -Real.cos r
    | _ => Real.sin (r + k * (Real.pi / 2)) = -Real.cos r ∧ Real.cos (r + k * (Real.pi / 2)) = Real.sin r := by
  set q : ℤ := k / 4
  set m : ℤ := k % 4
  have hkm : k = 4 * q + m := by have := Int.mul_ediv_add_emod k 4; omega
  have hm0 : 0 ≤ m := Int.emod_nonneg k (by norm_num)
  have hm4 : m < 4 := Int.emod_lt_of_pos k (by norm_num)
  have hper : ∀ θ : ℝ, Real.sin (θ + q * (2 * Real.pi)) = Real.sin θ ∧
      Real.cos (θ + q * (2 * Real.pi)) = Real.cos θ := fun θ =>
    ⟨Real.sin_add_int_mul_two_pi θ q, Real.cos_add_int_mul_two_pi θ q⟩
  have hsplit : r + (k : ℝ) * (Real.pi / 2) = (r + (m : ℝ) * (Real.pi / 2)) + (q : ℝ) * (2 * Real.pi) := by
    rw [hkm]; push_cast; ring
  have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm_cases with h | h | h | h <;> rw [h]
  · simp only [hsplit, h, Int.cast_zero, zero_mul, add_zero]
    exact hper r
  · simp only [hsplit, h, Int.cast_one, one_mul]
    rw [(hper _).1, (hper _).2, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]; exact ⟨rfl, rfl⟩
  · simp only [hsplit, h, Int.cast_ofNat]
    rw [(hper _).1, (hper _).2, show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring,
      Real.sin_add_pi, Real.cos_add_pi]; exact ⟨rfl, rfl⟩
  · simp only [hsplit, h, Int.cast_ofNat]
    rw [(hper _).1, (hper _).2, show r + 3 * (Real.pi / 2) = (r + Real.pi) + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, Real.cos_add_pi, Real.sin_add_pi, neg_neg]
    exact ⟨rfl, rfl⟩

lemma sincosPtIv_mem (x : ℤ) :
    (sincosPtIv x).1.mem (Real.sin ((x : ℝ) / SR)) ∧
    (sincosPtIv x).2.mem (Real.cos ((x : ℝ) / SR)) := by
  set k : ℤ := fdiv (x + pi2Iv.lo / 2) pi2Iv.lo
  set rIv : Iv := Iv.sub (Iv.pt x) (Iv.mul (Iv.ofInt k) pi2Iv)
  set rR : ℝ := (x : ℝ) / SR - (k : ℝ) * (Real.pi / 2)
  have hr : rIv.mem rR := Iv.mem_sub (Iv.mem_pt x) (Iv.mem_mul (Iv.mem_ofInt k) pi2Iv_mem)
  have hx_eq : (x : ℝ) / SR = rR + (k : ℝ) * (Real.pi / 2) := by dsimp only [rR]; ring
  dsimp only [sincosPtIv]
  split_ifs with hred
  · have hr_bd : |rR| ≤ 85 / 100 := by
      rw [abs_le]
      have h1 : -(85 / 100 : ℝ) ≤ (rIv.lo : ℝ) / SR := by
        rw [le_div_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast hred.1
      have h2 : (rIv.hi : ℝ) / SR ≤ 85 / 100 := by
        rw [div_le_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast hred.2
      exact ⟨h1.trans hr.1, hr.2.trans h2⟩
    have hs := sinSmallIv_mem hr hr_bd
    have hc := cosSmallIv_mem hr hr_bd
    have hq := sincos_add_int_mul_pi2 rR k
    rw [hx_eq]
    dsimp only [k] at hq
    have hm_cases : fdiv (x + pi2Iv.lo / 2) pi2Iv.lo % 4 = 0 ∨
        fdiv (x + pi2Iv.lo / 2) pi2Iv.lo % 4 = 1 ∨
        fdiv (x + pi2Iv.lo / 2) pi2Iv.lo % 4 = 2 ∨
        fdiv (x + pi2Iv.lo / 2) pi2Iv.lo % 4 = 3 := by omega
    rcases hm_cases with hm | hm | hm | hm
    · simp only [hm] at hq ⊢; rw [hq.1, hq.2]; exact ⟨hs, hc⟩
    · simp only [hm] at hq ⊢; rw [hq.1, hq.2]; exact ⟨hc, Iv.mem_neg hs⟩
    · simp only [hm] at hq ⊢; rw [hq.1, hq.2]; exact ⟨Iv.mem_neg hs, Iv.mem_neg hc⟩
    · simp only [hm] at hq ⊢; rw [hq.1, hq.2]; exact ⟨Iv.mem_neg hc, hs⟩
  · constructor
    · dsimp only [Iv.mem]; rw [Int.cast_neg, neg_div, div_self SR_ne]; exact ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
    · dsimp only [Iv.mem]; rw [Int.cast_neg, neg_div, div_self SR_ne]; exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

def sincosIv (A : Iv) : Iv × Iv :=
  let mid := fdiv (A.lo + A.hi) 2
  let rad := max (A.hi - mid) (mid - A.lo)
  let (sm, cm) := sincosPtIv mid
  let d : Iv := ⟨A.lo - mid, A.hi - mid⟩
  let err := cdiv (rad * rad) (2 * S)
  let s := Iv.pad (Iv.add sm (Iv.mul d cm)) err
  let c := Iv.pad (Iv.sub cm (Iv.mul d sm)) err
  (⟨max (-S) s.lo, min S s.hi⟩, ⟨max (-S) c.lo, min S c.hi⟩)

def sinIv (A : Iv) : Iv := (sincosIv A).1
def cosIv (A : Iv) : Iv := (sincosIv A).2

lemma sincosIv_mem {A : Iv} {x : ℝ} (hx : A.mem x) :
    (sincosIv A).1.mem (Real.sin x) ∧ (sincosIv A).2.mem (Real.cos x) := by
  set mid : ℤ := fdiv (A.lo + A.hi) 2
  set rad : ℤ := max (A.hi - mid) (mid - A.lo)
  set mR : ℝ := (mid : ℝ) / SR
  set dR : ℝ := x - mR
  have hd_mem : (⟨A.lo - mid, A.hi - mid⟩ : Iv).mem dR := by
    dsimp only [Iv.mem, dR, mR]; push_cast; rw [sub_div, sub_div]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hd_abs : |dR| ≤ (rad : ℝ) / SR := by
    have h1 : |dR| ≤ ((Iv.absMax ⟨A.lo - mid, A.hi - mid⟩ : ℤ) : ℝ) / SR := Iv.mem_absMax hd_mem
    have h2 : Iv.absMax ⟨A.lo - mid, A.hi - mid⟩ = rad := by
      dsimp only [Iv.absMax, rad]; omega
    rwa [h2] at h1
  have herr : dR ^ 2 / 2 ≤ ((cdiv (rad * rad) (2 * S) : ℤ) : ℝ) / SR := by
    have hcl := div_le_cdiv (a := rad * rad) (b := 2 * S) (by norm_num [S])
    refine le_trans ?_ (div_le_div_of_nonneg_right hcl SR_pos.le)
    rw [Int.cast_mul, Int.cast_mul, Int.cast_ofNat]
    have heq : (rad : ℝ) * (rad : ℝ) / (2 * SR) / SR = ((rad : ℝ) / SR) ^ 2 / 2 := by ring
    rw [heq]
    have hsq : dR ^ 2 = |dR| ^ 2 := (sq_abs dR).symm
    rw [hsq]; nlinarith [abs_nonneg dR, hd_abs]
  have hsc := sincosPtIv_mem mid
  have hsin_t : |Real.sin x - (Real.sin mR + dR * Real.cos mR)| ≤ dR ^ 2 / 2 := by
    have h := (Real.sin_add mR dR)
    rw [show x = mR + dR by dsimp only [dR]; ring, h]
    have h1 : Real.sin mR * Real.cos dR + Real.cos mR * Real.sin dR - (Real.sin mR + dR * Real.cos mR) =
        Real.sin mR * (Real.cos dR - 1) + Real.cos mR * (Real.sin dR - dR) := by ring
    rw [h1]
    have hcos_b : |Real.cos dR - 1| ≤ dR ^ 2 / 2 := by
      rw [abs_sub_comm]
      have h := abs_bound_of_deriv_pow (f := fun s => 1 - Real.cos s) (f' := Real.sin) (c := 1) (n := 1)
        zero_le_one (by simp) (fun s => ((hasDerivAt_const s (1 : ℝ)).sub (Real.hasDerivAt_cos s)).congr_deriv (by ring))
        Real.continuous_sin (fun t => by simpa using Real.abs_sin_le_abs (x := t)) dR
      have : |dR| ^ 2 = dR ^ 2 := sq_abs dR
      linarith
    have hsin_b : |Real.sin dR - dR| ≤ |dR| ^ 3 / 6 := by
      rw [abs_sub_comm]
      have h2 : ∀ t : ℝ, |1 - Real.cos t| ≤ (1 / 2) * |t| ^ 2 := fun t => by
        have := abs_bound_of_deriv_pow (f := fun s => 1 - Real.cos s) (f' := Real.sin) (c := 1) (n := 1)
          zero_le_one (by simp) (fun s => ((hasDerivAt_const s (1 : ℝ)).sub (Real.hasDerivAt_cos s)).congr_deriv (by ring))
          Real.continuous_sin (fun u => by simpa using Real.abs_sin_le_abs (x := u)) t
        linarith
      have h := abs_bound_of_deriv_pow (f := fun s => s - Real.sin s) (f' := fun s => 1 - Real.cos s) (c := 1 / 2) (n := 2)
        (by norm_num) (by simp) (fun s => (hasDerivAt_id s).sub (Real.hasDerivAt_sin s)) (by fun_prop) h2 dR
      linarith
    -- Better: use Taylor directly on g(t) = sin(mR + t) - sin mR - t cos mR, |g''(t)| = |sin(mR+t)| <= 1!
    have hg := abs_bound_of_deriv_pow (f := fun t => Real.sin (mR + t) - Real.sin mR - t * Real.cos mR)
      (f' := fun t => Real.cos (mR + t) - Real.cos mR) (c := 1) (n := 1) zero_le_one (by simp)
      (fun t => by
        have h1 : HasDerivAt (fun s => Real.sin (mR + s)) (Real.cos (mR + t)) t := by
          simpa using ((hasDerivAt_id t).const_add mR).sin
        exact ((h1.sub_const (Real.sin mR)).sub ((hasDerivAt_id t).mul_const (Real.cos mR))).congr_deriv (by simp))
      (by fun_prop)
      (fun t => by
        have := abs_bound_of_deriv_pow (f := fun s => Real.cos (mR + s) - Real.cos mR)
          (f' := fun s => -Real.sin (mR + s)) (c := 1) (n := 0) zero_le_one (by simp)
          (fun s => by simpa using (((hasDerivAt_id s).const_add mR).cos.sub_const (Real.cos mR)))
          (by fun_prop) (fun u => by simp [Real.abs_sin_le_one]) t
        simpa using this) dR
    rw [show Real.sin (mR + dR) - Real.sin mR - dR * Real.cos mR =
        Real.sin mR * (Real.cos dR - 1) + Real.cos mR * (Real.sin dR - dR) by rw [Real.sin_add]; ring] at hg
    have : |dR| ^ 2 = dR ^ 2 := sq_abs dR
    linarith
  have hcos_t : |Real.cos x - (Real.cos mR - dR * Real.sin mR)| ≤ dR ^ 2 / 2 := by
    have hg := abs_bound_of_deriv_pow (f := fun t => Real.cos (mR + t) - Real.cos mR + t * Real.sin mR)
      (f' := fun t => -Real.sin (mR + t) + Real.sin mR) (c := 1) (n := 1) zero_le_one (by simp)
      (fun t => by
        have h1 : HasDerivAt (fun s => Real.cos (mR + s)) (-Real.sin (mR + t)) t := by
          simpa using ((hasDerivAt_id t).const_add mR).cos
        exact ((h1.sub_const (Real.cos mR)).add ((hasDerivAt_id t).mul_const (Real.sin mR))).congr_deriv (by simp))
      (by fun_prop)
      (fun t => by
        have := abs_bound_of_deriv_pow (f := fun s => -Real.sin (mR + s) + Real.sin mR)
          (f' := fun s => -Real.cos (mR + s)) (c := 1) (n := 0) zero_le_one (by simp)
          (fun s => by simpa using (((hasDerivAt_id s).const_add mR).sin.neg.add_const (Real.sin mR)))
          (by fun_prop) (fun u => by simp [Real.abs_cos_le_one]) t
        simpa using this) dR
    rw [show x = mR + dR by dsimp only [dR]; ring]
    have hsq : |dR| ^ 2 = dR ^ 2 := sq_abs dR
    have heq : Real.cos (mR + dR) - (Real.cos mR - dR * Real.sin mR) =
        Real.cos (mR + dR) - Real.cos mR + dR * Real.sin mR := by ring
    rw [heq]; linarith
  have hs_pad := Iv.mem_pad (Iv.mem_add hsc.1 (Iv.mem_mul hd_mem hsc.2)) (hsin_t.trans herr)
  have hc_pad := Iv.mem_pad (Iv.mem_sub hsc.2 (Iv.mem_mul hd_mem hsc.1)) (hcos_t.trans herr)
  dsimp only [sincosIv]
  constructor
  · constructor
    · rw [Int.cast_max, max_div_pos SR_pos]
      exact max_le (by rw [Int.cast_neg, neg_div, div_self SR_ne]; exact Real.neg_one_le_sin x) hs_pad.1
    · rw [Int.cast_min, min_div_pos SR_pos]
      exact le_min (by rw [div_self SR_ne]; exact Real.sin_le_one x) hs_pad.2
  · constructor
    · rw [Int.cast_max, max_div_pos SR_pos]
      exact max_le (by rw [Int.cast_neg, neg_div, div_self SR_ne]; exact Real.neg_one_le_cos x) hc_pad.1
    · rw [Int.cast_min, min_div_pos SR_pos]
      exact le_min (by rw [div_self SR_ne]; exact Real.cos_le_one x) hc_pad.2

lemma sinIv_mem {A : Iv} {x : ℝ} (hx : A.mem x) : (sinIv A).mem (Real.sin x) := (sincosIv_mem hx).1
lemma cosIv_mem {A : Iv} {x : ℝ} (hx : A.mem x) : (cosIv A).mem (Real.cos x) := (sincosIv_mem hx).2

/-! ### Smooth Removable-Singularity Functions (`sinc`, `cosq`, `sinhc`, `coshq`, `rlogInv`) -/

noncomputable def sincR (x : ℝ) : ℝ := if x = 0 then 1 else Real.sin x / x
noncomputable def cosqR (x : ℝ) : ℝ := if x = 0 then 1 / 2 else (1 - Real.cos x) / x ^ 2
noncomputable def sinhcR (x : ℝ) : ℝ := if x = 0 then 1 else Real.sinh x / x
noncomputable def coshqR (x : ℝ) : ℝ := if x = 0 then 1 / 2 else (Real.cosh x - 1) / x ^ 2
noncomputable def rlogInvR (r : ℝ) : ℝ := if r = 0 then 0 else r * Real.log (1 / r)

def sincIv (A : Iv) : Iv :=
  if A.absMax ≤ S / 2 then
    let x2 := Iv.sq A
    let x4 := Iv.sq x2
    let x6 := Iv.mul x4 x2
    let s := Iv.sub (Iv.add (Iv.sub Iv.one (Iv.divPos x2 (Iv.ofInt 6)))
      (Iv.divPos x4 (Iv.ofInt 120))) (Iv.divPos x6 (Iv.ofInt 5040))
    Iv.pad s 2
  else if 0 < A.lo then Iv.divPos (sinIv A) A
  else if A.hi < 0 then Iv.divPos (sinIv (Iv.neg A)) (Iv.neg A)
  else ⟨-S, S⟩

def cosqIv (A : Iv) : Iv :=
  if A.absMax ≤ S / 2 then
    let x2 := Iv.sq A
    let x4 := Iv.sq x2
    let x6 := Iv.mul x4 x2
    let s := Iv.sub (Iv.add (Iv.sub ⟨S / 2, S / 2⟩ (Iv.divPos x2 (Iv.ofInt 24)))
      (Iv.divPos x4 (Iv.ofInt 720))) (Iv.divPos x6 (Iv.ofInt 40320))
    Iv.pad s 1
  else if 0 < (Iv.sq A).lo then Iv.divPos (Iv.sub Iv.one (cosIv A)) (Iv.sq A)
  else ⟨0, S / 2⟩

def sinhcSmallIv (A : Iv) : Iv :=
  let x2 := Iv.sq A
  let x4 := Iv.sq x2
  let x6 := Iv.mul x4 x2
  let s := Iv.add (Iv.add (Iv.add Iv.one (Iv.divPos x2 (Iv.ofInt 6)))
    (Iv.divPos x4 (Iv.ofInt 120))) (Iv.divPos x6 (Iv.ofInt 5040))
  ⟨s.lo, s.hi + 3⟩

def sinhcIv (A : Iv) : Iv :=
  if A.absMax ≤ S / 2 then sinhcSmallIv A
  else if 0 < A.lo then Iv.divPos (sinhIv A) A
  else if A.hi < 0 then Iv.divPos (sinhIv (Iv.neg A)) (Iv.neg A)
  else
    let m := A.absMax
    let hi := (Iv.divPos (sinhIv (Iv.pt m)) (Iv.pt m)).hi
    ⟨S, hi⟩

def coshqSmallIv (A : Iv) : Iv :=
  let x2 := Iv.sq A
  let x4 := Iv.sq x2
  let x6 := Iv.mul x4 x2
  let s := Iv.add (Iv.add (Iv.add ⟨S / 2, S / 2⟩ (Iv.divPos x2 (Iv.ofInt 24)))
    (Iv.divPos x4 (Iv.ofInt 720))) (Iv.divPos x6 (Iv.ofInt 40320))
  ⟨s.lo, s.hi + 2⟩

def coshqIv (A : Iv) : Iv :=
  if A.absMax ≤ S / 2 then coshqSmallIv A
  else if 0 < (Iv.sq A).lo then Iv.divPos (Iv.sub (coshIv A) Iv.one) (Iv.sq A)
  else
    let m := A.absMax
    let hi := (Iv.divPos (Iv.sub (coshIv (Iv.pt m)) Iv.one) (Iv.sq (Iv.pt m))).hi
    ⟨S / 2, hi⟩

lemma sincIv_mem {A : Iv} {x : ℝ} (hx : A.mem x) : (sincIv A).mem (sincR x) := by
  dsimp only [sincIv]
  split_ifs with h1 h2 h3
  · have hx_bd : |x| ≤ 1 / 2 := (Iv.mem_absMax hx).trans (by rw [div_le_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast h1)
    have hx2 := Iv.mem_sq hx
    have hx4 := Iv.mem_sq hx2
    have hx6 := Iv.mem_mul hx4 hx2
    have hs := Iv.mem_sub (Iv.mem_add (Iv.mem_sub Iv.mem_one
      (Iv.mem_divPos hx2 (Iv.mem_ofInt 6) (by norm_num [Iv.ofInt, S])))
      (Iv.mem_divPos hx4 (Iv.mem_ofInt 120) (by norm_num [Iv.ofInt, S])))
      (Iv.mem_divPos hx6 (Iv.mem_ofInt 5040) (by norm_num [Iv.ofInt, S]))
    refine Iv.mem_pad (r := 2) hs ?_
    have heq : 1 - x ^ 2 / (6 : ℤ) + (x ^ 2) ^ 2 / (120 : ℤ) - (x ^ 2) ^ 2 * x ^ 2 / (5040 : ℤ) =
        1 - x ^ 2 / 6 + x ^ 4 / 120 - x ^ 6 / 5040 := by push_cast; ring
    rw [heq]
    by_cases hx0 : x = 0
    · subst hx0; simp [sincR, SR, S]; norm_num
    · dsimp only [sincR]; rw [if_neg hx0]
      have hdiv : Real.sin x / x - (1 - x ^ 2 / 6 + x ^ 4 / 120 - x ^ 6 / 5040) =
          (Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040)) / x := by field_simp [hx0]
      rw [hdiv, abs_div]
      have htb := (trig_taylor_bounds x).1
      calc |Real.sin x - _| / |x| ≤ (|x| ^ 9 / 362880) / |x| := div_le_div_of_nonneg_right htb (abs_nonneg x)
        _ = |x| ^ 8 / 362880 := by field_simp [abs_ne_zero.mpr hx0]
        _ ≤ (1 / 2 : ℝ) ^ 8 / 362880 := div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx_bd 8) (by norm_num)
        _ ≤ (2 : ℤ) / SR := by norm_num [SR, S]
  · have hx0 : 0 < x := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr h2) SR_pos) hx.1
    dsimp only [sincR]; rw [if_neg hx0.ne']
    exact Iv.mem_divPos (sinIv_mem hx) hx h2
  · have hx0 : x < 0 := lt_of_le_of_lt hx.2 (div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr h3) SR_pos)
    dsimp only [sincR]; rw [if_neg hx0.ne]
    rw [show Real.sin x / x = Real.sin (-x) / (-x) by rw [Real.sin_neg, neg_div_neg_eq]]
    exact Iv.mem_divPos (sinIv_mem (Iv.mem_neg hx)) (Iv.mem_neg hx) (by dsimp only [Iv.neg]; omega)
  · dsimp only [Iv.mem, sincR]; rw [Int.cast_neg, neg_div, div_self SR_ne]
    split_ifs with hx0
    · norm_num
    · rw [← abs_le, abs_div, div_le_one (abs_pos.mpr hx0)]; exact Real.abs_sin_le_abs

lemma cosqIv_mem {A : Iv} {x : ℝ} (hx : A.mem x) : (cosqIv A).mem (cosqR x) := by
  dsimp only [cosqIv]
  split_ifs with h1 h2
  · have hx_bd : |x| ≤ 1 / 2 := (Iv.mem_absMax hx).trans (by rw [div_le_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast h1)
    have hx2 := Iv.mem_sq hx
    have hx4 := Iv.mem_sq hx2
    have hx6 := Iv.mem_mul hx4 hx2
    have hhalf : (⟨S / 2, S / 2⟩ : Iv).mem (1 / 2 : ℝ) := by dsimp only [Iv.mem]; norm_num [SR, S]
    have hs := Iv.mem_sub (Iv.mem_add (Iv.mem_sub hhalf
      (Iv.mem_divPos hx2 (Iv.mem_ofInt 24) (by norm_num [Iv.ofInt, S])))
      (Iv.mem_divPos hx4 (Iv.mem_ofInt 720) (by norm_num [Iv.ofInt, S])))
      (Iv.mem_divPos hx6 (Iv.mem_ofInt 40320) (by norm_num [Iv.ofInt, S]))
    refine Iv.mem_pad (r := 1) hs ?_
    have heq : (1 / 2 : ℝ) - x ^ 2 / (24 : ℤ) + (x ^ 2) ^ 2 / (720 : ℤ) - (x ^ 2) ^ 2 * x ^ 2 / (40320 : ℤ) =
        1 / 2 - x ^ 2 / 24 + x ^ 4 / 720 - x ^ 6 / 40320 := by push_cast; ring
    rw [heq]
    by_cases hx0 : x = 0
    · subst hx0; simp [cosqR, SR, S]
    · dsimp only [cosqR]; rw [if_neg hx0]
      have hdiv : (1 - Real.cos x) / x ^ 2 - (1 / 2 - x ^ 2 / 24 + x ^ 4 / 720 - x ^ 6 / 40320) =
          -(Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320)) / x ^ 2 := by
        field_simp [hx0]; ring
      rw [hdiv, abs_div, abs_neg, abs_of_pos (sq_pos_of_ne_zero hx0)]
      have htb := (trig_taylor_bounds x).2.1
      rw [show |Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320)| / x ^ 2 =
          |Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320)| / |x| ^ 2 by rw [sq_abs]]
      calc |Real.cos x - _| / |x| ^ 2 ≤ (|x| ^ 10 / 3628800) / |x| ^ 2 := div_le_div_of_nonneg_right htb (sq_nonneg _)
        _ = |x| ^ 8 / 3628800 := by field_simp [abs_ne_zero.mpr hx0]
        _ ≤ (1 / 2 : ℝ) ^ 8 / 3628800 := div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx_bd 8) (by norm_num)
        _ ≤ (1 : ℤ) / SR := by norm_num [SR, S]
  · have hx2 := Iv.mem_sq hx
    have hxsq_pos : 0 < x ^ 2 := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr h2) SR_pos) hx2.1
    have hx0 : x ≠ 0 := by intro h; subst h; norm_num at hxsq_pos
    dsimp only [cosqR]; rw [if_neg hx0]
    exact Iv.mem_divPos (Iv.mem_sub Iv.mem_one (cosIv_mem hx)) hx2 h2
  · dsimp only [Iv.mem, cosqR]; norm_num [SR, S]
    split_ifs with hx0
    · norm_num
    · constructor
      · exact div_nonneg (by linarith [Real.cos_le_one x]) (sq_nonneg x)
      · rw [div_le_iff₀ (sq_pos_of_ne_zero hx0)]
        have h := abs_bound_of_deriv_pow (f := fun s => 1 - Real.cos s) (f' := Real.sin) (c := 1) (n := 1)
          zero_le_one (by simp) (fun s => ((hasDerivAt_const s (1 : ℝ)).sub (Real.hasDerivAt_cos s)).congr_deriv (by ring))
          Real.continuous_sin (fun t => by simpa using Real.abs_sin_le_abs (x := t)) x
        rw [abs_of_nonneg (by linarith [Real.cos_le_one x]), sq_abs] at h; linarith

lemma hyp_taylor_small {x : ℝ} (hx : |x| ≤ 1 / 2) :
    (0 ≤ Real.sinh x / x - (1 + x ^ 2 / 6 + x ^ 4 / 120 + x ^ 6 / 5040) ∧
      Real.sinh x / x - (1 + x ^ 2 / 6 + x ^ 4 / 120 + x ^ 6 / 5040) ≤ 3 / SR ∨ x = 0) ∧
    (0 ≤ (Real.cosh x - 1) / x ^ 2 - (1 / 2 + x ^ 2 / 24 + x ^ 4 / 720 + x ^ 6 / 40320) ∧
      (Real.cosh x - 1) / x ^ 2 - (1 / 2 + x ^ 2 / 24 + x ^ 4 / 720 + x ^ 6 / 40320) ≤ 2 / SR ∨ x = 0) := by
  have hcosh_le2 : ∀ t : ℝ, |t| ≤ 1 / 2 → Real.cosh t ≤ 2 := by
    intro t ht; rw [abs_le] at ht; rw [Real.cosh_eq]
    have he := Real.exp_one_lt_d9
    have h1 : Real.exp t ≤ 2 := by
      have hsq : (Real.exp t) ^ 2 = Real.exp (2 * t) := by rw [← Real.exp_nat_mul]; norm_num
      have hle : Real.exp (2 * t) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
      nlinarith [Real.exp_pos t]
    have h2 : Real.exp (-t) ≤ 2 := by
      have hsq : (Real.exp (-t)) ^ 2 = Real.exp (-2 * t) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hle : Real.exp (-2 * t) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
      nlinarith [Real.exp_pos (-t)]
    linarith
  have h0 : ∀ t : ℝ, |t| ≤ 1 / 2 → |Real.cosh t| ≤ 2 * |t| ^ 0 := fun t ht => by
    rw [abs_of_pos (Real.cosh_pos t), pow_zero, mul_one]; exact hcosh_le2 t ht
  have h1 : ∀ t : ℝ, |t| ≤ 1 / 2 → |Real.sinh t| ≤ 2 * |t| ^ 1 := fun t ht => by
    have := abs_bound_of_deriv_pow_Icc (f := Real.sinh) (f' := Real.cosh) (c := 2) (R := 1 / 2) (n := 0)
      (by norm_num) (by norm_num) (by simp) (fun s _ => Real.hasDerivAt_sinh s) Real.continuous_cosh.continuousOn h0 ht
    simpa using this
  have h2 : ∀ t : ℝ, |t| ≤ 1 / 2 → |Real.cosh t - 1| ≤ 1 * |t| ^ 2 := fun t ht => by
    have := abs_bound_of_deriv_pow_Icc (f := fun s => Real.cosh s - 1) (f' := Real.sinh) (c := 2) (R := 1 / 2) (n := 1)
      (by norm_num) (by norm_num) (by simp) (fun s _ => (Real.hasDerivAt_cosh s).sub_const 1)
      Real.continuous_sinh.continuousOn h1 ht
    linarith
  have h3 : ∀ t : ℝ, |t| ≤ 1 / 2 → |Real.sinh t - t| ≤ (1 / 3) * |t| ^ 3 := fun t ht => by
    have := abs_bound_of_deriv_pow_Icc (f := fun s => Real.sinh s - s) (f' := fun s => Real.cosh s - 1) (c := 1) (R := 1 / 2) (n := 2)
      zero_le_one (by norm_num) (by simp) (fun s _ => (Real.hasDerivAt_sinh s).sub (hasDerivAt_id s))
      (by fun_prop) h2 ht
    linarith
  have h4 : ∀ t : ℝ, |t| ≤ 1 / 2 → |Real.cosh t - (1 + t ^ 2 / 2)| ≤ (1 / 12) * |t| ^ 4 := fun t ht => by
    have := abs_bound_of_deriv_pow_Icc (f := fun s => Real.cosh s - (1 + s ^ 2 / 2))
      (f' := fun s => Real.sinh s - s) (c := 1 / 3) (R := 1 / 2) (n := 3) (by norm_num) (by norm_num) (by simp)
      (fun s _ => ((Real.hasDerivAt_cosh s).sub ((hasDerivAt_const s (1 : ℝ)).add ((hasDerivAt_pow 2 s).div_const 2))).congr_deriv (by ring))
      (by fun_prop) h3 ht
    linarith
  have h5 : ∀ t : ℝ, |t| ≤ 1 / 2 → |Real.sinh t - (t + t ^ 3 / 6)| ≤ (1 / 60) * |t| ^ 5 := fun t ht => by
    have := abs_bound_of_deriv_pow_Icc (f := fun s => Real.sinh s - (s + s ^ 3 / 6))
      (f' := fun s => Real.cosh s - (1 + s ^ 2 / 2)) (c := 1 / 12) (R := 1 / 2) (n := 4) (by norm_num) (by norm_num) (by simp)
      (fun s _ => ((Real.hasDerivAt_sinh s).sub ((hasDerivAt_id s).add ((hasDerivAt_pow 3 s).div_const 6))).congr_deriv (by ring))
      (by fun_prop) h4 ht
    linarith
  have h6 : ∀ t : ℝ, |t| ≤ 1 / 2 → |Real.cosh t - (1 + t ^ 2 / 2 + t ^ 4 / 24)| ≤ (1 / 360) * |t| ^ 6 := fun t ht => by
    have := abs_bound_of_deriv_pow_Icc (f := fun s => Real.cosh s - (1 + s ^ 2 / 2 + s ^ 4 / 24))
      (f' := fun s => Real.sinh s - (s + s ^ 3 / 6)) (c := 1 / 60) (R := 1 / 2) (n := 5) (by norm_num) (by norm_num) (by simp)
      (fun s _ => ((Real.hasDerivAt_cosh s).sub (((hasDerivAt_const s (1 : ℝ)).add ((hasDerivAt_pow 2 s).div_const 2)).add
        ((hasDerivAt_pow 4 s).div_const 24))).congr_deriv (by ring))
      (by fun_prop) h5 ht
    linarith
  have h7 : ∀ t : ℝ, |t| ≤ 1 / 2 → |Real.sinh t - (t + t ^ 3 / 6 + t ^ 5 / 120)| ≤ (1 / 2520) * |t| ^ 7 := fun t ht => by
    have := abs_bound_of_deriv_pow_Icc (f := fun s => Real.sinh s - (s + s ^ 3 / 6 + s ^ 5 / 120))
      (f' := fun s => Real.cosh s - (1 + s ^ 2 / 2 + s ^ 4 / 24)) (c := 1 / 360) (R := 1 / 2) (n := 6) (by norm_num) (by norm_num) (by simp)
      (fun s _ => ((Real.hasDerivAt_sinh s).sub (((hasDerivAt_id s).add ((hasDerivAt_pow 3 s).div_const 6)).add
        ((hasDerivAt_pow 5 s).div_const 120))).congr_deriv (by ring))
      (by fun_prop) h6 ht
    linarith
  have h8 : ∀ t : ℝ, |t| ≤ 1 / 2 → |Real.cosh t - (1 + t ^ 2 / 2 + t ^ 4 / 24 + t ^ 6 / 720)| ≤ (1 / 20160) * |t| ^ 8 := fun t ht => by
    have := abs_bound_of_deriv_pow_Icc (f := fun s => Real.cosh s - (1 + s ^ 2 / 2 + s ^ 4 / 24 + s ^ 6 / 720))
      (f' := fun s => Real.sinh s - (s + s ^ 3 / 6 + s ^ 5 / 120)) (c := 1 / 2520) (R := 1 / 2) (n := 7) (by norm_num) (by norm_num) (by simp)
      (fun s _ => ((Real.hasDerivAt_cosh s).sub ((((hasDerivAt_const s (1 : ℝ)).add ((hasDerivAt_pow 2 s).div_const 2)).add
        ((hasDerivAt_pow 4 s).div_const 24)).add ((hasDerivAt_pow 6 s).div_const 720))).congr_deriv (by ring))
      (by fun_prop) h7 ht
    linarith
  have h9 : ∀ t : ℝ, |t| ≤ 1 / 2 → |Real.sinh t - (t + t ^ 3 / 6 + t ^ 5 / 120 + t ^ 7 / 5040)| ≤ (1 / 181440) * |t| ^ 9 := fun t ht => by
    have := abs_bound_of_deriv_pow_Icc (f := fun s => Real.sinh s - (s + s ^ 3 / 6 + s ^ 5 / 120 + s ^ 7 / 5040))
      (f' := fun s => Real.cosh s - (1 + s ^ 2 / 2 + s ^ 4 / 24 + s ^ 6 / 720)) (c := 1 / 20160) (R := 1 / 2) (n := 8) (by norm_num) (by norm_num) (by simp)
      (fun s _ => ((Real.hasDerivAt_sinh s).sub ((((hasDerivAt_id s).add ((hasDerivAt_pow 3 s).div_const 6)).add
        ((hasDerivAt_pow 5 s).div_const 120)).add ((hasDerivAt_pow 7 s).div_const 5040))).congr_deriv (by ring))
      (by fun_prop) h8 ht
    linarith
  have h10 : ∀ t : ℝ, |t| ≤ 1 / 2 → |Real.cosh t - (1 + t ^ 2 / 2 + t ^ 4 / 24 + t ^ 6 / 720 + t ^ 8 / 40320)| ≤ (1 / 1814400) * |t| ^ 10 := fun t ht => by
    have := abs_bound_of_deriv_pow_Icc (f := fun s => Real.cosh s - (1 + s ^ 2 / 2 + s ^ 4 / 24 + s ^ 6 / 720 + s ^ 8 / 40320))
      (f' := fun s => Real.sinh s - (s + s ^ 3 / 6 + s ^ 5 / 120 + s ^ 7 / 5040)) (c := 1 / 181440) (R := 1 / 2) (n := 9) (by norm_num) (by norm_num) (by simp)
      (fun s _ => ((Real.hasDerivAt_cosh s).sub (((((hasDerivAt_const s (1 : ℝ)).add ((hasDerivAt_pow 2 s).div_const 2)).add
        ((hasDerivAt_pow 4 s).div_const 24)).add ((hasDerivAt_pow 6 s).div_const 720)).add
        ((hasDerivAt_pow 8 s).div_const 40320))).congr_deriv (by ring))
      (by fun_prop) h9 ht
    linarith
  -- Also prove nonnegativity on [0, ∞) (and by evenness on ℝ) by simple induction from cosh ≥ 1!
  have hnn_step : ∀ (f f' : ℝ → ℝ), f 0 = 0 → (∀ t, HasDerivAt f (f' t) t) → (∀ t, 0 ≤ t → 0 ≤ f' t) → ∀ t, 0 ≤ t → 0 ≤ f t := by
    intro f f' hf0 hd hf' t ht
    have hmono : MonotoneOn f (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt).continuousOn
      · exact fun s _ => (hd s).differentiableAt.differentiableWithinAt
      · intro s hs; rw [(hd s).deriv]; exact hf' s (interior_subset hs)
    simpa [hf0] using hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hp1 : ∀ t, 0 ≤ t → 0 ≤ Real.sinh t := hnn_step Real.sinh Real.cosh (by simp) Real.hasDerivAt_sinh (fun t _ => (Real.cosh_pos t).le)
  have hp2 : ∀ t, 0 ≤ t → 0 ≤ Real.cosh t - 1 := hnn_step _ _ (by simp) (fun s => (Real.hasDerivAt_cosh s).sub_const 1) hp1
  have hp3 : ∀ t, 0 ≤ t → 0 ≤ Real.sinh t - t := hnn_step _ _ (by simp) (fun s => (Real.hasDerivAt_sinh s).sub (hasDerivAt_id s)) hp2
  have hp4 : ∀ t, 0 ≤ t → 0 ≤ Real.cosh t - (1 + t ^ 2 / 2) := hnn_step _ _ (by simp)
    (fun s => ((Real.hasDerivAt_cosh s).sub ((hasDerivAt_const s (1 : ℝ)).add ((hasDerivAt_pow 2 s).div_const 2))).congr_deriv (by ring)) hp3
  have hp5 : ∀ t, 0 ≤ t → 0 ≤ Real.sinh t - (t + t ^ 3 / 6) := hnn_step _ _ (by simp)
    (fun s => ((Real.hasDerivAt_sinh s).sub ((hasDerivAt_id s).add ((hasDerivAt_pow 3 s).div_const 6))).congr_deriv (by ring)) hp4
  have hp6 : ∀ t, 0 ≤ t → 0 ≤ Real.cosh t - (1 + t ^ 2 / 2 + t ^ 4 / 24) := hnn_step _ _ (by simp)
    (fun s => ((Real.hasDerivAt_cosh s).sub (((hasDerivAt_const s (1 : ℝ)).add ((hasDerivAt_pow 2 s).div_const 2)).add
      ((hasDerivAt_pow 4 s).div_const 24))).congr_deriv (by ring)) hp5
  have hp7 : ∀ t, 0 ≤ t → 0 ≤ Real.sinh t - (t + t ^ 3 / 6 + t ^ 5 / 120) := hnn_step _ _ (by simp)
    (fun s => ((Real.hasDerivAt_sinh s).sub (((hasDerivAt_id s).add ((hasDerivAt_pow 3 s).div_const 6)).add
      ((hasDerivAt_pow 5 s).div_const 120))).congr_deriv (by ring)) hp6
  have hp8 : ∀ t, 0 ≤ t → 0 ≤ Real.cosh t - (1 + t ^ 2 / 2 + t ^ 4 / 24 + t ^ 6 / 720) := hnn_step _ _ (by simp)
    (fun s => ((Real.hasDerivAt_cosh s).sub ((((hasDerivAt_const s (1 : ℝ)).add ((hasDerivAt_pow 2 s).div_const 2)).add
      ((hasDerivAt_pow 4 s).div_const 24)).add ((hasDerivAt_pow 6 s).div_const 720))).congr_deriv (by ring)) hp7
  have hp9 : ∀ t, 0 ≤ t → 0 ≤ Real.sinh t - (t + t ^ 3 / 6 + t ^ 5 / 120 + t ^ 7 / 5040) := hnn_step _ _ (by simp)
    (fun s => ((Real.hasDerivAt_sinh s).sub ((((hasDerivAt_id s).add ((hasDerivAt_pow 3 s).div_const 6)).add
      ((hasDerivAt_pow 5 s).div_const 120)).add ((hasDerivAt_pow 7 s).div_const 5040))).congr_deriv (by ring)) hp8
  have hp10 : ∀ t, 0 ≤ t → 0 ≤ Real.cosh t - (1 + t ^ 2 / 2 + t ^ 4 / 24 + t ^ 6 / 720 + t ^ 8 / 40320) := hnn_step _ _ (by simp)
    (fun s => ((Real.hasDerivAt_cosh s).sub (((((hasDerivAt_const s (1 : ℝ)).add ((hasDerivAt_pow 2 s).div_const 2)).add
      ((hasDerivAt_pow 4 s).div_const 24)).add ((hasDerivAt_pow 6 s).div_const 720)).add
      ((hasDerivAt_pow 8 s).div_const 40320))).congr_deriv (by ring)) hp9
  by_cases hx0 : x = 0
  · exact ⟨Or.inr hx0, Or.inr hx0⟩
  · constructor
    · left
      have heven : Real.sinh x / x = Real.sinh |x| / |x| := by
        rcases le_or_gt 0 x with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, Real.sinh_neg, neg_div_neg_eq]
      have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      rw [heven, show x ^ 4 = |x| ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs],
        show x ^ 6 = |x| ^ 6 by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, sq_abs], hsq]
      have hax : 0 < |x| := abs_pos.mpr hx0
      have hdiv : Real.sinh |x| / |x| - (1 + |x| ^ 2 / 6 + |x| ^ 4 / 120 + |x| ^ 6 / 5040) =
          (Real.sinh |x| - (|x| + |x| ^ 3 / 6 + |x| ^ 5 / 120 + |x| ^ 7 / 5040)) / |x| := by
        field_simp [hax.ne']
      rw [hdiv]
      refine ⟨div_nonneg (hp9 |x| hax.le) hax.le, ?_⟩
      have hb := h9 |x| (by simpa using hx)
      rw [abs_of_nonneg (hp9 |x| hax.le), abs_abs] at hb
      calc _ ≤ ((1 / 181440) * |x| ^ 9) / |x| := div_le_div_of_nonneg_right hb hax.le
        _ = (1 / 181440) * |x| ^ 8 := by field_simp [hax.ne']
        _ ≤ (1 / 181440) * (1 / 2 : ℝ) ^ 8 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hax.le hx 8) (by norm_num)
        _ ≤ 3 / SR := by norm_num [SR, S]
    · left
      have heven : Real.cosh x = Real.cosh |x| := by
        rcases le_or_gt 0 x with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, Real.cosh_neg]
      have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      rw [heven, show x ^ 4 = |x| ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs],
        show x ^ 6 = |x| ^ 6 by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, sq_abs], hsq]
      have hax : 0 < |x| := abs_pos.mpr hx0
      have hdiv : (Real.cosh |x| - 1) / |x| ^ 2 - (1 / 2 + |x| ^ 2 / 24 + |x| ^ 4 / 720 + |x| ^ 6 / 40320) =
          (Real.cosh |x| - (1 + |x| ^ 2 / 2 + |x| ^ 4 / 24 + |x| ^ 6 / 720 + |x| ^ 8 / 40320)) / |x| ^ 2 := by
        field_simp [hax.ne']; ring
      rw [hdiv]
      refine ⟨div_nonneg (hp10 |x| hax.le) (sq_nonneg _), ?_⟩
      have hb := h10 |x| (by simpa using hx)
      rw [abs_of_nonneg (hp10 |x| hax.le), abs_abs] at hb
      calc _ ≤ ((1 / 1814400) * |x| ^ 10) / |x| ^ 2 := div_le_div_of_nonneg_right hb (sq_nonneg _)
        _ = (1 / 1814400) * |x| ^ 8 := by field_simp [hax.ne']
        _ ≤ (1 / 1814400) * (1 / 2 : ℝ) ^ 8 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hax.le hx 8) (by norm_num)
        _ ≤ 2 / SR := by norm_num [SR, S]

lemma continuousWithinAt_Ici_of_gt {f : ℝ → ℝ} {a : ℝ} (h : Tendsto f (𝓝[>] a) (𝓝 (f a))) :
    ContinuousWithinAt f (Ici a) a := by
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  rw [Metric.tendsto_nhdsWithin_nhds] at h
  obtain ⟨δ, hδ, hmap⟩ := h ε hε
  refine ⟨δ, hδ, fun x hx hdist => ?_⟩
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hlt
  · simpa using hε
  · exact hmap hlt hdist

lemma sinhcR_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : sinhcR a ≤ sinhcR b := by
  have hmono : MonotoneOn sinhcR (Ici 0) := by
    have hcont : ContinuousOn sinhcR (Ici 0) := by
      intro x hx
      by_cases hx0 : x = 0
      · subst x
        have hlim : Tendsto (fun t : ℝ => Real.sinh t / t) (𝓝[>] 0) (𝓝 1) := by
          have hd := (Real.hasDerivAt_sinh 0).tendsto_slope_zero_right
          simpa [Real.sinh_zero, smul_eq_mul, inv_mul_eq_div] using hd
        have hlim' : Tendsto sinhcR (𝓝[>] 0) (𝓝 (sinhcR 0)) := by
          rw [show sinhcR 0 = 1 by simp [sinhcR]]
          refine hlim.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); simp [sinhcR, ht.ne']
        exact continuousWithinAt_Ici_of_gt hlim'
      · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
        have hev : sinhcR =ᶠ[𝓝 x] fun t => Real.sinh t / t := by
          filter_upwards [Ioi_mem_nhds hpos] with t (ht : 0 < t); simp [sinhcR, ht.ne']
        exact ((Real.continuous_sinh.continuousAt.div continuousAt_id hpos.ne').congr hev.symm).continuousWithinAt
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
    · intro x hx
      have hx0 : 0 < x := by simp only [interior_Ici, Set.mem_Ioi] at hx; exact hx
      have hev : sinhcR =ᶠ[𝓝 x] fun t => Real.sinh t / t := by
        filter_upwards [Ioi_mem_nhds hx0] with t (ht : 0 < t); simp [sinhcR, ht.ne']
      exact (((Real.hasDerivAt_sinh x).div (hasDerivAt_id x) hx0.ne').congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 < x := by simp only [interior_Ici, Set.mem_Ioi] at hx; exact hx
      have hev : sinhcR =ᶠ[𝓝 x] fun t => Real.sinh t / t := by
        filter_upwards [Ioi_mem_nhds hx0] with t (ht : 0 < t); simp [sinhcR, ht.ne']
      have hd : HasDerivAt sinhcR ((x * Real.cosh x - Real.sinh x) / x ^ 2) x :=
        (((Real.hasDerivAt_sinh x).div (hasDerivAt_id x) hx0.ne').congr_deriv (by simp only [id_eq]; ring)).congr_of_eventuallyEq hev
      rw [hd.deriv]
      refine div_nonneg ?_ (sq_nonneg x)
      have hm : MonotoneOn (fun t : ℝ => t * Real.cosh t - Real.sinh t) (Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
          (fun t _ => (((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t)).differentiableAt.differentiableWithinAt)
        intro t ht
        have hd2 : HasDerivAt (fun s => s * Real.cosh s - Real.sinh s) (t * Real.sinh t) t :=
          (((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t)).congr_deriv (by simp only [id_eq]; ring)
        change 0 ≤ deriv (fun s => s * Real.cosh s - Real.sinh s) t
        rw [hd2.deriv]
        have ht0 : 0 ≤ t := interior_subset ht
        exact mul_nonneg ht0 (Real.sinh_nonneg_iff.mpr ht0)
      simpa using hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx0.le) hx0.le
  exact hmono (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr (ha.trans hab)) hab

lemma coshqR_eq_half_sinhc_sq (x : ℝ) : coshqR x = (1 / 2) * (sinhcR (x / 2)) ^ 2 := by
  by_cases hx0 : x = 0
  · subst hx0; simp [coshqR, sinhcR]
  · have hx2 : x / 2 ≠ 0 := div_ne_zero hx0 (by norm_num)
    dsimp only [coshqR, sinhcR]; rw [if_neg hx0, if_neg hx2]
    have hch : Real.cosh x - 1 = 2 * (Real.sinh (x / 2)) ^ 2 := by
      rw [Real.cosh_eq, Real.sinh_eq]
      have he1 : Real.exp (x / 2) ^ 2 = Real.exp x := by rw [← Real.exp_nat_mul]; congr 1; ring
      have he2 : Real.exp (-(x / 2)) ^ 2 = Real.exp (-x) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have he3 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [sq_nonneg (Real.exp (x / 2) - Real.exp (-(x / 2)))]
    rw [hch]; field_simp [hx0]

lemma coshqR_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : coshqR a ≤ coshqR b := by
  rw [coshqR_eq_half_sinhc_sq, coshqR_eq_half_sinhc_sq]
  have h1 : 1 ≤ sinhcR (a / 2) := by simpa [sinhcR] using sinhcR_mono le_rfl (by linarith : (0 : ℝ) ≤ a / 2)
  have h2 : sinhcR (a / 2) ≤ sinhcR (b / 2) := sinhcR_mono (by linarith) (by linarith)
  nlinarith

lemma sinhcR_abs (x : ℝ) : sinhcR |x| = sinhcR x := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h]; dsimp only [sinhcR]
    rw [if_neg (by linarith), if_neg h.ne, Real.sinh_neg, neg_div_neg_eq]

lemma coshqR_abs (x : ℝ) : coshqR |x| = coshqR x := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h]; dsimp only [coshqR]
    rw [if_neg (by linarith), if_neg h.ne, Real.cosh_neg, neg_sq]

lemma sinhcIv_mem {A : Iv} {x : ℝ} (hx : A.mem x) : (sinhcIv A).mem (sinhcR x) := by
  dsimp only [sinhcIv]
  split_ifs with h1 h2 h3
  · have hx_bd : |x| ≤ 1 / 2 := (Iv.mem_absMax hx).trans (by rw [div_le_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast h1)
    have hx2 := Iv.mem_sq hx
    have hx4 := Iv.mem_sq hx2
    have hx6 := Iv.mem_mul hx4 hx2
    have hs := Iv.mem_add (Iv.mem_add (Iv.mem_add Iv.mem_one
      (Iv.mem_divPos hx2 (Iv.mem_ofInt 6) (by norm_num [Iv.ofInt, S])))
      (Iv.mem_divPos hx4 (Iv.mem_ofInt 120) (by norm_num [Iv.ofInt, S])))
      (Iv.mem_divPos hx6 (Iv.mem_ofInt 5040) (by norm_num [Iv.ofInt, S]))
    have heq : 1 + x ^ 2 / (6 : ℤ) + (x ^ 2) ^ 2 / (120 : ℤ) + (x ^ 2) ^ 2 * x ^ 2 / (5040 : ℤ) =
        1 + x ^ 2 / 6 + x ^ 4 / 120 + x ^ 6 / 5040 := by push_cast; ring
    dsimp only [sinhcSmallIv, Iv.mem] at hs ⊢
    rw [heq] at hs
    rw [Int.cast_add, add_div, Int.cast_ofNat]
    by_cases hx0 : x = 0
    · subst hx0; dsimp only [sinhcR]; rw [if_pos rfl]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero] at hs
      exact ⟨hs.1, by linarith [hs.2, div_nonneg (by norm_num : (0 : ℝ) ≤ 3) SR_pos.le]⟩
    · dsimp only [sinhcR]; rw [if_neg hx0]
      have ht := (hyp_taylor_small hx_bd).1.resolve_right hx0
      exact ⟨hs.1.trans (by linarith [ht.1]), by linarith [hs.2, ht.2]⟩
  · have hx0 : 0 < x := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr h2) SR_pos) hx.1
    dsimp only [sinhcR]; rw [if_neg hx0.ne']
    exact Iv.mem_divPos (sinhIv_mem hx) hx h2
  · have hx0 : x < 0 := lt_of_le_of_lt hx.2 (div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr h3) SR_pos)
    dsimp only [sinhcR]; rw [if_neg hx0.ne]
    rw [show Real.sinh x / x = Real.sinh (-x) / (-x) by rw [Real.sinh_neg, neg_div_neg_eq]]
    exact Iv.mem_divPos (sinhIv_mem (Iv.mem_neg hx)) (Iv.mem_neg hx) (by dsimp only [Iv.neg]; omega)
  · have hm_pos : 0 < A.absMax := by dsimp only [S] at h1; omega
    have hmR_pos : 0 < (A.absMax : ℝ) / SR := div_pos (Int.cast_pos.mpr hm_pos) SR_pos
    have hlo : 1 ≤ sinhcR x := by rw [← sinhcR_abs]; simpa [sinhcR] using sinhcR_mono le_rfl (abs_nonneg x)
    have hhi : sinhcR x ≤ sinhcR ((A.absMax : ℝ) / SR) := by
      rw [← sinhcR_abs]; exact sinhcR_mono (abs_nonneg x) (Iv.mem_absMax hx)
    have hdiv := Iv.mem_divPos (sinhIv_mem (Iv.mem_pt A.absMax)) (Iv.mem_pt A.absMax) hm_pos
    dsimp only [sinhcR] at hhi; rw [if_neg hmR_pos.ne'] at hhi
    dsimp only [Iv.mem]; rw [div_self SR_ne]
    exact ⟨hlo, hhi.trans hdiv.2⟩

lemma coshqIv_mem {A : Iv} {x : ℝ} (hx : A.mem x) : (coshqIv A).mem (coshqR x) := by
  dsimp only [coshqIv]
  split_ifs with h1 h2
  · have hx_bd : |x| ≤ 1 / 2 := (Iv.mem_absMax hx).trans (by rw [div_le_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast h1)
    have hx2 := Iv.mem_sq hx
    have hx4 := Iv.mem_sq hx2
    have hx6 := Iv.mem_mul hx4 hx2
    have hhalf : (⟨S / 2, S / 2⟩ : Iv).mem (1 / 2 : ℝ) := by dsimp only [Iv.mem]; norm_num [SR, S]
    have hs := Iv.mem_add (Iv.mem_add (Iv.mem_add hhalf
      (Iv.mem_divPos hx2 (Iv.mem_ofInt 24) (by norm_num [Iv.ofInt, S])))
      (Iv.mem_divPos hx4 (Iv.mem_ofInt 720) (by norm_num [Iv.ofInt, S])))
      (Iv.mem_divPos hx6 (Iv.mem_ofInt 40320) (by norm_num [Iv.ofInt, S]))
    have heq : (1 / 2 : ℝ) + x ^ 2 / (24 : ℤ) + (x ^ 2) ^ 2 / (720 : ℤ) + (x ^ 2) ^ 2 * x ^ 2 / (40320 : ℤ) =
        1 / 2 + x ^ 2 / 24 + x ^ 4 / 720 + x ^ 6 / 40320 := by push_cast; ring
    dsimp only [coshqSmallIv, Iv.mem] at hs ⊢
    rw [heq] at hs
    rw [Int.cast_add, add_div, Int.cast_ofNat]
    by_cases hx0 : x = 0
    · subst hx0; dsimp only [coshqR]; rw [if_pos rfl]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero] at hs
      exact ⟨hs.1, by linarith [hs.2, div_nonneg (by norm_num : (0 : ℝ) ≤ 2) SR_pos.le]⟩
    · dsimp only [coshqR]; rw [if_neg hx0]
      have ht := (hyp_taylor_small hx_bd).2.resolve_right hx0
      exact ⟨hs.1.trans (by linarith [ht.1]), by linarith [hs.2, ht.2]⟩
  · have hx2 := Iv.mem_sq hx
    have hxsq_pos : 0 < x ^ 2 := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr h2) SR_pos) hx2.1
    have hx0 : x ≠ 0 := by intro h; subst h; norm_num at hxsq_pos
    dsimp only [coshqR]; rw [if_neg hx0]
    exact Iv.mem_divPos (Iv.mem_sub (coshIv_mem hx) Iv.mem_one) hx2 h2
  · have hm_gt : 50000000 < A.absMax := by dsimp only [S] at h1; omega
    have hm_pos : 0 < A.absMax := by omega
    have hmR_pos : 0 < (A.absMax : ℝ) / SR := div_pos (Int.cast_pos.mpr hm_pos) SR_pos
    have hsq_pos : 0 < (Iv.sq (Iv.pt A.absMax)).lo := by
      dsimp only [Iv.sq, Iv.pt, fdiv]
      rw [if_pos hm_pos.le]
      have hge : S ≤ A.absMax * A.absMax := by dsimp only [S]; nlinarith
      have hdiv := Int.mul_ediv_add_emod (A.absMax * A.absMax) S
      have hrem := Int.emod_lt_of_pos (A.absMax * A.absMax) (by norm_num [S] : (0 : ℤ) < S)
      nlinarith [show (0 : ℤ) < S by norm_num [S]]
    have hlo : 1 / 2 ≤ coshqR x := by rw [← coshqR_abs]; simpa [coshqR] using coshqR_mono le_rfl (abs_nonneg x)
    have hhi : coshqR x ≤ coshqR ((A.absMax : ℝ) / SR) := by
      rw [← coshqR_abs]; exact coshqR_mono (abs_nonneg x) (Iv.mem_absMax hx)
    have hdiv := Iv.mem_divPos (Iv.mem_sub (coshIv_mem (Iv.mem_pt A.absMax)) Iv.mem_one)
      (Iv.mem_sq (Iv.mem_pt A.absMax)) hsq_pos
    dsimp only [coshqR] at hhi; rw [if_neg hmR_pos.ne'] at hhi
    dsimp only [Iv.mem]
    exact ⟨by norm_num [SR, S]; exact hlo, hhi.trans hdiv.2⟩

/-! ### `rlogInv` (`r * log(1/r)` on `[0, ∞)`) -/

def rlogInvPtIv (x : ℤ) : Iv :=
  if x ≤ 0 then Iv.zero
  else Iv.mul (Iv.pt x) (Iv.neg (logIvPt x))

def rlogInvIv (A : Iv) : Iv :=
  let e0 := rlogInvPtIv A.lo
  let e1 := rlogInvPtIv A.hi
  let lo := min e0.lo e1.lo
  let hi := max e0.hi e1.hi
  let hi' := if A.lo ≤ eInvIv.hi ∧ eInvIv.lo ≤ A.hi then max hi eInvIv.hi else hi
  ⟨lo, hi'⟩

lemma rlogInvPtIv_mem {x : ℤ} (hx : 0 ≤ x) : (rlogInvPtIv x).mem (rlogInvR ((x : ℝ) / SR)) := by
  dsimp only [rlogInvPtIv]
  split_ifs with h0
  · have hx0 : x = 0 := by omega
    subst hx0; simpa [rlogInvR] using Iv.mem_zero
  · have hpos : 0 < x := by omega
    have hxR : (x : ℝ) / SR ≠ 0 := (div_pos (Int.cast_pos.mpr hpos) SR_pos).ne'
    dsimp only [rlogInvR]; rw [if_neg hxR, one_div, Real.log_inv]
    exact Iv.mem_mul (Iv.mem_pt x) (Iv.mem_neg (logIvPt_mem hpos))

lemma rlogInvR_mono_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.exp (-1)) :
    rlogInvR a ≤ rlogInvR b := by
  have hmono : MonotoneOn rlogInvR (Icc 0 (Real.exp (-1))) := by
    have hcont : ContinuousOn rlogInvR (Icc 0 (Real.exp (-1))) := by
      intro x hx
      by_cases hx0 : x = 0
      · subst x
        have hlim : Tendsto (fun t : ℝ => t * Real.log (1 / t)) (𝓝[>] 0) (𝓝 0) := by
          have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
            (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
          refine h1.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          simp only [Function.comp_apply, pow_one, neg_neg, Real.exp_log ht, one_div, Real.log_inv]
          ring
        have hlim' : Tendsto rlogInvR (𝓝[>] 0) (𝓝 (rlogInvR 0)) := by
          rw [show rlogInvR 0 = 0 by simp [rlogInvR]]
          refine hlim.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); simp [rlogInvR, ht.ne']
        exact (continuousWithinAt_Ici_of_gt hlim').mono Set.Icc_subset_Ici_self
      · have hpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
        have hev : rlogInvR =ᶠ[𝓝 x] fun t => t * Real.log (1 / t) := by
          filter_upwards [Ioi_mem_nhds hpos] with t (ht : 0 < t); simp [rlogInvR, ht.ne']
        have h1x : 1 / x ≠ 0 := one_div_ne_zero hpos.ne'
        exact ((by fun_prop : ContinuousAt (fun t : ℝ => t * Real.log (1 / t)) x).congr hev.symm).continuousWithinAt
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont
    · intro x hx
      rw [interior_Icc] at hx
      have hev : rlogInvR =ᶠ[𝓝 x] fun t => -(t * Real.log t) := by
        filter_upwards [Ioi_mem_nhds hx.1] with t (ht : 0 < t); simp [rlogInvR, ht.ne', one_div, Real.log_inv]
      exact (((hasDerivAt_id x).mul (Real.hasDerivAt_log hx.1.ne')).neg.congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hev : rlogInvR =ᶠ[𝓝 x] fun t => -(t * Real.log t) := by
        filter_upwards [Ioi_mem_nhds hx.1] with t (ht : 0 < t); simp [rlogInvR, ht.ne', one_div, Real.log_inv]
      have hd : HasDerivAt rlogInvR (-(Real.log x + 1)) x :=
        (((hasDerivAt_id x).mul (Real.hasDerivAt_log hx.1.ne')).neg.congr_deriv
          (by simp only [id_eq]; field_simp [hx.1.ne'])).congr_of_eventuallyEq hev
      rw [hd.deriv]
      have hlog : Real.log x ≤ -1 := by
        rw [Real.log_le_iff_le_exp hx.1]; exact hx.2.le
      linarith
  exact hmono ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab

lemma rlogInvR_anti_ge {a b : ℝ} (ha : Real.exp (-1) ≤ a) (hab : a ≤ b) :
    rlogInvR b ≤ rlogInvR a := by
  have hanti : AntitoneOn rlogInvR (Ici (Real.exp (-1))) := by
    have hcont : ContinuousOn rlogInvR (Ici (Real.exp (-1))) := by
      intro x hx
      have hpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
      have hev : rlogInvR =ᶠ[𝓝 x] fun t => -(t * Real.log t) := by
        filter_upwards [Ioi_mem_nhds hpos] with t (ht : 0 < t); simp [rlogInvR, ht.ne', one_div, Real.log_inv]
      exact (((continuousAt_id.mul (Real.continuousAt_log hpos.ne')).neg).congr hev.symm).continuousWithinAt
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hcont
    · intro x hx
      have hpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) (interior_subset hx)
      have hev : rlogInvR =ᶠ[𝓝 x] fun t => -(t * Real.log t) := by
        filter_upwards [Ioi_mem_nhds hpos] with t (ht : 0 < t); simp [rlogInvR, ht.ne', one_div, Real.log_inv]
      exact (((hasDerivAt_id x).mul (Real.hasDerivAt_log hpos.ne')).neg.congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : Real.exp (-1) ≤ x := interior_subset hx
      have hpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx'
      have hev : rlogInvR =ᶠ[𝓝 x] fun t => -(t * Real.log t) := by
        filter_upwards [Ioi_mem_nhds hpos] with t (ht : 0 < t); simp [rlogInvR, ht.ne', one_div, Real.log_inv]
      have hd : HasDerivAt rlogInvR (-(Real.log x + 1)) x :=
        (((hasDerivAt_id x).mul (Real.hasDerivAt_log hpos.ne')).neg.congr_deriv
          (by simp only [id_eq]; field_simp [hpos.ne'])).congr_of_eventuallyEq hev
      rw [hd.deriv]
      have hlog : -1 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hpos]; exact hx'
      linarith
  exact hanti ha (ha.trans hab) hab

lemma rlogInvIv_mem {A : Iv} {r : ℝ} (hr : A.mem r) (hnn : 0 ≤ A.lo) :
    (rlogInvIv A).mem (rlogInvR r) := by
  have hlo0 : 0 ≤ (A.lo : ℝ) / SR := div_nonneg (by exact_mod_cast hnn) SR_pos.le
  have hhi_int : 0 ≤ A.hi := by
    have : (A.lo : ℝ) ≤ (A.hi : ℝ) := (div_le_div_iff_of_pos_right SR_pos).mp (hr.1.trans hr.2)
    exact hnn.trans (Int.cast_le.mp this)
  have he0 := rlogInvPtIv_mem hnn
  have he1 := rlogInvPtIv_mem hhi_int
  have hmax : rlogInvR (Real.exp (-1)) = Real.exp (-1) := by
    dsimp only [rlogInvR]; rw [if_neg (Real.exp_pos _).ne', one_div, Real.log_inv, Real.log_exp]; ring
  dsimp only [rlogInvIv, Iv.mem]
  constructor
  · rw [Int.cast_min, min_div_pos SR_pos]
    rcases le_total r (Real.exp (-1)) with hle | hge
    · exact (min_le_left _ _).trans (he0.1.trans (rlogInvR_mono_le hlo0 hr.1 hle))
    · exact (min_le_right _ _).trans (he1.1.trans (rlogInvR_anti_ge hge hr.2))
  · split_ifs with hstrad
    · rw [Int.cast_max, Int.cast_max, max_div_pos SR_pos, max_div_pos SR_pos]
      have hle_e : rlogInvR r ≤ Real.exp (-1) := by
        rw [← hmax]
        rcases le_total r (Real.exp (-1)) with hle | hge
        · exact rlogInvR_mono_le (hlo0.trans hr.1) hle le_rfl
        · exact rlogInvR_anti_ge le_rfl hge
      exact (hle_e.trans eInvIv_mem.2).trans (le_max_right _ _)
    · rw [Int.cast_max, max_div_pos SR_pos]
      have hnot : (A.hi : ℝ) / SR < Real.exp (-1) ∨ Real.exp (-1) < (A.lo : ℝ) / SR := by
        by_contra hcon; push Not at hcon
        have h1 : (A.lo : ℝ) / SR ≤ (eInvIv.hi : ℝ) / SR := hcon.2.trans eInvIv_mem.2
        have h2 : (eInvIv.lo : ℝ) / SR ≤ (A.hi : ℝ) / SR := eInvIv_mem.1.trans hcon.1
        have h1' : A.lo ≤ eInvIv.hi := Int.cast_le.mp ((div_le_div_iff_of_pos_right SR_pos).mp h1)
        have h2' : eInvIv.lo ≤ A.hi := Int.cast_le.mp ((div_le_div_iff_of_pos_right SR_pos).mp h2)
        exact hstrad ⟨h1', h2'⟩
      rcases hnot with hlt | hgt
      · exact ((rlogInvR_mono_le (hlo0.trans hr.1) hr.2 hlt.le).trans he1.2).trans (le_max_right _ _)
      · exact ((rlogInvR_anti_ge hgt.le hr.1).trans he0.2).trans (le_max_left _ _)

/-! ### Exact-Weight Gamma-Log Certification (`I_gamma 2` and `J_gamma 3`) -/

def P2ExpIv (a : ℤ) : Iv :=
  let ai := Iv.pt a
  let p := Iv.add (Iv.sq ai) (Iv.add (Iv.mul (Iv.ofInt 2) ai) (Iv.ofInt 2))
  Iv.mul p (expIvPt (-a))

def P3ExpIv (a : ℤ) : Iv :=
  let ai := Iv.pt a
  let a2 := Iv.sq ai
  let a3 := Iv.mul a2 ai
  let p := Iv.add a3 (Iv.add (Iv.mul (Iv.ofInt 3) a2) (Iv.add (Iv.mul (Iv.ofInt 6) ai) (Iv.ofInt 6)))
  Iv.mul p (expIvPt (-a))

lemma P2ExpIv_mem (a : ℤ) :
    (P2ExpIv a).mem ((((a : ℝ) / SR) ^ 2 + 2 * ((a : ℝ) / SR) + 2) * Real.exp (-((a : ℝ) / SR))) := by
  have h1 := Iv.mem_add (Iv.mem_sq (Iv.mem_pt a))
    (Iv.mem_add (Iv.mem_mul (Iv.mem_ofInt 2) (Iv.mem_pt a)) (Iv.mem_ofInt 2))
  have h2 : (expIvPt (-a)).mem (Real.exp (-((a : ℝ) / SR))) := by
    have := expIvPt_mem (-a); push_cast at this; rwa [neg_div] at this
  have h3 := Iv.mem_mul h1 h2
  dsimp only [P2ExpIv]
  convert h3 using 1; push_cast; ring

lemma P3ExpIv_mem (a : ℤ) :
    (P3ExpIv a).mem ((((a : ℝ) / SR) ^ 3 + 3 * ((a : ℝ) / SR) ^ 2 + 6 * ((a : ℝ) / SR) + 6) *
      Real.exp (-((a : ℝ) / SR))) := by
  have ha := Iv.mem_pt a
  have ha2 := Iv.mem_sq ha
  have ha3 := Iv.mem_mul ha2 ha
  have h1 := Iv.mem_add ha3 (Iv.mem_add (Iv.mem_mul (Iv.mem_ofInt 3) ha2)
    (Iv.mem_add (Iv.mem_mul (Iv.mem_ofInt 6) ha) (Iv.mem_ofInt 6)))
  have h2 : (expIvPt (-a)).mem (Real.exp (-((a : ℝ) / SR))) := by
    have := expIvPt_mem (-a); push_cast at this; rwa [neg_div] at this
  have h3 := Iv.mem_mul h1 h2
  dsimp only [P3ExpIv]
  convert h3 using 1; push_cast; ring

lemma integral_u2_exp_Icc (a b : ℝ) :
    (∫ u in a..b, u ^ 2 * Real.exp (-u)) =
      (a ^ 2 + 2 * a + 2) * Real.exp (-a) - (b ^ 2 + 2 * b + 2) * Real.exp (-b) := by
  have hd : ∀ u ∈ uIcc a b,
      HasDerivAt (fun x : ℝ => -(x ^ 2 + 2 * x + 2) * Real.exp (-x)) (u ^ 2 * Real.exp (-u)) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 + 2 * x + 2)) (-(2 * u + 2)) u :=
      (((hasDerivAt_pow 2 u).add ((hasDerivAt_id u).const_mul 2)).add_const 2).neg.congr_deriv (by ring)
    have h2 : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-u) * (-1)) u := by
      simpa using (hasDerivAt_id u).neg.exp
    exact (h1.mul h2).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x : ℝ => x ^ 2 * Real.exp (-x)).intervalIntegrable a b)]
  ring

lemma integral_u3_exp_Icc (a b : ℝ) :
    (∫ u in a..b, u ^ 3 * Real.exp (-u)) =
      (a ^ 3 + 3 * a ^ 2 + 6 * a + 6) * Real.exp (-a) -
      (b ^ 3 + 3 * b ^ 2 + 6 * b + 6) * Real.exp (-b) := by
  have hd : ∀ u ∈ uIcc a b,
      HasDerivAt (fun x : ℝ => -(x ^ 3 + 3 * x ^ 2 + 6 * x + 6) * Real.exp (-x)) (u ^ 3 * Real.exp (-u)) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 3 + 3 * x ^ 2 + 6 * x + 6)) (-(3 * u ^ 2 + 6 * u + 6)) u :=
      ((((hasDerivAt_pow 3 u).add ((hasDerivAt_pow 2 u).const_mul 3)).add
        ((hasDerivAt_id u).const_mul 6)).add_const 6).neg.congr_deriv (by ring)
    have h2 : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-u) * (-1)) u := by
      simpa using (hasDerivAt_id u).neg.exp
    exact (h1.mul h2).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x : ℝ => x ^ 3 * Real.exp (-x)).intervalIntegrable a b)]
  ring

lemma Iv.mem_of_bounds_mul {W L : Iv} {w I : ℝ} (hw : W.mem w)
    (hL : L.lo ≤ L.hi)
    (hlo : w * ((L.lo : ℝ) / SR) ≤ I) (hhi : I ≤ w * ((L.hi : ℝ) / SR)) :
    (Iv.mul W L).mem I := by
  have hL_le : (L.lo : ℝ) / SR ≤ (L.hi : ℝ) / SR :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr hL) SR_pos.le
  have hm1 := Iv.mem_mul hw (show L.mem ((L.lo : ℝ) / SR) from ⟨le_rfl, hL_le⟩)
  have hm2 := Iv.mem_mul hw (show L.mem ((L.hi : ℝ) / SR) from ⟨hL_le, le_rfl⟩)
  exact ⟨hm1.1.trans hlo, hhi.trans hm2.2⟩

lemma Iv.lo_le_hi_of_mem {A : Iv} {x : ℝ} (hx : A.mem x) : A.lo ≤ A.hi :=
  Int.cast_le.mp ((div_le_div_iff_of_pos_right SR_pos).mp (hx.1.trans hx.2))

def sumI2Panels : ℕ → ℤ → ℤ → ℤ → ℤ → Iv → ℤ × Iv
  | 0, cur, _, _, _, acc => (cur, acc)
  | n + 1, cur, hi, num, den, acc =>
    if cur ≥ hi then (cur, acc)
    else
      let nxt := min hi (max (cur + 1) (fdiv (cur * num) den))
      let w := Iv.sub (P2ExpIv cur) (P2ExpIv nxt)
      let l := logIv ⟨cur, nxt⟩
      sumI2Panels n nxt hi num den (Iv.add acc (Iv.mul w l))

def sumJ3Panels : ℕ → ℤ → ℤ → ℤ → ℤ → Iv → ℤ × Iv
  | 0, cur, _, _, _, acc => (cur, acc)
  | n + 1, cur, hi, num, den, acc =>
    if cur ≥ hi then (cur, acc)
    else
      let nxt := min hi (max (cur + 1) (fdiv (cur * num) den))
      let w := Iv.sub (P3ExpIv cur) (P3ExpIv nxt)
      let l2 := Iv.sq (logIv ⟨cur, nxt⟩)
      sumJ3Panels n nxt hi num den (Iv.add acc (Iv.mul w l2))

lemma sumI2Panels_mem (fuel : ℕ) (cur hi num den : ℤ) (acc : Iv) (base : ℝ)
    (hcur : 0 < cur) (hle : cur ≤ hi) (hacc : acc.mem base) :
    let res := sumI2Panels fuel cur hi num den acc
    cur ≤ res.1 ∧ res.1 ≤ hi ∧
    res.2.mem (base + ∫ u in ((cur : ℝ) / SR)..((res.1 : ℝ) / SR), u ^ 2 * Real.log u * Real.exp (-u)) := by
  induction fuel generalizing cur acc base with
  | zero =>
    refine ⟨le_rfl, hle, ?_⟩
    simpa [sumI2Panels] using hacc
  | succ n ih =>
    dsimp only [sumI2Panels]
    split_ifs with hge
    · refine ⟨le_rfl, hle, ?_⟩
      simpa using hacc
    · set nxt : ℤ := min hi (max (cur + 1) (fdiv (cur * num) den))
      have hcur_lt : cur < nxt := by dsimp only [nxt]; omega
      have hnxt_le : nxt ≤ hi := min_le_left _ _
      have hnxt_pos : 0 < nxt := lt_trans hcur hcur_lt
      set aR : ℝ := (cur : ℝ) / SR
      set bR : ℝ := (nxt : ℝ) / SR
      have haR_pos : 0 < aR := div_pos (Int.cast_pos.mpr hcur) SR_pos
      have habR : aR ≤ bR := div_le_div_of_nonneg_right (Int.cast_le.mpr hcur_lt.le) SR_pos.le
      have hw_mem : (Iv.sub (P2ExpIv cur) (P2ExpIv nxt)).mem (∫ u in aR..bR, u ^ 2 * Real.exp (-u)) := by
        rw [integral_u2_exp_Icc]
        exact Iv.mem_sub (P2ExpIv_mem cur) (P2ExpIv_mem nxt)
      have hl_mem : ∀ u ∈ Icc aR bR, (logIv ⟨cur, nxt⟩).mem (Real.log u) :=
        fun u hu => logIv_mem (A := ⟨cur, nxt⟩) ⟨hu.1, hu.2⟩ hcur
      have hl_valid : (logIv ⟨cur, nxt⟩).lo ≤ (logIv ⟨cur, nxt⟩).hi :=
        Iv.lo_le_hi_of_mem (hl_mem aR ⟨le_rfl, habR⟩)
      have hcont_w : ContinuousOn (fun u : ℝ => u ^ 2 * Real.exp (-u)) (uIcc aR bR) := by fun_prop
      have hcont_f : ContinuousOn (fun u : ℝ => u ^ 2 * Real.log u * Real.exp (-u)) (uIcc aR bR) := by
        rw [uIcc_of_le habR]
        refine ((continuousOn_id.pow 2).mul (ContinuousOn.log continuousOn_id (fun u hu => (lt_of_lt_of_le haR_pos hu.1).ne'))).mul
          (Real.continuous_exp.comp continuous_neg).continuousOn
      have hpanel_lo : (∫ u in aR..bR, u ^ 2 * Real.exp (-u)) * (((logIv ⟨cur, nxt⟩).lo : ℝ) / SR) ≤
          ∫ u in aR..bR, u ^ 2 * Real.log u * Real.exp (-u) := by
        have h := intervalIntegral.integral_mono_on habR
          ((hcont_w.intervalIntegrable (μ := volume)).mul_const (((logIv ⟨cur, nxt⟩).lo : ℝ) / SR))
          (hcont_f.intervalIntegrable (μ := volume)) fun u hu => by
            have h1 := (hl_mem u hu).1
            have hnn : 0 ≤ u ^ 2 * Real.exp (-u) := mul_nonneg (sq_nonneg u) (Real.exp_pos _).le
            have h2 := mul_le_mul_of_nonneg_left h1 hnn
            linarith
        simpa [intervalIntegral.integral_mul_const] using h
      have hpanel_hi : (∫ u in aR..bR, u ^ 2 * Real.log u * Real.exp (-u)) ≤
          (∫ u in aR..bR, u ^ 2 * Real.exp (-u)) * (((logIv ⟨cur, nxt⟩).hi : ℝ) / SR) := by
        have h := intervalIntegral.integral_mono_on habR (hcont_f.intervalIntegrable (μ := volume))
          ((hcont_w.intervalIntegrable (μ := volume)).mul_const (((logIv ⟨cur, nxt⟩).hi : ℝ) / SR)) fun u hu => by
            have h1 := (hl_mem u hu).2
            have hnn : 0 ≤ u ^ 2 * Real.exp (-u) := mul_nonneg (sq_nonneg u) (Real.exp_pos _).le
            have h2 := mul_le_mul_of_nonneg_left h1 hnn
            linarith
        simpa [intervalIntegral.integral_mul_const] using h
      have hpanel_mem := Iv.mem_of_bounds_mul hw_mem hl_valid hpanel_lo hpanel_hi
      set acc' : Iv := Iv.add acc (Iv.mul (Iv.sub (P2ExpIv cur) (P2ExpIv nxt)) (logIv ⟨cur, nxt⟩))
      have hacc' : acc'.mem (base + ∫ u in aR..bR, u ^ 2 * Real.log u * Real.exp (-u)) := Iv.mem_add hacc hpanel_mem
      obtain ⟨h1, h2, h3⟩ := ih nxt acc' (base + ∫ u in aR..bR, u ^ 2 * Real.log u * Real.exp (-u)) hnxt_pos hnxt_le hacc'
      refine ⟨hcur_lt.le.trans h1, h2, ?_⟩
      have hcont_tot : ContinuousOn (fun u : ℝ => u ^ 2 * Real.log u * Real.exp (-u))
          (Icc aR (((sumI2Panels n nxt hi num den acc').1 : ℝ) / SR)) := by
        refine ((continuousOn_id.pow 2).mul (ContinuousOn.log continuousOn_id (fun u hu => (lt_of_lt_of_le haR_pos hu.1).ne'))).mul
          (Real.continuous_exp.comp continuous_neg).continuousOn
      have hbcR : bR ≤ ((sumI2Panels n nxt hi num den acc').1 : ℝ) / SR :=
        div_le_div_of_nonneg_right (Int.cast_le.mpr h1) SR_pos.le
      have hjoin := intervalIntegral.integral_add_adjacent_intervals
        ((hcont_tot.mono (by rw [uIcc_of_le habR]; exact Icc_subset_Icc_right hbcR)).intervalIntegrable (μ := volume))
        ((hcont_tot.mono (by rw [uIcc_of_le hbcR]; exact Icc_subset_Icc_left habR)).intervalIntegrable (μ := volume))
      rw [add_assoc, hjoin] at h3
      exact h3

lemma sumJ3Panels_mem (fuel : ℕ) (cur hi num den : ℤ) (acc : Iv) (base : ℝ)
    (hcur : 0 < cur) (hle : cur ≤ hi) (hacc : acc.mem base) :
    let res := sumJ3Panels fuel cur hi num den acc
    cur ≤ res.1 ∧ res.1 ≤ hi ∧
    res.2.mem (base + ∫ u in ((cur : ℝ) / SR)..((res.1 : ℝ) / SR), u ^ 3 * (Real.log u) ^ 2 * Real.exp (-u)) := by
  induction fuel generalizing cur acc base with
  | zero =>
    refine ⟨le_rfl, hle, ?_⟩
    simpa [sumJ3Panels] using hacc
  | succ n ih =>
    dsimp only [sumJ3Panels]
    split_ifs with hge
    · refine ⟨le_rfl, hle, ?_⟩
      simpa using hacc
    · set nxt : ℤ := min hi (max (cur + 1) (fdiv (cur * num) den))
      have hcur_lt : cur < nxt := by dsimp only [nxt]; omega
      have hnxt_le : nxt ≤ hi := min_le_left _ _
      have hnxt_pos : 0 < nxt := lt_trans hcur hcur_lt
      set aR : ℝ := (cur : ℝ) / SR
      set bR : ℝ := (nxt : ℝ) / SR
      have haR_pos : 0 < aR := div_pos (Int.cast_pos.mpr hcur) SR_pos
      have habR : aR ≤ bR := div_le_div_of_nonneg_right (Int.cast_le.mpr hcur_lt.le) SR_pos.le
      have hw_mem : (Iv.sub (P3ExpIv cur) (P3ExpIv nxt)).mem (∫ u in aR..bR, u ^ 3 * Real.exp (-u)) := by
        rw [integral_u3_exp_Icc]
        exact Iv.mem_sub (P3ExpIv_mem cur) (P3ExpIv_mem nxt)
      have hl2_mem : ∀ u ∈ Icc aR bR, (Iv.sq (logIv ⟨cur, nxt⟩)).mem ((Real.log u) ^ 2) :=
        fun u hu => Iv.mem_sq (logIv_mem (A := ⟨cur, nxt⟩) ⟨hu.1, hu.2⟩ hcur)
      have hl2_valid : (Iv.sq (logIv ⟨cur, nxt⟩)).lo ≤ (Iv.sq (logIv ⟨cur, nxt⟩)).hi :=
        Iv.lo_le_hi_of_mem (hl2_mem aR ⟨le_rfl, habR⟩)
      have hcont_w : ContinuousOn (fun u : ℝ => u ^ 3 * Real.exp (-u)) (uIcc aR bR) := by fun_prop
      have hcont_f : ContinuousOn (fun u : ℝ => u ^ 3 * (Real.log u) ^ 2 * Real.exp (-u)) (uIcc aR bR) := by
        rw [uIcc_of_le habR]
        refine ((continuousOn_id.pow 3).mul ((ContinuousOn.log continuousOn_id (fun u hu => (lt_of_lt_of_le haR_pos hu.1).ne')).pow 2)).mul
          (Real.continuous_exp.comp continuous_neg).continuousOn
      have hpanel_lo : (∫ u in aR..bR, u ^ 3 * Real.exp (-u)) * (((Iv.sq (logIv ⟨cur, nxt⟩)).lo : ℝ) / SR) ≤
          ∫ u in aR..bR, u ^ 3 * (Real.log u) ^ 2 * Real.exp (-u) := by
        have h := intervalIntegral.integral_mono_on habR
          ((hcont_w.intervalIntegrable (μ := volume)).mul_const (((Iv.sq (logIv ⟨cur, nxt⟩)).lo : ℝ) / SR))
          (hcont_f.intervalIntegrable (μ := volume)) fun u hu => by
            have h1 := (hl2_mem u hu).1
            have hnn : 0 ≤ u ^ 3 * Real.exp (-u) := mul_nonneg (pow_nonneg (le_trans haR_pos.le hu.1) 3) (Real.exp_pos _).le
            have h2 := mul_le_mul_of_nonneg_left h1 hnn
            linarith
        simpa [intervalIntegral.integral_mul_const] using h
      have hpanel_hi : (∫ u in aR..bR, u ^ 3 * (Real.log u) ^ 2 * Real.exp (-u)) ≤
          (∫ u in aR..bR, u ^ 3 * Real.exp (-u)) * (((Iv.sq (logIv ⟨cur, nxt⟩)).hi : ℝ) / SR) := by
        have h := intervalIntegral.integral_mono_on habR (hcont_f.intervalIntegrable (μ := volume))
          ((hcont_w.intervalIntegrable (μ := volume)).mul_const (((Iv.sq (logIv ⟨cur, nxt⟩)).hi : ℝ) / SR)) fun u hu => by
            have h1 := (hl2_mem u hu).2
            have hnn : 0 ≤ u ^ 3 * Real.exp (-u) := mul_nonneg (pow_nonneg (le_trans haR_pos.le hu.1) 3) (Real.exp_pos _).le
            have h2 := mul_le_mul_of_nonneg_left h1 hnn
            linarith
        simpa [intervalIntegral.integral_mul_const] using h
      have hpanel_mem := Iv.mem_of_bounds_mul hw_mem hl2_valid hpanel_lo hpanel_hi
      set acc' : Iv := Iv.add acc (Iv.mul (Iv.sub (P3ExpIv cur) (P3ExpIv nxt)) (Iv.sq (logIv ⟨cur, nxt⟩)))
      have hacc' : acc'.mem (base + ∫ u in aR..bR, u ^ 3 * (Real.log u) ^ 2 * Real.exp (-u)) := Iv.mem_add hacc hpanel_mem
      obtain ⟨h1, h2, h3⟩ := ih nxt acc' (base + ∫ u in aR..bR, u ^ 3 * (Real.log u) ^ 2 * Real.exp (-u)) hnxt_pos hnxt_le hacc'
      refine ⟨hcur_lt.le.trans h1, h2, ?_⟩
      have hcont_tot : ContinuousOn (fun u : ℝ => u ^ 3 * (Real.log u) ^ 2 * Real.exp (-u))
          (Icc aR (((sumJ3Panels n nxt hi num den acc').1 : ℝ) / SR)) := by
        refine ((continuousOn_id.pow 3).mul ((ContinuousOn.log continuousOn_id (fun u hu => (lt_of_lt_of_le haR_pos hu.1).ne')).pow 2)).mul
          (Real.continuous_exp.comp continuous_neg).continuousOn
      have hbcR : bR ≤ ((sumJ3Panels n nxt hi num den acc').1 : ℝ) / SR :=
        div_le_div_of_nonneg_right (Int.cast_le.mpr h1) SR_pos.le
      have hjoin := intervalIntegral.integral_add_adjacent_intervals
        ((hcont_tot.mono (by rw [uIcc_of_le habR]; exact Icc_subset_Icc_right hbcR)).intervalIntegrable (μ := volume))
        ((hcont_tot.mono (by rw [uIcc_of_le hbcR]; exact Icc_subset_Icc_left habR)).intervalIntegrable (μ := volume))
      rw [add_assoc, hjoin] at h3
      exact h3

def certI2Check : Bool :=
  let res := sumI2Panels 140 25000000 1200000000 1033 1000 ⟨-900000, 1500000⟩
  decide (res.1 = 1200000000 ∧ 180000000 ≤ res.2.lo ∧ res.2.hi ≤ 190000000)

def certJ3Check : Bool :=
  let res := sumJ3Panels 60 25000000 1400000000 110 100 ⟨0, 3300000⟩
  decide (res.1 = 1400000000 ∧ res.2.hi ≤ 1220000000)

theorem certI2_ok : certI2Check = true := by decide +kernel
theorem certJ3_ok : certJ3Check = true := by decide +kernel

/-! ### Head/Tail Bridges for Certified `I_gamma 2` and `J_gamma 3` -/

lemma x_mul_neg_log_le_inv_exp {u : ℝ} (hu : 0 < u) :
    u * (-Real.log u) ≤ Real.exp (-1) := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-1)) hu)
  rw [Real.log_div (Real.exp_pos (-1)).ne' hu.ne', Real.log_exp] at h1
  have h2 : -Real.log u ≤ Real.exp (-1) / u := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hu.le
  rwa [mul_div_cancel₀ _ hu.ne'] at h3

lemma integral_pow_mul_log_Ioc0 {n : ℕ} (hn : 2 ≤ n) {b : ℝ} (hb : 0 < b) :
    (∫ u in Ioc (0 : ℝ) b, u ^ n * Real.log u) =
      b ^ (n + 1) / ((n : ℝ) + 1) * (Real.log b - 1 / ((n : ℝ) + 1)) := by
  set G : ℝ → ℝ := fun u => if u ≤ 0 then 0 else u ^ (n + 1) / ((n : ℝ) + 1) * (Real.log u - 1 / ((n : ℝ) + 1))
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) b, HasDerivAt G (u ^ n * Real.log u) u := by
    intro u hu
    rw [uIcc_of_le hb.le] at hu
    rcases eq_or_lt_of_le hu.1 with rfl | hpos
    · have h0 : G 0 = 0 := by simp [G]
      have hzero : (0 : ℝ) ^ n * Real.log 0 = 0 := by simp [zero_pow (by omega : n ≠ 0)]
      rw [hzero, hasDerivAt_iff_tendsto_slope_zero]
      refine squeeze_zero_norm' (a := fun t : ℝ => 2 * |t|) ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))] with t ht
        simp only [zero_add, h0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
        by_cases hle : t ≤ 0
        · simp only [G, if_pos hle, abs_zero, mul_zero]; positivity
        · push Not at hle
          simp only [G, if_neg (not_le.mpr hle)]
          have ht1 : t < 1 := ht.2
          have ht_pow : t ^ (n + 1) = t ^ (n - 2) * t * t * t := by
            rw [mul_assoc, mul_assoc, ← pow_two, show t * t ^ 2 = t ^ 3 by ring, ← pow_add]
            congr 1; omega
          have ht_pow_le : t ^ (n - 2) ≤ 1 := pow_le_one₀ hle.le ht1.le
          have hlog_bd : t * |Real.log t - 1 / ((n : ℝ) + 1)| ≤ 2 := by
            have h1 : |Real.log t - 1 / ((n : ℝ) + 1)| ≤ -Real.log t + 1 / ((n : ℝ) + 1) := by
              have hln : Real.log t ≤ 0 := Real.log_nonpos hle.le ht1.le
              have hinv : 0 < 1 / ((n : ℝ) + 1) := by positivity
              rw [abs_of_nonpos (by linarith)]; linarith
            have he1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
            have h2 := x_mul_neg_log_le_inv_exp hle
            have h3 : t * (1 / ((n : ℝ) + 1)) ≤ 1 := by
              have : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) hn1.le
              nlinarith
            nlinarith
          have h_eq : |t|⁻¹ * |t ^ (n + 1) / ((n : ℝ) + 1) * (Real.log t - 1 / ((n : ℝ) + 1))| =
              t ^ (n - 2) * (t / ((n : ℝ) + 1)) * (t * |Real.log t - 1 / ((n : ℝ) + 1)|) := by
            rw [abs_of_pos hle, abs_mul, abs_div, abs_of_pos (pow_pos hle _), abs_of_pos hn1, ht_pow]
            field_simp [hle.ne', hn1.ne']
          rw [h_eq, abs_of_pos hle]
          have hdiv_le : t / ((n : ℝ) + 1) ≤ t := div_le_self hle.le (by linarith)
          have hprod1 : t ^ (n - 2) * (t / ((n : ℝ) + 1)) ≤ t := by nlinarith [div_nonneg hle.le hn1.le]
          nlinarith [mul_nonneg hle.le (abs_nonneg (Real.log t - 1 / ((n : ℝ) + 1)))]
      · simpa using ((continuous_abs.const_mul (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    · have hev : G =ᶠ[𝓝 u] fun x => x ^ (n + 1) / ((n : ℝ) + 1) * (Real.log x - 1 / ((n : ℝ) + 1)) := by
        filter_upwards [Ioi_mem_nhds hpos] with x (hx : 0 < x)
        simp [G, not_le.mpr hx]
      have hd1 : HasDerivAt (fun x : ℝ => x ^ (n + 1) / ((n : ℝ) + 1)) (u ^ n) u := by
        refine ((hasDerivAt_pow (n + 1) u).div_const ((n : ℝ) + 1)).congr_deriv ?_
        simp only [Nat.add_sub_cancel]; push_cast; field_simp [hn1.ne']
      have hd2 : HasDerivAt (fun x : ℝ => Real.log x - 1 / ((n : ℝ) + 1)) u⁻¹ u :=
        (Real.hasDerivAt_log hpos.ne').sub_const _
      refine (hd1.mul hd2).congr_of_eventuallyEq hev |>.congr_deriv ?_
      rw [pow_succ]; field_simp [hpos.ne', hn1.ne']; ring
  have hint : IntervalIntegrable (fun u : ℝ => u ^ n * Real.log u) volume 0 b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le]
    have hbd : IntegrableOn (fun _ : ℝ => b ^ (n - 1) * (Real.exp (-1) + b * |Real.log b| + b)) (Ioc (0 : ℝ) b) :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    refine hbd.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      intro u hu
      have hu0 : u ≠ 0 := hu.1.ne'
      exact (by fun_prop : ContinuousAt (fun x : ℝ => x ^ n * Real.log x) u).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hu.1 n)]
      have hupow : u ^ n = u ^ (n - 1) * u := by
        rw [← pow_succ]; congr 1; omega
      have hule : u ^ (n - 1) ≤ b ^ (n - 1) := pow_le_pow_left₀ hu.1.le hu.2 (n - 1)
      have hlog : u * |Real.log u| ≤ Real.exp (-1) + b * |Real.log b| + b := by
        rcases le_or_gt u 1 with h1 | h1
        · rw [abs_of_nonpos (Real.log_nonpos hu.1.le h1)]
          linarith [x_mul_neg_log_le_inv_exp hu.1, mul_nonneg hb.le (abs_nonneg (Real.log b))]
        · rw [abs_of_nonneg (Real.log_nonneg h1.le)]
          have hlb := Real.log_le_log hu.1 hu.2
          have hb1 : 1 < b := lt_of_lt_of_le h1 hu.2
          rw [abs_of_nonneg (Real.log_nonneg hb1.le)]
          nlinarith [hu.1, hu.2, Real.exp_pos (-1), Real.log_nonneg h1.le]
      rw [hupow, mul_assoc]
      have hu0 : 0 ≤ u := hu.1.le
      exact mul_le_mul hule hlog (by positivity) (by positivity)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_of_le hb.le] at hftc
  simpa [G, not_le.mpr hb] using hftc

lemma integrableOn_pow_exp_neg_iv (m : ℕ) :
    IntegrableOn (fun u : ℝ => u ^ m * Real.exp (-u)) (Ioi 0) := by
  have hb : IntegrableOn (fun u : ℝ => ((m.factorial : ℝ) / (1 / 2 : ℝ) ^ m) * Real.exp (-(1 / 2 : ℝ) * u)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul _
  refine hb.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  have hpow := Real.pow_div_factorial_le_exp (u / 2) (by positivity) m
  have hfac : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h1 : (u / 2) ^ m ≤ (m.factorial : ℝ) * Real.exp (u / 2) := (div_le_iff₀ hfac).mp hpow |>.trans_eq (by ring)
  have h2 : u ^ m ≤ ((m.factorial : ℝ) / (1 / 2 : ℝ) ^ m) * Real.exp (u / 2) := by
    rw [div_pow] at h1
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have : (1 / 2 : ℝ) ^ m = ((2 : ℝ) ^ m)⁻¹ := by rw [one_div, inv_pow]
    rw [this, div_inv_eq_mul]
    have := (div_le_iff₀ h2m).mp h1
    linarith
  calc u ^ m * Real.exp (-u) ≤ ((m.factorial : ℝ) / (1 / 2 : ℝ) ^ m * Real.exp (u / 2)) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = ((m.factorial : ℝ) / (1 / 2 : ℝ) ^ m) * Real.exp (-(1 / 2 : ℝ) * u) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

lemma integral_pow3_exp_Ioi_iv (a : ℝ) (ha : 0 ≤ a) :
    (∫ u in Ioi a, u ^ 3 * Real.exp (-u)) = (a ^ 3 + 3 * a ^ 2 + 6 * a + 6) * Real.exp (-a) := by
  have hderiv : ∀ u ∈ Ioi a,
      HasDerivAt (fun x => -(x ^ 3 + 3 * x ^ 2 + 6 * x + 6) * Real.exp (-x)) (u ^ 3 * Real.exp (-u)) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 3 + 3 * x ^ 2 + 6 * x + 6)) (-(3 * u ^ 2 + 6 * u + 6)) u :=
      ((((hasDerivAt_pow 3 u).add ((hasDerivAt_pow 2 u).const_mul 3)).add
        ((hasDerivAt_id u).const_mul 6)).add_const 6).neg.congr_deriv (by ring)
    have h2 : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-u) * (-1)) u := by
      simpa using (hasDerivAt_id u).neg.exp
    exact (h1.mul h2).congr_deriv (by ring)
  have hcont : ContinuousWithinAt (fun x : ℝ => -(x ^ 3 + 3 * x ^ 2 + 6 * x + 6) * Real.exp (-x)) (Ici a) a :=
    (by fun_prop : Continuous fun x : ℝ => -(x ^ 3 + 3 * x ^ 2 + 6 * x + 6) * Real.exp (-x)).continuousWithinAt
  have htop : Tendsto (fun x : ℝ => -(x ^ 3 + 3 * x ^ 2 + 6 * x + 6) * Real.exp (-x)) atTop (𝓝 0) := by
    have h0 := Real.tendsto_exp_neg_atTop_nhds_zero
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have h3 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3
    have hcomb := (((h3.add (h2.const_mul 3)).add (h1.const_mul 6)).add (h0.const_mul 6)).neg
    simp only [add_zero, mul_zero, neg_zero] at hcomb
    exact hcomb.congr fun x => by ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    ((integrableOn_pow_exp_neg_iv 3).mono_set (Ioi_subset_Ioi ha)) htop
  linarith

lemma integral_pow5_exp_Ioi_iv (a : ℝ) (ha : 0 ≤ a) :
    (∫ u in Ioi a, u ^ 5 * Real.exp (-u)) =
      (a ^ 5 + 5 * a ^ 4 + 20 * a ^ 3 + 60 * a ^ 2 + 120 * a + 120) * Real.exp (-a) := by
  have hderiv : ∀ u ∈ Ioi a,
      HasDerivAt (fun x => -(x ^ 5 + 5 * x ^ 4 + 20 * x ^ 3 + 60 * x ^ 2 + 120 * x + 120) * Real.exp (-x))
        (u ^ 5 * Real.exp (-u)) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 5 + 5 * x ^ 4 + 20 * x ^ 3 + 60 * x ^ 2 + 120 * x + 120))
        (-(5 * u ^ 4 + 20 * u ^ 3 + 60 * u ^ 2 + 120 * u + 120)) u :=
      ((((((hasDerivAt_pow 5 u).add ((hasDerivAt_pow 4 u).const_mul 5)).add
        ((hasDerivAt_pow 3 u).const_mul 20)).add ((hasDerivAt_pow 2 u).const_mul 60)).add
        ((hasDerivAt_id u).const_mul 120)).add_const 120).neg.congr_deriv (by ring)
    have h2 : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-u) * (-1)) u := by
      simpa using (hasDerivAt_id u).neg.exp
    exact (h1.mul h2).congr_deriv (by ring)
  have hcont : ContinuousWithinAt
      (fun x : ℝ => -(x ^ 5 + 5 * x ^ 4 + 20 * x ^ 3 + 60 * x ^ 2 + 120 * x + 120) * Real.exp (-x)) (Ici a) a :=
    (by fun_prop : Continuous fun x : ℝ => -(x ^ 5 + 5 * x ^ 4 + 20 * x ^ 3 + 60 * x ^ 2 + 120 * x + 120) * Real.exp (-x)).continuousWithinAt
  have htop : Tendsto
      (fun x : ℝ => -(x ^ 5 + 5 * x ^ 4 + 20 * x ^ 3 + 60 * x ^ 2 + 120 * x + 120) * Real.exp (-x)) atTop (𝓝 0) := by
    have h0 := Real.tendsto_exp_neg_atTop_nhds_zero
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have h3 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3
    have h4 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4
    have h5 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 5
    have hcomb := (((((h5.add (h4.const_mul 5)).add (h3.const_mul 20)).add (h2.const_mul 60)).add
      (h1.const_mul 120)).add (h0.const_mul 120)).neg
    simp only [add_zero, mul_zero, neg_zero] at hcomb
    exact hcomb.congr fun x => by ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    ((integrableOn_pow_exp_neg_iv 5).mono_set (Ioi_subset_Ioi ha)) htop
  linarith

lemma integrableOn_u2_log_exp_iv :
    IntegrableOn (fun u : ℝ => u ^ 2 * Real.log u * Real.exp (-u)) (Ioi 0) := by
  have h1 : IntegrableOn (fun u : ℝ => u * Real.exp (-u)) (Ioi 0) :=
    (integrableOn_pow_exp_neg_iv 1).congr_fun (fun u _ => by simp) measurableSet_Ioi
  have hb : IntegrableOn (fun u : ℝ => u * Real.exp (-u) + u ^ 3 * Real.exp (-u)) (Ioi 0) :=
    h1.add (integrableOn_pow_exp_neg_iv 3)
  refine hb.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro u (hu : 0 < u)
    have hu0 : u ≠ 0 := hu.ne'
    exact (by fun_prop : ContinuousAt (fun x : ℝ => x ^ 2 * Real.log x * Real.exp (-x)) u).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hu), abs_of_pos (Real.exp_pos _)]
    have habs : |Real.log u| ≤ 1 / u + u := by
      rcases le_or_gt 1 u with h1 | h1
      · rw [abs_of_nonneg (Real.log_nonneg h1)]
        linarith [Real.log_le_sub_one_of_pos hu, show (0 : ℝ) < 1 / u by positivity]
      · rw [abs_of_nonpos (Real.log_nonpos hu.le h1.le)]
        have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
        rw [Real.log_inv] at h; rw [one_div]; linarith
    have heq : u ^ 2 * (1 / u + u) = u + u ^ 3 := by field_simp [hu.ne']
    calc u ^ 2 * |Real.log u| * Real.exp (-u) ≤ u ^ 2 * (1 / u + u) * Real.exp (-u) := by gcongr
      _ = u * Real.exp (-u) + u ^ 3 * Real.exp (-u) := by rw [heq]; ring

lemma integrableOn_u3_log2_exp_iv :
    IntegrableOn (fun u : ℝ => u ^ 3 * (Real.log u) ^ 2 * Real.exp (-u)) (Ioi 0) := by
  have h1 : IntegrableOn (fun u : ℝ => 2 * (u * Real.exp (-u))) (Ioi 0) :=
    ((integrableOn_pow_exp_neg_iv 1).congr_fun (fun u _ => by simp) measurableSet_Ioi).const_mul 2
  have hb : IntegrableOn (fun u : ℝ => 2 * (u * Real.exp (-u)) + 2 * (u ^ 5 * Real.exp (-u))) (Ioi 0) :=
    h1.add ((integrableOn_pow_exp_neg_iv 5).const_mul 2)
  refine hb.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro u (hu : 0 < u)
    have hu0 : u ≠ 0 := hu.ne'
    exact (by fun_prop : ContinuousAt (fun x : ℝ => x ^ 3 * (Real.log x) ^ 2 * Real.exp (-x)) u).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have habs : |Real.log u| ≤ 1 / u + u := by
      rcases le_or_gt 1 u with h1 | h1
      · rw [abs_of_nonneg (Real.log_nonneg h1)]
        linarith [Real.log_le_sub_one_of_pos hu, show (0 : ℝ) < 1 / u by positivity]
      · rw [abs_of_nonpos (Real.log_nonpos hu.le h1.le)]
        have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
        rw [Real.log_inv] at h; rw [one_div]; linarith
    have hsq : (Real.log u) ^ 2 ≤ 2 / u ^ 2 + 2 * u ^ 2 := by
      have h1 : (Real.log u) ^ 2 ≤ (1 / u + u) ^ 2 := by
        nlinarith [sq_abs (Real.log u), abs_nonneg (Real.log u), show (0 : ℝ) ≤ 1 / u + u by positivity]
      have h2 : (1 / u + u) ^ 2 ≤ 2 * (1 / u) ^ 2 + 2 * u ^ 2 := by nlinarith [sq_nonneg (1 / u - u)]
      linarith [show 2 * (1 / u) ^ 2 = 2 / u ^ 2 by ring]
    have heq : u ^ 3 * (2 / u ^ 2 + 2 * u ^ 2) = 2 * u + 2 * u ^ 5 := by field_simp [hu.ne']
    calc u ^ 3 * (Real.log u) ^ 2 * Real.exp (-u) ≤ u ^ 3 * (2 / u ^ 2 + 2 * u ^ 2) * Real.exp (-u) := by gcongr
      _ = 2 * (u * Real.exp (-u)) + 2 * (u ^ 5 * Real.exp (-u)) := by rw [heq]; ring

theorem I_gamma_2_bounds :
    9 / 5 ≤ (∫ u in Ioi (0 : ℝ), u ^ 2 * Real.log u * Real.exp (-u)) ∧
    (∫ u in Ioi (0 : ℝ), u ^ 2 * Real.log u * Real.exp (-u)) ≤ 19 / 10 := by
  have hint := integrableOn_u2_log_exp_iv
  have hsplit : (∫ u in Ioi (0 : ℝ), u ^ 2 * Real.log u * Real.exp (-u)) =
      ((∫ u in Ioc (0 : ℝ) (1 / 4), u ^ 2 * Real.log u * Real.exp (-u)) +
        ∫ u in Ioi (12 : ℝ), u ^ 2 * Real.log u * Real.exp (-u)) +
      ∫ u in (1 / 4 : ℝ)..(12 : ℝ), u ^ 2 * Real.log u * Real.exp (-u) := by
    have h1 : Ioi (0 : ℝ) = Ioc 0 (1 / 4) ∪ Ioi (1 / 4) := (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
    have h2 : Ioi (1 / 4 : ℝ) = Ioc (1 / 4) 12 ∪ Ioi 12 := (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
    have hd1 : Disjoint (Ioc (0 : ℝ) (1 / 4)) (Ioi (1 / 4)) := Ioc_disjoint_Ioi_same
    have hd2 : Disjoint (Ioc (1 / 4 : ℝ) 12) (Ioi 12) := Ioc_disjoint_Ioi_same
    rw [h1, setIntegral_union hd1 measurableSet_Ioi (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi (by norm_num))),
      h2, setIntegral_union hd2 measurableSet_Ioi (hint.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by norm_num))))
        (hint.mono_set (Ioi_subset_Ioi (by norm_num))),
      ← intervalIntegral.integral_of_le (by norm_num : (1 / 4 : ℝ) ≤ 12)]
    ring
  have hhead_hi : (∫ u in Ioc (0 : ℝ) (1 / 4), u ^ 2 * Real.log u * Real.exp (-u)) ≤ 0 := by
    refine setIntegral_nonpos measurableSet_Ioc fun u hu => ?_
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u)
      (Real.log_nonpos hu.1.le (by linarith [hu.2]))) (Real.exp_pos _).le
  have hhead_lo : -(9 / 1000 : ℝ) ≤ ∫ u in Ioc (0 : ℝ) (1 / 4), u ^ 2 * Real.log u * Real.exp (-u) := by
    have hmono : (∫ u in Ioc (0 : ℝ) (1 / 4), u ^ 2 * Real.log u) ≤
        ∫ u in Ioc (0 : ℝ) (1 / 4), u ^ 2 * Real.log u * Real.exp (-u) := by
      have hint_l : IntegrableOn (fun u : ℝ => u ^ 2 * Real.log u) (Ioc (0 : ℝ) (1 / 4)) := by
        have hbd : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc (0 : ℝ) (1 / 4)) :=
          integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
        refine hbd.mono' ?_ ?_
        · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
          intro u hu; have hu0 : u ≠ 0 := hu.1.ne'
          exact (by fun_prop : ContinuousAt (fun x : ℝ => x ^ 2 * Real.log x) u).continuousWithinAt
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (sq_pos_of_pos hu.1),
            abs_of_nonpos (Real.log_nonpos hu.1.le (by linarith [hu.2]))]
          have h1 := x_mul_neg_log_le_inv_exp hu.1
          have he1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
          nlinarith [hu.1, hu.2]
      refine setIntegral_mono_on hint_l (hint.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun u hu => ?_
      have hln : u ^ 2 * Real.log u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) (Real.log_nonpos hu.1.le (by linarith [hu.2]))
      have hexp : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hu.1])
      nlinarith
    have hexact := integral_pow_mul_log_Ioc0 (n := 2) (by omega) (by norm_num : (0 : ℝ) < 1 / 4)
    have hlog4 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
      rw [show (1 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; push_cast; ring
    have hlog2 := Real.log_two_lt_d9
    rw [hlog4] at hexact
    have hnum : -(9 / 1000 : ℝ) ≤ (1 / 4 : ℝ) ^ (2 + 1) / ((2 : ℕ) + 1 : ℝ) * (-2 * Real.log 2 - 1 / ((2 : ℕ) + 1 : ℝ)) := by
      norm_num at hlog2 ⊢; linarith
    linarith
  have htail_lo : 0 ≤ ∫ u in Ioi (12 : ℝ), u ^ 2 * Real.log u * Real.exp (-u) := by
    refine setIntegral_nonneg measurableSet_Ioi fun u (hu : 12 < u) => ?_
    exact mul_nonneg (mul_nonneg (sq_nonneg u) (Real.log_nonneg (by linarith))) (Real.exp_pos _).le
  have htail_hi : (∫ u in Ioi (12 : ℝ), u ^ 2 * Real.log u * Real.exp (-u)) ≤ 15 / 1000 := by
    have hmono : (∫ u in Ioi (12 : ℝ), u ^ 2 * Real.log u * Real.exp (-u)) ≤
        ∫ u in Ioi (12 : ℝ), u ^ 3 * Real.exp (-u) := by
      refine setIntegral_mono_on (hint.mono_set (Ioi_subset_Ioi (by norm_num)))
        ((integrableOn_pow_exp_neg_iv 3).mono_set (Ioi_subset_Ioi (by norm_num))) measurableSet_Ioi fun u (hu : 12 < u) => ?_
      have hlog : Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < u)]
      have h1 : u ^ 2 * Real.log u ≤ u ^ 3 := by nlinarith [sq_nonneg u]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    rw [integral_pow3_exp_Ioi_iv 12 (by norm_num)] at hmono
    have he := Real.exp_one_gt_d9
    have he12 : (2.7182818283 : ℝ) ^ 12 ≤ Real.exp 12 := by
      rw [show (12 : ℝ) = (12 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) he.le 12
    have hexp_neg : Real.exp (-12) ≤ (2.7182818283 : ℝ) ^ (-12 : ℤ) := by
      rw [Real.exp_neg, zpow_neg]
      exact inv_anti₀ (by positivity) he12
    refine hmono.trans ?_
    calc ((12 : ℝ) ^ 3 + 3 * 12 ^ 2 + 6 * 12 + 6) * Real.exp (-12)
        ≤ 2238 * (2.7182818283 : ℝ) ^ (-12 : ℤ) := by
          have : (12 : ℝ) ^ 3 + 3 * 12 ^ 2 + 6 * 12 + 6 = 2238 := by norm_num
          rw [this]; exact mul_le_mul_of_nonneg_left hexp_neg (by norm_num)
      _ ≤ 15 / 1000 := by norm_num
  have hbase : (⟨-900000, 1500000⟩ : Iv).mem
      ((∫ u in Ioc (0 : ℝ) (1 / 4), u ^ 2 * Real.log u * Real.exp (-u)) +
        ∫ u in Ioi (12 : ℝ), u ^ 2 * Real.log u * Real.exp (-u)) := by
    dsimp only [Iv.mem, SR, S]; constructor <;> norm_num <;> linarith
  have hsum := sumI2Panels_mem 140 25000000 1200000000 1033 1000 ⟨-900000, 1500000⟩ _ (by norm_num) (by norm_num) hbase
  have hcert := certI2_ok
  dsimp only [certI2Check] at hcert
  rw [decide_eq_true_eq] at hcert
  rcases hcert with ⟨hend, hlo, hhi⟩
  have hmem := hsum.2.2
  rw [hend] at hmem
  have h25 : ((25000000 : ℤ) : ℝ) / SR = 1 / 4 := by norm_num [SR, S]
  have h12 : ((1200000000 : ℤ) : ℝ) / SR = 12 := by norm_num [SR, S]
  rw [h25, h12, ← hsplit] at hmem
  constructor
  · refine le_trans ?_ hmem.1
    have hloR : ((180000000 : ℤ) : ℝ) ≤ ((sumI2Panels 140 25000000 1200000000 1033 1000 ⟨-900000, 1500000⟩).2.lo : ℝ) :=
      Int.cast_le.mpr hlo
    rw [le_div_iff₀ SR_pos]; norm_num [SR, S] at hloR ⊢; linarith
  · refine le_trans hmem.2 ?_
    have hhiR : ((sumI2Panels 140 25000000 1200000000 1033 1000 ⟨-900000, 1500000⟩).2.hi : ℝ) ≤ ((190000000 : ℤ) : ℝ) :=
      Int.cast_le.mpr hhi
    rw [div_le_iff₀ SR_pos]; norm_num [SR, S] at hhiR ⊢; linarith

theorem J_gamma_3_le :
    (∫ u in Ioi (0 : ℝ), u ^ 3 * (Real.log u) ^ 2 * Real.exp (-u)) ≤ 61 / 5 := by
  have hint := integrableOn_u3_log2_exp_iv
  have hsplit : (∫ u in Ioi (0 : ℝ), u ^ 3 * (Real.log u) ^ 2 * Real.exp (-u)) =
      ((∫ u in Ioc (0 : ℝ) (1 / 4), u ^ 3 * (Real.log u) ^ 2 * Real.exp (-u)) +
        ∫ u in Ioi (14 : ℝ), u ^ 3 * (Real.log u) ^ 2 * Real.exp (-u)) +
      ∫ u in (1 / 4 : ℝ)..(14 : ℝ), u ^ 3 * (Real.log u) ^ 2 * Real.exp (-u) := by
    have h1 : Ioi (0 : ℝ) = Ioc 0 (1 / 4) ∪ Ioi (1 / 4) := (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
    have h2 : Ioi (1 / 4 : ℝ) = Ioc (1 / 4) 14 ∪ Ioi 14 := (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
    have hd1 : Disjoint (Ioc (0 : ℝ) (1 / 4)) (Ioi (1 / 4)) := Ioc_disjoint_Ioi_same
    have hd2 : Disjoint (Ioc (1 / 4 : ℝ) 14) (Ioi 14) := Ioc_disjoint_Ioi_same
    rw [h1, setIntegral_union hd1 measurableSet_Ioi (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi (by norm_num))),
      h2, setIntegral_union hd2 measurableSet_Ioi (hint.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by norm_num))))
        (hint.mono_set (Ioi_subset_Ioi (by norm_num))),
      ← intervalIntegral.integral_of_le (by norm_num : (1 / 4 : ℝ) ≤ 14)]
    ring
  have hhead_lo : 0 ≤ ∫ u in Ioc (0 : ℝ) (1 / 4), u ^ 3 * (Real.log u) ^ 2 * Real.exp (-u) :=
    setIntegral_nonneg measurableSet_Ioc fun u hu => by have hu0 : 0 ≤ u := hu.1.le; positivity
  have hhead_hi : (∫ u in Ioc (0 : ℝ) (1 / 4), u ^ 3 * (Real.log u) ^ 2 * Real.exp (-u)) ≤ 3 / 1000 := by
    have hmono : (∫ u in Ioc (0 : ℝ) (1 / 4), u ^ 3 * (Real.log u) ^ 2 * Real.exp (-u)) ≤
        ∫ u in Ioc (0 : ℝ) (1 / 4), (4 / 7 : ℝ) * u ^ 2 := by
      refine setIntegral_mono_on (hint.mono_set Ioc_subset_Ioi_self)
        ((by fun_prop : Continuous fun u : ℝ => (4 / 7 : ℝ) * u ^ 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        measurableSet_Ioc fun u hu => ?_
      have hsq : u * (Real.log u) ^ 2 ≤ 4 / 7 := by
        have hsqrt : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu.1
        have h1 := x_mul_neg_log_le_inv_exp hsqrt
        rw [Real.log_sqrt hu.1.le] at h1
        have h2 : Real.sqrt u * (-Real.log u) ≤ 2 * Real.exp (-1) := by linarith
        have hnn : 0 ≤ Real.sqrt u * (-Real.log u) :=
          mul_nonneg hsqrt.le (neg_nonneg.mpr (Real.log_nonpos hu.1.le (by linarith [hu.2])))
        have h3 : (Real.sqrt u * (-Real.log u)) ^ 2 ≤ (2 * Real.exp (-1)) ^ 2 := by nlinarith
        have h4 : (Real.sqrt u * (-Real.log u)) ^ 2 = u * (Real.log u) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hu.1.le, neg_sq]
        have he := Real.exp_one_gt_d9
        have he2 : (2 * Real.exp (-1)) ^ 2 ≤ 4 / 7 := by
          rw [mul_pow, Real.exp_neg, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos (Real.exp_pos 1) 2) (by norm_num)]
          nlinarith
        linarith
      have hexp : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hu.1])
      have hu0 : 0 ≤ u := hu.1.le
      calc u ^ 3 * (Real.log u) ^ 2 * Real.exp (-u)
          ≤ u ^ 3 * (Real.log u) ^ 2 * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = u ^ 2 * (u * (Real.log u) ^ 2) := by ring
        _ ≤ u ^ 2 * (4 / 7) := mul_le_mul_of_nonneg_left hsq (sq_nonneg u)
        _ = (4 / 7) * u ^ 2 := by ring
    have hrhs : (∫ u in Ioc (0 : ℝ) (1 / 4), (4 / 7 : ℝ) * u ^ 2) = (4 / 7) * ((1 / 4) ^ 3 / 3) := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4),
        intervalIntegral.integral_const_mul, integral_pow]; norm_num
    linarith
  have htail_lo : 0 ≤ ∫ u in Ioi (14 : ℝ), u ^ 3 * (Real.log u) ^ 2 * Real.exp (-u) :=
    setIntegral_nonneg measurableSet_Ioi fun u (hu : 14 < u) => by positivity
  have htail_hi : (∫ u in Ioi (14 : ℝ), u ^ 3 * (Real.log u) ^ 2 * Real.exp (-u)) ≤ 30 / 1000 := by
    have hmono : (∫ u in Ioi (14 : ℝ), u ^ 3 * (Real.log u) ^ 2 * Real.exp (-u)) ≤
        ∫ u in Ioi (14 : ℝ), (1 / 25 : ℝ) * (u ^ 5 * Real.exp (-u)) := by
      refine setIntegral_mono_on (hint.mono_set (Ioi_subset_Ioi (by norm_num)))
        (((integrableOn_pow_exp_neg_iv 5).mono_set (Ioi_subset_Ioi (by norm_num))).const_mul (1 / 25))
        measurableSet_Ioi fun u (hu : 14 < u) => ?_
      have hlog_u : Real.log u ≤ u / 5 := by
        have h14 : Real.log 14 ≤ 4 * Real.log 2 := by
          have hle : (14 : ℝ) ≤ 2 ^ 4 := by norm_num
          have := Real.log_le_log (by norm_num) hle
          rw [Real.log_pow] at this; push_cast at this; linarith
        have hdiv := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < u) (by norm_num : (0 : ℝ) < 14))
        rw [Real.log_div (by linarith) (by norm_num)] at hdiv
        have hlog2 := Real.log_two_lt_d9
        linarith
      have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
      have hsq : (Real.log u) ^ 2 ≤ (u / 5) ^ 2 := by nlinarith
      have h1 : u ^ 3 * (Real.log u) ^ 2 ≤ (1 / 25 : ℝ) * u ^ 5 := by
        have : u ^ 3 * (u / 5) ^ 2 = (1 / 25 : ℝ) * u ^ 5 := by ring
        nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ u) 3]
      calc u ^ 3 * (Real.log u) ^ 2 * Real.exp (-u)
          ≤ ((1 / 25 : ℝ) * u ^ 5) * Real.exp (-u) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = (1 / 25 : ℝ) * (u ^ 5 * Real.exp (-u)) := by ring
    rw [integral_const_mul, integral_pow5_exp_Ioi_iv 14 (by norm_num)] at hmono
    have he := Real.exp_one_gt_d9
    have he14 : (2.7182818283 : ℝ) ^ 14 ≤ Real.exp 14 := by
      rw [show (14 : ℝ) = (14 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) he.le 14
    have hexp_neg : Real.exp (-14) ≤ (2.7182818283 : ℝ) ^ (-14 : ℤ) := by
      rw [Real.exp_neg, zpow_neg]
      exact inv_anti₀ (by positivity) he14
    refine hmono.trans ?_
    calc (1 / 25 : ℝ) * (((14 : ℝ) ^ 5 + 5 * 14 ^ 4 + 20 * 14 ^ 3 + 60 * 14 ^ 2 + 120 * 14 + 120) * Real.exp (-14))
        ≤ (1 / 25 : ℝ) * (798344 * (2.7182818283 : ℝ) ^ (-14 : ℤ)) := by
          have : (14 : ℝ) ^ 5 + 5 * 14 ^ 4 + 20 * 14 ^ 3 + 60 * 14 ^ 2 + 120 * 14 + 120 = 798344 := by norm_num
          rw [this]; gcongr
      _ ≤ 30 / 1000 := by norm_num
  have hbase : (⟨0, 3300000⟩ : Iv).mem
      ((∫ u in Ioc (0 : ℝ) (1 / 4), u ^ 3 * (Real.log u) ^ 2 * Real.exp (-u)) +
        ∫ u in Ioi (14 : ℝ), u ^ 3 * (Real.log u) ^ 2 * Real.exp (-u)) := by
    dsimp only [Iv.mem, SR, S]; constructor <;> norm_num <;> linarith
  have hsum := sumJ3Panels_mem 60 25000000 1400000000 110 100 ⟨0, 3300000⟩ _ (by norm_num) (by norm_num) hbase
  have hcert := certJ3_ok
  dsimp only [certJ3Check] at hcert
  rw [decide_eq_true_eq] at hcert
  rcases hcert with ⟨hend, hhi⟩
  have hmem := hsum.2.2
  rw [hend] at hmem
  have h25 : ((25000000 : ℤ) : ℝ) / SR = 1 / 4 := by norm_num [SR, S]
  have h14 : ((1400000000 : ℤ) : ℝ) / SR = 14 := by norm_num [SR, S]
  rw [h25, h14, ← hsplit] at hmem
  refine le_trans hmem.2 ?_
  have hhiR : ((sumJ3Panels 60 25000000 1400000000 110 100 ⟨0, 3300000⟩).2.hi : ℝ) ≤ ((1220000000 : ℤ) : ℝ) :=
    Int.cast_le.mpr hhi
  rw [div_le_iff₀ SR_pos]; norm_num [SR, S] at hhiR ⊢; linarith

end FSC_Interval

end

/-! ## Part 4a: Kernel-checked compact certificates -/
section

open FSC_Interval

namespace FSC_CompactCerts

/-! ### Fast 100%-Nat GMP Helpers (`fdivN`, `cdivN`, `divPosInt`, `scalePos`, `exp`, `log`, `sincos`) -/

def fdivN (a : ℤ) (b : ℕ) : ℤ :=
  match a with
  | Int.ofNat n => Int.ofNat (n / b)
  | Int.negSucc n => Int.negSucc (n / b)

def cdivN (a : ℤ) (b : ℕ) : ℤ :=
  match a with
  | Int.ofNat n => Int.ofNat ((n + b - 1) / b)
  | Int.negSucc n => -Int.ofNat ((n + 1) / b)

def intMulN (a b : ℤ) : ℤ :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => Int.ofNat (m * n)
  | Int.ofNat 0, Int.negSucc _ => 0
  | Int.ofNat (m + 1), Int.negSucc n => Int.negSucc ((m + 1) * (n + 1) - 1)
  | Int.negSucc _, Int.ofNat 0 => 0
  | Int.negSucc m, Int.ofNat (n + 1) => Int.negSucc ((m + 1) * (n + 1) - 1)
  | Int.negSucc m, Int.negSucc n => Int.ofNat ((m + 1) * (n + 1))

def intMinN (a b : ℤ) : ℤ :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => if Nat.ble m n then a else b
  | Int.ofNat _, Int.negSucc _ => b
  | Int.negSucc _, Int.ofNat _ => a
  | Int.negSucc m, Int.negSucc n => if Nat.ble n m then a else b

def intMaxN (a b : ℤ) : ℤ :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => if Nat.ble m n then b else a
  | Int.ofNat _, Int.negSucc _ => a
  | Int.negSucc _, Int.ofNat _ => b
  | Int.negSucc m, Int.negSucc n => if Nat.ble n m then b else a

def mulNat (A B : Iv) : Iv :=
  let p1 := intMulN A.lo B.lo; let p2 := intMulN A.lo B.hi
  let p3 := intMulN A.hi B.lo; let p4 := intMulN A.hi B.hi
  ⟨fdivN (intMinN (intMinN p1 p2) (intMinN p3 p4)) 100000000,
   cdivN (intMaxN (intMaxN p1 p2) (intMaxN p3 p4)) 100000000⟩

def divPosInt (A : Iv) (d : ℕ) : Iv := ⟨fdivN A.lo d, cdivN A.hi d⟩
def scalePos (t : ℤ) (A : Iv) : Iv := ⟨fdivN (t * A.lo) 100000000, cdivN (t * A.hi) 100000000⟩
def scaleInt (n : ℤ) (A : Iv) : Iv := ⟨n * A.lo, n * A.hi⟩
def divPosPt (A : Iv) (d : ℕ) : Iv := ⟨fdivN (A.lo * S) d, cdivN (A.hi * S) d⟩

def expNatSmall (a : ℕ) : ℕ :=
  let p9 : ℕ := 100000000 + a / 9
  let p8 : ℕ := 100000000 + (a * p9) / 800000000
  let p7 : ℕ := 100000000 + (a * p8) / 700000000
  let p6 : ℕ := 100000000 + (a * p7) / 600000000
  let p5 : ℕ := 100000000 + (a * p6) / 500000000
  let p4 : ℕ := 100000000 + (a * p5) / 400000000
  let p3 : ℕ := 100000000 + (a * p4) / 300000000
  let p2 : ℕ := 100000000 + (a * p3) / 200000000
  100000000 + (a * p2) / 100000000

def expPtFast (x : ℤ) : Iv :=
  let k := fdivN (x + 50000000) 100000000
  let r := x - k * 100000000
  let p : ℕ := expNatSmall r.natAbs
  let sp : Iv := ⟨(p : ℤ) - 5, (p : ℤ) + 5⟩
  let s : Iv := if 0 ≤ r then sp else Iv.invPos sp
  if 0 ≤ k then Iv.mul s (Iv.powNat eIv k.toNat)
  else Iv.mul s (Iv.powNat eInvIv (-k).toNat)

def expIvFast (A : Iv) : Iv := ⟨(expPtFast A.lo).lo, (expPtFast A.hi).hi⟩

def logRedNat : ℕ → ℤ → ℕ → ℕ → ℤ × ℕ × ℕ
  | 0, k, lo, hi => (k, lo, hi)
  | n + 1, k, lo, hi =>
    if 142000000 < hi then logRedNat n (k + 1) (lo / 2) ((hi + 1) / 2)
    else if lo < 71000000 then logRedNat n (k - 1) (2 * lo) (2 * hi)
    else (k, lo, hi)

def logAtanhNat (m : ℕ) : ℤ :=
  let neg := decide (m < 100000000)
  let num : ℕ := if neg then 100000000 - m else m - 100000000
  let den : ℕ := m + 100000000
  let u : ℕ := (num * 100000000) / den
  let u2 : ℕ := (u * u) / 100000000
  let p4 : ℕ := 11111111
  let p3 : ℕ := 14285714 + (u2 * p4) / 100000000
  let p2 : ℕ := 20000000 + (u2 * p3) / 100000000
  let p1 : ℕ := 33333333 + (u2 * p2) / 100000000
  let p0 : ℕ := 100000000 + (u2 * p1) / 100000000
  let lv : ℕ := (2 * u * p0) / 100000000
  if neg then -(lv : ℤ) else (lv : ℤ)

def logFromRedNat (k : ℤ) (lo hi : ℕ) (x : ℤ) : Iv :=
  if 70000000 ≤ lo ∧ hi ≤ 145000000 then
    let mid : ℕ := (lo + hi) / 2
    let rad : ℕ := (hi - lo + 1) / 2
    let lv : ℤ := logAtanhNat mid
    let err : ℤ := 2 * (rad : ℤ) + 12
    Iv.add ⟨lv - err, lv + err⟩ (Iv.mul (Iv.ofInt k) ln2Iv)
  else
    let y := Iv.pt x
    ⟨(Iv.sub Iv.one (Iv.invPos y)).lo, (Iv.sub y Iv.one).hi⟩

def logPtFast (x : ℤ) : Iv :=
  let r := logRedNat 40 0 x.toNat x.toNat
  logFromRedNat r.1 r.2.1 r.2.2 x

def logIvFast (A : Iv) : Iv := ⟨(logPtFast A.lo).lo, (logPtFast A.hi).hi⟩

def scStep (r2 q d : ℕ) : ℕ := 100000000 - (r2 * q) / d

def scSinPoly (a r2 : ℕ) : ℕ :=
  let s4 := 100000000 - r2 / 72
  let s3 := scStep r2 s4 4200000000
  let s2 := scStep r2 s3 2000000000
  let s1 := scStep r2 s2 600000000
  (a * s1) / 100000000

def scCosPoly (r2 : ℕ) : ℕ :=
  let c4 := 100000000 - r2 / 90
  let c3 := scStep r2 c4 5600000000
  let c2 := scStep r2 c3 3000000000
  let c1 := scStep r2 c2 1200000000
  scStep r2 c1 200000000

def scQuad (k : ℕ) (si ci : Iv) : Iv × Iv :=
  match k % 4 with
  | 0 => (si, ci)
  | 1 => (ci, Iv.neg si)
  | 2 => (Iv.neg si, Iv.neg ci)
  | _ => (Iv.neg ci, si)

def scReduce (xN : ℕ) : ℕ × Bool × ℕ :=
  let k : ℕ := (xN + 78539816) / 157079633
  let target : ℕ := k * 157079633
  let neg : Bool := decide (xN < target)
  (k, neg, if neg then target - xN else xN - target)

def sincosNat100 (xN : ℕ) : Iv × Iv :=
  let (k, neg, a) := scReduce xN
  if a ≤ 85000000 then
    let r2 : ℕ := (a * a) / 100000000
    let svN : ℕ := scSinPoly a r2
    let cvN : ℕ := scCosPoly r2
    let err : ℤ := (k : ℤ) + 10
    let sv : ℤ := if neg then -(svN : ℤ) else (svN : ℤ)
    scQuad k ⟨sv - err, sv + err⟩ ⟨(cvN : ℤ) - err, (cvN : ℤ) + err⟩
  else (⟨-S, S⟩, ⟨-S, S⟩)

def sincosPtFast (x : ℤ) : Iv × Iv :=
  if 0 ≤ x then sincosNat100 x.toNat
  else
    let sc := sincosNat100 (-x).toNat
    (Iv.neg sc.1, sc.2)

def sincosIvFast (A : Iv) : Iv × Iv :=
  let mid := fdivN (A.lo + A.hi) 2
  let rad := max (A.hi - mid) (mid - A.lo)
  let sc := sincosPtFast mid
  let d : Iv := ⟨A.lo - mid, A.hi - mid⟩
  let err := cdivN (rad * rad) 200000000
  let s := Iv.pad (Iv.add sc.1 (Iv.mul d sc.2)) err
  let c := Iv.pad (Iv.sub sc.2 (Iv.mul d sc.1)) err
  (⟨max (-S) s.lo, min S s.hi⟩, ⟨max (-S) c.lo, min S c.hi⟩)

def sincosNarrowFast (A : Iv) : Iv × Iv :=
  let mid := fdivN (A.lo + A.hi) 2
  let rad := max (A.hi - mid) (mid - A.lo)
  let sc := sincosPtFast mid
  (⟨max (-S) (sc.1.lo - rad), min S (sc.1.hi + rad)⟩,
   ⟨max (-S) (sc.2.lo - rad), min S (sc.2.hi + rad)⟩)

def sincIvFast (A : Iv) : Iv :=
  if -50000000 ≤ A.lo ∧ A.hi ≤ 50000000 then
    let x2 := Iv.sq A; let x4 := Iv.sq x2; let x6 := Iv.mul x4 x2
    let p := Iv.sub (Iv.add (Iv.sub Iv.one (divPosInt x2 6)) (divPosInt x4 120)) (divPosInt x6 5040)
    ⟨p.lo, p.hi + 2⟩
  else if 0 < A.lo then Iv.divPos (sincosIvFast A).1 A
  else ⟨-S, S⟩

def cosqIvFast (A : Iv) : Iv :=
  if -50000000 ≤ A.lo ∧ A.hi ≤ 50000000 then
    let x2 := Iv.sq A; let x4 := Iv.sq x2; let x6 := Iv.mul x4 x2
    let p := Iv.sub (Iv.add (Iv.sub ⟨50000000, 50000000⟩ (divPosInt x2 24)) (divPosInt x4 720)) (divPosInt x6 40320)
    ⟨p.lo, p.hi + 2⟩
  else if 0 < (Iv.sq A).lo then Iv.divPos (Iv.sub Iv.one (sincosIvFast A).2) (Iv.sq A)
  else ⟨0, 50000000⟩

def hypTripleFast (A : Iv) : Iv × Iv × Iv :=
  let ep := expIvFast A
  let em := expIvFast (Iv.neg A)
  let ch := Iv.div2 (Iv.add ep em)
  let sh := Iv.div2 (Iv.sub ep em)
  if A.absMax ≤ 50000000 then
    let x2 := Iv.sq A; let x4 := Iv.sq x2; let x6 := Iv.mul x4 x2
    let pShc := Iv.add Iv.one (Iv.add (divPosInt x2 6) (Iv.add (divPosInt x4 120) (divPosInt x6 5040)))
    let pChq := Iv.add ⟨50000000, 50000000⟩ (Iv.add (divPosInt x2 24) (Iv.add (divPosInt x4 720) (divPosInt x6 40320)))
    (ch, ⟨pShc.lo, pShc.hi + 3⟩, ⟨pChq.lo, pChq.hi + 2⟩)
  else
    let shc :=
      if 0 < A.lo then Iv.divPos sh A
      else if A.hi < 0 then Iv.divPos (Iv.neg sh) (Iv.neg A)
      else
        let m := A.absMax
        let shM := Iv.div2 (Iv.sub (expPtFast m) (expPtFast (-m)))
        ⟨S, if 0 < m then (divPosPt shM m.toNat).hi else S⟩
    let sqA := Iv.sq A
    let chq :=
      if 0 < sqA.lo then Iv.divPos (Iv.sub ch Iv.one) sqA
      else
        let m := A.absMax
        let chM := Iv.div2 (Iv.add (expPtFast m) (expPtFast (-m)))
        ⟨50000000, if 0 < m then (Iv.divPos (Iv.sub chM Iv.one) (Iv.sq (Iv.pt m))).hi else 50000000⟩
    (ch, shc, chq)

def rlogInvPtFast (x : ℤ) : Iv :=
  if x ≤ 0 then Iv.zero else scalePos x (Iv.neg (logPtFast x))

def rlogInvFast (A : Iv) : Iv :=
  let h := Iv.hull (rlogInvPtFast A.lo) (rlogInvPtFast A.hi)
  if A.lo ≤ eInvIv.hi ∧ eInvIv.lo ≤ A.hi then ⟨h.lo, max h.hi eInvIv.hi⟩ else h

def dotRawLoop : List Iv → List Iv → ℤ → ℤ → Iv
  | a :: as, b :: bs, lo, hi =>
    let p1 := intMulN a.lo b.lo; let p2 := intMulN a.lo b.hi
    let p3 := intMulN a.hi b.lo; let p4 := intMulN a.hi b.hi
    dotRawLoop as bs (lo + intMinN (intMinN p1 p2) (intMinN p3 p4)) (hi + intMaxN (intMaxN p1 p2) (intMaxN p3 p4))
  | _, _, lo, hi => ⟨fdivN lo 100000000, cdivN hi 100000000⟩

def dotRaw (A B : List Iv) : Iv := dotRawLoop A B 0 0

/-! ### Cover Trees and Balanced Lookup Trees -/

inductive Cover2D
  | leaf : Cover2D
  | splitY (ym : ℤ) (l r : Cover2D) : Cover2D
  | splitB (bm : ℤ) (l r : Cover2D) : Cover2D

inductive Cover1D
  | leaf : Cover1D
  | split (m : ℤ) (l r : Cover1D) : Cover1D

inductive BTree (α : Type)
  | leaf : BTree α
  | node (key : ℤ) (val : α) (l r : BTree α) : BTree α

def BTree.find? {α : Type} (k : ℤ) : BTree α → Option α
  | .leaf => none
  | .node key val l r =>
    if k < key then l.find? k
    else if key < k then r.find? k
    else some val

def checkCover2D (p : Iv → Iv → Bool) : Cover2D → ℤ → ℤ → ℤ → ℤ → Bool
  | .leaf, ya, yb, ba, bb => p ⟨ya, yb⟩ ⟨ba, bb⟩
  | .splitY ym l r, ya, yb, ba, bb =>
    decide (ya ≤ ym ∧ ym ≤ yb) && checkCover2D p l ya ym ba bb && checkCover2D p r ym yb ba bb
  | .splitB bm l r, ya, yb, ba, bb =>
    decide (ba ≤ bm ∧ bm ≤ bb) && checkCover2D p l ya yb ba bm && checkCover2D p r ya yb bm bb

def checkCover1D (p : Iv → Bool) : Cover1D → ℤ → ℤ → Bool
  | .leaf, a, b => p ⟨a, b⟩
  | .split m l r, a, b =>
    decide (a ≤ m ∧ m ≤ b) && checkCover1D p l a m && checkCover1D p r m b

/-! ### Region II Evaluator (38 u-panels) and 4 Certificates -/

def P1ExpFast (a : ℤ) : Iv := Iv.mul (Iv.add (Iv.pt a) Iv.one) (expPtFast (-a))
def Q2ExpFast (a : ℤ) : Iv := Iv.mul (Iv.sq (Iv.pt a)) (expPtFast (-a))

structure UPanel where
  a : ℤ
  b : ℤ
  wh : Iv
  wp : Iv

def mkUPanels : List ℤ → List UPanel
  | a :: b :: rest =>
    ⟨a, b, Iv.sub (P1ExpFast a) (P1ExpFast b), Iv.sub (Q2ExpFast b) (Q2ExpFast a)⟩ :: mkUPanels (b :: rest)
  | _ => []

def uPts38 : List ℤ := [0, 20000000, 40000000, 60000000, 80000000, 100000000, 120000000, 140000000, 160000000, 180000000, 200000000, 215069496, 239768639, 270156594, 304950069, 343435531, 385144361, 429739671, 476964891, 526616599, 578528635, 632562133, 688598898, 746536828, 806286627, 867769381, 930914730, 995659456, 1061946372, 1129723439, 1198943057, 1269561475, 1341538312, 1414836157, 1489420223, 1565258066, 1642319337, 1720575570, 1800000000]
def uPanels38 : List UPanel := mkUPanels uPts38

def log8Iv : Iv := logIvFast (Iv.ofInt 8)
def expH8ArgIv : Iv := Iv.mul twoOverPiIv (Iv.add (scaleInt 8 log8Iv) (Iv.ofInt 8))
def oneMinusInvPiIv : Iv := Iv.sub Iv.one (Iv.invPos piIv)
def cf8PrefIv : Iv := Iv.invPos oneMinusInvPiIv
def cfp8PrefIv : Iv := Iv.add (Iv.invPos (Iv.sq oneMinusInvPiIv)) (Iv.divPos (Iv.ofInt 8) oneMinusInvPiIv)
def eNeg18Iv : Iv := expPtFast (-18 * S)

def sumRegIILoop (invY bIv : Iv) (needH needP : Bool) : List UPanel → Iv → Iv → Iv × Iv
  | [], accH, accP => (accH, accP)
  | p :: ps, accH, accP =>
    let rIv := Iv.mul ⟨p.a, p.b⟩ invY
    let brIv := Iv.mul bIv rIv
    let aIv := Iv.mul twoOverPiIv (rlogInvFast rIv)
    let bbIv := Iv.mul bIv aIv
    let sc := sincosIvFast rIv
    let sincR := sincIvFast rIv
    let sincBR := sincIvFast brIv
    let cosqBR := cosqIvFast brIv
    let (coshB, sinhcB, coshqB) := hypTripleFast bbIv
    let t1 := Iv.mul (Iv.mul sincR (Iv.sq aIv)) coshqB
    let t2 := Iv.mul (Iv.mul (Iv.mul rIv sc.1) cosqBR) coshB
    let t3 := Iv.mul (Iv.mul (Iv.mul sc.2 aIv) sincBR) sinhcB
    let dW := Iv.add (Iv.sub t1 t2) t3
    let accH' := if needH then Iv.add accH (Iv.mul p.wh dW) else accH
    let accP' := if needP then Iv.add accP (Iv.mul p.wp dW) else accP
    sumRegIILoop invY bIv needH needP ps accH' accP'

def evalRegIIBox (panels : List UPanel) (yIv bIv : Iv) (needH needP : Bool) : Iv × Iv :=
  let invY := Iv.invPos yIv
  let (accH, accP) := sumRegIILoop invY bIv needH needP panels Iv.zero Iv.zero
  let b2Iv := Iv.sq bIv
  let y2Iv := Iv.sq yIv
  let y3Iv := Iv.mul y2Iv yIv
  let lamIv := Iv.sub Iv.one (Iv.mul (Iv.mul twoOverPiIv log8Iv) invY)
  let eComb := expIvFast (Iv.sub expH8ArgIv (scaleInt 8 yIv))
  let eLamM := expIvFast (scaleInt 18 (Iv.neg lamIv))
  let resH := if needH then
    let h0 := Iv.sub Iv.one (Iv.invPos (Iv.add y2Iv Iv.one))
    let eh := Iv.mul (Iv.mul y2Iv cf8PrefIv) eComb
    let th := Iv.mul yIv (Iv.add eNeg18Iv (Iv.divPos eLamM lamIv))
    let errH := max 0 eh.hi + max 0 th.hi
    Iv.pad (Iv.add h0 (Iv.mul b2Iv accH)) errH
  else Iv.zero
  let resP := if needP then
    let p0 := Iv.divPos (scaleInt 2 y3Iv) (Iv.sq (Iv.add Iv.one y2Iv))
    let ep := Iv.mul y3Iv (Iv.mul (Iv.add (scaleInt 2 cf8PrefIv) (Iv.mul yIv cfp8PrefIv)) eComb)
    let tp := Iv.mul y2Iv (Iv.add (scaleInt 19 eNeg18Iv)
      (Iv.mul (Iv.add (Iv.divPos (Iv.ofInt 18) lamIv) (Iv.invPos (Iv.sq lamIv))) eLamM))
    let errP := max 0 ep.hi + max 0 tp.hi
    Iv.pad (Iv.add p0 (Iv.mul (Iv.mul b2Iv yIv) accP)) errP
  else Iv.zero
  (resH, resP)

def predR2_325_8 (yIv bIv : Iv) : Bool :=
  decide (0 ≤ (evalRegIIBox uPanels38 yIv bIv false true).2.lo)

def predR2_8_11 (yIv bIv : Iv) : Bool :=
  let (hIv, pIv) := evalRegIIBox uPanels38 yIv bIv true true
  let lbH := Iv.sub Iv.one (Iv.divPos (Iv.ofInt 2) (Iv.sq yIv))
  let logY5 := logIvFast (divPosInt yIv 5)
  let rhsP := Iv.neg (Iv.mul (scaleInt 2 twoOverPiIv) logY5)
  decide (97500000 ≤ hIv.lo ∧ lbH.hi ≤ hIv.lo ∧ hIv.hi ≤ 120000000 ∧ rhsP.hi ≤ pIv.lo)

def predR2_1d_55 (bIv : Iv) : Bool :=
  decide (95918368 ≤ (evalRegIIBox uPanels38 (Iv.pt 550000000) bIv true false).1.lo)

def predR2_1d_70 (bIv : Iv) : Bool :=
  decide (96875000 ≤ (evalRegIIBox uPanels38 (Iv.pt 700000000) bIv true false).1.lo)

def treeR2_325_8 : Cover2D := (.splitY 562500000 (.splitY 443750000 (.splitB 50000000 (.splitY 384375000 .leaf .leaf) (.splitY 384375000 (.splitB 75000000 (.splitY 354687500 (.splitB 62500000 (.splitY 339843750 .leaf .leaf) (.splitY 339843750 .leaf .leaf)) (.splitB 62500000 .leaf .leaf)) (.splitY 354687500 (.splitB 87500000 (.splitY 339843750 .leaf .leaf) (.splitY 339843750 .leaf .leaf)) (.splitB 87500000 .leaf .leaf))) (.splitB 75000000 (.splitY 414062500 .leaf .leaf) (.splitY 414062500 (.splitB 87500000 .leaf .leaf) .leaf)))) (.splitB 50000000 .leaf (.splitY 503125000 (.splitB 75000000 (.splitY 473437500 .leaf .leaf) (.splitY 473437500 .leaf .leaf)) (.splitB 75000000 .leaf .leaf)))) (.splitY 681250000 (.splitB 50000000 .leaf (.splitY 621875000 (.splitB 75000000 .leaf .leaf) (.splitB 75000000 .leaf .leaf))) (.splitB 50000000 .leaf (.splitY 740625000 (.splitB 75000000 .leaf (.splitY 710937500 .leaf .leaf)) (.splitB 75000000 .leaf (.splitY 770312500 .leaf .leaf))))))
def treeR2_8_11 : Cover2D := (.splitY 950000000 .leaf .leaf)
def treeR2_1d_55 : Cover1D := .leaf
def treeR2_1d_70 : Cover1D := .leaf

theorem certR2_325_8_ok : checkCover2D predR2_325_8 treeR2_325_8 325000000 800000000 0 S = true := by decide +kernel
theorem certR2_8_11_ok : checkCover2D predR2_8_11 treeR2_8_11 800000000 1100000000 0 S = true := by decide +kernel
theorem certR2_1d_55_ok : checkCover1D predR2_1d_55 treeR2_1d_55 0 S = true := by decide +kernel
theorem certR2_1d_70_ok : checkCover1D predR2_1d_70 treeR2_1d_70 0 S = true := by decide +kernel

/-! ### Region I Filon Grid, Error Certificate, Fast Precomputed Lookup Tables, and 9 Certificates -/

def tNodes : List ℤ := [2500000, 7224463, 12957929, 19631914, 27240436, 35733826, 44957345, 54665841, 64587449, 74495340, 84245354, 93786549, 103125112, 111887644, 120263960, 128277451, 136095156, 143715248, 151205063, 158607393, 165872401, 173122656, 180327829, 187456575, 194541754, 201624989, 208686940, 215779768, 222890063, 229927055, 237027718, 244184384, 251389033, 258546882, 265730848, 273023160, 280328139, 287732385, 295134845, 302626583, 310101133, 317760296, 325391048, 333205046, 341092669, 348933680, 356954940, 365160592, 373305252, 381631573, 390143606, 398712211, 407332839, 416139856, 425137290, 434329260, 443571691, 453010799, 462496163, 472337979, 482228025, 492489732, 502801725, 513501235, 524253177, 535409170, 546619831, 558438397, 570321843, 582458166, 595051599, 608120535, 621476500, 635125798, 649508898, 663995754, 679259636, 695106691, 711561241, 728648799, 746396127, 765086978, 784508038, 804959989, 826773702, 849462416, 873941375, 899726977, 927512565, 957435396, 989976599, 1025678627, 1064801391, 1108746608, 1158757874, 1216704895, 1285688465, 1371357121, 1484404227, 1653625213, 2000000000]

def filonErrLoop : List ℤ → Iv → Iv → Iv → Iv → Iv → Iv × Iv × Iv × Iv × Iv
  | a :: b :: rest, a0, a1, a2, b0, b1 =>
    let hIv := Iv.pt (b - a)
    let h3_12 := divPosInt (Iv.powNat hIv 3) 12
    let lIv := logIvFast ⟨a, b⟩
    let absL := Iv.pt (Iv.absMax lIv)
    let lp1Sq := Iv.sq (Iv.add lIv Iv.one)
    let M0 := Iv.mul fourOverPi2Iv (Iv.add lp1Sq absL)
    let M1 := Iv.mul fourOverPi2Iv (Iv.add (scaleInt 2 absL)
      (Iv.mul lp1Sq (Iv.add (Iv.ofInt 2) (Iv.mul twoOverPiIv (scalePos b absL)))))
    let ea := expPtFast (-a)
    let K0 := ea
    let K1 := scalePos b ea
    let K2 := scalePos b K1
    filonErrLoop (b :: rest)
      (Iv.add a0 (Iv.mul (Iv.mul K0 M0) h3_12))
      (Iv.add a1 (Iv.mul (Iv.mul K1 M0) h3_12))
      (Iv.add a2 (Iv.mul (Iv.mul K2 M0) h3_12))
      (Iv.add b0 (Iv.mul (Iv.mul K0 M1) h3_12))
      (Iv.add b1 (Iv.mul (Iv.mul K1 M1) h3_12))
  | _, a0, a1, a2, b0, b1 => (a0, a1, a2, b0, b1)

def E0_0 : ℤ := 60021
def E0_1 : ℤ := 122800
def E0_2 : ℤ := 738446
def E1_0 : ℤ := 205731
def E1_1 : ℤ := 902031

def certFilonErrCheck : Bool :=
  let (r0, r1, r2, s0, s1) := filonErrLoop tNodes ⟨0, 4300⟩ ⟨0, 5100⟩ ⟨0, 110010⟩ ⟨0, 8600⟩ ⟨0, 10200⟩
  decide (r0.hi ≤ E0_0 ∧ r1.hi ≤ E0_1 ∧ r2.hi ≤ E0_2 ∧ s0.hi ≤ E1_0 ∧ s1.hi ≤ E1_1)

theorem certFilonErr_ok : certFilonErrCheck = true := by decide +kernel

structure NodeInfo where
  t : ℤ
  expNeg : Iv
  theta : Iv

def nodeInfos : List NodeInfo :=
  tNodes.map fun tk => ⟨tk, expPtFast (-tk), Iv.mul twoOverPiIv (scalePos tk (logPtFast tk))⟩

def civAdd (A B : Iv × Iv) : Iv × Iv := (Iv.add A.1 B.1, Iv.add A.2 B.2)
def civSub (A B : Iv × Iv) : Iv × Iv := (Iv.sub A.1 B.1, Iv.sub A.2 B.2)
def civNeg (A : Iv × Iv) : Iv × Iv := (Iv.neg A.1, Iv.neg A.2)
def civMulI (A : Iv × Iv) : Iv × Iv := (Iv.neg A.2, A.1)
def civMul (A B : Iv × Iv) : Iv × Iv :=
  (Iv.sub (mulNat A.1 B.1) (mulNat A.2 B.2), Iv.add (mulNat A.1 B.2) (mulNat A.2 B.1))
def civSMul (s : Iv) (A : Iv × Iv) : Iv × Iv := (mulNat s A.1, mulNat s A.2)
def civScalePos (t : ℤ) (A : Iv × Iv) : Iv × Iv := (scalePos t A.1, scalePos t A.2)
def civScaleInt (n : ℤ) (A : Iv × Iv) : Iv × Iv := (scaleInt n A.1, scaleInt n A.2)
def civReMul (A B : Iv × Iv) : Iv := Iv.sub (mulNat A.1 B.1) (mulNat A.2 B.2)
def civImMul (A B : Iv × Iv) : Iv := Iv.add (mulNat A.1 B.2) (mulNat A.2 B.1)

def mkWeightsFast (ts : List ℤ) (j1 j2 : List Iv) : List Iv :=
  let rec mkD : List ℤ → List Iv → List Iv
    | t0 :: t1 :: tr, x0 :: x1 :: xr => divPosPt (Iv.sub x1 x0) (t1 - t0).toNat :: mkD (t1 :: tr) (x1 :: xr)
    | _, _ => []
  let ds := mkD ts j2
  let rec combine (prev : Option Iv) : List Iv → List Iv → List Iv
    | d :: ds, j :: js =>
      let w := match prev with | none => Iv.sub d j | some dp => Iv.sub d dp
      w :: combine (some d) ds js
    | [], [jLast] => match prev with | some dp => [Iv.sub jLast dp] | none => []
    | _, _ => []
  combine none ds j1

structure YFullEntry where
  w0 : List Iv
  w1 : List Iv
  w2 : List Iv

structure YPhiEntry where
  wp0 : List Iv
  wp1 : List Iv

def computeYFull (yc : ℤ) : YFullEntry :=
  let yIv := Iv.pt yc
  let invd := Iv.invPos (Iv.add Iv.one (Iv.sq yIv))
  let w : Iv × Iv := (Iv.neg invd, Iv.neg (scalePos yc invd))
  let w2 := civMul w w; let w3 := civMul w2 w; let w4 := civMul w2 w2
  let nw2 := civNeg w2; let n2w3 := civNeg (civScaleInt 2 w3)
  let tw2 := civScaleInt 2 w2; let tw3 := civScaleInt 2 w3
  let fw3 := civScaleInt 4 w3; let sw4 := civScaleInt 6 w4
  let rec go : List NodeInfo → List Iv → List Iv → List Iv → List Iv → List Iv → List Iv →
      (List Iv × List Iv × List Iv × List Iv × List Iv × List Iv)
    | [], j10, j20, j11, j21, j12, j22 => (j10.reverse, j20.reverse, j11.reverse, j21.reverse, j12.reverse, j22.reverse)
    | ni :: rest, j10, j20, j11, j21, j12, j22 =>
      let tk := ni.t
      let sc := sincosNarrowFast ⟨fdivN (yc * tk) 100000000, cdivN (yc * tk) 100000000⟩
      let ezt : Iv × Iv := (mulNat ni.expNeg sc.2, mulNat ni.expNeg sc.1)
      let a10 := civReMul w ezt
      let a20 := civReMul w2 ezt
      let p11 := civAdd (civScalePos tk w) nw2
      let p12 := civAdd (civScalePos tk w2) n2w3
      let a11 := Iv.neg (civImMul p11 ezt)
      let a21 := Iv.neg (civImMul p12 ezt)
      let t2Iv := Iv.sq (Iv.pt tk)
      let p21 := civAdd (civSub (civSMul t2Iv w) (civScalePos tk tw2)) tw3
      let p22 := civAdd (civSub (civSMul t2Iv w2) (civScalePos tk fw3)) sw4
      let a12 := Iv.neg (civReMul p21 ezt)
      let a22 := Iv.neg (civReMul p22 ezt)
      go rest (a10 :: j10) (a20 :: j20) (a11 :: j11) (a21 :: j21) (a12 :: j12) (a22 :: j22)
  let (j10, j20, j11, j21, j12, j22) := go nodeInfos [] [] [] [] [] []
  ⟨mkWeightsFast tNodes j10 j20, mkWeightsFast tNodes j11 j21, mkWeightsFast tNodes j12 j22⟩

def computeYPhi (yc : ℤ) : YPhiEntry :=
  let yIv := Iv.pt yc
  let invd := Iv.invPos (Iv.add Iv.one (Iv.sq yIv))
  let w : Iv × Iv := (Iv.neg invd, Iv.neg (scalePos yc invd))
  let w2 := civMul w w; let w3 := civMul w2 w; let w4 := civMul w2 w2
  let iw := civMulI w; let iw2 := civMulI w2; let iw3 := civMulI w3
  let yw := civScalePos yc w; let yw2 := civScalePos yc w2
  let yw3 := civScalePos yc w3; let yw4 := civScalePos yc w4
  let iyw := civMulI yw; let iyw2 := civMulI yw2; let iyw3 := civMulI yw3
  let a0 := civSub (civScaleInt 2 w) iyw2; let a1 := iyw
  let b0 := civSub (civScaleInt 2 w2) (civScaleInt 2 iyw3); let b1 := iyw2
  let c0 := civSub (civNeg (civScaleInt 3 iw2)) (civScaleInt 2 yw3)
  let c1 := civAdd (civScaleInt 3 iw) (civScaleInt 2 yw2)
  let c2 := civNeg yw
  let d0 := civSub (civNeg (civScaleInt 6 iw3)) (civScaleInt 6 yw4)
  let d1 := civAdd (civScaleInt 3 iw2) (civScaleInt 4 yw3)
  let d2 := civNeg yw2
  let rec go : List NodeInfo → List Iv → List Iv → List Iv → List Iv →
      (List Iv × List Iv × List Iv × List Iv)
    | [], j10, j20, j11, j21 => (j10.reverse, j20.reverse, j11.reverse, j21.reverse)
    | ni :: rest, j10, j20, j11, j21 =>
      let tk := ni.t
      let sc := sincosNarrowFast ⟨fdivN (yc * tk) 100000000, cdivN (yc * tk) 100000000⟩
      let ezt : Iv × Iv := (mulNat ni.expNeg sc.2, mulNat ni.expNeg sc.1)
      let q10 := civAdd a0 (civScalePos tk a1)
      let q20 := civAdd b0 (civScalePos tk b1)
      let q11 := civAdd c0 (civScalePos tk (civAdd c1 (civScalePos tk c2)))
      let q21 := civAdd d0 (civScalePos tk (civAdd d1 (civScalePos tk d2)))
      go rest (civReMul q10 ezt :: j10) (civReMul q20 ezt :: j20)
              (civReMul q11 ezt :: j11) (civReMul q21 ezt :: j21)
  let (j10, j20, j11, j21) := go nodeInfos [] [] [] []
  ⟨mkWeightsFast tNodes j10 j20, mkWeightsFast tNodes j11 j21⟩

structure BEntry where
  g0 : List Iv
  g1 : List Iv

def computeBEntry (bc : ℤ) : BEntry :=
  let rec go : List NodeInfo → List Iv → List Iv → BEntry
    | [], r0, r1 => ⟨r0.reverse, r1.reverse⟩
    | ni :: rest, r0, r1 =>
      let sc := sincosNarrowFast (scalePos bc ni.theta)
      go rest (Iv.sub Iv.one sc.2 :: r0) (mulNat ni.theta sc.1 :: r1)
  go nodeInfos [] []

def yFullTable : BTree YFullEntry := (.node 170703125 (computeYFull 170703125) (.node 132031250 (computeYFull 132031250) (.node 101562500 (computeYFull 101562500) (.node 46875000 (computeYFull 46875000) (.node 31250000 (computeYFull 31250000) (.node 15625000 (computeYFull 15625000) .leaf .leaf) .leaf) (.node 88888888 (computeYFull 88888888) (.node 78125000 (computeYFull 78125000) .leaf .leaf) .leaf)) (.node 127343750 (computeYFull 127343750) (.node 125000000 (computeYFull 125000000) (.node 117187500 (computeYFull 117187500) .leaf .leaf) .leaf) (.node 129687500 (computeYFull 129687500) .leaf .leaf))) (.node 160156250 (computeYFull 160156250) (.node 155468750 (computeYFull 155468750) (.node 148437500 (computeYFull 148437500) (.node 139062500 (computeYFull 139062500) .leaf .leaf) .leaf) (.node 157812500 (computeYFull 157812500) .leaf .leaf)) (.node 168359375 (computeYFull 168359375) (.node 167187500 (computeYFull 167187500) (.node 164843750 (computeYFull 164843750) .leaf .leaf) .leaf) (.node 169531250 (computeYFull 169531250) .leaf .leaf)))) (.node 184765625 (computeYFull 184765625) (.node 177734375 (computeYFull 177734375) (.node 175390625 (computeYFull 175390625) (.node 174218750 (computeYFull 174218750) (.node 173046875 (computeYFull 173046875) .leaf .leaf) .leaf) (.node 176562500 (computeYFull 176562500) .leaf .leaf)) (.node 182421875 (computeYFull 182421875) (.node 180078125 (computeYFull 180078125) (.node 178906250 (computeYFull 178906250) .leaf .leaf) .leaf) (.node 183593750 (computeYFull 183593750) .leaf .leaf))) (.node 197656250 (computeYFull 197656250) (.node 192968750 (computeYFull 192968750) (.node 188281250 (computeYFull 188281250) (.node 185937500 (computeYFull 185937500) .leaf .leaf) .leaf) (.node 195312500 (computeYFull 195312500) .leaf .leaf)) (.node 350000000 (computeYFull 350000000) (.node 300000000 (computeYFull 300000000) (.node 200000000 (computeYFull 200000000) .leaf .leaf) .leaf) (.node 400000000 (computeYFull 400000000) .leaf .leaf)))))
def yPhiTable : BTree YPhiEntry := (.node 264453125 (computeYPhi 264453125) (.node 241015625 (computeYPhi 241015625) (.node 205859375 (computeYPhi 205859375) (.node 202929687 (computeYPhi 202929687) (.node 201953125 (computeYPhi 201953125) (.node 200976562 (computeYPhi 200976562) .leaf .leaf) .leaf) (.node 203906250 (computeYPhi 203906250) .leaf .leaf)) (.node 227343750 (computeYPhi 227343750) (.node 219531250 (computeYPhi 219531250) (.node 211718750 (computeYPhi 211718750) .leaf .leaf) .leaf) (.node 235156250 (computeYPhi 235156250) .leaf .leaf))) (.node 252734375 (computeYPhi 252734375) (.node 248828125 (computeYPhi 248828125) (.node 244921875 (computeYPhi 244921875) (.node 242968750 (computeYPhi 242968750) .leaf .leaf) .leaf) (.node 250781250 (computeYPhi 250781250) .leaf .leaf)) (.node 258593750 (computeYPhi 258593750) (.node 256640625 (computeYPhi 256640625) .leaf .leaf) (.node 260546875 (computeYPhi 260546875) .leaf .leaf)))) (.node 291796875 (computeYPhi 291796875) (.node 276171875 (computeYPhi 276171875) (.node 272265625 (computeYPhi 272265625) (.node 268359375 (computeYPhi 268359375) (.node 266406250 (computeYPhi 266406250) .leaf .leaf) .leaf) (.node 274218750 (computeYPhi 274218750) .leaf .leaf)) (.node 283984375 (computeYPhi 283984375) (.node 282031250 (computeYPhi 282031250) (.node 280078125 (computeYPhi 280078125) .leaf .leaf) .leaf) (.node 287890625 (computeYPhi 287890625) .leaf .leaf))) (.node 311328125 (computeYPhi 311328125) (.node 303515625 (computeYPhi 303515625) (.node 299609375 (computeYPhi 299609375) (.node 295703125 (computeYPhi 295703125) .leaf .leaf) .leaf) (.node 307421875 (computeYPhi 307421875) .leaf .leaf)) (.node 319140625 (computeYPhi 319140625) (.node 315234375 (computeYPhi 315234375) .leaf .leaf) (.node 323046875 (computeYPhi 323046875) .leaf .leaf)))))
def bTable : BTree BEntry := (.node 54687500 (computeBEntry 54687500) (.node 26562500 (computeBEntry 26562500) (.node 14062500 (computeBEntry 14062500) (.node 7812500 (computeBEntry 7812500) (.node 4687500 (computeBEntry 4687500) (.node 3125000 (computeBEntry 3125000) (.node 1562500 (computeBEntry 1562500) .leaf .leaf) .leaf) (.node 6250000 (computeBEntry 6250000) .leaf .leaf)) (.node 10937500 (computeBEntry 10937500) (.node 9375000 (computeBEntry 9375000) .leaf .leaf) (.node 12500000 (computeBEntry 12500000) .leaf .leaf))) (.node 20312500 (computeBEntry 20312500) (.node 17187500 (computeBEntry 17187500) (.node 15625000 (computeBEntry 15625000) .leaf .leaf) (.node 18750000 (computeBEntry 18750000) .leaf .leaf)) (.node 23437500 (computeBEntry 23437500) (.node 21875000 (computeBEntry 21875000) .leaf .leaf) (.node 25000000 (computeBEntry 25000000) .leaf .leaf)))) (.node 40625000 (computeBEntry 40625000) (.node 34375000 (computeBEntry 34375000) (.node 31250000 (computeBEntry 31250000) (.node 29687500 (computeBEntry 29687500) (.node 28125000 (computeBEntry 28125000) .leaf .leaf) .leaf) (.node 32812500 (computeBEntry 32812500) .leaf .leaf)) (.node 37500000 (computeBEntry 37500000) (.node 35937500 (computeBEntry 35937500) .leaf .leaf) (.node 39062500 (computeBEntry 39062500) .leaf .leaf))) (.node 46875000 (computeBEntry 46875000) (.node 43750000 (computeBEntry 43750000) (.node 42187500 (computeBEntry 42187500) .leaf .leaf) (.node 45312500 (computeBEntry 45312500) .leaf .leaf)) (.node 51562500 (computeBEntry 51562500) (.node 48437500 (computeBEntry 48437500) .leaf .leaf) (.node 53125000 (computeBEntry 53125000) .leaf .leaf))))) (.node 84375000 (computeBEntry 84375000) (.node 68750000 (computeBEntry 68750000) (.node 62500000 (computeBEntry 62500000) (.node 59375000 (computeBEntry 59375000) (.node 57812500 (computeBEntry 57812500) (.node 56250000 (computeBEntry 56250000) .leaf .leaf) .leaf) (.node 60937500 (computeBEntry 60937500) .leaf .leaf)) (.node 65625000 (computeBEntry 65625000) (.node 64062500 (computeBEntry 64062500) .leaf .leaf) (.node 67187500 (computeBEntry 67187500) .leaf .leaf))) (.node 75000000 (computeBEntry 75000000) (.node 71875000 (computeBEntry 71875000) (.node 70312500 (computeBEntry 70312500) .leaf .leaf) (.node 73437500 (computeBEntry 73437500) .leaf .leaf)) (.node 81250000 (computeBEntry 81250000) (.node 78125000 (computeBEntry 78125000) .leaf .leaf) (.node 82812500 (computeBEntry 82812500) .leaf .leaf)))) (.node 96093750 (computeBEntry 96093750) (.node 92187500 (computeBEntry 92187500) (.node 89062500 (computeBEntry 89062500) (.node 87500000 (computeBEntry 87500000) (.node 85937500 (computeBEntry 85937500) .leaf .leaf) .leaf) (.node 90625000 (computeBEntry 90625000) .leaf .leaf)) (.node 94531250 (computeBEntry 94531250) (.node 93750000 (computeBEntry 93750000) .leaf .leaf) (.node 95312500 (computeBEntry 95312500) .leaf .leaf))) (.node 98828125 (computeBEntry 98828125) (.node 97656250 (computeBEntry 97656250) (.node 96875000 (computeBEntry 96875000) .leaf .leaf) (.node 98437500 (computeBEntry 98437500) .leaf .leaf)) (.node 99414062 (computeBEntry 99414062) (.node 99218750 (computeBEntry 99218750) .leaf .leaf) (.node 99804687 (computeBEntry 99804687) .leaf .leaf))))))

def evalBoxFull (yIv bIv : Iv) : Option (Iv × Iv × Iv) :=
  let yc := fdivN (yIv.lo + yIv.hi) 2
  let bc := fdivN (bIv.lo + bIv.hi) 2
  match yFullTable.find? yc, bTable.find? bc with
  | some ye, some be =>
    let dy : Iv := ⟨yIv.lo - yc, yIv.hi - yc⟩
    let db : Iv := ⟨bIv.lo - bc, bIv.hi - bc⟩
    let hy := max (yIv.hi - yc) (yc - yIv.lo)
    let hb := max (bIv.hi - bc) (bc - bIv.lo)
    let hy2 := cdivN (hy * hy) 100000000; let hyhb := cdivN (hy * hb) 100000000; let hb2 := cdivN (hb * hb) 100000000
    let b2Hi := (Iv.sq (Iv.pt bc)).hi
    let I00 := Iv.pad (dotRaw ye.w0 be.g0) (cdivN (b2Hi * E0_0) 100000000)
    let I10 := Iv.pad (dotRaw ye.w1 be.g0) (cdivN (b2Hi * E0_1) 100000000)
    let I20 := Iv.pad (dotRaw ye.w2 be.g0) (cdivN (b2Hi * E0_2) 100000000)
    let I01 := Iv.pad (dotRaw ye.w0 be.g1) (cdivN (bc * E1_0) 100000000)
    let I11 := Iv.pad (dotRaw ye.w1 be.g1) (cdivN (bc * E1_1) 100000000)
    let yC := Iv.pt yc
    let invd := Iv.invPos (Iv.add Iv.one (Iv.sq yC))
    let invd2 := Iv.sq invd; let invd3 := Iv.mul invd2 invd
    let F := Iv.sub invd I00
    let Fy := Iv.sub (Iv.neg (scaleInt 2 (scalePos yc invd2))) I10
    let Fb := Iv.neg I01
    let Phi := Iv.sub (scaleInt 2 invd2) (Iv.add (scaleInt 2 I00) (scalePos yc I10))
    let Phiy := Iv.sub (Iv.neg (scaleInt 8 (scalePos yc invd3)))
      (Iv.add (scaleInt 3 I10) (scalePos yc I20))
    let Phib := Iv.neg (Iv.add (scaleInt 2 I01) (scalePos yc I11))
    let remF := hy2 + cdivN (14 * hyhb) 10 + cdivN (6 * hb2) 10
    let FBox := Iv.pad (Iv.add F (Iv.add (Iv.mul dy Fy) (Iv.mul db Fb))) remF
    let remI00 := 2 * hy2 + cdivN (14 * hyhb) 10 + cdivN (6 * hb2) 10
    let I00Box := Iv.pad (Iv.add I00 (Iv.add (Iv.mul dy I10) (Iv.mul db I01))) remI00
    let y2Iv := Iv.sq yIv
    let hBox := Iv.sub (Iv.sub Iv.one (Iv.invPos (Iv.add Iv.one y2Iv))) (Iv.mul y2Iv I00Box)
    let yhi := yIv.hi
    let M_yy := 8 * S + 6 * yhi; let M_yb := 420000000 + 5 * yhi; let M_bb := 240000000 + 5 * yhi
    let remP := cdivN (M_yy * hy2) 200000000 + cdivN (M_yb * hyhb) 100000000 + cdivN (M_bb * hb2) 200000000
    let PBox := Iv.pad (Iv.add Phi (Iv.add (Iv.mul dy Phiy) (Iv.mul db Phib))) remP
    some (FBox, hBox, PBox)
  | _, _ => none

def evalBoxPhiOnly (yIv bIv : Iv) : Option Iv :=
  let yc := fdivN (yIv.lo + yIv.hi) 2
  let bc := fdivN (bIv.lo + bIv.hi) 2
  match yPhiTable.find? yc, bTable.find? bc with
  | some ye, some be =>
    let dy : Iv := ⟨yIv.lo - yc, yIv.hi - yc⟩
    let db : Iv := ⟨bIv.lo - bc, bIv.hi - bc⟩
    let hy := max (yIv.hi - yc) (yc - yIv.lo)
    let hb := max (bIv.hi - bc) (bc - bIv.lo)
    let hy2 := cdivN (hy * hy) 100000000; let hyhb := cdivN (hy * hb) 100000000; let hb2 := cdivN (hb * hb) 100000000
    let b2Hi := (Iv.sq (Iv.pt bc)).hi
    let yC := Iv.pt yc
    let eP0 := cdivN (b2Hi * (2 * E0_0 + cdivN (yc * E0_1) 100000000)) 100000000
    let ePy := cdivN (b2Hi * (3 * E0_1 + cdivN (yc * E0_2) 100000000)) 100000000
    let ePb := cdivN (bc * (2 * E1_0 + cdivN (yc * E1_1) 100000000)) 100000000
    let J0 := Iv.pad (dotRaw ye.wp0 be.g0) eP0
    let Jy := Iv.pad (dotRaw ye.wp1 be.g0) ePy
    let Jb := Iv.pad (dotRaw ye.wp0 be.g1) ePb
    let invd := Iv.invPos (Iv.add Iv.one (Iv.sq yC))
    let invd2 := Iv.sq invd; let invd3 := Iv.mul invd2 invd
    let Phi := Iv.sub (scaleInt 2 invd2) J0
    let Phiy := Iv.sub (Iv.neg (scaleInt 8 (scalePos yc invd3))) Jy
    let Phib := Iv.neg Jb
    let yhi := yIv.hi
    let M_yy := 8 * S + 6 * yhi; let M_yb := 420000000 + 5 * yhi; let M_bb := 240000000 + 5 * yhi
    let remP := cdivN (M_yy * hy2) 200000000 + cdivN (M_yb * hyhb) 100000000 + cdivN (M_bb * hb2) 200000000
    some (Iv.pad (Iv.add Phi (Iv.add (Iv.mul dy Phiy) (Iv.mul db Phib))) remP)
  | _, _ => none

def predR1_a (yIv bIv : Iv) : Bool :=
  match evalBoxFull yIv bIv with
  | some (fB, _, pB) => decide (0 ≤ fB.lo ∧ 0 ≤ pB.lo)
  | none => false

def predR1_b (yIv bIv : Iv) : Bool :=
  match evalBoxFull yIv bIv with
  | some (fB, hB, pB) =>
    let comb := Iv.add fB (Iv.mul (Iv.sub yIv (Iv.pt 50000000)) pB)
    decide (0 ≤ fB.lo ∧ 60000000 ≤ hB.lo ∧ hB.hi ≤ 85000000 ∧ 0 ≤ comb.lo)
  | none => false

def predR1_c (yIv bIv : Iv) : Bool :=
  match evalBoxPhiOnly yIv bIv with
  | some pB => decide (0 ≤ pB.lo)
  | none => false

def predR1_1d_89 (bIv : Iv) : Bool :=
  match evalBoxFull (Iv.ofRat 8 9) bIv with | some (_, hB, _) => decide (hB.hi ≤ 60000000) | none => false

def predR1_1d_54 (bIv : Iv) : Bool :=
  match evalBoxFull (Iv.pt 125000000) bIv with | some (_, hB, _) => decide (hB.hi ≤ 85000000) | none => false

def predR1_1d_2 (bIv : Iv) : Bool :=
  match evalBoxFull (Iv.pt 200000000) bIv with | some (_, hB, _) => decide (60000000 ≤ hB.lo) | none => false

def predR1_1d_3 (bIv : Iv) : Bool :=
  match evalBoxFull (Iv.pt 300000000) bIv with | some (_, hB, _) => decide (80000000 ≤ hB.lo) | none => false

def predR1_1d_35 (bIv : Iv) : Bool :=
  match evalBoxFull (Iv.pt 350000000) bIv with | some (_, hB, _) => decide (85000000 ≤ hB.lo) | none => false

def predR1_1d_4 (bIv : Iv) : Bool :=
  match evalBoxFull (Iv.pt 400000000) bIv with
  | some (_, hB, _) => decide (93388430 ≤ hB.lo ∧ hB.hi ≤ 97500000) | none => false

def treeR1_a : Cover2D := (.splitY 62500000 (.splitB 50000000 (.splitY 31250000 .leaf .leaf) .leaf) (.splitB 50000000 (.splitY 93750000 (.splitB 25000000 .leaf .leaf) (.splitB 25000000 (.splitY 109375000 .leaf .leaf) (.splitY 109375000 .leaf .leaf))) (.splitY 93750000 (.splitB 75000000 .leaf .leaf) (.splitB 75000000 (.splitY 109375000 .leaf (.splitB 62500000 .leaf .leaf)) (.splitY 109375000 .leaf (.splitB 87500000 .leaf .leaf))))))
def treeR1_b : Cover2D := (.splitY 162500000 (.splitB 50000000 (.splitY 143750000 (.splitB 25000000 (.splitY 134375000 (.splitB 12500000 (.splitY 129687500 .leaf .leaf) (.splitY 129687500 .leaf .leaf)) (.splitB 12500000 .leaf .leaf)) (.splitY 134375000 (.splitB 37500000 (.splitY 129687500 .leaf .leaf) (.splitY 129687500 .leaf .leaf)) (.splitB 37500000 .leaf .leaf))) (.splitB 25000000 (.splitY 153125000 .leaf .leaf) (.splitY 153125000 .leaf .leaf))) (.splitY 143750000 (.splitB 75000000 (.splitY 134375000 (.splitB 62500000 (.splitY 129687500 .leaf .leaf) .leaf) (.splitB 62500000 .leaf .leaf)) (.splitY 134375000 (.splitB 87500000 .leaf .leaf) (.splitB 87500000 .leaf .leaf))) (.splitB 75000000 (.splitY 153125000 .leaf .leaf) (.splitY 153125000 (.splitB 87500000 .leaf .leaf) (.splitB 87500000 .leaf (.splitY 157812500 .leaf .leaf)))))) (.splitB 50000000 (.splitY 181250000 (.splitB 25000000 (.splitY 171875000 .leaf .leaf) (.splitY 171875000 .leaf .leaf)) (.splitB 25000000 (.splitY 190625000 (.splitB 12500000 .leaf .leaf) (.splitB 12500000 .leaf .leaf)) (.splitY 190625000 (.splitB 37500000 .leaf .leaf) (.splitB 37500000 .leaf .leaf)))) (.splitY 181250000 (.splitB 75000000 (.splitY 171875000 .leaf .leaf) (.splitY 171875000 (.splitB 87500000 .leaf (.splitY 167187500 (.splitB 93750000 .leaf .leaf) (.splitB 93750000 .leaf (.splitY 169531250 .leaf .leaf)))) (.splitB 87500000 .leaf (.splitY 176562500 (.splitB 93750000 .leaf (.splitY 174218750 .leaf .leaf)) (.splitB 93750000 .leaf (.splitY 178906250 .leaf .leaf)))))) (.splitB 75000000 (.splitY 190625000 (.splitB 62500000 .leaf .leaf) (.splitB 62500000 .leaf .leaf)) (.splitY 190625000 (.splitB 87500000 .leaf (.splitY 185937500 (.splitB 93750000 .leaf (.splitY 183593750 .leaf .leaf)) (.splitB 93750000 .leaf .leaf))) (.splitB 87500000 .leaf (.splitY 195312500 .leaf .leaf)))))))
def treeR1_c1 : Cover2D := (.splitB 50000000 (.splitY 231250000 (.splitB 25000000 (.splitY 215625000 (.splitB 12500000 (.splitY 207812500 (.splitB 6250000 .leaf .leaf) (.splitB 6250000 .leaf .leaf)) (.splitY 207812500 (.splitB 18750000 .leaf .leaf) (.splitB 18750000 .leaf .leaf))) (.splitB 12500000 (.splitY 223437500 (.splitB 6250000 .leaf .leaf) (.splitB 6250000 .leaf .leaf)) (.splitY 223437500 (.splitB 18750000 .leaf .leaf) (.splitB 18750000 .leaf .leaf)))) (.splitY 215625000 (.splitB 37500000 (.splitY 207812500 (.splitB 31250000 .leaf .leaf) (.splitB 31250000 .leaf .leaf)) (.splitY 207812500 (.splitB 43750000 .leaf .leaf) (.splitB 43750000 .leaf .leaf))) (.splitB 37500000 (.splitY 223437500 (.splitB 31250000 .leaf .leaf) (.splitB 31250000 .leaf .leaf)) (.splitY 223437500 (.splitB 43750000 .leaf .leaf) (.splitB 43750000 .leaf .leaf))))) (.splitB 25000000 (.splitY 246875000 (.splitB 12500000 (.splitY 239062500 (.splitB 6250000 .leaf .leaf) (.splitB 6250000 (.splitY 242968750 .leaf .leaf) (.splitY 242968750 .leaf .leaf))) (.splitY 239062500 (.splitB 18750000 .leaf .leaf) (.splitB 18750000 (.splitY 242968750 .leaf .leaf) (.splitY 242968750 .leaf .leaf)))) (.splitB 12500000 (.splitY 254687500 (.splitB 6250000 (.splitY 250781250 .leaf .leaf) (.splitY 250781250 .leaf .leaf)) (.splitB 6250000 (.splitY 258593750 .leaf .leaf) (.splitY 258593750 .leaf .leaf))) (.splitY 254687500 (.splitB 18750000 (.splitY 250781250 .leaf .leaf) (.splitY 250781250 .leaf .leaf)) (.splitB 18750000 (.splitY 258593750 .leaf .leaf) (.splitY 258593750 .leaf .leaf))))) (.splitY 246875000 (.splitB 37500000 (.splitY 239062500 (.splitB 31250000 .leaf .leaf) (.splitB 31250000 (.splitY 242968750 .leaf .leaf) (.splitY 242968750 .leaf .leaf))) (.splitY 239062500 (.splitB 43750000 .leaf .leaf) (.splitB 43750000 (.splitY 242968750 .leaf .leaf) (.splitY 242968750 .leaf .leaf)))) (.splitB 37500000 (.splitY 254687500 (.splitB 31250000 (.splitY 250781250 .leaf .leaf) (.splitY 250781250 .leaf .leaf)) (.splitB 31250000 (.splitY 258593750 .leaf .leaf) (.splitY 258593750 .leaf .leaf))) (.splitY 254687500 (.splitB 43750000 (.splitY 250781250 .leaf .leaf) (.splitY 250781250 .leaf .leaf)) (.splitB 43750000 (.splitY 258593750 .leaf .leaf) (.splitY 258593750 .leaf .leaf))))))) (.splitY 231250000 (.splitB 75000000 (.splitY 215625000 (.splitB 62500000 (.splitY 207812500 (.splitB 56250000 .leaf .leaf) (.splitB 56250000 .leaf .leaf)) (.splitY 207812500 (.splitB 68750000 .leaf .leaf) (.splitB 68750000 .leaf .leaf))) (.splitB 62500000 (.splitY 223437500 (.splitB 56250000 .leaf .leaf) (.splitB 56250000 .leaf .leaf)) (.splitY 223437500 (.splitB 68750000 .leaf .leaf) (.splitB 68750000 .leaf .leaf)))) (.splitY 215625000 (.splitB 87500000 (.splitY 207812500 (.splitB 81250000 .leaf .leaf) (.splitB 81250000 .leaf .leaf)) (.splitY 207812500 (.splitB 93750000 (.splitY 203906250 .leaf .leaf) (.splitY 203906250 (.splitB 96875000 .leaf (.splitY 201953125 (.splitB 98437500 .leaf .leaf) .leaf)) .leaf)) (.splitB 93750000 .leaf .leaf))) (.splitB 87500000 (.splitY 223437500 (.splitB 81250000 .leaf .leaf) (.splitB 81250000 .leaf .leaf)) (.splitY 223437500 (.splitB 93750000 .leaf .leaf) (.splitB 93750000 .leaf .leaf))))) (.splitB 75000000 (.splitY 246875000 (.splitB 62500000 (.splitY 239062500 (.splitB 56250000 .leaf .leaf) (.splitB 56250000 .leaf .leaf)) (.splitY 239062500 (.splitB 68750000 .leaf .leaf) (.splitB 68750000 .leaf .leaf))) (.splitB 62500000 (.splitY 254687500 (.splitB 56250000 (.splitY 250781250 .leaf .leaf) (.splitY 250781250 .leaf .leaf)) (.splitB 56250000 (.splitY 258593750 .leaf .leaf) (.splitY 258593750 .leaf .leaf))) (.splitY 254687500 (.splitB 68750000 .leaf .leaf) (.splitB 68750000 (.splitY 258593750 .leaf .leaf) (.splitY 258593750 .leaf .leaf))))) (.splitY 246875000 (.splitB 87500000 (.splitY 239062500 (.splitB 81250000 .leaf .leaf) (.splitB 81250000 .leaf .leaf)) (.splitY 239062500 (.splitB 93750000 .leaf .leaf) (.splitB 93750000 .leaf .leaf))) (.splitB 87500000 (.splitY 254687500 (.splitB 81250000 .leaf .leaf) (.splitB 81250000 .leaf .leaf)) (.splitY 254687500 (.splitB 93750000 .leaf .leaf) (.splitB 93750000 .leaf .leaf)))))))
def treeR1_c2 : Cover2D := (.splitB 50000000 (.splitB 25000000 (.splitY 278125000 (.splitB 12500000 (.splitY 270312500 (.splitB 6250000 (.splitY 266406250 .leaf .leaf) (.splitY 266406250 .leaf .leaf)) (.splitB 6250000 (.splitY 274218750 .leaf .leaf) (.splitY 274218750 .leaf .leaf))) (.splitY 270312500 (.splitB 18750000 (.splitY 266406250 .leaf .leaf) (.splitY 266406250 .leaf .leaf)) (.splitB 18750000 (.splitY 274218750 .leaf .leaf) (.splitY 274218750 .leaf .leaf)))) (.splitB 12500000 (.splitY 285937500 (.splitB 6250000 (.splitY 282031250 .leaf (.splitB 3125000 .leaf .leaf)) (.splitY 282031250 .leaf (.splitB 9375000 .leaf .leaf))) (.splitB 6250000 (.splitY 289843750 (.splitB 3125000 .leaf .leaf) (.splitB 3125000 .leaf .leaf)) (.splitY 289843750 (.splitB 9375000 .leaf .leaf) (.splitB 9375000 .leaf .leaf)))) (.splitY 285937500 (.splitB 18750000 (.splitY 282031250 .leaf (.splitB 15625000 .leaf .leaf)) (.splitY 282031250 .leaf .leaf)) (.splitB 18750000 (.splitY 289843750 (.splitB 15625000 .leaf .leaf) (.splitB 15625000 .leaf .leaf)) (.splitY 289843750 (.splitB 21875000 .leaf .leaf) (.splitB 21875000 .leaf .leaf)))))) (.splitY 278125000 (.splitB 37500000 (.splitY 270312500 (.splitB 31250000 (.splitY 266406250 .leaf .leaf) (.splitY 266406250 .leaf .leaf)) (.splitB 31250000 (.splitY 274218750 .leaf .leaf) (.splitY 274218750 .leaf .leaf))) (.splitY 270312500 (.splitB 43750000 (.splitY 266406250 .leaf .leaf) (.splitY 266406250 .leaf .leaf)) (.splitB 43750000 (.splitY 274218750 .leaf .leaf) (.splitY 274218750 .leaf .leaf)))) (.splitB 37500000 (.splitY 285937500 (.splitB 31250000 (.splitY 282031250 .leaf .leaf) (.splitY 282031250 .leaf .leaf)) (.splitB 31250000 (.splitY 289843750 (.splitB 28125000 .leaf .leaf) (.splitB 28125000 .leaf .leaf)) (.splitY 289843750 .leaf (.splitB 34375000 .leaf .leaf)))) (.splitY 285937500 (.splitB 43750000 (.splitY 282031250 .leaf .leaf) (.splitY 282031250 .leaf .leaf)) (.splitB 43750000 (.splitY 289843750 .leaf (.splitB 40625000 .leaf .leaf)) (.splitY 289843750 .leaf .leaf)))))) (.splitB 75000000 (.splitY 278125000 (.splitB 62500000 (.splitY 270312500 (.splitB 56250000 (.splitY 266406250 .leaf .leaf) (.splitY 266406250 .leaf .leaf)) (.splitB 56250000 (.splitY 274218750 .leaf .leaf) (.splitY 274218750 .leaf .leaf))) (.splitY 270312500 (.splitB 68750000 (.splitY 266406250 .leaf .leaf) (.splitY 266406250 .leaf .leaf)) (.splitB 68750000 (.splitY 274218750 .leaf .leaf) (.splitY 274218750 .leaf .leaf)))) (.splitB 62500000 (.splitY 285937500 (.splitB 56250000 (.splitY 282031250 .leaf .leaf) (.splitY 282031250 .leaf .leaf)) (.splitB 56250000 (.splitY 289843750 .leaf .leaf) (.splitY 289843750 .leaf .leaf))) (.splitY 285937500 (.splitB 68750000 (.splitY 282031250 .leaf .leaf) (.splitY 282031250 .leaf .leaf)) (.splitB 68750000 (.splitY 289843750 .leaf .leaf) (.splitY 289843750 .leaf .leaf))))) (.splitY 278125000 (.splitB 87500000 (.splitY 270312500 (.splitB 81250000 (.splitY 266406250 .leaf .leaf) .leaf) (.splitB 81250000 (.splitY 274218750 .leaf .leaf) (.splitY 274218750 .leaf .leaf))) (.splitY 270312500 (.splitB 93750000 .leaf .leaf) (.splitB 93750000 .leaf .leaf))) (.splitB 87500000 (.splitY 285937500 (.splitB 81250000 (.splitY 282031250 .leaf .leaf) (.splitY 282031250 .leaf .leaf)) (.splitB 81250000 (.splitY 289843750 .leaf .leaf) (.splitY 289843750 .leaf .leaf))) (.splitY 285937500 (.splitB 93750000 (.splitY 282031250 .leaf .leaf) .leaf) (.splitB 93750000 (.splitY 289843750 .leaf .leaf) (.splitY 289843750 .leaf .leaf)))))))
def treeR1_c3 : Cover2D := (.splitB 25000000 (.splitY 309375000 (.splitB 12500000 (.splitY 301562500 (.splitB 6250000 (.splitY 297656250 (.splitB 3125000 .leaf .leaf) (.splitB 3125000 .leaf .leaf)) (.splitY 297656250 (.splitB 9375000 .leaf .leaf) (.splitB 9375000 .leaf .leaf))) (.splitB 6250000 (.splitY 305468750 (.splitB 3125000 .leaf .leaf) (.splitB 3125000 .leaf .leaf)) (.splitY 305468750 (.splitB 9375000 .leaf .leaf) (.splitB 9375000 .leaf .leaf)))) (.splitY 301562500 (.splitB 18750000 (.splitY 297656250 (.splitB 15625000 .leaf .leaf) (.splitB 15625000 .leaf .leaf)) (.splitY 297656250 (.splitB 21875000 .leaf .leaf) (.splitB 21875000 .leaf .leaf))) (.splitB 18750000 (.splitY 305468750 (.splitB 15625000 .leaf .leaf) (.splitB 15625000 .leaf .leaf)) (.splitY 305468750 (.splitB 21875000 .leaf .leaf) (.splitB 21875000 .leaf .leaf))))) (.splitB 12500000 (.splitY 317187500 (.splitB 6250000 (.splitY 313281250 (.splitB 3125000 .leaf .leaf) (.splitB 3125000 .leaf .leaf)) (.splitY 313281250 (.splitB 9375000 .leaf .leaf) (.splitB 9375000 .leaf .leaf))) (.splitB 6250000 (.splitY 321093750 (.splitB 3125000 .leaf .leaf) (.splitB 3125000 .leaf .leaf)) (.splitY 321093750 (.splitB 9375000 .leaf .leaf) (.splitB 9375000 .leaf .leaf)))) (.splitY 317187500 (.splitB 18750000 (.splitY 313281250 (.splitB 15625000 .leaf .leaf) (.splitB 15625000 .leaf .leaf)) (.splitY 313281250 (.splitB 21875000 .leaf .leaf) (.splitB 21875000 .leaf .leaf))) (.splitB 18750000 (.splitY 321093750 (.splitB 15625000 .leaf .leaf) (.splitB 15625000 .leaf .leaf)) (.splitY 321093750 (.splitB 21875000 .leaf .leaf) (.splitB 21875000 .leaf .leaf)))))) (.splitY 309375000 (.splitB 37500000 (.splitY 301562500 (.splitB 31250000 (.splitY 297656250 (.splitB 28125000 .leaf .leaf) (.splitB 28125000 .leaf .leaf)) (.splitY 297656250 (.splitB 34375000 .leaf .leaf) (.splitB 34375000 .leaf .leaf))) (.splitB 31250000 (.splitY 305468750 (.splitB 28125000 .leaf .leaf) (.splitB 28125000 .leaf .leaf)) (.splitY 305468750 (.splitB 34375000 .leaf .leaf) (.splitB 34375000 .leaf .leaf)))) (.splitY 301562500 (.splitB 43750000 (.splitY 297656250 (.splitB 40625000 .leaf .leaf) (.splitB 40625000 .leaf .leaf)) (.splitY 297656250 .leaf (.splitB 46875000 .leaf .leaf))) (.splitB 43750000 (.splitY 305468750 (.splitB 40625000 .leaf .leaf) (.splitB 40625000 .leaf .leaf)) (.splitY 305468750 (.splitB 46875000 .leaf .leaf) (.splitB 46875000 .leaf .leaf))))) (.splitB 37500000 (.splitY 317187500 (.splitB 31250000 (.splitY 313281250 (.splitB 28125000 .leaf .leaf) (.splitB 28125000 .leaf .leaf)) (.splitY 313281250 (.splitB 34375000 .leaf .leaf) (.splitB 34375000 .leaf .leaf))) (.splitB 31250000 (.splitY 321093750 (.splitB 28125000 .leaf .leaf) (.splitB 28125000 .leaf .leaf)) (.splitY 321093750 (.splitB 34375000 .leaf .leaf) (.splitB 34375000 .leaf .leaf)))) (.splitY 317187500 (.splitB 43750000 (.splitY 313281250 (.splitB 40625000 .leaf .leaf) (.splitB 40625000 .leaf .leaf)) (.splitY 313281250 (.splitB 46875000 .leaf .leaf) (.splitB 46875000 .leaf .leaf))) (.splitB 43750000 (.splitY 321093750 (.splitB 40625000 .leaf .leaf) (.splitB 40625000 .leaf .leaf)) (.splitY 321093750 (.splitB 46875000 .leaf .leaf) (.splitB 46875000 .leaf .leaf)))))))
def treeR1_c4 : Cover2D := (.splitB 75000000 (.splitY 309375000 (.splitB 62500000 (.splitY 301562500 (.splitB 56250000 (.splitY 297656250 .leaf .leaf) (.splitY 297656250 .leaf .leaf)) (.splitB 56250000 (.splitY 305468750 (.splitB 53125000 .leaf .leaf) (.splitB 53125000 .leaf .leaf)) (.splitY 305468750 .leaf (.splitB 59375000 .leaf .leaf)))) (.splitY 301562500 (.splitB 68750000 (.splitY 297656250 .leaf .leaf) (.splitY 297656250 .leaf .leaf)) (.splitB 68750000 (.splitY 305468750 .leaf .leaf) (.splitY 305468750 .leaf .leaf)))) (.splitB 62500000 (.splitY 317187500 (.splitB 56250000 (.splitY 313281250 (.splitB 53125000 .leaf .leaf) (.splitB 53125000 .leaf .leaf)) (.splitY 313281250 (.splitB 59375000 .leaf .leaf) (.splitB 59375000 .leaf .leaf))) (.splitB 56250000 (.splitY 321093750 (.splitB 53125000 .leaf .leaf) (.splitB 53125000 .leaf .leaf)) (.splitY 321093750 (.splitB 59375000 .leaf .leaf) (.splitB 59375000 .leaf .leaf)))) (.splitY 317187500 (.splitB 68750000 (.splitY 313281250 .leaf (.splitB 65625000 .leaf .leaf)) (.splitY 313281250 .leaf .leaf)) (.splitB 68750000 (.splitY 321093750 (.splitB 65625000 .leaf .leaf) (.splitB 65625000 .leaf .leaf)) (.splitY 321093750 (.splitB 71875000 .leaf .leaf) (.splitB 71875000 .leaf .leaf)))))) (.splitY 309375000 (.splitB 87500000 (.splitY 301562500 (.splitB 81250000 (.splitY 297656250 .leaf .leaf) (.splitY 297656250 .leaf .leaf)) (.splitB 81250000 (.splitY 305468750 .leaf .leaf) (.splitY 305468750 .leaf .leaf))) (.splitY 301562500 (.splitB 93750000 (.splitY 297656250 .leaf .leaf) (.splitY 297656250 .leaf .leaf)) (.splitB 93750000 (.splitY 305468750 .leaf .leaf) (.splitY 305468750 .leaf .leaf)))) (.splitB 87500000 (.splitY 317187500 (.splitB 81250000 (.splitY 313281250 .leaf .leaf) (.splitY 313281250 .leaf .leaf)) (.splitB 81250000 (.splitY 321093750 .leaf .leaf) (.splitY 321093750 .leaf .leaf))) (.splitY 317187500 (.splitB 93750000 (.splitY 313281250 .leaf .leaf) (.splitY 313281250 .leaf .leaf)) (.splitB 93750000 (.splitY 321093750 .leaf .leaf) (.splitY 321093750 .leaf .leaf))))))
def treeR1_1d_89 : Cover1D := (.split 50000000 .leaf .leaf)
def treeR1_1d_54 : Cover1D := (.split 50000000 .leaf .leaf)
def treeR1_1d_2 : Cover1D := (.split 50000000 .leaf (.split 75000000 .leaf .leaf))
def treeR1_1d_3 : Cover1D := (.split 50000000 (.split 25000000 .leaf (.split 37500000 .leaf .leaf)) (.split 75000000 (.split 62500000 .leaf .leaf) (.split 87500000 .leaf .leaf)))
def treeR1_1d_35 : Cover1D := (.split 50000000 (.split 25000000 (.split 12500000 .leaf .leaf) (.split 37500000 .leaf .leaf)) (.split 75000000 (.split 62500000 .leaf .leaf) (.split 87500000 .leaf .leaf)))
def treeR1_1d_4 : Cover1D := (.split 50000000 (.split 25000000 (.split 12500000 (.split 6250000 (.split 3125000 .leaf .leaf) (.split 9375000 .leaf .leaf)) (.split 18750000 (.split 15625000 .leaf .leaf) (.split 21875000 .leaf .leaf))) (.split 37500000 (.split 31250000 (.split 28125000 .leaf .leaf) (.split 34375000 .leaf .leaf)) (.split 43750000 (.split 40625000 .leaf .leaf) (.split 46875000 .leaf .leaf)))) (.split 75000000 (.split 62500000 (.split 56250000 (.split 53125000 .leaf .leaf) .leaf) (.split 68750000 .leaf .leaf)) (.split 87500000 (.split 81250000 .leaf (.split 84375000 .leaf .leaf)) (.split 93750000 (.split 90625000 .leaf .leaf) (.split 96875000 (.split 95312500 .leaf .leaf) (.split 98437500 .leaf (.split 99218750 .leaf (.split 99609375 .leaf .leaf))))))))

theorem certR1_a_ok : checkCover2D predR1_a treeR1_a 0 125000000 0 S = true := by decide +kernel
theorem certR1_b_ok : checkCover2D predR1_b treeR1_b 125000000 200000000 0 S = true := by decide +kernel
theorem certR1_c1_ok : checkCover2D predR1_c treeR1_c1 200000000 262500000 0 S = true := by decide +kernel
theorem certR1_c2_ok : checkCover2D predR1_c treeR1_c2 262500000 293750000 0 S = true := by decide +kernel
theorem certR1_c3_ok : checkCover2D predR1_c treeR1_c3 293750000 325000000 0 50000000 = true := by decide +kernel
theorem certR1_c4_ok : checkCover2D predR1_c treeR1_c4 293750000 325000000 50000000 S = true := by decide +kernel
theorem certR1_1d_89_ok : checkCover1D predR1_1d_89 treeR1_1d_89 0 S = true := by decide +kernel
theorem certR1_1d_54_ok : checkCover1D predR1_1d_54 treeR1_1d_54 0 S = true := by decide +kernel
theorem certR1_1d_2_ok : checkCover1D predR1_1d_2 treeR1_1d_2 0 S = true := by decide +kernel
theorem certR1_1d_3_ok : checkCover1D predR1_1d_3 treeR1_1d_3 0 S = true := by decide +kernel
theorem certR1_1d_35_ok : checkCover1D predR1_1d_35 treeR1_1d_35 0 S = true := by decide +kernel
theorem certR1_1d_4_ok : checkCover1D predR1_1d_4 treeR1_1d_4 0 S = true := by decide +kernel

end FSC_CompactCerts

end

/-! ## Part 4b-1: Soundness of fast interval primitives and lookup tables -/
section

open MeasureTheory Set Filter Topology Real
open FSC FSC_Interval FSC_CompactCerts

namespace FSC_Compact

/-! ### Section 4.1: Soundness of `sincosNat100`, `sincosIvFast`, `dotRaw`, `Cover2D`, `Cover1D`, `BTree` -/

lemma int_cast_nn {z : ℤ} (h : 0 ≤ z) : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast h

lemma fdivN_eq (a : ℤ) {b : ℕ} (hb : 0 < b) : fdivN a b = fdiv a (b : ℤ) := by
  dsimp only [fdivN, fdiv]
  cases a with
  | ofNat n =>
    change ((n / b : ℕ) : ℤ) = (n : ℤ) / (b : ℤ)
    exact (Int.natCast_ediv n b).symm
  | negSucc n =>
    change Int.negSucc (n / b) = Int.negSucc n / (b : ℤ)
    have hb0 : (b : ℤ) ≠ 0 := by omega
    have hmul := Int.mul_ediv_add_emod (Int.negSucc n) (b : ℤ)
    have hr1 := Int.emod_nonneg (Int.negSucc n) hb0
    have hr2 := Int.emod_lt_of_pos (Int.negSucc n) (Int.natCast_pos.mpr hb)
    have hq : b * (n / b) + n % b = n := Nat.div_add_mod n b
    have hr := Nat.mod_lt n hb
    have h1 : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl
    have h2 : Int.negSucc (n / b) = -((n / b + 1 : ℕ) : ℤ) := rfl
    rw [h1] at hmul hr1 hr2
    rw [h2, h1]
    have hqZ : (b : ℤ) * ((n / b : ℕ) : ℤ) + ((n % b : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast hq
    have hr0 : (0 : ℤ) ≤ ((n % b : ℕ) : ℤ) := Nat.cast_nonneg _
    have hrZ : ((n % b : ℕ) : ℤ) < (b : ℤ) := by exact_mod_cast hr
    have hbZ : (0 : ℤ) < (b : ℤ) := Int.natCast_pos.mpr hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : -((n / b + 1 : ℕ) : ℤ) + 1 ≤ -((n + 1 : ℕ) : ℤ) / (b : ℤ) := hlt
      have hm := mul_le_mul_of_nonneg_left hle hbZ.le
      push_cast at hm hmul hr1 hr2 hqZ hr0 hrZ hbZ; nlinarith
    · have hle : -((n + 1 : ℕ) : ℤ) / (b : ℤ) + 1 ≤ -((n / b + 1 : ℕ) : ℤ) := hgt
      have hm := mul_le_mul_of_nonneg_left hle hbZ.le
      push_cast at hm hmul hr1 hr2 hqZ hr0 hrZ hbZ; nlinarith

lemma cdivN_eq (a : ℤ) {b : ℕ} (hb : 0 < b) : cdivN a b = cdiv a (b : ℤ) := by
  dsimp only [cdivN, cdiv]
  cases a with
  | ofNat n =>
    cases n with
    | zero =>
      have h1 : (0 + b - 1) / b = 0 := Nat.div_eq_of_lt (by omega)
      change (((0 + b - 1) / b : ℕ) : ℤ) = -(-(0 : ℤ) / (b : ℤ))
      rw [h1]; simp
    | succ m =>
      change (((m + 1 + b - 1) / b : ℕ) : ℤ) = -(-((m + 1 : ℕ) : ℤ) / (b : ℤ))
      have h1 : (m + 1 + b - 1) / b = m / b + 1 := by
        have : m + 1 + b - 1 = m + b := by omega
        rw [this, Nat.add_div_right _ hb]
      rw [h1]
      have hb0 : (b : ℤ) ≠ 0 := by omega
      have hmul := Int.mul_ediv_add_emod (-((m + 1 : ℕ) : ℤ)) (b : ℤ)
      have hr1 := Int.emod_nonneg (-((m + 1 : ℕ) : ℤ)) hb0
      have hr2 := Int.emod_lt_of_pos (-((m + 1 : ℕ) : ℤ)) (Int.natCast_pos.mpr hb)
      have hqZ : (b : ℤ) * ((m / b : ℕ) : ℤ) + ((m % b : ℕ) : ℤ) = (m : ℤ) := by exact_mod_cast Nat.div_add_mod m b
      have hr0 : (0 : ℤ) ≤ ((m % b : ℕ) : ℤ) := Nat.cast_nonneg _
      have hrZ : ((m % b : ℕ) : ℤ) < (b : ℤ) := by exact_mod_cast Nat.mod_lt m hb
      have hbZ : (0 : ℤ) < (b : ℤ) := Int.natCast_pos.mpr hb
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((m / b + 1 : ℕ) : ℤ) + 1 ≤ -(-((m + 1 : ℕ) : ℤ) / (b : ℤ)) := hlt
        have hm := mul_le_mul_of_nonneg_left (show -((m + 1 : ℕ) : ℤ) / (b : ℤ) ≤ -(((m / b + 1 : ℕ) : ℤ) + 1) by omega) hbZ.le
        push_cast at hm hmul hr1 hr2 hqZ hr0 hrZ hbZ; nlinarith
      · have hle : -(-((m + 1 : ℕ) : ℤ) / (b : ℤ)) + 1 ≤ ((m / b + 1 : ℕ) : ℤ) := hgt
        have hm := mul_le_mul_of_nonneg_left (show -((m / b + 1 : ℕ) : ℤ) + 1 ≤ -((m + 1 : ℕ) : ℤ) / (b : ℤ) by omega) hbZ.le
        push_cast at hm hmul hr1 hr2 hqZ hr0 hrZ hbZ; nlinarith
  | negSucc n =>
    change -(((n + 1) / b : ℕ) : ℤ) = -(-(Int.negSucc n) / (b : ℤ))
    have h1 : -(Int.negSucc n) = ((n + 1 : ℕ) : ℤ) := by omega
    rw [h1, Int.natCast_ediv]

lemma intMulN_eq (a b : ℤ) : intMulN a b = a * b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => rfl
    | negSucc n =>
      cases m with
      | zero => simp [intMulN]
      | succ m =>
        dsimp only [intMulN]
        have hpos : 1 ≤ (m + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos n)
        have h1 : Int.negSucc ((m + 1) * (n + 1) - 1) = -(((m + 1) * (n + 1) : ℕ) : ℤ) := by omega
        have h2 : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
        have h3 : Int.ofNat (m + 1) = ((m + 1 : ℕ) : ℤ) := rfl
        rw [h1, h2, h3]; push_cast; ring
  | negSucc m =>
    cases b with
    | ofNat n =>
      cases n with
      | zero => simp [intMulN]
      | succ n =>
        dsimp only [intMulN]
        have hpos : 1 ≤ (m + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos n)
        have h1 : Int.negSucc ((m + 1) * (n + 1) - 1) = -(((m + 1) * (n + 1) : ℕ) : ℤ) := by omega
        have h2 : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := by omega
        have h3 : Int.ofNat (n + 1) = ((n + 1 : ℕ) : ℤ) := rfl
        rw [h1, h2, h3]; push_cast; ring
    | negSucc n =>
      dsimp only [intMulN]
      have h1 : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := by omega
      have h2 : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
      have h3 : Int.ofNat ((m + 1) * (n + 1)) = (((m + 1) * (n + 1) : ℕ) : ℤ) := rfl
      rw [h1, h2, h3]; push_cast; ring

lemma intMinN_eq (a b : ℤ) : intMinN a b = min a b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change (if Nat.ble m n = true then (m : ℤ) else (n : ℤ)) = min (m : ℤ) (n : ℤ)
      by_cases h : m ≤ n
      · rw [if_pos (Nat.ble_eq.mpr h)]; omega
      · rw [if_neg (by rw [Nat.ble_eq]; exact h)]; omega
    | negSucc n =>
      change Int.negSucc n = min (m : ℤ) (Int.negSucc n); omega
  | negSucc m =>
    cases b with
    | ofNat n =>
      change Int.negSucc m = min (Int.negSucc m) (n : ℤ); omega
    | negSucc n =>
      change (if Nat.ble n m = true then Int.negSucc m else Int.negSucc n) = min (Int.negSucc m) (Int.negSucc n)
      by_cases h : n ≤ m
      · rw [if_pos (Nat.ble_eq.mpr h)]; omega
      · rw [if_neg (by rw [Nat.ble_eq]; exact h)]; omega

lemma intMaxN_eq (a b : ℤ) : intMaxN a b = max a b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change (if Nat.ble m n = true then (n : ℤ) else (m : ℤ)) = max (m : ℤ) (n : ℤ)
      by_cases h : m ≤ n
      · rw [if_pos (Nat.ble_eq.mpr h)]; omega
      · rw [if_neg (by rw [Nat.ble_eq]; exact h)]; omega
    | negSucc n =>
      change (m : ℤ) = max (m : ℤ) (Int.negSucc n); omega
  | negSucc m =>
    cases b with
    | ofNat n =>
      change (n : ℤ) = max (Int.negSucc m) (n : ℤ); omega
    | negSucc n =>
      change (if Nat.ble n m = true then Int.negSucc n else Int.negSucc m) = max (Int.negSucc m) (Int.negSucc n)
      by_cases h : n ≤ m
      · rw [if_pos (Nat.ble_eq.mpr h)]; omega
      · rw [if_neg (by rw [Nat.ble_eq]; exact h)]; omega

lemma mulNat_eq (A B : Iv) : mulNat A B = Iv.mul A B := by
  dsimp only [mulNat, Iv.mul]
  simp only [intMulN_eq, intMinN_eq, intMaxN_eq]
  rw [fdivN_eq _ (by norm_num), cdivN_eq _ (by norm_num)]
  rfl

lemma mulNat_mem {A B : Iv} {x y : ℝ} (hx : A.mem x) (hy : B.mem y) : (mulNat A B).mem (x * y) := by
  rw [mulNat_eq]; exact Iv.mem_mul hx hy

lemma divPosInt_mem {A : Iv} {x : ℝ} (hx : A.mem x) {d : ℕ} (hd : 0 < d) :
    (divPosInt A d).mem (x / (d : ℝ)) := by
  dsimp only [Iv.mem, divPosInt]
  rw [fdivN_eq A.lo hd, cdivN_eq A.hi hd]
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdZ : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd
  constructor
  · calc ((fdiv A.lo (d : ℤ) : ℤ) : ℝ) / SR
        ≤ ((A.lo : ℝ) / (d : ℝ)) / SR := div_le_div_of_nonneg_right (by simpa using fdiv_le_div hdZ) SR_pos.le
      _ = ((A.lo : ℝ) / SR) / (d : ℝ) := by ring
      _ ≤ x / (d : ℝ) := div_le_div_of_nonneg_right hx.1 hdR.le
  · calc x / (d : ℝ) ≤ ((A.hi : ℝ) / SR) / (d : ℝ) := div_le_div_of_nonneg_right hx.2 hdR.le
      _ = ((A.hi : ℝ) / (d : ℝ)) / SR := by ring
      _ ≤ ((cdiv A.hi (d : ℤ) : ℤ) : ℝ) / SR := div_le_div_of_nonneg_right (by simpa using div_le_cdiv hdZ) SR_pos.le

lemma scalePos_mem {t : ℤ} (ht : 0 ≤ t) {A : Iv} {x : ℝ} (hx : A.mem x) :
    (scalePos t A).mem (((t : ℝ) / SR) * x) := by
  dsimp only [Iv.mem, scalePos]
  rw [fdivN_eq _ (by norm_num), cdivN_eq _ (by norm_num)]
  have htR : (0 : ℝ) ≤ (t : ℝ) := int_cast_nn ht
  have hS : (0 : ℤ) < S := by norm_num [S]
  have hSR_eq : ((100000000 : ℕ) : ℤ) = S := rfl
  rw [hSR_eq]
  constructor
  · calc ((fdiv (t * A.lo) S : ℤ) : ℝ) / SR
        ≤ (((t * A.lo : ℤ) : ℝ) / SR) / SR := div_le_div_of_nonneg_right (fdiv_le_div hS) SR_pos.le
      _ = ((t : ℝ) / SR) * ((A.lo : ℝ) / SR) := by push_cast; ring
      _ ≤ ((t : ℝ) / SR) * x := mul_le_mul_of_nonneg_left hx.1 (div_nonneg htR SR_pos.le)
  · calc ((t : ℝ) / SR) * x ≤ ((t : ℝ) / SR) * ((A.hi : ℝ) / SR) := mul_le_mul_of_nonneg_left hx.2 (div_nonneg htR SR_pos.le)
      _ = (((t * A.hi : ℤ) : ℝ) / SR) / SR := by push_cast; ring
      _ ≤ ((cdiv (t * A.hi) S : ℤ) : ℝ) / SR := div_le_div_of_nonneg_right (div_le_cdiv hS) SR_pos.le

lemma scaleInt_mem {n : ℤ} (hn : 0 ≤ n) {A : Iv} {x : ℝ} (hx : A.mem x) :
    (scaleInt n A).mem ((n : ℝ) * x) := by
  dsimp only [Iv.mem, scaleInt]
  have hnR : (0 : ℝ) ≤ (n : ℝ) := int_cast_nn hn
  push_cast; rw [mul_div_assoc, mul_div_assoc]
  exact ⟨mul_le_mul_of_nonneg_left hx.1 hnR, mul_le_mul_of_nonneg_left hx.2 hnR⟩

lemma divPosPt_mem {A : Iv} {x : ℝ} (hx : A.mem x) {d : ℕ} (hd : 0 < d) :
    (divPosPt A d).mem (x / ((d : ℝ) / SR)) := by
  dsimp only [Iv.mem, divPosPt]
  rw [fdivN_eq _ hd, cdivN_eq _ hd]
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdZ : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd
  have hdiv_pos : (0 : ℝ) < (d : ℝ) / SR := div_pos hdR SR_pos
  constructor
  · calc ((fdiv (A.lo * S) (d : ℤ) : ℤ) : ℝ) / SR
        ≤ (((A.lo * S : ℤ) : ℝ) / (d : ℝ)) / SR := div_le_div_of_nonneg_right (by simpa using fdiv_le_div (a := A.lo * S) hdZ) SR_pos.le
      _ = ((A.lo : ℝ) / SR) / ((d : ℝ) / SR) := by push_cast; field_simp [SR_ne, hdR.ne']
      _ ≤ x / ((d : ℝ) / SR) := div_le_div_of_nonneg_right hx.1 hdiv_pos.le
  · calc x / ((d : ℝ) / SR) ≤ ((A.hi : ℝ) / SR) / ((d : ℝ) / SR) := div_le_div_of_nonneg_right hx.2 hdiv_pos.le
      _ = (((A.hi * S : ℤ) : ℝ) / (d : ℝ)) / SR := by push_cast; field_simp [SR_ne, hdR.ne']
      _ ≤ ((cdiv (A.hi * S) (d : ℤ) : ℤ) : ℝ) / SR := div_le_div_of_nonneg_right (by simpa using div_le_cdiv (a := A.hi * S) hdZ) SR_pos.le

lemma nat_div_err (m d : ℕ) (hd : 0 < d) :
    |((m / d : ℕ) : ℝ) - (m : ℝ) / (d : ℝ)| ≤ 1 := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1 : ((m / d : ℕ) : ℝ) * (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.div_mul_le_self m d
  have h2 : (m : ℝ) < ((m / d : ℕ) : ℝ) * (d : ℝ) + (d : ℝ) := by exact_mod_cast Nat.lt_div_mul_add hd
  have hle : ((m / d : ℕ) : ℝ) ≤ (m : ℝ) / (d : ℝ) := (le_div_iff₀ hdR).mpr h1
  have hlt : (m : ℝ) / (d : ℝ) < ((m / d : ℕ) : ℝ) + 1 := (div_lt_iff₀ hdR).mpr (by linarith)
  rw [abs_le]; constructor <;> linarith

lemma expNatSmall_err {a : ℕ} (ha : a ≤ 50000000) :
    |((expNatSmall a : ℝ) / SR) - Real.exp ((a : ℝ) / SR)| ≤ 5 / SR := by
  set r : ℝ := (a : ℝ) / SR
  have hr_nn : 0 ≤ r := by dsimp only [r]; positivity
  have hr_le : r ≤ 1 / 2 := by
    dsimp only [r]; rw [div_le_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast ha
  set e : ℝ := 1 / SR
  have he_pos : 0 < e := by dsimp only [e]; positivity
  have hSR_eq : (100000000 : ℝ) = SR := by norm_num [SR, S]
  have hstep : ∀ (q d : ℕ) (X Y : ℝ), 0 < d →
      |((q : ℝ) / SR) - X| ≤ Y →
      |(((100000000 + (a * q) / (d * 100000000) : ℕ) : ℝ) / SR) - (1 + r * X / (d : ℝ))| ≤
        e + (1 / 2) * Y / (d : ℝ) := by
    intro q d X Y hd hq
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hdiv := nat_div_err (a * q) (d * 100000000) (by positivity)
    have hdiff1 : |(((a * q) / (d * 100000000) : ℕ) : ℝ) / SR - r * ((q : ℝ) / SR) / (d : ℝ)| ≤ e := by
      have heq : (((a * q) / (d * 100000000) : ℕ) : ℝ) / SR - r * ((q : ℝ) / SR) / (d : ℝ) =
          ((((a * q) / (d * 100000000) : ℕ) : ℝ) - ((a * q : ℕ) : ℝ) / ((d * 100000000 : ℕ) : ℝ)) / SR := by
        dsimp only [r]; push_cast; rw [hSR_eq]; field_simp [SR_ne, hdR.ne']
      rw [heq, abs_div, abs_of_pos SR_pos]
      exact (div_le_div_of_nonneg_right hdiv SR_pos.le).trans_eq (by dsimp only [e])
    have hdiff2 : |r * ((q : ℝ) / SR) / (d : ℝ) - r * X / (d : ℝ)| ≤ (1 / 2) * Y / (d : ℝ) := by
      have heq : r * ((q : ℝ) / SR) / (d : ℝ) - r * X / (d : ℝ) = r * (((q : ℝ) / SR) - X) / (d : ℝ) := by ring
      rw [heq, abs_div, abs_of_pos hdR, abs_mul, abs_of_nonneg hr_nn]
      exact div_le_div_of_nonneg_right (mul_le_mul hr_le hq (abs_nonneg _) (by norm_num)) hdR.le
    have hcast : (((100000000 + (a * q) / (d * 100000000) : ℕ) : ℝ) / SR) - (1 + r * X / (d : ℝ)) =
        ((((a * q) / (d * 100000000) : ℕ) : ℝ) / SR - r * ((q : ℝ) / SR) / (d : ℝ)) +
        (r * ((q : ℝ) / SR) / (d : ℝ) - r * X / (d : ℝ)) := by
      push_cast; rw [add_div, hSR_eq, div_self SR_ne]; ring
    rw [hcast]
    exact (abs_add_le _ _).trans (add_le_add hdiff1 hdiff2)
  set P9 : ℝ := 1 + r / 9
  set P8 : ℝ := 1 + r * P9 / 8
  set P7 : ℝ := 1 + r * P8 / 7
  set P6 : ℝ := 1 + r * P7 / 6
  set P5 : ℝ := 1 + r * P6 / 5
  set P4 : ℝ := 1 + r * P5 / 4
  set P3 : ℝ := 1 + r * P4 / 3
  set P2 : ℝ := 1 + r * P3 / 2
  set P1 : ℝ := 1 + r * P2 / 1
  dsimp only [expNatSmall]
  set p9 : ℕ := 100000000 + a / 9
  set p8 : ℕ := 100000000 + (a * p9) / 800000000
  set p7 : ℕ := 100000000 + (a * p8) / 700000000
  set p6 : ℕ := 100000000 + (a * p7) / 600000000
  set p5 : ℕ := 100000000 + (a * p6) / 500000000
  set p4 : ℕ := 100000000 + (a * p5) / 400000000
  set p3 : ℕ := 100000000 + (a * p4) / 300000000
  set p2 : ℕ := 100000000 + (a * p3) / 200000000
  have hp9 : |(p9 : ℝ) / SR - P9| ≤ e := by
    have hdiv := nat_div_err a 9 (by norm_num)
    have heq : (p9 : ℝ) / SR - P9 = (((a / 9 : ℕ) : ℝ) - (a : ℝ) / 9) / SR := by
      dsimp only [p9, P9, r]; push_cast; rw [add_div, hSR_eq, div_self SR_ne]; ring
    rw [heq, abs_div, abs_of_pos SR_pos]
    exact (div_le_div_of_nonneg_right hdiv SR_pos.le).trans_eq (by dsimp only [e])
  have hp8 : |(p8 : ℝ) / SR - P8| ≤ (11 / 10) * e := (hstep p9 8 P9 e (by norm_num) hp9).trans (by linarith)
  have hp7 : |(p7 : ℝ) / SR - P7| ≤ (11 / 10) * e := (hstep p8 7 P8 ((11/10)*e) (by norm_num) hp8).trans (by linarith)
  have hp6 : |(p6 : ℝ) / SR - P6| ≤ (11 / 10) * e := (hstep p7 6 P7 ((11/10)*e) (by norm_num) hp7).trans (by linarith)
  have hp5 : |(p5 : ℝ) / SR - P5| ≤ (12 / 10) * e := (hstep p6 5 P6 ((11/10)*e) (by norm_num) hp6).trans (by linarith)
  have hp4 : |(p4 : ℝ) / SR - P4| ≤ (12 / 10) * e := (hstep p5 4 P5 ((12/10)*e) (by norm_num) hp5).trans (by linarith)
  have hp3 : |(p3 : ℝ) / SR - P3| ≤ (12 / 10) * e := (hstep p4 3 P4 ((12/10)*e) (by norm_num) hp4).trans (by linarith)
  have hp2 : |(p2 : ℝ) / SR - P2| ≤ (13 / 10) * e := (hstep p3 2 P3 ((12/10)*e) (by norm_num) hp3).trans (by linarith)
  have hp1 : |(((100000000 + (a * p2) / 100000000 : ℕ) : ℝ) / SR) - P1| ≤ (17 / 10) * e := by
    have h := hstep p2 1 P2 ((13/10)*e) (by norm_num) hp2
    simp only [Nat.cast_one, one_mul, div_one] at h
    have hP1' : P1 = 1 + r * P2 := by dsimp only [P1]; rw [div_one]
    rw [hP1']; exact h.trans (by linarith)
  have hP1_eq : P1 = 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 +
      r ^ 6 / 720 + r ^ 7 / 5040 + r ^ 8 / 40320 + r ^ 9 / 362880 := by
    dsimp only [P1, P2, P3, P4, P5, P6, P7, P8, P9]; ring
  have hbd := Real.exp_bound (x := r) (n := 10) (by rw [abs_of_nonneg hr_nn]; linarith) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one, zero_add] at hbd
  norm_num [Nat.factorial] at hbd
  have hrem : |Real.exp r - P1| ≤ e := by
    have heq : 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 +
        r ^ 6 / 720 + r ^ 7 / 5040 + r ^ 8 / 40320 + r ^ 9 / 362880 = P1 := hP1_eq.symm
    rw [heq] at hbd
    refine hbd.trans ?_
    have hr10 : |r| ^ 10 ≤ (1 / 2 : ℝ) ^ 10 := pow_le_pow_left₀ (abs_nonneg r) (by rw [abs_of_nonneg hr_nn]; exact hr_le) 10
    calc |r| ^ 10 * (11 / 36288000) ≤ (1 / 2 : ℝ) ^ 10 * (11 / 36288000) :=
          mul_le_mul_of_nonneg_right hr10 (by norm_num)
      _ ≤ e := by norm_num [e, SR, S]
  have htri := abs_add_le ((((100000000 + (a * p2) / 100000000 : ℕ) : ℝ) / SR) - P1) (P1 - Real.exp r)
  rw [sub_add_sub_cancel, abs_sub_comm P1 (Real.exp r)] at htri
  have h5 : (5 : ℝ) / SR = 5 * e := by dsimp only [e]; ring
  change |(((100000000 + (a * p2) / 100000000 : ℕ) : ℝ) / SR) - Real.exp r| ≤ 5 / SR
  calc |(((100000000 + (a * p2) / 100000000 : ℕ) : ℝ) / SR) - Real.exp r|
      ≤ |(((100000000 + (a * p2) / 100000000 : ℕ) : ℝ) / SR) - P1| + |Real.exp r - P1| := htri
    _ ≤ (17 / 10) * e + e := add_le_add hp1 hrem
    _ ≤ 5 / SR := by rw [h5]; linarith

lemma expPtFast_mem (x : ℤ) : (expPtFast x).mem (Real.exp ((x : ℝ) / SR)) := by
  set k : ℤ := fdiv (x + 50000000) 100000000
  have hk_eq : fdivN (x + 50000000) 100000000 = k := fdivN_eq _ (by norm_num)
  set r : ℤ := x - k * 100000000
  have hr_bd : r.natAbs ≤ 50000000 := by
    have hrem1 : 0 ≤ (x + 50000000) % 100000000 := Int.emod_nonneg _ (by norm_num)
    have hrem2 : (x + 50000000) % 100000000 < 100000000 := Int.emod_lt_of_pos _ (by norm_num)
    have heq := Int.mul_ediv_add_emod (x + 50000000) 100000000
    have h1 : -50000000 ≤ r := by dsimp only [r, k, fdiv]; rw [mul_comm]; omega
    have h2 : r ≤ 50000000 := by dsimp only [r, k, fdiv]; rw [mul_comm]; omega
    omega
  set p : ℕ := expNatSmall r.natAbs
  have hp_ge : 100000000 ≤ p := by dsimp only [p, expNatSmall]; omega
  have hp_err := expNatSmall_err hr_bd
  have hsp_mem : (⟨(p : ℤ) - 5, (p : ℤ) + 5⟩ : Iv).mem (Real.exp ((r.natAbs : ℝ) / SR)) := by
    rw [abs_le] at hp_err
    dsimp only [Iv.mem]; push_cast; rw [sub_div, add_div]
    exact ⟨by linarith, by linarith⟩
  have hs_mem : (if 0 ≤ r then (⟨(p : ℤ) - 5, (p : ℤ) + 5⟩ : Iv) else Iv.invPos ⟨(p : ℤ) - 5, (p : ℤ) + 5⟩).mem
      (Real.exp ((r : ℝ) / SR)) := by
    split_ifs with hr0
    · have ha : ((r.natAbs : ℕ) : ℝ) = (r : ℝ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hr0]
      rwa [ha] at hsp_mem
    · have ha : ((r.natAbs : ℕ) : ℝ) = -(r : ℝ) := by
        have h1 : ((r.natAbs : ℕ) : ℤ) = -r := Int.ofNat_natAbs_of_nonpos (by omega)
        rw [← Int.cast_natCast, h1]; push_cast; rfl
      rw [ha, neg_div, Real.exp_neg] at hsp_mem
      have hpos : (0 : ℤ) < (p : ℤ) - 5 := by omega
      have hinv := Iv.mem_invPos hsp_mem hpos
      simpa [inv_inv] using hinv
  have hsplit : Real.exp ((x : ℝ) / SR) = Real.exp ((r : ℝ) / SR) * Real.exp (k : ℝ) := by
    rw [← Real.exp_add]; congr 1
    have hxr : (x : ℝ) = (r : ℝ) + (k : ℝ) * SR := by
      dsimp only [r, SR, S]; push_cast; ring
    rw [hxr, add_div, mul_div_cancel_right₀ _ SR_ne]
  dsimp only [expPtFast]
  rw [hk_eq, hsplit]
  by_cases hk : 0 ≤ k
  · simp only [hk, ↓reduceIte]
    have hpow : Real.exp (k : ℝ) = (Real.exp 1) ^ k.toNat := by
      rw [← Real.exp_nat_mul, mul_one]; congr 1; exact_mod_cast (Int.toNat_of_nonneg hk).symm
    rw [hpow]
    exact Iv.mem_mul hs_mem (Iv.mem_powNat eIv_mem k.toNat)
  · simp only [hk, ↓reduceIte]
    have hpow : Real.exp (k : ℝ) = (Real.exp (-1)) ^ (-k).toNat := by
      rw [← Real.exp_nat_mul]; congr 1
      have h1 : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
      have h2 : (((-k).toNat : ℕ) : ℝ) = -(k : ℝ) := by exact_mod_cast h1
      rw [h2]; ring
    rw [hpow]
    exact Iv.mem_mul hs_mem (Iv.mem_powNat eInvIv_mem (-k).toNat)

lemma expIvFast_mem {A : Iv} {x : ℝ} (hx : A.mem x) : (expIvFast A).mem (Real.exp x) :=
  ⟨(expPtFast_mem A.lo).1.trans (Real.exp_le_exp.mpr hx.1),
   (Real.exp_le_exp.mpr hx.2).trans (expPtFast_mem A.hi).2⟩

lemma logRedNat_mem (fuel : ℕ) (k : ℤ) (lo hi : ℕ) {x : ℝ}
    (hlo : (lo : ℝ) / SR ≤ x * (2 : ℝ) ^ (-k)) (hhi : x * (2 : ℝ) ^ (-k) ≤ (hi : ℝ) / SR) :
    let r := logRedNat fuel k lo hi
    (r.2.1 : ℝ) / SR ≤ x * (2 : ℝ) ^ (-r.1) ∧ x * (2 : ℝ) ^ (-r.1) ≤ (r.2.2 : ℝ) / SR := by
  induction fuel generalizing k lo hi with
  | zero => exact ⟨hlo, hhi⟩
  | succ n ih =>
    dsimp only [logRedNat]
    split_ifs with h1 h2
    · apply ih (k + 1) (lo / 2) ((hi + 1) / 2)
      · have hpow : x * (2 : ℝ) ^ (-(k + 1)) = (x * (2 : ℝ) ^ (-k)) / 2 := by
          rw [neg_add, zpow_add₀ (by norm_num), zpow_neg_one]; ring
        rw [hpow]
        have hdiv : ((lo / 2 : ℕ) : ℝ) ≤ (lo : ℝ) / 2 := by
          have : (lo / 2 : ℕ) * 2 ≤ lo := Nat.div_mul_le_self lo 2
          have hR : ((lo / 2 : ℕ) : ℝ) * 2 ≤ (lo : ℝ) := by exact_mod_cast this
          linarith
        calc ((lo / 2 : ℕ) : ℝ) / SR ≤ ((lo : ℝ) / 2) / SR := div_le_div_of_nonneg_right hdiv SR_pos.le
          _ = ((lo : ℝ) / SR) / 2 := by ring
          _ ≤ (x * (2 : ℝ) ^ (-k)) / 2 := by linarith
      · have hpow : x * (2 : ℝ) ^ (-(k + 1)) = (x * (2 : ℝ) ^ (-k)) / 2 := by
          rw [neg_add, zpow_add₀ (by norm_num), zpow_neg_one]; ring
        rw [hpow]
        have hdiv : (hi : ℝ) / 2 ≤ (((hi + 1) / 2 : ℕ) : ℝ) := by
          have : hi ≤ ((hi + 1) / 2) * 2 := by omega
          have hR : (hi : ℝ) ≤ (((hi + 1) / 2 : ℕ) : ℝ) * 2 := by exact_mod_cast this
          linarith
        calc (x * (2 : ℝ) ^ (-k)) / 2 ≤ ((hi : ℝ) / SR) / 2 := by linarith
          _ = ((hi : ℝ) / 2) / SR := by ring
          _ ≤ (((hi + 1) / 2 : ℕ) : ℝ) / SR := div_le_div_of_nonneg_right hdiv SR_pos.le
    · apply ih (k - 1) (2 * lo) (2 * hi)
      · have hpow : x * (2 : ℝ) ^ (-(k - 1)) = 2 * (x * (2 : ℝ) ^ (-k)) := by
          rw [show -(k - 1) = -k + 1 by ring, zpow_add₀ (by norm_num), zpow_one]; ring
        rw [hpow]; push_cast; rw [mul_div_assoc]; linarith
      · have hpow : x * (2 : ℝ) ^ (-(k - 1)) = 2 * (x * (2 : ℝ) ^ (-k)) := by
          rw [show -(k - 1) = -k + 1 by ring, zpow_add₀ (by norm_num), zpow_one]; ring
        rw [hpow]; push_cast; rw [mul_div_assoc]; linarith
    · exact ⟨hlo, hhi⟩

lemma logAtanhNat_err {m : ℕ} (hm1 : 70000000 ≤ m) (hm2 : m ≤ 145000000) :
    |((logAtanhNat m : ℝ) / SR) - Real.log ((m : ℝ) / SR)| ≤ 10 / SR := by
  set mR : ℝ := (m : ℝ) / SR
  have hmR_lo : 7 / 10 ≤ mR := by dsimp only [mR]; rw [le_div_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast hm1
  have hmR_hi : mR ≤ 145 / 100 := by dsimp only [mR]; rw [div_le_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast hm2
  set e : ℝ := 1 / SR
  have he_pos : 0 < e := by dsimp only [e]; positivity
  have hSR_eq : (100000000 : ℝ) = SR := by norm_num [SR, S]
  set neg := decide (m < 100000000)
  set num : ℕ := if neg then 100000000 - m else m - 100000000
  set den : ℕ := m + 100000000
  set u : ℕ := (num * 100000000) / den
  set u2 : ℕ := (u * u) / 100000000
  set p4 : ℕ := 11111111
  set p3 : ℕ := 14285714 + (u2 * p4) / 100000000
  set p2 : ℕ := 20000000 + (u2 * p3) / 100000000
  set p1 : ℕ := 33333333 + (u2 * p2) / 100000000
  set p0 : ℕ := 100000000 + (u2 * p1) / 100000000
  set lv : ℕ := (2 * u * p0) / 100000000
  set uR : ℝ := |mR - 1| / (mR + 1)
  have huR_nn : 0 ≤ uR := by dsimp only [uR]; positivity
  have huR_le : uR ≤ 1 / 5 := by
    dsimp only [uR]; rw [div_le_iff₀ (by linarith), abs_le]; constructor <;> linarith
  have hden_pos : 0 < den := by dsimp only [den]; omega
  have hnum_R : (num : ℝ) / SR = |mR - 1| := by
    dsimp only [num, neg, mR]
    by_cases hlt : m < 100000000
    · simp only [decide_eq_true hlt, ↓reduceIte]
      have hm1' : (m : ℝ) / SR < 1 := by rw [div_lt_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast hlt
      rw [Nat.cast_sub hlt.le, sub_div, Nat.cast_ofNat, hSR_eq, div_self SR_ne, abs_of_neg (by linarith)]; ring
    · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
      have hm1' : 1 ≤ (m : ℝ) / SR := by rw [le_div_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast (not_lt.mp hlt)
      rw [Nat.cast_sub (not_lt.mp hlt), sub_div, Nat.cast_ofNat, hSR_eq, div_self SR_ne, abs_of_nonneg (by linarith)]
  have hden_R : (den : ℝ) / SR = mR + 1 := by
    dsimp only [den, mR]; push_cast; rw [add_div, hSR_eq, div_self SR_ne]
  have hu_err : |(u : ℝ) / SR - uR| ≤ e := by
    have hdiv := nat_div_err (num * 100000000) den hden_pos
    have huR_eq : uR = ((num * 100000000 : ℕ) : ℝ) / (den : ℝ) / SR := by
      dsimp only [uR]; rw [← hnum_R, ← hden_R]; push_cast; rw [hSR_eq]; field_simp [SR_ne, (Nat.cast_pos.mpr hden_pos).ne']
    have heq : (u : ℝ) / SR - uR = (((u : ℝ) - ((num * 100000000 : ℕ) : ℝ) / (den : ℝ))) / SR := by
      rw [huR_eq, sub_div]
    rw [heq, abs_div, abs_of_pos SR_pos]
    exact (div_le_div_of_nonneg_right hdiv SR_pos.le).trans_eq (by dsimp only [e])
  have hu_le : (u : ℝ) / SR ≤ 1 / 5 := by
    have h1 : (u : ℝ) ≤ ((num * 100000000 : ℕ) : ℝ) / (den : ℝ) := by
      have h := Nat.div_mul_le_self (num * 100000000) den
      have hR : (u : ℝ) * (den : ℝ) ≤ ((num * 100000000 : ℕ) : ℝ) := by exact_mod_cast h
      exact (le_div_iff₀ (Nat.cast_pos.mpr hden_pos)).mpr hR
    have huR_eq : uR = ((num * 100000000 : ℕ) : ℝ) / (den : ℝ) / SR := by
      dsimp only [uR]; rw [← hnum_R, ← hden_R]; push_cast; rw [hSR_eq]; field_simp [SR_ne, (Nat.cast_pos.mpr hden_pos).ne']
    calc (u : ℝ) / SR ≤ ((num * 100000000 : ℕ) : ℝ) / (den : ℝ) / SR := div_le_div_of_nonneg_right h1 SR_pos.le
      _ = uR := huR_eq.symm
      _ ≤ 1 / 5 := huR_le
  have hu2_err : |(u2 : ℝ) / SR - uR ^ 2| ≤ (15 / 10) * e := by
    have hdiv := nat_div_err (u * u) 100000000 (by norm_num)
    have h1 : |(u2 : ℝ) / SR - ((u : ℝ) / SR) ^ 2| ≤ e := by
      have heq : (u2 : ℝ) / SR - ((u : ℝ) / SR) ^ 2 = (((u2 : ℝ) - ((u * u : ℕ) : ℝ) / 100000000)) / SR := by
        push_cast; rw [hSR_eq]; field_simp [SR_ne]
      rw [heq, abs_div, abs_of_pos SR_pos]
      exact (div_le_div_of_nonneg_right hdiv SR_pos.le).trans_eq (by dsimp only [e])
    have h2 : |((u : ℝ) / SR) ^ 2 - uR ^ 2| ≤ (2 / 5) * e := by
      have heq : ((u : ℝ) / SR) ^ 2 - uR ^ 2 = ((u : ℝ) / SR - uR) * ((u : ℝ) / SR + uR) := by ring
      have hadd_nn : 0 ≤ (u : ℝ) / SR + uR := add_nonneg (div_nonneg (Nat.cast_nonneg u) SR_pos.le) huR_nn
      rw [heq, abs_mul, abs_of_nonneg hadd_nn]
      have hsum : (u : ℝ) / SR + uR ≤ 2 / 5 := by linarith
      calc |(u : ℝ) / SR - uR| * ((u : ℝ) / SR + uR) ≤ e * (2 / 5) :=
            mul_le_mul hu_err hsum hadd_nn he_pos.le
        _ = (2 / 5) * e := by ring
    have htri := abs_add_le ((u2 : ℝ) / SR - ((u : ℝ) / SR) ^ 2) (((u : ℝ) / SR) ^ 2 - uR ^ 2)
    rw [sub_add_sub_cancel] at htri; linarith
  have hu2_le : (u2 : ℝ) / SR ≤ 1 / 25 := by
    have h1 : (u2 : ℝ) ≤ ((u * u : ℕ) : ℝ) / 100000000 := by
      have hR : (u2 : ℝ) * 100000000 ≤ ((u * u : ℕ) : ℝ) := by exact_mod_cast Nat.div_mul_le_self (u * u) 100000000
      linarith
    have h2 : (u2 : ℝ) / SR ≤ ((u : ℝ) / SR) ^ 2 := by
      calc (u2 : ℝ) / SR ≤ (((u * u : ℕ) : ℝ) / 100000000) / SR := div_le_div_of_nonneg_right h1 SR_pos.le
        _ = ((u : ℝ) / SR) ^ 2 := by push_cast; rw [hSR_eq]; ring
    nlinarith [div_nonneg (Nat.cast_nonneg u) SR_pos.le]
  have hstep : ∀ (c q : ℕ) (C X Y : ℝ),
      |(c : ℝ) / SR - C| ≤ e → |((q : ℝ) / SR) - X| ≤ Y → 0 ≤ X → X ≤ 2 →
      |(((c + (u2 * q) / 100000000 : ℕ) : ℝ) / SR) - (C + uR ^ 2 * X)| ≤
        2 * e + (3 * e) + (1 / 25) * Y := by
    intro c q C X Y hc hq hX0 hX2
    have hdiv := nat_div_err (u2 * q) 100000000 (by norm_num)
    have h1 : |(((u2 * q) / 100000000 : ℕ) : ℝ) / SR - ((u2 : ℝ) / SR) * ((q : ℝ) / SR)| ≤ e := by
      have heq : (((u2 * q) / 100000000 : ℕ) : ℝ) / SR - ((u2 : ℝ) / SR) * ((q : ℝ) / SR) =
          ((((u2 * q) / 100000000 : ℕ) : ℝ) - ((u2 * q : ℕ) : ℝ) / 100000000) / SR := by
        push_cast; rw [hSR_eq]; field_simp [SR_ne]
      rw [heq, abs_div, abs_of_pos SR_pos]
      exact (div_le_div_of_nonneg_right hdiv SR_pos.le).trans_eq (by dsimp only [e])
    have h2 : |((u2 : ℝ) / SR) * ((q : ℝ) / SR) - uR ^ 2 * X| ≤ 3 * e + (1 / 25) * Y := by
      have heq : ((u2 : ℝ) / SR) * ((q : ℝ) / SR) - uR ^ 2 * X =
          ((u2 : ℝ) / SR - uR ^ 2) * X + ((u2 : ℝ) / SR) * ((q : ℝ) / SR - X) := by ring
      rw [heq]
      calc _ ≤ |((u2 : ℝ) / SR - uR ^ 2) * X| + |((u2 : ℝ) / SR) * ((q : ℝ) / SR - X)| := abs_add_le _ _
        _ = |(u2 : ℝ) / SR - uR ^ 2| * X + ((u2 : ℝ) / SR) * |(q : ℝ) / SR - X| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hX0, abs_of_nonneg (div_nonneg (Nat.cast_nonneg u2) SR_pos.le)]
        _ ≤ ((15 / 10) * e) * 2 + (1 / 25) * Y := by
            have ha := mul_le_mul hu2_err hX2 hX0 (by positivity)
            have hb := mul_le_mul hu2_le hq (abs_nonneg _) (by norm_num)
            linarith
        _ = 3 * e + (1 / 25) * Y := by ring
    have hcomb : (((c + (u2 * q) / 100000000 : ℕ) : ℝ) / SR) - (C + uR ^ 2 * X) =
        ((c : ℝ) / SR - C) +
        ((((u2 * q) / 100000000 : ℕ) : ℝ) / SR - ((u2 : ℝ) / SR) * ((q : ℝ) / SR)) +
        (((u2 : ℝ) / SR) * ((q : ℝ) / SR) - uR ^ 2 * X) := by
      push_cast; rw [add_div]; ring
    rw [hcomb]
    have ht1 := abs_add_le ((c : ℝ) / SR - C) ((((u2 * q) / 100000000 : ℕ) : ℝ) / SR - ((u2 : ℝ) / SR) * ((q : ℝ) / SR))
    have ht2 := abs_add_le (((c : ℝ) / SR - C) + ((((u2 * q) / 100000000 : ℕ) : ℝ) / SR - ((u2 : ℝ) / SR) * ((q : ℝ) / SR)))
      (((u2 : ℝ) / SR) * ((q : ℝ) / SR) - uR ^ 2 * X)
    linarith
  set P4 : ℝ := 1 / 9
  set P3 : ℝ := 1 / 7 + uR ^ 2 * P4
  set P2 : ℝ := 1 / 5 + uR ^ 2 * P3
  set P1 : ℝ := 1 / 3 + uR ^ 2 * P2
  set P0 : ℝ := 1 + uR ^ 2 * P1
  have huR2_le : uR ^ 2 ≤ 1 / 25 := by nlinarith
  have hP4_bd : 0 ≤ P4 ∧ P4 ≤ 2 := ⟨by norm_num [P4], by norm_num [P4]⟩
  have hP3_bd : 0 ≤ P3 ∧ P3 ≤ 2 := ⟨by dsimp only [P3, P4]; positivity, by dsimp only [P3, P4]; nlinarith⟩
  have hP2_bd : 0 ≤ P2 ∧ P2 ≤ 2 := ⟨by dsimp only [P2, P3, P4]; positivity, by dsimp only [P2]; nlinarith⟩
  have hP1_bd : 0 ≤ P1 ∧ P1 ≤ 2 := ⟨by dsimp only [P1, P2, P3, P4]; positivity, by dsimp only [P1]; nlinarith⟩
  have hP0_bd : 0 ≤ P0 ∧ P0 ≤ 2 := ⟨by dsimp only [P0, P1, P2, P3, P4]; positivity, by dsimp only [P0]; nlinarith⟩
  have hp4_err : |(p4 : ℝ) / SR - P4| ≤ e := by dsimp only [p4, P4, e]; rw [abs_le]; norm_num [SR, S]
  have hp3_err : |(p3 : ℝ) / SR - P3| ≤ 6 * e :=
    (hstep 14285714 p4 (1/7) P4 e (by dsimp only [e]; rw [abs_le]; norm_num [SR, S]) hp4_err hP4_bd.1 hP4_bd.2).trans (by linarith)
  have hp2_err : |(p2 : ℝ) / SR - P2| ≤ 6 * e :=
    (hstep 20000000 p3 (1/5) P3 (6*e) (by dsimp only [e]; rw [abs_le]; norm_num [SR, S]) hp3_err hP3_bd.1 hP3_bd.2).trans (by linarith)
  have hp1_err : |(p1 : ℝ) / SR - P1| ≤ 6 * e :=
    (hstep 33333333 p2 (1/3) P2 (6*e) (by dsimp only [e]; rw [abs_le]; norm_num [SR, S]) hp2_err hP2_bd.1 hP2_bd.2).trans (by linarith)
  have hp0_err : |(p0 : ℝ) / SR - P0| ≤ 6 * e :=
    (hstep 100000000 p1 1 P1 (6*e) (by dsimp only [e]; rw [abs_le]; norm_num [SR, S]) hp1_err hP1_bd.1 hP1_bd.2).trans (by linarith)
  have hlv_err : |(lv : ℝ) / SR - 2 * uR * P0| ≤ 8 * e := by
    have hdiv := nat_div_err (2 * u * p0) 100000000 (by norm_num)
    have h1 : |(lv : ℝ) / SR - 2 * ((u : ℝ) / SR) * ((p0 : ℝ) / SR)| ≤ e := by
      have heq : (lv : ℝ) / SR - 2 * ((u : ℝ) / SR) * ((p0 : ℝ) / SR) =
          (((lv : ℝ) - ((2 * u * p0 : ℕ) : ℝ) / 100000000)) / SR := by
        push_cast; rw [hSR_eq]; field_simp [SR_ne]
      rw [heq, abs_div, abs_of_pos SR_pos]
      exact (div_le_div_of_nonneg_right hdiv SR_pos.le).trans_eq (by dsimp only [e])
    have h2 : |2 * ((u : ℝ) / SR) * ((p0 : ℝ) / SR) - 2 * uR * P0| ≤ 7 * e := by
      have heq : 2 * ((u : ℝ) / SR) * ((p0 : ℝ) / SR) - 2 * uR * P0 =
          2 * ((u : ℝ) / SR - uR) * P0 + 2 * ((u : ℝ) / SR) * ((p0 : ℝ) / SR - P0) := by ring
      rw [heq]
      calc _ ≤ |2 * ((u : ℝ) / SR - uR) * P0| + |2 * ((u : ℝ) / SR) * ((p0 : ℝ) / SR - P0)| := abs_add_le _ _
        _ = 2 * |(u : ℝ) / SR - uR| * P0 + 2 * ((u : ℝ) / SR) * |(p0 : ℝ) / SR - P0| := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_nonneg hP0_bd.1, abs_of_nonneg (div_nonneg (Nat.cast_nonneg u) SR_pos.le)]
        _ ≤ 2 * e * 2 + 2 * (1 / 5) * (6 * e) := by
            have ha := mul_le_mul (mul_le_mul_of_nonneg_left hu_err (by norm_num : (0 : ℝ) ≤ 2)) hP0_bd.2 hP0_bd.1 (by positivity)
            have hb := mul_le_mul (mul_le_mul_of_nonneg_left hu_le (by norm_num : (0 : ℝ) ≤ 2)) hp0_err (abs_nonneg _) (by norm_num)
            linarith
        _ ≤ 7 * e := by linarith
    have htri := abs_add_le ((lv : ℝ) / SR - 2 * ((u : ℝ) / SR) * ((p0 : ℝ) / SR))
      (2 * ((u : ℝ) / SR) * ((p0 : ℝ) / SR) - 2 * uR * P0)
    rw [sub_add_sub_cancel] at htri; linarith
  set uS : ℝ := (mR - 1) / (mR + 1)
  have huS_bd : |uS| ≤ 1 / 5 := by
    dsimp only [uS]; rw [abs_div, abs_of_pos (by linarith : 0 < mR + 1)]; exact huR_le
  have hlog_eq : Real.log ((1 + uS) / (1 - uS)) = Real.log mR := by
    congr 1; dsimp only [uS]; field_simp [show mR + 1 ≠ 0 by linarith]; ring
  have hatanh := log_atanh_bound huS_bd
  rw [hlog_eq] at hatanh
  have hpoly_eq : 2 * (uS + uS ^ 3 / 3 + uS ^ 5 / 5 + uS ^ 7 / 7 + uS ^ 9 / 9) =
      if neg then -(2 * uR * P0) else 2 * uR * P0 := by
    have huR_sq : uS ^ 2 = uR ^ 2 := by
      dsimp only [uS, uR]; rw [div_pow, div_pow, sq_abs]
    have hP0_eq : P0 = 1 + uS ^ 2 / 3 + uS ^ 4 / 5 + uS ^ 6 / 7 + uS ^ 8 / 9 := by
      dsimp only [P0, P1, P2, P3, P4]; rw [← huR_sq]; ring
    rw [hP0_eq]
    dsimp only [neg]
    by_cases hlt : m < 100000000
    · simp only [decide_eq_true hlt, ↓reduceIte]
      have hm1' : mR < 1 := by dsimp only [mR]; rw [div_lt_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast hlt
      have huS_eq : uS = -uR := by
        dsimp only [uS, uR]; rw [abs_of_neg (by linarith)]; ring
      rw [huS_eq]; ring
    · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
      have hm1' : 1 ≤ mR := by dsimp only [mR]; rw [le_div_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast (not_lt.mp hlt)
      have huS_eq : uS = uR := by
        dsimp only [uS, uR]; rw [abs_of_nonneg (by linarith)]
      rw [huS_eq]; ring
  have hres : |((logAtanhNat m : ℝ) / SR) - (if neg then -(2 * uR * P0) else 2 * uR * P0)| ≤ 8 * e := by
    dsimp only [logAtanhNat]
    change |((if neg then -(lv : ℤ) else (lv : ℤ) : ℤ) : ℝ) / SR - (if neg then -(2 * uR * P0) else 2 * uR * P0)| ≤ 8 * e
    by_cases hneg : neg = true
    · simp only [hneg, ↓reduceIte, Int.cast_neg, Int.cast_natCast, neg_div]
      have heq : -((lv : ℝ) / SR) - -(2 * uR * P0) = -(((lv : ℝ) / SR) - 2 * uR * P0) := by ring
      rw [heq, abs_neg]; exact hlv_err
    · simp only [hneg]; exact hlv_err
  rw [hpoly_eq] at hatanh
  have htri := abs_add_le (((logAtanhNat m : ℝ) / SR) - (if neg then -(2 * uR * P0) else 2 * uR * P0))
    ((if neg then -(2 * uR * P0) else 2 * uR * P0) - Real.log mR)
  rw [sub_add_sub_cancel, abs_sub_comm (if neg then -(2 * uR * P0) else 2 * uR * P0) (Real.log mR)] at htri
  have h10 : (10 : ℝ) / SR = 10 * e := by dsimp only [e]; ring
  change |((logAtanhNat m : ℝ) / SR) - Real.log mR| ≤ 10 / SR
  rw [h10]
  have hatanh' : |Real.log mR - (if neg then -(2 * uR * P0) else 2 * uR * P0)| ≤ e := hatanh
  linarith [htri, hres, hatanh', he_pos]

lemma logFromRedNat_mem (k : ℤ) (lo hi : ℕ) {x : ℤ} (hx : 0 < x)
    (hlo : (lo : ℝ) / SR ≤ ((x : ℝ) / SR) * (2 : ℝ) ^ (-k))
    (hhi : ((x : ℝ) / SR) * (2 : ℝ) ^ (-k) ≤ (hi : ℝ) / SR) :
    (logFromRedNat k lo hi x).mem (Real.log ((x : ℝ) / SR)) := by
  have hxR : 0 < (x : ℝ) / SR := div_pos (Int.cast_pos.mpr hx) SR_pos
  dsimp only [logFromRedNat]
  split_ifs with hred
  · set mR : ℝ := ((x : ℝ) / SR) * (2 : ℝ) ^ (-k)
    have hlo_le_hi : lo ≤ hi := by
      have : (lo : ℝ) / SR ≤ (hi : ℝ) / SR := hlo.trans hhi
      have : (lo : ℝ) ≤ (hi : ℝ) := (div_le_div_iff_of_pos_right SR_pos).mp this
      exact_mod_cast this
    set mid : ℕ := (lo + hi) / 2
    set rad : ℕ := (hi - lo + 1) / 2
    have hmid_lo : 70000000 ≤ mid := by dsimp only [mid]; omega
    have hmid_hi : mid ≤ 145000000 := by dsimp only [mid]; omega
    have hdiff_nat : (mid : ℝ) / SR - (rad : ℝ) / SR ≤ mR ∧ mR ≤ (mid : ℝ) / SR + (rad : ℝ) / SR := by
      have h1 : (mid : ℤ) - (rad : ℤ) ≤ (lo : ℤ) := by dsimp only [mid, rad]; omega
      have h2 : (hi : ℤ) ≤ (mid : ℤ) + (rad : ℤ) := by dsimp only [mid, rad]; omega
      have h1R : (mid : ℝ) - (rad : ℝ) ≤ (lo : ℝ) := by exact_mod_cast h1
      have h2R : (hi : ℝ) ≤ (mid : ℝ) + (rad : ℝ) := by exact_mod_cast h2
      constructor
      · rw [← sub_div]; exact (div_le_div_of_nonneg_right h1R SR_pos.le).trans hlo
      · rw [← add_div]; exact hhi.trans (div_le_div_of_nonneg_right h2R SR_pos.le)
    have hmR_lo : 7 / 10 ≤ mR := (by rw [le_div_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast hred.1 : (7/10 : ℝ) ≤ (lo : ℝ) / SR).trans hlo
    have hmidR_lo : 7 / 10 ≤ (mid : ℝ) / SR := by rw [le_div_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast hmid_lo
    have hlog_lip : |Real.log mR - Real.log ((mid : ℝ) / SR)| ≤ 2 * ((rad : ℝ) / SR) := by
      -- For a, b ≥ 7/10: |log a - log b| ≤ (10/7) * |a - b| ≤ 2 * |a - b|
      have hlip : ∀ a b : ℝ, 7 / 10 ≤ a → 7 / 10 ≤ b → |Real.log a - Real.log b| ≤ 2 * |a - b| := by
        intro a b ha hb
        wlog hab : a ≤ b generalizing a b
        · rw [abs_sub_comm, abs_sub_comm a b]; exact this b a hb ha (le_of_not_ge hab)
        rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (by linarith) hab)),
          abs_of_nonpos (sub_nonpos.mpr hab)]
        have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < b) (by linarith : 0 < a))
        rw [Real.log_div (by linarith) (by linarith)] at h1
        have h2 : b / a - 1 = (b - a) / a := by field_simp [show a ≠ 0 by linarith]
        rw [h2] at h1
        have h3 : (b - a) / a ≤ 2 * (b - a) := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
        linarith
      refine (hlip mR ((mid : ℝ) / SR) hmR_lo hmidR_lo).trans ?_
      have habs : |mR - (mid : ℝ) / SR| ≤ (rad : ℝ) / SR := abs_le.mpr ⟨by linarith [hdiff_nat.1], by linarith [hdiff_nat.2]⟩
      linarith
    have hpoly := logAtanhNat_err hmid_lo hmid_hi
    have hlm : (⟨logAtanhNat mid - (2 * (rad : ℤ) + 12), logAtanhNat mid + (2 * (rad : ℤ) + 12)⟩ : Iv).mem (Real.log mR) := by
      have htri := abs_add_le (Real.log mR - Real.log ((mid : ℝ) / SR)) (Real.log ((mid : ℝ) / SR) - (logAtanhNat mid : ℝ) / SR)
      rw [sub_add_sub_cancel, abs_sub_comm (Real.log ((mid : ℝ) / SR))] at htri
      have htot : |Real.log mR - (logAtanhNat mid : ℝ) / SR| ≤ (2 * (rad : ℝ) + 12) / SR := by
        have : 2 * ((rad : ℝ) / SR) + 10 / SR ≤ (2 * (rad : ℝ) + 12) / SR := by
          have : 2 * ((rad : ℝ) / SR) + 10 / SR = (2 * (rad : ℝ) + 10) / SR := by ring
          rw [this]; exact div_le_div_of_nonneg_right (by linarith) SR_pos.le
        linarith
      rw [abs_le] at htot
      dsimp only [Iv.mem]; push_cast; rw [sub_div, add_div]
      exact ⟨by linarith, by linarith⟩
    have hlog_eq : Real.log ((x : ℝ) / SR) = Real.log mR + (k : ℝ) * Real.log 2 := by
      dsimp only [mR]; rw [Real.log_mul hxR.ne' (zpow_ne_zero _ (by norm_num)), Real.log_zpow]; push_cast; ring
    rw [hlog_eq]
    exact Iv.mem_add hlm (Iv.mem_mul (Iv.mem_ofInt k) ln2Iv_mem)
  · have h1 : (Iv.sub Iv.one (Iv.invPos (Iv.pt x))).mem (1 - ((x : ℝ) / SR)⁻¹) :=
      Iv.mem_sub Iv.mem_one (Iv.mem_invPos (Iv.mem_pt x) hx)
    have h2 : (Iv.sub (Iv.pt x) Iv.one).mem ((x : ℝ) / SR - 1) :=
      Iv.mem_sub (Iv.mem_pt x) Iv.mem_one
    have hlo' : 1 - ((x : ℝ) / SR)⁻¹ ≤ Real.log ((x : ℝ) / SR) := by
      have := Real.log_le_sub_one_of_pos (inv_pos.mpr hxR); rw [Real.log_inv] at this; linarith
    exact ⟨h1.1.trans hlo', (Real.log_le_sub_one_of_pos hxR).trans h2.2⟩

lemma logPtFast_mem {x : ℤ} (hx : 0 < x) : (logPtFast x).mem (Real.log ((x : ℝ) / SR)) := by
  dsimp only [logPtFast]
  have hxN : ((x.toNat : ℕ) : ℝ) = (x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hx.le
  have h0 := logRedNat_mem 40 0 x.toNat x.toNat (x := (x : ℝ) / SR)
    (by simp [hxN]) (by simp [hxN])
  exact logFromRedNat_mem _ _ _ hx h0.1 h0.2

lemma logIvFast_mem {A : Iv} {x : ℝ} (hx : A.mem x) (hpos : 0 < A.lo) :
    (logIvFast A).mem (Real.log x) := by
  have hloR : 0 < (A.lo : ℝ) / SR := div_pos (Int.cast_pos.mpr hpos) SR_pos
  have hxR : 0 < x := lt_of_lt_of_le hloR hx.1
  have hhi_int : 0 < A.hi := lt_of_lt_of_le hpos (Iv.lo_le_hi_of_mem hx)
  exact ⟨(logPtFast_mem hpos).1.trans (Real.log_le_log hloR hx.1),
    (Real.log_le_log hxR hx.2).trans (logPtFast_mem hhi_int).2⟩

lemma hypTripleFast_mem {A : Iv} {x : ℝ} (hx : A.mem x) :
    (hypTripleFast A).1.mem (Real.cosh x) ∧
    (hypTripleFast A).2.1.mem (sinhcR x) ∧
    (hypTripleFast A).2.2.mem (coshqR x) := by
  have hep := expIvFast_mem hx
  have hem := expIvFast_mem (Iv.mem_neg hx)
  have hch : (Iv.div2 (Iv.add (expIvFast A) (expIvFast (Iv.neg A)))).mem (Real.cosh x) := by
    rw [Real.cosh_eq]; exact Iv.mem_div2 (Iv.mem_add hep hem)
  have hsh : (Iv.div2 (Iv.sub (expIvFast A) (expIvFast (Iv.neg A)))).mem (Real.sinh x) := by
    rw [Real.sinh_eq]; exact Iv.mem_div2 (Iv.mem_sub hep hem)
  dsimp only [hypTripleFast]
  by_cases hsmall : A.absMax ≤ 50000000
  · simp only [hsmall, ↓reduceIte]
    have hx_bd : |x| ≤ 1 / 2 := by
      have h1 := Iv.mem_absMax hx
      have h2 : (A.absMax : ℝ) / SR ≤ 1 / 2 := by rw [div_le_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast hsmall
      exact h1.trans h2
    have hx2 := Iv.mem_sq hx; have hx4 := Iv.mem_sq hx2; have hx6 := Iv.mem_mul hx4 hx2
    have hshc_p := Iv.mem_add Iv.mem_one (Iv.mem_add (divPosInt_mem hx2 (d := 6) (by norm_num))
      (Iv.mem_add (divPosInt_mem hx4 (d := 120) (by norm_num)) (divPosInt_mem hx6 (d := 5040) (by norm_num))))
    have hchq_p := Iv.mem_add (by norm_num [Iv.mem, SR, S] : (⟨50000000, 50000000⟩ : Iv).mem (1 / 2))
      (Iv.mem_add (divPosInt_mem hx2 (d := 24) (by norm_num))
      (Iv.mem_add (divPosInt_mem hx4 (d := 720) (by norm_num)) (divPosInt_mem hx6 (d := 40320) (by norm_num))))
    have ht := hyp_taylor_small hx_bd
    have h1_eq : 1 + (x ^ 2 / (6 : ℕ) + ((x ^ 2) ^ 2 / (120 : ℕ) + (x ^ 2) ^ 2 * x ^ 2 / (5040 : ℕ))) =
        1 + x ^ 2 / 6 + x ^ 4 / 120 + x ^ 6 / 5040 := by push_cast; ring
    have h2_eq : 1 / 2 + (x ^ 2 / (24 : ℕ) + ((x ^ 2) ^ 2 / (720 : ℕ) + (x ^ 2) ^ 2 * x ^ 2 / (40320 : ℕ))) =
        1 / 2 + x ^ 2 / 24 + x ^ 4 / 720 + x ^ 6 / 40320 := by push_cast; norm_num; ring
    rw [h1_eq] at hshc_p; rw [h2_eq] at hchq_p
    refine ⟨hch, ?_, ?_⟩
    · have hge : 1 + x ^ 2 / 6 + x ^ 4 / 120 + x ^ 6 / 5040 ≤ sinhcR x := by
        rcases ht.1 with ⟨h1, _⟩ | rfl
        · dsimp only [sinhcR]; split_ifs with h0
          · subst h0; norm_num
          · linarith
        · simp [sinhcR]
      have hle : sinhcR x ≤ (1 + x ^ 2 / 6 + x ^ 4 / 120 + x ^ 6 / 5040) + 3 / SR := by
        rcases ht.1 with ⟨_, h2⟩ | rfl
        · dsimp only [sinhcR]; split_ifs with h0
          · subst h0; norm_num [SR, S]
          · linarith
        · norm_num [sinhcR, SR, S]
      dsimp only [Iv.mem] at hshc_p ⊢; push_cast; rw [add_div]
      exact ⟨hshc_p.1.trans hge, hle.trans (by linarith [hshc_p.2])⟩
    · have hge : 1 / 2 + x ^ 2 / 24 + x ^ 4 / 720 + x ^ 6 / 40320 ≤ coshqR x := by
        rcases ht.2 with ⟨h1, _⟩ | rfl
        · dsimp only [coshqR]; split_ifs with h0
          · subst h0; norm_num
          · linarith
        · simp [coshqR]
      have hle : coshqR x ≤ (1 / 2 + x ^ 2 / 24 + x ^ 4 / 720 + x ^ 6 / 40320) + 2 / SR := by
        rcases ht.2 with ⟨_, h2⟩ | rfl
        · dsimp only [coshqR]; split_ifs with h0
          · subst h0; norm_num [SR, S]
          · linarith
        · norm_num [coshqR, SR, S]
      dsimp only [Iv.mem] at hchq_p ⊢; push_cast; rw [add_div]
      exact ⟨hchq_p.1.trans hge, hle.trans (by linarith [hchq_p.2])⟩
  · simp only [hsmall, ↓reduceIte]
    refine ⟨hch, ?_, ?_⟩
    · by_cases hpos : 0 < A.lo
      · simp only [hpos, ↓reduceIte]
        have hx_pos : 0 < x := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hpos) SR_pos) hx.1
        dsimp only [sinhcR]; rw [if_neg hx_pos.ne']
        exact Iv.mem_divPos hsh hx hpos
      · simp only [hpos, ↓reduceIte]
        by_cases hneg : A.hi < 0
        · simp only [hneg, ↓reduceIte]
          have hx_neg : x < 0 := lt_of_le_of_lt hx.2 (div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hneg) SR_pos)
          dsimp only [sinhcR]; rw [if_neg hx_neg.ne, ← neg_div_neg_eq]
          exact Iv.mem_divPos (Iv.mem_neg hsh) (Iv.mem_neg hx) (by dsimp only [Iv.neg]; omega)
        · simp only [hneg, ↓reduceIte]
          have hlo : 1 ≤ sinhcR x := by
            rw [← sinhcR_abs]; exact (by simp [sinhcR] : (1 : ℝ) = sinhcR 0).le.trans (sinhcR_mono le_rfl (abs_nonneg x))
          have hm_pos : 0 < A.absMax := by omega
          rw [if_pos hm_pos]
          have hx_le : |x| ≤ (A.absMax : ℝ) / SR := Iv.mem_absMax hx
          have hmono : sinhcR x ≤ sinhcR ((A.absMax : ℝ) / SR) := by
            rw [← sinhcR_abs]; exact sinhcR_mono (abs_nonneg x) hx_le
          have hmR : 0 < (A.absMax : ℝ) / SR := div_pos (Int.cast_pos.mpr hm_pos) SR_pos
          have hsh_m : (Iv.div2 (Iv.sub (expPtFast A.absMax) (expPtFast (-A.absMax)))).mem (Real.sinh ((A.absMax : ℝ) / SR)) := by
            rw [Real.sinh_eq]
            have he2 : (expPtFast (-A.absMax)).mem (Real.exp (-((A.absMax : ℝ) / SR))) := by
              have := expPtFast_mem (-A.absMax); push_cast at this; rwa [neg_div] at this
            exact Iv.mem_div2 (Iv.mem_sub (expPtFast_mem A.absMax) he2)
          have hdiv_m := divPosPt_mem hsh_m (d := A.absMax.toNat) (by omega)
          have hcast_m : ((A.absMax.toNat : ℕ) : ℝ) = (A.absMax : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm_pos.le
          rw [hcast_m] at hdiv_m
          have hshc_m : sinhcR ((A.absMax : ℝ) / SR) = Real.sinh ((A.absMax : ℝ) / SR) / ((A.absMax : ℝ) / SR) := by
            dsimp only [sinhcR]; rw [if_neg hmR.ne']
          dsimp only [Iv.mem]; rw [div_self SR_ne]
          exact ⟨hlo, hmono.trans (hshc_m ▸ hdiv_m.2)⟩
    · by_cases hsqpos : 0 < (Iv.sq A).lo
      · simp only [hsqpos, ↓reduceIte]
        have hx_ne : x ≠ 0 := by
          intro h0; subst h0
          have hsq := Iv.mem_sq hx
          linarith [div_pos (Int.cast_pos.mpr hsqpos) SR_pos, hsq.1]
        dsimp only [coshqR]; rw [if_neg hx_ne]
        exact Iv.mem_divPos (Iv.mem_sub hch Iv.mem_one) (Iv.mem_sq hx) hsqpos
      · simp only [hsqpos, ↓reduceIte]
        have hlo : 1 / 2 ≤ coshqR x := by
          rw [← coshqR_abs]; exact (by simp [coshqR] : (1 / 2 : ℝ) = coshqR 0).le.trans (coshqR_mono le_rfl (abs_nonneg x))
        have hm_pos : 0 < A.absMax := by omega
        rw [if_pos hm_pos]
        have hx_le : |x| ≤ (A.absMax : ℝ) / SR := Iv.mem_absMax hx
        have hmono : coshqR x ≤ coshqR ((A.absMax : ℝ) / SR) := by
          rw [← coshqR_abs]; exact coshqR_mono (abs_nonneg x) hx_le
        have hmR : 0 < (A.absMax : ℝ) / SR := div_pos (Int.cast_pos.mpr hm_pos) SR_pos
        have hch_m : (Iv.div2 (Iv.add (expPtFast A.absMax) (expPtFast (-A.absMax)))).mem (Real.cosh ((A.absMax : ℝ) / SR)) := by
          rw [Real.cosh_eq]
          have he2 : (expPtFast (-A.absMax)).mem (Real.exp (-((A.absMax : ℝ) / SR))) := by
            have := expPtFast_mem (-A.absMax); push_cast at this; rwa [neg_div] at this
          exact Iv.mem_div2 (Iv.mem_add (expPtFast_mem A.absMax) he2)
        have hsq_pos : 0 < (Iv.sq (Iv.pt A.absMax)).lo := by
          have hm_big : 50000000 < A.absMax := by omega
          have hmul_big : 100000000 ≤ A.absMax * A.absMax := by nlinarith
          dsimp only [Iv.sq, Iv.pt, fdiv, S]
          split_ifs <;> (dsimp only; omega)
        have hdiv_m := Iv.mem_divPos (Iv.mem_sub hch_m Iv.mem_one) (Iv.mem_sq (Iv.mem_pt A.absMax)) hsq_pos
        have hchq_m : coshqR ((A.absMax : ℝ) / SR) = (Real.cosh ((A.absMax : ℝ) / SR) - 1) / ((A.absMax : ℝ) / SR) ^ 2 := by
          dsimp only [coshqR]; rw [if_neg hmR.ne']
        dsimp only [Iv.mem]
        exact ⟨by norm_num [SR, S]; linarith, hmono.trans (hchq_m ▸ hdiv_m.2)⟩

lemma rlogInvPtFast_mem {x : ℤ} (hx : 0 ≤ x) :
    (rlogInvPtFast x).mem (rlogInvR ((x : ℝ) / SR)) := by
  dsimp only [rlogInvPtFast]
  split_ifs with h0
  · have hx0 : x = 0 := by omega
    subst hx0; simpa [rlogInvR] using Iv.mem_zero
  · have hpos : 0 < x := by omega
    have hxR : (x : ℝ) / SR ≠ 0 := (div_pos (Int.cast_pos.mpr hpos) SR_pos).ne'
    dsimp only [rlogInvR]; rw [if_neg hxR, one_div, Real.log_inv]
    exact scalePos_mem hx (Iv.mem_neg (logPtFast_mem hpos))

lemma rlogInvFast_mem {A : Iv} {r : ℝ} (hr : A.mem r) (hnn : 0 ≤ A.lo) :
    (rlogInvFast A).mem (rlogInvR r) := by
  have hhi_nn : 0 ≤ A.hi := le_trans hnn (Iv.lo_le_hi_of_mem hr)
  have hloR_nn : 0 ≤ (A.lo : ℝ) / SR := div_nonneg (int_cast_nn hnn) SR_pos.le
  have hr_nn : 0 ≤ r := hloR_nn.trans hr.1
  have he1 := rlogInvPtFast_mem hnn
  have he2 := rlogInvPtFast_mem hhi_nn
  set h := Iv.hull (rlogInvPtFast A.lo) (rlogInvPtFast A.hi)
  have hlo_bound : (h.lo : ℝ) / SR ≤ rlogInvR r := by
    rcases le_total r (Real.exp (-1)) with hle | hge
    · exact ((Iv.mem_hull_left he1).1).trans (rlogInvR_mono_le hloR_nn hr.1 hle)
    · exact ((Iv.mem_hull_right he2).1).trans (rlogInvR_anti_ge hge hr.2)
  dsimp only [rlogInvFast]
  split_ifs with hstrad
  · refine ⟨hlo_bound, ?_⟩
    have hhi : rlogInvR r ≤ Real.exp (-1) := by
      have heval : rlogInvR (Real.exp (-1)) = Real.exp (-1) := by
        unfold rlogInvR; rw [if_neg (Real.exp_pos _).ne', one_div, Real.log_inv, Real.log_exp]; ring
      rcases le_total r (Real.exp (-1)) with hle | hge
      · exact (rlogInvR_mono_le hr_nn hle le_rfl).trans_eq heval
      · exact (rlogInvR_anti_ge le_rfl hge).trans_eq heval
    have hmax : Real.exp (-1) ≤ ((max h.hi eInvIv.hi : ℤ) : ℝ) / SR := by
      exact eInvIv_mem.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_right _ _)) SR_pos.le)
    exact hhi.trans hmax
  · refine ⟨hlo_bound, ?_⟩
    rcases le_or_gt ((A.hi : ℝ) / SR) (Real.exp (-1)) with hle | hgt
    · exact (rlogInvR_mono_le hr_nn hr.2 hle).trans (Iv.mem_hull_right he2).2
    · have hlo_gt : Real.exp (-1) ≤ (A.lo : ℝ) / SR := by
        by_contra hlt; push Not at hlt
        have h1 : A.lo ≤ eInvIv.hi := by
          have := hlt.le.trans eInvIv_mem.2
          exact Int.cast_le.mp ((div_le_div_iff_of_pos_right SR_pos).mp this)
        have h2 : eInvIv.lo ≤ A.hi := by
          have := eInvIv_mem.1.trans hgt.le
          exact Int.cast_le.mp ((div_le_div_iff_of_pos_right SR_pos).mp this)
        exact hstrad ⟨h1, h2⟩
      exact (rlogInvR_anti_ge hlo_gt hr.1).trans (Iv.mem_hull_left he1).2

lemma sincosNat100_poly_err {a r2 s4 s3 s2 s1 svN c4 c3 c2 c1 cvN : ℕ} (ha : a ≤ 85000000)
    (hr2_eq : r2 = (a * a) / 100000000)
    (hs4_eq : s4 = 100000000 - r2 / 72)
    (hs3_eq : s3 = 100000000 - (r2 * s4) / 4200000000)
    (hs2_eq : s2 = 100000000 - (r2 * s3) / 2000000000)
    (hs1_eq : s1 = 100000000 - (r2 * s2) / 600000000)
    (hsv_eq : svN = (a * s1) / 100000000)
    (hc4_eq : c4 = 100000000 - r2 / 90)
    (hc3_eq : c3 = 100000000 - (r2 * c4) / 5600000000)
    (hc2_eq : c2 = 100000000 - (r2 * c3) / 3000000000)
    (hc1_eq : c1 = 100000000 - (r2 * c2) / 1200000000)
    (hcv_eq : cvN = 100000000 - (r2 * c1) / 200000000) :
    |((svN : ℝ) / SR) - Real.sin ((a : ℝ) / SR)| ≤ 3 / SR ∧
    |((cvN : ℝ) / SR) - Real.cos ((a : ℝ) / SR)| ≤ 3 / SR := by
  have hr2_le : r2 ≤ 72250000 := by
    rw [hr2_eq]
    have hmul : a * a ≤ 85000000 * 85000000 := Nat.mul_le_mul ha ha
    omega
  have hs4_le : s4 ≤ 100000000 := by rw [hs4_eq]; exact Nat.sub_le _ _
  have hs4_sub : r2 / 72 ≤ 100000000 := by omega
  have hs3_sub : (r2 * s4) / 4200000000 ≤ 100000000 := by
    have : r2 * s4 ≤ 72250000 * 100000000 := Nat.mul_le_mul hr2_le hs4_le
    omega
  have hs3_le : s3 ≤ 100000000 := by rw [hs3_eq]; exact Nat.sub_le _ _
  have hs2_sub : (r2 * s3) / 2000000000 ≤ 100000000 := by
    have : r2 * s3 ≤ 72250000 * 100000000 := Nat.mul_le_mul hr2_le hs3_le
    omega
  have hs2_le : s2 ≤ 100000000 := by rw [hs2_eq]; exact Nat.sub_le _ _
  have hs1_sub : (r2 * s2) / 600000000 ≤ 100000000 := by
    have : r2 * s2 ≤ 72250000 * 100000000 := Nat.mul_le_mul hr2_le hs2_le
    omega
  have hc4_le : c4 ≤ 100000000 := by rw [hc4_eq]; exact Nat.sub_le _ _
  have hc4_sub : r2 / 90 ≤ 100000000 := by omega
  have hc3_sub : (r2 * c4) / 5600000000 ≤ 100000000 := by
    have : r2 * c4 ≤ 72250000 * 100000000 := Nat.mul_le_mul hr2_le hc4_le
    omega
  have hc3_le : c3 ≤ 100000000 := by rw [hc3_eq]; exact Nat.sub_le _ _
  have hc2_sub : (r2 * c3) / 3000000000 ≤ 100000000 := by
    have : r2 * c3 ≤ 72250000 * 100000000 := Nat.mul_le_mul hr2_le hc3_le
    omega
  have hc2_le : c2 ≤ 100000000 := by rw [hc2_eq]; exact Nat.sub_le _ _
  have hc1_sub : (r2 * c2) / 1200000000 ≤ 100000000 := by
    have : r2 * c2 ≤ 72250000 * 100000000 := Nat.mul_le_mul hr2_le hc2_le
    omega
  have hc1_le : c1 ≤ 100000000 := by rw [hc1_eq]; exact Nat.sub_le _ _
  have hcv_sub : (r2 * c1) / 200000000 ≤ 100000000 := by
    have : r2 * c1 ≤ 72250000 * 100000000 := Nat.mul_le_mul hr2_le hc1_le
    omega
  set r : ℝ := (a : ℝ) / SR
  have hr_nn : 0 ≤ r := by dsimp only [r]; positivity
  have hr_le : r ≤ 85 / 100 := by
    dsimp only [r]; rw [div_le_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast ha
  have hr2_R : 0 ≤ r ^ 2 ∧ r ^ 2 ≤ 73 / 100 := ⟨sq_nonneg r, by nlinarith⟩
  set e : ℝ := 1 / SR
  have he_pos : 0 < e := by dsimp only [e]; positivity
  have hSR_eq : (100000000 : ℝ) = SR := by norm_num [SR, S]
  set R2 : ℝ := (r2 : ℝ) / SR
  have hR2_err : |R2 - r ^ 2| ≤ e := by
    have h := nat_div_err (a * a) 100000000 (by norm_num)
    have heq : R2 - r ^ 2 = ((((a * a) / 100000000 : ℕ) : ℝ) - ((a * a : ℕ) : ℝ) / 100000000) / SR := by
      dsimp only [R2, r]; rw [hr2_eq]; push_cast; rw [hSR_eq]; field_simp [SR_ne]
    rw [heq, abs_div, abs_of_pos SR_pos]
    exact (div_le_div_of_nonneg_right h SR_pos.le).trans_eq (by dsimp only [e])
  have hR2_bd : 0 ≤ R2 ∧ R2 ≤ 73 / 100 := by
    constructor
    · dsimp only [R2]; positivity
    · dsimp only [R2]; rw [div_le_iff₀ SR_pos]; norm_num [SR, S]
      have h : (r2 : ℝ) ≤ (72250000 : ℝ) := by exact_mod_cast hr2_le
      linarith
  have horner_step : ∀ (q d : ℕ) (X Y : ℝ), 0 < d → (r2 * q) / (d * 100000000) ≤ 100000000 →
      |((q : ℝ) / SR) - X| ≤ Y → 0 ≤ X → X ≤ 1 →
      |(((100000000 - (r2 * q) / (d * 100000000) : ℕ) : ℝ) / SR) - (1 - r ^ 2 * X / (d : ℝ))| ≤
        e + (e + (73 / 100) * Y) / (d : ℝ) := by
    intro q d X Y hd hsub hq hX0 hX1
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hcast : ((100000000 - (r2 * q) / (d * 100000000) : ℕ) : ℝ) =
        SR - (((r2 * q) / (d * 100000000) : ℕ) : ℝ) := by
      rw [Nat.cast_sub hsub]; norm_num [SR, S]
    have hdiv := nat_div_err (r2 * q) (d * 100000000) (by positivity)
    have hdiff1 : |(((r2 * q) / (d * 100000000) : ℕ) : ℝ) / SR - R2 * ((q : ℝ) / SR) / (d : ℝ)| ≤ e := by
      have heq : (((r2 * q) / (d * 100000000) : ℕ) : ℝ) / SR - R2 * ((q : ℝ) / SR) / (d : ℝ) =
          ((((r2 * q) / (d * 100000000) : ℕ) : ℝ) - ((r2 * q : ℕ) : ℝ) / ((d * 100000000 : ℕ) : ℝ)) / SR := by
        dsimp only [R2]; push_cast; rw [hSR_eq]; field_simp [SR_ne, hdR.ne']
      rw [heq, abs_div, abs_of_pos SR_pos]
      exact (div_le_div_of_nonneg_right hdiv SR_pos.le).trans_eq (by dsimp only [e])
    have hdiff2 : |R2 * ((q : ℝ) / SR) - r ^ 2 * X| ≤ e + (73 / 100) * Y := by
      have heq : R2 * ((q : ℝ) / SR) - r ^ 2 * X = (R2 - r ^ 2) * X + R2 * (((q : ℝ) / SR) - X) := by ring
      rw [heq]
      have h1 : |R2 - r ^ 2| * X ≤ e := by simpa using mul_le_mul hR2_err hX1 hX0 he_pos.le
      have h2 : R2 * |((q : ℝ) / SR) - X| ≤ (73 / 100) * Y := mul_le_mul hR2_bd.2 hq (abs_nonneg _) (by norm_num)
      calc |(R2 - r ^ 2) * X + R2 * (((q : ℝ) / SR) - X)|
          ≤ |(R2 - r ^ 2) * X| + |R2 * (((q : ℝ) / SR) - X)| := abs_add_le _ _
        _ = |R2 - r ^ 2| * |X| + |R2| * |((q : ℝ) / SR) - X| := by rw [abs_mul, abs_mul]
        _ = |R2 - r ^ 2| * X + R2 * |((q : ℝ) / SR) - X| := by rw [abs_of_nonneg hX0, abs_of_nonneg hR2_bd.1]
        _ ≤ e + (73 / 100) * Y := add_le_add h1 h2
    have hcomb : (((100000000 - (r2 * q) / (d * 100000000) : ℕ) : ℝ) / SR) - (1 - r ^ 2 * X / (d : ℝ)) =
        -( (((r2 * q) / (d * 100000000) : ℕ) : ℝ) / SR - R2 * ((q : ℝ) / SR) / (d : ℝ) ) -
        (R2 * ((q : ℝ) / SR) - r ^ 2 * X) / (d : ℝ) := by
      rw [hcast, sub_div, div_self SR_ne]; ring
    rw [hcomb, abs_le]
    rw [abs_le] at hdiff1 hdiff2
    have h3 : -((e + (73 / 100) * Y) / (d : ℝ)) ≤ (R2 * ((q : ℝ) / SR) - r ^ 2 * X) / (d : ℝ) := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right hdiff2.1 hdR.le
    have h4 : (R2 * ((q : ℝ) / SR) - r ^ 2 * X) / (d : ℝ) ≤ (e + (73 / 100) * Y) / (d : ℝ) :=
      div_le_div_of_nonneg_right hdiff2.2 hdR.le
    constructor <;> linarith
  set S4 : ℝ := 1 - r ^ 2 / 72
  set S3 : ℝ := 1 - r ^ 2 * S4 / 42
  set S2 : ℝ := 1 - r ^ 2 * S3 / 20
  set S1 : ℝ := 1 - r ^ 2 * S2 / 6
  set C4 : ℝ := 1 - r ^ 2 / 90
  set C3 : ℝ := 1 - r ^ 2 * C4 / 56
  set C2 : ℝ := 1 - r ^ 2 * C3 / 30
  set C1 : ℝ := 1 - r ^ 2 * C2 / 12
  have hstep_bd : ∀ {X d : ℝ}, 0 ≤ X → X ≤ 1 → 1 ≤ d → 0 ≤ 1 - r ^ 2 * X / d ∧ 1 - r ^ 2 * X / d ≤ 1 := by
    intro X d hX0 hX1 hd
    have hnn : 0 ≤ r ^ 2 * X := mul_nonneg hr2_R.1 hX0
    have hle1 : r ^ 2 * X ≤ 1 := (mul_le_mul hr2_R.2 hX1 hX0 (by norm_num)).trans (by norm_num)
    have hdiv_nn : 0 ≤ r ^ 2 * X / d := div_nonneg hnn (by linarith)
    have hdiv_le : r ^ 2 * X / d ≤ 1 := (div_le_one (by linarith)).mpr (hle1.trans hd)
    exact ⟨by linarith, by linarith⟩
  have hS4_bd : 0 ≤ S4 ∧ S4 ≤ 1 := ⟨by dsimp only [S4]; linarith [hr2_R.2], by dsimp only [S4]; linarith [hr2_R.1]⟩
  have hS3_bd : 0 ≤ S3 ∧ S3 ≤ 1 := hstep_bd hS4_bd.1 hS4_bd.2 (by norm_num)
  have hS2_bd : 0 ≤ S2 ∧ S2 ≤ 1 := hstep_bd hS3_bd.1 hS3_bd.2 (by norm_num)
  have hC4_bd : 0 ≤ C4 ∧ C4 ≤ 1 := ⟨by dsimp only [C4]; linarith [hr2_R.2], by dsimp only [C4]; linarith [hr2_R.1]⟩
  have hC3_bd : 0 ≤ C3 ∧ C3 ≤ 1 := hstep_bd hC4_bd.1 hC4_bd.2 (by norm_num)
  have hC2_bd : 0 ≤ C2 ∧ C2 ≤ 1 := hstep_bd hC3_bd.1 hC3_bd.2 (by norm_num)
  have hC1_bd : 0 ≤ C1 ∧ C1 ≤ 1 := hstep_bd hC2_bd.1 hC2_bd.2 (by norm_num)
  have hs4_err : |(s4 : ℝ) / SR - S4| ≤ (102 / 100) * e := by
    have hcast : (s4 : ℝ) = SR - ((r2 / 72 : ℕ) : ℝ) := by rw [hs4_eq, Nat.cast_sub hs4_sub]; norm_num [SR, S]
    have hdiv := nat_div_err r2 72 (by norm_num); push_cast at hdiv
    set D : ℝ := (((r2 / 72 : ℕ) : ℝ) - (r2 : ℝ) / 72) / SR
    have hcomb : (s4 : ℝ) / SR - S4 = -D - (R2 - r ^ 2) / 72 := by
      rw [hcast, sub_div, div_self SR_ne]; dsimp only [D, S4, R2]; ring
    rw [hcomb, abs_le]; rw [abs_le] at hdiv hR2_err
    have h1 : -e ≤ D := by dsimp only [D, e]; rw [← neg_div]; exact div_le_div_of_nonneg_right hdiv.1 SR_pos.le
    have h2 : D ≤ e := by dsimp only [D, e]; exact div_le_div_of_nonneg_right hdiv.2 SR_pos.le
    have h3 : -e / 72 ≤ (R2 - r ^ 2) / 72 := div_le_div_of_nonneg_right hR2_err.1 (by norm_num)
    have h4 : (R2 - r ^ 2) / 72 ≤ e / 72 := div_le_div_of_nonneg_right hR2_err.2 (by norm_num)
    constructor
    · calc -((102 / 100) * e) ≤ -e - e / 72 := by linarith only [he_pos]
        _ ≤ -D - (R2 - r ^ 2) / 72 := sub_le_sub (neg_le_neg h2) h4
    · calc -D - (R2 - r ^ 2) / 72 ≤ e - (-e / 72) := sub_le_sub (by linarith only [h1]) h3
        _ ≤ (102 / 100) * e := by linarith only [he_pos]
  have hs3_err : |(s3 : ℝ) / SR - S3| ≤ (105 / 100) * e := by
    rw [hs3_eq]; exact (horner_step s4 42 S4 ((102 / 100) * e) (by norm_num) hs3_sub hs4_err hS4_bd.1 hS4_bd.2).trans (by push_cast; linarith only [he_pos])
  have hs2_err : |(s2 : ℝ) / SR - S2| ≤ (110 / 100) * e := by
    rw [hs2_eq]; exact (horner_step s3 20 S3 ((105 / 100) * e) (by norm_num) hs2_sub hs3_err hS3_bd.1 hS3_bd.2).trans (by push_cast; linarith only [he_pos])
  have hs1_err : |(s1 : ℝ) / SR - S1| ≤ (131 / 100) * e := by
    rw [hs1_eq]; exact (horner_step s2 6 S2 ((110 / 100) * e) (by norm_num) hs1_sub hs2_err hS2_bd.1 hS2_bd.2).trans (by push_cast; linarith only [he_pos])
  have hc4_err : |(c4 : ℝ) / SR - C4| ≤ (102 / 100) * e := by
    have hcast : (c4 : ℝ) = SR - ((r2 / 90 : ℕ) : ℝ) := by rw [hc4_eq, Nat.cast_sub hc4_sub]; norm_num [SR, S]
    have hdiv := nat_div_err r2 90 (by norm_num); push_cast at hdiv
    set D : ℝ := (((r2 / 90 : ℕ) : ℝ) - (r2 : ℝ) / 90) / SR
    have hcomb : (c4 : ℝ) / SR - C4 = -D - (R2 - r ^ 2) / 90 := by
      rw [hcast, sub_div, div_self SR_ne]; dsimp only [D, C4, R2]; ring
    rw [hcomb, abs_le]; rw [abs_le] at hdiv hR2_err
    have h1 : -e ≤ D := by dsimp only [D, e]; rw [← neg_div]; exact div_le_div_of_nonneg_right hdiv.1 SR_pos.le
    have h2 : D ≤ e := by dsimp only [D, e]; exact div_le_div_of_nonneg_right hdiv.2 SR_pos.le
    have h3 : -e / 90 ≤ (R2 - r ^ 2) / 90 := div_le_div_of_nonneg_right hR2_err.1 (by norm_num)
    have h4 : (R2 - r ^ 2) / 90 ≤ e / 90 := div_le_div_of_nonneg_right hR2_err.2 (by norm_num)
    constructor
    · calc -((102 / 100) * e) ≤ -e - e / 90 := by linarith only [he_pos]
        _ ≤ -D - (R2 - r ^ 2) / 90 := sub_le_sub (neg_le_neg h2) h4
    · calc -D - (R2 - r ^ 2) / 90 ≤ e - (-e / 90) := sub_le_sub (by linarith only [h1]) h3
        _ ≤ (102 / 100) * e := by linarith only [he_pos]
  have hc3_err : |(c3 : ℝ) / SR - C3| ≤ (104 / 100) * e := by
    rw [hc3_eq]; exact (horner_step c4 56 C4 ((102 / 100) * e) (by norm_num) hc3_sub hc4_err hC4_bd.1 hC4_bd.2).trans (by push_cast; linarith only [he_pos])
  have hc2_err : |(c2 : ℝ) / SR - C2| ≤ (107 / 100) * e := by
    rw [hc2_eq]; exact (horner_step c3 30 C3 ((104 / 100) * e) (by norm_num) hc2_sub hc3_err hC3_bd.1 hC3_bd.2).trans (by push_cast; linarith only [he_pos])
  have hc1_err : |(c1 : ℝ) / SR - C1| ≤ (116 / 100) * e := by
    rw [hc1_eq]; exact (horner_step c2 12 C2 ((107 / 100) * e) (by norm_num) hc1_sub hc2_err hC2_bd.1 hC2_bd.2).trans (by push_cast; linarith only [he_pos])
  have hcv_err : |(cvN : ℝ) / SR - (1 - r ^ 2 * C1 / 2)| ≤ (193 / 100) * e := by
    rw [hcv_eq]; exact (horner_step c1 2 C1 ((116 / 100) * e) (by norm_num) hcv_sub hc1_err hC1_bd.1 hC1_bd.2).trans (by push_cast; linarith only [he_pos])
  have hsv_err : |(svN : ℝ) / SR - r * S1| ≤ (212 / 100) * e := by
    have hdiv := nat_div_err (a * s1) 100000000 (by norm_num)
    have h1 : |(svN : ℝ) / SR - r * ((s1 : ℝ) / SR)| ≤ e := by
      have heq : (svN : ℝ) / SR - r * ((s1 : ℝ) / SR) =
          ((((a * s1) / 100000000 : ℕ) : ℝ) - ((a * s1 : ℕ) : ℝ) / 100000000) / SR := by
        dsimp only [r]; rw [hsv_eq]; push_cast; rw [hSR_eq]; field_simp [SR_ne]
      rw [heq, abs_div, abs_of_pos SR_pos]
      exact (div_le_div_of_nonneg_right hdiv SR_pos.le).trans_eq (by dsimp only [e])
    have h2 : |r * ((s1 : ℝ) / SR) - r * S1| ≤ (85 / 100) * ((131 / 100) * e) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hr_nn]
      exact mul_le_mul hr_le hs1_err (abs_nonneg _) (by norm_num)
    have htri := abs_add_le ((svN : ℝ) / SR - r * ((s1 : ℝ) / SR)) (r * ((s1 : ℝ) / SR) - r * S1)
    rw [sub_add_sub_cancel] at htri
    linarith only [htri, h1, h2, he_pos]
  have htrig := trig_taylor_bounds r
  have hr_abs : |r| ≤ 85 / 100 := by rw [abs_of_nonneg hr_nn]; exact hr_le
  have hS1_eq : r * S1 = r - r ^ 3 / 6 + r ^ 5 / 120 - r ^ 7 / 5040 + r ^ 9 / 362880 := by
    dsimp only [S1, S2, S3, S4]; ring
  have hC1_eq : 1 - r ^ 2 * C1 / 2 =
      1 - r ^ 2 / 2 + r ^ 4 / 24 - r ^ 6 / 720 + r ^ 8 / 40320 - r ^ 10 / 3628800 := by
    dsimp only [C1, C2, C3, C4]; ring
  constructor
  · have hrem : |Real.sin r - r * S1| ≤ (50 / 100) * e := by
      rw [hS1_eq]
      refine htrig.2.2.1.trans ?_
      calc |r| ^ 11 / 39916800 ≤ (85 / 100 : ℝ) ^ 11 / 39916800 := by gcongr
        _ ≤ (50 / 100) * e := by norm_num [e, SR, S]
    have htri := abs_add_le ((svN : ℝ) / SR - r * S1) (r * S1 - Real.sin r)
    rw [sub_add_sub_cancel, abs_sub_comm (r * S1) (Real.sin r)] at htri
    have h3 : (3 : ℝ) / SR = 3 * e := by dsimp only [e]; ring
    change |(svN : ℝ) / SR - Real.sin r| ≤ 3 / SR; rw [h3]; linarith only [htri, hsv_err, hrem, he_pos]
  · have hrem : |Real.cos r - (1 - r ^ 2 * C1 / 2)| ≤ (50 / 100) * e := by
      rw [hC1_eq]
      refine htrig.2.2.2.trans ?_
      calc |r| ^ 12 / 479001600 ≤ (85 / 100 : ℝ) ^ 12 / 479001600 := by gcongr
        _ ≤ (50 / 100) * e := by norm_num [e, SR, S]
    have htri := abs_add_le ((cvN : ℝ) / SR - (1 - r ^ 2 * C1 / 2)) ((1 - r ^ 2 * C1 / 2) - Real.cos r)
    rw [sub_add_sub_cancel, abs_sub_comm (1 - r ^ 2 * C1 / 2) (Real.cos r)] at htri
    have h3 : (3 : ℝ) / SR = 3 * e := by dsimp only [e]; ring
    change |(cvN : ℝ) / SR - Real.cos r| ≤ 3 / SR; rw [h3]; linarith only [htri, hcv_err, hrem, he_pos]

lemma scPoly_err {a : ℕ} (ha : a ≤ 85000000) :
    let r2 : ℕ := (a * a) / 100000000
    |((scSinPoly a r2 : ℝ) / SR) - Real.sin ((a : ℝ) / SR)| ≤ 3 / SR ∧
    |((scCosPoly r2 : ℝ) / SR) - Real.cos ((a : ℝ) / SR)| ≤ 3 / SR := by
  exact sincosNat100_poly_err ha rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

lemma scQuad_mem {k : ℕ} {si ci : Iv} {rExact : ℝ}
    (hs_mem : si.mem (Real.sin rExact)) (hc_mem : ci.mem (Real.cos rExact)) :
    (scQuad k si ci).1.mem (Real.sin (rExact + ((k : ℤ) : ℝ) * (Real.pi / 2))) ∧
    (scQuad k si ci).2.mem (Real.cos (rExact + ((k : ℤ) : ℝ) * (Real.pi / 2))) := by
  have hq := sincos_add_int_mul_pi2 rExact (k : ℤ)
  have hmod_eq : ((k : ℤ) % 4) = ((k % 4 : ℕ) : ℤ) := by omega
  rw [hmod_eq] at hq
  dsimp only [scQuad]
  have hm_cases : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hm_cases with hm | hm | hm | hm
  · simp only [hm] at hq ⊢; rw [hq.1, hq.2]; exact ⟨hs_mem, hc_mem⟩
  · simp only [hm] at hq ⊢; rw [hq.1, hq.2]; exact ⟨hc_mem, Iv.mem_neg hs_mem⟩
  · simp only [hm] at hq ⊢; rw [hq.1, hq.2]; exact ⟨Iv.mem_neg hs_mem, Iv.mem_neg hc_mem⟩
  · simp only [hm] at hq ⊢; rw [hq.1, hq.2]; exact ⟨Iv.mem_neg hc_mem, hs_mem⟩

lemma sincosNat100_mem (xN : ℕ) :
    (sincosNat100 xN).1.mem (Real.sin ((xN : ℝ) / SR)) ∧
    (sincosNat100 xN).2.mem (Real.cos ((xN : ℝ) / SR)) := by
  set k : ℕ := (xN + 78539816) / 157079633
  set target : ℕ := k * 157079633
  set neg : Bool := decide (xN < target)
  set a : ℕ := if neg then target - xN else xN - target
  have hred : scReduce xN = (k, neg, a) := rfl
  by_cases ha : a ≤ 85000000
  · set r2 : ℕ := (a * a) / 100000000
    set svN : ℕ := scSinPoly a r2
    set cvN : ℕ := scCosPoly r2
    set err : ℤ := (k : ℤ) + 10
    set sv : ℤ := if neg then -(svN : ℤ) else (svN : ℤ)
    set si : Iv := ⟨sv - err, sv + err⟩
    set ci : Iv := ⟨(cvN : ℤ) - err, (cvN : ℤ) + err⟩
    have hdef : sincosNat100 xN = scQuad k si ci := by
      unfold sincosNat100; rw [hred]; exact if_pos ha
    rw [hdef]
    obtain ⟨hs_poly, hc_poly⟩ := scPoly_err ha
    set rApprox : ℝ := if neg = true then -((a : ℝ) / SR) else (a : ℝ) / SR
    set rExact : ℝ := (xN : ℝ) / SR - (k : ℝ) * (Real.pi / 2)
    have hrApprox_eq : rApprox = (xN : ℝ) / SR - (k : ℝ) * (157079633 / SR) := by
      dsimp only [rApprox, a, neg, target]
      by_cases hlt : xN < k * 157079633
      · simp only [decide_eq_true hlt, ↓reduceIte]
        rw [Nat.cast_sub hlt.le]; push_cast; ring
      · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.cast_sub (not_lt.mp hlt)]; push_cast; ring
    have hr_diff : |rExact - rApprox| ≤ (k : ℝ) / SR := by
      have heq : rExact - rApprox = (k : ℝ) * (157079633 / SR - Real.pi / 2) := by
        rw [hrApprox_eq]; dsimp only [rExact]; ring
      rw [heq, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
      have hp1 := Real.pi_gt_d20
      have hp2 := Real.pi_lt_d20
      have hpi_err : |157079633 / SR - Real.pi / 2| ≤ 1 / SR := by
        rw [abs_le]; norm_num [SR, S] at hp1 hp2 ⊢; constructor <;> linarith
      calc (k : ℝ) * |157079633 / SR - Real.pi / 2| ≤ (k : ℝ) * (1 / SR) :=
            mul_le_mul_of_nonneg_left hpi_err (Nat.cast_nonneg k)
        _ = (k : ℝ) / SR := by ring
    have hs_approx : |(sv : ℝ) / SR - Real.sin rApprox| ≤ 3 / SR := by
      dsimp only [sv, rApprox]
      by_cases hneg : neg = true
      · simp only [hneg, ↓reduceIte, Int.cast_neg, Int.cast_natCast, neg_div, Real.sin_neg]
        have heq : -((svN : ℝ) / SR) - -Real.sin ((a : ℝ) / SR) = -(((svN : ℝ) / SR) - Real.sin ((a : ℝ) / SR)) := by ring
        rw [heq, abs_neg]; exact hs_poly
      · simp only [hneg]; exact hs_poly
    have hc_approx : |((cvN : ℤ) : ℝ) / SR - Real.cos rApprox| ≤ 3 / SR := by
      dsimp only [rApprox]
      by_cases hneg : neg = true
      · simp only [hneg, ↓reduceIte, Int.cast_natCast, Real.cos_neg]; exact hc_poly
      · simp only [hneg, Int.cast_natCast]; exact hc_poly
    have hs_mem : si.mem (Real.sin rExact) := by
      have h1 : |Real.sin rExact - Real.sin rApprox| ≤ (k : ℝ) / SR :=
        (Real.abs_sin_sub_sin_le rExact rApprox).trans hr_diff
      have h2 : |Real.sin rExact - (sv : ℝ) / SR| ≤ ((err : ℝ) / SR) := by
        have htri := abs_add_le (Real.sin rExact - Real.sin rApprox) (Real.sin rApprox - (sv : ℝ) / SR)
        rw [sub_add_sub_cancel, abs_sub_comm (Real.sin rApprox)] at htri
        have herr_eq : (err : ℝ) / SR = ((k : ℝ) + 10) / SR := by dsimp only [err]; push_cast; rfl
        rw [herr_eq]
        have : (k : ℝ) / SR + 3 / SR ≤ ((k : ℝ) + 10) / SR := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) SR_pos.le
        linarith
      rw [abs_le] at h2
      dsimp only [si, Iv.mem]
      push_cast; rw [sub_div, add_div]
      exact ⟨by linarith, by linarith⟩
    have hc_mem : ci.mem (Real.cos rExact) := by
      have h1 : |Real.cos rExact - Real.cos rApprox| ≤ (k : ℝ) / SR :=
        (Real.abs_cos_sub_cos_le rExact rApprox).trans hr_diff
      have h2 : |Real.cos rExact - ((cvN : ℤ) : ℝ) / SR| ≤ ((err : ℝ) / SR) := by
        have htri := abs_add_le (Real.cos rExact - Real.cos rApprox) (Real.cos rApprox - ((cvN : ℤ) : ℝ) / SR)
        rw [sub_add_sub_cancel, abs_sub_comm (Real.cos rApprox)] at htri
        have herr_eq : (err : ℝ) / SR = ((k : ℝ) + 10) / SR := by dsimp only [err]; push_cast; rfl
        rw [herr_eq]
        have : (k : ℝ) / SR + 3 / SR ≤ ((k : ℝ) + 10) / SR := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) SR_pos.le
        linarith
      rw [abs_le] at h2
      dsimp only [ci, Iv.mem]
      constructor
      · rw [Int.cast_sub, sub_div]; linarith only [h2.1]
      · rw [Int.cast_add, add_div]; linarith only [h2.2]
    have hx_eq : (xN : ℝ) / SR = rExact + ((k : ℤ) : ℝ) * (Real.pi / 2) := by
      dsimp only [rExact]; push_cast; ring
    rw [hx_eq]
    exact scQuad_mem hs_mem hc_mem
  · have hdef : sincosNat100 xN = (⟨-S, S⟩, ⟨-S, S⟩) := by
      unfold sincosNat100; rw [hred]; exact if_neg ha
    rw [hdef]
    constructor
    · dsimp only [Iv.mem]; rw [Int.cast_neg, neg_div, div_self SR_ne]
      exact ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
    · dsimp only [Iv.mem]; rw [Int.cast_neg, neg_div, div_self SR_ne]
      exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

lemma prod_fst_eq {α β : Type*} (a : α) (b : β) : (a, b).1 = a := rfl
lemma prod_snd_eq {α β : Type*} (a : α) (b : β) : (a, b).2 = b := rfl

lemma sincosPtFast_mem (x : ℤ) :
    (sincosPtFast x).1.mem (Real.sin ((x : ℝ) / SR)) ∧
    (sincosPtFast x).2.mem (Real.cos ((x : ℝ) / SR)) := by
  by_cases hx : 0 ≤ x
  · have hdef : sincosPtFast x = sincosNat100 x.toNat := if_pos hx
    rw [hdef]
    have h := sincosNat100_mem x.toNat
    have heq : ((x.toNat : ℕ) : ℝ) = (x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hx
    rw [heq] at h; exact h
  · have hdef : sincosPtFast x = (Iv.neg (sincosNat100 (-x).toNat).1, (sincosNat100 (-x).toNat).2) := if_neg hx
    rw [hdef, prod_fst_eq, prod_snd_eq]
    have h := sincosNat100_mem (-x).toNat
    have heq : (((-x).toNat : ℕ) : ℝ) = -(x : ℝ) := by
      have h1 : ((-x).toNat : ℤ) = -x := Int.toNat_of_nonneg (by omega)
      exact_mod_cast h1
    rw [heq, neg_div, Real.sin_neg, Real.cos_neg] at h
    have h2 := Iv.mem_neg h.1
    rw [neg_neg] at h2
    exact ⟨h2, h.2⟩

lemma trig_linear_taylor (m d : ℝ) :
    |Real.sin (m + d) - (Real.sin m + d * Real.cos m)| ≤ d ^ 2 / 2 ∧
    |Real.cos (m + d) - (Real.cos m - d * Real.sin m)| ≤ d ^ 2 / 2 := by
  have h1 : ∀ t : ℝ, |Real.cos (m + t) - Real.cos m| ≤ 1 * |t| ^ 1 := fun t => by
    simpa [add_sub_cancel_left] using Real.abs_cos_sub_cos_le (m + t) m
  have h2 : ∀ t : ℝ, |Real.sin (m + t) - Real.sin m| ≤ 1 * |t| ^ 1 := fun t => by
    simpa [add_sub_cancel_left] using Real.abs_sin_sub_sin_le (m + t) m
  constructor
  · have h := abs_bound_of_deriv_pow (f := fun t => Real.sin (m + t) - (Real.sin m + t * Real.cos m))
      (f' := fun t => Real.cos (m + t) - Real.cos m) (c := 1) (n := 1) zero_le_one (by simp)
      (fun t => (((hasDerivAt_id t).const_add m).sin.sub ((hasDerivAt_const t (Real.sin m)).add ((hasDerivAt_id t).mul_const (Real.cos m)))).congr_deriv (by dsimp only [id]; ring))
      (by fun_prop) h1 d
    rw [sq_abs] at h; linarith
  · have h := abs_bound_of_deriv_pow (f := fun t => Real.cos (m + t) - (Real.cos m - t * Real.sin m))
      (f' := fun t => -(Real.sin (m + t) - Real.sin m)) (c := 1) (n := 1) zero_le_one (by simp)
      (fun t => (((hasDerivAt_id t).const_add m).cos.sub ((hasDerivAt_const t (Real.cos m)).sub ((hasDerivAt_id t).mul_const (Real.sin m)))).congr_deriv (by dsimp only [id]; ring))
      (by fun_prop) (fun t => by rw [abs_neg]; exact h2 t) d
    rw [sq_abs] at h; linarith

lemma trig_taylor_small {x : ℝ} (hx : |x| ≤ 1 / 2) :
    ((0 ≤ sincR x - (1 - x ^ 2 / 6 + x ^ 4 / 120 - x ^ 6 / 5040) ∧
      sincR x - (1 - x ^ 2 / 6 + x ^ 4 / 120 - x ^ 6 / 5040) ≤ 2 / SR) ∨ x = 0) ∧
    ((0 ≤ cosqR x - (1 / 2 - x ^ 2 / 24 + x ^ 4 / 720 - x ^ 6 / 40320) ∧
      cosqR x - (1 / 2 - x ^ 2 / 24 + x ^ 4 / 720 - x ^ 6 / 40320) ≤ 2 / SR) ∨ x = 0) := by
  have htb := trig_taylor_bounds x
  constructor
  · by_cases hx0 : x = 0
    · exact Or.inr hx0
    · left; dsimp only [sincR]; rw [if_neg hx0]
      have hdiv : Real.sin x / x - (1 - x ^ 2 / 6 + x ^ 4 / 120 - x ^ 6 / 5040) - x ^ 8 / 362880 =
          (Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880)) / x := by field_simp [hx0]; ring
      have hrem : |Real.sin x / x - (1 - x ^ 2 / 6 + x ^ 4 / 120 - x ^ 6 / 5040) - x ^ 8 / 362880| ≤ |x| ^ 10 / 39916800 := by
        rw [hdiv, abs_div]
        calc _ ≤ (|x| ^ 11 / 39916800) / |x| := div_le_div_of_nonneg_right htb.2.2.1 (abs_nonneg x)
          _ = |x| ^ 10 / 39916800 := by field_simp [abs_ne_zero.mpr hx0]
      rw [abs_le] at hrem
      have h8 : x ^ 8 = |x| ^ 8 := by rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, pow_mul, sq_abs]
      have h10 : |x| ^ 10 = |x| ^ 8 * |x| ^ 2 := by ring
      have hx2 : |x| ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg x]
      have hx8 : |x| ^ 8 ≤ (1 / 2 : ℝ) ^ 8 := pow_le_pow_left₀ (abs_nonneg x) hx 8
      have hlo : |x| ^ 10 / 39916800 ≤ x ^ 8 / 362880 := by
        rw [h8, h10]; nlinarith [pow_nonneg (abs_nonneg x) 8]
      have hhi : x ^ 8 / 362880 + |x| ^ 10 / 39916800 ≤ 2 / SR := by
        rw [h8, h10]; have : |x| ^ 8 * |x| ^ 2 ≤ (1 / 2 : ℝ) ^ 8 * (1 / 4) := mul_le_mul hx8 hx2 (sq_nonneg _) (by positivity)
        norm_num [SR, S] at *; linarith
      exact ⟨by linarith, by linarith⟩
  · by_cases hx0 : x = 0
    · exact Or.inr hx0
    · left; dsimp only [cosqR]; rw [if_neg hx0]
      have hdiv : (1 - Real.cos x) / x ^ 2 - (1 / 2 - x ^ 2 / 24 + x ^ 4 / 720 - x ^ 6 / 40320) - x ^ 8 / 3628800 =
          -(Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800)) / x ^ 2 := by
        field_simp [hx0]; ring
      have hrem : |(1 - Real.cos x) / x ^ 2 - (1 / 2 - x ^ 2 / 24 + x ^ 4 / 720 - x ^ 6 / 40320) - x ^ 8 / 3628800| ≤ |x| ^ 10 / 479001600 := by
        rw [hdiv, abs_div, abs_neg, abs_pow]
        calc _ ≤ (|x| ^ 12 / 479001600) / |x| ^ 2 := div_le_div_of_nonneg_right htb.2.2.2 (sq_nonneg _)
          _ = |x| ^ 10 / 479001600 := by field_simp [abs_ne_zero.mpr hx0]
      rw [abs_le] at hrem
      have h8 : x ^ 8 = |x| ^ 8 := by rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, pow_mul, sq_abs]
      have h10 : |x| ^ 10 = |x| ^ 8 * |x| ^ 2 := by ring
      have hx2 : |x| ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg x]
      have hx8 : |x| ^ 8 ≤ (1 / 2 : ℝ) ^ 8 := pow_le_pow_left₀ (abs_nonneg x) hx 8
      have hlo : |x| ^ 10 / 479001600 ≤ x ^ 8 / 3628800 := by
        rw [h8, h10]; nlinarith [pow_nonneg (abs_nonneg x) 8]
      have hhi : x ^ 8 / 3628800 + |x| ^ 10 / 479001600 ≤ 2 / SR := by
        rw [h8, h10]; have : |x| ^ 8 * |x| ^ 2 ≤ (1 / 2 : ℝ) ^ 8 * (1 / 4) := mul_le_mul hx8 hx2 (sq_nonneg _) (by positivity)
        norm_num [SR, S] at *; linarith
      exact ⟨by linarith, by linarith⟩

lemma abs_sincR_le_one (x : ℝ) : |sincR x| ≤ 1 := by
  dsimp only [sincR]; split_ifs with h
  · norm_num
  · rw [abs_div, div_le_one (abs_pos.mpr h)]; exact Real.abs_sin_le_abs

lemma cosqR_bounds (x : ℝ) : 0 ≤ cosqR x ∧ cosqR x ≤ 1 / 2 := by
  dsimp only [cosqR]; split_ifs with h
  · norm_num
  · constructor
    · exact div_nonneg (by linarith [Real.cos_le_one x]) (sq_nonneg x)
    · rw [div_le_iff₀ (sq_pos_of_ne_zero h)]
      have h1 : ∀ t : ℝ, |Real.sin t| ≤ 1 * |t| ^ 1 := fun t => by simpa using Real.abs_sin_le_abs (x := t)
      have h2 := abs_bound_of_deriv_pow (f := fun s => 1 - Real.cos s) (f' := Real.sin) (c := 1) (n := 1)
        zero_le_one (by simp) (fun s => ((hasDerivAt_const s (1 : ℝ)).sub (Real.hasDerivAt_cos s)).congr_deriv (by ring))
        Real.continuous_sin h1 x
      rw [abs_of_nonneg (by linarith [Real.cos_le_one x]), sq_abs] at h2; linarith

lemma sincosIvFast_mem {A : Iv} {x : ℝ} (hx : A.mem x) :
    (sincosIvFast A).1.mem (Real.sin x) ∧ (sincosIvFast A).2.mem (Real.cos x) := by
  set mid : ℤ := fdiv (A.lo + A.hi) 2
  have hmid_eq : fdivN (A.lo + A.hi) 2 = mid := fdivN_eq _ (by norm_num)
  set rad : ℤ := max (A.hi - mid) (mid - A.lo)
  set sc := sincosPtFast mid
  set dIv : Iv := ⟨A.lo - mid, A.hi - mid⟩
  set err : ℤ := cdiv (rad * rad) (2 * S)
  have herr_eq : cdivN (rad * rad) 200000000 = err := cdivN_eq _ (by norm_num)
  set mR : ℝ := (mid : ℝ) / SR
  set dR : ℝ := x - mR
  have hsc := sincosPtFast_mem mid
  have hd_mem : dIv.mem dR := by
    dsimp only [Iv.mem, dIv, dR, mR]; push_cast; rw [sub_div, sub_div]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hrad_nn : 0 ≤ rad := by
    have hlo_hi : A.lo ≤ A.hi := Iv.lo_le_hi_of_mem hx
    dsimp only [rad, mid, fdiv]; omega
  have hd_le_rad : |dR| ≤ (rad : ℝ) / SR := by
    have h1 : (A.lo - mid : ℝ) / SR ≤ dR := by dsimp only [dR, mR]; rw [sub_div]; linarith [hx.1]
    have h2 : dR ≤ (A.hi - mid : ℝ) / SR := by dsimp only [dR, mR]; rw [sub_div]; linarith [hx.2]
    have h3 : -(rad : ℝ) ≤ (A.lo - mid : ℝ) := by
      have : -rad ≤ A.lo - mid := by dsimp only [rad]; omega
      exact_mod_cast this
    have h4 : (A.hi - mid : ℝ) ≤ (rad : ℝ) := by
      have : A.hi - mid ≤ rad := le_max_left _ _
      exact_mod_cast this
    rw [abs_le]
    exact ⟨le_trans (by rw [← neg_div]; exact div_le_div_of_nonneg_right h3 SR_pos.le) h1,
           le_trans h2 (div_le_div_of_nonneg_right h4 SR_pos.le)⟩
  have herr_ge : dR ^ 2 / 2 ≤ (err : ℝ) / SR := by
    have hsq : dR ^ 2 ≤ ((rad : ℝ) / SR) ^ 2 := by
      nlinarith [sq_abs dR, abs_nonneg dR, div_nonneg (int_cast_nn hrad_nn) SR_pos.le]
    have hcd := div_le_cdiv (a := rad * rad) (b := 2 * S) (by norm_num [S])
    have heq : ((rad * rad : ℤ) : ℝ) / ((2 * S : ℤ) : ℝ) / SR = ((rad : ℝ) / SR) ^ 2 / 2 := by
      push_cast; norm_num [SR, S]; ring
    calc dR ^ 2 / 2 ≤ ((rad : ℝ) / SR) ^ 2 / 2 := by linarith
      _ = ((rad * rad : ℤ) : ℝ) / ((2 * S : ℤ) : ℝ) / SR := heq.symm
      _ ≤ (err : ℝ) / SR := div_le_div_of_nonneg_right hcd SR_pos.le
  have htay := trig_linear_taylor mR dR
  have hxm : mR + dR = x := by dsimp only [dR]; ring
  rw [hxm] at htay
  have hs_pad : (Iv.pad (Iv.add sc.1 (Iv.mul dIv sc.2)) err).mem (Real.sin x) :=
    Iv.mem_pad (Iv.mem_add hsc.1 (Iv.mem_mul hd_mem hsc.2)) (htay.1.trans herr_ge)
  have hc_pad : (Iv.pad (Iv.sub sc.2 (Iv.mul dIv sc.1)) err).mem (Real.cos x) :=
    Iv.mem_pad (Iv.mem_sub hsc.2 (Iv.mem_mul hd_mem hsc.1)) (htay.2.trans herr_ge)
  dsimp only [sincosIvFast]
  rw [hmid_eq, herr_eq]
  constructor
  · dsimp only [Iv.mem]
    constructor
    · rw [Int.cast_max, max_div_pos SR_pos]
      exact max_le (by rw [Int.cast_neg, neg_div, div_self SR_ne]; exact Real.neg_one_le_sin x) hs_pad.1
    · rw [Int.cast_min, min_div_pos SR_pos]
      exact le_min (by rw [div_self SR_ne]; exact Real.sin_le_one x) hs_pad.2
  · dsimp only [Iv.mem]
    constructor
    · rw [Int.cast_max, max_div_pos SR_pos]
      exact max_le (by rw [Int.cast_neg, neg_div, div_self SR_ne]; exact Real.neg_one_le_cos x) hc_pad.1
    · rw [Int.cast_min, min_div_pos SR_pos]
      exact le_min (by rw [div_self SR_ne]; exact Real.cos_le_one x) hc_pad.2

lemma sincosNarrowFast_mem {A : Iv} {x : ℝ} (hx : A.mem x) :
    (sincosNarrowFast A).1.mem (Real.sin x) ∧ (sincosNarrowFast A).2.mem (Real.cos x) := by
  set mid : ℤ := fdiv (A.lo + A.hi) 2
  have hmid_eq : fdivN (A.lo + A.hi) 2 = mid := fdivN_eq _ (by norm_num)
  set rad : ℤ := max (A.hi - mid) (mid - A.lo)
  have hsc := sincosPtFast_mem mid
  have hrad : |x - (mid : ℝ) / SR| ≤ (rad : ℝ) / SR := by
    have h1 : -rad ≤ A.lo - mid := by dsimp only [rad]; omega
    have h2 : A.hi - mid ≤ rad := le_max_left _ _
    have h1R : -(rad : ℝ) ≤ (A.lo : ℝ) - (mid : ℝ) := by exact_mod_cast h1
    have h2R : (A.hi : ℝ) - (mid : ℝ) ≤ (rad : ℝ) := by exact_mod_cast h2
    rw [abs_le]
    constructor
    · have := div_le_div_of_nonneg_right h1R SR_pos.le; rw [neg_div, sub_div] at this; linarith [hx.1]
    · have := div_le_div_of_nonneg_right h2R SR_pos.le; rw [sub_div] at this; linarith [hx.2]
  have hs_pad : (Iv.pad (sincosPtFast mid).1 rad).mem (Real.sin x) :=
    Iv.mem_pad hsc.1 ((Real.abs_sin_sub_sin_le x _).trans hrad)
  have hc_pad : (Iv.pad (sincosPtFast mid).2 rad).mem (Real.cos x) :=
    Iv.mem_pad hsc.2 ((Real.abs_cos_sub_cos_le x _).trans hrad)
  dsimp only [sincosNarrowFast]; rw [hmid_eq]
  constructor
  · dsimp only [Iv.mem]
    constructor
    · rw [Int.cast_max, max_div_pos SR_pos]
      exact max_le (by rw [Int.cast_neg, neg_div, div_self SR_ne]; exact Real.neg_one_le_sin x) hs_pad.1
    · rw [Int.cast_min, min_div_pos SR_pos]
      exact le_min (by rw [div_self SR_ne]; exact Real.sin_le_one x) hs_pad.2
  · dsimp only [Iv.mem]
    constructor
    · rw [Int.cast_max, max_div_pos SR_pos]
      exact max_le (by rw [Int.cast_neg, neg_div, div_self SR_ne]; exact Real.neg_one_le_cos x) hc_pad.1
    · rw [Int.cast_min, min_div_pos SR_pos]
      exact le_min (by rw [div_self SR_ne]; exact Real.cos_le_one x) hc_pad.2

lemma sincIvFast_mem {A : Iv} {x : ℝ} (hx : A.mem x) : (sincIvFast A).mem (sincR x) := by
  dsimp only [sincIvFast]
  split_ifs with hsmall hpos
  · have hlo : -(1 / 2 : ℝ) ≤ (A.lo : ℝ) / SR := by rw [le_div_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast hsmall.1
    have hhi : (A.hi : ℝ) / SR ≤ 1 / 2 := by rw [div_le_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast hsmall.2
    have hx_bd : |x| ≤ 1 / 2 := abs_le.mpr ⟨hlo.trans hx.1, hx.2.trans hhi⟩
    have hx2 := Iv.mem_sq hx; have hx4 := Iv.mem_sq hx2; have hx6 := Iv.mem_mul hx4 hx2
    have hp := Iv.mem_sub (Iv.mem_add (Iv.mem_sub Iv.mem_one (divPosInt_mem hx2 (d := 6) (by norm_num)))
      (divPosInt_mem hx4 (d := 120) (by norm_num))) (divPosInt_mem hx6 (d := 5040) (by norm_num))
    have hpoly_eq : 1 - x ^ 2 / (6 : ℕ) + (x ^ 2) ^ 2 / (120 : ℕ) - (x ^ 2) ^ 2 * x ^ 2 / (5040 : ℕ) =
        1 - x ^ 2 / 6 + x ^ 4 / 120 - x ^ 6 / 5040 := by push_cast; ring
    rw [hpoly_eq] at hp
    have ht := (trig_taylor_small hx_bd).1
    have hs_ge : 1 - x ^ 2 / 6 + x ^ 4 / 120 - x ^ 6 / 5040 ≤ sincR x := by
      rcases ht with ⟨h1, _⟩ | rfl
      · linarith
      · simp [sincR]
    have hs_le : sincR x ≤ (1 - x ^ 2 / 6 + x ^ 4 / 120 - x ^ 6 / 5040) + 2 / SR := by
      rcases ht with ⟨_, h2⟩ | rfl
      · linarith
      · norm_num [sincR, SR, S]
    dsimp only [Iv.mem] at hp ⊢
    push_cast; rw [add_div]
    exact ⟨hp.1.trans hs_ge, hs_le.trans (by linarith [hp.2])⟩
  · have hx_pos : 0 < x := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hpos) SR_pos) hx.1
    dsimp only [sincR]; rw [if_neg hx_pos.ne']
    exact Iv.mem_divPos (sincosIvFast_mem hx).1 hx hpos
  · dsimp only [Iv.mem]; rw [Int.cast_neg, neg_div, div_self SR_ne]
    exact abs_le.mp (abs_sincR_le_one x)

lemma cosqIvFast_mem {A : Iv} {x : ℝ} (hx : A.mem x) : (cosqIvFast A).mem (cosqR x) := by
  dsimp only [cosqIvFast]
  split_ifs with hsmall hpos
  · have hlo : -(1 / 2 : ℝ) ≤ (A.lo : ℝ) / SR := by rw [le_div_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast hsmall.1
    have hhi : (A.hi : ℝ) / SR ≤ 1 / 2 := by rw [div_le_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast hsmall.2
    have hx_bd : |x| ≤ 1 / 2 := abs_le.mpr ⟨hlo.trans hx.1, hx.2.trans hhi⟩
    have hx2 := Iv.mem_sq hx; have hx4 := Iv.mem_sq hx2; have hx6 := Iv.mem_mul hx4 hx2
    have hp := Iv.mem_sub (Iv.mem_add (Iv.mem_sub (by norm_num [Iv.mem, SR, S] : (⟨50000000, 50000000⟩ : Iv).mem (1 / 2))
      (divPosInt_mem hx2 (d := 24) (by norm_num)))
      (divPosInt_mem hx4 (d := 720) (by norm_num))) (divPosInt_mem hx6 (d := 40320) (by norm_num))
    have hpoly_eq : 1 / 2 - x ^ 2 / (24 : ℕ) + (x ^ 2) ^ 2 / (720 : ℕ) - (x ^ 2) ^ 2 * x ^ 2 / (40320 : ℕ) =
        1 / 2 - x ^ 2 / 24 + x ^ 4 / 720 - x ^ 6 / 40320 := by push_cast; norm_num; ring
    rw [hpoly_eq] at hp
    have ht := (trig_taylor_small hx_bd).2
    have hc_ge : 1 / 2 - x ^ 2 / 24 + x ^ 4 / 720 - x ^ 6 / 40320 ≤ cosqR x := by
      rcases ht with ⟨h1, _⟩ | rfl
      · linarith
      · simp [cosqR]
    have hc_le : cosqR x ≤ (1 / 2 - x ^ 2 / 24 + x ^ 4 / 720 - x ^ 6 / 40320) + 2 / SR := by
      rcases ht with ⟨_, h2⟩ | rfl
      · linarith
      · norm_num [cosqR, SR, S]
    dsimp only [Iv.mem] at hp ⊢
    push_cast; rw [add_div]
    exact ⟨hp.1.trans hc_ge, hc_le.trans (by linarith [hp.2])⟩
  · have hsq_pos : 0 < (Iv.sq A).lo := hpos
    have hx_ne : x ≠ 0 := by
      intro h0; subst h0
      have hsq := Iv.mem_sq hx
      have h1 : (0 : ℝ) < ((Iv.sq A).lo : ℝ) / SR := div_pos (Int.cast_pos.mpr hsq_pos) SR_pos
      linarith [hsq.1]
    dsimp only [cosqR]; rw [if_neg hx_ne]
    exact Iv.mem_divPos (Iv.mem_sub Iv.mem_one (sincosIvFast_mem hx).2) (Iv.mem_sq hx) hsq_pos
  · dsimp only [Iv.mem]; norm_num [SR, S]
    exact cosqR_bounds x

lemma dotRawLoop_mem {A B : List Iv} {xs ys : List ℝ}
    (hA : List.Forall₂ Iv.mem A xs) (hB : List.Forall₂ Iv.mem B ys)
    {lo hi : ℤ} {acc : ℝ} (hlo : (lo : ℝ) / (SR * SR) ≤ acc) (hhi : acc ≤ (hi : ℝ) / (SR * SR)) :
    (dotRawLoop A B lo hi).mem (acc + (List.zipWith (· * ·) xs ys).sum) := by
  induction hA generalizing B ys lo hi acc with
  | nil =>
    simp only [List.zipWith_nil_left, List.sum_nil, add_zero, dotRawLoop, Iv.mem]
    rw [fdivN_eq lo (by norm_num), cdivN_eq hi (by norm_num)]
    have hS_eq : ((100000000 : ℕ) : ℤ) = S := rfl
    rw [hS_eq]
    constructor
    · calc ((fdiv lo S : ℤ) : ℝ) / SR
          ≤ ((lo : ℝ) / SR) / SR := div_le_div_of_nonneg_right (fdiv_le_div (by norm_num [S])) SR_pos.le
        _ = (lo : ℝ) / (SR * SR) := div_div _ _ _
        _ ≤ acc := hlo
    · calc acc ≤ (hi : ℝ) / (SR * SR) := hhi
        _ = ((hi : ℝ) / SR) / SR := (div_div _ _ _).symm
        _ ≤ ((cdiv hi S : ℤ) : ℝ) / SR := div_le_div_of_nonneg_right (div_le_cdiv (by norm_num [S])) SR_pos.le
  | cons ha hAs ih =>
    cases hB with
    | nil =>
      simp only [List.zipWith_nil_right, List.sum_nil, add_zero, dotRawLoop, Iv.mem]
      rw [fdivN_eq lo (by norm_num), cdivN_eq hi (by norm_num)]
      have hS_eq : ((100000000 : ℕ) : ℤ) = S := rfl
      rw [hS_eq]
      constructor
      · calc ((fdiv lo S : ℤ) : ℝ) / SR
            ≤ ((lo : ℝ) / SR) / SR := div_le_div_of_nonneg_right (fdiv_le_div (by norm_num [S])) SR_pos.le
          _ = (lo : ℝ) / (SR * SR) := div_div _ _ _
          _ ≤ acc := hlo
      · calc acc ≤ (hi : ℝ) / (SR * SR) := hhi
          _ = ((hi : ℝ) / SR) / SR := (div_div _ _ _).symm
          _ ≤ ((cdiv hi S : ℤ) : ℝ) / SR := div_le_div_of_nonneg_right (div_le_cdiv (by norm_num [S])) SR_pos.le
    | cons hb hBs =>
      rename_i a x as xs b y bs ys
      dsimp only [dotRawLoop, List.zipWith_cons_cons, List.sum_cons]
      simp only [intMulN_eq, intMinN_eq, intMaxN_eq]
      have hterm : ((min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) : ℤ) : ℝ) / (SR * SR) ≤ x * y ∧
          x * y ≤ ((max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) : ℤ) : ℝ) / (SR * SR) := by
        have hc := mul_corners_bounds ha.1 ha.2 hb.1 hb.2
        have hSR2 : (0 : ℝ) < SR * SR := mul_pos SR_pos SR_pos
        have hdiv : ∀ u v : ℝ, u * v / (SR * SR) = (u / SR) * (v / SR) := fun u v => by ring
        constructor
        · refine le_trans ?_ hc.1
          simp only [Int.cast_min, Int.cast_mul, min_div_pos hSR2, hdiv]; exact le_rfl
        · refine hc.2.trans ?_
          simp only [Int.cast_max, Int.cast_mul, max_div_pos hSR2, hdiv]; exact le_rfl
      set pmin : ℤ := min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))
      set pmax : ℤ := max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))
      have hlo' : ((lo + pmin : ℤ) : ℝ) / (SR * SR) ≤ acc + x * y := by
        push_cast; rw [add_div]; linarith [hterm.1]
      have hhi' : acc + x * y ≤ ((hi + pmax : ℤ) : ℝ) / (SR * SR) := by
        push_cast; rw [add_div]; linarith [hterm.2]
      have hres := ih hBs hlo' hhi'
      rwa [add_assoc] at hres

lemma dotRaw_mem {A B : List Iv} {xs ys : List ℝ}
    (hA : List.Forall₂ Iv.mem A xs) (hB : List.Forall₂ Iv.mem B ys) :
    (dotRaw A B).mem ((List.zipWith (· * ·) xs ys).sum) := by
  have h := dotRawLoop_mem hA hB (lo := 0) (hi := 0) (acc := 0) (by simp) (by simp)
  simpa [dotRaw] using h

lemma checkCover2D_sound {p : Iv → Iv → Bool} {P : ℝ → ℝ → Prop}
    (hsound : ∀ yIv bIv, p yIv bIv = true → ∀ y b, yIv.mem y → bIv.mem b → P y b)
    {t : Cover2D} {ya yb ba bb : ℤ} (hok : checkCover2D p t ya yb ba bb = true)
    {y b : ℝ} (hy : (⟨ya, yb⟩ : Iv).mem y) (hb : (⟨ba, bb⟩ : Iv).mem b) : P y b := by
  induction t generalizing ya yb ba bb with
  | leaf => exact hsound ⟨ya, yb⟩ ⟨ba, bb⟩ hok y b hy hb
  | splitY ym l r ihl ihr =>
    simp only [checkCover2D, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases le_total y ((ym : ℝ) / SR) with hle | hge
    · exact ihl hok.1.2 ⟨hy.1, hle⟩ hb
    · exact ihr hok.2 ⟨hge, hy.2⟩ hb
  | splitB bm l r ihl ihr =>
    simp only [checkCover2D, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases le_total b ((bm : ℝ) / SR) with hle | hge
    · exact ihl hok.1.2 hy ⟨hb.1, hle⟩
    · exact ihr hok.2 hy ⟨hge, hb.2⟩

lemma checkCover1D_sound {p : Iv → Bool} {P : ℝ → Prop}
    (hsound : ∀ bIv, p bIv = true → ∀ b, bIv.mem b → P b)
    {t : Cover1D} {ba bb : ℤ} (hok : checkCover1D p t ba bb = true)
    {b : ℝ} (hb : (⟨ba, bb⟩ : Iv).mem b) : P b := by
  induction t generalizing ba bb with
  | leaf => exact hsound ⟨ba, bb⟩ hok b hb
  | split bm l r ihl ihr =>
    simp only [checkCover1D, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases le_total b ((bm : ℝ) / SR) with hle | hge
    · exact ihl hok.1.2 ⟨hb.1, hle⟩
    · exact ihr hok.2 ⟨hge, hb.2⟩

def btreeAll {α : Type} (P : ℤ → α → Prop) : BTree α → Prop
  | .leaf => True
  | .node k v l r => P k v ∧ btreeAll P l ∧ btreeAll P r

lemma btree_find?_sound {α : Type} {P : ℤ → α → Prop} {t : BTree α} (hall : btreeAll P t)
    {k : ℤ} {v : α} (h : t.find? k = some v) : P k v := by
  induction t with
  | leaf => simp [BTree.find?] at h
  | node key val l r ihl ihr =>
    dsimp only [BTree.find?] at h
    dsimp only [btreeAll] at hall
    split_ifs at h with h1 h2
    · exact ihl hall.2.1 h
    · exact ihr hall.2.2 h
    · have hk : k = key := by omega
      injection h with hv
      subst hk hv
      exact hall.1

lemma btreeAll_leaf {α : Type} {P : ℤ → α → Prop} : btreeAll P .leaf := trivial
lemma btreeAll_node {α : Type} {P : ℤ → α → Prop} {k : ℤ} {v : α} {l r : BTree α}
    (h1 : P k v) (h2 : btreeAll P l) (h3 : btreeAll P r) : btreeAll P (.node k v l r) := ⟨h1, h2, h3⟩

lemma yFullTable_find?_eq {k : ℤ} {v : YFullEntry} (h : yFullTable.find? k = some v) :
    v = computeYFull k :=
  btree_find?_sound (P := fun key val => val = computeYFull key)
    (by unfold yFullTable; repeat first | exact btreeAll_leaf | (apply btreeAll_node; exact rfl)) h

lemma yPhiTable_find?_eq {k : ℤ} {v : YPhiEntry} (h : yPhiTable.find? k = some v) :
    v = computeYPhi k :=
  btree_find?_sound (P := fun key val => val = computeYPhi key)
    (by unfold yPhiTable; repeat first | exact btreeAll_leaf | (apply btreeAll_node; exact rfl)) h

lemma bTable_find?_eq {k : ℤ} {v : BEntry} (h : bTable.find? k = some v) :
    v = computeBEntry k :=
  btree_find?_sound (P := fun key val => val = computeBEntry key)
    (by unfold bTable; repeat first | exact btreeAll_leaf | (apply btreeAll_node; exact rfl)) h


end FSC_Compact

end

/-! ## Part 4b-2: Region II contour soundness and analytic Filon/Taylor lemmas -/
section

open MeasureTheory Set Filter Topology Real
open FSC FSC_Interval FSC_CompactCerts

namespace FSC_Compact

/-! ### Section 4.2: Region II Contour Soundness (`y ∈ [13/4, 11]`, `β ∈ [0, 1]`, `H = 8`, `M = 18`) -/

noncomputable def dWR (β r : ℝ) : ℝ :=
  let a := (2 / Real.pi) * rlogInvR r
  let b := β * a
  sincR r * a ^ 2 * coshqR b - r * Real.sin r * cosqR (β * r) * Real.cosh b +
    Real.cos r * a * sincR (β * r) * sinhcR b

lemma sincR_mul (x : ℝ) : x * sincR x = Real.sin x := by
  dsimp only [sincR]; split_ifs with h
  · subst h; simp
  · exact mul_div_cancel₀ _ h

lemma cosqR_mul (x : ℝ) : x ^ 2 * cosqR x = 1 - Real.cos x := by
  dsimp only [cosqR]; split_ifs with h
  · subst h; simp
  · exact mul_div_cancel₀ _ (pow_ne_zero 2 h)

lemma sinhcR_mul (x : ℝ) : x * sinhcR x = Real.sinh x := by
  dsimp only [sinhcR]; split_ifs with h
  · subst h; simp
  · exact mul_div_cancel₀ _ h

lemma coshqR_mul (x : ℝ) : x ^ 2 * coshqR x = Real.cosh x - 1 := by
  dsimp only [coshqR]; split_ifs with h
  · subst h; simp
  · exact mul_div_cancel₀ _ (pow_ne_zero 2 h)

lemma Vfun_sub_sin_eq {β r : ℝ} (hr : 0 < r) :
    Vfun β r - Real.sin r = β ^ 2 * r * dWR β r := by
  set a : ℝ := (2 / Real.pi) * rlogInvR r
  set b : ℝ := β * a
  have hb_eq : (2 * β / Real.pi) * r * Real.log (1 / r) = b := by
    dsimp only [b, a, rlogInvR]; rw [if_neg hr.ne']; ring
  have h1 : Real.sin r = r * sincR r := (sincR_mul r).symm
  have h2 : Real.sin (β * r) = (β * r) * sincR (β * r) := (sincR_mul (β * r)).symm
  have h3 : Real.cos (β * r) = 1 - (β * r) ^ 2 * cosqR (β * r) := by linarith [cosqR_mul (β * r)]
  have h4 : Real.sinh b = b * sinhcR b := (sinhcR_mul b).symm
  have h5 : Real.cosh b - 1 = b ^ 2 * coshqR b := (coshqR_mul b).symm
  unfold Vfun dWR
  rw [hb_eq]
  calc Real.sin r * Real.cos (β * r) * Real.cosh b + Real.cos r * Real.sin (β * r) * Real.sinh b - Real.sin r
      = Real.sin r * (Real.cosh b - 1) - Real.sin r * (1 - Real.cos (β * r)) * Real.cosh b +
          Real.cos r * Real.sin (β * r) * Real.sinh b := by ring
    _ = (r * sincR r) * (b ^ 2 * coshqR b) - Real.sin r * ((β * r) ^ 2 * cosqR (β * r)) * Real.cosh b +
          Real.cos r * ((β * r) * sincR (β * r)) * (b * sinhcR b) := by
            rw [← h1, h5, ← cosqR_mul (β * r), h2, h4]
    _ = β ^ 2 * r * (sincR r * a ^ 2 * coshqR b - r * Real.sin r * cosqR (β * r) * Real.cosh b +
          Real.cos r * a * sincR (β * r) * sinhcR b) := by dsimp only [b]; ring

lemma abs_Vfun_le_cosh (β r : ℝ) :
    |Vfun β r| ≤ Real.cosh ((2 * β / Real.pi) * r * Real.log (1 / r)) := by
  set b : ℝ := (2 * β / Real.pi) * r * Real.log (1 / r)
  have hrew : Vfun β r = (1 / 2) * Real.exp b * Real.sin ((1 + β) * r) +
      (1 / 2) * Real.exp (-b) * Real.sin ((1 - β) * r) := by
    unfold Vfun
    rw [show (1 + β) * r = r + β * r by ring, show (1 - β) * r = r - β * r by ring,
      Real.sin_add, Real.sin_sub, Real.cosh_eq, Real.sinh_eq]
    dsimp only [b]; ring
  rw [hrew, Real.cosh_eq]
  have h1 : |(1 / 2) * Real.exp b * Real.sin ((1 + β) * r)| ≤ (1 / 2) * Real.exp b := by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have h2 : |(1 / 2) * Real.exp (-b) * Real.sin ((1 - β) * r)| ≤ (1 / 2) * Real.exp (-b) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  calc |(1 / 2) * Real.exp b * Real.sin ((1 + β) * r) + (1 / 2) * Real.exp (-b) * Real.sin ((1 - β) * r)|
      ≤ |(1 / 2) * Real.exp b * Real.sin ((1 + β) * r)| + |(1 / 2) * Real.exp (-b) * Real.sin ((1 - β) * r)| :=
        abs_add_le _ _
    _ ≤ (1 / 2) * Real.exp b + (1 / 2) * Real.exp (-b) := add_le_add h1 h2
    _ = (Real.exp b + Real.exp (-b)) / 2 := by ring

lemma cosh_le_exp_abs (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [Real.cosh_eq]
  have h1 : Real.exp x ≤ Real.exp |x| := Real.exp_le_exp.mpr (le_abs_self x)
  have h2 : Real.exp (-x) ≤ Real.exp |x| := Real.exp_le_exp.mpr (neg_le_abs x)
  linarith

lemma integral_y_exp_sin_Ioi {y : ℝ} (hy : 0 < y) :
    (∫ u in Ioi (0 : ℝ), y * Real.exp (-u) * Real.sin (u / y)) = 1 - 1 / (1 + y ^ 2) := by
  set C : ℝ := y ^ 3 / (1 + y ^ 2)
  set G : ℝ → ℝ := fun u => -C * Real.exp (-u) * (Real.sin (u / y) + (1 / y) * Real.cos (u / y))
  have hden : (1 : ℝ) + y ^ 2 ≠ 0 := by positivity
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt G (y * Real.exp (-u) * Real.sin (u / y)) u := by
    intro u _
    have h1 : HasDerivAt (fun x => -C * Real.exp (-x)) (C * Real.exp (-u)) u := by
      exact ((hasDerivAt_id u).neg.exp.const_mul (-C)).congr_deriv (by simp)
    have h2 : HasDerivAt (fun x => Real.sin (x / y) + (1 / y) * Real.cos (x / y))
        ((1 / y) * Real.cos (u / y) - (1 / y ^ 2) * Real.sin (u / y)) u := by
      have ha : HasDerivAt (fun x => x / y) (1 / y) u := by simpa using (hasDerivAt_id u).div_const y
      have hs := ha.sin
      have hc := (ha.cos).const_mul (1 / y)
      exact (hs.add hc).congr_deriv (by ring)
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [C]; field_simp [hy.ne', hden]; ring
  have hcont : ContinuousWithinAt G (Ici 0) 0 := (by fun_prop : Continuous G).continuousWithinAt
  have hint : IntegrableOn (fun u : ℝ => y * Real.exp (-u) * Real.sin (u / y)) (Ioi 0) := by
    have hb : IntegrableOn (fun u : ℝ => y * Real.exp (-u)) (Ioi 0) :=
      (integrableOn_exp_neg_mul_Ioi zero_lt_one).congr_fun (fun u _ => by simp) measurableSet_Ioi |>.const_mul y
    refine hb.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hy (Real.exp_pos _))]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have htop : Tendsto G atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun u : ℝ => (|C| * (1 + 1 / y)) * Real.exp (-u)) ?_ ?_
    · intro u
      dsimp only [G]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
      have hsc : |Real.sin (u / y) + (1 / y) * Real.cos (u / y)| ≤ 1 + 1 / y := by
        calc |Real.sin (u / y) + (1 / y) * Real.cos (u / y)|
            ≤ |Real.sin (u / y)| + |(1 / y) * Real.cos (u / y)| := abs_add_le _ _
          _ = |Real.sin (u / y)| + (1 / y) * |Real.cos (u / y)| := by rw [abs_mul, abs_of_pos (div_pos one_pos hy)]
          _ ≤ 1 + (1 / y) * 1 := add_le_add (Real.abs_sin_le_one _) (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity))
          _ = 1 + 1 / y := by ring
      have h1 := mul_le_mul_of_nonneg_left hsc (mul_nonneg (abs_nonneg C) (Real.exp_pos (-u)).le)
      linarith
    · simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (|C| * (1 + 1 / y))
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htop
  have hG0 : G 0 = -(1 - 1 / (1 + y ^ 2)) := by
    dsimp only [G, C]; simp only [neg_zero, Real.exp_zero, zero_div, Real.sin_zero, Real.cos_zero]
    field_simp [hy.ne', hden]; ring
  rw [hG0] at h; linarith

lemma integral_y2_2subu_exp_sin_Ioi {y : ℝ} (hy : 0 < y) :
    (∫ u in Ioi (0 : ℝ), y ^ 2 * (2 - u) * Real.exp (-u) * Real.sin (u / y)) =
      2 * y ^ 3 / (1 + y ^ 2) ^ 2 := by
  set z : ℂ := (-1 : ℂ) + Complex.I / (y : ℂ)
  have hz : z ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [z] at hre
  set w : ℂ := z⁻¹
  set GC : ℝ → ℂ := fun u => (((2 - (u : ℂ)) * w + w ^ 2) * Complex.exp (z * (u : ℂ)))
  set G : ℝ → ℝ := fun u => y ^ 2 * (GC u).im
  have hderivC : ∀ u : ℝ, HasDerivAt GC ((2 - (u : ℂ)) * Complex.exp (z * (u : ℂ))) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => (2 - (x : ℂ)) * w + w ^ 2) (-w) u := by
      have hx : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
      exact ((((hasDerivAt_const u (2 : ℂ)).sub hx).mul_const w).add_const (w ^ 2)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp (z * (x : ℂ))) (Complex.exp (z * (u : ℂ)) * z) u := by
      have hx : HasDerivAt (fun x : ℝ => z * (x : ℂ)) z u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul z
      exact (hx.cexp).congr_deriv (by ring)
    refine (h1.mul h2).congr_deriv ?_
    have hwz : w * z = 1 := inv_mul_cancel₀ hz
    calc -w * Complex.exp (z * (u : ℂ)) + ((2 - (u : ℂ)) * w + w ^ 2) * (Complex.exp (z * (u : ℂ)) * z)
        = (-w + (2 - (u : ℂ)) * (w * z) + w * (w * z)) * Complex.exp (z * (u : ℂ)) := by ring
      _ = (2 - (u : ℂ)) * Complex.exp (z * (u : ℂ)) := by rw [hwz]; ring
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt G (y ^ 2 * (2 - u) * Real.exp (-u) * Real.sin (u / y)) u := by
    intro u _
    have him := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt u (hderivC u)).const_mul (y ^ 2)
    refine him.congr_deriv ?_
    have hzu : z * (u : ℂ) = (-u : ℝ) + ((u / y : ℝ) : ℂ) * Complex.I := by
      dsimp only [z]; push_cast; ring
    have hexp_im : ((2 - (u : ℂ)) * Complex.exp (z * (u : ℂ))).im = (2 - u) * Real.exp (-u) * Real.sin (u / y) := by
      rw [hzu, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.add_re, Complex.sub_im, Complex.sub_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    simp only [Complex.imCLM_apply, hexp_im]; ring
  have hcont : ContinuousWithinAt G (Ici 0) 0 :=
    (continuous_iff_continuousAt.mpr fun x =>
      ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hderivC x)).const_mul (y ^ 2)).continuousAt).continuousWithinAt
  have hint : IntegrableOn (fun u : ℝ => y ^ 2 * (2 - u) * Real.exp (-u) * Real.sin (u / y)) (Ioi 0) := by
    have hb : IntegrableOn (fun u : ℝ => (2 * y ^ 2) * Real.exp (-u) + y ^ 2 * (u * Real.exp (-u))) (Ioi 0) := by
      have h0 : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi 0) :=
        (integrableOn_exp_neg_mul_Ioi zero_lt_one).congr_fun (fun u _ => by simp) measurableSet_Ioi
      have h1 : IntegrableOn (fun u : ℝ => u * Real.exp (-u)) (Ioi 0) :=
        (integrableOn_pow_exp_neg_mul 1 zero_lt_one).congr_fun (fun u _ => by simp) measurableSet_Ioi
      exact (h0.const_mul _).add (h1.const_mul _)
    refine hb.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hy), abs_of_pos (Real.exp_pos _)]
    have h2u : |2 - u| ≤ 2 + u := by rw [abs_le]; constructor <;> linarith
    have hs : |Real.sin (u / y)| ≤ 1 := Real.abs_sin_le_one _
    have h1 : y ^ 2 * |2 - u| * Real.exp (-u) * |Real.sin (u / y)| ≤ y ^ 2 * (2 + u) * Real.exp (-u) * 1 := by
      gcongr
    linarith
  have htop : Tendsto G atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun u : ℝ => y ^ 2 * ((2 * ‖w‖ + ‖w ^ 2‖) * Real.exp (-u) + ‖w‖ * (u * Real.exp (-u)))) ?_ ?_
    · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u (hu : 0 < u)
      dsimp only [G]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (sq_pos_of_pos hy)]
      have hnorm : |(GC u).im| ≤ ‖GC u‖ := Complex.abs_im_le_norm _
      have hexp_n : ‖Complex.exp (z * (u : ℂ))‖ = Real.exp (-u) := by
        rw [Complex.norm_exp]; simp [z, Complex.mul_re]
      have hGC_n : ‖GC u‖ ≤ (2 * ‖w‖ + ‖w ^ 2‖ + ‖w‖ * u) * Real.exp (-u) := by
        dsimp only [GC]; rw [norm_mul, hexp_n]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        calc ‖(2 - (u : ℂ)) * w + w ^ 2‖
            ≤ ‖(2 - (u : ℂ)) * w‖ + ‖w ^ 2‖ := norm_add_le _ _
          _ = ‖((2 - u : ℝ) : ℂ)‖ * ‖w‖ + ‖w ^ 2‖ := by rw [norm_mul]; push_cast; rfl
          _ = |2 - u| * ‖w‖ + ‖w ^ 2‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
          _ ≤ (2 + u) * ‖w‖ + ‖w ^ 2‖ := by
              have : |2 - u| ≤ 2 + u := by rw [abs_le]; constructor <;> linarith
              gcongr
          _ = 2 * ‖w‖ + ‖w ^ 2‖ + ‖w‖ * u := by ring
      have hmul := mul_le_mul_of_nonneg_left (hnorm.trans hGC_n) (sq_nonneg y)
      linarith
    · have h0 := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (2 * ‖w‖ + ‖w ^ 2‖)
      have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul ‖w‖
      simpa using (h0.add h1).const_mul (y ^ 2)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htop
  have hG0 : G 0 = -(2 * y ^ 3 / (1 + y ^ 2) ^ 2) := by
    have hden : (1 : ℝ) + y ^ 2 ≠ 0 := by positivity
    have hw_eq : w = (-(y ^ 2 / (1 + y ^ 2)) : ℝ) + (-(y / (1 + y ^ 2)) : ℝ) * Complex.I := by
      dsimp only [w]
      set a : ℝ := -(y ^ 2 / (1 + y ^ 2))
      set b : ℝ := -(y / (1 + y ^ 2))
      apply inv_eq_of_mul_eq_one_left
      apply Complex.ext
      · simp only [z, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
          Complex.neg_re, Complex.neg_im, Complex.div_ofReal_re, Complex.div_ofReal_im]
        dsimp only [a, b]; field_simp [hy.ne', hden]; ring
      · simp only [z, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
          Complex.neg_re, Complex.neg_im, Complex.div_ofReal_re, Complex.div_ofReal_im]
        dsimp only [a, b]; field_simp [hy.ne', hden]; ring
    dsimp only [G, GC]
    simp only [Complex.ofReal_zero, sub_zero, mul_zero, Complex.exp_zero, mul_one]
    rw [hw_eq]
    simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, pow_two, Complex.re_ofNat, Complex.im_ofNat]
    field_simp [hy.ne', hden]; ring
  rw [hG0] at h; linarith

lemma integral_u_exp_Icc (a b : ℝ) :
    (∫ u in a..b, u * Real.exp (-u)) = (a + 1) * Real.exp (-a) - (b + 1) * Real.exp (-b) := by
  have hd : ∀ u ∈ uIcc a b,
      HasDerivAt (fun x : ℝ => -(x + 1) * Real.exp (-x)) (u * Real.exp (-u)) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => -(x + 1)) (-1) u := ((hasDerivAt_id u).add_const 1).neg
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-u) * (-1)) u := by
      simpa using (hasDerivAt_id u).neg.exp
    exact (h1.mul h2).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun x : ℝ => x * Real.exp (-x)).intervalIntegrable a b)]
  ring

lemma integral_u_2subu_exp_Icc (a b : ℝ) :
    (∫ u in a..b, (2 - u) * u * Real.exp (-u)) = b ^ 2 * Real.exp (-b) - a ^ 2 * Real.exp (-a) := by
  have hd : ∀ u ∈ uIcc a b,
      HasDerivAt (fun x : ℝ => x ^ 2 * Real.exp (-x)) ((2 - u) * u * Real.exp (-u)) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-u) * (-1)) u := by
      simpa using (hasDerivAt_id u).neg.exp
    exact (h1.mul h2).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun x : ℝ => (2 - x) * x * Real.exp (-x)).intervalIntegrable a b)]

lemma P1ExpFast_mem (a : ℤ) :
    (P1ExpFast a).mem (((a : ℝ) / SR + 1) * Real.exp (-((a : ℝ) / SR))) := by
  dsimp only [P1ExpFast]
  have hneg : ((-a : ℤ) : ℝ) / SR = -((a : ℝ) / SR) := by push_cast; rw [neg_div]
  rw [← hneg]
  exact Iv.mem_mul (Iv.mem_add (Iv.mem_pt a) Iv.mem_one) (expPtFast_mem (-a))

lemma Q2ExpFast_mem (a : ℤ) :
    (Q2ExpFast a).mem (((a : ℝ) / SR) ^ 2 * Real.exp (-((a : ℝ) / SR))) := by
  dsimp only [Q2ExpFast]
  have hneg : ((-a : ℤ) : ℝ) / SR = -((a : ℝ) / SR) := by push_cast; rw [neg_div]
  rw [← hneg]
  exact Iv.mem_mul (Iv.mem_sq (Iv.mem_pt a)) (expPtFast_mem (-a))

lemma integral_exp_neg_mul_Ioi_from {c a : ℝ} (hc : 0 < c) :
    (∫ u in Ioi a, Real.exp (-c * u)) = Real.exp (-c * a) / c := by
  have hderiv : ∀ u ∈ Ioi a, HasDerivAt (fun x => -Real.exp (-c * x) / c) (Real.exp (-c * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => -c * x) (-c) u := by simpa using (hasDerivAt_id u).const_mul (-c)
    exact ((h1.exp.neg).div_const c).congr_deriv (by field_simp [hc.ne'])
  have hcont : ContinuousWithinAt (fun x : ℝ => -Real.exp (-c * x) / c) (Ici a) a :=
    (by fun_prop : Continuous fun x : ℝ => -Real.exp (-c * x) / c).continuousWithinAt
  have hint : IntegrableOn (fun u : ℝ => Real.exp (-c * u)) (Ioi a) :=
    integrableOn_exp_mul_Ioi (by linarith) a
  have htop : Tendsto (fun x : ℝ => -Real.exp (-c * x) / c) atTop (𝓝 0) := by
    have h1 := Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -c < 0) tendsto_id)
    simpa using (h1.neg).div_const c
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htop
  rw [neg_div] at h; linarith

lemma integral_u_exp_neg_mul_Ioi_from {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) :
    (∫ u in Ioi a, u * Real.exp (-c * u)) = (a / c + 1 / c ^ 2) * Real.exp (-c * a) := by
  have hderiv : ∀ u ∈ Ioi a,
      HasDerivAt (fun x => -(x / c + 1 / c ^ 2) * Real.exp (-c * x)) (u * Real.exp (-c * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => -(x / c + 1 / c ^ 2)) (-(1 / c)) u :=
      (((hasDerivAt_id u).div_const c).add_const _).neg.congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-c * x)) (Real.exp (-c * u) * (-c)) u := by
      simpa using ((hasDerivAt_id u).const_mul (-c)).exp
    exact (h1.mul h2).congr_deriv (by field_simp [hc.ne']; ring)
  have hcont : ContinuousWithinAt (fun x : ℝ => -(x / c + 1 / c ^ 2) * Real.exp (-c * x)) (Ici a) a :=
    (by fun_prop : Continuous fun x : ℝ => -(x / c + 1 / c ^ 2) * Real.exp (-c * x)).continuousWithinAt
  have hint : IntegrableOn (fun u : ℝ => u * Real.exp (-c * u)) (Ioi a) :=
    ((integrableOn_pow_exp_neg_mul 1 hc).congr_fun (fun u _ => by simp) measurableSet_Ioi).mono_set (Ioi_subset_Ioi ha)
  have htop : Tendsto (fun x : ℝ => -(x / c + 1 / c ^ 2) * Real.exp (-c * x)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x * Real.exp (-c * x)) atTop (𝓝 0) := by
      have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop hc)
      have h' := h.div_const c
      rw [zero_div] at h'
      refine h'.congr fun x => ?_
      simp only [Function.comp_apply, pow_one, id]; field_simp [hc.ne']
    have h0 : Tendsto (fun x : ℝ => Real.exp (-c * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -c < 0) tendsto_id)
    have hcomb := ((h1.div_const c).add (h0.const_mul (1 / c ^ 2))).neg
    simp only [zero_div, mul_zero, add_zero, neg_zero] at hcomb
    exact hcomb.congr fun x => by ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htop
  linarith

lemma dWR_continuousOn {β y : ℝ} (hy : 0 < y) :
    ContinuousOn (fun u : ℝ => dWR β (u / y)) (Ioi 0) := by
  intro u (hu : 0 < u)
  have hpos : 0 < u / y := div_pos hu hy
  have hne : u / y ≠ 0 := hpos.ne'
  have h1 : ContinuousAt (fun x : ℝ => Vfun β (x / y) - Real.sin (x / y)) u := by
    unfold Vfun
    have hdiv : ContinuousAt (fun x : ℝ => x / y) u := continuousAt_id.div_const y
    have hinv : ContinuousAt (fun x : ℝ => 1 / (x / y)) u := continuousAt_const.div hdiv hne
    have hlog : ContinuousAt (fun x : ℝ => (2 * β / Real.pi) * (x / y) * Real.log (1 / (x / y))) u :=
      (continuousAt_const.mul hdiv).mul (hinv.log (one_div_ne_zero hne))
    have hc1 := ((Real.continuous_sin.continuousAt.comp hdiv).mul
      (Real.continuous_cos.continuousAt.comp ((continuousAt_const (y := β)).mul hdiv))).mul
      (Real.continuous_cosh.continuousAt.comp hlog)
    have hc2 := ((Real.continuous_cos.continuousAt.comp hdiv).mul
      (Real.continuous_sin.continuousAt.comp ((continuousAt_const (y := β)).mul hdiv))).mul
      (Real.continuous_sinh.continuousAt.comp hlog)
    exact (hc1.add hc2).sub (Real.continuous_sin.continuousAt.comp hdiv)
  by_cases hβ0 : β = 0
  · subst hβ0
    have hev : (fun x : ℝ => dWR 0 (x / y)) =ᶠ[𝓝 u]
        (fun x : ℝ => (Real.sin (x / y) / (x / y)) * ((2 / Real.pi) * ((x / y) * Real.log (1 / (x / y)))) ^ 2 * (1 / 2) -
          (x / y) * Real.sin (x / y) * (1 / 2) * 1 +
          Real.cos (x / y) * ((2 / Real.pi) * ((x / y) * Real.log (1 / (x / y)))) * 1 * 1) := by
      filter_upwards [Ioi_mem_nhds hu] with x (hx : 0 < x)
      have hxne : x / y ≠ 0 := (div_pos hx hy).ne'
      simp [dWR, rlogInvR, sincR, cosqR, sinhcR, coshqR, hxne]
    have hdiv : ContinuousAt (fun x : ℝ => x / y) u := continuousAt_id.div_const y
    have hinv : ContinuousAt (fun x : ℝ => 1 / (x / y)) u := continuousAt_const.div hdiv hne
    have ha' : ContinuousAt (fun x : ℝ => (2 / Real.pi) * ((x / y) * Real.log (1 / (x / y)))) u :=
      continuousAt_const.mul (hdiv.mul (hinv.log (one_div_ne_zero hne)))
    exact ((((Real.continuous_sin.continuousAt.comp hdiv).div hdiv hne).mul (ha'.pow 2)).mul continuousAt_const |>.sub
      (((hdiv.mul (Real.continuous_sin.continuousAt.comp hdiv)).mul continuousAt_const).mul continuousAt_const) |>.add
      (((Real.continuous_cos.continuousAt.comp hdiv).mul ha').mul continuousAt_const |>.mul continuousAt_const)).congr hev.symm |>.continuousWithinAt
  · have hev : (fun x : ℝ => dWR β (x / y)) =ᶠ[𝓝 u]
        (fun x : ℝ => (Vfun β (x / y) - Real.sin (x / y)) / (β ^ 2 * (x / y))) := by
      filter_upwards [Ioi_mem_nhds hu] with x (hx : 0 < x)
      have hxp := div_pos hx hy
      have hden : β ^ 2 * (x / y) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hβ0) hxp.ne'
      rw [Vfun_sub_sin_eq hxp, mul_div_cancel_left₀ _ hden]
    exact (h1.div ((continuousAt_const).mul (continuousAt_id.div_const y))
      (mul_ne_zero (pow_ne_zero 2 hβ0) hne)).congr hev.symm |>.continuousWithinAt

def uGridValid : List ℤ → Bool
  | a :: b :: rest => decide (0 ≤ a ∧ a < b ∧ (b ≤ 2 * S ∨ 2 * S ≤ a)) && uGridValid (b :: rest)
  | _ => true

lemma uPts38_valid : uGridValid uPts38 = true ∧ uPts38.head? = some 0 ∧ uPts38.getLast? = some (18 * S) := by decide +kernel

lemma dWR_mem {rIv bIv : Iv} {r β : ℝ} (hr : rIv.mem r) (hb : bIv.mem β) (hr_nn : 0 ≤ rIv.lo) :
    let brIv := Iv.mul bIv rIv
    let aIv := Iv.mul twoOverPiIv (rlogInvFast rIv)
    let bbIv := Iv.mul bIv aIv
    let sc := sincosIvFast rIv
    let sincR_iv := sincIvFast rIv
    let sincBR := sincIvFast brIv
    let cosqBR := cosqIvFast brIv
    let (coshB, sinhcB, coshqB) := hypTripleFast bbIv
    let t1 := Iv.mul (Iv.mul sincR_iv (Iv.sq aIv)) coshqB
    let t2 := Iv.mul (Iv.mul (Iv.mul rIv sc.1) cosqBR) coshB
    let t3 := Iv.mul (Iv.mul (Iv.mul sc.2 aIv) sincBR) sinhcB
    (Iv.add (Iv.sub t1 t2) t3).mem (dWR β r) := by
  dsimp only [dWR]
  have hbr := Iv.mem_mul hb hr
  have ha := Iv.mem_mul twoOverPiIv_mem (rlogInvFast_mem hr hr_nn)
  have hbb := Iv.mem_mul hb ha
  have hsc := sincosIvFast_mem hr
  have hsincR := sincIvFast_mem hr
  have hsincBR := sincIvFast_mem hbr
  have hcosqBR := cosqIvFast_mem hbr
  have hhyp := hypTripleFast_mem hbb
  have ht1 := Iv.mem_mul (Iv.mem_mul hsincR (Iv.mem_sq ha)) hhyp.2.2
  have ht2 := Iv.mem_mul (Iv.mem_mul (Iv.mem_mul hr hsc.1) hcosqBR) hhyp.1
  have ht3 := Iv.mem_mul (Iv.mem_mul (Iv.mem_mul hsc.2 ha) hsincBR) hhyp.2.1
  exact Iv.mem_add (Iv.mem_sub ht1 ht2) ht3

lemma integrableOn_dWR_Icc {β y a b : ℝ} (hy : 0 < y) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntegrableOn (fun u : ℝ => u * Real.exp (-u) * dWR β (u / y)) (Ioc a b) ∧
    IntegrableOn (fun u : ℝ => (2 - u) * u * Real.exp (-u) * dWR β (u / y)) (Ioc a b) := by
  have hb0 : 0 ≤ b := ha.trans hab
  have hshc_ge1 : ∀ x : ℝ, 1 ≤ sinhcR x := fun x => by
    rw [← sinhcR_abs]; exact (by simp [sinhcR] : (1 : ℝ) ≤ sinhcR 0).trans (sinhcR_mono le_rfl (abs_nonneg x))
  have hchq_gehalf : ∀ x : ℝ, 1 / 2 ≤ coshqR x := fun x => by
    rw [coshqR_eq_half_sinhc_sq]; have h := hshc_ge1 (x / 2); nlinarith
  have hbd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Ioc a b, |dWR β (u / y)| ≤ M := by
    set R : ℝ := b / y + 1
    set Amax : ℝ := (2 / Real.pi) * (Real.exp (-1) + R * (R + 1))
    set Bmax : ℝ := |β| * Amax
    have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
    have hA_nn : 0 ≤ Amax := by dsimp only [Amax]; positivity
    have hB_nn : 0 ≤ Bmax := by dsimp only [Bmax]; positivity
    refine ⟨Amax ^ 2 * coshqR Bmax + R * (1 / 2) * Real.cosh Bmax + Amax * sinhcR Bmax,
      by have := hchq_gehalf Bmax; have := hshc_ge1 Bmax; have := Real.cosh_pos Bmax; positivity, ?_⟩
    intro u hu
    have hu_pos : 0 < u := lt_of_le_of_lt ha hu.1
    have hr_pos : 0 < u / y := div_pos hu_pos hy
    have hr_le : u / y ≤ R := by dsimp only [R]; have := div_le_div_of_nonneg_right hu.2 hy.le; linarith
    have hrlog_bd : |rlogInvR (u / y)| ≤ Real.exp (-1) + R * (R + 1) := by
      dsimp only [rlogInvR]; rw [if_neg hr_pos.ne', one_div, Real.log_inv, abs_mul, abs_neg, abs_of_pos hr_pos]
      rcases le_or_gt (u / y) 1 with h1 | h1
      · rw [abs_of_nonpos (Real.log_nonpos hr_pos.le h1)]
        have := x_mul_neg_log_le_inv_exp hr_pos
        have : 0 ≤ R * (R + 1) := by positivity
        linarith
      · rw [abs_of_nonneg (Real.log_nonneg h1.le)]
        have hlg : Real.log (u / y) ≤ u / y := by linarith [Real.log_le_sub_one_of_pos hr_pos]
        have h1' : (u / y) * Real.log (u / y) ≤ R * (R + 1) := by nlinarith [Real.exp_pos (-1)]
        linarith [Real.exp_pos (-1)]
    set a_val : ℝ := (2 / Real.pi) * rlogInvR (u / y)
    set b_val : ℝ := β * a_val
    have ha_le : |a_val| ≤ Amax := by
      dsimp only [a_val, Amax]; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi)]
      exact mul_le_mul_of_nonneg_left hrlog_bd (by positivity)
    have hb_le : |b_val| ≤ Bmax := by
      dsimp only [b_val, Bmax]; rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ha_le (abs_nonneg β)
    have ha2_le : a_val ^ 2 ≤ Amax ^ 2 := by nlinarith [sq_abs a_val, abs_nonneg a_val]
    have hchq_le : coshqR b_val ≤ coshqR Bmax := by rw [← coshqR_abs]; exact coshqR_mono (abs_nonneg _) hb_le
    have hshc_le : sinhcR b_val ≤ sinhcR Bmax := by rw [← sinhcR_abs]; exact sinhcR_mono (abs_nonneg _) hb_le
    have hch_le : Real.cosh b_val ≤ Real.cosh Bmax := by
      rw [← Real.cosh_abs b_val]
      have hmono : MonotoneOn Real.cosh (Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0) Real.continuous_cosh.continuousOn
          (fun x _ => (Real.hasDerivAt_cosh x).differentiableAt.differentiableWithinAt)
          (fun x hx => by rw [(Real.hasDerivAt_cosh x).deriv]; exact Real.sinh_nonneg_iff.mpr (interior_subset hx))
      exact hmono (Set.mem_Ici.mpr (abs_nonneg _)) (Set.mem_Ici.mpr hB_nn) hb_le
    dsimp only [dWR]
    have h1 : |sincR (u / y) * a_val ^ 2 * coshqR b_val| ≤ Amax ^ 2 * coshqR Bmax := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg a_val), abs_of_pos (show 0 < coshqR b_val by linarith [hchq_gehalf b_val])]
      have hs1 := abs_sincR_le_one (u / y)
      calc |sincR (u / y)| * a_val ^ 2 * coshqR b_val ≤ 1 * Amax ^ 2 * coshqR Bmax := by
            have := mul_le_mul hs1 ha2_le (sq_nonneg _) (by norm_num)
            exact mul_le_mul this hchq_le (by linarith [hchq_gehalf b_val]) (by positivity)
        _ = Amax ^ 2 * coshqR Bmax := by ring
    have h2 : |(u / y) * Real.sin (u / y) * cosqR (β * (u / y)) * Real.cosh b_val| ≤ R * (1 / 2) * Real.cosh Bmax := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hr_pos, abs_of_nonneg (cosqR_bounds _).1, abs_of_pos (Real.cosh_pos _)]
      have hcq := (cosqR_bounds (β * (u / y))).2
      have hsin := Real.abs_sin_le_one (u / y)
      calc (u / y) * |Real.sin (u / y)| * cosqR (β * (u / y)) * Real.cosh b_val
          ≤ R * 1 * (1 / 2) * Real.cosh Bmax := by
            have p1 : (u / y) * |Real.sin (u / y)| ≤ R * 1 := mul_le_mul hr_le hsin (abs_nonneg _) hR_nn
            have p2 : (u / y) * |Real.sin (u / y)| * cosqR (β * (u / y)) ≤ R * 1 * (1 / 2) :=
              mul_le_mul p1 hcq (cosqR_bounds _).1 (by positivity)
            exact mul_le_mul p2 hch_le (Real.cosh_pos _).le (by positivity)
        _ = R * (1 / 2) * Real.cosh Bmax := by ring
    have h3 : |Real.cos (u / y) * a_val * sincR (β * (u / y)) * sinhcR b_val| ≤ Amax * sinhcR Bmax := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (show 0 < sinhcR b_val by linarith [hshc_ge1 b_val])]
      have p1 : |Real.cos (u / y)| * |a_val| ≤ 1 * Amax := mul_le_mul (Real.abs_cos_le_one _) ha_le (abs_nonneg _) (by norm_num)
      have p2 : |Real.cos (u / y)| * |a_val| * |sincR (β * (u / y))| ≤ 1 * Amax * 1 :=
        mul_le_mul p1 (abs_sincR_le_one _) (abs_nonneg _) (by positivity)
      calc |Real.cos (u / y)| * |a_val| * |sincR (β * (u / y))| * sinhcR b_val
          ≤ 1 * Amax * 1 * sinhcR Bmax := mul_le_mul p2 hshc_le (by linarith [hshc_ge1 b_val]) (by positivity)
        _ = Amax * sinhcR Bmax := by ring
    have htri1 := abs_add_le (sincR (u / y) * a_val ^ 2 * coshqR b_val - (u / y) * Real.sin (u / y) * cosqR (β * (u / y)) * Real.cosh b_val)
      (Real.cos (u / y) * a_val * sincR (β * (u / y)) * sinhcR b_val)
    have htri2 := abs_sub (sincR (u / y) * a_val ^ 2 * coshqR b_val) ((u / y) * Real.sin (u / y) * cosqR (β * (u / y)) * Real.cosh b_val)
    linarith
  obtain ⟨M, hM, hMbd⟩ := hbd
  have hmeas_dW : AEStronglyMeasurable (fun u : ℝ => dWR β (u / y)) (volume.restrict (Ioc a b)) :=
    ((dWR_continuousOn hy).mono fun u hu => lt_of_le_of_lt ha hu.1).aestronglyMeasurable measurableSet_Ioc
  constructor
  · have hdom : IntegrableOn (fun _ : ℝ => b * M) (Ioc a b) :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    refine hdom.mono' (((by fun_prop : Continuous fun u : ℝ => u * Real.exp (-u)).aestronglyMeasurable).mul hmeas_dW) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu_pos : 0 < u := lt_of_le_of_lt ha hu.1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hu_pos, abs_of_pos (Real.exp_pos _)]
    have he1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc u * Real.exp (-u) * |dWR β (u / y)| ≤ u * 1 * M := by gcongr; exact hMbd u hu
      _ ≤ b * M := by nlinarith [hu.2]
  · have hdom : IntegrableOn (fun _ : ℝ => (2 + b) * b * M) (Ioc a b) :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    refine hdom.mono' (((by fun_prop : Continuous fun u : ℝ => (2 - u) * u * Real.exp (-u)).aestronglyMeasurable).mul hmeas_dW) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu_pos : 0 < u := lt_of_le_of_lt ha hu.1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hu_pos, abs_of_pos (Real.exp_pos _)]
    have he1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2u : |2 - u| ≤ 2 + b := by rw [abs_le]; constructor <;> linarith [hu.2]
    have h1 : |2 - u| * u * Real.exp (-u) ≤ (2 + b) * b * 1 := by
      have p1 : |2 - u| * u ≤ (2 + b) * b := mul_le_mul h2u hu.2 hu_pos.le (by linarith)
      exact mul_le_mul p1 he1 (Real.exp_pos _).le (by nlinarith)
    calc |2 - u| * u * Real.exp (-u) * |dWR β (u / y)|
        ≤ ((2 + b) * b * 1) * M := mul_le_mul h1 (hMbd u hu) (abs_nonneg _) (by nlinarith)
      _ = (2 + b) * b * M := by ring

lemma sumRegIILoop_mem {yIv bIv : Iv} {y β : ℝ} (hy : yIv.mem y) (hb : bIv.mem β) (hy_pos : 0 < yIv.lo)
    (needH needP : Bool) :
    ∀ (pts : List ℤ) (a0 : ℤ) (accH accP : Iv) (baseH baseP : ℝ),
      pts.head? = some a0 → uGridValid pts = true →
      (needH = true → accH.mem baseH) → (needP = true → accP.mem baseP) →
      ∀ bEnd : ℤ, pts.getLast? = some bEnd →
        let res := sumRegIILoop (Iv.invPos yIv) bIv needH needP (mkUPanels pts) accH accP
        (needH = true → res.1.mem (baseH + ∫ u in ((a0 : ℝ) / SR)..((bEnd : ℝ) / SR), u * Real.exp (-u) * dWR β (u / y))) ∧
        (needP = true → res.2.mem (baseP + ∫ u in ((a0 : ℝ) / SR)..((bEnd : ℝ) / SR), (2 - u) * u * Real.exp (-u) * dWR β (u / y))) := by
  intro pts
  induction pts with
  | nil => intro _ _ _ _ _ hhead; simp at hhead
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro a0 accH accP baseH baseP hhead _ hH hP bEnd hlast
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst a0 bEnd
      simp only [mkUPanels, sumRegIILoop, intervalIntegral.integral_same, add_zero]
      exact ⟨hH, hP⟩
    | cons b tail =>
      intro a0 accH accP baseH baseP hhead hval hH hP bEnd hlast
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst a0
      simp only [uGridValid, Bool.and_eq_true, decide_eq_true_eq] at hval
      obtain ⟨⟨ha_nn, hab, hsplit2⟩, hval_rest⟩ := hval
      have hyR : 0 < y := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hy_pos) SR_pos) hy.1
      set aR : ℝ := (a : ℝ) / SR
      set bR : ℝ := (b : ℝ) / SR
      have haR_nn : 0 ≤ aR := div_nonneg (int_cast_nn ha_nn) SR_pos.le
      have habR : aR ≤ bR := div_le_div_of_nonneg_right (Int.cast_le.mpr hab.le) SR_pos.le
      have hr_iv_mem : ∀ u ∈ Icc aR bR, (Iv.mul ⟨a, b⟩ (Iv.invPos yIv)).mem (u / y) := fun u hu => by
        rw [div_eq_mul_inv]; exact Iv.mem_mul (A := ⟨a, b⟩) ⟨hu.1, hu.2⟩ (Iv.mem_invPos hy hy_pos)
      have hr_lo_nn : 0 ≤ (Iv.mul ⟨a, b⟩ (Iv.invPos yIv)).lo := by
        have hinv_nn : 0 ≤ (Iv.invPos yIv).lo := by
          have hyhi : 0 < yIv.hi := lt_of_lt_of_le hy_pos (Iv.lo_le_hi_of_mem hy)
          dsimp only [Iv.invPos, fdiv]; exact Int.ediv_nonneg (by positivity) hyhi.le
        have hinv_hi : 0 ≤ (Iv.invPos yIv).hi := by
          have hmem := Iv.mem_invPos hy hy_pos
          exact le_trans hinv_nn (Iv.lo_le_hi_of_mem hmem)
        have hb_nn : 0 ≤ b := le_trans ha_nn hab.le
        dsimp only [Iv.mul, fdiv]
        apply Int.ediv_nonneg _ (by norm_num [S])
        exact le_min (le_min (mul_nonneg ha_nn hinv_nn) (mul_nonneg ha_nn hinv_hi))
          (le_min (mul_nonneg hb_nn hinv_nn) (mul_nonneg hb_nn hinv_hi))
      set dW_iv := (let rIv := Iv.mul ⟨a, b⟩ (Iv.invPos yIv)
        let brIv := Iv.mul bIv rIv
        let aIv := Iv.mul twoOverPiIv (rlogInvFast rIv)
        let bbIv := Iv.mul bIv aIv
        let sc := sincosIvFast rIv
        let sincR_iv := sincIvFast rIv
        let sincBR := sincIvFast brIv
        let cosqBR := cosqIvFast brIv
        let (coshB, sinhcB, coshqB) := hypTripleFast bbIv
        let t1 := Iv.mul (Iv.mul sincR_iv (Iv.sq aIv)) coshqB
        let t2 := Iv.mul (Iv.mul (Iv.mul rIv sc.1) cosqBR) coshB
        let t3 := Iv.mul (Iv.mul (Iv.mul sc.2 aIv) sincBR) sinhcB
        Iv.add (Iv.sub t1 t2) t3)
      have hdW_mem : ∀ u ∈ Icc aR bR, dW_iv.mem (dWR β (u / y)) := fun u hu =>
        dWR_mem (hr_iv_mem u hu) hb hr_lo_nn
      have hdW_valid : dW_iv.lo ≤ dW_iv.hi := Iv.lo_le_hi_of_mem (hdW_mem aR ⟨le_rfl, habR⟩)
      have hint_panel := integrableOn_dWR_Icc (β := β) hyR haR_nn habR
      have hint_H : IntervalIntegrable (fun u : ℝ => u * Real.exp (-u) * dWR β (u / y)) volume aR bR :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le habR).mpr hint_panel.1
      have hint_P : IntervalIntegrable (fun u : ℝ => (2 - u) * u * Real.exp (-u) * dWR β (u / y)) volume aR bR :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le habR).mpr hint_panel.2
      have hwh_mem : (Iv.sub (P1ExpFast a) (P1ExpFast b)).mem (∫ u in aR..bR, u * Real.exp (-u)) := by
        rw [integral_u_exp_Icc]; exact Iv.mem_sub (P1ExpFast_mem a) (P1ExpFast_mem b)
      have hwp_mem : (Iv.sub (Q2ExpFast b) (Q2ExpFast a)).mem (∫ u in aR..bR, (2 - u) * u * Real.exp (-u)) := by
        rw [integral_u_2subu_exp_Icc]; exact Iv.mem_sub (Q2ExpFast_mem b) (Q2ExpFast_mem a)
      have hpanelH : (Iv.mul (Iv.sub (P1ExpFast a) (P1ExpFast b)) dW_iv).mem
          (∫ u in aR..bR, u * Real.exp (-u) * dWR β (u / y)) := by
        have hcont_w : ContinuousOn (fun u : ℝ => u * Real.exp (-u)) (uIcc aR bR) := by fun_prop
        have hlo : (∫ u in aR..bR, u * Real.exp (-u)) * ((dW_iv.lo : ℝ) / SR) ≤
            ∫ u in aR..bR, u * Real.exp (-u) * dWR β (u / y) := by
          have h := intervalIntegral.integral_mono_on habR
            ((hcont_w.intervalIntegrable (μ := volume)).mul_const ((dW_iv.lo : ℝ) / SR)) hint_H fun u hu =>
              mul_le_mul_of_nonneg_left (hdW_mem u hu).1 (mul_nonneg (haR_nn.trans hu.1) (Real.exp_pos _).le)
          simpa [intervalIntegral.integral_mul_const] using h
        have hhi : (∫ u in aR..bR, u * Real.exp (-u) * dWR β (u / y)) ≤
            (∫ u in aR..bR, u * Real.exp (-u)) * ((dW_iv.hi : ℝ) / SR) := by
          have h := intervalIntegral.integral_mono_on habR hint_H
            ((hcont_w.intervalIntegrable (μ := volume)).mul_const ((dW_iv.hi : ℝ) / SR)) fun u hu =>
              mul_le_mul_of_nonneg_left (hdW_mem u hu).2 (mul_nonneg (haR_nn.trans hu.1) (Real.exp_pos _).le)
          simpa [intervalIntegral.integral_mul_const] using h
        exact Iv.mem_of_bounds_mul hwh_mem hdW_valid hlo hhi
      have hpanelP : (Iv.mul (Iv.sub (Q2ExpFast b) (Q2ExpFast a)) dW_iv).mem
          (∫ u in aR..bR, (2 - u) * u * Real.exp (-u) * dWR β (u / y)) := by
        have hcont_w : ContinuousOn (fun u : ℝ => (2 - u) * u * Real.exp (-u)) (uIcc aR bR) := by fun_prop
        rcases hsplit2 with hb2 | ha2
        · have hbR2 : bR ≤ 2 := by dsimp only [bR]; rw [div_le_iff₀ SR_pos]; norm_num [SR, S] at hb2 ⊢; exact_mod_cast hb2
          have hlo : (∫ u in aR..bR, (2 - u) * u * Real.exp (-u)) * ((dW_iv.lo : ℝ) / SR) ≤
              ∫ u in aR..bR, (2 - u) * u * Real.exp (-u) * dWR β (u / y) := by
            have h := intervalIntegral.integral_mono_on habR
              ((hcont_w.intervalIntegrable (μ := volume)).mul_const ((dW_iv.lo : ℝ) / SR)) hint_P fun u hu =>
                mul_le_mul_of_nonneg_left (hdW_mem u hu).1
                  (mul_nonneg (mul_nonneg (by linarith [hu.2]) (haR_nn.trans hu.1)) (Real.exp_pos _).le)
            simpa [intervalIntegral.integral_mul_const] using h
          have hhi : (∫ u in aR..bR, (2 - u) * u * Real.exp (-u) * dWR β (u / y)) ≤
              (∫ u in aR..bR, (2 - u) * u * Real.exp (-u)) * ((dW_iv.hi : ℝ) / SR) := by
            have h := intervalIntegral.integral_mono_on habR hint_P
              ((hcont_w.intervalIntegrable (μ := volume)).mul_const ((dW_iv.hi : ℝ) / SR)) fun u hu =>
                mul_le_mul_of_nonneg_left (hdW_mem u hu).2
                  (mul_nonneg (mul_nonneg (by linarith [hu.2]) (haR_nn.trans hu.1)) (Real.exp_pos _).le)
            simpa [intervalIntegral.integral_mul_const] using h
          exact Iv.mem_of_bounds_mul hwp_mem hdW_valid hlo hhi
        · have haR2 : 2 ≤ aR := by dsimp only [aR]; rw [le_div_iff₀ SR_pos]; norm_num [SR, S] at ha2 ⊢; exact_mod_cast ha2
          have hwp_neg : (Iv.neg (Iv.sub (Q2ExpFast b) (Q2ExpFast a))).mem (-(∫ u in aR..bR, (2 - u) * u * Real.exp (-u))) :=
            Iv.mem_neg hwp_mem
          have hdW_neg_valid : (Iv.neg dW_iv).lo ≤ (Iv.neg dW_iv).hi := by dsimp only [Iv.neg]; omega
          have hlo : (-(∫ u in aR..bR, (2 - u) * u * Real.exp (-u))) * (((Iv.neg dW_iv).lo : ℝ) / SR) ≤
              ∫ u in aR..bR, (2 - u) * u * Real.exp (-u) * dWR β (u / y) := by
            have h := intervalIntegral.integral_mono_on habR
              ((hcont_w.intervalIntegrable (μ := volume)).mul_const ((dW_iv.hi : ℝ) / SR)) hint_P fun u hu =>
                mul_le_mul_of_nonpos_left (hdW_mem u hu).2
                  (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith [hu.1]) (haR_nn.trans hu.1)) (Real.exp_pos _).le)
            simp only [intervalIntegral.integral_mul_const] at h
            dsimp only [Iv.neg]; push_cast; rw [neg_div]; linarith
          have hhi : (∫ u in aR..bR, (2 - u) * u * Real.exp (-u) * dWR β (u / y)) ≤
              (-(∫ u in aR..bR, (2 - u) * u * Real.exp (-u))) * (((Iv.neg dW_iv).hi : ℝ) / SR) := by
            have h := intervalIntegral.integral_mono_on habR hint_P
              ((hcont_w.intervalIntegrable (μ := volume)).mul_const ((dW_iv.lo : ℝ) / SR)) fun u hu =>
                mul_le_mul_of_nonpos_left (hdW_mem u hu).1
                  (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith [hu.1]) (haR_nn.trans hu.1)) (Real.exp_pos _).le)
            simp only [intervalIntegral.integral_mul_const] at h
            dsimp only [Iv.neg]; push_cast; rw [neg_div]; linarith
          have hmul_neg := Iv.mem_of_bounds_mul hwp_neg hdW_neg_valid hlo hhi
          have hmul_eq : Iv.mul (Iv.neg (Iv.sub (Q2ExpFast b) (Q2ExpFast a))) (Iv.neg dW_iv) =
              Iv.mul (Iv.sub (Q2ExpFast b) (Q2ExpFast a)) dW_iv := by
            dsimp only [Iv.mul, Iv.neg]
            congr 1 <;> [congr 1; congr 1] <;> ring_nf <;> omega
          rwa [hmul_eq] at hmul_neg
      dsimp only [mkUPanels, sumRegIILoop]
      set accH' := if needH = true then Iv.add accH (Iv.mul (Iv.sub (P1ExpFast a) (P1ExpFast b)) dW_iv) else accH
      set accP' := if needP = true then Iv.add accP (Iv.mul (Iv.sub (Q2ExpFast b) (Q2ExpFast a)) dW_iv) else accP
      have hH' : needH = true → accH'.mem (baseH + ∫ u in aR..bR, u * Real.exp (-u) * dWR β (u / y)) := by
        intro h; dsimp only [accH']; rw [if_pos h]; exact Iv.mem_add (hH h) hpanelH
      have hP' : needP = true → accP'.mem (baseP + ∫ u in aR..bR, (2 - u) * u * Real.exp (-u) * dWR β (u / y)) := by
        intro h; dsimp only [accP']; rw [if_pos h]; exact Iv.mem_add (hP h) hpanelP
      have hlast' : (b :: tail).getLast? = some bEnd := by
        simpa [List.getLast?_cons_cons] using hlast
      have hrec := ih b accH' accP'
        (baseH + ∫ u in aR..bR, u * Real.exp (-u) * dWR β (u / y))
        (baseP + ∫ u in aR..bR, (2 - u) * u * Real.exp (-u) * dWR β (u / y))
        rfl hval_rest hH' hP' bEnd hlast'
      have hb_le_end : b ≤ bEnd := by
        have haux : ∀ (ts : List ℤ) (x : ℤ), uGridValid (x :: ts) = true → (x :: ts).getLast? = some bEnd → x ≤ bEnd := by
          intro ts
          induction ts with
          | nil => intro x _ hl; simp at hl; omega
          | cons c cs ih2 =>
            intro x hv hl
            simp only [uGridValid, Bool.and_eq_true, decide_eq_true_eq] at hv
            have hl2 : (c :: cs).getLast? = some bEnd := by simpa [List.getLast?_cons_cons] using hl
            exact hv.1.2.1.le.trans (ih2 c hv.2 hl2)
        exact haux tail b hval_rest hlast'
      have hbR_le_end : bR ≤ (bEnd : ℝ) / SR := div_le_div_of_nonneg_right (Int.cast_le.mpr hb_le_end) SR_pos.le
      have hint_tail := integrableOn_dWR_Icc (β := β) hyR (haR_nn.trans habR) hbR_le_end
      constructor
      · intro hn
        have h := hrec.1 hn
        have hjoin := intervalIntegral.integral_add_adjacent_intervals hint_H
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hbR_le_end).mpr hint_tail.1)
        rwa [add_assoc, hjoin] at h
      · intro hn
        have h := hrec.2 hn
        have hjoin := intervalIntegral.integral_add_adjacent_intervals hint_P
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hbR_le_end).mpr hint_tail.2)
        rwa [add_assoc, hjoin] at h

lemma evalRegII_setup_iv {yIv : Iv} {y : ℝ} (hy : yIv.mem y)
    (hy_lo : 325000000 ≤ yIv.lo) :
    let lam : ℝ := 1 - (2 / Real.pi) * Real.log 8 / y
    let lamIv : Iv := Iv.sub Iv.one (Iv.mul (Iv.mul twoOverPiIv log8Iv) (Iv.invPos yIv))
    cf8PrefIv.mem ((1 - 1 / Real.pi)⁻¹) ∧
    cfp8PrefIv.mem (((1 - 1 / Real.pi) ^ 2)⁻¹ + 8 / (1 - 1 / Real.pi)) ∧
    (expIvFast (Iv.sub expH8ArgIv (scaleInt 8 yIv))).mem
      (Real.exp ((2 / Real.pi) * (8 * Real.log 8 + 8) - 8 * y)) ∧
    lamIv.mem lam ∧
    50000000 ≤ lamIv.lo ∧
    eNeg18Iv.mem (Real.exp (-18)) ∧
    (expIvFast (scaleInt 18 (Iv.neg lamIv))).mem (Real.exp (-lam * 18)) := by
  have hyIv_pos : 0 < yIv.lo := by omega
  have hlog8 : log8Iv.mem (Real.log 8) := logIvFast_mem (Iv.mem_ofInt 8) (by norm_num [Iv.ofInt, S])
  have h1mpi_pos : 0 < oneMinusInvPiIv.lo := by decide +kernel
  have h1mpi : oneMinusInvPiIv.mem (1 - 1 / Real.pi) := by
    dsimp only [oneMinusInvPiIv]; rw [one_div]
    exact Iv.mem_sub Iv.mem_one (Iv.mem_invPos piIv_mem (by norm_num [piIv]))
  have hcf8_pref : cf8PrefIv.mem ((1 - 1 / Real.pi)⁻¹) := Iv.mem_invPos h1mpi h1mpi_pos
  have h1mpi_sq_pos : 0 < (Iv.sq oneMinusInvPiIv).lo := by decide +kernel
  have hcfp8_pref : cfp8PrefIv.mem (((1 - 1 / Real.pi) ^ 2)⁻¹ + 8 / (1 - 1 / Real.pi)) := by
    dsimp only [cfp8PrefIv]
    have h1 := Iv.mem_invPos (Iv.mem_sq h1mpi) h1mpi_sq_pos
    have h2 := Iv.mem_divPos (Iv.mem_ofInt 8) h1mpi h1mpi_pos
    simpa using Iv.mem_add h1 h2
  have hexpH8Arg : expH8ArgIv.mem ((2 / Real.pi) * (8 * Real.log 8 + 8)) := by
    dsimp only [expH8ArgIv]
    have h := Iv.mem_mul twoOverPiIv_mem (Iv.mem_add (scaleInt_mem (n := 8) (by norm_num) hlog8) (Iv.mem_ofInt 8))
    simpa [Int.cast_ofNat] using h
  have heComb : (expIvFast (Iv.sub expH8ArgIv (scaleInt 8 yIv))).mem
      (Real.exp ((2 / Real.pi) * (8 * Real.log 8 + 8) - 8 * y)) := by
    have h := expIvFast_mem (Iv.mem_sub hexpH8Arg (scaleInt_mem (n := 8) (by norm_num) hy))
    simpa [Int.cast_ofNat] using h
  set lam : ℝ := 1 - (2 / Real.pi) * Real.log 8 / y
  have hlam_mem : (Iv.sub Iv.one (Iv.mul (Iv.mul twoOverPiIv log8Iv) (Iv.invPos yIv))).mem lam := by
    have h := Iv.mem_sub Iv.mem_one (Iv.mem_mul (Iv.mem_mul twoOverPiIv_mem hlog8) (Iv.mem_invPos hy hyIv_pos))
    simpa [lam, div_eq_mul_inv] using h
  have hlam_ge50 : 50000000 ≤ (Iv.sub Iv.one (Iv.mul (Iv.mul twoOverPiIv log8Iv) (Iv.invPos yIv))).lo := by
    have hnum_hi : (Iv.mul twoOverPiIv log8Iv).hi ≤ 133000000 := by decide +kernel
    have hnum_lo : 0 ≤ (Iv.mul twoOverPiIv log8Iv).lo := by decide +kernel
    have hinv_hi : (Iv.invPos yIv).hi ≤ 31000000 := by
      dsimp only [Iv.invPos, cdiv, S]
      have heq : -(100000000 * 100000000 : ℤ) = -10000000000000000 := rfl
      rw [heq]
      have : -(10000000000000000 : ℤ) / yIv.lo ≥ -31000000 := by
        have : -(31000000 : ℤ) * yIv.lo ≤ -(10000000000000000 : ℤ) := by nlinarith
        exact Int.le_ediv_of_mul_le hyIv_pos this
      omega
    have hinv_lo : 0 ≤ (Iv.invPos yIv).lo := by
      have hyhi : 0 < yIv.hi := lt_of_lt_of_le hyIv_pos (Iv.lo_le_hi_of_mem hy)
      dsimp only [Iv.invPos, fdiv]; exact Int.ediv_nonneg (by positivity) hyhi.le
    have hdiv_hi : (Iv.mul (Iv.mul twoOverPiIv log8Iv) (Iv.invPos yIv)).hi ≤ 50000000 := by
      set A := Iv.mul twoOverPiIv log8Iv
      set B := Iv.invPos yIv
      have hlo_le : A.lo ≤ 133000000 :=
        le_trans (Iv.lo_le_hi_of_mem (Iv.mem_mul twoOverPiIv_mem hlog8)) hnum_hi
      have hinv_le : B.lo ≤ 31000000 :=
        le_trans (Iv.lo_le_hi_of_mem (Iv.mem_invPos hy hyIv_pos)) hinv_hi
      have hinv_hi_nn : 0 ≤ B.hi :=
        hinv_lo.trans (Iv.lo_le_hi_of_mem (Iv.mem_invPos hy hyIv_pos))
      have hm : max (max (A.lo * B.lo) (A.lo * B.hi)) (max (A.hi * B.lo) (A.hi * B.hi)) ≤ 4123000000000000 :=
        max_le
          (max_le (mul_le_mul hlo_le hinv_le hinv_lo (by norm_num)) (mul_le_mul hlo_le hinv_hi hinv_hi_nn (by norm_num)))
          (max_le (mul_le_mul hnum_hi hinv_le hinv_lo (by norm_num)) (mul_le_mul hnum_hi hinv_hi hinv_hi_nn (by norm_num)))
      dsimp only [Iv.mul, cdiv, S]; omega
    dsimp only [Iv.sub, Iv.one, S]; omega
  have heNeg18 : eNeg18Iv.mem (Real.exp (-18)) := by
    have h := expPtFast_mem (-18 * S)
    have heq : ((-18 * S : ℤ) : ℝ) / SR = -18 := by norm_num [SR, S]
    rwa [heq] at h
  have heLamM : (expIvFast (scaleInt 18 (Iv.neg (Iv.sub Iv.one (Iv.mul (Iv.mul twoOverPiIv log8Iv) (Iv.invPos yIv)))))).mem
      (Real.exp (-lam * 18)) := by
    have h := expIvFast_mem (scaleInt_mem (by norm_num : (0 : ℤ) ≤ 18) (Iv.mem_neg hlam_mem))
    have heq : ((18 : ℤ) : ℝ) * -lam = -lam * 18 := by push_cast; ring
    rwa [heq] at h
  exact ⟨hcf8_pref, hcfp8_pref, heComb, hlam_mem, hlam_ge50, heNeg18, heLamM⟩

lemma evalRegII_Vfun_props {y β : ℝ} (hy_ge : 13 / 4 ≤ y) (hy_le : y ≤ 11) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    let lam : ℝ := 1 - (2 / Real.pi) * Real.log 8 / y
    (∀ u ∈ Icc (18 : ℝ) (8 * y), Real.exp (-u) * |Vfun β (u / y)| ≤ Real.exp (-lam * u)) ∧
    IntervalIntegrable (fun u : ℝ => Real.exp (-u) * Vfun β (u / y)) volume 0 (8 * y) := by
  have hy_pos : 0 < y := by linarith
  set lam : ℝ := 1 - (2 / Real.pi) * Real.log 8 / y
  constructor
  · intro u hu
    have hr_ge1 : 1 ≤ u / y := (one_le_div hy_pos).mpr (by linarith [hu.1])
    have hr_le8 : u / y ≤ 8 := (div_le_iff₀ hy_pos).mpr hu.2
    have hlog_nn : 0 ≤ Real.log (u / y) := Real.log_nonneg hr_ge1
    have hlog_le : Real.log (u / y) ≤ Real.log 8 := Real.log_le_log (by linarith) hr_le8
    have hb_abs : |(2 * β / Real.pi) * (u / y) * Real.log (1 / (u / y))| ≤ (1 - lam) * u := by
      rw [one_div, Real.log_inv, abs_mul, abs_mul, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ 2 * β / Real.pi),
        abs_of_pos (by linarith : 0 < u / y), abs_of_nonneg hlog_nn]
      have h1 : 2 * β / Real.pi ≤ 2 / Real.pi := div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le
      have h2 : (2 * β / Real.pi) * (u / y) * Real.log (u / y) ≤ (2 / Real.pi) * (u / y) * Real.log 8 := by
        have p1 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ u / y)
        exact mul_le_mul p1 hlog_le hlog_nn (by positivity)
      have h3 : (2 / Real.pi) * (u / y) * Real.log 8 = (1 - lam) * u := by dsimp only [lam]; ring
      linarith
    calc Real.exp (-u) * |Vfun β (u / y)|
        ≤ Real.exp (-u) * Real.cosh ((2 * β / Real.pi) * (u / y) * Real.log (1 / (u / y))) :=
          mul_le_mul_of_nonneg_left (abs_Vfun_le_cosh β (u / y)) (Real.exp_pos _).le
      _ ≤ Real.exp (-u) * Real.exp |(2 * β / Real.pi) * (u / y) * Real.log (1 / (u / y))| :=
          mul_le_mul_of_nonneg_left (cosh_le_exp_abs _) (Real.exp_pos _).le
      _ ≤ Real.exp (-u) * Real.exp ((1 - lam) * u) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb_abs) (Real.exp_pos _).le
      _ = Real.exp (-lam * u) := by rw [← Real.exp_add]; congr 1; ring
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    have hcont : ContinuousOn (fun u : ℝ => Real.exp (-u) * Vfun β (u / y)) (Ioc 0 (8 * y)) := by
      intro u hu
      have hne : u / y ≠ 0 := (div_pos hu.1 hy_pos).ne'
      have hdiv : ContinuousAt (fun x : ℝ => x / y) u := continuousAt_id.div_const y
      have hinv : ContinuousAt (fun x : ℝ => 1 / (x / y)) u := continuousAt_const.div hdiv hne
      have hV : ContinuousAt (fun x : ℝ => Vfun β (x / y)) u := by
        unfold Vfun
        have hlog : ContinuousAt (fun x : ℝ => (2 * β / Real.pi) * (x / y) * Real.log (1 / (x / y))) u :=
          (continuousAt_const.mul hdiv).mul (hinv.log (one_div_ne_zero hne))
        exact (((Real.continuous_sin.continuousAt.comp hdiv).mul
          (Real.continuous_cos.continuousAt.comp (continuousAt_const.mul hdiv))).mul
          (Real.continuous_cosh.continuousAt.comp hlog)).add
          (((Real.continuous_cos.continuousAt.comp hdiv).mul
          (Real.continuous_sin.continuousAt.comp (continuousAt_const.mul hdiv))).mul
          (Real.continuous_sinh.continuousAt.comp hlog))
      exact ((Real.continuous_exp.comp continuous_neg).continuousAt.mul hV).continuousWithinAt
    have hdom : IntegrableOn (fun _ : ℝ => Real.exp ((2 / Real.pi) * (8 * Real.log 8 + 1))) (Ioc 0 (8 * y)) :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hr_pos : 0 < u / y := div_pos hu.1 hy_pos
    have hr_le8 : u / y ≤ 8 := (div_le_iff₀ hy_pos).mpr hu.2
    have hrlog : (u / y) * |Real.log (1 / (u / y))| ≤ 8 * Real.log 8 + 1 := by
      rw [one_div, Real.log_inv, abs_neg]
      rcases le_or_gt (u / y) 1 with h1 | h1
      · rw [abs_of_nonpos (Real.log_nonpos hr_pos.le h1)]
        have h2 := x_mul_neg_log_le_inv_exp hr_pos
        have he1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        have hl8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
        linarith
      · rw [abs_of_nonneg (Real.log_nonneg h1.le)]
        have h2 := Real.log_le_log hr_pos hr_le8
        nlinarith [Real.log_nonneg h1.le]
    have hb_le : |(2 * β / Real.pi) * (u / y) * Real.log (1 / (u / y))| ≤ (2 / Real.pi) * (8 * Real.log 8 + 1) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * β / Real.pi), abs_of_pos hr_pos, mul_assoc]
      have h1 : 2 * β / Real.pi ≤ 2 / Real.pi := div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le
      exact mul_le_mul h1 hrlog (by positivity) (by positivity)
    have he1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hu.1])
    calc Real.exp (-u) * |Vfun β (u / y)| ≤ 1 * Real.cosh ((2 * β / Real.pi) * (u / y) * Real.log (1 / (u / y))) :=
          mul_le_mul he1 (abs_Vfun_le_cosh _ _) (abs_nonneg _) (by norm_num)
      _ ≤ Real.exp |(2 * β / Real.pi) * (u / y) * Real.log (1 / (u / y))| := by rw [one_mul]; exact cosh_le_exp_abs _
      _ ≤ Real.exp ((2 / Real.pi) * (8 * Real.log 8 + 1)) := Real.exp_le_exp.mpr hb_le

lemma evalRegIIBox_H_mem {pts : List ℤ} (hvalid : uGridValid pts = true)
    (hhead : pts.head? = some 0) (hlast : pts.getLast? = some (18 * S))
    {yIv bIv : Iv} {y β : ℝ} (hy : yIv.mem y) (hb : bIv.mem β)
    (hy_lo : 325000000 ≤ yIv.lo) (hy_hi : yIv.hi ≤ 1100000000) (hb_lo : 0 ≤ bIv.lo) (hb_hi : bIv.hi ≤ S) (needP : Bool) :
    (evalRegIIBox (mkUPanels pts) yIv bIv true needP).1.mem (hfun β y) := by
  have hy_ge : 13 / 4 ≤ y := by
    have h1 : (13 / 4 : ℝ) ≤ (yIv.lo : ℝ) / SR := by rw [le_div_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast hy_lo
    exact h1.trans hy.1
  have hy_le : y ≤ 11 := by
    have h1 : (yIv.hi : ℝ) / SR ≤ 11 := by rw [div_le_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast hy_hi
    exact hy.2.trans h1
  have hβ0 : 0 ≤ β := (div_nonneg (int_cast_nn hb_lo) SR_pos.le).trans hb.1
  have hβ1 : β ≤ 1 := hb.2.trans (by rw [div_le_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast hb_hi)
  have hy_pos : 0 < y := by linarith
  have hyIv_pos : 0 < yIv.lo := by omega
  have h18_le : (18 : ℝ) ≤ 8 * y := by linarith
  have hF_sh := F_contour_shift hβ0 hβ1 hy_pos (by norm_num : (1 : ℝ) ≤ 8)
  have hEF_bd := F_horiz_bound (y := y) hβ0 hβ1 (by norm_num : (1 : ℝ) ≤ 8)
  set EF : ℝ := (∫ u in Ioi (0 : ℝ), gC β y (u + (8 : ℝ) * Complex.I)).re
  have hsum := (sumRegIILoop_mem hy hb hyIv_pos true needP pts 0 Iv.zero Iv.zero 0 0
    hhead hvalid (fun _ => Iv.mem_zero) (fun _ => Iv.mem_zero) (18 * S) hlast).1 rfl
  have h0R : ((0 : ℤ) : ℝ) / SR = 0 := by simp
  have h18R : ((18 * S : ℤ) : ℝ) / SR = 18 := by norm_num [SR, S]
  rw [h0R, h18R, zero_add] at hsum
  obtain ⟨hcf8_pref, _, heComb, hlam_mem, hlam_ge50, heNeg18, heLamM⟩ := evalRegII_setup_iv hy hy_lo
  obtain ⟨hVfun_tail_bd, hint_Vfun_0_8y⟩ := evalRegII_Vfun_props hy_ge hy_le hβ0 hβ1
  set lam : ℝ := 1 - (2 / Real.pi) * Real.log 8 / y
  have hlamIv_pos : 0 < (Iv.sub Iv.one (Iv.mul (Iv.mul twoOverPiIv log8Iv) (Iv.invPos yIv))).lo := by omega
  have hlam_pos : 0 < lam := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hlamIv_pos) SR_pos) hlam_mem.1
  dsimp only [evalRegIIBox]; rw [if_pos rfl]
  have hchg : (∫ r in (0 : ℝ)..8, Real.exp (-y * r) * Vfun β r) =
      (1 / y) * ∫ u in (0 : ℝ)..(8 * y), Real.exp (-u) * Vfun β (u / y) := by
    have h := intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := 8) (c := y)
      (f := fun u : ℝ => Real.exp (-u) * Vfun β (u / y))
    simp only [mul_zero] at h
    have h8y : y * 8 = 8 * y := by ring
    rw [h8y] at h
    have hcongr : (∫ r in (0 : ℝ)..8, Real.exp (-(y * r)) * Vfun β (y * r / y)) =
        ∫ r in (0 : ℝ)..8, Real.exp (-y * r) * Vfun β r :=
      intervalIntegral.integral_congr fun r _ => by rw [mul_div_cancel_left₀ r hy_pos.ne', neg_mul]
    rw [hcongr] at h
    rw [← h]; field_simp [hy_pos.ne']
  have hh_eq : hfun β y =
      ((1 - 1 / (1 + y ^ 2)) + β ^ 2 * ∫ u in (0 : ℝ)..18, u * Real.exp (-u) * dWR β (u / y)) +
      ((∫ u in (18 : ℝ)..(8 * y), y * Real.exp (-u) * Vfun β (u / y)) -
        (∫ u in Ioi (18 : ℝ), y * Real.exp (-u) * Real.sin (u / y)) + y ^ 2 * EF) := by
    have hsplit_V : (∫ u in (0 : ℝ)..(8 * y), y * Real.exp (-u) * Vfun β (u / y)) =
        (∫ u in (0 : ℝ)..18, y * Real.exp (-u) * Vfun β (u / y)) +
        ∫ u in (18 : ℝ)..(8 * y), y * Real.exp (-u) * Vfun β (u / y) := by
      have hi := hint_Vfun_0_8y.const_mul y
      have hi' : IntervalIntegrable (fun u : ℝ => y * Real.exp (-u) * Vfun β (u / y)) volume 0 (8 * y) :=
        hi.congr fun u _ => by ring
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hi'.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le (by linarith)]; exact ⟨by norm_num, h18_le⟩)))
        (hi'.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le (by linarith)]; exact ⟨by norm_num, h18_le⟩)))).symm
    have hsin_int : IntegrableOn (fun u : ℝ => y * Real.exp (-u) * Real.sin (u / y)) (Ioi 0) := by
      have hb0 : IntegrableOn (fun u : ℝ => y * Real.exp (-u)) (Ioi 0) :=
        ((integrableOn_exp_neg_mul_Ioi zero_lt_one).congr_fun (fun u _ => by simp) measurableSet_Ioi).const_mul y
      refine hb0.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hy_pos (Real.exp_pos _))]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    have hsin_split : (∫ u in Ioi (0 : ℝ), y * Real.exp (-u) * Real.sin (u / y)) =
        (∫ u in (0 : ℝ)..18, y * Real.exp (-u) * Real.sin (u / y)) +
        ∫ u in Ioi (18 : ℝ), y * Real.exp (-u) * Real.sin (u / y) := by
      have hu : Ioi (0 : ℝ) = Ioc 0 18 ∪ Ioi 18 := (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
      rw [hu, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hsin_int.mono_set Ioc_subset_Ioi_self) (hsin_int.mono_set (Ioi_subset_Ioi (by norm_num))),
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 18)]
    have hsub_0_18 : (∫ u in (0 : ℝ)..18, y * Real.exp (-u) * Vfun β (u / y)) -
        (∫ u in (0 : ℝ)..18, y * Real.exp (-u) * Real.sin (u / y)) =
        β ^ 2 * ∫ u in (0 : ℝ)..18, u * Real.exp (-u) * dWR β (u / y) := by
      have hiV : IntervalIntegrable (fun u : ℝ => y * Real.exp (-u) * Vfun β (u / y)) volume 0 18 :=
        (hint_Vfun_0_8y.const_mul y).congr (fun u _ => by ring) |>.mono_set
          (uIcc_subset_uIcc_left (by rw [uIcc_of_le (by linarith)]; exact ⟨by norm_num, h18_le⟩))
      have hiS : IntervalIntegrable (fun u : ℝ => y * Real.exp (-u) * Real.sin (u / y)) volume 0 18 :=
        (by fun_prop : Continuous fun u : ℝ => y * Real.exp (-u) * Real.sin (u / y)).intervalIntegrable 0 18
      rw [← intervalIntegral.integral_sub hiV hiS, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 18),
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 18)]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      have hpos : 0 < u / y := div_pos hu.1 hy_pos
      calc y * Real.exp (-u) * Vfun β (u / y) - y * Real.exp (-u) * Real.sin (u / y)
          = y * Real.exp (-u) * (Vfun β (u / y) - Real.sin (u / y)) := by ring
        _ = y * Real.exp (-u) * (β ^ 2 * (u / y) * dWR β (u / y)) := by rw [Vfun_sub_sin_eq hpos]
        _ = β ^ 2 * (u * Real.exp (-u) * dWR β (u / y)) := by field_simp [hy_pos.ne']
    have h1 : hfun β y = (∫ u in (0 : ℝ)..(8 * y), y * Real.exp (-u) * Vfun β (u / y)) + y ^ 2 * EF := by
      unfold hfun; rw [hF_sh, hchg]
      have hm : y ^ 2 * ((1 / y) * ∫ u in (0 : ℝ)..(8 * y), Real.exp (-u) * Vfun β (u / y)) =
          ∫ u in (0 : ℝ)..(8 * y), y * Real.exp (-u) * Vfun β (u / y) := by
        rw [show y ^ 2 * ((1 / y) * ∫ u in (0 : ℝ)..(8 * y), Real.exp (-u) * Vfun β (u / y)) =
          y * ∫ u in (0 : ℝ)..(8 * y), Real.exp (-u) * Vfun β (u / y) by field_simp [hy_pos.ne']]
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun u _ => by ring
      linarith
    have hsin_val := integral_y_exp_sin_Ioi hy_pos
    linarith
  have hy2 := Iv.mem_sq hy
  have hden_pos : 0 < (Iv.add (Iv.sq yIv) Iv.one).lo := by
    have hsq_nn : 0 ≤ (Iv.sq yIv).lo := by
      dsimp only [Iv.sq]; rw [if_pos (by omega : 0 ≤ yIv.lo)]; dsimp only [fdiv, S]
      exact Int.ediv_nonneg (mul_self_nonneg _) (by norm_num)
    dsimp only [Iv.add, Iv.one, S]; omega
  have hh0 : (Iv.sub Iv.one (Iv.invPos (Iv.add (Iv.sq yIv) Iv.one))).mem (1 - 1 / (1 + y ^ 2)) := by
    have := Iv.mem_sub Iv.mem_one (Iv.mem_invPos (Iv.mem_add hy2 Iv.mem_one) hden_pos)
    simpa [one_div, add_comm] using this
  have hmain := Iv.mem_add hh0 (Iv.mem_mul (Iv.mem_sq hb) hsum)
  have hE1 : |y ^ 2 * EF| ≤ y ^ 2 * ((1 - 1 / Real.pi)⁻¹) * Real.exp ((2 / Real.pi) * (8 * Real.log 8 + 8) - 8 * y) := by
    rw [abs_mul, abs_of_pos (sq_pos_of_pos hy_pos)]
    calc y ^ 2 * |EF| ≤ y ^ 2 * (CF 8 * Real.exp (-y * 8)) := mul_le_mul_of_nonneg_left hEF_bd (sq_nonneg y)
      _ = y ^ 2 * (1 - 1 / Real.pi)⁻¹ * Real.exp ((2 / Real.pi) * (8 * Real.log 8 + 8) - 8 * y) := by
          unfold CF
          have hex : Real.exp ((2 / Real.pi) * (8 * Real.log 8 + 8)) * Real.exp (-y * 8) =
              Real.exp ((2 / Real.pi) * (8 * Real.log 8 + 8) - 8 * y) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [div_eq_mul_inv]; linear_combination y ^ 2 * (1 - 1 / Real.pi)⁻¹ * hex
  have hE2 : |(∫ u in (18 : ℝ)..(8 * y), y * Real.exp (-u) * Vfun β (u / y)) -
      ∫ u in Ioi (18 : ℝ), y * Real.exp (-u) * Real.sin (u / y)| ≤
      y * (Real.exp (-18) + Real.exp (-lam * 18) / lam) := by
    have ht1 : |∫ u in (18 : ℝ)..(8 * y), y * Real.exp (-u) * Vfun β (u / y)| ≤ y * (Real.exp (-lam * 18) / lam) := by
      calc |∫ u in (18 : ℝ)..(8 * y), y * Real.exp (-u) * Vfun β (u / y)|
          ≤ ∫ u in (18 : ℝ)..(8 * y), |y * Real.exp (-u) * Vfun β (u / y)| :=
            intervalIntegral.abs_integral_le_integral_abs h18_le
        _ ≤ ∫ u in (18 : ℝ)..(8 * y), y * Real.exp (-lam * u) := by
            have hiV : IntervalIntegrable (fun u : ℝ => y * Real.exp (-u) * Vfun β (u / y)) volume 18 (8 * y) :=
              (hint_Vfun_0_8y.const_mul y).congr (fun u _ => by ring) |>.mono_set
                (uIcc_subset_uIcc_right (by rw [uIcc_of_le (by linarith)]; exact ⟨by norm_num, h18_le⟩))
            refine intervalIntegral.integral_mono_on h18_le hiV.abs
              ((by fun_prop : Continuous fun u : ℝ => y * Real.exp (-lam * u)).intervalIntegrable 18 (8 * y)) fun u hu => ?_
            rw [mul_assoc, abs_mul, abs_of_pos hy_pos, abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_left (hVfun_tail_bd u hu) hy_pos.le
        _ ≤ ∫ u in Ioi (18 : ℝ), y * Real.exp (-lam * u) := by
            rw [intervalIntegral.integral_of_le h18_le]
            exact setIntegral_mono_set ((integrableOn_exp_mul_Ioi (by linarith : -lam < 0) 18).const_mul y)
              (Eventually.of_forall fun u => by positivity) (Eventually.of_forall fun u hu => hu.1)
        _ = y * (Real.exp (-lam * 18) / lam) := by
            rw [integral_const_mul, integral_exp_neg_mul_Ioi_from hlam_pos]
    have ht2 : |∫ u in Ioi (18 : ℝ), y * Real.exp (-u) * Real.sin (u / y)| ≤ y * Real.exp (-18) := by
      calc |∫ u in Ioi (18 : ℝ), y * Real.exp (-u) * Real.sin (u / y)|
          ≤ ∫ u in Ioi (18 : ℝ), |y * Real.exp (-u) * Real.sin (u / y)| := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun u : ℝ => y * Real.exp (-u) * Real.sin (u / y))
        _ ≤ ∫ u in Ioi (18 : ℝ), y * Real.exp (-u) := by
            have hiS : IntegrableOn (fun u : ℝ => |y * Real.exp (-u) * Real.sin (u / y)|) (Ioi 18) := by
              have hb0 : IntegrableOn (fun u : ℝ => y * Real.exp (-u)) (Ioi 18) :=
                ((integrableOn_exp_mul_Ioi (by norm_num : -(1 : ℝ) < 0) 18).congr_fun (fun u _ => by simp) measurableSet_Ioi).const_mul y
              refine hb0.mono' (by fun_prop) ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
              rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_pos (mul_pos hy_pos (Real.exp_pos _))]
              exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
            refine setIntegral_mono_on hiS
              (((integrableOn_exp_mul_Ioi (by norm_num : -(1 : ℝ) < 0) 18).congr_fun (fun u _ => by simp) measurableSet_Ioi).const_mul y)
              measurableSet_Ioi fun u _ => ?_
            rw [abs_mul, abs_of_pos (mul_pos hy_pos (Real.exp_pos _))]
            exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
        _ = y * Real.exp (-18) := by
            rw [integral_const_mul]
            have h1 := integral_exp_neg_mul_Ioi_from (c := 1) (a := 18) zero_lt_one
            simp only [neg_mul, one_mul, div_one] at h1; rw [h1]
    have htri := abs_sub (∫ u in (18 : ℝ)..(8 * y), y * Real.exp (-u) * Vfun β (u / y))
      (∫ u in Ioi (18 : ℝ), y * Real.exp (-u) * Real.sin (u / y))
    linarith
  have heh_mem := Iv.mem_mul (Iv.mem_mul hy2 hcf8_pref) heComb
  have hth_mem := Iv.mem_mul hy (Iv.mem_add heNeg18 (Iv.mem_divPos heLamM hlam_mem hlamIv_pos))
  refine Iv.mem_pad hmain ?_
  rw [hh_eq, add_sub_cancel_left]
  have htot : |(∫ u in (18 : ℝ)..(8 * y), y * Real.exp (-u) * Vfun β (u / y)) -
      (∫ u in Ioi (18 : ℝ), y * Real.exp (-u) * Real.sin (u / y)) + y ^ 2 * EF| ≤
      y ^ 2 * (1 - 1 / Real.pi)⁻¹ * Real.exp ((2 / Real.pi) * (8 * Real.log 8 + 8) - 8 * y) +
      y * (Real.exp (-18) + Real.exp (-lam * 18) / lam) := by
    linarith [abs_add_le ((∫ u in (18 : ℝ)..(8 * y), y * Real.exp (-u) * Vfun β (u / y)) -
      ∫ u in Ioi (18 : ℝ), y * Real.exp (-u) * Real.sin (u / y)) (y ^ 2 * EF)]
  refine htot.trans ?_
  have h1 := heh_mem.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_right (0 : ℤ) _)) SR_pos.le)
  have h2 := hth_mem.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_right (0 : ℤ) _)) SR_pos.le)
  rw [Int.cast_add, add_div]; exact add_le_add h1 h2

lemma evalRegII_P_tail_bound {y β : ℝ} (hy_ge : 13 / 4 ≤ y) (hy_le : y ≤ 11) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hlam_pos : 0 < 1 - (2 / Real.pi) * Real.log 8 / y) :
    let lam : ℝ := 1 - (2 / Real.pi) * Real.log 8 / y
    |(∫ u in (18 : ℝ)..(8 * y), y ^ 2 * (2 - u) * Real.exp (-u) * Vfun β (u / y)) -
      ∫ u in Ioi (18 : ℝ), y ^ 2 * (2 - u) * Real.exp (-u) * Real.sin (u / y)| ≤
      y ^ 2 * (19 * Real.exp (-18) + (18 / lam + (lam ^ 2)⁻¹) * Real.exp (-lam * 18)) := by
  have hy_pos : 0 < y := by linarith
  have h18_le : (18 : ℝ) ≤ 8 * y := by linarith
  obtain ⟨hVfun_tail_bd, hint_Vfun_0_8y⟩ := evalRegII_Vfun_props hy_ge hy_le hβ0 hβ1
  set lam : ℝ := 1 - (2 / Real.pi) * Real.log 8 / y
  have hint_2uV : IntervalIntegrable (fun u : ℝ => y ^ 2 * (2 - u) * Real.exp (-u) * Vfun β (u / y)) volume 0 (8 * y) := by
    have h1 := hint_Vfun_0_8y.continuousOn_mul (g := fun u : ℝ => y ^ 2 * (2 - u))
      (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
    exact h1.congr fun u _ => by ring
  have ht1 : |∫ u in (18 : ℝ)..(8 * y), y ^ 2 * (2 - u) * Real.exp (-u) * Vfun β (u / y)| ≤
      y ^ 2 * ((18 / lam + (lam ^ 2)⁻¹) * Real.exp (-lam * 18)) := by
    calc |∫ u in (18 : ℝ)..(8 * y), y ^ 2 * (2 - u) * Real.exp (-u) * Vfun β (u / y)|
        ≤ ∫ u in (18 : ℝ)..(8 * y), |y ^ 2 * (2 - u) * Real.exp (-u) * Vfun β (u / y)| :=
          intervalIntegral.abs_integral_le_integral_abs h18_le
      _ ≤ ∫ u in (18 : ℝ)..(8 * y), y ^ 2 * (u * Real.exp (-lam * u)) := by
          have hiV := hint_2uV.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le (by linarith)]; exact ⟨by norm_num, h18_le⟩))
          have hcont_rhs : Continuous (fun u : ℝ => y ^ 2 * (u * Real.exp (-lam * u))) :=
            continuous_const.mul (continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
          refine intervalIntegral.integral_mono_on h18_le hiV.abs (hcont_rhs.intervalIntegrable 18 (8 * y)) fun u hu => ?_
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hy_pos), abs_of_pos (Real.exp_pos _)]
          have h2u : |2 - u| ≤ u := by rw [abs_le]; constructor <;> linarith [hu.1]
          have h1 : |2 - u| * (Real.exp (-u) * |Vfun β (u / y)|) ≤ u * Real.exp (-lam * u) :=
            mul_le_mul h2u (hVfun_tail_bd u hu) (by positivity) (by linarith [hu.1])
          have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg y)
          linarith
      _ ≤ ∫ u in Ioi (18 : ℝ), y ^ 2 * (u * Real.exp (-lam * u)) := by
          rw [intervalIntegral.integral_of_le h18_le]
          have hi : IntegrableOn (fun u : ℝ => y ^ 2 * (u * Real.exp (-lam * u))) (Ioi 18) :=
            (((integrableOn_pow_exp_neg_mul 1 hlam_pos).congr_fun (fun u _ => by simp) measurableSet_Ioi).mono_set
              (Ioi_subset_Ioi (by norm_num))).const_mul (y ^ 2)
          refine setIntegral_mono_set hi ?_ (Eventually.of_forall fun u hu => hu.1)
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 18 < u)
          have hu0 : 0 ≤ u := by linarith
          positivity
      _ = y ^ 2 * ((18 / lam + (lam ^ 2)⁻¹) * Real.exp (-lam * 18)) := by
          rw [integral_const_mul, integral_u_exp_neg_mul_Ioi_from hlam_pos (by norm_num), one_div]
  have ht2 : |∫ u in Ioi (18 : ℝ), y ^ 2 * (2 - u) * Real.exp (-u) * Real.sin (u / y)| ≤
      y ^ 2 * (19 * Real.exp (-18)) := by
    calc |∫ u in Ioi (18 : ℝ), y ^ 2 * (2 - u) * Real.exp (-u) * Real.sin (u / y)|
        ≤ ∫ u in Ioi (18 : ℝ), |y ^ 2 * (2 - u) * Real.exp (-u) * Real.sin (u / y)| := by
          have hni := norm_integral_le_integral_norm
            (μ := volume.restrict (Ioi (18 : ℝ)))
            (fun u : ℝ => y ^ 2 * (2 - u) * Real.exp (-u) * Real.sin (u / y))
          simp only [Real.norm_eq_abs] at hni; exact hni
      _ ≤ ∫ u in Ioi (18 : ℝ), y ^ 2 * (u * Real.exp (-u)) := by
          have hb1 : IntegrableOn (fun u : ℝ => y ^ 2 * (u * Real.exp (-u))) (Ioi 18) :=
            (((integrableOn_pow_exp_neg_mul 1 zero_lt_one).congr_fun (fun u _ => by simp) measurableSet_Ioi).mono_set
              (Ioi_subset_Ioi (by norm_num))).const_mul (y ^ 2)
          have hcontS : Continuous (fun u : ℝ => |y ^ 2 * (2 - u) * Real.exp (-u) * Real.sin (u / y)|) :=
            ((((continuous_const.mul (continuous_const.sub continuous_id)).mul (Real.continuous_exp.comp continuous_neg)).mul
              (Real.continuous_sin.comp (continuous_id.div_const y)))).abs
          have hpt : ∀ u : ℝ, 18 < u → |y ^ 2 * (2 - u) * Real.exp (-u) * Real.sin (u / y)| ≤ y ^ 2 * (u * Real.exp (-u)) := by
            intro u hu
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hy_pos), abs_of_pos (Real.exp_pos _)]
            have h2u : |2 - u| ≤ u := by rw [abs_le]; constructor <;> linarith
            have p1 : |2 - u| * Real.exp (-u) ≤ u * Real.exp (-u) := mul_le_mul_of_nonneg_right h2u (Real.exp_pos _).le
            have p2 : y ^ 2 * (|2 - u| * Real.exp (-u)) ≤ y ^ 2 * (u * Real.exp (-u)) := mul_le_mul_of_nonneg_left p1 (sq_nonneg y)
            have p3 := mul_le_mul p2 (Real.abs_sin_le_one (u / y)) (abs_nonneg _) (by positivity)
            linarith
          have hiS : IntegrableOn (fun u : ℝ => |y ^ 2 * (2 - u) * Real.exp (-u) * Real.sin (u / y)|) (Ioi 18) := by
            refine hb1.mono' hcontS.aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            rw [Real.norm_eq_abs, abs_abs]; exact hpt u hu
          exact setIntegral_mono_on hiS hb1 measurableSet_Ioi fun u hu => hpt u hu
      _ = y ^ 2 * (19 * Real.exp (-18)) := by
          rw [integral_const_mul]
          have h1 := integral_u_exp_neg_mul_Ioi_from (c := 1) (a := 18) zero_lt_one (by norm_num)
          simp only [neg_mul, one_mul, div_one, one_pow] at h1; rw [h1]; ring
  have htri := abs_sub (∫ u in (18 : ℝ)..(8 * y), y ^ 2 * (2 - u) * Real.exp (-u) * Vfun β (u / y))
    (∫ u in Ioi (18 : ℝ), y ^ 2 * (2 - u) * Real.exp (-u) * Real.sin (u / y))
  linarith

lemma evalRegIIBox_P_mem {pts : List ℤ} (hvalid : uGridValid pts = true)
    (hhead : pts.head? = some 0) (hlast : pts.getLast? = some (18 * S))
    {yIv bIv : Iv} {y β : ℝ} (hy : yIv.mem y) (hb : bIv.mem β)
    (hy_lo : 325000000 ≤ yIv.lo) (hy_hi : yIv.hi ≤ 1100000000) (hb_lo : 0 ≤ bIv.lo) (hb_hi : bIv.hi ≤ S) (needH : Bool) :
    (evalRegIIBox (mkUPanels pts) yIv bIv needH true).2.mem (y ^ 3 * Phi β y) := by
  have hy_ge : 13 / 4 ≤ y := by
    have h1 : (13 / 4 : ℝ) ≤ (yIv.lo : ℝ) / SR := by rw [le_div_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast hy_lo
    exact h1.trans hy.1
  have hy_le : y ≤ 11 := by
    have h1 : (yIv.hi : ℝ) / SR ≤ 11 := by rw [div_le_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast hy_hi
    exact hy.2.trans h1
  have hβ0 : 0 ≤ β := (div_nonneg (int_cast_nn hb_lo) SR_pos.le).trans hb.1
  have hβ1 : β ≤ 1 := hb.2.trans (by rw [div_le_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast hb_hi)
  have hy_pos : 0 < y := by linarith
  have hyIv_pos : 0 < yIv.lo := by omega
  have h18_le : (18 : ℝ) ≤ 8 * y := by linarith
  have hF_sh := F_contour_shift hβ0 hβ1 hy_pos (by norm_num : (1 : ℝ) ≤ 8)
  have hFp_sh := F'_contour_shift hβ0 hβ1 hy_pos (by norm_num : (1 : ℝ) ≤ 8)
  have hEF_bd := F_horiz_bound (y := y) hβ0 hβ1 (by norm_num : (1 : ℝ) ≤ 8)
  have hEFp_bd := F'_horiz_bound (y := y) hβ0 hβ1 (by norm_num : (1 : ℝ) ≤ 8)
  set EF : ℝ := (∫ u in Ioi (0 : ℝ), gC β y (u + (8 : ℝ) * Complex.I)).re
  set EFp : ℝ := (∫ u in Ioi (0 : ℝ), gC' β y (u + (8 : ℝ) * Complex.I)).re
  have hsum := (sumRegIILoop_mem hy hb hyIv_pos needH true pts 0 Iv.zero Iv.zero 0 0
    hhead hvalid (fun _ => Iv.mem_zero) (fun _ => Iv.mem_zero) (18 * S) hlast).2 rfl
  have h0R : ((0 : ℤ) : ℝ) / SR = 0 := by simp
  have h18R : ((18 * S : ℤ) : ℝ) / SR = 18 := by norm_num [SR, S]
  rw [h0R, h18R, zero_add] at hsum
  obtain ⟨hcf8_pref, hcfp8_pref, heComb, hlam_mem, hlam_ge50, heNeg18, heLamM⟩ := evalRegII_setup_iv hy hy_lo
  obtain ⟨hVfun_tail_bd, hint_Vfun_0_8y⟩ := evalRegII_Vfun_props hy_ge hy_le hβ0 hβ1
  set lam : ℝ := 1 - (2 / Real.pi) * Real.log 8 / y
  have hlamIv_pos : 0 < (Iv.sub Iv.one (Iv.mul (Iv.mul twoOverPiIv log8Iv) (Iv.invPos yIv))).lo := by omega
  have hlam_pos : 0 < lam := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hlamIv_pos) SR_pos) hlam_mem.1
  dsimp only [evalRegIIBox]; rw [if_pos rfl]
  have hchgF : (∫ r in (0 : ℝ)..8, Real.exp (-y * r) * Vfun β r) =
      (1 / y) * ∫ u in (0 : ℝ)..(8 * y), Real.exp (-u) * Vfun β (u / y) := by
    have h := intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := 8) (c := y)
      (f := fun u : ℝ => Real.exp (-u) * Vfun β (u / y))
    simp only [mul_zero] at h
    have h8y : y * 8 = 8 * y := by ring
    rw [h8y] at h
    have hcongr : (∫ r in (0 : ℝ)..8, Real.exp (-(y * r)) * Vfun β (y * r / y)) =
        ∫ r in (0 : ℝ)..8, Real.exp (-y * r) * Vfun β r :=
      intervalIntegral.integral_congr fun r _ => by rw [mul_div_cancel_left₀ r hy_pos.ne', neg_mul]
    rw [hcongr] at h
    set I0 := ∫ r in (0 : ℝ)..8, (-r) * (Real.exp (-y * r) * Vfun β r)
    rw [← h]; field_simp [hy_pos.ne']
  have hchgFp : (∫ r in (0 : ℝ)..8, (-r) * (Real.exp (-y * r) * Vfun β r)) =
      (1 / y ^ 2) * ∫ u in (0 : ℝ)..(8 * y), (-u) * Real.exp (-u) * Vfun β (u / y) := by
    have h := intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := 8) (c := y)
      (f := fun u : ℝ => (-u) * Real.exp (-u) * Vfun β (u / y))
    simp only [mul_zero] at h
    have h8y : y * 8 = 8 * y := by ring
    rw [h8y] at h
    have hcongr : (∫ r in (0 : ℝ)..8, -(y * r) * Real.exp (-(y * r)) * Vfun β (y * r / y)) =
        y * ∫ r in (0 : ℝ)..8, (-r) * (Real.exp (-y * r) * Vfun β r) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun r _ => by rw [mul_div_cancel_left₀ r hy_pos.ne', neg_mul]; ring
    rw [hcongr] at h
    set I0 := ∫ r in (0 : ℝ)..8, (-r) * (Real.exp (-y * r) * Vfun β r)
    rw [← h]; field_simp [hy_pos.ne']
  have hint_uV : IntervalIntegrable (fun u : ℝ => (-u) * Real.exp (-u) * Vfun β (u / y)) volume 0 (8 * y) := by
    have h1 := hint_Vfun_0_8y.continuousOn_mul (g := fun u : ℝ => -u) (by fun_prop)
    exact h1.congr fun u _ => by ring
  have hint_2uV : IntervalIntegrable (fun u : ℝ => y ^ 2 * (2 - u) * Real.exp (-u) * Vfun β (u / y)) volume 0 (8 * y) := by
    have h1 := hint_Vfun_0_8y.continuousOn_mul (g := fun u : ℝ => y ^ 2 * (2 - u)) (by fun_prop)
    exact h1.congr fun u _ => by ring
  have hP_eq : y ^ 3 * Phi β y =
      (2 * y ^ 3 / (1 + y ^ 2) ^ 2 + β ^ 2 * y * ∫ u in (0 : ℝ)..18, (2 - u) * u * Real.exp (-u) * dWR β (u / y)) +
      ((∫ u in (18 : ℝ)..(8 * y), y ^ 2 * (2 - u) * Real.exp (-u) * Vfun β (u / y)) -
        (∫ u in Ioi (18 : ℝ), y ^ 2 * (2 - u) * Real.exp (-u) * Real.sin (u / y)) +
        y ^ 3 * (2 * EF + y * EFp)) := by
    have hcomb : y ^ 3 * Phi β y =
        (∫ u in (0 : ℝ)..(8 * y), y ^ 2 * (2 - u) * Real.exp (-u) * Vfun β (u / y)) + y ^ 3 * (2 * EF + y * EFp) := by
      unfold Phi; rw [hF_sh, hFp_sh, hchgF, hchgFp]
      have hm1 : 2 * y ^ 3 * ((1 / y) * ∫ u in (0 : ℝ)..(8 * y), Real.exp (-u) * Vfun β (u / y)) =
          ∫ u in (0 : ℝ)..(8 * y), (2 * y ^ 2) * (Real.exp (-u) * Vfun β (u / y)) := by
        rw [intervalIntegral.integral_const_mul]; field_simp [hy_pos.ne']
      have hm2 : y ^ 4 * ((1 / y ^ 2) * ∫ u in (0 : ℝ)..(8 * y), (-u) * Real.exp (-u) * Vfun β (u / y)) =
          ∫ u in (0 : ℝ)..(8 * y), y ^ 2 * ((-u) * Real.exp (-u) * Vfun β (u / y)) := by
        rw [intervalIntegral.integral_const_mul]; field_simp [hy_pos.ne']
      have hsum_int := (intervalIntegral.integral_add (hint_Vfun_0_8y.const_mul (2 * y ^ 2)) (hint_uV.const_mul (y ^ 2))).symm
      have hcongr : (∫ u in (0 : ℝ)..(8 * y), (2 * y ^ 2) * (Real.exp (-u) * Vfun β (u / y)) +
          y ^ 2 * ((-u) * Real.exp (-u) * Vfun β (u / y))) =
          ∫ u in (0 : ℝ)..(8 * y), y ^ 2 * (2 - u) * Real.exp (-u) * Vfun β (u / y) :=
        intervalIntegral.integral_congr fun u _ => by ring
      linarith
    have hsplit_V : (∫ u in (0 : ℝ)..(8 * y), y ^ 2 * (2 - u) * Real.exp (-u) * Vfun β (u / y)) =
        (∫ u in (0 : ℝ)..18, y ^ 2 * (2 - u) * Real.exp (-u) * Vfun β (u / y)) +
        ∫ u in (18 : ℝ)..(8 * y), y ^ 2 * (2 - u) * Real.exp (-u) * Vfun β (u / y) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hint_2uV.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le (by linarith)]; exact ⟨by norm_num, h18_le⟩)))
        (hint_2uV.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le (by linarith)]; exact ⟨by norm_num, h18_le⟩)))).symm
    have hsin_int : IntegrableOn (fun u : ℝ => y ^ 2 * (2 - u) * Real.exp (-u) * Real.sin (u / y)) (Ioi 0) := by
      have hb0 : IntegrableOn (fun u : ℝ => (2 * y ^ 2) * Real.exp (-u) + y ^ 2 * (u * Real.exp (-u))) (Ioi 0) :=
        (((integrableOn_exp_neg_mul_Ioi zero_lt_one).congr_fun (fun u _ => by simp) measurableSet_Ioi).const_mul _).add
          (((integrableOn_pow_exp_neg_mul 1 zero_lt_one).congr_fun (fun u _ => by simp) measurableSet_Ioi).const_mul _)
      have hcontS : Continuous (fun u : ℝ => y ^ 2 * (2 - u) * Real.exp (-u) * Real.sin (u / y)) :=
        (((continuous_const.mul (continuous_const.sub continuous_id)).mul (Real.continuous_exp.comp continuous_neg)).mul
          (Real.continuous_sin.comp (continuous_id.div_const y)))
      refine hb0.mono' hcontS.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hy_pos), abs_of_pos (Real.exp_pos _)]
      have h2u : |2 - u| ≤ 2 + u := by rw [abs_le]; constructor <;> linarith
      have h1 : y ^ 2 * |2 - u| * Real.exp (-u) * |Real.sin (u / y)| ≤ y ^ 2 * (2 + u) * Real.exp (-u) * 1 := by
        have p1 : |2 - u| * Real.exp (-u) ≤ (2 + u) * Real.exp (-u) := mul_le_mul_of_nonneg_right h2u (Real.exp_pos _).le
        have p2 : y ^ 2 * (|2 - u| * Real.exp (-u)) ≤ y ^ 2 * ((2 + u) * Real.exp (-u)) := mul_le_mul_of_nonneg_left p1 (sq_nonneg y)
        have p3 := mul_le_mul p2 (Real.abs_sin_le_one (u / y)) (abs_nonneg _) (by positivity)
        linarith
      linarith
    have hsin_split : (∫ u in Ioi (0 : ℝ), y ^ 2 * (2 - u) * Real.exp (-u) * Real.sin (u / y)) =
        (∫ u in (0 : ℝ)..18, y ^ 2 * (2 - u) * Real.exp (-u) * Real.sin (u / y)) +
        ∫ u in Ioi (18 : ℝ), y ^ 2 * (2 - u) * Real.exp (-u) * Real.sin (u / y) := by
      have hu : Ioi (0 : ℝ) = Ioc 0 18 ∪ Ioi 18 := (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
      rw [hu, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hsin_int.mono_set Ioc_subset_Ioi_self) (hsin_int.mono_set (Ioi_subset_Ioi (by norm_num))),
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 18)]
    have hsub_0_18 : (∫ u in (0 : ℝ)..18, y ^ 2 * (2 - u) * Real.exp (-u) * Vfun β (u / y)) -
        (∫ u in (0 : ℝ)..18, y ^ 2 * (2 - u) * Real.exp (-u) * Real.sin (u / y)) =
        β ^ 2 * y * ∫ u in (0 : ℝ)..18, (2 - u) * u * Real.exp (-u) * dWR β (u / y) := by
      have hiV := hint_2uV.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le (by linarith)]; exact ⟨by norm_num, h18_le⟩))
      have hiS : IntervalIntegrable (fun u : ℝ => y ^ 2 * (2 - u) * Real.exp (-u) * Real.sin (u / y)) volume 0 18 :=
        ((((continuous_const.mul (continuous_const.sub continuous_id)).mul (Real.continuous_exp.comp continuous_neg)).mul
          (Real.continuous_sin.comp (continuous_id.div_const y)))).intervalIntegrable 0 18
      rw [← intervalIntegral.integral_sub hiV hiS, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 18),
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 18)]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      have hpos : 0 < u / y := div_pos hu.1 hy_pos
      calc y ^ 2 * (2 - u) * Real.exp (-u) * Vfun β (u / y) - y ^ 2 * (2 - u) * Real.exp (-u) * Real.sin (u / y)
          = y ^ 2 * (2 - u) * Real.exp (-u) * (Vfun β (u / y) - Real.sin (u / y)) := by ring
        _ = y ^ 2 * (2 - u) * Real.exp (-u) * (β ^ 2 * (u / y) * dWR β (u / y)) := by rw [Vfun_sub_sin_eq hpos]
        _ = β ^ 2 * y * ((2 - u) * u * Real.exp (-u) * dWR β (u / y)) := by field_simp [hy_pos.ne']
    have hsin_val := integral_y2_2subu_exp_sin_Ioi hy_pos
    linarith
  have hy2 := Iv.mem_sq hy
  have hy3 : (Iv.mul (Iv.sq yIv) yIv).mem (y ^ 3) := by
    simpa [pow_succ, pow_two, mul_assoc] using Iv.mem_mul hy2 hy
  have hden_pos : 0 < (Iv.sq (Iv.add Iv.one (Iv.sq yIv))).lo := by
    have h1 : 100000000 ≤ (Iv.add Iv.one (Iv.sq yIv)).lo := by
      have hsq_nn : 0 ≤ (Iv.sq yIv).lo := by
        dsimp only [Iv.sq]; rw [if_pos (by omega : 0 ≤ yIv.lo)]; dsimp only [fdiv, S]
        exact Int.ediv_nonneg (mul_self_nonneg _) (by norm_num)
      dsimp only [Iv.add, Iv.one, S]; omega
    set A := Iv.add Iv.one (Iv.sq yIv)
    dsimp only [Iv.sq]; rw [if_pos (by omega : 0 ≤ A.lo)]; dsimp only [fdiv, S]
    have hmul : 100000000 * 100000000 ≤ A.lo * A.lo :=
      mul_le_mul h1 h1 (by norm_num) (by omega)
    omega
  have hp0 : (Iv.divPos (scaleInt 2 (Iv.mul (Iv.sq yIv) yIv)) (Iv.sq (Iv.add Iv.one (Iv.sq yIv)))).mem
      (2 * y ^ 3 / (1 + y ^ 2) ^ 2) := by
    have h := Iv.mem_divPos (scaleInt_mem (n := 2) (by norm_num) hy3) (Iv.mem_sq (Iv.mem_add Iv.mem_one hy2)) hden_pos
    simpa [Int.cast_ofNat] using h
  have hmain := Iv.mem_add hp0 (Iv.mem_mul (Iv.mem_mul (Iv.mem_sq hb) hy) hsum)
  have hE1 : |y ^ 3 * (2 * EF + y * EFp)| ≤
      y ^ 3 * ((2 * (1 - 1 / Real.pi)⁻¹ + y * (((1 - 1 / Real.pi) ^ 2)⁻¹ + 8 / (1 - 1 / Real.pi))) *
        Real.exp ((2 / Real.pi) * (8 * Real.log 8 + 8) - 8 * y)) := by
    rw [abs_mul, abs_of_pos (pow_pos hy_pos 3)]
    have h1 : |2 * EF + y * EFp| ≤ (2 * CF 8 + y * CFp 8) * Real.exp (-y * 8) := by
      calc |2 * EF + y * EFp| ≤ |2 * EF| + |y * EFp| := abs_add_le _ _
        _ = 2 * |EF| + y * |EFp| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hy_pos]
        _ ≤ 2 * (CF 8 * Real.exp (-y * 8)) + y * (CFp 8 * Real.exp (-y * 8)) :=
            add_le_add (mul_le_mul_of_nonneg_left hEF_bd (by norm_num)) (mul_le_mul_of_nonneg_left hEFp_bd hy_pos.le)
        _ = (2 * CF 8 + y * CFp 8) * Real.exp (-y * 8) := by ring
    have heq : (2 * CF 8 + y * CFp 8) * Real.exp (-y * 8) =
        (2 * (1 - 1 / Real.pi)⁻¹ + y * (((1 - 1 / Real.pi) ^ 2)⁻¹ + 8 / (1 - 1 / Real.pi))) *
          Real.exp ((2 / Real.pi) * (8 * Real.log 8 + 8) - 8 * y) := by
      unfold CF CFp
      have hex : Real.exp ((2 / Real.pi) * (8 * Real.log 8 + 8)) * Real.exp (-y * 8) =
          Real.exp ((2 / Real.pi) * (8 * Real.log 8 + 8) - 8 * y) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [div_eq_mul_inv, one_div]
      linear_combination (2 * (1 - 1 / Real.pi)⁻¹ + y * (((1 - 1 / Real.pi) ^ 2)⁻¹ + 8 / (1 - 1 / Real.pi))) * hex
    rw [heq] at h1
    exact mul_le_mul_of_nonneg_left h1 (pow_nonneg hy_pos.le 3)
  have hE2 := evalRegII_P_tail_bound hy_ge hy_le hβ0 hβ1 hlam_pos
  have hep_mem := Iv.mem_mul hy3 (Iv.mem_mul (Iv.mem_add (scaleInt_mem (n := 2) (by norm_num) hcf8_pref) (Iv.mem_mul hy hcfp8_pref)) heComb)
  have hlam2_pos : 0 < (Iv.sq (Iv.sub Iv.one (Iv.mul (Iv.mul twoOverPiIv log8Iv) (Iv.invPos yIv)))).lo := by
    dsimp only [Iv.sq]; rw [if_pos (by omega : 0 ≤ (Iv.sub Iv.one (Iv.mul (Iv.mul twoOverPiIv log8Iv) (Iv.invPos yIv))).lo)]
    dsimp only [fdiv, S]
    have hmul : 50000000 * 50000000 ≤ (Iv.sub Iv.one (Iv.mul (Iv.mul twoOverPiIv log8Iv) (Iv.invPos yIv))).lo *
        (Iv.sub Iv.one (Iv.mul (Iv.mul twoOverPiIv log8Iv) (Iv.invPos yIv))).lo :=
      mul_le_mul hlam_ge50 hlam_ge50 (by norm_num) (by omega)
    omega
  have htp_mem := Iv.mem_mul hy2 (Iv.mem_add (scaleInt_mem (n := 19) (by norm_num) heNeg18)
    (Iv.mem_mul (Iv.mem_add (Iv.mem_divPos (Iv.mem_ofInt 18) hlam_mem hlamIv_pos)
      (Iv.mem_invPos (Iv.mem_sq hlam_mem) hlam2_pos)) heLamM))
  refine Iv.mem_pad hmain ?_
  rw [hP_eq, add_sub_cancel_left]
  set E1R : ℝ := y ^ 3 * ((2 * (1 - 1 / Real.pi)⁻¹ + y * (((1 - 1 / Real.pi) ^ 2)⁻¹ + 8 / (1 - 1 / Real.pi))) *
        Real.exp ((2 / Real.pi) * (8 * Real.log 8 + 8) - 8 * y))
  set E2R : ℝ := y ^ 2 * (19 * Real.exp (-18) + (18 / lam + (lam ^ 2)⁻¹) * Real.exp (-lam * 18))
  have htot : |(∫ u in (18 : ℝ)..(8 * y), y ^ 2 * (2 - u) * Real.exp (-u) * Vfun β (u / y)) -
      (∫ u in Ioi (18 : ℝ), y ^ 2 * (2 - u) * Real.exp (-u) * Real.sin (u / y)) +
      y ^ 3 * (2 * EF + y * EFp)| ≤ E1R + E2R := by
    linarith [abs_add_le ((∫ u in (18 : ℝ)..(8 * y), y ^ 2 * (2 - u) * Real.exp (-u) * Vfun β (u / y)) -
      ∫ u in Ioi (18 : ℝ), y ^ 2 * (2 - u) * Real.exp (-u) * Real.sin (u / y)) (y ^ 3 * (2 * EF + y * EFp))]
  refine htot.trans ?_
  have h1 : E1R ≤ ((max 0 (Iv.mul (Iv.mul (Iv.sq yIv) yIv) (Iv.mul (Iv.add (scaleInt 2 cf8PrefIv) (Iv.mul yIv cfp8PrefIv))
      (expIvFast (Iv.sub expH8ArgIv (scaleInt 8 yIv))))).hi : ℤ) : ℝ) / SR := by
    have h := hep_mem.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_right (0 : ℤ) _)) SR_pos.le)
    simpa [E1R, Int.cast_ofNat] using h
  have h2 : E2R ≤ ((max 0 (Iv.mul (Iv.sq yIv) (Iv.add (scaleInt 19 eNeg18Iv)
      (Iv.mul (Iv.add (Iv.divPos (Iv.ofInt 18) (Iv.sub Iv.one (Iv.mul (Iv.mul twoOverPiIv log8Iv) (Iv.invPos yIv))))
        (Iv.invPos (Iv.sq (Iv.sub Iv.one (Iv.mul (Iv.mul twoOverPiIv log8Iv) (Iv.invPos yIv))))))
        (expIvFast (scaleInt 18 (Iv.neg (Iv.sub Iv.one (Iv.mul (Iv.mul twoOverPiIv log8Iv) (Iv.invPos yIv))))))))).hi : ℤ) : ℝ) / SR := by
    have h := htp_mem.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_right (0 : ℤ) _)) SR_pos.le)
    simpa [E2R, Int.cast_ofNat] using h
  rw [Int.cast_add, add_div]; exact add_le_add h1 h2

lemma evalRegIIBox_mem {pts : List ℤ} (hvalid : uGridValid pts = true)
    (hhead : pts.head? = some 0) (hlast : pts.getLast? = some (18 * S))
    {yIv bIv : Iv} {y β : ℝ} (hy : yIv.mem y) (hb : bIv.mem β)
    (hy_lo : 325000000 ≤ yIv.lo) (hy_hi : yIv.hi ≤ 1100000000)
    (hb_lo : 0 ≤ bIv.lo) (hb_hi : bIv.hi ≤ S) (needH needP : Bool) :
    let res := evalRegIIBox (mkUPanels pts) yIv bIv needH needP
    (needH = true → res.1.mem (hfun β y)) ∧
    (needP = true → res.2.mem (y ^ 3 * Phi β y)) := by
  constructor
  · intro h; subst h; exact evalRegIIBox_H_mem hvalid hhead hlast hy hb hy_lo hy_hi hb_lo hb_hi needP
  · intro h; subst h; exact evalRegIIBox_P_mem hvalid hhead hlast hy hb hy_lo hy_hi hb_lo hb_hi needH

/-! ### Section 4.3: Pure Analytic Filon Interpolation & 2D Taylor Lemmas -/

/-- Linear interpolant of `g` on `[a, b]`. -/
noncomputable def linInterp (g : ℝ → ℝ) (a b t : ℝ) : ℝ :=
  g a * ((b - t) / (b - a)) + g b * ((t - a) / (b - a))

/-- Standard 2nd-order remainder bound for linear interpolation on `[a, b]`:
    `|g t - L t| ≤ (1/2) * M * (t - a) * (b - t)` whenever `|g''| ≤ M` on `[a, b]`. -/
lemma linear_interp_err {g g' g'' : ℝ → ℝ} {a b M : ℝ} (hab : a < b) (_hM : 0 ≤ M)
    (hd1 : ∀ s ∈ Icc a b, HasDerivAt g (g' s) s)
    (hd2 : ∀ s ∈ Icc a b, HasDerivAt g' (g'' s) s)
    (hbd : ∀ s ∈ Icc a b, |g'' s| ≤ M)
    {t : ℝ} (ht : t ∈ Icc a b) :
    |g t - linInterp g a b t| ≤ (1 / 2) * M * (t - a) * (b - t) := by
  rcases eq_or_lt_of_le ht.1 with rfl | hta
  · simp [linInterp, sub_ne_zero.mpr hab.ne']
  rcases eq_or_lt_of_le ht.2 with rfl | htb
  · simp [linInterp, sub_ne_zero.mpr hab.ne']
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  set D : ℝ := (t - a) * (b - t)
  have hD_pos : 0 < D := mul_pos (sub_pos.mpr hta) (sub_pos.mpr htb)
  set C : ℝ := (g t - linInterp g a b t) / D
  set φ : ℝ → ℝ := fun s => g s - linInterp g a b s - C * ((s - a) * (b - s))
  have hφa : φ a = 0 := by dsimp only [φ, linInterp]; field_simp [hba]; ring
  have hφb : φ b = 0 := by dsimp only [φ, linInterp]; field_simp [hba]; ring
  have hφt : φ t = 0 := by dsimp only [φ, C, D]; field_simp [hD_pos.ne']; ring
  set L' : ℝ := (g b - g a) / (b - a)
  have hφ' : ∀ s ∈ Icc a b, HasDerivAt φ (g' s - L' - C * (a + b - 2 * s)) s := by
    intro s hs
    have hL : HasDerivAt (fun x => linInterp g a b x) L' s := by
      unfold linInterp
      have h1 : HasDerivAt (fun x => (b - x) / (b - a)) (-1 / (b - a)) s :=
        (((hasDerivAt_const s b).sub (hasDerivAt_id s)).div_const (b - a)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun x => (x - a) / (b - a)) (1 / (b - a)) s :=
        (((hasDerivAt_id s).sub_const a).div_const (b - a)).congr_deriv (by ring)
      refine ((h1.const_mul (g a)).add (h2.const_mul (g b))).congr_deriv ?_
      dsimp only [L']; field_simp [hba]; ring
    have hq : HasDerivAt (fun x => C * ((x - a) * (b - x))) (C * (a + b - 2 * s)) s := by
      have h1 := ((hasDerivAt_id s).sub_const a).mul ((hasDerivAt_const s b).sub (hasDerivAt_id s))
      exact (h1.const_mul C).congr_deriv (by simp only [Pi.sub_apply, id_eq]; ring)
    exact ((hd1 s hs).sub hL).sub hq
  have hφ'' : ∀ s ∈ Icc a b, HasDerivAt (fun x => g' x - L' - C * (a + b - 2 * x)) (g'' s + 2 * C) s := by
    intro s hs
    have h1 : HasDerivAt (fun x => C * (a + b - 2 * x)) (-2 * C) s := by
      have hx : HasDerivAt (fun x => a + b - 2 * x) (-2) s :=
        ((hasDerivAt_const s (a + b)).sub ((hasDerivAt_id s).const_mul 2)).congr_deriv (by ring)
      exact (hx.const_mul C).congr_deriv (by ring)
    exact (((hd2 s hs).sub_const L').sub h1).congr_deriv (by ring)
  have hcont_φ : ContinuousOn φ (Icc a b) := fun s hs => (hφ' s hs).continuousAt.continuousWithinAt
  have hcont_φ' : ContinuousOn (fun x => g' x - L' - C * (a + b - 2 * x)) (Icc a b) :=
    fun s hs => (hφ'' s hs).continuousAt.continuousWithinAt
  obtain ⟨c1, hc1, hdc1⟩ := exists_hasDerivAt_eq_zero hta
    (hcont_φ.mono (Icc_subset_Icc_right htb.le)) (by rw [hφa, hφt])
    (fun s hs => hφ' s ⟨hs.1.le, hs.2.le.trans htb.le⟩)
  obtain ⟨c2, hc2, hdc2⟩ := exists_hasDerivAt_eq_zero htb
    (hcont_φ.mono (Icc_subset_Icc_left hta.le)) (by rw [hφt, hφb])
    (fun s hs => hφ' s ⟨hta.le.trans hs.1.le, hs.2.le⟩)
  have hc12 : c1 < c2 := lt_trans hc1.2 hc2.1
  obtain ⟨ξ, hξ, hdξ⟩ := exists_hasDerivAt_eq_zero hc12
    (hcont_φ'.mono (Icc_subset_Icc (hc1.1.le) (hc2.2.le))) (by rw [hdc1, hdc2])
    (fun s hs => hφ'' s ⟨hc1.1.le.trans hs.1.le, hs.2.le.trans hc2.2.le⟩)
  have hξ_mem : ξ ∈ Icc a b := ⟨hc1.1.le.trans hξ.1.le, hξ.2.le.trans hc2.2.le⟩
  have hC_eq : |C| = |g'' ξ| / 2 := by
    have : C = -(g'' ξ) / 2 := by linarith
    rw [this, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hC_le : |C| ≤ M / 2 := by rw [hC_eq]; linarith [hbd ξ hξ_mem]
  have heq : |g t - linInterp g a b t| = |C| * D := by
    dsimp only [C]; rw [abs_div, abs_of_pos hD_pos, div_mul_cancel₀ _ hD_pos.ne']
  rw [heq]
  calc |C| * D ≤ (M / 2) * D := mul_le_mul_of_nonneg_right hC_le hD_pos.le
    _ = (1 / 2) * M * (t - a) * (b - t) := by dsimp only [D]; ring

/-- Exact Piecewise-Linear Filon integral identity on a single panel `[a, b]`. -/
lemma filon_panel_eq {K J1 J2 g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hJ1 : ∀ s ∈ uIcc a b, HasDerivAt J1 (K s) s)
    (hJ2 : ∀ s ∈ uIcc a b, HasDerivAt J2 (J1 s) s)
    (hK : ContinuousOn K (uIcc a b)) :
    (∫ t in a..b, K t * linInterp g a b t) =
      g b * J1 b - g a * J1 a - (g b - g a) * ((J2 b - J2 a) / (b - a)) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  set L' : ℝ := (g b - g a) / (b - a)
  have hd : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s => J1 s * linInterp g a b s - J2 s * L') (K t * linInterp g a b t) t := by
    intro t ht
    have hL : HasDerivAt (fun s => linInterp g a b s) L' t := by
      unfold linInterp
      have h1 : HasDerivAt (fun x => (b - x) / (b - a)) (-1 / (b - a)) t :=
        (((hasDerivAt_const t b).sub (hasDerivAt_id t)).div_const (b - a)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun x => (x - a) / (b - a)) (1 / (b - a)) t :=
        (((hasDerivAt_id t).sub_const a).div_const (b - a)).congr_deriv (by ring)
      refine ((h1.const_mul (g a)).add (h2.const_mul (g b))).congr_deriv ?_
      dsimp only [L']; field_simp [hba]; ring
    exact (((hJ1 t ht).mul hL).sub ((hJ2 t ht).mul_const L')).congr_deriv (by ring)
  have hcontL : ContinuousOn (fun t => linInterp g a b t) (uIcc a b) := by
    unfold linInterp; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hK.mul hcontL).intervalIntegrable (μ := volume))]
  have hLa : linInterp g a b a = g a := by unfold linInterp; field_simp [hba]; ring
  have hLb : linInterp g a b b = g b := by unfold linInterp; field_simp [hba]; ring
  rw [hLa, hLb]; dsimp only [L']; ring

/-- 2D 2nd-order Taylor remainder along the segment from `(yc, bc)` to `(y, b)`. -/
lemma taylor2D_bound {f fy fb fyy fyb fbb : ℝ → ℝ → ℝ}
    {ya yb ba bb yc bc Myy Myb Mbb : ℝ}
    (hyc : yc ∈ Icc ya yb) (hbc : bc ∈ Icc ba bb)
    (hf1 : ∀ y ∈ Icc ya yb, ∀ b ∈ Icc ba bb,
      HasDerivAt (fun u => f u b) (fy y b) y ∧ HasDerivAt (fun v => f y v) (fb y b) b)
    (_hfy_cont : ContinuousOn (fun p : ℝ × ℝ => fy p.1 p.2) (Icc ya yb ×ˢ Icc ba bb))
    (_hfb_cont : ContinuousOn (fun p : ℝ × ℝ => fb p.1 p.2) (Icc ya yb ×ˢ Icc ba bb))
    (hf2 : ∀ y ∈ Icc ya yb, ∀ b ∈ Icc ba bb,
      HasDerivAt (fun u => fy u b) (fyy y b) y ∧
      HasDerivAt (fun v => fy y v) (fyb y b) b ∧
      HasDerivAt (fun u => fb u b) (fyb y b) y ∧
      HasDerivAt (fun v => fb y v) (fbb y b) b)
    (hf2_cont : ContinuousOn (fun p : ℝ × ℝ => fyy p.1 p.2) (Icc ya yb ×ˢ Icc ba bb) ∧
      ContinuousOn (fun p : ℝ × ℝ => fyb p.1 p.2) (Icc ya yb ×ˢ Icc ba bb) ∧
      ContinuousOn (fun p : ℝ × ℝ => fbb p.1 p.2) (Icc ya yb ×ˢ Icc ba bb))
    (hbd : ∀ y ∈ Icc ya yb, ∀ b ∈ Icc ba bb,
      |fyy y b| ≤ Myy ∧ |fyb y b| ≤ Myb ∧ |fbb y b| ≤ Mbb)
    {y b : ℝ} (hy : y ∈ Icc ya yb) (hb : b ∈ Icc ba bb) :
    |f y b - (f yc bc + (y - yc) * fy yc bc + (b - bc) * fb yc bc)| ≤
      (1 / 2) * Myy * (y - yc) ^ 2 + Myb * |y - yc| * |b - bc| + (1 / 2) * Mbb * (b - bc) ^ 2 := by
  -- Use 1D path γ(s) = (yc + s*dy, bc + s*db) for s ∈ [0, 1]!
  -- Even simpler (zero 2D chain rule needed!): telescope in 2 coordinate steps:
  -- f(y, b) - f(yc, bc) = (f(y, b) - f(yc, b)) + (f(yc, b) - f(yc, bc))
  --   and fy(yc, b) - fy(yc, bc) = ∫_{bc}^b fyb(yc, v) dv!
  -- Check:
  -- 1) g1(u) = f(u, b) - f(yc, b) - (u - yc) * fy(yc, b):
  --    |f(y, b) - f(yc, b) - (y - yc) * fy(yc, b)| ≤ (1/2) * Myy * (y - yc)^2!
  -- 2) |fy(yc, b) - fy(yc, bc)| ≤ Myb * |b - bc|, so |(y - yc) * (fy(yc, b) - fy(yc, bc))| ≤ Myb * |y - yc| * |b - bc|!
  -- 3) |f(yc, b) - f(yc, bc) - (b - bc) * fb(yc, bc)| ≤ (1/2) * Mbb * (b - bc)^2!
  -- ADD THE THREE BY TRIANGLE INEQUALITY! ZERO 2D CHAIN RULE!!
  have h1D_taylor : ∀ (g g' g'' : ℝ → ℝ) (x0 x M lo hi : ℝ),
      x0 ∈ Icc lo hi → x ∈ Icc lo hi →
      (∀ u ∈ Icc lo hi, HasDerivAt g (g' u) u) →
      (∀ u ∈ Icc lo hi, HasDerivAt g' (g'' u) u) →
      ContinuousOn g'' (Icc lo hi) →
      (∀ u ∈ Icc lo hi, |g'' u| ≤ M) →
      |g x - (g x0 + (x - x0) * g' x0)| ≤ (1 / 2) * M * (x - x0) ^ 2 := by
    intro g g' g'' x0 x M lo hi hx0 hx hg1 hg2 hg''c hgbd
    set R : ℝ → ℝ := fun u => g (x0 + u) - (g x0 + u * g' x0)
    set R' : ℝ → ℝ := fun u => g' (x0 + u) - g' x0
    have hsub : ∀ u, |u| ≤ |x - x0| → (u ∈ uIcc 0 (x - x0)) → x0 + u ∈ Icc lo hi := by
      intro u _ hu
      rw [Set.mem_uIcc] at hu
      rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith [hx0.1, hx.1], by linarith [hx0.2, hx.2]⟩
    have hR' : ∀ u ∈ uIcc 0 (x - x0), |R' u| ≤ M * |u| := by
      intro u hu
      have hmem : x0 + u ∈ Icc lo hi := hsub u (by rw [Set.mem_uIcc] at hu; rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;> constructor <;> linarith [le_abs_self (x - x0), neg_le_abs (x - x0)]) hu
      have hseg : uIcc x0 (x0 + u) ⊆ Icc lo hi := by
        intro s hs; rw [Set.mem_uIcc] at hs
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith [hx0.1, hmem.1], by linarith [hx0.2, hmem.2]⟩
      have hftc : g' (x0 + u) - g' x0 = ∫ s in x0..(x0 + u), g'' s :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hg2 s (hseg hs))
          ((hg''c.mono hseg).intervalIntegrable (μ := volume))).symm
      dsimp only [R']; rw [hftc]
      rcases le_or_gt 0 u with hu0 | hu0
      · have hle : x0 ≤ x0 + u := by linarith
        calc |∫ s in x0..(x0 + u), g'' s|
            ≤ ∫ s in x0..(x0 + u), |g'' s| := intervalIntegral.abs_integral_le_integral_abs hle
          _ ≤ ∫ s in x0..(x0 + u), M := intervalIntegral.integral_mono_on hle
                ((hg''c.mono hseg).abs.intervalIntegrable (μ := volume)) intervalIntegrable_const
                fun s hs => hgbd s (hseg (by rw [uIcc_of_le hle]; exact hs))
          _ = M * |u| := by simp [intervalIntegral.integral_const, abs_of_nonneg hu0]; ring
      · have hle : x0 + u ≤ x0 := by linarith
        rw [intervalIntegral.integral_symm, abs_neg]
        calc |∫ s in (x0 + u)..x0, g'' s|
            ≤ ∫ s in (x0 + u)..x0, |g'' s| := intervalIntegral.abs_integral_le_integral_abs hle
          _ ≤ ∫ s in (x0 + u)..x0, M := intervalIntegral.integral_mono_on hle
                ((hg''c.mono (by rwa [uIcc_comm])).abs.intervalIntegrable (μ := volume)) intervalIntegrable_const
                fun s hs => hgbd s (hseg (by rw [uIcc_of_ge hle]; exact hs))
          _ = M * |u| := by simp [intervalIntegral.integral_const, abs_of_neg hu0]; ring
    have hR_deriv : ∀ u ∈ uIcc 0 (x - x0), HasDerivAt R (R' u) u := by
      intro u hu
      have hmem := hsub u (by rw [Set.mem_uIcc] at hu; rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;> constructor <;> linarith [le_abs_self (x - x0), neg_le_abs (x - x0)]) hu
      have h1 : HasDerivAt (fun s => g (x0 + s)) (g' (x0 + u)) u := by
        have hc : HasDerivAt (g ∘ fun s => x0 + s) (g' (x0 + u) * 1) u :=
          (hg1 (x0 + u) hmem).comp u ((hasDerivAt_id u).const_add x0)
        simpa [Function.comp_def] using hc
      have h2 : HasDerivAt (fun s => g x0 + s * g' x0) (g' x0) u := by
        simpa using ((hasDerivAt_id u).mul_const (g' x0)).const_add (g x0)
      exact h1.sub h2
    have hR'_cont : ContinuousOn R' (uIcc 0 (x - x0)) := by
      intro u hu
      have hmem := hsub u (by rw [Set.mem_uIcc] at hu; rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;> constructor <;> linarith [le_abs_self (x - x0), neg_le_abs (x - x0)]) hu
      exact (((hg2 (x0 + u) hmem).continuousAt.comp (continuousAt_const.add continuousAt_id)).sub continuousAt_const).continuousWithinAt
    have hftcR : R (x - x0) = ∫ u in (0 : ℝ)..(x - x0), R' u := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hR_deriv (hR'_cont.intervalIntegrable (μ := volume))]
      simp [R]
    have hRx : R (x - x0) = g x - (g x0 + (x - x0) * g' x0) := by dsimp only [R]; ring_nf
    rw [← hRx, hftcR]
    rcases le_or_gt 0 (x - x0) with hd0 | hd0
    · calc |∫ u in (0 : ℝ)..(x - x0), R' u|
          ≤ ∫ u in (0 : ℝ)..(x - x0), |R' u| := intervalIntegral.abs_integral_le_integral_abs hd0
        _ ≤ ∫ u in (0 : ℝ)..(x - x0), M * u := intervalIntegral.integral_mono_on hd0
              (hR'_cont.abs.intervalIntegrable (μ := volume))
              ((by fun_prop : Continuous fun u => M * u).intervalIntegrable (μ := volume) _ _)
              fun u hu => by simpa [abs_of_nonneg hu.1] using hR' u (by rw [uIcc_of_le hd0]; exact hu)
        _ = (1 / 2) * M * (x - x0) ^ 2 := by
            rw [intervalIntegral.integral_const_mul, integral_id]; ring
    · rw [intervalIntegral.integral_symm, abs_neg]
      calc |∫ u in (x - x0)..(0 : ℝ), R' u|
          ≤ ∫ u in (x - x0)..(0 : ℝ), |R' u| := intervalIntegral.abs_integral_le_integral_abs hd0.le
        _ ≤ ∫ u in (x - x0)..(0 : ℝ), M * (-u) := intervalIntegral.integral_mono_on hd0.le
              ((hR'_cont.mono (by rw [uIcc_comm])).abs.intervalIntegrable (μ := volume))
              ((by fun_prop : Continuous fun u => M * (-u)).intervalIntegrable (μ := volume) _ _)
              fun u hu => by simpa [abs_of_nonpos hu.2] using hR' u (by rw [uIcc_of_ge hd0.le]; exact hu)
        _ = (1 / 2) * M * (x - x0) ^ 2 := by
            have hd : ∀ u ∈ uIcc (x - x0) (0 : ℝ), HasDerivAt (fun s => -(1 / 2) * M * s ^ 2) (M * (-u)) u := by
              intro u _; exact ((hasDerivAt_pow 2 u).const_mul (-(1 / 2) * M)).congr_deriv (by ring)
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
              ((by fun_prop : Continuous fun u => M * (-u)).intervalIntegrable (μ := volume) _ _)]
            ring
  -- Step 1: y-Taylor at fixed b
  have hstep1 : |f y b - (f yc b + (y - yc) * fy yc b)| ≤ (1 / 2) * Myy * (y - yc) ^ 2 :=
    h1D_taylor (fun u => f u b) (fun u => fy u b) (fun u => fyy u b) yc y Myy
      ya yb hyc hy (fun u hu => (hf1 u hu b hb).1) (fun u hu => (hf2 u hu b hb).1)
      (hf2_cont.1.comp (continuous_id.prodMk continuous_const).continuousOn (fun u hu => ⟨hu, hb⟩))
      (fun u hu => (hbd u hu b hb).1)
  -- Step 2: |fy yc b - fy yc bc| ≤ Myb * |b - bc|
  have hstep2 : |(y - yc) * (fy yc b - fy yc bc)| ≤ Myb * |y - yc| * |b - bc| := by
    have hseg : uIcc bc b ⊆ Icc ba bb := by
      intro v hv; rw [Set.mem_uIcc] at hv
      rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith [hbc.1, hb.1], by linarith [hbc.2, hb.2]⟩
    have hcont_yb : ContinuousOn (fun v => fyb yc v) (Icc ba bb) :=
      hf2_cont.2.1.comp (continuous_const.prodMk continuous_id).continuousOn (fun v hv => ⟨hyc, hv⟩)
    have hftc : fy yc b - fy yc bc = ∫ v in bc..b, fyb yc v :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v hv => (hf2 yc hyc v (hseg hv)).2.1)
        ((hcont_yb.mono hseg).intervalIntegrable (μ := volume))).symm
    have hdiff : |fy yc b - fy yc bc| ≤ Myb * |b - bc| := by
      rw [hftc]
      rcases le_or_gt bc b with hle | hlt
      · calc |∫ v in bc..b, fyb yc v|
            ≤ ∫ v in bc..b, |fyb yc v| := intervalIntegral.abs_integral_le_integral_abs hle
          _ ≤ ∫ v in bc..b, Myb := intervalIntegral.integral_mono_on hle
                ((hcont_yb.mono hseg).abs.intervalIntegrable (μ := volume)) intervalIntegrable_const
                fun v hv => (hbd yc hyc v (hseg (by rw [uIcc_of_le hle]; exact hv))).2.1
          _ = Myb * |b - bc| := by simp [intervalIntegral.integral_const, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
      · rw [intervalIntegral.integral_symm, abs_neg]
        calc |∫ v in b..bc, fyb yc v|
            ≤ ∫ v in b..bc, |fyb yc v| := intervalIntegral.abs_integral_le_integral_abs hlt.le
          _ ≤ ∫ v in b..bc, Myb := intervalIntegral.integral_mono_on hlt.le
                ((hcont_yb.mono (by rwa [uIcc_comm])).abs.intervalIntegrable (μ := volume)) intervalIntegrable_const
                fun v hv => (hbd yc hyc v (hseg (by rw [uIcc_of_ge hlt.le]; exact hv))).2.1
          _ = Myb * |b - bc| := by
              rw [intervalIntegral.integral_const, smul_eq_mul, abs_of_neg (sub_neg.mpr hlt)]; ring
    rw [abs_mul]
    calc |y - yc| * |fy yc b - fy yc bc| ≤ |y - yc| * (Myb * |b - bc|) :=
          mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
      _ = Myb * |y - yc| * |b - bc| := by ring
  -- Step 3: b-Taylor at fixed yc
  have hstep3 : |f yc b - (f yc bc + (b - bc) * fb yc bc)| ≤ (1 / 2) * Mbb * (b - bc) ^ 2 :=
    h1D_taylor (fun v => f yc v) (fun v => fb yc v) (fun v => fbb yc v) bc b Mbb
      ba bb hbc hb (fun v hv => (hf1 yc hyc v hv).2) (fun v hv => (hf2 yc hyc v hv).2.2.2)
      (hf2_cont.2.2.comp (continuous_const.prodMk continuous_id).continuousOn (fun v hv => ⟨hyc, hv⟩))
      (fun v hv => (hbd yc hyc v hv).2.2)
  have hsplit : f y b - (f yc bc + (y - yc) * fy yc bc + (b - bc) * fb yc bc) =
      (f y b - (f yc b + (y - yc) * fy yc b)) +
      (y - yc) * (fy yc b - fy yc bc) +
      (f yc b - (f yc bc + (b - bc) * fb yc bc)) := by ring
  rw [hsplit]
  calc |(f y b - (f yc b + (y - yc) * fy yc b)) + (y - yc) * (fy yc b - fy yc bc) +
          (f yc b - (f yc bc + (b - bc) * fb yc bc))|
      ≤ |(f y b - (f yc b + (y - yc) * fy yc b)) + (y - yc) * (fy yc b - fy yc bc)| +
          |f yc b - (f yc bc + (b - bc) * fb yc bc)| := abs_add_le _ _
    _ ≤ |f y b - (f yc b + (y - yc) * fy yc b)| + |(y - yc) * (fy yc b - fy yc bc)| +
          |f yc b - (f yc bc + (b - bc) * fb yc bc)| := by linarith [abs_add_le (f y b - (f yc b + (y - yc) * fy yc b)) ((y - yc) * (fy yc b - fy yc bc))]
    _ ≤ (1 / 2) * Myy * (y - yc) ^ 2 + Myb * |y - yc| * |b - bc| + (1 / 2) * Mbb * (b - bc) ^ 2 := by
        linarith

/-! ### Final Region II Theorems (from `certR2_*_ok`) -/

theorem regII_325_8 {β y : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (13 / 4 : ℝ) 8) :
    0 ≤ Phi β y := by
  have hP : 0 ≤ y ^ 3 * Phi β y := by
    have hsound : ∀ yIv bIv, predR2_325_8 yIv bIv = true →
        325000000 ≤ yIv.lo → yIv.hi ≤ 800000000 → 0 ≤ bIv.lo → bIv.hi ≤ S →
        ∀ y' b', yIv.mem y' → bIv.mem b' → 0 ≤ y' ^ 3 * Phi b' y' := by
      intro yIv bIv hok hy1 hy2 hb1 hb2 y' b' hy' hb'
      dsimp only [predR2_325_8] at hok; rw [decide_eq_true_eq] at hok
      have hm := (evalRegIIBox_mem uPts38_valid.1 uPts38_valid.2.1 uPts38_valid.2.2
        hy' hb' hy1 (by omega) hb1 hb2 false true).2 rfl
      exact (div_nonneg (int_cast_nn hok) SR_pos.le).trans hm.1
    -- Wrap checkCover2D with bounds tracking
    have hcov : ∀ (t : Cover2D) (ya yb ba bb : ℤ),
        325000000 ≤ ya → yb ≤ 800000000 → 0 ≤ ba → bb ≤ S →
        checkCover2D predR2_325_8 t ya yb ba bb = true →
        ∀ y' b', (⟨ya, yb⟩ : Iv).mem y' → (⟨ba, bb⟩ : Iv).mem b' → 0 ≤ y' ^ 3 * Phi b' y' := by
      intro t
      induction t with
      | leaf => intro ya yb ba bb h1 h2 h3 h4 hok y' b' hy' hb'; exact hsound _ _ hok h1 h2 h3 h4 y' b' hy' hb'
      | splitY ym l r ihl ihr =>
        intro ya yb ba bb h1 h2 h3 h4 hok y' b' hy' hb'
        simp only [checkCover2D, Bool.and_eq_true, decide_eq_true_eq] at hok
        rcases le_total y' ((ym : ℝ) / SR) with hle | hge
        · exact ihl ya ym ba bb h1 (hok.1.1.2.trans h2) h3 h4 hok.1.2 y' b' ⟨hy'.1, hle⟩ hb'
        · exact ihr ym yb ba bb (h1.trans hok.1.1.1) h2 h3 h4 hok.2 y' b' ⟨hge, hy'.2⟩ hb'
      | splitB bm l r ihl ihr =>
        intro ya yb ba bb h1 h2 h3 h4 hok y' b' hy' hb'
        simp only [checkCover2D, Bool.and_eq_true, decide_eq_true_eq] at hok
        rcases le_total b' ((bm : ℝ) / SR) with hle | hge
        · exact ihl ya yb ba bm h1 h2 h3 (hok.1.1.2.trans h4) hok.1.2 y' b' hy' ⟨hb'.1, hle⟩
        · exact ihr ya yb bm bb h1 h2 (h3.trans hok.1.1.1) h4 hok.2 y' b' hy' ⟨hge, hb'.2⟩
    exact hcov treeR2_325_8 325000000 800000000 0 S le_rfl le_rfl le_rfl le_rfl certR2_325_8_ok y β
      ⟨by norm_num [SR, S]; linarith [hy.1], by norm_num [SR, S]; linarith [hy.2]⟩
      ⟨by norm_num [SR, S]; linarith [hβ.1], by norm_num [SR, S]; linarith [hβ.2]⟩
  have hy3 : 0 < y ^ 3 := pow_pos (by linarith [hy.1]) 3
  nlinarith

theorem regII_8_11 {β y : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (8 : ℝ) 11) :
    39 / 40 ≤ hfun β y ∧ 1 - 2 / y ^ 2 ≤ hfun β y ∧ hfun β y ≤ 6 / 5 ∧
    -(2 * (2 / Real.pi) * Real.log (y / 5)) ≤ y ^ 3 * Phi β y := by
  have hcov : ∀ (t : Cover2D) (ya yb ba bb : ℤ),
      800000000 ≤ ya → yb ≤ 1100000000 → 0 ≤ ba → bb ≤ S →
      checkCover2D predR2_8_11 t ya yb ba bb = true →
      ∀ y' b', (⟨ya, yb⟩ : Iv).mem y' → (⟨ba, bb⟩ : Iv).mem b' →
        39 / 40 ≤ hfun b' y' ∧ 1 - 2 / y' ^ 2 ≤ hfun b' y' ∧ hfun b' y' ≤ 6 / 5 ∧
        -(2 * (2 / Real.pi) * Real.log (y' / 5)) ≤ y' ^ 3 * Phi b' y' := by
    intro t
    induction t with
    | leaf =>
      intro ya yb ba bb h1 h2 h3 h4 hok y' b' hy' hb'
      dsimp only [checkCover2D, predR2_8_11] at hok; rw [decide_eq_true_eq] at hok
      have hm := evalRegIIBox_mem uPts38_valid.1 uPts38_valid.2.1 uPts38_valid.2.2
        hy' hb' (by dsimp only; omega) h2 h3 h4 true true
      have hh := hm.1 rfl
      have hp := hm.2 rfl
      have hsq_pos : 0 < (Iv.sq ⟨ya, yb⟩).lo := by
        dsimp only [Iv.sq]; rw [if_pos (by omega : 0 ≤ ya)]; dsimp only [fdiv, S]
        have : 800000000 * 800000000 ≤ ya * ya := mul_le_mul h1 h1 (by norm_num) (by omega)
        omega
      have hlbH : (Iv.sub Iv.one (Iv.divPos (Iv.ofInt 2) (Iv.sq ⟨ya, yb⟩))).mem (1 - 2 / y' ^ 2) := by
        simpa using Iv.mem_sub Iv.mem_one (Iv.mem_divPos (Iv.mem_ofInt 2) (Iv.mem_sq hy') hsq_pos)
      have hdiv5_pos : 0 < (divPosInt ⟨ya, yb⟩ 5).lo := by
        dsimp only [divPosInt]; rw [fdivN_eq ya (by norm_num)]; dsimp only [fdiv]; omega
      have hlog5 : (logIvFast (divPosInt ⟨ya, yb⟩ 5)).mem (Real.log (y' / 5)) := by
        have h := logIvFast_mem (divPosInt_mem hy' (d := 5) (by norm_num)) hdiv5_pos
        simpa using h
      have hrhsP : (Iv.neg (Iv.mul (scaleInt 2 twoOverPiIv) (logIvFast (divPosInt ⟨ya, yb⟩ 5)))).mem
          (-(2 * (2 / Real.pi) * Real.log (y' / 5))) := by
        have h := Iv.mem_neg (Iv.mem_mul (scaleInt_mem (n := 2) (by norm_num) twoOverPiIv_mem) hlog5)
        simpa [mul_assoc, Int.cast_ofNat] using h
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hle : (39 / 40 : ℝ) ≤ ((evalRegIIBox uPanels38 ⟨ya, yb⟩ ⟨ba, bb⟩ true true).1.lo : ℝ) / SR := by
          rw [le_div_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast hok.1
        exact hle.trans hh.1
      · exact hlbH.2.trans ((div_le_div_of_nonneg_right (Int.cast_le.mpr hok.2.1) SR_pos.le).trans hh.1)
      · have hle : ((evalRegIIBox uPanels38 ⟨ya, yb⟩ ⟨ba, bb⟩ true true).1.hi : ℝ) / SR ≤ 6 / 5 := by
          rw [div_le_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast hok.2.2.1
        exact hh.2.trans hle
      · exact hrhsP.2.trans ((div_le_div_of_nonneg_right (Int.cast_le.mpr hok.2.2.2) SR_pos.le).trans hp.1)
    | splitY ym l r ihl ihr =>
      intro ya yb ba bb h1 h2 h3 h4 hok y' b' hy' hb'
      simp only [checkCover2D, Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases le_total y' ((ym : ℝ) / SR) with hle | hge
      · exact ihl ya ym ba bb h1 (hok.1.1.2.trans h2) h3 h4 hok.1.2 y' b' ⟨hy'.1, hle⟩ hb'
      · exact ihr ym yb ba bb (h1.trans hok.1.1.1) h2 h3 h4 hok.2 y' b' ⟨hge, hy'.2⟩ hb'
    | splitB bm l r ihl ihr =>
      intro ya yb ba bb h1 h2 h3 h4 hok y' b' hy' hb'
      simp only [checkCover2D, Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases le_total b' ((bm : ℝ) / SR) with hle | hge
      · exact ihl ya yb ba bm h1 h2 h3 (hok.1.1.2.trans h4) hok.1.2 y' b' hy' ⟨hb'.1, hle⟩
      · exact ihr ya yb bm bb h1 h2 (h3.trans hok.1.1.1) h4 hok.2 y' b' hy' ⟨hge, hb'.2⟩
  exact hcov treeR2_8_11 800000000 1100000000 0 S le_rfl le_rfl le_rfl le_rfl certR2_8_11_ok y β
    ⟨by norm_num [SR, S]; linarith [hy.1], by norm_num [SR, S]; linarith [hy.2]⟩
    ⟨by norm_num [SR, S]; linarith [hβ.1], by norm_num [SR, S]; linarith [hβ.2]⟩

theorem regII_1d_55 {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) : 47 / 49 ≤ hfun β (11 / 2) := by
  have hcov : ∀ (t : Cover1D) (ba bb : ℤ), 0 ≤ ba → bb ≤ S →
      checkCover1D predR2_1d_55 t ba bb = true →
      ∀ b', (⟨ba, bb⟩ : Iv).mem b' → 47 / 49 ≤ hfun b' (11 / 2) := by
    intro t
    induction t with
    | leaf =>
      intro ba bb h1 h2 hok b' hb'
      dsimp only [checkCover1D, predR2_1d_55] at hok; rw [decide_eq_true_eq] at hok
      have hy55 : (Iv.pt 550000000).mem (11 / 2 : ℝ) := by norm_num [Iv.mem, Iv.pt, SR, S]
      have hm := (evalRegIIBox_mem uPts38_valid.1 uPts38_valid.2.1 uPts38_valid.2.2
        hy55 hb' (by norm_num [Iv.pt]) (by norm_num [Iv.pt]) h1 h2 true false).1 rfl
      have hle : (47 / 49 : ℝ) ≤ ((evalRegIIBox uPanels38 (Iv.pt 550000000) ⟨ba, bb⟩ true false).1.lo : ℝ) / SR := by
        rw [le_div_iff₀ SR_pos]; norm_num [SR, S]
        have hR : ((95918368 : ℤ) : ℝ) ≤ ((evalRegIIBox uPanels38 (Iv.pt 550000000) ⟨ba, bb⟩ true false).1.lo : ℝ) :=
          Int.cast_le.mpr hok
        norm_num at hR ⊢; linarith
      exact hle.trans hm.1
    | split bm l r ihl ihr =>
      intro ba bb h1 h2 hok b' hb'
      simp only [checkCover1D, Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases le_total b' ((bm : ℝ) / SR) with hle | hge
      · exact ihl ba bm h1 (hok.1.1.2.trans h2) hok.1.2 b' ⟨hb'.1, hle⟩
      · exact ihr bm bb (h1.trans hok.1.1.1) h2 hok.2 b' ⟨hge, hb'.2⟩
  exact hcov treeR2_1d_55 0 S le_rfl le_rfl certR2_1d_55_ok β
    ⟨by norm_num [SR, S]; linarith [hβ.1], by norm_num [SR, S]; linarith [hβ.2]⟩

theorem regII_1d_70 {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) : 31 / 32 ≤ hfun β 7 := by
  have hcov : ∀ (t : Cover1D) (ba bb : ℤ), 0 ≤ ba → bb ≤ S →
      checkCover1D predR2_1d_70 t ba bb = true →
      ∀ b', (⟨ba, bb⟩ : Iv).mem b' → 31 / 32 ≤ hfun b' 7 := by
    intro t
    induction t with
    | leaf =>
      intro ba bb h1 h2 hok b' hb'
      dsimp only [checkCover1D, predR2_1d_70] at hok; rw [decide_eq_true_eq] at hok
      have hy7 : (Iv.pt 700000000).mem (7 : ℝ) := by norm_num [Iv.mem, Iv.pt, SR, S]
      have hm := (evalRegIIBox_mem uPts38_valid.1 uPts38_valid.2.1 uPts38_valid.2.2
        hy7 hb' (by norm_num [Iv.pt]) (by norm_num [Iv.pt]) h1 h2 true false).1 rfl
      have hle : (31 / 32 : ℝ) ≤ ((evalRegIIBox uPanels38 (Iv.pt 700000000) ⟨ba, bb⟩ true false).1.lo : ℝ) / SR := by
        rw [le_div_iff₀ SR_pos]; norm_num [SR, S]
        have hR : ((96875000 : ℤ) : ℝ) ≤ ((evalRegIIBox uPanels38 (Iv.pt 700000000) ⟨ba, bb⟩ true false).1.lo : ℝ) :=
          Int.cast_le.mpr hok
        norm_num at hR ⊢; linarith
      exact hle.trans hm.1
    | split bm l r ihl ihr =>
      intro ba bb h1 h2 hok b' hb'
      simp only [checkCover1D, Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases le_total b' ((bm : ℝ) / SR) with hle | hge
      · exact ihl ba bm h1 (hok.1.1.2.trans h2) hok.1.2 b' ⟨hb'.1, hle⟩
      · exact ihr bm bb (h1.trans hok.1.1.1) h2 hok.2 b' ⟨hge, hb'.2⟩
  exact hcov treeR2_1d_70 0 S le_rfl le_rfl certR2_1d_70_ok β
    ⟨by norm_num [SR, S]; linarith [hβ.1], by norm_num [SR, S]; linarith [hβ.2]⟩


end FSC_Compact

end

/-! ## Part 4b-3: Region I Filon soundness and final compact theorems -/
section

open MeasureTheory Set Filter Topology Real
open FSC FSC_Interval FSC_CompactCerts

namespace FSC_Compact

/-! ### Section 4.4: Region I Filon Soundness, 2nd-Derivative Bounds, and 9 Final Theorems -/

def civMem (C : Iv × Iv) (z : ℂ) : Prop := C.1.mem z.re ∧ C.2.mem z.im

lemma civAdd_mem {A B : Iv × Iv} {z w : ℂ} (hA : civMem A z) (hB : civMem B w) :
    civMem (civAdd A B) (z + w) :=
  ⟨by dsimp only [civAdd]; simpa using Iv.mem_add hA.1 hB.1,
   by dsimp only [civAdd]; simpa using Iv.mem_add hA.2 hB.2⟩

lemma civSub_mem {A B : Iv × Iv} {z w : ℂ} (hA : civMem A z) (hB : civMem B w) :
    civMem (civSub A B) (z - w) :=
  ⟨by dsimp only [civSub]; simpa using Iv.mem_sub hA.1 hB.1,
   by dsimp only [civSub]; simpa using Iv.mem_sub hA.2 hB.2⟩

lemma civNeg_mem {A : Iv × Iv} {z : ℂ} (hA : civMem A z) : civMem (civNeg A) (-z) :=
  ⟨by dsimp only [civNeg]; simpa using Iv.mem_neg hA.1,
   by dsimp only [civNeg]; simpa using Iv.mem_neg hA.2⟩

lemma civMulI_mem {A : Iv × Iv} {z : ℂ} (hA : civMem A z) : civMem (civMulI A) (Complex.I * z) :=
  ⟨by dsimp only [civMulI]; simpa [Complex.mul_re] using Iv.mem_neg hA.2,
   by dsimp only [civMulI]; simpa [Complex.mul_im] using hA.1⟩

lemma civMul_mem {A B : Iv × Iv} {z w : ℂ} (hA : civMem A z) (hB : civMem B w) :
    civMem (civMul A B) (z * w) :=
  ⟨by dsimp only [civMul]; simpa [Complex.mul_re] using Iv.mem_sub (mulNat_mem hA.1 hB.1) (mulNat_mem hA.2 hB.2),
   by dsimp only [civMul]; simpa [Complex.mul_im] using Iv.mem_add (mulNat_mem hA.1 hB.2) (mulNat_mem hA.2 hB.1)⟩

lemma civSMul_mem {s : Iv} {r : ℝ} (hs : s.mem r) {A : Iv × Iv} {z : ℂ} (hA : civMem A z) :
    civMem (civSMul s A) ((r : ℂ) * z) :=
  ⟨by dsimp only [civSMul]; simpa [Complex.mul_re] using mulNat_mem hs hA.1,
   by dsimp only [civSMul]; simpa [Complex.mul_im] using mulNat_mem hs hA.2⟩

lemma civScalePos_mem {t : ℤ} (ht : 0 ≤ t) {A : Iv × Iv} {z : ℂ} (hA : civMem A z) :
    civMem (civScalePos t A) ((((t : ℝ) / SR : ℝ) : ℂ) * z) :=
  ⟨by dsimp only [civScalePos]; simpa [Complex.mul_re] using scalePos_mem ht hA.1,
   by dsimp only [civScalePos]; simpa [Complex.mul_im] using scalePos_mem ht hA.2⟩

lemma civScaleInt_mem {n : ℤ} (hn : 0 ≤ n) {A : Iv × Iv} {z : ℂ} (hA : civMem A z) :
    civMem (civScaleInt n A) (((n : ℝ) : ℂ) * z) :=
  ⟨by dsimp only [civScaleInt]; simpa [Complex.mul_re] using scaleInt_mem hn hA.1,
   by dsimp only [civScaleInt]; simpa [Complex.mul_im] using scaleInt_mem hn hA.2⟩

lemma civReMul_mem {A B : Iv × Iv} {z w : ℂ} (hA : civMem A z) (hB : civMem B w) :
    (civReMul A B).mem (z * w).re := by
  dsimp only [civReMul]; simpa [Complex.mul_re] using Iv.mem_sub (mulNat_mem hA.1 hB.1) (mulNat_mem hA.2 hB.2)

lemma civImMul_mem {A B : Iv × Iv} {z w : ℂ} (hA : civMem A z) (hB : civMem B w) :
    (civImMul A B).mem (z * w).im := by
  dsimp only [civImMul]; simpa [Complex.mul_im] using Iv.mem_add (mulNat_mem hA.1 hB.2) (mulNat_mem hA.2 hB.1)

/-! #### Telescoping Filon Weight Identity -/

noncomputable def mkDReal : List ℝ → List ℝ → List ℝ
  | t0 :: t1 :: tr, x0 :: x1 :: xr => (x1 - x0) / (t1 - t0) :: mkDReal (t1 :: tr) (x1 :: xr)
  | _, _ => []

noncomputable def combineReal (prev : Option ℝ) : List ℝ → List ℝ → List ℝ
  | d :: ds, j :: js => (match prev with | none => d - j | some dp => d - dp) :: combineReal (some d) ds js
  | [], [jLast] => match prev with | some dp => [jLast - dp] | none => []
  | _, _ => []

lemma combineReal_some_dot (dp : ℝ) (d : ℝ) (ds : List ℝ) (j : ℝ) (js : List ℝ) (g : ℝ) (gs : List ℝ) :
    (List.zipWith (· * ·) (combineReal (some dp) (d :: ds) (j :: js)) (g :: gs)).sum =
      (j - dp) * g + (List.zipWith (· * ·) (combineReal none (d :: ds) (j :: js)) (g :: gs)).sum := by
  simp only [combineReal, List.zipWith_cons_cons, List.sum_cons]
  ring

lemma combineReal_telescope (K J1 J2 g : ℝ → ℝ) :
    ∀ (ts : List ℝ), ts.Pairwise (· < ·) → 2 ≤ ts.length →
      (∀ t ∈ ts, ∀ s, t ≤ s → True) →
      (∀ a b, a < b → (a ∈ ts ∧ b ∈ ts) →
        (∀ s ∈ uIcc a b, HasDerivAt J1 (K s) s ∧ HasDerivAt J2 (J1 s) s) ∧ ContinuousOn K (uIcc a b)) →
      ∀ (a0 bEnd : ℝ), ts.head? = some a0 → ts.getLast? = some bEnd →
        (List.zipWith (· * ·) (combineReal none (mkDReal ts (ts.map J2)) (ts.map J1)) (ts.map g)).sum =
          (List.zipWith (fun a b => ∫ t in a..b, K t * linInterp g a b t) ts ts.tail).sum := by
  intro ts
  induction ts with
  | nil => intro _ hlen; simp at hlen
  | cons a rest ih =>
    cases rest with
    | nil => intro _ hlen; simp at hlen
    | cons b tail =>
      intro hpw _ _ hder _ _ _ _
      have hab : a < b := List.rel_of_pairwise_cons hpw (by simp)
      have hpanel := filon_panel_eq (g := g) hab
        (fun s hs => (hder a b hab ⟨by simp, by simp⟩).1 s hs |>.1)
        (fun s hs => (hder a b hab ⟨by simp, by simp⟩).1 s hs |>.2)
        (hder a b hab ⟨by simp, by simp⟩).2
      cases tail with
      | nil =>
        simp only [List.map_cons, List.map_nil, mkDReal, combineReal, List.zipWith_cons_cons,
          List.zipWith_nil_right, List.sum_cons, List.sum_nil, add_zero, List.tail_cons]
        rw [hpanel]; ring
      | cons c cs =>
        have hpw' : (b :: c :: cs).Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
        have hder' : ∀ x y, x < y → (x ∈ b :: c :: cs ∧ y ∈ b :: c :: cs) →
            (∀ s ∈ uIcc x y, HasDerivAt J1 (K s) s ∧ HasDerivAt J2 (J1 s) s) ∧ ContinuousOn K (uIcc x y) :=
          fun x y hxy hmem => hder x y hxy ⟨List.mem_cons_of_mem a hmem.1, List.mem_cons_of_mem a hmem.2⟩
        have hlast_b : ∃ bE, (b :: c :: cs).getLast? = some bE := by
          cases h : (b :: c :: cs).getLast? with
          | none => simp at h
          | some x => exact ⟨x, rfl⟩
        obtain ⟨bE, hbE⟩ := hlast_b
        have hih := ih hpw' (by simp) (fun _ _ _ _ => trivial) hder' b bE rfl hbE
        simp only [List.map_cons, mkDReal, combineReal, List.zipWith_cons_cons, List.sum_cons, List.tail_cons] at hih ⊢
        have hstep := combineReal_some_dot ((J2 b - J2 a) / (b - a)) ((J2 c - J2 b) / (c - b))
          (mkDReal (c :: cs) ((c :: cs).map J2)) (J1 b) ((c :: cs).map J1) (g b) ((c :: cs).map g)
        simp only [List.map_cons, combineReal, List.zipWith_cons_cons, List.sum_cons] at hstep
        rw [hstep, ← hih, hpanel]; ring

def tGridValid : List ℤ → Bool
  | a :: b :: rest => decide (0 < a ∧ a < b) && tGridValid (b :: rest)
  | [a] => decide (0 < a)
  | [] => true

lemma tNodes_valid : tGridValid tNodes = true ∧ tNodes.head? = some 2500000 ∧ tNodes.getLast? = some (20 * S) ∧ 2 ≤ tNodes.length := by
  decide +kernel

lemma tGridValid_pairwise {ts : List ℤ} (hv : tGridValid ts = true) :
    (ts.map fun k : ℤ => (k : ℝ) / SR).Pairwise (· < ·) := by
  induction ts with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tail =>
      simp only [tGridValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hpw := ih hv.2
      rw [List.map_cons, List.pairwise_cons]
      refine ⟨?_, hpw⟩
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨c, hc, rfl⟩ := hx
      have hac : a < c := by
        cases hc with
        | head => exact hv.1.2
        | tail _ hmem =>
          have hbc : (b : ℝ) / SR < (c : ℝ) / SR := List.rel_of_pairwise_cons hpw (List.mem_map_of_mem hmem)
          have hbc' : b < c := Int.cast_lt.mp ((div_lt_div_iff_of_pos_right SR_pos).mp hbc)
          omega
      exact div_lt_div_of_pos_right (Int.cast_lt.mpr hac) SR_pos

lemma mkWeightsFast_mem {ts : List ℤ} (hv : tGridValid ts = true)
    {j1Iv j2Iv : List Iv} {j1R j2R : List ℝ}
    (h1 : List.Forall₂ Iv.mem j1Iv j1R) (h2 : List.Forall₂ Iv.mem j2Iv j2R)
    (_hlen1 : j1R.length = ts.length) (hlen2 : j2R.length = ts.length) :
    List.Forall₂ Iv.mem (mkWeightsFast ts j1Iv j2Iv)
      (combineReal none (mkDReal (ts.map fun k : ℤ => (k : ℝ) / SR) j2R) j1R) := by
  have hmkD : ∀ (us : List ℤ) (xIv : List Iv) (xR : List ℝ),
      tGridValid us = true → List.Forall₂ Iv.mem xIv xR → xR.length = us.length →
      List.Forall₂ Iv.mem (mkWeightsFast.mkD us xIv) (mkDReal (us.map fun k : ℤ => (k : ℝ) / SR) xR) := by
    intro us
    induction us with
    | nil => intro xIv xR _ hF _; cases hF <;> simp [mkWeightsFast.mkD, mkDReal]
    | cons u0 rest ih =>
      cases rest with
      | nil =>
        intro xIv xR _ hF hlen
        cases hF with
        | nil => simp at hlen
        | cons _ htl => cases htl with | nil => simp [mkWeightsFast.mkD, mkDReal] | cons => simp at hlen
      | cons u1 tl =>
        intro xIv xR huv hF hlen
        simp only [tGridValid, Bool.and_eq_true, decide_eq_true_eq] at huv
        cases hF with
        | nil => simp at hlen
        | cons hx0 hF1 =>
          cases hF1 with
          | nil => simp at hlen
          | cons hx1 hF2 =>
            rename_i i0 r0 i1 r1 is1 rs1
            dsimp only [mkWeightsFast.mkD, mkDReal, List.map_cons]
            refine List.Forall₂.cons ?_ (ih (i1 :: is1) (r1 :: rs1) huv.2 (List.Forall₂.cons hx1 hF2) (by simp at hlen ⊢; omega))
            have hdiff_pos : 0 < (u1 - u0).toNat := by omega
            have hdiv := divPosPt_mem (Iv.mem_sub hx1 hx0) hdiff_pos
            have hcast : (((u1 - u0).toNat : ℕ) : ℝ) / SR = (u1 : ℝ) / SR - (u0 : ℝ) / SR := by
              have h1 : ((u1 - u0).toNat : ℤ) = u1 - u0 := Int.toNat_of_nonneg (by omega)
              have h2 : (((u1 - u0).toNat : ℕ) : ℝ) = (u1 : ℝ) - (u0 : ℝ) := by exact_mod_cast h1
              rw [h2, sub_div]
            rwa [hcast] at hdiv
  have hcomb : ∀ (prevIv : Option Iv) (prevR : Option ℝ) (dIv : List Iv) (dR : List ℝ) (jIv : List Iv) (jR : List ℝ),
      Option.Rel Iv.mem prevIv prevR → List.Forall₂ Iv.mem dIv dR → List.Forall₂ Iv.mem jIv jR →
      List.Forall₂ Iv.mem (mkWeightsFast.combine prevIv dIv jIv) (combineReal prevR dR jR) := by
    intro prevIv prevR dIv dR
    induction dIv generalizing prevIv prevR dR with
    | nil =>
      intro jIv jR hp hd hj
      cases hd
      cases hj with
      | nil => simp [mkWeightsFast.combine, combineReal]
      | cons h0 htl =>
        cases htl with
        | nil =>
          cases hp with
          | none => simp [mkWeightsFast.combine, combineReal]
          | some hpm => exact List.Forall₂.cons (Iv.mem_sub h0 hpm) List.Forall₂.nil
        | cons => simp [mkWeightsFast.combine, combineReal]
    | cons d0 ds ih =>
      intro jIv jR hp hd hj
      cases hd with
      | cons hd0 hds =>
        cases hj with
        | nil => simp [mkWeightsFast.combine, combineReal]
        | cons hj0 hjs =>
          dsimp only [mkWeightsFast.combine, combineReal]
          refine List.Forall₂.cons ?_ (ih (some d0) (some _) _ _ _ (Option.Rel.some hd0) hds hjs)
          cases hp with
          | none => exact Iv.mem_sub hd0 hj0
          | some hpm => exact Iv.mem_sub hd0 hpm
  exact hcomb none none _ _ j1Iv j1R Option.Rel.none (hmkD ts j2Iv j2R hv h2 hlen2) h1

/-! #### Complex Antiderivatives for `K_0, K_1, K_2`, `2 K_0 + y K_1`, and `3 K_1 + y K_2` -/

noncomputable def K0 (y t : ℝ) : ℝ := Real.exp (-t) * Real.cos (y * t)
noncomputable def K1 (y t : ℝ) : ℝ := -t * Real.exp (-t) * Real.sin (y * t)
noncomputable def K2 (y t : ℝ) : ℝ := -(t ^ 2) * Real.exp (-t) * Real.cos (y * t)
noncomputable def zC (y : ℝ) : ℂ := (-1 : ℂ) + (y : ℂ) * Complex.I
noncomputable def wC (y : ℝ) : ℂ := (zC y)⁻¹

lemma zC_ne_zero (y : ℝ) : zC y ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp [zC] at this

lemma wC_mul_zC (y : ℝ) : wC y * zC y = 1 := inv_mul_cancel₀ (zC_ne_zero y)

lemma wC_re_im (y : ℝ) : (wC y).re = -(1 + y ^ 2)⁻¹ ∧ (wC y).im = -(y * (1 + y ^ 2)⁻¹) := by
  have hden : (1 : ℝ) + y ^ 2 ≠ 0 := by positivity
  set a : ℝ := -(1 + y ^ 2)⁻¹
  set b : ℝ := -(y * (1 + y ^ 2)⁻¹)
  have hw : wC y = (a : ℂ) + (b : ℂ) * Complex.I := by
    unfold wC
    apply inv_eq_of_mul_eq_one_left
    apply Complex.ext
    · simp only [zC, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
        Complex.neg_re, Complex.neg_im]
      dsimp only [a, b]; field_simp [hden]; ring
    · simp only [zC, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
        Complex.neg_re, Complex.neg_im]
      dsimp only [a, b]; field_simp [hden]; ring
  rw [hw]
  constructor
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    dsimp only [a, b]; ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    dsimp only [a, b]; ring

lemma exp_zC_re_im (y t : ℝ) :
    (Complex.exp (zC y * (t : ℂ))).re = Real.exp (-t) * Real.cos (y * t) ∧
    (Complex.exp (zC y * (t : ℂ))).im = Real.exp (-t) * Real.sin (y * t) := by
  have h : zC y * (t : ℂ) = ((-t : ℝ) : ℂ) + ((y * t : ℝ) : ℂ) * Complex.I := by
    unfold zC; push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  exact ⟨by ring, by ring⟩

lemma hasDerivAt_cexp_zC (y t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (zC y * (s : ℂ))) (zC y * Complex.exp (zC y * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun s : ℝ => zC y * (s : ℂ)) (zC y) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (zC y)
  exact (h1.cexp).congr_deriv (by ring)

lemma hasDerivAt_poly_cexp (y : ℝ) (c0 c1 c2 : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (c0 + c1 * (s : ℂ) + c2 * (s : ℂ) ^ 2) * Complex.exp (zC y * (s : ℂ)))
      (((c1 + c0 * zC y) + (2 * c2 + c1 * zC y) * (t : ℂ) + (c2 * zC y) * (t : ℂ) ^ 2) *
        Complex.exp (zC y * (t : ℂ))) t := by
  have hx : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have hp : HasDerivAt (fun s : ℝ => c0 + c1 * (s : ℂ) + c2 * (s : ℂ) ^ 2)
      (c1 + 2 * c2 * (t : ℂ)) t := by
    have h1 := (hx.const_mul c1).const_add c0
    have h2 := (hx.pow 2).const_mul c2
    exact (h1.add h2).congr_deriv (by ring)
  exact (hp.mul (hasDerivAt_cexp_zC y t)).congr_deriv (by ring)

lemma hasDerivAt_J_basis (y t : ℝ) :
    let w := wC y
    let e := fun s : ℝ => Complex.exp (zC y * (s : ℂ))
    -- m = 0
    (HasDerivAt (fun s : ℝ => (w * e s).re) (K0 y t) t ∧
     HasDerivAt (fun s : ℝ => (w ^ 2 * e s).re) (w * e t).re t) ∧
    -- m = 1
    (HasDerivAt (fun s : ℝ => -(((s : ℂ) * w - w ^ 2) * e s).im) (K1 y t) t ∧
     HasDerivAt (fun s : ℝ => -(((s : ℂ) * w ^ 2 - 2 * w ^ 3) * e s).im) (-(((t : ℂ) * w - w ^ 2) * e t).im) t) ∧
    -- m = 2
    (HasDerivAt (fun s : ℝ => -(((s : ℂ) ^ 2 * w - 2 * (s : ℂ) * w ^ 2 + 2 * w ^ 3) * e s).re) (K2 y t) t ∧
     HasDerivAt (fun s : ℝ => -(((s : ℂ) ^ 2 * w ^ 2 - 4 * (s : ℂ) * w ^ 3 + 6 * w ^ 4) * e s).re)
       (-(((t : ℂ) ^ 2 * w - 2 * (t : ℂ) * w ^ 2 + 2 * w ^ 3) * e t).re) t) := by
  dsimp only
  have hwz := wC_mul_zC y
  have he := exp_zC_re_im y t
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_poly_cexp y (wC y) 0 0 t)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp)).congr_deriv ?_
    simp only [Complex.reCLM_apply, zero_add, mul_zero, zero_mul, add_zero, hwz, one_mul]
    exact he.1
  · have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_poly_cexp y (wC y ^ 2) 0 0 t)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp)).congr_deriv ?_
    simp only [Complex.reCLM_apply, zero_add, mul_zero, zero_mul, add_zero]
    rw [show wC y ^ 2 * zC y = wC y * (wC y * zC y) by ring, hwz, mul_one]
  · have h := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_poly_cexp y (-(wC y ^ 2)) (wC y) 0 t)).neg
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s => by
      dsimp only [Function.comp_def, Pi.neg_apply, Complex.imCLM_apply]; congr 2; ring)).congr_deriv ?_
    simp only [Complex.imCLM_apply, mul_zero, zero_mul, add_zero, neg_mul]
    rw [show wC y + -(wC y ^ 2 * zC y) = wC y - wC y * (wC y * zC y) by ring, hwz, mul_one, sub_self, zero_add,
      show (0 : ℂ) + 1 = 1 by ring, one_mul]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, he.2, K1]; ring
  · have h := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_poly_cexp y (-(2 * wC y ^ 3)) (wC y ^ 2) 0 t)).neg
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s => by
      dsimp only [Function.comp_def, Pi.neg_apply, Complex.imCLM_apply]; congr 2; ring)).congr_deriv ?_
    simp only [Complex.imCLM_apply, mul_zero, zero_mul, add_zero, neg_mul]
    have hc0 : wC y ^ 2 + -(2 * wC y ^ 3 * zC y) = -(wC y ^ 2) := by
      calc wC y ^ 2 + -(2 * wC y ^ 3 * zC y) = wC y ^ 2 - 2 * wC y ^ 2 * (wC y * zC y) := by ring
        _ = -(wC y ^ 2) := by rw [hwz]; ring
    have hc1 : (0 : ℂ) + wC y ^ 2 * zC y = wC y := by
      calc (0 : ℂ) + wC y ^ 2 * zC y = wC y * (wC y * zC y) := by ring
        _ = wC y := by rw [hwz]; ring
    rw [hc0, hc1]; congr 2; ring
  · have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_poly_cexp y (2 * wC y ^ 3) (-(2 * wC y ^ 2)) (wC y) t)).neg
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s => by
      dsimp only [Function.comp_def, Pi.neg_apply, Complex.reCLM_apply]; congr 2; ring)).congr_deriv ?_
    simp only [Complex.reCLM_apply]
    have hc0 : -(2 * wC y ^ 2) + 2 * wC y ^ 3 * zC y = 0 := by
      calc -(2 * wC y ^ 2) + 2 * wC y ^ 3 * zC y = -(2 * wC y ^ 2) + 2 * wC y ^ 2 * (wC y * zC y) := by ring
        _ = 0 := by rw [hwz]; ring
    have hc1 : 2 * wC y + -(2 * wC y ^ 2) * zC y = 0 := by
      calc 2 * wC y + -(2 * wC y ^ 2) * zC y = 2 * wC y - 2 * wC y * (wC y * zC y) := by ring
        _ = 0 := by rw [hwz]; ring
    rw [hc0, hc1, hwz, zero_mul, zero_add, zero_add, one_mul]
    have ht2 : ((t : ℂ) ^ 2) = ((t ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [ht2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, he.1, K2]; ring
  · have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_poly_cexp y (6 * wC y ^ 4) (-(4 * wC y ^ 3)) (wC y ^ 2) t)).neg
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s => by
      dsimp only [Function.comp_def, Pi.neg_apply, Complex.reCLM_apply]; congr 2; ring)).congr_deriv ?_
    simp only [Complex.reCLM_apply]
    have hc0 : -(4 * wC y ^ 3) + 6 * wC y ^ 4 * zC y = 2 * wC y ^ 3 := by
      calc -(4 * wC y ^ 3) + 6 * wC y ^ 4 * zC y = -(4 * wC y ^ 3) + 6 * wC y ^ 3 * (wC y * zC y) := by ring
        _ = 2 * wC y ^ 3 := by rw [hwz]; ring
    have hc1 : 2 * wC y ^ 2 + -(4 * wC y ^ 3) * zC y = -(2 * wC y ^ 2) := by
      calc 2 * wC y ^ 2 + -(4 * wC y ^ 3) * zC y = 2 * wC y ^ 2 - 4 * wC y ^ 2 * (wC y * zC y) := by ring
        _ = -(2 * wC y ^ 2) := by rw [hwz]; ring
    have hc2 : wC y ^ 2 * zC y = wC y := by
      calc wC y ^ 2 * zC y = wC y * (wC y * zC y) := by ring
        _ = wC y := by rw [hwz]; ring
    rw [hc0, hc1, hc2]; congr 2; ring

/-! #### Head `[0, 1/40]`, Tail `[20, ∞)`, and Filon Panel Error Bounds -/

noncomputable def thetaF (t : ℝ) : ℝ := (2 / Real.pi) * t * Real.log t
noncomputable def g0F (β t : ℝ) : ℝ := 1 - Real.cos (β * thetaF t)
noncomputable def g1F (β t : ℝ) : ℝ := thetaF t * Real.sin (β * thetaF t)

lemma hasDerivAt_thetaF {t : ℝ} (ht : 0 < t) :
    HasDerivAt thetaF ((2 / Real.pi) * (Real.log t + 1)) t := by
  unfold thetaF
  have h1 : HasDerivAt (fun x : ℝ => (2 / Real.pi) * x) (2 / Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 / Real.pi)
  have h2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht.ne'
  refine (h1.mul h2).congr_deriv ?_
  field_simp [ht.ne']

lemma hasDerivAt_thetaF' {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => (2 / Real.pi) * (Real.log s + 1)) ((2 / Real.pi) / t) t := by
  have h := ((Real.hasDerivAt_log ht.ne').add_const 1).const_mul (2 / Real.pi)
  exact h.congr_deriv (by ring)

lemma g0F_second_deriv {β t : ℝ} (hβ0 : 0 ≤ β) (ht : 0 < t) :
    let g0' := fun s => β * ((2 / Real.pi) * (Real.log s + 1)) * Real.sin (β * thetaF s)
    let g0'' := fun s => β ^ 2 * ((2 / Real.pi) * (Real.log s + 1)) ^ 2 * Real.cos (β * thetaF s) +
      β * ((2 / Real.pi) / s) * Real.sin (β * thetaF s)
    HasDerivAt (g0F β) (g0' t) t ∧ HasDerivAt g0' (g0'' t) t ∧
    |g0'' t| ≤ β ^ 2 * (4 / Real.pi ^ 2) * ((Real.log t + 1) ^ 2 + |Real.log t|) := by
  dsimp only
  have hd_th := hasDerivAt_thetaF ht
  have hd_th' := hasDerivAt_thetaF' ht
  have hd_bth : HasDerivAt (fun s => β * thetaF s) (β * ((2 / Real.pi) * (Real.log t + 1))) t :=
    hd_th.const_mul β
  refine ⟨?_, ?_, ?_⟩
  · unfold g0F
    have h := (hasDerivAt_const t (1 : ℝ)).sub (hd_bth.cos)
    exact h.congr_deriv (by ring)
  · have h1 : HasDerivAt (fun s => β * ((2 / Real.pi) * (Real.log s + 1))) (β * ((2 / Real.pi) / t)) t :=
      hd_th'.const_mul β
    exact (h1.mul hd_bth.sin).congr_deriv (by ring)
  · have hcos : |Real.cos (β * thetaF t)| ≤ 1 := Real.abs_cos_le_one _
    have hsin : |Real.sin (β * thetaF t)| ≤ β * |thetaF t| := by
      have h1 := Real.abs_sin_le_abs (x := β * thetaF t)
      rwa [abs_mul, abs_of_nonneg hβ0] at h1
    have ht1 : |β ^ 2 * ((2 / Real.pi) * (Real.log t + 1)) ^ 2 * Real.cos (β * thetaF t)| ≤
        β ^ 2 * (4 / Real.pi ^ 2) * (Real.log t + 1) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have heq : β ^ 2 * ((2 / Real.pi) * (Real.log t + 1)) ^ 2 = β ^ 2 * (4 / Real.pi ^ 2) * (Real.log t + 1) ^ 2 := by ring
      rw [heq]; exact mul_le_of_le_one_right (by positivity) hcos
    have ht2 : |β * ((2 / Real.pi) / t) * Real.sin (β * thetaF t)| ≤
        β ^ 2 * (4 / Real.pi ^ 2) * |Real.log t| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc β * ((2 / Real.pi) / t) * |Real.sin (β * thetaF t)|
          ≤ β * ((2 / Real.pi) / t) * (β * |thetaF t|) := mul_le_mul_of_nonneg_left hsin (by positivity)
        _ = β ^ 2 * (4 / Real.pi ^ 2) * |Real.log t| := by
            unfold thetaF; rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi), abs_of_pos ht]
            field_simp [ht.ne', Real.pi_pos.ne']; ring
    calc _ ≤ |β ^ 2 * ((2 / Real.pi) * (Real.log t + 1)) ^ 2 * Real.cos (β * thetaF t)| +
            |β * ((2 / Real.pi) / t) * Real.sin (β * thetaF t)| := abs_add_le _ _
      _ ≤ β ^ 2 * (4 / Real.pi ^ 2) * (Real.log t + 1) ^ 2 + β ^ 2 * (4 / Real.pi ^ 2) * |Real.log t| := add_le_add ht1 ht2
      _ = β ^ 2 * (4 / Real.pi ^ 2) * ((Real.log t + 1) ^ 2 + |Real.log t|) := by ring

lemma g1F_second_deriv {β t : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (ht : 0 < t) :
    let g1' := fun s => ((2 / Real.pi) * (Real.log s + 1)) *
      (Real.sin (β * thetaF s) + β * thetaF s * Real.cos (β * thetaF s))
    let g1'' := fun s => ((2 / Real.pi) / s) * (Real.sin (β * thetaF s) + β * thetaF s * Real.cos (β * thetaF s)) +
      β * ((2 / Real.pi) * (Real.log s + 1)) ^ 2 * (2 * Real.cos (β * thetaF s) - β * thetaF s * Real.sin (β * thetaF s))
    HasDerivAt (g1F β) (g1' t) t ∧ HasDerivAt g1' (g1'' t) t ∧
    |g1'' t| ≤ β * (4 / Real.pi ^ 2) * (2 * |Real.log t| + (Real.log t + 1) ^ 2 * (2 + (2 / Real.pi) * t * |Real.log t|)) := by
  dsimp only
  have hd_th := hasDerivAt_thetaF ht
  have hd_th' := hasDerivAt_thetaF' ht
  have hd_bth : HasDerivAt (fun s => β * thetaF s) (β * ((2 / Real.pi) * (Real.log t + 1))) t :=
    hd_th.const_mul β
  refine ⟨?_, ?_, ?_⟩
  · unfold g1F
    exact (hd_th.mul hd_bth.sin).congr_deriv (by ring)
  · have hinner : HasDerivAt (fun s => Real.sin (β * thetaF s) + β * thetaF s * Real.cos (β * thetaF s))
        (β * ((2 / Real.pi) * (Real.log t + 1)) * (2 * Real.cos (β * thetaF t) - β * thetaF t * Real.sin (β * thetaF t))) t := by
      exact (hd_bth.sin.add (hd_bth.mul hd_bth.cos)).congr_deriv (by ring)
    exact (hd_th'.mul hinner).congr_deriv (by ring)
  · have hsin : |Real.sin (β * thetaF t)| ≤ β * |thetaF t| := by
      have := Real.abs_sin_le_abs (x := β * thetaF t); rwa [abs_mul, abs_of_nonneg hβ0] at this
    have hcos : |Real.cos (β * thetaF t)| ≤ 1 := Real.abs_cos_le_one _
    have hth_abs : |thetaF t| = (2 / Real.pi) * t * |Real.log t| := by
      unfold thetaF; rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi), abs_of_pos ht]
    have ht1 : |((2 / Real.pi) / t) * (Real.sin (β * thetaF t) + β * thetaF t * Real.cos (β * thetaF t))| ≤
        β * (4 / Real.pi ^ 2) * (2 * |Real.log t|) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 / Real.pi) / t)]
      have hsum : |Real.sin (β * thetaF t) + β * thetaF t * Real.cos (β * thetaF t)| ≤ 2 * (β * |thetaF t|) := by
        calc _ ≤ |Real.sin (β * thetaF t)| + |β * thetaF t * Real.cos (β * thetaF t)| := abs_add_le _ _
          _ ≤ β * |thetaF t| + (β * |thetaF t|) * 1 := by
              rw [abs_mul, abs_mul, abs_of_nonneg hβ0]
              exact add_le_add hsin (mul_le_mul_of_nonneg_left hcos (by positivity))
          _ = 2 * (β * |thetaF t|) := by ring
      calc ((2 / Real.pi) / t) * |Real.sin (β * thetaF t) + β * thetaF t * Real.cos (β * thetaF t)|
          ≤ ((2 / Real.pi) / t) * (2 * (β * |thetaF t|)) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = β * (4 / Real.pi ^ 2) * (2 * |Real.log t|) := by
            rw [hth_abs]; field_simp [ht.ne', Real.pi_pos.ne']; ring
    have ht2 : |β * ((2 / Real.pi) * (Real.log t + 1)) ^ 2 * (2 * Real.cos (β * thetaF t) - β * thetaF t * Real.sin (β * thetaF t))| ≤
        β * (4 / Real.pi ^ 2) * ((Real.log t + 1) ^ 2 * (2 + (2 / Real.pi) * t * |Real.log t|)) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hfac : |2 * Real.cos (β * thetaF t) - β * thetaF t * Real.sin (β * thetaF t)| ≤ 2 + |thetaF t| := by
        have h1 : |2 * Real.cos (β * thetaF t)| ≤ 2 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [hcos]
        have h2 : |β * thetaF t * Real.sin (β * thetaF t)| ≤ |thetaF t| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hβ0]
          calc β * |thetaF t| * |Real.sin (β * thetaF t)| ≤ 1 * |thetaF t| * 1 := by
                have p1 : β * |thetaF t| ≤ 1 * |thetaF t| := mul_le_mul_of_nonneg_right hβ1 (abs_nonneg _)
                exact mul_le_mul p1 (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
            _ = |thetaF t| := by ring
        linarith [abs_sub (2 * Real.cos (β * thetaF t)) (β * thetaF t * Real.sin (β * thetaF t))]
      calc β * ((2 / Real.pi) * (Real.log t + 1)) ^ 2 * |2 * Real.cos (β * thetaF t) - β * thetaF t * Real.sin (β * thetaF t)|
          ≤ β * ((2 / Real.pi) * (Real.log t + 1)) ^ 2 * (2 + |thetaF t|) := mul_le_mul_of_nonneg_left hfac (by positivity)
        _ = β * (4 / Real.pi ^ 2) * ((Real.log t + 1) ^ 2 * (2 + (2 / Real.pi) * t * |Real.log t|)) := by
            rw [hth_abs]; ring
    calc _ ≤ |((2 / Real.pi) / t) * (Real.sin (β * thetaF t) + β * thetaF t * Real.cos (β * thetaF t))| +
            |β * ((2 / Real.pi) * (Real.log t + 1)) ^ 2 * (2 * Real.cos (β * thetaF t) - β * thetaF t * Real.sin (β * thetaF t))| := abs_add_le _ _
      _ ≤ _ := by linarith

lemma integral_pow_exp_Ioi_20 :
    (∫ t in Ioi (20 : ℝ), t ^ 4 * Real.exp (-t)) = 197304 * Real.exp (-20) ∧
    (∫ t in Ioi (20 : ℝ), t ^ 5 * Real.exp (-t)) = 4186520 * Real.exp (-20) ∧
    (∫ t in Ioi (20 : ℝ), t ^ 6 * Real.exp (-t)) = 89119120 * Real.exp (-20) := by
  have h5 := integral_pow5_exp_Ioi_iv 20 (by norm_num)
  have h4 : (∫ t in Ioi (20 : ℝ), t ^ 4 * Real.exp (-t)) = 197304 * Real.exp (-20) := by
    have hd : ∀ u ∈ Ioi (20 : ℝ),
        HasDerivAt (fun x => -(x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 24 * x + 24) * Real.exp (-x)) (u ^ 4 * Real.exp (-u)) u := by
      intro u _
      have h1 : HasDerivAt (fun x : ℝ => -(x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 24 * x + 24))
          (-(4 * u ^ 3 + 12 * u ^ 2 + 24 * u + 24)) u :=
        (((((hasDerivAt_pow 4 u).add ((hasDerivAt_pow 3 u).const_mul 4)).add
          ((hasDerivAt_pow 2 u).const_mul 12)).add ((hasDerivAt_id u).const_mul 24)).add_const 24).neg.congr_deriv (by ring)
      have h2 : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-u) * (-1)) u := by simpa using (hasDerivAt_id u).neg.exp
      exact (h1.mul h2).congr_deriv (by ring)
    have htop : Tendsto (fun x : ℝ => -(x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 24 * x + 24) * Real.exp (-x)) atTop (𝓝 0) := by
      have hcomb := ((((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).add
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).const_mul 4)).add
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul 12)).add
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 24)).add
        (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 24) |>.neg
      simp only [add_zero, mul_zero, neg_zero] at hcomb
      exact hcomb.congr fun x => by ring
    have h := integral_Ioi_of_hasDerivAt_of_tendsto (by fun_prop : Continuous _).continuousWithinAt hd
      ((integrableOn_pow_exp_neg_iv 4).mono_set (Ioi_subset_Ioi (by norm_num))) htop
    norm_num at h ⊢; linarith
  have h6 : (∫ t in Ioi (20 : ℝ), t ^ 6 * Real.exp (-t)) = 89119120 * Real.exp (-20) := by
    have hd : ∀ u ∈ Ioi (20 : ℝ),
        HasDerivAt (fun x => -(x ^ 6 + 6 * x ^ 5 + 30 * x ^ 4 + 120 * x ^ 3 + 360 * x ^ 2 + 720 * x + 720) * Real.exp (-x))
          (u ^ 6 * Real.exp (-u)) u := by
      intro u _
      have h1 : HasDerivAt (fun x : ℝ => -(x ^ 6 + 6 * x ^ 5 + 30 * x ^ 4 + 120 * x ^ 3 + 360 * x ^ 2 + 720 * x + 720))
          (-(6 * u ^ 5 + 30 * u ^ 4 + 120 * u ^ 3 + 360 * u ^ 2 + 720 * u + 720)) u :=
        (((((((hasDerivAt_pow 6 u).add ((hasDerivAt_pow 5 u).const_mul 6)).add
          ((hasDerivAt_pow 4 u).const_mul 30)).add ((hasDerivAt_pow 3 u).const_mul 120)).add
          ((hasDerivAt_pow 2 u).const_mul 360)).add ((hasDerivAt_id u).const_mul 720)).add_const 720).neg.congr_deriv (by ring)
      have h2 : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-u) * (-1)) u := by simpa using (hasDerivAt_id u).neg.exp
      exact (h1.mul h2).congr_deriv (by ring)
    have htop : Tendsto (fun x : ℝ => -(x ^ 6 + 6 * x ^ 5 + 30 * x ^ 4 + 120 * x ^ 3 + 360 * x ^ 2 + 720 * x + 720) * Real.exp (-x)) atTop (𝓝 0) := by
      have hcomb := ((((((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 6).add
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 5).const_mul 6)).add
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).const_mul 30)).add
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).const_mul 120)).add
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul 360)).add
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 720)).add
        (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 720) |>.neg
      simp only [add_zero, mul_zero, neg_zero] at hcomb
      exact hcomb.congr fun x => by ring
    have h := integral_Ioi_of_hasDerivAt_of_tendsto (by fun_prop : Continuous _).continuousWithinAt hd
      ((integrableOn_pow_exp_neg_iv 6).mono_set (Ioi_subset_Ioi (by norm_num))) htop
    norm_num at h ⊢; linarith
  exact ⟨h4, by norm_num at h5 ⊢; linarith, h6⟩

lemma log_le_div_six_of_ge_20 {t : ℝ} (ht : 20 ≤ t) : Real.log t ≤ t / 6 := by
  have h20 : Real.log 20 ≤ (13 / 3 : ℝ) * Real.log 2 := by
    have hle : (20 : ℝ) ^ 3 ≤ (2 : ℝ) ^ 13 := by norm_num
    have h := Real.log_le_log (by positivity) hle
    rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith
  have hdiv := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < t) (by norm_num : (0 : ℝ) < 20))
  rw [Real.log_div (by linarith) (by norm_num)] at hdiv
  have hlog2 := Real.log_two_lt_d9
  linarith

lemma head_tail_filon_bounds (m : ℕ) (hm : m ≤ 2) {β y : ℝ} (hβ0 : 0 ≤ β) :
    let K : ℝ → ℝ := if m = 0 then K0 y else if m = 1 then K1 y else K2 y
    let cH : ℝ := if m = 0 then 4300 else if m = 1 then 5100 else 110010
    (|∫ t in Ioc (0 : ℝ) (1 / 40), K t * g0F β t| + |∫ t in Ioi (20 : ℝ), K t * g0F β t| ≤
      β ^ 2 * (cH / SR)) ∧
    (m ≤ 1 → |∫ t in Ioc (0 : ℝ) (1 / 40), K t * g1F β t| + |∫ t in Ioi (20 : ℝ), K t * g1F β t| ≤
      β * ((2 * cH) / SR)) := by
  dsimp only
  have hK_bd : ∀ t : ℝ, 0 < t → |if m = 0 then K0 y t else if m = 1 then K1 y t else K2 y t| ≤ t ^ m * Real.exp (-t) := by
    intro t ht
    interval_cases m
    · simp only [↓reduceIte, K0, pow_zero, one_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    · simp only [Nat.one_ne_zero, ↓reduceIte, K1, pow_one, abs_mul, abs_neg, abs_of_pos ht, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, K2, abs_mul, abs_neg, abs_of_pos (sq_pos_of_pos ht), abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hg0_bd : ∀ t : ℝ, 0 < t → |g0F β t| ≤ (1 / 2) * β ^ 2 * (4 / Real.pi ^ 2) * (t ^ 2 * (Real.log t) ^ 2) := by
    intro t ht
    unfold g0F
    have h1 : 0 ≤ 1 - Real.cos (β * thetaF t) := by linarith [Real.cos_le_one (β * thetaF t)]
    have h2 : 1 - Real.cos (β * thetaF t) ≤ (β * thetaF t) ^ 2 / 2 := by
      have := cosqR_bounds (β * thetaF t)
      have hm := cosqR_mul (β * thetaF t)
      nlinarith [sq_nonneg (β * thetaF t)]
    rw [abs_of_nonneg h1]
    have heq : (β * thetaF t) ^ 2 / 2 = (1 / 2) * β ^ 2 * (4 / Real.pi ^ 2) * (t ^ 2 * (Real.log t) ^ 2) := by
      unfold thetaF; ring
    linarith
  have hg1_bd : ∀ t : ℝ, 0 < t → |g1F β t| ≤ β * (4 / Real.pi ^ 2) * (t ^ 2 * (Real.log t) ^ 2) := by
    intro t ht
    unfold g1F
    rw [abs_mul]
    have h1 : |Real.sin (β * thetaF t)| ≤ β * |thetaF t| := by
      have := Real.abs_sin_le_abs (x := β * thetaF t); rwa [abs_mul, abs_of_nonneg hβ0] at this
    calc |thetaF t| * |Real.sin (β * thetaF t)| ≤ |thetaF t| * (β * |thetaF t|) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = β * (thetaF t) ^ 2 := by rw [← mul_assoc, mul_comm |thetaF t| β, mul_assoc, ← sq, sq_abs]
      _ = β * (4 / Real.pi ^ 2) * (t ^ 2 * (Real.log t) ^ 2) := by unfold thetaF; ring
  -- Helper: head integral of t^(m+2) * (log t)^2 * exp(-t) on Ioc 0 (1/40)
  have hhead_int : (∫ t in Ioc (0 : ℝ) (1 / 40), t ^ m * Real.exp (-t) * (t ^ 2 * (Real.log t) ^ 2)) ≤
      (4 / 7) * ((1 / 40 : ℝ) ^ (m + 2) / ((m : ℝ) + 2)) := by
    have hmono : (∫ t in Ioc (0 : ℝ) (1 / 40), t ^ m * Real.exp (-t) * (t ^ 2 * (Real.log t) ^ 2)) ≤
        ∫ t in Ioc (0 : ℝ) (1 / 40), (4 / 7 : ℝ) * t ^ (m + 1) := by
      have hi1 : IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-t) * (t ^ 2 * (Real.log t) ^ 2)) (Ioc 0 (1 / 40)) := by
        have hdom : IntegrableOn (fun t : ℝ => (4 / 7 : ℝ) * t ^ (m + 1)) (Ioc 0 (1 / 40)) :=
          (by fun_prop : Continuous fun t : ℝ => (4 / 7 : ℝ) * t ^ (m + 1)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
        refine hdom.mono' ?_ ?_
        · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
          intro t ht; have ht0 : t ≠ 0 := ht.1.ne'
          exact (by fun_prop : ContinuousAt (fun x : ℝ => x ^ m * Real.exp (-x) * (x ^ 2 * (Real.log x) ^ 2)) t).continuousWithinAt
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have ht0 : 0 ≤ t := ht.1.le
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have hsq : t * (Real.log t) ^ 2 ≤ 4 / 7 := by
            have hsqrt := Real.sqrt_pos.mpr ht.1
            have h1 := x_mul_neg_log_le_inv_exp hsqrt; rw [Real.log_sqrt ht0] at h1
            have h2 : Real.sqrt t * (-Real.log t) ≤ 2 * Real.exp (-1) := by linarith
            have hnn : 0 ≤ Real.sqrt t * (-Real.log t) :=
              mul_nonneg hsqrt.le (neg_nonneg.mpr (Real.log_nonpos ht0 (by linarith [ht.2])))
            have h3 : (Real.sqrt t * (-Real.log t)) ^ 2 ≤ (2 * Real.exp (-1)) ^ 2 := by nlinarith
            have h4 : (Real.sqrt t * (-Real.log t)) ^ 2 = t * (Real.log t) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt ht0, neg_sq]
            have he := Real.exp_one_gt_d9
            have he2 : (2 * Real.exp (-1)) ^ 2 ≤ 4 / 7 := by
              rw [mul_pow, Real.exp_neg, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos (Real.exp_pos 1) 2) (by norm_num)]
              nlinarith
            linarith
          have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          calc t ^ m * Real.exp (-t) * (t ^ 2 * (Real.log t) ^ 2)
              ≤ t ^ m * 1 * (t ^ 2 * (Real.log t) ^ 2) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity)) (by positivity)
            _ = t ^ (m + 1) * (t * (Real.log t) ^ 2) := by rw [pow_succ]; ring
            _ ≤ t ^ (m + 1) * (4 / 7) := mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = (4 / 7) * t ^ (m + 1) := by ring
      refine setIntegral_mono_on hi1
        ((by fun_prop : Continuous fun t : ℝ => (4 / 7 : ℝ) * t ^ (m + 1)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        measurableSet_Ioc fun t ht => ?_
      have ht0 : 0 ≤ t := ht.1.le
      have hsq : t * (Real.log t) ^ 2 ≤ 4 / 7 := by
        have hsqrt := Real.sqrt_pos.mpr ht.1
        have h1 := x_mul_neg_log_le_inv_exp hsqrt; rw [Real.log_sqrt ht0] at h1
        have h2 : Real.sqrt t * (-Real.log t) ≤ 2 * Real.exp (-1) := by linarith
        have hnn : 0 ≤ Real.sqrt t * (-Real.log t) :=
          mul_nonneg hsqrt.le (neg_nonneg.mpr (Real.log_nonpos ht0 (by linarith [ht.2])))
        have h3 : (Real.sqrt t * (-Real.log t)) ^ 2 ≤ (2 * Real.exp (-1)) ^ 2 := by nlinarith
        have h4 : (Real.sqrt t * (-Real.log t)) ^ 2 = t * (Real.log t) ^ 2 := by rw [mul_pow, Real.sq_sqrt ht0, neg_sq]
        have he := Real.exp_one_gt_d9
        have he2 : (2 * Real.exp (-1)) ^ 2 ≤ 4 / 7 := by
          rw [mul_pow, Real.exp_neg, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos (Real.exp_pos 1) 2) (by norm_num)]
          nlinarith
        linarith
      have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc t ^ m * Real.exp (-t) * (t ^ 2 * (Real.log t) ^ 2)
          ≤ t ^ m * 1 * (t ^ 2 * (Real.log t) ^ 2) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity)) (by positivity)
        _ = t ^ (m + 1) * (t * (Real.log t) ^ 2) := by rw [pow_succ]; ring
        _ ≤ t ^ (m + 1) * (4 / 7) := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (4 / 7) * t ^ (m + 1) := by ring
    have hrhs : (∫ t in Ioc (0 : ℝ) (1 / 40), (4 / 7 : ℝ) * t ^ (m + 1)) =
        (4 / 7) * ((1 / 40 : ℝ) ^ (m + 2) / ((m : ℝ) + 2)) := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 40),
        intervalIntegral.integral_const_mul, integral_pow]
      push_cast; norm_num; ring
    linarith
  -- Helper: tail integral of t^(m+2) * (log t)^2 * exp(-t) on Ioi 20
  have htail_int : (∫ t in Ioi (20 : ℝ), t ^ m * Real.exp (-t) * (t ^ 2 * (Real.log t) ^ 2)) ≤
      (1 / 36) * ∫ t in Ioi (20 : ℝ), t ^ (m + 4) * Real.exp (-t) := by
    have hi_rhs : IntegrableOn (fun t : ℝ => (1 / 36 : ℝ) * (t ^ (m + 4) * Real.exp (-t))) (Ioi 20) :=
      ((integrableOn_pow_exp_neg_iv (m + 4)).mono_set (Ioi_subset_Ioi (by norm_num))).const_mul (1 / 36)
    have hi_lhs : IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-t) * (t ^ 2 * (Real.log t) ^ 2)) (Ioi 20) := by
      refine hi_rhs.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        intro t (ht : 20 < t); have ht0 : t ≠ 0 := by linarith
        exact (by fun_prop : ContinuousAt (fun x : ℝ => x ^ m * Real.exp (-x) * (x ^ 2 * (Real.log x) ^ 2)) t).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 20 < t)
        have ht0 : 0 ≤ t := by linarith
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hlg := log_le_div_six_of_ge_20 ht.le
        have hlg_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
        have hsq : (Real.log t) ^ 2 ≤ (t / 6) ^ 2 := by nlinarith
        have hpow : t ^ (m + 4) = t ^ m * t ^ 4 := pow_add t m 4
        calc t ^ m * Real.exp (-t) * (t ^ 2 * (Real.log t) ^ 2)
            ≤ t ^ m * Real.exp (-t) * (t ^ 2 * (t / 6) ^ 2) := by gcongr
          _ = (1 / 36) * (t ^ (m + 4) * Real.exp (-t)) := by rw [hpow]; ring
    rw [← integral_const_mul]
    refine setIntegral_mono_on hi_lhs hi_rhs measurableSet_Ioi fun t (ht : 20 < t) => ?_
    have hlg := log_le_div_six_of_ge_20 ht.le
    have hlg_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
    have hsq : (Real.log t) ^ 2 ≤ (t / 6) ^ 2 := by nlinarith
    have hpow : t ^ (m + 4) = t ^ m * t ^ 4 := pow_add t m 4
    have ht0 : 0 ≤ t := by linarith
    calc t ^ m * Real.exp (-t) * (t ^ 2 * (Real.log t) ^ 2)
        ≤ t ^ m * Real.exp (-t) * (t ^ 2 * (t / 6) ^ 2) := by gcongr
      _ = (1 / 36) * (t ^ (m + 4) * Real.exp (-t)) := by rw [hpow]; ring
  -- Numerical bound on (1/2) * (4/π^2) * (head + tail) ≤ cH / SR
  have hnum : (1 / 2) * (4 / Real.pi ^ 2) *
      ((4 / 7) * ((1 / 40 : ℝ) ^ (m + 2) / ((m : ℝ) + 2)) + (1 / 36) * ∫ t in Ioi (20 : ℝ), t ^ (m + 4) * Real.exp (-t)) ≤
      (if m = 0 then (4300 : ℝ) else if m = 1 then 5100 else 110010) / SR := by
    have hpi := Real.pi_gt_d20
    have h4pi2 : 4 / Real.pi ^ 2 ≤ 41 / 100 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos Real.pi_pos) (by norm_num)]; nlinarith
    have he := Real.exp_one_gt_d9
    have he20 : Real.exp (-20) ≤ (2.7182818283 : ℝ) ^ (-20 : ℤ) := by
      rw [Real.exp_neg, zpow_neg]
      refine inv_anti₀ (by positivity) ?_
      rw [show (20 : ℝ) = (20 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) he.le 20
    obtain ⟨hi4, hi5, hi6⟩ := integral_pow_exp_Ioi_20
    interval_cases m
    · simp only [↓reduceIte, Nat.cast_zero, zero_add]
      rw [hi4]
      have h1 : (4 / 7 : ℝ) * ((1 / 40 : ℝ) ^ 2 / 2) + (1 / 36) * (197304 * Real.exp (-20)) ≤
          (4 / 7 : ℝ) * ((1 / 40 : ℝ) ^ 2 / 2) + (1 / 36) * (197304 * (2.7182818283 : ℝ) ^ (-20 : ℤ)) := by gcongr
      calc _ ≤ (1 / 2) * (41 / 100) * ((4 / 7 : ℝ) * ((1 / 40 : ℝ) ^ 2 / 2) + (1 / 36) * (197304 * (2.7182818283 : ℝ) ^ (-20 : ℤ))) := by
            have hnn : 0 ≤ (4 / 7 : ℝ) * ((1 / 40 : ℝ) ^ 2 / 2) + (1 / 36) * (197304 * Real.exp (-20)) := by positivity
            exact mul_le_mul (by linarith) h1 hnn (by norm_num)
        _ ≤ 4300 / SR := by norm_num [SR, S]
    · simp only [Nat.one_ne_zero, ↓reduceIte, Nat.cast_one]
      rw [show (1 + 4 : ℕ) = 5 by rfl, hi5]
      have h1 : (4 / 7 : ℝ) * ((1 / 40 : ℝ) ^ 3 / (1 + 2)) + (1 / 36) * (4186520 * Real.exp (-20)) ≤
          (4 / 7 : ℝ) * ((1 / 40 : ℝ) ^ 3 / 3) + (1 / 36) * (4186520 * (2.7182818283 : ℝ) ^ (-20 : ℤ)) := by
        rw [show (1 + 2 : ℝ) = 3 by norm_num]; gcongr
      calc _ ≤ (1 / 2) * (41 / 100) * ((4 / 7 : ℝ) * ((1 / 40 : ℝ) ^ 3 / 3) + (1 / 36) * (4186520 * (2.7182818283 : ℝ) ^ (-20 : ℤ))) := by
            have hnn : 0 ≤ (4 / 7 : ℝ) * ((1 / 40 : ℝ) ^ 3 / (1 + 2)) + (1 / 36) * (4186520 * Real.exp (-20)) := by positivity
            exact mul_le_mul (by linarith) h1 hnn (by norm_num)
        _ ≤ 5100 / SR := by norm_num [SR, S]
    · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, Nat.cast_ofNat]
      rw [show (2 + 4 : ℕ) = 6 by rfl, hi6]
      have h1 : (4 / 7 : ℝ) * ((1 / 40 : ℝ) ^ 4 / (2 + 2)) + (1 / 36) * (89119120 * Real.exp (-20)) ≤
          (4 / 7 : ℝ) * ((1 / 40 : ℝ) ^ 4 / 4) + (1 / 36) * (89119120 * (2.7182818283 : ℝ) ^ (-20 : ℤ)) := by
        rw [show (2 + 2 : ℝ) = 4 by norm_num]; gcongr
      calc _ ≤ (1 / 2) * (41 / 100) * ((4 / 7 : ℝ) * ((1 / 40 : ℝ) ^ 4 / 4) + (1 / 36) * (89119120 * (2.7182818283 : ℝ) ^ (-20 : ℤ))) := by
            have hnn : 0 ≤ (4 / 7 : ℝ) * ((1 / 40 : ℝ) ^ 4 / (2 + 2)) + (1 / 36) * (89119120 * Real.exp (-20)) := by positivity
            exact mul_le_mul (by linarith) h1 hnn (by norm_num)
        _ ≤ 110010 / SR := by norm_num [SR, S]
  -- Finish both g0F and g1F by integral_mono_of_nonneg + hnum!
  have hi_dom_head : IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-t) * (t ^ 2 * (Real.log t) ^ 2)) (Ioc 0 (1 / 40)) := by
    have hdom : IntegrableOn (fun t : ℝ => (4 / 7 : ℝ) * t ^ (m + 1)) (Ioc 0 (1 / 40)) :=
      (by fun_prop : Continuous fun t : ℝ => (4 / 7 : ℝ) * t ^ (m + 1)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    refine hdom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      intro t ht; have ht0 : t ≠ 0 := ht.1.ne'
      exact (by fun_prop : ContinuousAt (fun x : ℝ => x ^ m * Real.exp (-x) * (x ^ 2 * (Real.log x) ^ 2)) t).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 ≤ t := ht.1.le
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hsq : t * (Real.log t) ^ 2 ≤ 4 / 7 := by
        have hsqrt := Real.sqrt_pos.mpr ht.1
        have h1 := x_mul_neg_log_le_inv_exp hsqrt; rw [Real.log_sqrt ht0] at h1
        have h2 : Real.sqrt t * (-Real.log t) ≤ 2 * Real.exp (-1) := by linarith
        have hnn : 0 ≤ Real.sqrt t * (-Real.log t) :=
          mul_nonneg hsqrt.le (neg_nonneg.mpr (Real.log_nonpos ht0 (by linarith [ht.2])))
        have h3 : (Real.sqrt t * (-Real.log t)) ^ 2 ≤ (2 * Real.exp (-1)) ^ 2 := by nlinarith
        have h4 : (Real.sqrt t * (-Real.log t)) ^ 2 = t * (Real.log t) ^ 2 := by rw [mul_pow, Real.sq_sqrt ht0, neg_sq]
        have he := Real.exp_one_gt_d9
        have he2 : (2 * Real.exp (-1)) ^ 2 ≤ 4 / 7 := by
          rw [mul_pow, Real.exp_neg, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos (Real.exp_pos 1) 2) (by norm_num)]
          nlinarith
        linarith
      have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc t ^ m * Real.exp (-t) * (t ^ 2 * (Real.log t) ^ 2)
          ≤ t ^ m * 1 * (t ^ 2 * (Real.log t) ^ 2) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity)) (by positivity)
        _ = t ^ (m + 1) * (t * (Real.log t) ^ 2) := by rw [pow_succ]; ring
        _ ≤ t ^ (m + 1) * (4 / 7) := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (4 / 7) * t ^ (m + 1) := by ring
  have hi_dom_tail : IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-t) * (t ^ 2 * (Real.log t) ^ 2)) (Ioi 20) := by
    have hi_rhs : IntegrableOn (fun t : ℝ => (1 / 36 : ℝ) * (t ^ (m + 4) * Real.exp (-t))) (Ioi 20) :=
      ((integrableOn_pow_exp_neg_iv (m + 4)).mono_set (Ioi_subset_Ioi (by norm_num))).const_mul (1 / 36)
    refine hi_rhs.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t (ht : 20 < t); have ht0 : t ≠ 0 := by linarith
      exact (by fun_prop : ContinuousAt (fun x : ℝ => x ^ m * Real.exp (-x) * (x ^ 2 * (Real.log x) ^ 2)) t).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 20 < t)
      have ht0 : 0 ≤ t := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hlg := log_le_div_six_of_ge_20 ht.le
      have hlg_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
      have hsq : (Real.log t) ^ 2 ≤ (t / 6) ^ 2 := by nlinarith
      have hpow : t ^ (m + 4) = t ^ m * t ^ 4 := pow_add t m 4
      calc t ^ m * Real.exp (-t) * (t ^ 2 * (Real.log t) ^ 2)
          ≤ t ^ m * Real.exp (-t) * (t ^ 2 * (t / 6) ^ 2) := by gcongr
        _ = (1 / 36) * (t ^ (m + 4) * Real.exp (-t)) := by rw [hpow]; ring
  set K : ℝ → ℝ := if m = 0 then K0 y else if m = 1 then K1 y else K2 y
  have hK_bd' : ∀ t : ℝ, 0 < t → |K t| ≤ t ^ m * Real.exp (-t) := fun t ht => by
    dsimp only [K]; split_ifs with h0 h1
    · simpa [h0] using hK_bd t ht
    · simpa [h0, h1] using hK_bd t ht
    · simpa [h0, h1] using hK_bd t ht
  have hK_cont : Continuous K := by
    dsimp only [K]; split_ifs <;> [unfold K0; unfold K1; unfold K2] <;> fun_prop
  constructor
  · have hA : |∫ t in Ioc (0 : ℝ) (1 / 40), K t * g0F β t| ≤
        (1 / 2) * β ^ 2 * (4 / Real.pi ^ 2) * ∫ t in Ioc (0 : ℝ) (1 / 40), t ^ m * Real.exp (-t) * (t ^ 2 * (Real.log t) ^ 2) := by
      rw [← integral_const_mul]
      calc |∫ t in Ioc (0 : ℝ) (1 / 40), K t * g0F β t|
          ≤ ∫ t in Ioc (0 : ℝ) (1 / 40), |K t * g0F β t| := by
            have hni := norm_integral_le_integral_norm (μ := volume.restrict (Ioc (0 : ℝ) (1 / 40))) (fun t => K t * g0F β t)
            simp only [Real.norm_eq_abs] at hni; exact hni
        _ ≤ _ := by
            refine setIntegral_mono_on ?_ (hi_dom_head.const_mul _) measurableSet_Ioc fun t ht => ?_
            · refine (hi_dom_head.const_mul ((1 / 2) * β ^ 2 * (4 / Real.pi ^ 2))).mono' ?_ ?_
              · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
                intro u hu; have hu0 : u ≠ 0 := hu.1.ne'
                exact (hK_cont.continuousAt.mul (by unfold g0F thetaF; fun_prop)).abs.continuousWithinAt
              · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
                have hu0 : 0 ≤ u := hu.1.le
                rw [Real.norm_eq_abs, abs_abs, abs_mul]
                exact (mul_le_mul (hK_bd' u hu.1) (hg0_bd u hu.1) (abs_nonneg _) (by positivity)).trans_eq (by ring)
            · have ht0 : 0 ≤ t := ht.1.le
              rw [abs_mul]
              exact (mul_le_mul (hK_bd' t ht.1) (hg0_bd t ht.1) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hB : |∫ t in Ioi (20 : ℝ), K t * g0F β t| ≤
        (1 / 2) * β ^ 2 * (4 / Real.pi ^ 2) * ∫ t in Ioi (20 : ℝ), t ^ m * Real.exp (-t) * (t ^ 2 * (Real.log t) ^ 2) := by
      rw [← integral_const_mul]
      calc |∫ t in Ioi (20 : ℝ), K t * g0F β t|
          ≤ ∫ t in Ioi (20 : ℝ), |K t * g0F β t| := by
            have hni := norm_integral_le_integral_norm (μ := volume.restrict (Ioi (20 : ℝ))) (fun t => K t * g0F β t)
            simp only [Real.norm_eq_abs] at hni; exact hni
        _ ≤ _ := by
            refine setIntegral_mono_on ?_ (hi_dom_tail.const_mul _) measurableSet_Ioi fun t (ht : 20 < t) => ?_
            · refine (hi_dom_tail.const_mul ((1 / 2) * β ^ 2 * (4 / Real.pi ^ 2))).mono' ?_ ?_
              · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
                intro u (hu : 20 < u); have hu0 : u ≠ 0 := by linarith
                exact (hK_cont.continuousAt.mul (by unfold g0F thetaF; fun_prop)).abs.continuousWithinAt
              · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 20 < u)
                have hu0 : 0 ≤ u := by linarith
                rw [Real.norm_eq_abs, abs_abs, abs_mul]
                exact (mul_le_mul (hK_bd' u (by linarith)) (hg0_bd u (by linarith)) (abs_nonneg _) (by positivity)).trans_eq (by ring)
            · have ht0 : 0 ≤ t := by linarith
              rw [abs_mul]
              exact (mul_le_mul (hK_bd' t (by linarith)) (hg0_bd t (by linarith)) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hcomb := add_le_add hA hB
    have h1 : (1 / 2) * β ^ 2 * (4 / Real.pi ^ 2) *
        ((∫ t in Ioc (0 : ℝ) (1 / 40), t ^ m * Real.exp (-t) * (t ^ 2 * (Real.log t) ^ 2)) +
          ∫ t in Ioi (20 : ℝ), t ^ m * Real.exp (-t) * (t ^ 2 * (Real.log t) ^ 2)) ≤
        β ^ 2 * ((if m = 0 then (4300 : ℝ) else if m = 1 then 5100 else 110010) / SR) := by
      have ha := mul_le_mul_of_nonneg_left (add_le_add hhead_int htail_int) (by positivity : 0 ≤ (1 / 2) * β ^ 2 * (4 / Real.pi ^ 2))
      have h2 := mul_le_mul_of_nonneg_left hnum (sq_nonneg β)
      have heq : (1 / 2) * β ^ 2 * (4 / Real.pi ^ 2) *
          ((4 / 7) * ((1 / 40 : ℝ) ^ (m + 2) / ((m : ℝ) + 2)) + (1 / 36) * ∫ t in Ioi (20 : ℝ), t ^ (m + 4) * Real.exp (-t)) =
          β ^ 2 * ((1 / 2) * (4 / Real.pi ^ 2) *
            ((4 / 7) * ((1 / 40 : ℝ) ^ (m + 2) / ((m : ℝ) + 2)) + (1 / 36) * ∫ t in Ioi (20 : ℝ), t ^ (m + 4) * Real.exp (-t))) := by ring
      linarith
    rw [mul_add] at h1; linarith
  · intro _
    have hA : |∫ t in Ioc (0 : ℝ) (1 / 40), K t * g1F β t| ≤
        β * (4 / Real.pi ^ 2) * ∫ t in Ioc (0 : ℝ) (1 / 40), t ^ m * Real.exp (-t) * (t ^ 2 * (Real.log t) ^ 2) := by
      rw [← integral_const_mul]
      calc |∫ t in Ioc (0 : ℝ) (1 / 40), K t * g1F β t|
          ≤ ∫ t in Ioc (0 : ℝ) (1 / 40), |K t * g1F β t| := by
            have hni := norm_integral_le_integral_norm (μ := volume.restrict (Ioc (0 : ℝ) (1 / 40))) (fun t => K t * g1F β t)
            simp only [Real.norm_eq_abs] at hni; exact hni
        _ ≤ _ := by
            refine setIntegral_mono_on ?_ (hi_dom_head.const_mul _) measurableSet_Ioc fun t ht => ?_
            · refine (hi_dom_head.const_mul (β * (4 / Real.pi ^ 2))).mono' ?_ ?_
              · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
                intro u hu; have hu0 : u ≠ 0 := hu.1.ne'
                exact (hK_cont.continuousAt.mul (by unfold g1F thetaF; fun_prop)).abs.continuousWithinAt
              · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
                have hu0 : 0 ≤ u := hu.1.le
                rw [Real.norm_eq_abs, abs_abs, abs_mul]
                exact (mul_le_mul (hK_bd' u hu.1) (hg1_bd u hu.1) (abs_nonneg _) (by positivity)).trans_eq (by ring)
            · have ht0 : 0 ≤ t := ht.1.le
              rw [abs_mul]
              exact (mul_le_mul (hK_bd' t ht.1) (hg1_bd t ht.1) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hB : |∫ t in Ioi (20 : ℝ), K t * g1F β t| ≤
        β * (4 / Real.pi ^ 2) * ∫ t in Ioi (20 : ℝ), t ^ m * Real.exp (-t) * (t ^ 2 * (Real.log t) ^ 2) := by
      rw [← integral_const_mul]
      calc |∫ t in Ioi (20 : ℝ), K t * g1F β t|
          ≤ ∫ t in Ioi (20 : ℝ), |K t * g1F β t| := by
            have hni := norm_integral_le_integral_norm (μ := volume.restrict (Ioi (20 : ℝ))) (fun t => K t * g1F β t)
            simp only [Real.norm_eq_abs] at hni; exact hni
        _ ≤ _ := by
            refine setIntegral_mono_on ?_ (hi_dom_tail.const_mul _) measurableSet_Ioi fun t (ht : 20 < t) => ?_
            · refine (hi_dom_tail.const_mul (β * (4 / Real.pi ^ 2))).mono' ?_ ?_
              · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
                intro u (hu : 20 < u); have hu0 : u ≠ 0 := by linarith
                exact (hK_cont.continuousAt.mul (by unfold g1F thetaF; fun_prop)).abs.continuousWithinAt
              · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 20 < u)
                have hu0 : 0 ≤ u := by linarith
                rw [Real.norm_eq_abs, abs_abs, abs_mul]
                exact (mul_le_mul (hK_bd' u (by linarith)) (hg1_bd u (by linarith)) (abs_nonneg _) (by positivity)).trans_eq (by ring)
            · have ht0 : 0 ≤ t := by linarith
              rw [abs_mul]
              exact (mul_le_mul (hK_bd' t (by linarith)) (hg1_bd t (by linarith)) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hcomb := add_le_add hA hB
    have h1 := mul_le_mul_of_nonneg_left (add_le_add hhead_int htail_int) (by positivity : 0 ≤ β * (4 / Real.pi ^ 2))
    have h2 := mul_le_mul_of_nonneg_left hnum (by linarith : 0 ≤ 2 * β)
    have heq1 : 2 * β * ((1 / 2) * (4 / Real.pi ^ 2) *
        ((4 / 7) * ((1 / 40 : ℝ) ^ (m + 2) / ((m : ℝ) + 2)) + (1 / 36) * ∫ t in Ioi (20 : ℝ), t ^ (m + 4) * Real.exp (-t))) =
        β * (4 / Real.pi ^ 2) *
          ((4 / 7) * ((1 / 40 : ℝ) ^ (m + 2) / ((m : ℝ) + 2)) + (1 / 36) * ∫ t in Ioi (20 : ℝ), t ^ (m + 4) * Real.exp (-t)) := by ring
    have heq2 : 2 * β * ((if m = 0 then (4300 : ℝ) else if m = 1 then 5100 else 110010) / SR) =
        β * (2 * (if m = 0 then (4300 : ℝ) else if m = 1 then 5100 else 110010) / SR) := by ring
    rw [mul_add] at h1; linarith

/-! #### Upper-Bound (`le_hi`) Helpers, Integrability, Grid Splitting, and `filonErrLoop` Soundness -/

lemma Iv.le_hi_add {A B : Iv} {x y : ℝ} (hx : x ≤ (A.hi : ℝ) / SR) (hy : y ≤ (B.hi : ℝ) / SR) :
    x + y ≤ ((Iv.add A B).hi : ℝ) / SR := by
  dsimp only [Iv.add]; push_cast; rw [add_div]; linarith

lemma Iv.le_hi_mul {A B : Iv} {x y : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ (A.hi : ℝ) / SR)
    (hy0 : 0 ≤ y) (hy : y ≤ (B.hi : ℝ) / SR) :
    x * y ≤ ((Iv.mul A B).hi : ℝ) / SR := by
  dsimp only [Iv.mul]
  have hS : (0 : ℤ) < S := by norm_num [S]
  have hmax : A.hi * B.hi ≤ max (max (A.lo * B.lo) (A.lo * B.hi)) (max (A.hi * B.lo) (A.hi * B.hi)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hle : ((A.hi * B.hi : ℤ) : ℝ) / SR ≤
      ((cdiv (max (max (A.lo * B.lo) (A.lo * B.hi)) (max (A.hi * B.lo) (A.hi * B.hi))) S : ℤ) : ℝ) := by
    refine (div_le_div_of_nonneg_right (Int.cast_le.mpr hmax) SR_pos.le).trans ?_
    simpa [SR] using div_le_cdiv (a := max (max (A.lo * B.lo) (A.lo * B.hi)) (max (A.hi * B.lo) (A.hi * B.hi))) hS
  have hA_nn : 0 ≤ (A.hi : ℝ) / SR := hx0.trans hx
  calc x * y ≤ ((A.hi : ℝ) / SR) * ((B.hi : ℝ) / SR) := mul_le_mul hx hy hy0 hA_nn
    _ = (((A.hi * B.hi : ℤ) : ℝ) / SR) / SR := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right hle SR_pos.le

lemma Iv.le_hi_scalePos {t : ℤ} (ht : 0 ≤ t) {A : Iv} {x : ℝ} (hx : x ≤ (A.hi : ℝ) / SR) :
    ((t : ℝ) / SR) * x ≤ ((scalePos t A).hi : ℝ) / SR := by
  dsimp only [scalePos]
  rw [cdivN_eq _ (by norm_num)]
  have htR : (0 : ℝ) ≤ (t : ℝ) / SR := div_nonneg (int_cast_nn ht) SR_pos.le
  have hS : (0 : ℤ) < S := by norm_num [S]
  have hS_eq : ((100000000 : ℕ) : ℤ) = S := rfl
  rw [hS_eq]
  calc ((t : ℝ) / SR) * x ≤ ((t : ℝ) / SR) * ((A.hi : ℝ) / SR) := mul_le_mul_of_nonneg_left hx htR
    _ = (((t * A.hi : ℤ) : ℝ) / SR) / SR := by push_cast; ring
    _ ≤ ((cdiv (t * A.hi) S : ℤ) : ℝ) / SR := div_le_div_of_nonneg_right (div_le_cdiv hS) SR_pos.le

lemma Iv.le_hi_scaleInt {n : ℤ} (hn : 0 ≤ n) {A : Iv} {x : ℝ} (hx : x ≤ (A.hi : ℝ) / SR) :
    (n : ℝ) * x ≤ ((scaleInt n A).hi : ℝ) / SR := by
  dsimp only [scaleInt]; push_cast; rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hx (int_cast_nn hn)

lemma integrableOn_tpow_logsq_exp (m : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-t) * (t ^ 2 * (Real.log t) ^ 2)) (Ioi 0) := by
  have hi_head : IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-t) * (t ^ 2 * (Real.log t) ^ 2)) (Ioc 0 (1 / 40)) := by
    have hdom : IntegrableOn (fun t : ℝ => (4 / 7 : ℝ) * t ^ (m + 1)) (Ioc 0 (1 / 40)) :=
      (by fun_prop : Continuous fun t : ℝ => (4 / 7 : ℝ) * t ^ (m + 1)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    refine hdom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      intro t ht; have ht0 : t ≠ 0 := ht.1.ne'
      exact (by fun_prop : ContinuousAt (fun x : ℝ => x ^ m * Real.exp (-x) * (x ^ 2 * (Real.log x) ^ 2)) t).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 ≤ t := ht.1.le
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hsq : t * (Real.log t) ^ 2 ≤ 4 / 7 := by
        have hsqrt := Real.sqrt_pos.mpr ht.1
        have h1 := x_mul_neg_log_le_inv_exp hsqrt; rw [Real.log_sqrt ht0] at h1
        have h2 : Real.sqrt t * (-Real.log t) ≤ 2 * Real.exp (-1) := by linarith
        have hnn : 0 ≤ Real.sqrt t * (-Real.log t) :=
          mul_nonneg hsqrt.le (neg_nonneg.mpr (Real.log_nonpos ht0 (by linarith [ht.2])))
        have h3 : (Real.sqrt t * (-Real.log t)) ^ 2 ≤ (2 * Real.exp (-1)) ^ 2 := by nlinarith
        have h4 : (Real.sqrt t * (-Real.log t)) ^ 2 = t * (Real.log t) ^ 2 := by rw [mul_pow, Real.sq_sqrt ht0, neg_sq]
        have he := Real.exp_one_gt_d9
        have he2 : (2 * Real.exp (-1)) ^ 2 ≤ 4 / 7 := by
          rw [mul_pow, Real.exp_neg, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos (Real.exp_pos 1) 2) (by norm_num)]
          nlinarith
        linarith
      have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc t ^ m * Real.exp (-t) * (t ^ 2 * (Real.log t) ^ 2)
          ≤ t ^ m * 1 * (t ^ 2 * (Real.log t) ^ 2) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity)) (by positivity)
        _ = t ^ (m + 1) * (t * (Real.log t) ^ 2) := by rw [pow_succ]; ring
        _ ≤ t ^ (m + 1) * (4 / 7) := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (4 / 7) * t ^ (m + 1) := by ring
  have hi_mid : IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-t) * (t ^ 2 * (Real.log t) ^ 2)) (Ioc (1 / 40) 20) := by
    have hcont : ContinuousOn (fun t : ℝ => t ^ m * Real.exp (-t) * (t ^ 2 * (Real.log t) ^ 2)) (Icc (1 / 40) 20) := by
      intro t ht; have ht0 : t ≠ 0 := by linarith [ht.1]
      exact (by fun_prop : ContinuousAt (fun x : ℝ => x ^ m * Real.exp (-x) * (x ^ 2 * (Real.log x) ^ 2)) t).continuousWithinAt
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hi_tail : IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-t) * (t ^ 2 * (Real.log t) ^ 2)) (Ioi 20) := by
    have hi_rhs : IntegrableOn (fun t : ℝ => (1 / 36 : ℝ) * (t ^ (m + 4) * Real.exp (-t))) (Ioi 20) :=
      ((integrableOn_pow_exp_neg_iv (m + 4)).mono_set (Ioi_subset_Ioi (by norm_num))).const_mul (1 / 36)
    refine hi_rhs.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t (ht : 20 < t); have ht0 : t ≠ 0 := by linarith
      exact (by fun_prop : ContinuousAt (fun x : ℝ => x ^ m * Real.exp (-x) * (x ^ 2 * (Real.log x) ^ 2)) t).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 20 < t)
      have ht0 : 0 ≤ t := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hlg := log_le_div_six_of_ge_20 ht.le
      have hlg_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
      have hsq : (Real.log t) ^ 2 ≤ (t / 6) ^ 2 := by nlinarith
      have hpow : t ^ (m + 4) = t ^ m * t ^ 4 := pow_add t m 4
      calc t ^ m * Real.exp (-t) * (t ^ 2 * (Real.log t) ^ 2)
          ≤ t ^ m * Real.exp (-t) * (t ^ 2 * (t / 6) ^ 2) := by gcongr
        _ = (1 / 36) * (t ^ (m + 4) * Real.exp (-t)) := by rw [hpow]; ring
  have hu1 : Ioc (0 : ℝ) (1 / 40) ∪ Ioc (1 / 40) 20 = Ioc 0 20 := Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)
  have hu2 : Ioc (0 : ℝ) 20 ∪ Ioi 20 = Ioi 0 := Ioc_union_Ioi_eq_Ioi (by norm_num)
  rw [← hu2, ← hu1]
  exact (hi_head.union hi_mid).union hi_tail

lemma integrableOn_K_mul_g (m : ℕ) (hm : m ≤ 2) {β y : ℝ} (hβ0 : 0 ≤ β) :
    let K : ℝ → ℝ := if m = 0 then K0 y else if m = 1 then K1 y else K2 y
    IntegrableOn (fun t => K t * g0F β t) (Ioi 0) ∧
    IntegrableOn (fun t => K t * g1F β t) (Ioi 0) := by
  dsimp only
  set K : ℝ → ℝ := if m = 0 then K0 y else if m = 1 then K1 y else K2 y
  have hK_cont : Continuous K := by dsimp only [K]; split_ifs <;> [unfold K0; unfold K1; unfold K2] <;> fun_prop
  have hK_bd : ∀ t : ℝ, 0 < t → |K t| ≤ t ^ m * Real.exp (-t) := by
    intro t ht; dsimp only [K]
    interval_cases m
    · simp only [↓reduceIte, K0, pow_zero, one_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    · simp only [Nat.one_ne_zero, ↓reduceIte, K1, pow_one, abs_mul, abs_neg, abs_of_pos ht, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, K2, abs_mul, abs_neg, abs_of_pos (sq_pos_of_pos ht), abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hdom := integrableOn_tpow_logsq_exp m
  constructor
  · refine (hdom.const_mul ((1 / 2) * β ^ 2 * (4 / Real.pi ^ 2))).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t (ht : 0 < t); have ht0 : t ≠ 0 := ht.ne'
      exact (hK_cont.continuousAt.mul (by unfold g0F thetaF; fun_prop)).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [Real.norm_eq_abs, abs_mul]
      have hg0 : |g0F β t| ≤ (1 / 2) * β ^ 2 * (4 / Real.pi ^ 2) * (t ^ 2 * (Real.log t) ^ 2) := by
        unfold g0F
        have h1 : 0 ≤ 1 - Real.cos (β * thetaF t) := by linarith [Real.cos_le_one (β * thetaF t)]
        have h2 : 1 - Real.cos (β * thetaF t) ≤ (β * thetaF t) ^ 2 / 2 := by
          have := cosqR_bounds (β * thetaF t); have hm := cosqR_mul (β * thetaF t); nlinarith [sq_nonneg (β * thetaF t)]
        rw [abs_of_nonneg h1]
        have heq : (β * thetaF t) ^ 2 / 2 = (1 / 2) * β ^ 2 * (4 / Real.pi ^ 2) * (t ^ 2 * (Real.log t) ^ 2) := by
          unfold thetaF; ring
        linarith
      exact (mul_le_mul (hK_bd t ht) hg0 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  · refine (hdom.const_mul (β * (4 / Real.pi ^ 2))).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t (ht : 0 < t); have ht0 : t ≠ 0 := ht.ne'
      exact (hK_cont.continuousAt.mul (by unfold g1F thetaF; fun_prop)).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [Real.norm_eq_abs, abs_mul]
      have hg1 : |g1F β t| ≤ β * (4 / Real.pi ^ 2) * (t ^ 2 * (Real.log t) ^ 2) := by
        unfold g1F; rw [abs_mul]
        have h1 : |Real.sin (β * thetaF t)| ≤ β * |thetaF t| := by
          have := Real.abs_sin_le_abs (x := β * thetaF t); rwa [abs_mul, abs_of_nonneg hβ0] at this
        calc |thetaF t| * |Real.sin (β * thetaF t)| ≤ |thetaF t| * (β * |thetaF t|) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          _ = β * (thetaF t) ^ 2 := by rw [← mul_assoc, mul_comm |thetaF t| β, mul_assoc, ← sq, sq_abs]
          _ = β * (4 / Real.pi ^ 2) * (t ^ 2 * (Real.log t) ^ 2) := by unfold thetaF; ring
      exact (mul_le_mul (hK_bd t ht) hg1 (abs_nonneg _) (by positivity)).trans_eq (by ring)

lemma integral_Ioi_split_filon {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    (∫ t in Ioi (0 : ℝ), f t) =
      (∫ t in Ioc (0 : ℝ) (1 / 40), f t) + (∫ t in (1 / 40 : ℝ)..20, f t) + (∫ t in Ioi (20 : ℝ), f t) := by
  have h1 : Ioc (0 : ℝ) 20 ∪ Ioi 20 = Ioi 0 := Ioc_union_Ioi_eq_Ioi (by norm_num)
  have h2 : Ioc (0 : ℝ) (1 / 40) ∪ Ioc (1 / 40) 20 = Ioc 0 20 := Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)
  have hd1 : Disjoint (Ioc (0 : ℝ) 20) (Ioi 20) := disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
  have hd2 : Disjoint (Ioc (0 : ℝ) (1 / 40)) (Ioc (1 / 40) 20) := disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2.1
  have hf_020 : IntegrableOn f (Ioc 0 20) := hf.mono_set Ioc_subset_Ioi_self
  rw [← h1, setIntegral_union hd1 measurableSet_Ioi hf_020 (hf.mono_set (Ioi_subset_Ioi (by norm_num))),
      ← h2, setIntegral_union hd2 measurableSet_Ioc (hf_020.mono_set (Ioc_subset_Ioc_right (by norm_num)))
        (hf_020.mono_set (Ioc_subset_Ioc_left (by norm_num))),
      intervalIntegral.integral_of_le (by norm_num : (1 / 40 : ℝ) ≤ 20)]

lemma integral_list_split (f : ℝ → ℝ) :
    ∀ (ts : List ℝ), ts.Pairwise (· < ·) → 2 ≤ ts.length →
      ∀ (a0 bE : ℝ), ts.head? = some a0 → ts.getLast? = some bE → ContinuousOn f (Icc a0 bE) →
        (∫ t in a0..bE, f t) = (List.zipWith (fun a b => ∫ t in a..b, f t) ts ts.tail).sum := by
  intro ts
  induction ts with
  | nil => intro _ hlen; simp at hlen
  | cons a rest ih =>
    cases rest with
    | nil => intro _ hlen; simp at hlen
    | cons b tail =>
      intro hpw _ a0 bE hh hl hcont
      simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
      have hab : a < b := List.rel_of_pairwise_cons hpw (by simp)
      cases tail with
      | nil =>
        simp at hl; subst hl
        simp [List.zipWith_cons_cons, List.tail_cons]
      | cons c cs =>
        have hl' : (b :: c :: cs).getLast? = some bE := by simpa [List.getLast?_cons_cons] using hl
        have hl'' : (c :: cs).getLast? = some bE := by simpa [List.getLast?_cons_cons] using hl'
        have hpw' : (b :: c :: cs).Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
        have hbE : b < bE := List.rel_of_pairwise_cons hpw' (List.mem_of_getLast? hl'')
        have hih := ih hpw' (by simp) b bE rfl hl' (hcont.mono (Icc_subset_Icc_left hab.le))
        have hi1 : IntervalIntegrable f volume a b :=
          (hcont.mono (by rw [uIcc_of_le hab.le]; exact Icc_subset_Icc_right hbE.le)).intervalIntegrable
        have hi2 : IntervalIntegrable f volume b bE :=
          (hcont.mono (by rw [uIcc_of_le hbE.le]; exact Icc_subset_Icc_left hab.le)).intervalIntegrable
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hih]
        simp [List.tail_cons, List.zipWith_cons_cons]

lemma integral_sub_mul_sub (a b : ℝ) :
    (∫ t in a..b, (t - a) * (b - t)) = (b - a) ^ 3 / 6 := by
  have hd : ∀ t ∈ uIcc a b,
      HasDerivAt (fun x : ℝ => (a + b) * x ^ 2 / 2 - x ^ 3 / 3 - a * b * x) ((t - a) * (b - t)) t := by
    intro t _
    have h1 := ((hasDerivAt_pow 2 t).const_mul (a + b)).div_const 2
    have h2 := (hasDerivAt_pow 3 t).div_const 3
    have h3 := (hasDerivAt_id t).const_mul (a * b)
    exact ((h1.sub h2).sub h3).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous _).intervalIntegrable a b)]
  ring

lemma filon_panel_err {K g g' g'' : ℝ → ℝ} {a b MK Mg : ℝ} (hab : a < b)
    (hMK : 0 ≤ MK) (hMg : 0 ≤ Mg) (hK_cont : ContinuousOn K (Icc a b))
    (hK : ∀ t ∈ Icc a b, |K t| ≤ MK)
    (hg1 : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hg2 : ∀ t ∈ Icc a b, HasDerivAt g' (g'' t) t)
    (hg_bd : ∀ t ∈ Icc a b, |g'' t| ≤ Mg) :
    |(∫ t in a..b, K t * g t) - (∫ t in a..b, K t * linInterp g a b t)| ≤
      MK * Mg * ((b - a) ^ 3 / 12) := by
  have hg_cont : ContinuousOn g (Icc a b) := fun t ht => (hg1 t ht).continuousAt.continuousWithinAt
  have hlin_cont : ContinuousOn (linInterp g a b) (Icc a b) := by unfold linInterp; fun_prop
  have hi1 : IntervalIntegrable (fun t => K t * g t) volume a b :=
    (hK_cont.mul hg_cont).mono (by rw [uIcc_of_le hab.le]) |>.intervalIntegrable
  have hi2 : IntervalIntegrable (fun t => K t * linInterp g a b t) volume a b :=
    (hK_cont.mul hlin_cont).mono (by rw [uIcc_of_le hab.le]) |>.intervalIntegrable
  rw [← intervalIntegral.integral_sub hi1 hi2]
  have hsub : (fun t => K t * g t - K t * linInterp g a b t) = (fun t => K t * (g t - linInterp g a b t)) := by
    ext t; ring
  rw [hsub]
  have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hab.le (f := fun t => K t * (g t - linInterp g a b t))
  simp only [Real.norm_eq_abs] at hnorm
  have hint_abs : IntervalIntegrable (fun t => |K t * (g t - linInterp g a b t)|) volume a b :=
    ((hK_cont.mul (hg_cont.sub hlin_cont)).abs.mono (by rw [uIcc_of_le hab.le])).intervalIntegrable
  have hint_dom : IntervalIntegrable (fun t => (MK * Mg / 2) * ((t - a) * (b - t))) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable a b
  have hmono : (∫ t in a..b, |K t * (g t - linInterp g a b t)|) ≤
      ∫ t in a..b, (MK * Mg / 2) * ((t - a) * (b - t)) := by
    refine intervalIntegral.integral_mono_on hab.le hint_abs hint_dom fun t ht => ?_
    rw [abs_mul]
    have herr := linear_interp_err hab hMg hg1 hg2 hg_bd ht
    exact (mul_le_mul (hK t ht) herr (abs_nonneg _) hMK).trans_eq (by ring)
  have heval : (∫ t in a..b, (MK * Mg / 2) * ((t - a) * (b - t))) = MK * Mg * ((b - a) ^ 3 / 12) := by
    rw [intervalIntegral.integral_const_mul, integral_sub_mul_sub]; ring
  linarith

noncomputable def panelErrSum (K g : ℝ → ℝ) (ts : List ℤ) : ℝ :=
  (List.zipWith (fun (a b : ℤ) => |(∫ t in ((a : ℝ) / SR)..((b : ℝ) / SR), K t * g t) -
    (∫ t in ((a : ℝ) / SR)..((b : ℝ) / SR), K t * linInterp g ((a : ℝ) / SR) ((b : ℝ) / SR) t)|) ts ts.tail).sum

lemma panelErrSum_cons_cons (K g : ℝ → ℝ) (a b : ℤ) (tl : List ℤ) :
    panelErrSum K g (a :: b :: tl) =
      |(∫ t in ((a : ℝ) / SR)..((b : ℝ) / SR), K t * g t) -
       (∫ t in ((a : ℝ) / SR)..((b : ℝ) / SR), K t * linInterp g ((a : ℝ) / SR) ((b : ℝ) / SR) t)| +
      panelErrSum K g (b :: tl) := rfl

lemma filonErrLoop_sound {β y : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ∀ (ts : List ℤ) (a0 a1 a2 b0 b1 : Iv) (r0 r1 r2 s0 s1 : ℝ),
      tGridValid ts = true →
      r0 ≤ (a0.hi : ℝ) / SR → r1 ≤ (a1.hi : ℝ) / SR → r2 ≤ (a2.hi : ℝ) / SR →
      s0 ≤ (b0.hi : ℝ) / SR → s1 ≤ (b1.hi : ℝ) / SR →
      let res := filonErrLoop ts a0 a1 a2 b0 b1
      β ^ 2 * r0 + panelErrSum (K0 y) (g0F β) ts ≤ β ^ 2 * ((res.1.hi : ℝ) / SR) ∧
      β ^ 2 * r1 + panelErrSum (K1 y) (g0F β) ts ≤ β ^ 2 * ((res.2.1.hi : ℝ) / SR) ∧
      β ^ 2 * r2 + panelErrSum (K2 y) (g0F β) ts ≤ β ^ 2 * ((res.2.2.1.hi : ℝ) / SR) ∧
      β * s0 + panelErrSum (K0 y) (g1F β) ts ≤ β * ((res.2.2.2.1.hi : ℝ) / SR) ∧
      β * s1 + panelErrSum (K1 y) (g1F β) ts ≤ β * ((res.2.2.2.2.hi : ℝ) / SR) := by
  intro ts
  induction ts with
  | nil =>
    intro a0 a1 a2 b0 b1 r0 r1 r2 s0 s1 _ hr0 hr1 hr2 hs0 hs1
    dsimp only [filonErrLoop]
    simp only [panelErrSum, List.tail_nil, List.zipWith_nil_left, List.sum_nil, add_zero]
    exact ⟨mul_le_mul_of_nonneg_left hr0 (sq_nonneg β), mul_le_mul_of_nonneg_left hr1 (sq_nonneg β),
      mul_le_mul_of_nonneg_left hr2 (sq_nonneg β), mul_le_mul_of_nonneg_left hs0 hβ0,
      mul_le_mul_of_nonneg_left hs1 hβ0⟩
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro a0 a1 a2 b0 b1 r0 r1 r2 s0 s1 _ hr0 hr1 hr2 hs0 hs1
      dsimp only [filonErrLoop]
      simp only [panelErrSum, List.tail_cons, List.zipWith_nil_right, List.sum_nil, add_zero]
      exact ⟨mul_le_mul_of_nonneg_left hr0 (sq_nonneg β), mul_le_mul_of_nonneg_left hr1 (sq_nonneg β),
        mul_le_mul_of_nonneg_left hr2 (sq_nonneg β), mul_le_mul_of_nonneg_left hs0 hβ0,
        mul_le_mul_of_nonneg_left hs1 hβ0⟩
    | cons b tail =>
      intro a0 a1 a2 b0 b1 r0 r1 r2 s0 s1 hv hr0 hr1 hr2 hs0 hs1
      simp only [tGridValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have ha_pos : 0 < a := hv.1.1
      have hab : a < b := hv.1.2
      have hb_nn : 0 ≤ b := by omega
      set aR : ℝ := (a : ℝ) / SR
      set bR : ℝ := (b : ℝ) / SR
      have haR_pos : 0 < aR := div_pos (Int.cast_pos.mpr ha_pos) SR_pos
      have habR : aR < bR := div_lt_div_of_pos_right (Int.cast_lt.mpr hab) SR_pos
      set hIv := Iv.pt (b - a)
      set h3_12 := divPosInt (Iv.powNat hIv 3) 12
      set lIv := logIvFast ⟨a, b⟩
      set absL := Iv.pt (Iv.absMax lIv)
      set lp1Sq := Iv.sq (Iv.add lIv Iv.one)
      set M0 := Iv.mul fourOverPi2Iv (Iv.add lp1Sq absL)
      set M1 := Iv.mul fourOverPi2Iv (Iv.add (scaleInt 2 absL)
        (Iv.mul lp1Sq (Iv.add (Iv.ofInt 2) (Iv.mul twoOverPiIv (scalePos b absL)))))
      set ea := expPtFast (-a)
      set K0i := ea
      set K1i := scalePos b ea
      set K2i := scalePos b K1i
      have hh3_mem : h3_12.mem ((bR - aR) ^ 3 / 12) := by
        have hh_eq : (((b - a : ℤ) : ℝ) / SR) = bR - aR := by dsimp only [aR, bR]; rw [Int.cast_sub, sub_div]
        have hh_mem : hIv.mem (bR - aR) := by rw [← hh_eq]; exact Iv.mem_pt (b - a)
        simpa [h3_12] using divPosInt_mem (Iv.mem_powNat hh_mem 3) (by norm_num : 0 < 12)
      have hh3_nn : 0 ≤ (bR - aR) ^ 3 / 12 := by have : 0 < bR - aR := sub_pos.mpr habR; positivity
      have hea_mem : ea.mem (Real.exp (-aR)) := by
        have : (((-a : ℤ) : ℝ) / SR) = -aR := by dsimp only [aR]; rw [Int.cast_neg, neg_div]
        rw [← this]; exact expPtFast_mem (-a)
      have hK0_bd : ∀ t ∈ Icc aR bR, |K0 y t| ≤ (K0i.hi : ℝ) / SR := fun t ht => by
        unfold K0; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-t) * |Real.cos (y * t)| ≤ Real.exp (-t) * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
          _ = Real.exp (-t) := mul_one _
          _ ≤ Real.exp (-aR) := Real.exp_le_exp.mpr (by linarith [ht.1])
          _ ≤ (K0i.hi : ℝ) / SR := hea_mem.2
      have hK1_bd : ∀ t ∈ Icc aR bR, |K1 y t| ≤ (K1i.hi : ℝ) / SR := fun t ht => by
        have ht0 : 0 ≤ t := haR_pos.le.trans ht.1
        unfold K1; rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg ht0, abs_of_pos (Real.exp_pos _)]
        calc t * Real.exp (-t) * |Real.sin (y * t)| ≤ t * Real.exp (-t) * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
          _ = t * Real.exp (-t) := mul_one _
          _ ≤ bR * Real.exp (-aR) := mul_le_mul ht.2 (Real.exp_le_exp.mpr (by linarith [ht.1])) (Real.exp_pos _).le (haR_pos.le.trans habR.le)
          _ ≤ (K1i.hi : ℝ) / SR := Iv.le_hi_scalePos hb_nn hea_mem.2
      have hK2_bd : ∀ t ∈ Icc aR bR, |K2 y t| ≤ (K2i.hi : ℝ) / SR := fun t ht => by
        have ht0 : 0 ≤ t := haR_pos.le.trans ht.1
        unfold K2; rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg t), abs_of_pos (Real.exp_pos _)]
        calc t ^ 2 * Real.exp (-t) * |Real.cos (y * t)| ≤ t ^ 2 * Real.exp (-t) * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
          _ = t * (t * Real.exp (-t)) := by ring
          _ ≤ bR * (bR * Real.exp (-aR)) := mul_le_mul ht.2
                (mul_le_mul ht.2 (Real.exp_le_exp.mpr (by linarith [ht.1])) (Real.exp_pos _).le (haR_pos.le.trans habR.le))
                (by positivity) (haR_pos.le.trans habR.le)
          _ ≤ (K2i.hi : ℝ) / SR := Iv.le_hi_scalePos hb_nn (Iv.le_hi_scalePos hb_nn hea_mem.2)
      have hK0_nn : 0 ≤ (K0i.hi : ℝ) / SR := (Real.exp_pos _).le.trans hea_mem.2
      have hK1_nn : 0 ≤ (K1i.hi : ℝ) / SR := (by positivity : 0 ≤ bR * Real.exp (-aR)).trans (Iv.le_hi_scalePos hb_nn hea_mem.2)
      have hK2_nn : 0 ≤ (K2i.hi : ℝ) / SR := (by positivity : 0 ≤ bR * (bR * Real.exp (-aR))).trans (Iv.le_hi_scalePos hb_nn (Iv.le_hi_scalePos hb_nn hea_mem.2))
      have hM0_bd : ∀ t ∈ Icc aR bR, (4 / Real.pi ^ 2) * ((Real.log t + 1) ^ 2 + |Real.log t|) ≤ (M0.hi : ℝ) / SR := fun t ht => by
        have hl_mem : lIv.mem (Real.log t) := logIvFast_mem ht ha_pos
        have habs_le : |Real.log t| ≤ (absL.hi : ℝ) / SR := by simpa [absL, Iv.pt] using Iv.mem_absMax hl_mem
        have hsq_mem : lp1Sq.mem ((Real.log t + 1) ^ 2) := Iv.mem_sq (Iv.mem_add hl_mem Iv.mem_one)
        exact Iv.le_hi_mul (by positivity) fourOverPi2Iv_mem.2 (by positivity) (Iv.le_hi_add hsq_mem.2 habs_le)
      have hM1_bd : ∀ t ∈ Icc aR bR,
          (4 / Real.pi ^ 2) * (2 * |Real.log t| + (Real.log t + 1) ^ 2 * (2 + (2 / Real.pi) * t * |Real.log t|)) ≤ (M1.hi : ℝ) / SR := fun t ht => by
        have hl_mem : lIv.mem (Real.log t) := logIvFast_mem ht ha_pos
        have habs_le : |Real.log t| ≤ (absL.hi : ℝ) / SR := by simpa [absL, Iv.pt] using Iv.mem_absMax hl_mem
        have hsq_mem : lp1Sq.mem ((Real.log t + 1) ^ 2) := Iv.mem_sq (Iv.mem_add hl_mem Iv.mem_one)
        have htl : t * |Real.log t| ≤ ((scalePos b absL).hi : ℝ) / SR :=
          (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)).trans (Iv.le_hi_scalePos hb_nn habs_le)
        have h2ptl : (2 / Real.pi) * (t * |Real.log t|) ≤ ((Iv.mul twoOverPiIv (scalePos b absL)).hi : ℝ) / SR :=
          Iv.le_hi_mul (by positivity) twoOverPiIv_mem.2 (mul_nonneg (haR_pos.le.trans ht.1) (abs_nonneg _)) htl
        have h2plus : 2 + (2 / Real.pi) * t * |Real.log t| ≤ ((Iv.add (Iv.ofInt 2) (Iv.mul twoOverPiIv (scalePos b absL))).hi : ℝ) / SR := by
          have h := Iv.le_hi_add (Iv.mem_ofInt 2).2 h2ptl
          simpa [mul_assoc] using h
        have hprod : (Real.log t + 1) ^ 2 * (2 + (2 / Real.pi) * t * |Real.log t|) ≤
            ((Iv.mul lp1Sq (Iv.add (Iv.ofInt 2) (Iv.mul twoOverPiIv (scalePos b absL)))).hi : ℝ) / SR :=
          Iv.le_hi_mul (sq_nonneg _) hsq_mem.2 (by have : 0 ≤ t := haR_pos.le.trans ht.1; positivity) h2plus
        have h2abs : 2 * |Real.log t| ≤ ((scaleInt 2 absL).hi : ℝ) / SR := by
          simpa using Iv.le_hi_scaleInt (by norm_num : (0 : ℤ) ≤ 2) habs_le
        exact Iv.le_hi_mul (by positivity) fourOverPi2Iv_mem.2 (by have : 0 ≤ t := haR_pos.le.trans ht.1; positivity) (Iv.le_hi_add h2abs hprod)
      have hM0_nn : 0 ≤ (M0.hi : ℝ) / SR := (by positivity : (0 : ℝ) ≤ (4 / Real.pi ^ 2) * ((Real.log aR + 1) ^ 2 + |Real.log aR|)).trans (hM0_bd aR ⟨le_rfl, habR.le⟩)
      have hM1_nn : 0 ≤ (M1.hi : ℝ) / SR := (by positivity : (0 : ℝ) ≤ (4 / Real.pi ^ 2) * (2 * |Real.log aR| + (Real.log aR + 1) ^ 2 * (2 + (2 / Real.pi) * aR * |Real.log aR|))).trans (hM1_bd aR ⟨le_rfl, habR.le⟩)
      -- Panel errors for all 5 pairs
      have hg0_d1 : ∀ t ∈ Icc aR bR, HasDerivAt (g0F β) (β * ((2 / Real.pi) * (Real.log t + 1)) * Real.sin (β * thetaF t)) t :=
        fun t ht => (g0F_second_deriv hβ0 (haR_pos.trans_le ht.1)).1
      have hg0_d2 : ∀ t ∈ Icc aR bR, HasDerivAt (fun s => β * ((2 / Real.pi) * (Real.log s + 1)) * Real.sin (β * thetaF s))
          (β ^ 2 * ((2 / Real.pi) * (Real.log t + 1)) ^ 2 * Real.cos (β * thetaF t) + β * ((2 / Real.pi) / t) * Real.sin (β * thetaF t)) t :=
        fun t ht => (g0F_second_deriv hβ0 (haR_pos.trans_le ht.1)).2.1
      have hg0_bd : ∀ t ∈ Icc aR bR, |β ^ 2 * ((2 / Real.pi) * (Real.log t + 1)) ^ 2 * Real.cos (β * thetaF t) +
          β * ((2 / Real.pi) / t) * Real.sin (β * thetaF t)| ≤ β ^ 2 * ((M0.hi : ℝ) / SR) := fun t ht =>
        ((g0F_second_deriv hβ0 (haR_pos.trans_le ht.1)).2.2).trans (by
          have := mul_le_mul_of_nonneg_left (hM0_bd t ht) (sq_nonneg β); linarith)
      have hg1_d1 : ∀ t ∈ Icc aR bR, HasDerivAt (g1F β) (((2 / Real.pi) * (Real.log t + 1)) *
          (Real.sin (β * thetaF t) + β * thetaF t * Real.cos (β * thetaF t))) t :=
        fun t ht => (g1F_second_deriv hβ0 hβ1 (haR_pos.trans_le ht.1)).1
      have hg1_d2 : ∀ t ∈ Icc aR bR, HasDerivAt (fun s => ((2 / Real.pi) * (Real.log s + 1)) *
          (Real.sin (β * thetaF s) + β * thetaF s * Real.cos (β * thetaF s)))
          (((2 / Real.pi) / t) * (Real.sin (β * thetaF t) + β * thetaF t * Real.cos (β * thetaF t)) +
            β * ((2 / Real.pi) * (Real.log t + 1)) ^ 2 * (2 * Real.cos (β * thetaF t) - β * thetaF t * Real.sin (β * thetaF t))) t :=
        fun t ht => (g1F_second_deriv hβ0 hβ1 (haR_pos.trans_le ht.1)).2.1
      have hg1_bd : ∀ t ∈ Icc aR bR, |((2 / Real.pi) / t) * (Real.sin (β * thetaF t) + β * thetaF t * Real.cos (β * thetaF t)) +
          β * ((2 / Real.pi) * (Real.log t + 1)) ^ 2 * (2 * Real.cos (β * thetaF t) - β * thetaF t * Real.sin (β * thetaF t))| ≤
          β * ((M1.hi : ℝ) / SR) := fun t ht =>
        ((g1F_second_deriv hβ0 hβ1 (haR_pos.trans_le ht.1)).2.2).trans (by
          have := mul_le_mul_of_nonneg_left (hM1_bd t ht) hβ0; linarith)
      set d00 := ((K0i.hi : ℝ) / SR) * ((M0.hi : ℝ) / SR) * ((bR - aR) ^ 3 / 12)
      set d10 := ((K1i.hi : ℝ) / SR) * ((M0.hi : ℝ) / SR) * ((bR - aR) ^ 3 / 12)
      set d20 := ((K2i.hi : ℝ) / SR) * ((M0.hi : ℝ) / SR) * ((bR - aR) ^ 3 / 12)
      set d01 := ((K0i.hi : ℝ) / SR) * ((M1.hi : ℝ) / SR) * ((bR - aR) ^ 3 / 12)
      set d11 := ((K1i.hi : ℝ) / SR) * ((M1.hi : ℝ) / SR) * ((bR - aR) ^ 3 / 12)
      have he00 := filon_panel_err habR hK0_nn (mul_nonneg (sq_nonneg β) hM0_nn) (by unfold K0; fun_prop) hK0_bd hg0_d1 hg0_d2 hg0_bd
      have he10 := filon_panel_err habR hK1_nn (mul_nonneg (sq_nonneg β) hM0_nn) (by unfold K1; fun_prop) hK1_bd hg0_d1 hg0_d2 hg0_bd
      have he20 := filon_panel_err habR hK2_nn (mul_nonneg (sq_nonneg β) hM0_nn) (by unfold K2; fun_prop) hK2_bd hg0_d1 hg0_d2 hg0_bd
      have he01 := filon_panel_err habR hK0_nn (mul_nonneg hβ0 hM1_nn) (by unfold K0; fun_prop) hK0_bd hg1_d1 hg1_d2 hg1_bd
      have he11 := filon_panel_err habR hK1_nn (mul_nonneg hβ0 hM1_nn) (by unfold K1; fun_prop) hK1_bd hg1_d1 hg1_d2 hg1_bd
      have hle00 : d00 ≤ ((Iv.mul (Iv.mul K0i M0) h3_12).hi : ℝ) / SR :=
        Iv.le_hi_mul (mul_nonneg hK0_nn hM0_nn) (Iv.le_hi_mul hK0_nn le_rfl hM0_nn le_rfl) hh3_nn hh3_mem.2
      have hle10 : d10 ≤ ((Iv.mul (Iv.mul K1i M0) h3_12).hi : ℝ) / SR :=
        Iv.le_hi_mul (mul_nonneg hK1_nn hM0_nn) (Iv.le_hi_mul hK1_nn le_rfl hM0_nn le_rfl) hh3_nn hh3_mem.2
      have hle20 : d20 ≤ ((Iv.mul (Iv.mul K2i M0) h3_12).hi : ℝ) / SR :=
        Iv.le_hi_mul (mul_nonneg hK2_nn hM0_nn) (Iv.le_hi_mul hK2_nn le_rfl hM0_nn le_rfl) hh3_nn hh3_mem.2
      have hle01 : d01 ≤ ((Iv.mul (Iv.mul K0i M1) h3_12).hi : ℝ) / SR :=
        Iv.le_hi_mul (mul_nonneg hK0_nn hM1_nn) (Iv.le_hi_mul hK0_nn le_rfl hM1_nn le_rfl) hh3_nn hh3_mem.2
      have hle11 : d11 ≤ ((Iv.mul (Iv.mul K1i M1) h3_12).hi : ℝ) / SR :=
        Iv.le_hi_mul (mul_nonneg hK1_nn hM1_nn) (Iv.le_hi_mul hK1_nn le_rfl hM1_nn le_rfl) hh3_nn hh3_mem.2
      have hih := ih
        (Iv.add a0 (Iv.mul (Iv.mul K0i M0) h3_12))
        (Iv.add a1 (Iv.mul (Iv.mul K1i M0) h3_12))
        (Iv.add a2 (Iv.mul (Iv.mul K2i M0) h3_12))
        (Iv.add b0 (Iv.mul (Iv.mul K0i M1) h3_12))
        (Iv.add b1 (Iv.mul (Iv.mul K1i M1) h3_12))
        (r0 + d00) (r1 + d10) (r2 + d20) (s0 + d01) (s1 + d11)
        hv.2 (Iv.le_hi_add hr0 hle00) (Iv.le_hi_add hr1 hle10) (Iv.le_hi_add hr2 hle20)
        (Iv.le_hi_add hs0 hle01) (Iv.le_hi_add hs1 hle11)
      dsimp only [filonErrLoop]
      rw [panelErrSum_cons_cons, panelErrSum_cons_cons, panelErrSum_cons_cons,
          panelErrSum_cons_cons, panelErrSum_cons_cons]
      have he00' : |(∫ t in ((a : ℝ) / SR)..((b : ℝ) / SR), K0 y t * g0F β t) -
          (∫ t in ((a : ℝ) / SR)..((b : ℝ) / SR), K0 y t * linInterp (g0F β) ((a : ℝ) / SR) ((b : ℝ) / SR) t)| ≤ β ^ 2 * d00 :=
        he00.trans_eq (by dsimp only [d00]; ring)
      have he10' : |(∫ t in ((a : ℝ) / SR)..((b : ℝ) / SR), K1 y t * g0F β t) -
          (∫ t in ((a : ℝ) / SR)..((b : ℝ) / SR), K1 y t * linInterp (g0F β) ((a : ℝ) / SR) ((b : ℝ) / SR) t)| ≤ β ^ 2 * d10 :=
        he10.trans_eq (by dsimp only [d10]; ring)
      have he20' : |(∫ t in ((a : ℝ) / SR)..((b : ℝ) / SR), K2 y t * g0F β t) -
          (∫ t in ((a : ℝ) / SR)..((b : ℝ) / SR), K2 y t * linInterp (g0F β) ((a : ℝ) / SR) ((b : ℝ) / SR) t)| ≤ β ^ 2 * d20 :=
        he20.trans_eq (by dsimp only [d20]; ring)
      have he01' : |(∫ t in ((a : ℝ) / SR)..((b : ℝ) / SR), K0 y t * g1F β t) -
          (∫ t in ((a : ℝ) / SR)..((b : ℝ) / SR), K0 y t * linInterp (g1F β) ((a : ℝ) / SR) ((b : ℝ) / SR) t)| ≤ β * d01 :=
        he01.trans_eq (by dsimp only [d01]; ring)
      have he11' : |(∫ t in ((a : ℝ) / SR)..((b : ℝ) / SR), K1 y t * g1F β t) -
          (∫ t in ((a : ℝ) / SR)..((b : ℝ) / SR), K1 y t * linInterp (g1F β) ((a : ℝ) / SR) ((b : ℝ) / SR) t)| ≤ β * d11 :=
        he11.trans_eq (by dsimp only [d11]; ring)
      have h1 := hih.1; have h2 := hih.2.1; have h3 := hih.2.2.1; have h4 := hih.2.2.2.1; have h5 := hih.2.2.2.2
      rw [mul_add] at h1 h2 h3 h4 h5
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! #### Real Integrals `I00R..I11R`, Filon Sums, and `nodeInfos`/`computeBEntry`/`computeYFull`/`computeYPhi` Soundness -/

noncomputable def I00R (β y : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), K0 y t * g0F β t
noncomputable def I10R (β y : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), K1 y t * g0F β t
noncomputable def I20R (β y : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), K2 y t * g0F β t
noncomputable def I01R (β y : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), K0 y t * g1F β t
noncomputable def I11R (β y : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), K1 y t * g1F β t

noncomputable def J10R (y t : ℝ) : ℝ := (wC y * Complex.exp (zC y * (t : ℂ))).re
noncomputable def J20R (y t : ℝ) : ℝ := (wC y ^ 2 * Complex.exp (zC y * (t : ℂ))).re
noncomputable def J11R (y t : ℝ) : ℝ := -((((t : ℂ) * wC y - wC y ^ 2) * Complex.exp (zC y * (t : ℂ))).im)
noncomputable def J21R (y t : ℝ) : ℝ := -((((t : ℂ) * wC y ^ 2 - 2 * wC y ^ 3) * Complex.exp (zC y * (t : ℂ))).im)
noncomputable def J12R (y t : ℝ) : ℝ := -((((t : ℂ) ^ 2 * wC y - 2 * (t : ℂ) * wC y ^ 2 + 2 * wC y ^ 3) * Complex.exp (zC y * (t : ℂ))).re)
noncomputable def J22R (y t : ℝ) : ℝ := -((((t : ℂ) ^ 2 * wC y ^ 2 - 4 * (t : ℂ) * wC y ^ 3 + 6 * wC y ^ 4) * Complex.exp (zC y * (t : ℂ))).re)

noncomputable def tNodesR : List ℝ := tNodes.map fun k : ℤ => (k : ℝ) / SR
noncomputable def w0R (y : ℝ) : List ℝ := combineReal none (mkDReal tNodesR (tNodesR.map (J20R y))) (tNodesR.map (J10R y))
noncomputable def w1R (y : ℝ) : List ℝ := combineReal none (mkDReal tNodesR (tNodesR.map (J21R y))) (tNodesR.map (J11R y))
noncomputable def w2R (y : ℝ) : List ℝ := combineReal none (mkDReal tNodesR (tNodesR.map (J22R y))) (tNodesR.map (J12R y))
noncomputable def wp0R (y : ℝ) : List ℝ :=
  combineReal none (mkDReal tNodesR (tNodesR.map fun t => 2 * J20R y t + y * J21R y t))
    (tNodesR.map fun t => 2 * J10R y t + y * J11R y t)
noncomputable def wp1R (y : ℝ) : List ℝ :=
  combineReal none (mkDReal tNodesR (tNodesR.map fun t => 3 * J21R y t + y * J22R y t))
    (tNodesR.map fun t => 3 * J11R y t + y * J12R y t)

lemma filon_total_err {β y : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    |I00R β y - (List.zipWith (· * ·) (w0R y) (tNodesR.map (g0F β))).sum| ≤ β ^ 2 * ((E0_0 : ℝ) / SR) ∧
    |I10R β y - (List.zipWith (· * ·) (w1R y) (tNodesR.map (g0F β))).sum| ≤ β ^ 2 * ((E0_1 : ℝ) / SR) ∧
    |I20R β y - (List.zipWith (· * ·) (w2R y) (tNodesR.map (g0F β))).sum| ≤ β ^ 2 * ((E0_2 : ℝ) / SR) ∧
    |I01R β y - (List.zipWith (· * ·) (w0R y) (tNodesR.map (g1F β))).sum| ≤ β * ((E1_0 : ℝ) / SR) ∧
    |I11R β y - (List.zipWith (· * ·) (w1R y) (tNodesR.map (g1F β))).sum| ≤ β * ((E1_1 : ℝ) / SR) := by
  have hcert := certFilonErr_ok
  dsimp only [certFilonErrCheck] at hcert
  rw [decide_eq_true_eq] at hcert
  have hv := tNodes_valid
  have hpw : tNodesR.Pairwise (· < ·) := tGridValid_pairwise hv.1
  have hlen : 2 ≤ tNodesR.length := by simp [tNodesR, hv.2.2.2]
  have hhead : tNodesR.head? = some (1 / 40 : ℝ) := by
    simp only [tNodesR, List.head?_map, hv.2.1, Option.map_some, Option.some.injEq]; norm_num [SR, S]
  have hlast : tNodesR.getLast? = some (20 : ℝ) := by
    simp only [tNodesR, List.getLast?_map, hv.2.2.1, Option.map_some, Option.some.injEq]; norm_num [SR, S]
  have hloop := filonErrLoop_sound (y := y) hβ0 hβ1 tNodes ⟨0, 4300⟩ ⟨0, 5100⟩ ⟨0, 110010⟩ ⟨0, 8600⟩ ⟨0, 10200⟩
    (4300 / SR) (5100 / SR) (110010 / SR) (8600 / SR) (10200 / SR) hv.1 le_rfl le_rfl le_rfl le_rfl le_rfl
  -- Generic error combining helper
  have hcomb_err : ∀ (K J1 J2 g : ℝ → ℝ) (htBd : ℝ),
      IntegrableOn (fun t => K t * g t) (Ioi 0) →
      ContinuousOn (fun t => K t * g t) (Icc (1 / 40) 20) →
      Continuous K →
      (∀ s, HasDerivAt J1 (K s) s ∧ HasDerivAt J2 (J1 s) s) →
      |∫ t in Ioc (0 : ℝ) (1 / 40), K t * g t| + |∫ t in Ioi (20 : ℝ), K t * g t| ≤ htBd →
      |(∫ t in Ioi (0 : ℝ), K t * g t) -
        (List.zipWith (· * ·) (combineReal none (mkDReal tNodesR (tNodesR.map J2)) (tNodesR.map J1)) (tNodesR.map g)).sum| ≤
        htBd + panelErrSum K g tNodes := by
    intro K J1 J2 g htBd hint hcont hKc hder hht
    rw [integral_Ioi_split_filon hint,
        integral_list_split (fun t => K t * g t) tNodesR hpw hlen (1 / 40) 20 hhead hlast hcont,
        combineReal_telescope K J1 J2 g tNodesR hpw hlen (fun _ _ _ _ => trivial)
          (fun a b _ _ => ⟨fun s _ => hder s, hKc.continuousOn⟩) (1 / 40) 20 hhead hlast]
    have hdiff_sum : ∀ (us : List ℤ),
        |(List.zipWith (fun a b => ∫ t in a..b, K t * g t) (us.map fun k : ℤ => (k : ℝ) / SR)
            (us.map fun k : ℤ => (k : ℝ) / SR).tail).sum -
          (List.zipWith (fun a b => ∫ t in a..b, K t * linInterp g a b t) (us.map fun k : ℤ => (k : ℝ) / SR)
            (us.map fun k : ℤ => (k : ℝ) / SR).tail).sum| ≤ panelErrSum K g us := by
      intro us
      induction us with
      | nil => simp [panelErrSum]
      | cons a rest ih =>
        cases rest with
        | nil => simp [panelErrSum]
        | cons b tl =>
          rw [panelErrSum_cons_cons]
          simp only [List.map_cons, List.tail_cons, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
          have htri := abs_add_le ((∫ t in ((a : ℝ) / SR)..((b : ℝ) / SR), K t * g t) -
              (∫ t in ((a : ℝ) / SR)..((b : ℝ) / SR), K t * linInterp g ((a : ℝ) / SR) ((b : ℝ) / SR) t))
            ((List.zipWith (fun a b => ∫ t in a..b, K t * g t) (((b : ℝ) / SR) :: tl.map fun k : ℤ => (k : ℝ) / SR)
              (tl.map fun k : ℤ => (k : ℝ) / SR)).sum -
            (List.zipWith (fun a b => ∫ t in a..b, K t * linInterp g a b t) (((b : ℝ) / SR) :: tl.map fun k : ℤ => (k : ℝ) / SR)
              (tl.map fun k : ℤ => (k : ℝ) / SR)).sum)
          have heq : (∫ t in ((a : ℝ) / SR)..((b : ℝ) / SR), K t * g t) +
              (List.zipWith (fun a b => ∫ t in a..b, K t * g t) (((b : ℝ) / SR) :: tl.map fun k : ℤ => (k : ℝ) / SR)
                (tl.map fun k : ℤ => (k : ℝ) / SR)).sum -
              ((∫ t in ((a : ℝ) / SR)..((b : ℝ) / SR), K t * linInterp g ((a : ℝ) / SR) ((b : ℝ) / SR) t) +
              (List.zipWith (fun a b => ∫ t in a..b, K t * linInterp g a b t) (((b : ℝ) / SR) :: tl.map fun k : ℤ => (k : ℝ) / SR)
                (tl.map fun k : ℤ => (k : ℝ) / SR)).sum) =
              ((∫ t in ((a : ℝ) / SR)..((b : ℝ) / SR), K t * g t) -
                (∫ t in ((a : ℝ) / SR)..((b : ℝ) / SR), K t * linInterp g ((a : ℝ) / SR) ((b : ℝ) / SR) t)) +
              ((List.zipWith (fun a b => ∫ t in a..b, K t * g t) (((b : ℝ) / SR) :: tl.map fun k : ℤ => (k : ℝ) / SR)
                (tl.map fun k : ℤ => (k : ℝ) / SR)).sum -
              (List.zipWith (fun a b => ∫ t in a..b, K t * linInterp g a b t) (((b : ℝ) / SR) :: tl.map fun k : ℤ => (k : ℝ) / SR)
                (tl.map fun k : ℤ => (k : ℝ) / SR)).sum) := by ring
          rw [heq]; linarith
    have hd : |(List.zipWith (fun a b => ∫ t in a..b, K t * g t) tNodesR tNodesR.tail).sum -
        (List.zipWith (fun a b => ∫ t in a..b, K t * linInterp g a b t) tNodesR tNodesR.tail).sum| ≤
        panelErrSum K g tNodes := hdiff_sum tNodes
    have htri1 := abs_add_le ((∫ t in Ioc (0 : ℝ) (1 / 40), K t * g t) + (∫ t in Ioi (20 : ℝ), K t * g t))
      ((List.zipWith (fun a b => ∫ t in a..b, K t * g t) tNodesR tNodesR.tail).sum -
       (List.zipWith (fun a b => ∫ t in a..b, K t * linInterp g a b t) tNodesR tNodesR.tail).sum)
    have htri2 := abs_add_le (∫ t in Ioc (0 : ℝ) (1 / 40), K t * g t) (∫ t in Ioi (20 : ℝ), K t * g t)
    have heq : (∫ t in Ioc (0 : ℝ) (1 / 40), K t * g t) +
        (List.zipWith (fun a b => ∫ t in a..b, K t * g t) tNodesR tNodesR.tail).sum +
        (∫ t in Ioi (20 : ℝ), K t * g t) -
        (List.zipWith (fun a b => ∫ t in a..b, K t * linInterp g a b t) tNodesR tNodesR.tail).sum =
        ((∫ t in Ioc (0 : ℝ) (1 / 40), K t * g t) + (∫ t in Ioi (20 : ℝ), K t * g t)) +
        ((List.zipWith (fun a b => ∫ t in a..b, K t * g t) tNodesR tNodesR.tail).sum -
         (List.zipWith (fun a b => ∫ t in a..b, K t * linInterp g a b t) tNodesR tNodesR.tail).sum) := by ring
    rw [heq]; linarith
  have hht0 := head_tail_filon_bounds 0 (by omega) (y := y) hβ0
  have hht1 := head_tail_filon_bounds 1 (by omega) (y := y) hβ0
  have hht2 := head_tail_filon_bounds 2 (by omega) (y := y) hβ0
  have hint0 := integrableOn_K_mul_g 0 (by omega) (y := y) hβ0
  have hint1 := integrableOn_K_mul_g 1 (by omega) (y := y) hβ0
  have hint2 := integrableOn_K_mul_g 2 (by omega) (y := y) hβ0
  simp only [↓reduceIte, Nat.one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] at hht0 hht1 hht2 hint0 hint1 hint2
  have hg0_cont : ContinuousOn (g0F β) (Icc (1 / 40) 20) := fun t ht => by
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact (by unfold g0F thetaF; fun_prop : ContinuousAt (g0F β) t).continuousWithinAt
  have hg1_cont : ContinuousOn (g1F β) (Icc (1 / 40) 20) := fun t ht => by
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact (by unfold g1F thetaF; fun_prop : ContinuousAt (g1F β) t).continuousWithinAt
  have hK0c : Continuous (K0 y) := by unfold K0; fun_prop
  have hK1c : Continuous (K1 y) := by unfold K1; fun_prop
  have hK2c : Continuous (K2 y) := by unfold K2; fun_prop
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 := hcomb_err (K0 y) (J10R y) (J20R y) (g0F β) (β ^ 2 * (4300 / SR)) hint0.1
      (hK0c.continuousOn.mul hg0_cont) hK0c (fun s => (hasDerivAt_J_basis y s).1) hht0.1
    have h2 : ((filonErrLoop tNodes ⟨0, 4300⟩ ⟨0, 5100⟩ ⟨0, 110010⟩ ⟨0, 8600⟩ ⟨0, 10200⟩).1.hi : ℝ) / SR ≤ (E0_0 : ℝ) / SR :=
      div_le_div_of_nonneg_right (Int.cast_le.mpr hcert.1) SR_pos.le
    exact h1.trans (hloop.1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg β)))
  · have h1 := hcomb_err (K1 y) (J11R y) (J21R y) (g0F β) (β ^ 2 * (5100 / SR)) hint1.1
      (hK1c.continuousOn.mul hg0_cont) hK1c (fun s => (hasDerivAt_J_basis y s).2.1) hht1.1
    have h2 : ((filonErrLoop tNodes ⟨0, 4300⟩ ⟨0, 5100⟩ ⟨0, 110010⟩ ⟨0, 8600⟩ ⟨0, 10200⟩).2.1.hi : ℝ) / SR ≤ (E0_1 : ℝ) / SR :=
      div_le_div_of_nonneg_right (Int.cast_le.mpr hcert.2.1) SR_pos.le
    exact h1.trans (hloop.2.1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg β)))
  · have h1 := hcomb_err (K2 y) (J12R y) (J22R y) (g0F β) (β ^ 2 * (110010 / SR)) hint2.1
      (hK2c.continuousOn.mul hg0_cont) hK2c (fun s => (hasDerivAt_J_basis y s).2.2) hht2.1
    have h2 : ((filonErrLoop tNodes ⟨0, 4300⟩ ⟨0, 5100⟩ ⟨0, 110010⟩ ⟨0, 8600⟩ ⟨0, 10200⟩).2.2.1.hi : ℝ) / SR ≤ (E0_2 : ℝ) / SR :=
      div_le_div_of_nonneg_right (Int.cast_le.mpr hcert.2.2.1) SR_pos.le
    exact h1.trans (hloop.2.2.1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg β)))
  · have h1 := hcomb_err (K0 y) (J10R y) (J20R y) (g1F β) (β * (8600 / SR)) hint0.2
      (hK0c.continuousOn.mul hg1_cont) hK0c (fun s => (hasDerivAt_J_basis y s).1)
      (by have h := hht0.2 (by omega); exact h.trans_eq (by ring))
    have h2 : ((filonErrLoop tNodes ⟨0, 4300⟩ ⟨0, 5100⟩ ⟨0, 110010⟩ ⟨0, 8600⟩ ⟨0, 10200⟩).2.2.2.1.hi : ℝ) / SR ≤ (E1_0 : ℝ) / SR :=
      div_le_div_of_nonneg_right (Int.cast_le.mpr hcert.2.2.2.1) SR_pos.le
    exact h1.trans (hloop.2.2.2.1.trans (mul_le_mul_of_nonneg_left h2 hβ0))
  · have h1 := hcomb_err (K1 y) (J11R y) (J21R y) (g1F β) (β * (10200 / SR)) hint1.2
      (hK1c.continuousOn.mul hg1_cont) hK1c (fun s => (hasDerivAt_J_basis y s).2.1)
      (by have h := hht1.2 (by omega); exact h.trans_eq (by ring))
    have h2 : ((filonErrLoop tNodes ⟨0, 4300⟩ ⟨0, 5100⟩ ⟨0, 110010⟩ ⟨0, 8600⟩ ⟨0, 10200⟩).2.2.2.2.hi : ℝ) / SR ≤ (E1_1 : ℝ) / SR :=
      div_le_div_of_nonneg_right (Int.cast_le.mpr hcert.2.2.2.2) SR_pos.le
    exact h1.trans (hloop.2.2.2.2.trans (mul_le_mul_of_nonneg_left h2 hβ0))

lemma wp_filon_eq (y : ℝ) (g : ℝ → ℝ) :
    (List.zipWith (· * ·) (wp0R y) (tNodesR.map g)).sum =
      2 * (List.zipWith (· * ·) (w0R y) (tNodesR.map g)).sum +
      y * (List.zipWith (· * ·) (w1R y) (tNodesR.map g)).sum ∧
    (List.zipWith (· * ·) (wp1R y) (tNodesR.map g)).sum =
      3 * (List.zipWith (· * ·) (w1R y) (tNodesR.map g)).sum +
      y * (List.zipWith (· * ·) (w2R y) (tNodesR.map g)).sum := by
  have hv := tNodes_valid
  have hpw : tNodesR.Pairwise (· < ·) := tGridValid_pairwise hv.1
  have hlen : 2 ≤ tNodesR.length := by simp [tNodesR, hv.2.2.2]
  have hhead : tNodesR.head? = some (1 / 40 : ℝ) := by
    simp only [tNodesR, List.head?_map, hv.2.1, Option.map_some, Option.some.injEq]; norm_num [SR, S]
  have hlast : tNodesR.getLast? = some (20 : ℝ) := by
    simp only [tNodesR, List.getLast?_map, hv.2.2.1, Option.map_some, Option.some.injEq]; norm_num [SR, S]
  have hK0c : Continuous (K0 y) := by unfold K0; fun_prop
  have hK1c : Continuous (K1 y) := by unfold K1; fun_prop
  have hK2c : Continuous (K2 y) := by unfold K2; fun_prop
  have hlin_sum : ∀ (c1 c2 : ℝ) (Ka Kb : ℝ → ℝ), Continuous Ka → Continuous Kb →
      ∀ (us : List ℝ),
        (List.zipWith (fun a b => ∫ t in a..b, (c1 * Ka t + c2 * Kb t) * linInterp g a b t) us us.tail).sum =
          c1 * (List.zipWith (fun a b => ∫ t in a..b, Ka t * linInterp g a b t) us us.tail).sum +
          c2 * (List.zipWith (fun a b => ∫ t in a..b, Kb t * linInterp g a b t) us us.tail).sum := by
    intro c1 c2 Ka Kb hKa hKb us
    induction us with
    | nil => simp
    | cons a rest ih =>
      cases rest with
      | nil => simp
      | cons b tl =>
        simp only [List.tail_cons, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
        have hlc : Continuous (linInterp g a b) := by unfold linInterp; fun_prop
        have hi1 : IntervalIntegrable (fun t => c1 * (Ka t * linInterp g a b t)) volume a b :=
          ((hKa.mul hlc).const_mul c1).intervalIntegrable a b
        have hi2 : IntervalIntegrable (fun t => c2 * (Kb t * linInterp g a b t)) volume a b :=
          ((hKb.mul hlc).const_mul c2).intervalIntegrable a b
        have heq : (fun t => (c1 * Ka t + c2 * Kb t) * linInterp g a b t) =
            (fun t => c1 * (Ka t * linInterp g a b t) + c2 * (Kb t * linInterp g a b t)) := by ext t; ring
        rw [heq, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul, ih]; ring
  constructor
  · rw [wp0R, w0R, w1R,
        combineReal_telescope (fun t => 2 * K0 y t + y * K1 y t) (fun t => 2 * J10R y t + y * J11R y t)
          (fun t => 2 * J20R y t + y * J21R y t) g tNodesR hpw hlen (fun _ _ _ _ => trivial)
          (fun _ _ _ _ => ⟨fun s _ => ⟨((hasDerivAt_J_basis y s).1.1.const_mul 2).add ((hasDerivAt_J_basis y s).2.1.1.const_mul y),
            ((hasDerivAt_J_basis y s).1.2.const_mul 2).add ((hasDerivAt_J_basis y s).2.1.2.const_mul y)⟩,
            ((hK0c.const_mul 2).add (hK1c.const_mul y)).continuousOn⟩) (1 / 40) 20 hhead hlast,
        combineReal_telescope (K0 y) (J10R y) (J20R y) g tNodesR hpw hlen (fun _ _ _ _ => trivial)
          (fun _ _ _ _ => ⟨fun s _ => (hasDerivAt_J_basis y s).1, hK0c.continuousOn⟩) (1 / 40) 20 hhead hlast,
        combineReal_telescope (K1 y) (J11R y) (J21R y) g tNodesR hpw hlen (fun _ _ _ _ => trivial)
          (fun _ _ _ _ => ⟨fun s _ => (hasDerivAt_J_basis y s).2.1, hK1c.continuousOn⟩) (1 / 40) 20 hhead hlast]
    exact hlin_sum 2 y (K0 y) (K1 y) hK0c hK1c tNodesR
  · rw [wp1R, w1R, w2R,
        combineReal_telescope (fun t => 3 * K1 y t + y * K2 y t) (fun t => 3 * J11R y t + y * J12R y t)
          (fun t => 3 * J21R y t + y * J22R y t) g tNodesR hpw hlen (fun _ _ _ _ => trivial)
          (fun _ _ _ _ => ⟨fun s _ => ⟨((hasDerivAt_J_basis y s).2.1.1.const_mul 3).add ((hasDerivAt_J_basis y s).2.2.1.const_mul y),
            ((hasDerivAt_J_basis y s).2.1.2.const_mul 3).add ((hasDerivAt_J_basis y s).2.2.2.const_mul y)⟩,
            ((hK1c.const_mul 3).add (hK2c.const_mul y)).continuousOn⟩) (1 / 40) 20 hhead hlast,
        combineReal_telescope (K1 y) (J11R y) (J21R y) g tNodesR hpw hlen (fun _ _ _ _ => trivial)
          (fun _ _ _ _ => ⟨fun s _ => (hasDerivAt_J_basis y s).2.1, hK1c.continuousOn⟩) (1 / 40) 20 hhead hlast,
        combineReal_telescope (K2 y) (J12R y) (J22R y) g tNodesR hpw hlen (fun _ _ _ _ => trivial)
          (fun _ _ _ _ => ⟨fun s _ => (hasDerivAt_J_basis y s).2.2, hK2c.continuousOn⟩) (1 / 40) 20 hhead hlast]
    exact hlin_sum 3 y (K1 y) (K2 y) hK1c hK2c tNodesR

lemma tNodes_pos {tk : ℤ} (h : tk ∈ tNodes) : 0 < tk := by
  have hgo : ∀ (us : List ℤ), tGridValid us = true → ∀ x ∈ us, 0 < x := by
    intro us
    induction us with
    | nil => intro _ _ hx; cases hx
    | cons a rest ih =>
      cases rest with
      | nil =>
        intro hv x hx; simp only [tGridValid, decide_eq_true_eq] at hv
        simp only [List.mem_singleton] at hx; subst hx; exact hv
      | cons b tl =>
        intro hv x hx; simp only [tGridValid, Bool.and_eq_true, decide_eq_true_eq] at hv
        cases hx with
        | head => exact hv.1.1
        | tail _ hmem => exact ih hv.2 x hmem
  exact hgo tNodes tNodes_valid.1 tk h

def NodeInfoValid (ni : NodeInfo) : Prop :=
  0 < ni.t ∧ ni.expNeg.mem (Real.exp (-((ni.t : ℝ) / SR))) ∧ ni.theta.mem (thetaF ((ni.t : ℝ) / SR))

lemma nodeInfos_valid : List.Forall₂ (fun ni tk => ni.t = tk ∧ NodeInfoValid ni) nodeInfos tNodes := by
  dsimp only [nodeInfos]
  have hgo : ∀ (us : List ℤ), (∀ tk ∈ us, 0 < tk) →
      List.Forall₂ (fun ni tk => ni.t = tk ∧ NodeInfoValid ni)
        (us.map fun tk => ⟨tk, expPtFast (-tk), Iv.mul twoOverPiIv (scalePos tk (logPtFast tk))⟩) us := by
    intro us hus
    induction us with
    | nil => simp
    | cons tk rest ih =>
      have hpos : 0 < tk := hus tk (by simp)
      refine List.Forall₂.cons ⟨rfl, hpos, ?_, ?_⟩ (ih fun x hx => hus x (by simp [hx]))
      · have hneg : (((-tk : ℤ) : ℝ) / SR) = -((tk : ℝ) / SR) := by push_cast; rw [neg_div]
        rw [← hneg]; exact expPtFast_mem (-tk)
      · have h := Iv.mem_mul twoOverPiIv_mem (scalePos_mem hpos.le (logPtFast_mem hpos))
        simpa [thetaF, mul_assoc] using h
  exact hgo tNodes fun tk h => tNodes_pos h

lemma one_add_sq_lo_pos (A : Iv) : 0 < (Iv.add Iv.one (Iv.sq A)).lo := by
  dsimp only [Iv.add, Iv.one, Iv.sq, fdiv, S]
  split_ifs with h1 h2 <;> dsimp only
  · have h : 0 ≤ A.lo * A.lo := mul_self_nonneg A.lo; omega
  · have h : 0 ≤ A.hi * A.hi := mul_self_nonneg A.hi; omega
  · omega

lemma computeBEntry_mem {bc : ℤ} (hbc : 0 ≤ bc) :
    List.Forall₂ Iv.mem (computeBEntry bc).g0 (tNodesR.map (g0F ((bc : ℝ) / SR))) ∧
    List.Forall₂ Iv.mem (computeBEntry bc).g1 (tNodesR.map (g1F ((bc : ℝ) / SR))) := by
  set β : ℝ := (bc : ℝ) / SR
  have hgo : ∀ (nis : List NodeInfo) (ts : List ℤ) (r0 r1 : List Iv) (s0 s1 : List ℝ),
      List.Forall₂ (fun ni tk => ni.t = tk ∧ NodeInfoValid ni) nis ts →
      List.Forall₂ Iv.mem r0 s0 → List.Forall₂ Iv.mem r1 s1 →
      let res := computeBEntry.go bc nis r0 r1
      List.Forall₂ Iv.mem res.g0 (s0.reverse ++ (ts.map fun (tk : ℤ) => g0F β ((tk : ℝ) / SR))) ∧
      List.Forall₂ Iv.mem res.g1 (s1.reverse ++ (ts.map fun (tk : ℤ) => g1F β ((tk : ℝ) / SR))) := by
    intro nis ts
    induction nis generalizing ts with
    | nil =>
      intro r0 r1 s0 s1 hni h0 h1
      cases hni
      dsimp only [computeBEntry.go]
      simp only [List.map_nil, List.append_nil]
      exact ⟨List.forall₂_reverse_iff.mpr h0, List.forall₂_reverse_iff.mpr h1⟩
    | cons ni rest ih =>
      intro r0 r1 s0 s1 hni h0 h1
      cases hni with
      | cons hhd htl =>
        rename_i tk tr
        have hsc := sincosNarrowFast_mem (scalePos_mem hbc hhd.2.2.2)
        rw [hhd.1] at hsc
        have hg0 : (Iv.sub Iv.one (sincosNarrowFast (scalePos bc ni.theta)).2).mem (g0F β ((tk : ℝ) / SR)) :=
          Iv.mem_sub Iv.mem_one hsc.2
        have hg1 : (mulNat ni.theta (sincosNarrowFast (scalePos bc ni.theta)).1).mem (g1F β ((tk : ℝ) / SR)) := by
          have hth := hhd.2.2.2; rw [hhd.1] at hth
          exact mulNat_mem hth hsc.1
        have hrec := ih tr _ _ (g0F β ((tk : ℝ) / SR) :: s0) (g1F β ((tk : ℝ) / SR) :: s1) htl
          (List.Forall₂.cons hg0 h0) (List.Forall₂.cons hg1 h1)
        simpa [computeBEntry.go, List.reverse_cons, List.append_assoc] using hrec
  have h := hgo nodeInfos tNodes [] [] [] [] nodeInfos_valid List.Forall₂.nil List.Forall₂.nil
  simp only [List.reverse_nil, List.nil_append] at h
  have hmap : ∀ f : ℝ → ℝ, (tNodes.map fun (tk : ℤ) => f ((tk : ℝ) / SR)) = tNodesR.map f := fun f => by
    simp [tNodesR, List.map_map, Function.comp_def]
  rw [hmap (g0F β), hmap (g1F β)] at h
  exact h

lemma ezt_mem {yc : ℤ} (_hyc : 0 ≤ yc) {ni : NodeInfo} (hni : NodeInfoValid ni) :
    let sc := sincosNarrowFast ⟨fdivN (yc * ni.t) 100000000, cdivN (yc * ni.t) 100000000⟩
    civMem (mulNat ni.expNeg sc.2, mulNat ni.expNeg sc.1)
      (Complex.exp (zC ((yc : ℝ) / SR) * (((ni.t : ℝ) / SR : ℝ) : ℂ))) := by
  dsimp only
  have hS : (0 : ℤ) < S := by norm_num [S]
  have hS_eq : ((100000000 : ℕ) : ℤ) = S := rfl
  have hyt : (⟨fdivN (yc * ni.t) 100000000, cdivN (yc * ni.t) 100000000⟩ : Iv).mem (((yc : ℝ) / SR) * ((ni.t : ℝ) / SR)) := by
    dsimp only [Iv.mem]; rw [fdivN_eq _ (by norm_num), cdivN_eq _ (by norm_num), hS_eq]
    constructor
    · calc ((fdiv (yc * ni.t) S : ℤ) : ℝ) / SR
          ≤ (((yc * ni.t : ℤ) : ℝ) / SR) / SR := div_le_div_of_nonneg_right (fdiv_le_div hS) SR_pos.le
        _ = ((yc : ℝ) / SR) * ((ni.t : ℝ) / SR) := by push_cast; ring
    · calc ((yc : ℝ) / SR) * ((ni.t : ℝ) / SR) = (((yc * ni.t : ℤ) : ℝ) / SR) / SR := by push_cast; ring
        _ ≤ ((cdiv (yc * ni.t) S : ℤ) : ℝ) / SR := div_le_div_of_nonneg_right (div_le_cdiv hS) SR_pos.le
  have hsc := sincosNarrowFast_mem hyt
  have he := exp_zC_re_im ((yc : ℝ) / SR) ((ni.t : ℝ) / SR)
  exact ⟨by rw [he.1]; exact mulNat_mem hni.2.1 hsc.2, by rw [he.2]; exact mulNat_mem hni.2.1 hsc.1⟩

lemma wIv_mem {yc : ℤ} (hyc : 0 ≤ yc) :
    let invd := Iv.invPos (Iv.add Iv.one (Iv.sq (Iv.pt yc)))
    civMem (Iv.neg invd, Iv.neg (scalePos yc invd)) (wC ((yc : ℝ) / SR)) := by
  dsimp only
  set y : ℝ := (yc : ℝ) / SR
  have h1y2_pos : 0 < (Iv.add Iv.one (Iv.sq (Iv.pt yc))).lo := one_add_sq_lo_pos _
  have hinvd : (Iv.invPos (Iv.add Iv.one (Iv.sq (Iv.pt yc)))).mem ((1 + y ^ 2)⁻¹) :=
    Iv.mem_invPos (Iv.mem_add Iv.mem_one (Iv.mem_sq (Iv.mem_pt yc))) h1y2_pos
  have hw := wC_re_im y
  exact ⟨by rw [hw.1]; exact Iv.mem_neg hinvd, by rw [hw.2]; exact Iv.mem_neg (scalePos_mem hyc hinvd)⟩

lemma computeYFull_mem {yc : ℤ} (hyc : 0 ≤ yc) :
    let y : ℝ := (yc : ℝ) / SR
    let ye := computeYFull yc
    List.Forall₂ Iv.mem ye.w0 (w0R y) ∧
    List.Forall₂ Iv.mem ye.w1 (w1R y) ∧
    List.Forall₂ Iv.mem ye.w2 (w2R y) := by
  dsimp only
  set y : ℝ := (yc : ℝ) / SR
  set invd := Iv.invPos (Iv.add Iv.one (Iv.sq (Iv.pt yc)))
  set w : Iv × Iv := (Iv.neg invd, Iv.neg (scalePos yc invd))
  have hw : civMem w (wC y) := wIv_mem hyc
  set w2 := civMul w w; set w3 := civMul w2 w; set w4 := civMul w2 w2
  have hw2 : civMem w2 (wC y ^ 2) := by simpa [sq] using civMul_mem hw hw
  have hw3 : civMem w3 (wC y ^ 3) := by simpa [pow_succ] using civMul_mem hw2 hw
  have hw4 : civMem w4 (wC y ^ 4) := by
    have h := civMul_mem hw2 hw2; rwa [show wC y ^ 2 * wC y ^ 2 = wC y ^ 4 by ring] at h
  have hgo : ∀ (nis : List NodeInfo) (ts : List ℤ)
      (j10 j20 j11 j21 j12 j22 : List Iv) (r10 r20 r11 r21 r12 r22 : List ℝ),
      List.Forall₂ (fun ni tk => ni.t = tk ∧ NodeInfoValid ni) nis ts →
      List.Forall₂ Iv.mem j10 r10 → List.Forall₂ Iv.mem j20 r20 →
      List.Forall₂ Iv.mem j11 r11 → List.Forall₂ Iv.mem j21 r21 →
      List.Forall₂ Iv.mem j12 r12 → List.Forall₂ Iv.mem j22 r22 →
      let res := computeYFull.go yc w w2 (civNeg w2) (civNeg (civScaleInt 2 w3))
        (civScaleInt 2 w2) (civScaleInt 2 w3) (civScaleInt 4 w3) (civScaleInt 6 w4)
        nis j10 j20 j11 j21 j12 j22
      List.Forall₂ Iv.mem res.1 (r10.reverse ++ ts.map fun (tk : ℤ) => J10R y ((tk : ℝ) / SR)) ∧
      List.Forall₂ Iv.mem res.2.1 (r20.reverse ++ ts.map fun (tk : ℤ) => J20R y ((tk : ℝ) / SR)) ∧
      List.Forall₂ Iv.mem res.2.2.1 (r11.reverse ++ ts.map fun (tk : ℤ) => J11R y ((tk : ℝ) / SR)) ∧
      List.Forall₂ Iv.mem res.2.2.2.1 (r21.reverse ++ ts.map fun (tk : ℤ) => J21R y ((tk : ℝ) / SR)) ∧
      List.Forall₂ Iv.mem res.2.2.2.2.1 (r12.reverse ++ ts.map fun (tk : ℤ) => J12R y ((tk : ℝ) / SR)) ∧
      List.Forall₂ Iv.mem res.2.2.2.2.2 (r22.reverse ++ ts.map fun (tk : ℤ) => J22R y ((tk : ℝ) / SR)) := by
    intro nis ts
    induction nis generalizing ts with
    | nil =>
      intro j10 j20 j11 j21 j12 j22 r10 r20 r11 r21 r12 r22 hni h10 h20 h11 h21 h12 h22
      cases hni
      dsimp only [computeYFull.go]
      simp only [List.map_nil, List.append_nil]
      exact ⟨List.forall₂_reverse_iff.mpr h10, List.forall₂_reverse_iff.mpr h20,
             List.forall₂_reverse_iff.mpr h11, List.forall₂_reverse_iff.mpr h21,
             List.forall₂_reverse_iff.mpr h12, List.forall₂_reverse_iff.mpr h22⟩
    | cons ni rest ih =>
      intro j10 j20 j11 j21 j12 j22 r10 r20 r11 r21 r12 r22 hni h10 h20 h11 h21 h12 h22
      cases hni with
      | cons hhd htl =>
        rename_i tk tr
        have ht_pos : 0 < ni.t := hhd.2.1
        set tR : ℝ := (tk : ℝ) / SR
        have hnit : ((((ni.t : ℝ) / SR : ℝ) : ℂ)) = (tR : ℂ) := by
          dsimp only [tR]; rw [hhd.1]
        have hezt : civMem (mulNat ni.expNeg (sincosNarrowFast ⟨fdivN (yc * ni.t) 100000000, cdivN (yc * ni.t) 100000000⟩).2,
            mulNat ni.expNeg (sincosNarrowFast ⟨fdivN (yc * ni.t) 100000000, cdivN (yc * ni.t) 100000000⟩).1)
            (Complex.exp (zC y * (tR : ℂ))) := by
          have h := ezt_mem hyc hhd.2
          rwa [hnit] at h
        have ha10 : (civReMul w _).mem (J10R y tR) := civReMul_mem hw hezt
        have ha20 : (civReMul w2 _).mem (J20R y tR) := civReMul_mem hw2 hezt
        have hp11 : civMem (civAdd (civScalePos ni.t w) (civNeg w2)) ((tR : ℂ) * wC y - wC y ^ 2) := by
          have h := civAdd_mem (civScalePos_mem ht_pos.le hw) (civNeg_mem hw2)
          rw [hnit] at h; simpa [sub_eq_add_neg] using h
        have hp12 : civMem (civAdd (civScalePos ni.t w2) (civNeg (civScaleInt 2 w3))) ((tR : ℂ) * wC y ^ 2 - 2 * wC y ^ 3) := by
          have h := civAdd_mem (civScalePos_mem ht_pos.le hw2) (civNeg_mem (civScaleInt_mem (n := 2) (by norm_num) hw3))
          rw [hnit] at h; simpa [sub_eq_add_neg] using h
        have ha11 : (Iv.neg (civImMul _ _)).mem (J11R y tR) := Iv.mem_neg (civImMul_mem hp11 hezt)
        have ha21 : (Iv.neg (civImMul _ _)).mem (J21R y tR) := Iv.mem_neg (civImMul_mem hp12 hezt)
        have ht2 : (Iv.sq (Iv.pt ni.t)).mem (tR ^ 2) := by
          rw [hhd.1]; exact Iv.mem_sq (Iv.mem_pt tk)
        have hp21 : civMem (civAdd (civSub (civSMul (Iv.sq (Iv.pt ni.t)) w) (civScalePos ni.t (civScaleInt 2 w2))) (civScaleInt 2 w3))
            ((tR : ℂ) ^ 2 * wC y - 2 * (tR : ℂ) * wC y ^ 2 + 2 * wC y ^ 3) := by
          have h1 := civSMul_mem ht2 hw
          have h2 := civScalePos_mem ht_pos.le (civScaleInt_mem (n := 2) (by norm_num) hw2)
          have h3 := civScaleInt_mem (n := 2) (by norm_num) hw3
          have h := civAdd_mem (civSub_mem h1 h2) h3
          rw [hnit] at h
          have heq : ((tR ^ 2 : ℝ) : ℂ) * wC y - (tR : ℂ) * (((2 : ℤ) : ℝ) * wC y ^ 2) + (((2 : ℤ) : ℝ) : ℂ) * wC y ^ 3 =
              (tR : ℂ) ^ 2 * wC y - 2 * (tR : ℂ) * wC y ^ 2 + 2 * wC y ^ 3 := by push_cast; ring
          rwa [heq] at h
        have hp22 : civMem (civAdd (civSub (civSMul (Iv.sq (Iv.pt ni.t)) w2) (civScalePos ni.t (civScaleInt 4 w3))) (civScaleInt 6 w4))
            ((tR : ℂ) ^ 2 * wC y ^ 2 - 4 * (tR : ℂ) * wC y ^ 3 + 6 * wC y ^ 4) := by
          have h1 := civSMul_mem ht2 hw2
          have h2 := civScalePos_mem ht_pos.le (civScaleInt_mem (n := 4) (by norm_num) hw3)
          have h3 := civScaleInt_mem (n := 6) (by norm_num) hw4
          have h := civAdd_mem (civSub_mem h1 h2) h3
          rw [hnit] at h
          have heq : ((tR ^ 2 : ℝ) : ℂ) * wC y ^ 2 - (tR : ℂ) * (((4 : ℤ) : ℝ) * wC y ^ 3) + (((6 : ℤ) : ℝ) : ℂ) * wC y ^ 4 =
              (tR : ℂ) ^ 2 * wC y ^ 2 - 4 * (tR : ℂ) * wC y ^ 3 + 6 * wC y ^ 4 := by push_cast; ring
          rwa [heq] at h
        have ha12 : (Iv.neg (civReMul _ _)).mem (J12R y tR) := Iv.mem_neg (civReMul_mem hp21 hezt)
        have ha22 : (Iv.neg (civReMul _ _)).mem (J22R y tR) := Iv.mem_neg (civReMul_mem hp22 hezt)
        have hrec := ih tr _ _ _ _ _ _
          (J10R y tR :: r10) (J20R y tR :: r20) (J11R y tR :: r11) (J21R y tR :: r21)
          (J12R y tR :: r12) (J22R y tR :: r22) htl
          (List.Forall₂.cons ha10 h10) (List.Forall₂.cons ha20 h20)
          (List.Forall₂.cons ha11 h11) (List.Forall₂.cons ha21 h21)
          (List.Forall₂.cons ha12 h12) (List.Forall₂.cons ha22 h22)
        simpa [computeYFull.go, List.reverse_cons, List.append_assoc, tR] using hrec
  have h := hgo nodeInfos tNodes [] [] [] [] [] [] [] [] [] [] [] [] nodeInfos_valid
    List.Forall₂.nil List.Forall₂.nil List.Forall₂.nil List.Forall₂.nil List.Forall₂.nil List.Forall₂.nil
  simp only [List.reverse_nil, List.nil_append] at h
  have hmap : ∀ f : ℝ → ℝ, (tNodes.map fun (tk : ℤ) => f ((tk : ℝ) / SR)) = tNodesR.map f := fun f => by
    simp [tNodesR, List.map_map, Function.comp_def]
  rw [hmap (J10R y), hmap (J20R y), hmap (J11R y), hmap (J21R y), hmap (J12R y), hmap (J22R y)] at h
  dsimp only [computeYFull, w0R, w1R, w2R, tNodesR]
  exact ⟨mkWeightsFast_mem tNodes_valid.1 h.1 h.2.1 (by simp) (by simp),
         mkWeightsFast_mem tNodes_valid.1 h.2.2.1 h.2.2.2.1 (by simp) (by simp),
         mkWeightsFast_mem tNodes_valid.1 h.2.2.2.2.1 h.2.2.2.2.2 (by simp) (by simp)⟩

lemma computeYPhi_mem {yc : ℤ} (hyc : 0 ≤ yc) :
    let y : ℝ := (yc : ℝ) / SR
    let ye := computeYPhi yc
    List.Forall₂ Iv.mem ye.wp0 (wp0R y) ∧
    List.Forall₂ Iv.mem ye.wp1 (wp1R y) := by
  dsimp only
  set y : ℝ := (yc : ℝ) / SR
  set invd := Iv.invPos (Iv.add Iv.one (Iv.sq (Iv.pt yc)))
  set w : Iv × Iv := (Iv.neg invd, Iv.neg (scalePos yc invd))
  have hw : civMem w (wC y) := wIv_mem hyc
  set w2 := civMul w w; set w3 := civMul w2 w; set w4 := civMul w2 w2
  have hw2 : civMem w2 (wC y ^ 2) := by simpa [sq] using civMul_mem hw hw
  have hw3 : civMem w3 (wC y ^ 3) := by simpa [pow_succ] using civMul_mem hw2 hw
  have hw4 : civMem w4 (wC y ^ 4) := by
    have h := civMul_mem hw2 hw2; rwa [show wC y ^ 2 * wC y ^ 2 = wC y ^ 4 by ring] at h
  set iw := civMulI w; set iw2 := civMulI w2; set iw3 := civMulI w3
  set yw := civScalePos yc w; set yw2 := civScalePos yc w2
  set yw3 := civScalePos yc w3; set yw4 := civScalePos yc w4
  set iyw := civMulI yw; set iyw2 := civMulI yw2; set iyw3 := civMulI yw3
  set a0 := civSub (civScaleInt 2 w) iyw2; set a1 := iyw
  set b0 := civSub (civScaleInt 2 w2) (civScaleInt 2 iyw3); set b1 := iyw2
  set c0 := civSub (civNeg (civScaleInt 3 iw2)) (civScaleInt 2 yw3)
  set c1 := civAdd (civScaleInt 3 iw) (civScaleInt 2 yw2)
  set c2 := civNeg yw
  set d0 := civSub (civNeg (civScaleInt 6 iw3)) (civScaleInt 6 yw4)
  set d1 := civAdd (civScaleInt 3 iw2) (civScaleInt 4 yw3)
  set d2 := civNeg yw2
  have hiw : civMem iw (Complex.I * wC y) := civMulI_mem hw
  have hiw2 : civMem iw2 (Complex.I * wC y ^ 2) := civMulI_mem hw2
  have hiw3 : civMem iw3 (Complex.I * wC y ^ 3) := civMulI_mem hw3
  have hyw : civMem yw ((y : ℂ) * wC y) := civScalePos_mem hyc hw
  have hyw2 : civMem yw2 ((y : ℂ) * wC y ^ 2) := civScalePos_mem hyc hw2
  have hyw3 : civMem yw3 ((y : ℂ) * wC y ^ 3) := civScalePos_mem hyc hw3
  have hyw4 : civMem yw4 ((y : ℂ) * wC y ^ 4) := civScalePos_mem hyc hw4
  have hiyw : civMem iyw (Complex.I * ((y : ℂ) * wC y)) := civMulI_mem hyw
  have hiyw2 : civMem iyw2 (Complex.I * ((y : ℂ) * wC y ^ 2)) := civMulI_mem hyw2
  have hiyw3 : civMem iyw3 (Complex.I * ((y : ℂ) * wC y ^ 3)) := civMulI_mem hyw3
  have ha0 : civMem a0 (2 * wC y - Complex.I * (y : ℂ) * wC y ^ 2) := by
    have h := civSub_mem (civScaleInt_mem (n := 2) (by norm_num) hw) hiyw2
    have heq : (((2 : ℤ) : ℝ) : ℂ) * wC y - Complex.I * ((y : ℂ) * wC y ^ 2) = 2 * wC y - Complex.I * (y : ℂ) * wC y ^ 2 := by push_cast; ring
    rwa [heq] at h
  have hb0 : civMem b0 (2 * wC y ^ 2 - 2 * Complex.I * (y : ℂ) * wC y ^ 3) := by
    have h := civSub_mem (civScaleInt_mem (n := 2) (by norm_num) hw2) (civScaleInt_mem (n := 2) (by norm_num) hiyw3)
    have heq : (((2 : ℤ) : ℝ) : ℂ) * wC y ^ 2 - (((2 : ℤ) : ℝ) : ℂ) * (Complex.I * ((y : ℂ) * wC y ^ 3)) =
        2 * wC y ^ 2 - 2 * Complex.I * (y : ℂ) * wC y ^ 3 := by push_cast; ring
    rwa [heq] at h
  have hc0 : civMem c0 (-3 * Complex.I * wC y ^ 2 - 2 * (y : ℂ) * wC y ^ 3) := by
    have h := civSub_mem (civNeg_mem (civScaleInt_mem (n := 3) (by norm_num) hiw2)) (civScaleInt_mem (n := 2) (by norm_num) hyw3)
    have heq : -((((3 : ℤ) : ℝ) : ℂ) * (Complex.I * wC y ^ 2)) - (((2 : ℤ) : ℝ) : ℂ) * ((y : ℂ) * wC y ^ 3) =
        -3 * Complex.I * wC y ^ 2 - 2 * (y : ℂ) * wC y ^ 3 := by push_cast; ring
    rwa [heq] at h
  have hc1 : civMem c1 (3 * Complex.I * wC y + 2 * (y : ℂ) * wC y ^ 2) := by
    have h := civAdd_mem (civScaleInt_mem (n := 3) (by norm_num) hiw) (civScaleInt_mem (n := 2) (by norm_num) hyw2)
    have heq : (((3 : ℤ) : ℝ) : ℂ) * (Complex.I * wC y) + (((2 : ℤ) : ℝ) : ℂ) * ((y : ℂ) * wC y ^ 2) =
        3 * Complex.I * wC y + 2 * (y : ℂ) * wC y ^ 2 := by push_cast; ring
    rwa [heq] at h
  have hc2 : civMem c2 (-((y : ℂ) * wC y)) := civNeg_mem hyw
  have hd0 : civMem d0 (-6 * Complex.I * wC y ^ 3 - 6 * (y : ℂ) * wC y ^ 4) := by
    have h := civSub_mem (civNeg_mem (civScaleInt_mem (n := 6) (by norm_num) hiw3)) (civScaleInt_mem (n := 6) (by norm_num) hyw4)
    have heq : -((((6 : ℤ) : ℝ) : ℂ) * (Complex.I * wC y ^ 3)) - (((6 : ℤ) : ℝ) : ℂ) * ((y : ℂ) * wC y ^ 4) =
        -6 * Complex.I * wC y ^ 3 - 6 * (y : ℂ) * wC y ^ 4 := by push_cast; ring
    rwa [heq] at h
  have hd1 : civMem d1 (3 * Complex.I * wC y ^ 2 + 4 * (y : ℂ) * wC y ^ 3) := by
    have h := civAdd_mem (civScaleInt_mem (n := 3) (by norm_num) hiw2) (civScaleInt_mem (n := 4) (by norm_num) hyw3)
    have heq : (((3 : ℤ) : ℝ) : ℂ) * (Complex.I * wC y ^ 2) + (((4 : ℤ) : ℝ) : ℂ) * ((y : ℂ) * wC y ^ 3) =
        3 * Complex.I * wC y ^ 2 + 4 * (y : ℂ) * wC y ^ 3 := by push_cast; ring
    rwa [heq] at h
  have hd2 : civMem d2 (-((y : ℂ) * wC y ^ 2)) := civNeg_mem hyw2
  have hgo : ∀ (nis : List NodeInfo) (ts : List ℤ)
      (j10 j20 j11 j21 : List Iv) (r10 r20 r11 r21 : List ℝ),
      List.Forall₂ (fun ni tk => ni.t = tk ∧ NodeInfoValid ni) nis ts →
      List.Forall₂ Iv.mem j10 r10 → List.Forall₂ Iv.mem j20 r20 →
      List.Forall₂ Iv.mem j11 r11 → List.Forall₂ Iv.mem j21 r21 →
      let res := computeYPhi.go yc a0 a1 b0 b1 c0 c1 c2 d0 d1 d2 nis j10 j20 j11 j21
      List.Forall₂ Iv.mem res.1 (r10.reverse ++ ts.map fun (tk : ℤ) => 2 * J10R y ((tk : ℝ) / SR) + y * J11R y ((tk : ℝ) / SR)) ∧
      List.Forall₂ Iv.mem res.2.1 (r20.reverse ++ ts.map fun (tk : ℤ) => 2 * J20R y ((tk : ℝ) / SR) + y * J21R y ((tk : ℝ) / SR)) ∧
      List.Forall₂ Iv.mem res.2.2.1 (r11.reverse ++ ts.map fun (tk : ℤ) => 3 * J11R y ((tk : ℝ) / SR) + y * J12R y ((tk : ℝ) / SR)) ∧
      List.Forall₂ Iv.mem res.2.2.2 (r21.reverse ++ ts.map fun (tk : ℤ) => 3 * J21R y ((tk : ℝ) / SR) + y * J22R y ((tk : ℝ) / SR)) := by
    intro nis ts
    induction nis generalizing ts with
    | nil =>
      intro j10 j20 j11 j21 r10 r20 r11 r21 hni h10 h20 h11 h21
      cases hni
      dsimp only [computeYPhi.go]
      simp only [List.map_nil, List.append_nil]
      exact ⟨List.forall₂_reverse_iff.mpr h10, List.forall₂_reverse_iff.mpr h20,
             List.forall₂_reverse_iff.mpr h11, List.forall₂_reverse_iff.mpr h21⟩
    | cons ni rest ih =>
      intro j10 j20 j11 j21 r10 r20 r11 r21 hni h10 h20 h11 h21
      cases hni with
      | cons hhd htl =>
        rename_i tk tr
        have ht_pos : 0 < ni.t := hhd.2.1
        set tR : ℝ := (tk : ℝ) / SR
        set E : ℂ := Complex.exp (zC y * (tR : ℂ))
        have hnit : ((((ni.t : ℝ) / SR : ℝ) : ℂ)) = (tR : ℂ) := by
          dsimp only [tR]; rw [hhd.1]
        have hezt : civMem (mulNat ni.expNeg (sincosNarrowFast ⟨fdivN (yc * ni.t) 100000000, cdivN (yc * ni.t) 100000000⟩).2,
            mulNat ni.expNeg (sincosNarrowFast ⟨fdivN (yc * ni.t) 100000000, cdivN (yc * ni.t) 100000000⟩).1) E := by
          have h := ezt_mem hyc hhd.2
          rwa [hnit] at h
        have hq10 := civAdd_mem ha0 (civScalePos_mem ht_pos.le hiyw)
        have hq20 := civAdd_mem hb0 (civScalePos_mem ht_pos.le hiyw2)
        have hq11 := civAdd_mem hc0 (civScalePos_mem ht_pos.le (civAdd_mem hc1 (civScalePos_mem ht_pos.le hc2)))
        have hq21 := civAdd_mem hd0 (civScalePos_mem ht_pos.le (civAdd_mem hd1 (civScalePos_mem ht_pos.le hd2)))
        rw [hnit] at hq10 hq20 hq11 hq21
        have hm10 := civReMul_mem hq10 hezt
        have hm10_eq : ((2 * wC y - Complex.I * (y : ℂ) * wC y ^ 2 + (tR : ℂ) * (Complex.I * ((y : ℂ) * wC y))) * E).re =
            2 * J10R y tR + y * J11R y tR := by
          have h1 : (2 * wC y - Complex.I * (y : ℂ) * wC y ^ 2 + (tR : ℂ) * (Complex.I * ((y : ℂ) * wC y))) * E =
              (2 : ℝ) * (wC y * E) + (y : ℂ) * (Complex.I * (((tR : ℂ) * wC y - wC y ^ 2) * E)) := by push_cast; ring
          rw [h1]; simp [J10R, J11R, E, Complex.mul_re]
        rw [hm10_eq] at hm10
        have hm20 := civReMul_mem hq20 hezt
        have hm20_eq : ((2 * wC y ^ 2 - 2 * Complex.I * (y : ℂ) * wC y ^ 3 + (tR : ℂ) * (Complex.I * ((y : ℂ) * wC y ^ 2))) * E).re =
            2 * J20R y tR + y * J21R y tR := by
          have h1 : (2 * wC y ^ 2 - 2 * Complex.I * (y : ℂ) * wC y ^ 3 + (tR : ℂ) * (Complex.I * ((y : ℂ) * wC y ^ 2))) * E =
              (2 : ℝ) * (wC y ^ 2 * E) + (y : ℂ) * (Complex.I * (((tR : ℂ) * wC y ^ 2 - 2 * wC y ^ 3) * E)) := by push_cast; ring
          rw [h1]; simp [J20R, J21R, E, Complex.mul_re]
        rw [hm20_eq] at hm20
        have hm11 := civReMul_mem hq11 hezt
        have hm11_eq : ((-3 * Complex.I * wC y ^ 2 - 2 * (y : ℂ) * wC y ^ 3 +
            (tR : ℂ) * (3 * Complex.I * wC y + 2 * (y : ℂ) * wC y ^ 2 + (tR : ℂ) * -((y : ℂ) * wC y))) * E).re =
            3 * J11R y tR + y * J12R y tR := by
          have h1 : (-3 * Complex.I * wC y ^ 2 - 2 * (y : ℂ) * wC y ^ 3 +
              (tR : ℂ) * (3 * Complex.I * wC y + 2 * (y : ℂ) * wC y ^ 2 + (tR : ℂ) * -((y : ℂ) * wC y))) * E =
              (3 : ℝ) * (Complex.I * (((tR : ℂ) * wC y - wC y ^ 2) * E)) -
              (y : ℂ) * (((tR : ℂ) ^ 2 * wC y - 2 * (tR : ℂ) * wC y ^ 2 + 2 * wC y ^ 3) * E) := by push_cast; ring
          rw [h1]; simp [J11R, J12R, E, Complex.mul_re]; ring
        rw [hm11_eq] at hm11
        have hm21 := civReMul_mem hq21 hezt
        have hm21_eq : ((-6 * Complex.I * wC y ^ 3 - 6 * (y : ℂ) * wC y ^ 4 +
            (tR : ℂ) * (3 * Complex.I * wC y ^ 2 + 4 * (y : ℂ) * wC y ^ 3 + (tR : ℂ) * -((y : ℂ) * wC y ^ 2))) * E).re =
            3 * J21R y tR + y * J22R y tR := by
          have h1 : (-6 * Complex.I * wC y ^ 3 - 6 * (y : ℂ) * wC y ^ 4 +
              (tR : ℂ) * (3 * Complex.I * wC y ^ 2 + 4 * (y : ℂ) * wC y ^ 3 + (tR : ℂ) * -((y : ℂ) * wC y ^ 2))) * E =
              (3 : ℝ) * (Complex.I * (((tR : ℂ) * wC y ^ 2 - 2 * wC y ^ 3) * E)) -
              (y : ℂ) * (((tR : ℂ) ^ 2 * wC y ^ 2 - 4 * (tR : ℂ) * wC y ^ 3 + 6 * wC y ^ 4) * E) := by push_cast; ring
          rw [h1]; simp [J21R, J22R, E, Complex.mul_re]; ring
        rw [hm21_eq] at hm21
        have hrec := ih tr _ _ _ _
          ((2 * J10R y tR + y * J11R y tR) :: r10) ((2 * J20R y tR + y * J21R y tR) :: r20)
          ((3 * J11R y tR + y * J12R y tR) :: r11) ((3 * J21R y tR + y * J22R y tR) :: r21) htl
          (List.Forall₂.cons hm10 h10) (List.Forall₂.cons hm20 h20)
          (List.Forall₂.cons hm11 h11) (List.Forall₂.cons hm21 h21)
        simpa [computeYPhi.go, List.reverse_cons, List.append_assoc, tR] using hrec
  have h := hgo nodeInfos tNodes [] [] [] [] [] [] [] [] nodeInfos_valid
    List.Forall₂.nil List.Forall₂.nil List.Forall₂.nil List.Forall₂.nil
  simp only [List.reverse_nil, List.nil_append] at h
  have hmap : ∀ f : ℝ → ℝ, (tNodes.map fun (tk : ℤ) => f ((tk : ℝ) / SR)) = tNodesR.map f := fun f => by
    simp [tNodesR, List.map_map, Function.comp_def]
  rw [hmap (fun t => 2 * J10R y t + y * J11R y t), hmap (fun t => 2 * J20R y t + y * J21R y t),
      hmap (fun t => 3 * J11R y t + y * J12R y t), hmap (fun t => 3 * J21R y t + y * J22R y t)] at h
  dsimp only [computeYPhi, wp0R, wp1R, tNodesR]
  exact ⟨mkWeightsFast_mem tNodes_valid.1 h.1 h.2.1 (by simp) (by simp),
         mkWeightsFast_mem tNodes_valid.1 h.2.2.1 h.2.2.2 (by simp) (by simp)⟩

/-! #### Exact Connections to `F`, `F'`, `Phi`, Unified Derivatives, and 2nd-Derivative Bounds -/

noncomputable def G_int (m k : ℕ) (ty tb : ℝ → ℝ) (β y : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), t ^ m * Real.exp (-t) * thetaF t ^ k * ty (y * t) * tb (β * thetaF t)

lemma integrableOn_tpow_abslog_exp (m : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-t) * (t * |Real.log t|)) (Ioi 0) := by
  have hdom : IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-t) + t ^ (m + 2) * Real.exp (-t)) (Ioi 0) :=
    (integrableOn_pow_exp_neg_iv m).add (integrableOn_pow_exp_neg_iv (m + 2))
  refine hdom.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t (ht : 0 < t); have ht0 : t ≠ 0 := ht.ne'
    exact (by fun_prop : ContinuousAt (fun x : ℝ => x ^ m * Real.exp (-x) * (x * |Real.log x|)) t).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have htl : t * |Real.log t| ≤ 1 + t ^ 2 := by
      rcases le_total t 1 with ht1 | ht1
      · rw [abs_of_nonpos (Real.log_nonpos ht.le ht1)]
        have h1 := x_mul_neg_log_le_inv_exp ht
        have he : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        nlinarith [sq_nonneg t]
      · rw [abs_of_nonneg (Real.log_nonneg ht1)]
        have h1 : Real.log t ≤ t := by linarith [Real.log_le_sub_one_of_pos ht]
        nlinarith
    have hpow : t ^ (m + 2) = t ^ m * t ^ 2 := pow_add t m 2
    calc t ^ m * Real.exp (-t) * (t * |Real.log t|)
        ≤ t ^ m * Real.exp (-t) * (1 + t ^ 2) := mul_le_mul_of_nonneg_left htl (by positivity)
      _ = t ^ m * Real.exp (-t) + t ^ (m + 2) * Real.exp (-t) := by rw [hpow]; ring

lemma G_int_bound_integrable (m k : ℕ) (hk : k ≤ 2) :
    IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-t) * |thetaF t| ^ k) (Ioi 0) := by
  interval_cases k
  · simpa using integrableOn_pow_exp_neg_iv m
  · have h : IntegrableOn (fun t : ℝ => (2 / Real.pi) * (t ^ m * Real.exp (-t) * (t * |Real.log t|))) (Ioi 0) :=
      (integrableOn_tpow_abslog_exp m).const_mul (2 / Real.pi)
    refine h.congr_fun (fun t (ht : 0 < t) => ?_) measurableSet_Ioi
    unfold thetaF
    rw [pow_one, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi), abs_of_pos ht]
    ring
  · have h : IntegrableOn (fun t : ℝ => (4 / Real.pi ^ 2) * (t ^ m * Real.exp (-t) * (t ^ 2 * (Real.log t) ^ 2))) (Ioi 0) :=
      (integrableOn_tpow_logsq_exp m).const_mul (4 / Real.pi ^ 2)
    refine h.congr_fun (fun t (ht : 0 < t) => ?_) measurableSet_Ioi
    unfold thetaF
    rw [sq_abs]; ring

lemma continuousAt_G_int_integrand (m k : ℕ) {ty tb : ℝ → ℝ} (hty : Continuous ty) (htb : Continuous tb)
    (β y t : ℝ) (ht : 0 < t) :
    ContinuousAt (fun x : ℝ => x ^ m * Real.exp (-x) * thetaF x ^ k * ty (y * x) * tb (β * thetaF x)) t := by
  have ht0 : t ≠ 0 := ht.ne'
  have hth : ContinuousAt thetaF t := by unfold thetaF; fun_prop
  have h1 : ContinuousAt (fun x : ℝ => x ^ m * Real.exp (-x)) t := by fun_prop
  have h2 : ContinuousAt (fun x : ℝ => thetaF x ^ k) t := hth.pow k
  have h3 : ContinuousAt (fun x : ℝ => ty (y * x)) t := (hty.comp (continuous_const.mul continuous_id)).continuousAt
  have h4 : ContinuousAt (fun x : ℝ => tb (β * thetaF x)) t :=
    ContinuousAt.comp (f := fun x : ℝ => β * thetaF x) htb.continuousAt (continuousAt_const.mul hth)
  exact ((h1.mul h2).mul h3).mul h4

lemma G_int_continuous (m k : ℕ) (hk : k ≤ 2) {ty tb : ℝ → ℝ}
    (hty : Continuous ty) (htb : Continuous tb)
    (hby : ∀ x, |ty x| ≤ 1) (hbb : ∀ x, |tb x| ≤ 1) :
    Continuous fun p : ℝ × ℝ => G_int m k ty tb p.2 p.1 := by
  unfold G_int
  refine continuous_of_dominated (bound := fun t : ℝ => t ^ m * Real.exp (-t) * |thetaF t| ^ k) ?_ ?_ ?_ ?_
  · intro p
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t (ht : 0 < t)
    exact (continuousAt_G_int_integrand m k hty htb p.2 p.1 t ht).continuousWithinAt
  · intro p
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht.le m),
        abs_of_pos (Real.exp_pos _), abs_pow]
    calc t ^ m * Real.exp (-t) * |thetaF t| ^ k * |ty (p.1 * t)| * |tb (p.2 * thetaF t)|
        ≤ t ^ m * Real.exp (-t) * |thetaF t| ^ k * 1 * 1 := by
          have hnn : 0 ≤ t ^ m * Real.exp (-t) * |thetaF t| ^ k := by positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hby _) hnn) (hbb _) (abs_nonneg _) (by linarith)
      _ = t ^ m * Real.exp (-t) * |thetaF t| ^ k := by ring
  · exact G_int_bound_integrable m k hk
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have h1 : Continuous fun p : ℝ × ℝ => ty (p.1 * t) := hty.comp (continuous_fst.mul continuous_const)
    have h2 : Continuous fun p : ℝ × ℝ => tb (p.2 * thetaF t) := htb.comp (continuous_snd.mul continuous_const)
    exact (continuous_const.mul h1).mul h2

lemma hasDerivAt_G_int_y (m k : ℕ) (hk : k ≤ 2) {ty ty' tb : ℝ → ℝ}
    (hty : ∀ x, HasDerivAt ty (ty' x) x) (hty'_cont : Continuous ty') (htb : Continuous tb)
    (hby : ∀ x, |ty x| ≤ 1) (hby' : ∀ x, |ty' x| ≤ 1) (hbb : ∀ x, |tb x| ≤ 1) (β y : ℝ) :
    HasDerivAt (fun u => G_int m k ty tb β u) (G_int (m + 1) k ty' tb β y) y := by
  have hty_cont : Continuous ty := continuous_iff_continuousAt.mpr fun x => (hty x).continuousAt
  have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (x₀ := y) (s := Set.univ) Filter.univ_mem
    (F := fun u t => t ^ m * Real.exp (-t) * thetaF t ^ k * ty (u * t) * tb (β * thetaF t))
    (F' := fun u t => t ^ (m + 1) * Real.exp (-t) * thetaF t ^ k * ty' (u * t) * tb (β * thetaF t))
    (bound := fun t => t ^ (m + 1) * Real.exp (-t) * |thetaF t| ^ k)
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact h1.2
  · refine Eventually.of_forall fun u => ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t (ht : 0 < t)
    exact (continuousAt_G_int_integrand m k hty_cont htb β u t ht).continuousWithinAt
  · refine (G_int_bound_integrable m k hk).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t (ht : 0 < t)
      exact (continuousAt_G_int_integrand m k hty_cont htb β y t ht).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht.le m),
          abs_of_pos (Real.exp_pos _), abs_pow]
      have hnn : 0 ≤ t ^ m * Real.exp (-t) * |thetaF t| ^ k := by positivity
      calc _ ≤ t ^ m * Real.exp (-t) * |thetaF t| ^ k * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hby _) hnn) (hbb _) (abs_nonneg _) (by linarith)
        _ = _ := by ring
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t (ht : 0 < t)
    exact (continuousAt_G_int_integrand (m + 1) k hty'_cont htb β y t ht).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) u _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht.le (m + 1)),
        abs_of_pos (Real.exp_pos _), abs_pow]
    have hnn : 0 ≤ t ^ (m + 1) * Real.exp (-t) * |thetaF t| ^ k := by positivity
    calc _ ≤ t ^ (m + 1) * Real.exp (-t) * |thetaF t| ^ k * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hby' _) hnn) (hbb _) (abs_nonneg _) (by linarith)
      _ = _ := by ring
  · exact G_int_bound_integrable (m + 1) k hk
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ u _
    have hlin : HasDerivAt (fun x : ℝ => x * t) t u := by simpa using (hasDerivAt_id u).mul_const t
    have hcomp := (hty (u * t)).comp u hlin
    exact ((hcomp.const_mul (t ^ m * Real.exp (-t) * thetaF t ^ k)).mul_const (tb (β * thetaF t))).congr_deriv
      (by rw [pow_succ]; ring)

lemma hasDerivAt_G_int_b (m k : ℕ) (hk : k ≤ 1) {ty tb tb' : ℝ → ℝ}
    (hty : Continuous ty) (htb : ∀ x, HasDerivAt tb (tb' x) x) (htb'_cont : Continuous tb')
    (hby : ∀ x, |ty x| ≤ 1) (hbb : ∀ x, |tb x| ≤ 1) (hbb' : ∀ x, |tb' x| ≤ 1) (β y : ℝ) :
    HasDerivAt (fun v => G_int m k ty tb v y) (G_int m (k + 1) ty tb' β y) β := by
  have htb_cont : Continuous tb := continuous_iff_continuousAt.mpr fun x => (htb x).continuousAt
  have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (x₀ := β) (s := Set.univ) Filter.univ_mem
    (F := fun v t => t ^ m * Real.exp (-t) * thetaF t ^ k * ty (y * t) * tb (v * thetaF t))
    (F' := fun v t => t ^ m * Real.exp (-t) * thetaF t ^ (k + 1) * ty (y * t) * tb' (v * thetaF t))
    (bound := fun t => t ^ m * Real.exp (-t) * |thetaF t| ^ (k + 1))
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact h1.2
  · refine Eventually.of_forall fun v => ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t (ht : 0 < t)
    exact (continuousAt_G_int_integrand m k hty htb_cont v y t ht).continuousWithinAt
  · refine (G_int_bound_integrable m k (by omega)).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t (ht : 0 < t)
      exact (continuousAt_G_int_integrand m k hty htb_cont β y t ht).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht.le m),
          abs_of_pos (Real.exp_pos _), abs_pow]
      have hnn : 0 ≤ t ^ m * Real.exp (-t) * |thetaF t| ^ k := by positivity
      calc _ ≤ t ^ m * Real.exp (-t) * |thetaF t| ^ k * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hby _) hnn) (hbb _) (abs_nonneg _) (by linarith)
        _ = _ := by ring
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t (ht : 0 < t)
    exact (continuousAt_G_int_integrand m (k + 1) hty htb'_cont β y t ht).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) v _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht.le m),
        abs_of_pos (Real.exp_pos _), abs_pow]
    have hnn : 0 ≤ t ^ m * Real.exp (-t) * |thetaF t| ^ (k + 1) := by positivity
    calc _ ≤ t ^ m * Real.exp (-t) * |thetaF t| ^ (k + 1) * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hby _) hnn) (hbb' _) (abs_nonneg _) (by linarith)
      _ = _ := by ring
  · exact G_int_bound_integrable m (k + 1) (by omega)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ v _
    have hlin : HasDerivAt (fun x : ℝ => x * thetaF t) (thetaF t) v := by simpa using (hasDerivAt_id v).mul_const (thetaF t)
    have hcomp := (htb (v * thetaF t)).comp v hlin
    exact (hcomp.const_mul (t ^ m * Real.exp (-t) * thetaF t ^ k * ty (y * t))).congr_deriv
      (by rw [pow_succ]; ring)

lemma G_int_neg_ty (m k : ℕ) (ty tb : ℝ → ℝ) (β y : ℝ) :
    G_int m k (fun x => -ty x) tb β y = -G_int m k ty tb β y := by
  unfold G_int; rw [← integral_neg]; congr 1; ext t; ring

lemma G_int_neg_tb (m k : ℕ) (ty tb : ℝ → ℝ) (β y : ℝ) :
    G_int m k ty (fun x => -tb x) β y = -G_int m k ty tb β y := by
  unfold G_int; rw [← integral_neg]; congr 1; ext t; ring

lemma abs_G_int_le (m k : ℕ) (hk : k ≤ 2) {ty tb : ℝ → ℝ}
    (hty : Continuous ty) (htb : Continuous tb)
    (hby : ∀ x, |ty x| ≤ 1) (hbb : ∀ x, |tb x| ≤ 1) (β y : ℝ) :
    |G_int m k ty tb β y| ≤ ∫ t in Ioi (0 : ℝ), t ^ m * Real.exp (-t) * |thetaF t| ^ k := by
  unfold G_int
  calc |∫ t in Ioi (0 : ℝ), t ^ m * Real.exp (-t) * thetaF t ^ k * ty (y * t) * tb (β * thetaF t)|
      ≤ ∫ t in Ioi (0 : ℝ), |t ^ m * Real.exp (-t) * thetaF t ^ k * ty (y * t) * tb (β * thetaF t)| := by
        have hni := norm_integral_le_integral_norm (μ := volume.restrict (Ioi (0 : ℝ)))
          (fun t => t ^ m * Real.exp (-t) * thetaF t ^ k * ty (y * t) * tb (β * thetaF t))
        simp only [Real.norm_eq_abs] at hni; exact hni
    _ ≤ _ := by
      refine setIntegral_mono_on ?_ (G_int_bound_integrable m k hk) measurableSet_Ioi fun t (ht : 0 < t) => ?_
      · refine (G_int_bound_integrable m k hk).mono' ?_ ?_
        · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
          intro u (hu : 0 < u)
          exact (continuousAt_G_int_integrand m k hty htb β y u hu).abs.continuousWithinAt
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
          rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_mul, abs_mul, abs_mul,
              abs_of_nonneg (pow_nonneg hu.le m), abs_of_pos (Real.exp_pos _), abs_pow]
          have hnn : 0 ≤ u ^ m * Real.exp (-u) * |thetaF u| ^ k := by positivity
          calc _ ≤ u ^ m * Real.exp (-u) * |thetaF u| ^ k * 1 * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hby _) hnn) (hbb _) (abs_nonneg _) (by linarith)
            _ = _ := by ring
      · rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht.le m),
            abs_of_pos (Real.exp_pos _), abs_pow]
        have hnn : 0 ≤ t ^ m * Real.exp (-t) * |thetaF t| ^ k := by positivity
        calc _ ≤ t ^ m * Real.exp (-t) * |thetaF t| ^ k * 1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hby _) hnn) (hbb _) (abs_nonneg _) (by linarith)
          _ = _ := by ring

-- Exact β = 0 integrals of K0, K1, K2
lemma integral_K0_K1_K2_Ioi (y : ℝ) :
    (∫ t in Ioi (0 : ℝ), K0 y t) = (1 + y ^ 2)⁻¹ ∧
    (∫ t in Ioi (0 : ℝ), K1 y t) = -2 * y / (1 + y ^ 2) ^ 2 ∧
    (∫ t in Ioi (0 : ℝ), K2 y t) = (6 * y ^ 2 - 2) / (1 + y ^ 2) ^ 3 := by
  have hw := wC_re_im y
  have hden : (1 : ℝ) + y ^ 2 ≠ 0 := by positivity
  have hnorm_e : ∀ t : ℝ, ‖Complex.exp (zC y * (t : ℂ))‖ = Real.exp (-t) := fun t => by
    rw [Complex.norm_exp]; simp [zC]
  have htop_pow : ∀ (n : ℕ) (c : ℂ), Tendsto (fun t : ℝ => (c * (t : ℂ) ^ n * Complex.exp (zC y * (t : ℂ)))) atTop (𝓝 0) := by
    intro n c
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul ‖c‖
    rw [mul_zero] at h1
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht, hnorm_e]; ring_nf; exact le_rfl
  have hi0 : IntegrableOn (K0 y) (Ioi 0) := by
    refine (integrableOn_pow_exp_neg_iv 0).mono' (by unfold K0; fun_prop : Continuous (K0 y)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Real.norm_eq_abs, K0, abs_mul, abs_of_pos (Real.exp_pos _), pow_zero, one_mul]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hi1 : IntegrableOn (K1 y) (Ioi 0) := by
    refine (integrableOn_pow_exp_neg_iv 1).mono' (by unfold K1; fun_prop : Continuous (K1 y)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_eq_abs, K1, abs_mul, abs_mul, abs_neg, abs_of_pos ht, abs_of_pos (Real.exp_pos _), pow_one]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have hi2 : IntegrableOn (K2 y) (Ioi 0) := by
    refine (integrableOn_pow_exp_neg_iv 2).mono' (by unfold K2; fun_prop : Continuous (K2 y)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_eq_abs, K2, abs_mul, abs_mul, abs_neg, abs_of_pos (sq_pos_of_pos ht), abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  refine ⟨?_, ?_, ?_⟩
  · have htop : Tendsto (J10R y) atTop (𝓝 0) := by
      have h := Complex.continuous_re.continuousAt.tendsto.comp (htop_pow 0 (wC y))
      simp only [Complex.zero_re] at h
      exact h.congr fun t => by unfold J10R; simp
    have hcont0 : Continuous (J10R y) := by unfold J10R; fun_prop
    have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont0.continuousWithinAt
      (fun t _ => (hasDerivAt_J_basis y t).1.1) hi0 htop
    simp only [J10R, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, hw.1, zero_sub, neg_neg] at h
    exact h
  · have htop : Tendsto (J11R y) atTop (𝓝 0) := by
      have h1 := ((htop_pow 1 (wC y)).sub (htop_pow 0 (wC y ^ 2)))
      rw [sub_zero] at h1
      have h2 := (Complex.continuous_im.continuousAt.tendsto.comp h1).neg
      simp only [Complex.zero_im, neg_zero] at h2
      exact h2.congr fun t => by simp only [Function.comp_apply, J11R]; congr 2; ring
    have hcont1 : Continuous (J11R y) := by unfold J11R; fun_prop
    have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont1.continuousWithinAt
      (fun t _ => (hasDerivAt_J_basis y t).2.1.1) hi1 htop
    have h0 : J11R y 0 = 2 * y / (1 + y ^ 2) ^ 2 := by
      unfold J11R
      simp only [Complex.ofReal_zero, zero_mul, zero_sub, mul_zero, Complex.exp_zero, mul_one, Complex.neg_im, neg_neg,
        sq, Complex.mul_im, hw.1, hw.2]
      field_simp [hden]; ring
    rw [h0] at h; rw [h]; ring
  · have htop : Tendsto (J12R y) atTop (𝓝 0) := by
      have h1 := (((htop_pow 2 (wC y)).sub (htop_pow 1 (2 * wC y ^ 2))).add (htop_pow 0 (2 * wC y ^ 3)))
      simp only [sub_zero, add_zero] at h1
      have h2 := (Complex.continuous_re.continuousAt.tendsto.comp h1).neg
      simp only [Complex.zero_re, neg_zero] at h2
      exact h2.congr fun t => by simp only [Function.comp_apply, J12R]; congr 2; ring
    have hcont2 : Continuous (J12R y) := by unfold J12R; fun_prop
    have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont2.continuousWithinAt
      (fun t _ => (hasDerivAt_J_basis y t).2.2.1) hi2 htop
    have h0 : J12R y 0 = -(6 * y ^ 2 - 2) / (1 + y ^ 2) ^ 3 := by
      unfold J12R
      simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
        mul_zero, sub_self, zero_add, Complex.exp_zero, mul_one]
      rw [show (2 : ℂ) * wC y ^ 3 = (2 : ℂ) * (wC y * (wC y * wC y)) by ring]
      simp only [Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, hw.1, hw.2]
      field_simp [hden]; ring
    rw [h0] at h; rw [h]; ring

-- Explicit partial derivatives of F and exact identities with I00R..I11R
noncomputable def FbR (β y : ℝ) : ℝ := -G_int 0 1 Real.cos Real.sin β y
noncomputable def FyyR (β y : ℝ) : ℝ := -G_int 2 0 Real.cos Real.cos β y
noncomputable def FybR (β y : ℝ) : ℝ := G_int 1 1 Real.sin Real.sin β y
noncomputable def FbbR (β y : ℝ) : ℝ := -G_int 0 2 Real.cos Real.cos β y
noncomputable def FyyyR (β y : ℝ) : ℝ := G_int 3 0 Real.sin Real.cos β y
noncomputable def FyybR (β y : ℝ) : ℝ := G_int 2 1 Real.cos Real.sin β y
noncomputable def FybbR (β y : ℝ) : ℝ := G_int 1 2 Real.sin Real.cos β y

lemma F_eq_G_int (β y : ℝ) : F β y = G_int 0 0 Real.cos Real.cos β y := by
  unfold F G_int thetaF; congr 1; ext t; simp only [pow_zero, one_mul, mul_one]; ring_nf

lemma F'_eq_G_int (β y : ℝ) : F' β y = -G_int 1 0 Real.sin Real.cos β y := by
  unfold F' G_int thetaF; congr 1; congr 1; ext t; simp only [pow_one, pow_zero, mul_one]; ring_nf

lemma F_I_identities {β y : ℝ} (_hβ0 : 0 ≤ β) :
    F β y = (1 + y ^ 2)⁻¹ - I00R β y ∧
    F' β y = -2 * y / (1 + y ^ 2) ^ 2 - I10R β y ∧
    FyyR β y = (6 * y ^ 2 - 2) / (1 + y ^ 2) ^ 3 - I20R β y ∧
    FbR β y = -I01R β y ∧
    FybR β y = -I11R β y ∧
    Phi β y = 2 / (1 + y ^ 2) ^ 2 - (2 * I00R β y + y * I10R β y) ∧
    3 * F' β y + y * FyyR β y = -8 * y / (1 + y ^ 2) ^ 3 - (3 * I10R β y + y * I20R β y) ∧
    2 * FbR β y + y * FybR β y = -(2 * I01R β y + y * I11R β y) := by
  have hk := integral_K0_K1_K2_Ioi y
  have hi0 : IntegrableOn (K0 y) (Ioi 0) := by
    refine (integrableOn_pow_exp_neg_iv 0).mono' (by unfold K0; fun_prop : Continuous _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Real.norm_eq_abs, K0, abs_mul, abs_of_pos (Real.exp_pos _), pow_zero, one_mul]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hi1 : IntegrableOn (K1 y) (Ioi 0) := by
    refine (integrableOn_pow_exp_neg_iv 1).mono' (by unfold K1; fun_prop : Continuous _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_eq_abs, K1, abs_mul, abs_mul, abs_neg, abs_of_pos ht, abs_of_pos (Real.exp_pos _), pow_one]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have hi2 : IntegrableOn (K2 y) (Ioi 0) := by
    refine (integrableOn_pow_exp_neg_iv 2).mono' (by unfold K2; fun_prop : Continuous _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_eq_abs, K2, abs_mul, abs_mul, abs_neg, abs_of_pos (sq_pos_of_pos ht), abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hF0 : IntegrableOn (fun t => K0 y t * Real.cos (β * thetaF t)) (Ioi 0) := by
    refine (integrableOn_pow_exp_neg_iv 0).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t (ht : 0 < t); have ht0 : t ≠ 0 := ht.ne'
      exact (by unfold K0 thetaF; fun_prop : ContinuousAt _ t).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      rw [Real.norm_eq_abs, abs_mul, K0, abs_mul, abs_of_pos (Real.exp_pos _), pow_zero, one_mul]
      calc Real.exp (-t) * |Real.cos (y * t)| * |Real.cos (β * thetaF t)|
          ≤ Real.exp (-t) * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
        _ = Real.exp (-t) := by ring
  have hF1 : IntegrableOn (fun t => K1 y t * Real.cos (β * thetaF t)) (Ioi 0) := by
    refine (integrableOn_pow_exp_neg_iv 1).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t (ht : 0 < t); have ht0 : t ≠ 0 := ht.ne'
      exact (by unfold K1 thetaF; fun_prop : ContinuousAt _ t).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [Real.norm_eq_abs, abs_mul, K1, abs_mul, abs_mul, abs_neg, abs_of_pos ht, abs_of_pos (Real.exp_pos _), pow_one]
      calc t * Real.exp (-t) * |Real.sin (y * t)| * |Real.cos (β * thetaF t)|
          ≤ t * Real.exp (-t) * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
        _ = t * Real.exp (-t) := by ring
  have hF2 : IntegrableOn (fun t => K2 y t * Real.cos (β * thetaF t)) (Ioi 0) := by
    refine (integrableOn_pow_exp_neg_iv 2).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t (ht : 0 < t); have ht0 : t ≠ 0 := ht.ne'
      exact (by unfold K2 thetaF; fun_prop : ContinuousAt _ t).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [Real.norm_eq_abs, abs_mul, K2, abs_mul, abs_mul, abs_neg, abs_of_pos (sq_pos_of_pos ht), abs_of_pos (Real.exp_pos _)]
      calc t ^ 2 * Real.exp (-t) * |Real.cos (y * t)| * |Real.cos (β * thetaF t)|
          ≤ t ^ 2 * Real.exp (-t) * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
        _ = t ^ 2 * Real.exp (-t) := by ring
  have h1 : F β y = (1 + y ^ 2)⁻¹ - I00R β y := by
    unfold I00R g0F
    have heq : (fun t => K0 y t * (1 - Real.cos (β * thetaF t))) = (fun t => K0 y t - K0 y t * Real.cos (β * thetaF t)) := by ext t; ring
    rw [heq, integral_sub hi0 hF0, hk.1]
    have hFm : (∫ t in Ioi (0 : ℝ), K0 y t * Real.cos (β * thetaF t)) = F β y := by
      unfold F K0 thetaF; congr 1; ext t; ring_nf
    linarith
  have h2 : F' β y = -2 * y / (1 + y ^ 2) ^ 2 - I10R β y := by
    unfold I10R g0F
    have heq : (fun t => K1 y t * (1 - Real.cos (β * thetaF t))) = (fun t => K1 y t - K1 y t * Real.cos (β * thetaF t)) := by ext t; ring
    rw [heq, integral_sub hi1 hF1, hk.2.1]
    have hFm : (∫ t in Ioi (0 : ℝ), K1 y t * Real.cos (β * thetaF t)) = F' β y := by
      unfold F' K1 thetaF; rw [← integral_neg]; congr 1; ext t; ring_nf
    linarith
  have h3 : FyyR β y = (6 * y ^ 2 - 2) / (1 + y ^ 2) ^ 3 - I20R β y := by
    unfold I20R g0F
    have heq : (fun t => K2 y t * (1 - Real.cos (β * thetaF t))) = (fun t => K2 y t - K2 y t * Real.cos (β * thetaF t)) := by ext t; ring
    rw [heq, integral_sub hi2 hF2, hk.2.2]
    have hFm : (∫ t in Ioi (0 : ℝ), K2 y t * Real.cos (β * thetaF t)) = FyyR β y := by
      unfold FyyR G_int K2; rw [← integral_neg]; congr 1; ext t; simp only [pow_zero, mul_one]; ring
    linarith
  have h4 : FbR β y = -I01R β y := by
    unfold FbR I01R G_int K0 g1F; congr 1; congr 1; ext t; simp only [pow_zero, pow_one, one_mul]; ring
  have h5 : FybR β y = -I11R β y := by
    unfold FybR I11R G_int K1 g1F; rw [← integral_neg]; congr 1; ext t; simp only [pow_one]; ring
  have hden : (1 : ℝ) + y ^ 2 ≠ 0 := by positivity
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_⟩
  · unfold Phi; rw [h1, h2]; field_simp [hden]; ring
  · rw [h2, h3]; field_simp [hden]; ring
  · rw [h4, h5]; ring

-- All partial derivatives of F and continuity
lemma F_all_derivs (β y : ℝ) :
    (HasDerivAt (fun u => F β u) (F' β y) y ∧ HasDerivAt (fun v => F v y) (FbR β y) β) ∧
    (HasDerivAt (fun u => F' β u) (FyyR β y) y ∧ HasDerivAt (fun v => F' v y) (FybR β y) β) ∧
    (HasDerivAt (fun u => FbR β u) (FybR β y) y ∧ HasDerivAt (fun v => FbR v y) (FbbR β y) β) ∧
    (HasDerivAt (fun u => FyyR β u) (FyyyR β y) y ∧ HasDerivAt (fun v => FyyR v y) (FyybR β y) β) ∧
    (HasDerivAt (fun u => FybR β u) (FyybR β y) y ∧ HasDerivAt (fun v => FybR v y) (FybbR β y) β) ∧
    (HasDerivAt (fun u => FbbR β u) (FybbR β y) y) := by
  have hcos : ∀ x : ℝ, HasDerivAt Real.cos (-Real.sin x) x := Real.hasDerivAt_cos
  have hsin : ∀ x : ℝ, HasDerivAt Real.sin (Real.cos x) x := Real.hasDerivAt_sin
  have hbc : ∀ x : ℝ, |Real.cos x| ≤ 1 := Real.abs_cos_le_one
  have hbs : ∀ x : ℝ, |Real.sin x| ≤ 1 := Real.abs_sin_le_one
  have hbns : ∀ x : ℝ, |-Real.sin x| ≤ 1 := fun x => by rw [abs_neg]; exact hbs x
  refine ⟨⟨hasDerivAt_F β y, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · have h := hasDerivAt_G_int_b 0 0 (by omega) Real.continuous_cos hcos Real.continuous_sin.neg hbc hbc hbns β y
    rw [G_int_neg_tb] at h; exact h.congr_of_eventuallyEq (Eventually.of_forall fun v => F_eq_G_int v y)
  · have h := (hasDerivAt_G_int_y 1 0 (by omega) hsin Real.continuous_cos Real.continuous_cos hbs hbc hbc β y).neg
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun u => F'_eq_G_int β u)
  · have h := (hasDerivAt_G_int_b 1 0 (by omega) Real.continuous_sin hcos Real.continuous_sin.neg hbs hbc hbns β y).neg
    rw [G_int_neg_tb, neg_neg] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun v => F'_eq_G_int v y)
  · have h := (hasDerivAt_G_int_y 0 1 (by omega) hcos Real.continuous_sin.neg Real.continuous_sin hbc hbns hbs β y).neg
    rw [G_int_neg_ty, neg_neg] at h; exact h
  · exact (hasDerivAt_G_int_b 0 1 (by omega) Real.continuous_cos hsin Real.continuous_cos hbc hbs hbc β y).neg
  · have h := (hasDerivAt_G_int_y 2 0 (by omega) hcos Real.continuous_sin.neg Real.continuous_cos hbc hbns hbc β y).neg
    rw [G_int_neg_ty, neg_neg] at h; exact h
  · have h := (hasDerivAt_G_int_b 2 0 (by omega) Real.continuous_cos hcos Real.continuous_sin.neg hbc hbc hbns β y).neg
    rw [G_int_neg_tb, neg_neg] at h; exact h
  · exact hasDerivAt_G_int_y 1 1 (by omega) hsin Real.continuous_cos Real.continuous_sin hbs hbc hbs β y
  · exact hasDerivAt_G_int_b 1 1 (by omega) Real.continuous_sin hsin Real.continuous_cos hbs hbs hbc β y
  · have h := (hasDerivAt_G_int_y 0 2 (by omega) hcos Real.continuous_sin.neg Real.continuous_cos hbc hbns hbc β y).neg
    rw [G_int_neg_ty, neg_neg] at h; exact h

lemma F_derivs_continuous :
    Continuous (fun p : ℝ × ℝ => F' p.2 p.1) ∧
    Continuous (fun p : ℝ × ℝ => FbR p.2 p.1) ∧
    Continuous (fun p : ℝ × ℝ => FyyR p.2 p.1) ∧
    Continuous (fun p : ℝ × ℝ => FybR p.2 p.1) ∧
    Continuous (fun p : ℝ × ℝ => FbbR p.2 p.1) ∧
    Continuous (fun p : ℝ × ℝ => FyyyR p.2 p.1) ∧
    Continuous (fun p : ℝ × ℝ => FyybR p.2 p.1) ∧
    Continuous (fun p : ℝ × ℝ => FybbR p.2 p.1) := by
  have hc := Real.continuous_cos; have hs := Real.continuous_sin
  have hbc := Real.abs_cos_le_one; have hbs := Real.abs_sin_le_one
  refine ⟨?_, (G_int_continuous 0 1 (by omega) hc hs hbc hbs).neg,
    (G_int_continuous 2 0 (by omega) hc hc hbc hbc).neg,
    G_int_continuous 1 1 (by omega) hs hs hbs hbs,
    (G_int_continuous 0 2 (by omega) hc hc hbc hbc).neg,
    G_int_continuous 3 0 (by omega) hs hc hbs hbc,
    G_int_continuous 2 1 (by omega) hc hs hbc hbs,
    G_int_continuous 1 2 (by omega) hs hc hbs hbc⟩
  exact (G_int_continuous 1 0 (by omega) hs hc hbs hbc).neg.congr fun p => (F'_eq_G_int p.2 p.1).symm

-- Gamma-log recurrences for 2nd-derivative bounds
lemma I_gamma_3_eq :
    (∫ t in Ioi (0 : ℝ), t ^ 3 * Real.log t * Real.exp (-t)) =
      3 * (∫ t in Ioi (0 : ℝ), t ^ 2 * Real.log t * Real.exp (-t)) + 2 := by
  have hi2 : IntegrableOn (fun t : ℝ => t ^ 2 * Real.log t * Real.exp (-t)) (Ioi 0) := by
    refine (integrableOn_tpow_abslog_exp 1).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t (ht : 0 < t); have ht0 : t ≠ 0 := ht.ne'
      exact (by fun_prop : ContinuousAt _ t).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos ht), abs_of_pos (Real.exp_pos _)]
      ring_nf; exact le_rfl
  have hi3 : IntegrableOn (fun t : ℝ => t ^ 3 * Real.log t * Real.exp (-t)) (Ioi 0) := by
    refine (integrableOn_tpow_abslog_exp 2).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t (ht : 0 < t); have ht0 : t ≠ 0 := ht.ne'
      exact (by fun_prop : ContinuousAt _ t).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (pow_pos ht 3), abs_of_pos (Real.exp_pos _)]
      ring_nf; exact le_rfl
  have hi_p2 := integrableOn_pow_exp_neg_iv 2
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun x => x ^ 3 * Real.log x * Real.exp (-x))
      (3 * (t ^ 2 * Real.log t * Real.exp (-t)) + t ^ 2 * Real.exp (-t) - t ^ 3 * Real.log t * Real.exp (-t)) t := by
    intro t (ht : 0 < t)
    have h1 := (hasDerivAt_pow 3 t).mul (Real.hasDerivAt_log ht.ne')
    have h2 : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-t) * (-1)) t := by simpa using (hasDerivAt_id t).neg.exp
    refine (h1.mul h2).congr_deriv ?_; simp only [Nat.cast_ofNat, Nat.reduceSub, Pi.mul_apply]; field_simp [ht.ne']; ring
  have h0 : ContinuousWithinAt (fun x : ℝ => x ^ 3 * Real.log x * Real.exp (-x)) (Ioi 0) 0 := by
    rw [ContinuousWithinAt, zero_pow (by norm_num : 3 ≠ 0), zero_mul, zero_mul]
    have h1 : Tendsto (fun x : ℝ => x ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds : Tendsto (fun x : ℝ => x ^ 2) (𝓝[>] 0) (𝓝 (0 ^ 2)))
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (pow_pos hx.1 3), abs_of_pos (Real.exp_pos _),
        abs_of_nonpos (Real.log_nonpos hx.1.le hx.2.le)]
    have hxl := x_mul_neg_log_le_inv_exp hx.1
    have he1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hex : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.1])
    have : x ^ 3 * (-Real.log x) * Real.exp (-x) = x ^ 2 * (x * (-Real.log x)) * Real.exp (-x) := by ring
    rw [this]
    calc x ^ 2 * (x * (-Real.log x)) * Real.exp (-x) ≤ x ^ 2 * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg x)) hex (Real.exp_pos _).le (by positivity)
      _ = x ^ 2 := by ring
  have htop : Tendsto (fun x : ℝ => x ^ 3 * Real.log x * Real.exp (-x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (pow_pos (by linarith) 3),
        abs_of_nonneg (Real.log_nonneg hx), abs_of_pos (Real.exp_pos _)]
    have hl : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < x)]
    have : x ^ 4 * Real.exp (-x) = x ^ 3 * x * Real.exp (-x) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by positivity)) (Real.exp_pos _).le
  have h12 : IntegrableOn (fun x : ℝ => 3 * (x ^ 2 * Real.log x * Real.exp (-x)) + x ^ 2 * Real.exp (-x)) (Ioi 0) :=
    (hi2.const_mul 3).add hi_p2
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto (continuousWithinAt_Ioi_iff_Ici.mp h0) hd (h12.sub hi3) htop
  rw [zero_pow (by norm_num : 3 ≠ 0), zero_mul, zero_mul, sub_zero,
      integral_sub h12 hi3, integral_add (hi2.const_mul 3) hi_p2, integral_const_mul] at hint
  have hp2 : (∫ t in Ioi (0 : ℝ), t ^ 2 * Real.exp (-t)) = 2 := by
    have h := integral_pow_exp_neg_mul 2 zero_lt_one
    simpa [Nat.factorial] using h
  linarith

lemma J_gamma_3_eq :
    (∫ t in Ioi (0 : ℝ), t ^ 3 * (Real.log t) ^ 2 * Real.exp (-t)) =
      3 * (∫ t in Ioi (0 : ℝ), t ^ 2 * (Real.log t) ^ 2 * Real.exp (-t)) +
      2 * (∫ t in Ioi (0 : ℝ), t ^ 2 * Real.log t * Real.exp (-t)) := by
  have hi2 : IntegrableOn (fun t : ℝ => t ^ 2 * Real.log t * Real.exp (-t)) (Ioi 0) := by
    refine (integrableOn_tpow_abslog_exp 1).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t (ht : 0 < t); have ht0 : t ≠ 0 := ht.ne'
      exact (by fun_prop : ContinuousAt _ t).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos ht), abs_of_pos (Real.exp_pos _)]
      ring_nf; exact le_rfl
  have hj2 : IntegrableOn (fun t : ℝ => t ^ 2 * (Real.log t) ^ 2 * Real.exp (-t)) (Ioi 0) := by
    exact (integrableOn_tpow_logsq_exp 0).congr_fun (fun t _ => by ring) measurableSet_Ioi
  have hj3 : IntegrableOn (fun t : ℝ => t ^ 3 * (Real.log t) ^ 2 * Real.exp (-t)) (Ioi 0) := by
    exact (integrableOn_tpow_logsq_exp 1).congr_fun (fun t _ => by ring) measurableSet_Ioi
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun x => x ^ 3 * (Real.log x) ^ 2 * Real.exp (-x))
      (3 * (t ^ 2 * (Real.log t) ^ 2 * Real.exp (-t)) + 2 * (t ^ 2 * Real.log t * Real.exp (-t)) -
        t ^ 3 * (Real.log t) ^ 2 * Real.exp (-t)) t := by
    intro t (ht : 0 < t)
    have h1 := (hasDerivAt_pow 3 t).mul ((Real.hasDerivAt_log ht.ne').pow 2)
    have h2 : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-t) * (-1)) t := by simpa using (hasDerivAt_id t).neg.exp
    refine (h1.mul h2).congr_deriv ?_; simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.mul_apply, Pi.pow_apply]; field_simp [ht.ne']; ring
  have h0 : ContinuousWithinAt (fun x : ℝ => x ^ 3 * (Real.log x) ^ 2 * Real.exp (-x)) (Ioi 0) 0 := by
    rw [ContinuousWithinAt, zero_pow (by norm_num : 3 ≠ 0), zero_mul, zero_mul]
    have h1 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x hx
    have hx0 : 0 ≤ x := hx.1.le
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hxl := x_mul_neg_log_le_inv_exp hx.1
    have he1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hex : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.1])
    have hnn : 0 ≤ x * (-Real.log x) := mul_nonneg hx0 (neg_nonneg.mpr (Real.log_nonpos hx0 hx.2.le))
    have hsq : (x * (-Real.log x)) ^ 2 ≤ 1 := by nlinarith
    have : x ^ 3 * (Real.log x) ^ 2 * Real.exp (-x) = x * (x * (-Real.log x)) ^ 2 * Real.exp (-x) := by ring
    rw [this]
    calc x * (x * (-Real.log x)) ^ 2 * Real.exp (-x) ≤ x * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsq hx0) hex (Real.exp_pos _).le (by linarith)
      _ = x := by ring
  have htop : Tendsto (fun x : ℝ => x ^ 3 * (Real.log x) ^ 2 * Real.exp (-x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 5)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 ≤ x := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hl : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < x)]
    have hsq : (Real.log x) ^ 2 ≤ x ^ 2 := by nlinarith [Real.log_nonneg hx]
    have : x ^ 5 * Real.exp (-x) = x ^ 3 * x ^ 2 * Real.exp (-x) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) (Real.exp_pos _).le
  have h12 : IntegrableOn (fun x : ℝ => 3 * (x ^ 2 * (Real.log x) ^ 2 * Real.exp (-x)) + 2 * (x ^ 2 * Real.log x * Real.exp (-x))) (Ioi 0) :=
    (hj2.const_mul 3).add (hi2.const_mul 2)
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto (continuousWithinAt_Ioi_iff_Ici.mp h0) hd (h12.sub hj3) htop
  rw [zero_pow (by norm_num : 3 ≠ 0), zero_mul, zero_mul, sub_zero,
      integral_sub h12 hj3, integral_add (hj2.const_mul 3) (hi2.const_mul 2),
      integral_const_mul, integral_const_mul] at hint
  linarith

-- Global 2nd-derivative bounds for F, I00R, and Phi!
lemma F_second_deriv_bounds (β y : ℝ) :
    |FyyR β y| ≤ 2 ∧ |FyyyR β y| ≤ 6 ∧ |FybR β y| ≤ 14 / 10 ∧
    |FbbR β y| ≤ 12 / 10 ∧ |FyybR β y| ≤ 5 ∧ |FybbR β y| ≤ 5 := by
  have hc := Real.continuous_cos; have hs := Real.continuous_sin
  have hbc := Real.abs_cos_le_one; have hbs := Real.abs_sin_le_one
  have hI2 := I_gamma_2_bounds
  have hJ3 := J_gamma_3_le
  have hpi := Real.pi_gt_d20
  have h2pi : 2 / Real.pi ≤ 63662 / 100000 := by
    rw [div_le_div_iff₀ Real.pi_pos (by norm_num)]; linarith
  have h4pi2 : 4 / Real.pi ^ 2 ≤ 4053 / 10000 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos Real.pi_pos) (by norm_num)]; nlinarith
  -- Helper: ∫_0^∞ t^n |log t| e^{-t} = ∫_0^∞ t^n log t e^{-t} + 2 ∫_0^1 t^n (-log t) e^{-t}
  have habs_log_int : ∀ n : ℕ, 2 ≤ n →
      (∫ t in Ioi (0 : ℝ), t ^ n * |Real.log t| * Real.exp (-t)) ≤
        (∫ t in Ioi (0 : ℝ), t ^ n * Real.log t * Real.exp (-t)) + 2 / ((n : ℝ) + 1) ^ 2 := by
    intro n hn
    have hsplit : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
    have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
    have hi_abs : IntegrableOn (fun t : ℝ => t ^ n * |Real.log t| * Real.exp (-t)) (Ioi 0) :=
      (integrableOn_tpow_abslog_exp (n - 1)).congr_fun (fun t _ => by
        have : t ^ n = t ^ (n - 1) * t := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [this]; ring) measurableSet_Ioi
    have hi_raw : IntegrableOn (fun t : ℝ => t ^ n * Real.log t * Real.exp (-t)) (Ioi 0) := by
      refine hi_abs.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        intro t (ht : 0 < t); have ht0 : t ≠ 0 := ht.ne'
        exact (by fun_prop : ContinuousAt _ t).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (pow_pos ht n), abs_of_pos (Real.exp_pos _)]
    rw [← hsplit, setIntegral_union hdisj measurableSet_Ioi (hi_abs.mono_set Ioc_subset_Ioi_self) (hi_abs.mono_set (Ioi_subset_Ioi zero_le_one)),
        setIntegral_union hdisj measurableSet_Ioi (hi_raw.mono_set Ioc_subset_Ioi_self) (hi_raw.mono_set (Ioi_subset_Ioi zero_le_one))]
    have heq_gt : (∫ t in Ioi (1 : ℝ), t ^ n * |Real.log t| * Real.exp (-t)) =
        ∫ t in Ioi (1 : ℝ), t ^ n * Real.log t * Real.exp (-t) :=
      setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) => by rw [abs_of_nonneg (Real.log_nonneg ht.le)]
    have heq_lt : (∫ t in Ioc (0 : ℝ) 1, t ^ n * |Real.log t| * Real.exp (-t)) =
        -(∫ t in Ioc (0 : ℝ) 1, t ^ n * Real.log t * Real.exp (-t)) := by
      rw [← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht => by
        rw [abs_of_nonpos (Real.log_nonpos ht.1.le ht.2)]; ring
    have hbd_01 : -(∫ t in Ioc (0 : ℝ) 1, t ^ n * Real.log t * Real.exp (-t)) ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
      have h01 := integral_pow_mul_log_Ioc0 hn zero_lt_one
      simp only [one_pow, Real.log_one, zero_sub, one_div] at h01
      have hneg_le : (∫ t in Ioc (0 : ℝ) 1, t ^ n * (-Real.log t) * Real.exp (-t)) ≤
          ∫ t in Ioc (0 : ℝ) 1, t ^ n * (-Real.log t) := by
        have hi_r : IntegrableOn (fun t : ℝ => t ^ n * (-Real.log t)) (Ioc 0 1) := by
          have hdom : IntegrableOn (fun t : ℝ => t ^ (n - 1)) (Ioc 0 1) :=
            (by fun_prop : Continuous fun t : ℝ => t ^ (n - 1)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
          refine hdom.mono' ?_ ?_
          · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
            intro t ht; have ht0 : t ≠ 0 := ht.1.ne'
            exact (by fun_prop : ContinuousAt _ t).continuousWithinAt
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg ht.1.le n) (neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2)))]
            have h1 := x_mul_neg_log_le_inv_exp ht.1
            have he1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
            have hpow : t ^ n = t ^ (n - 1) * t := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
            rw [hpow, mul_assoc]; exact mul_le_of_le_one_right (pow_nonneg ht.1.le _) (by linarith)
        refine setIntegral_mono_on ?_ hi_r measurableSet_Ioc fun t ht => ?_
        · exact (hi_raw.mono_set Ioc_subset_Ioi_self).neg.congr_fun (fun t _ => by simp only [Pi.neg_apply]; ring) measurableSet_Ioc
        · exact mul_le_of_le_one_right (mul_nonneg (pow_nonneg ht.1.le n) (neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2)))
            (Real.exp_le_one_iff.mpr (by linarith [ht.1]))
      have h1 : (∫ t in Ioc (0 : ℝ) 1, t ^ n * (-Real.log t) * Real.exp (-t)) =
          -(∫ t in Ioc (0 : ℝ) 1, t ^ n * Real.log t * Real.exp (-t)) := by
        rw [← integral_neg]; congr 1; ext t; ring
      have h2 : (∫ t in Ioc (0 : ℝ) 1, t ^ n * (-Real.log t)) = -(∫ t in Ioc (0 : ℝ) 1, t ^ n * Real.log t) := by
        rw [← integral_neg]; congr 1; ext t; ring
      rw [h1, h2, h01] at hneg_le
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      exact hneg_le.trans_eq (by field_simp [hn1])
    rw [heq_gt, heq_lt]
    linarith [show 2 / ((n : ℝ) + 1) ^ 2 = 2 * (1 / ((n : ℝ) + 1) ^ 2) by ring]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold FyyR; rw [abs_neg]
    calc |G_int 2 0 Real.cos Real.cos β y|
        ≤ ∫ t in Ioi (0 : ℝ), t ^ 2 * Real.exp (-t) * |thetaF t| ^ 0 := abs_G_int_le 2 0 (by omega) hc hc hbc hbc β y
      _ = ∫ t in Ioi (0 : ℝ), t ^ 2 * Real.exp (-t) := by congr 1; ext t; simp
      _ = 2 := by simpa [Nat.factorial] using integral_pow_exp_neg_mul 2 zero_lt_one
  · unfold FyyyR
    calc |G_int 3 0 Real.sin Real.cos β y|
        ≤ ∫ t in Ioi (0 : ℝ), t ^ 3 * Real.exp (-t) * |thetaF t| ^ 0 := abs_G_int_le 3 0 (by omega) hs hc hbs hbc β y
      _ = ∫ t in Ioi (0 : ℝ), t ^ 3 * Real.exp (-t) := by congr 1; ext t; simp
      _ = 6 := by simpa [Nat.factorial] using integral_pow_exp_neg_mul 3 zero_lt_one
  · unfold FybR
    have h1 := abs_G_int_le 1 1 (by omega) hs hs hbs hbs β y
    have heq : (∫ t in Ioi (0 : ℝ), t ^ 1 * Real.exp (-t) * |thetaF t| ^ 1) =
        (2 / Real.pi) * ∫ t in Ioi (0 : ℝ), t ^ 2 * |Real.log t| * Real.exp (-t) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
      unfold thetaF; rw [pow_one, pow_one, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi), abs_of_pos ht]; ring
    have h2 := habs_log_int 2 le_rfl
    have hnn : 0 ≤ ∫ t in Ioi (0 : ℝ), t ^ 2 * |Real.log t| * Real.exp (-t) :=
      setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) => by positivity
    rw [heq] at h1
    have h3 : (∫ t in Ioi (0 : ℝ), t ^ 2 * |Real.log t| * Real.exp (-t)) ≤ 19 / 10 + 2 / 9 := by
      norm_num at h2; linarith [hI2.2]
    calc |G_int 1 1 Real.sin Real.sin β y| ≤ (2 / Real.pi) * (19 / 10 + 2 / 9) :=
          h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
      _ ≤ (63662 / 100000) * (19 / 10 + 2 / 9) := mul_le_mul_of_nonneg_right h2pi (by norm_num)
      _ ≤ 14 / 10 := by norm_num
  · unfold FbbR; rw [abs_neg]
    have h1 := abs_G_int_le 0 2 (by omega) hc hc hbc hbc β y
    have heq : (∫ t in Ioi (0 : ℝ), t ^ 0 * Real.exp (-t) * |thetaF t| ^ 2) =
        (4 / Real.pi ^ 2) * ∫ t in Ioi (0 : ℝ), t ^ 2 * (Real.log t) ^ 2 * Real.exp (-t) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      unfold thetaF; rw [pow_zero, one_mul, sq_abs]; ring
    rw [heq] at h1
    have hJ2 : (∫ t in Ioi (0 : ℝ), t ^ 2 * (Real.log t) ^ 2 * Real.exp (-t)) ≤ 43 / 15 := by
      linarith [J_gamma_3_eq, hJ3, hI2.1]
    calc |G_int 0 2 Real.cos Real.cos β y| ≤ (4 / Real.pi ^ 2) * (43 / 15) :=
          h1.trans (mul_le_mul_of_nonneg_left hJ2 (by positivity))
      _ ≤ (4053 / 10000) * (43 / 15) := mul_le_mul_of_nonneg_right h4pi2 (by norm_num)
      _ ≤ 12 / 10 := by norm_num
  · unfold FyybR
    have h1 := abs_G_int_le 2 1 (by omega) hc hs hbc hbs β y
    have heq : (∫ t in Ioi (0 : ℝ), t ^ 2 * Real.exp (-t) * |thetaF t| ^ 1) =
        (2 / Real.pi) * ∫ t in Ioi (0 : ℝ), t ^ 3 * |Real.log t| * Real.exp (-t) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
      unfold thetaF; rw [pow_one, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi), abs_of_pos ht]; ring
    have h2 := habs_log_int 3 (by omega)
    rw [heq] at h1
    have h3 : (∫ t in Ioi (0 : ℝ), t ^ 3 * |Real.log t| * Real.exp (-t)) ≤ 77 / 10 + 1 / 8 := by
      norm_num at h2; linarith [I_gamma_3_eq, hI2.2]
    calc |G_int 2 1 Real.cos Real.sin β y| ≤ (2 / Real.pi) * (77 / 10 + 1 / 8) :=
          h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
      _ ≤ (63662 / 100000) * (77 / 10 + 1 / 8) := mul_le_mul_of_nonneg_right h2pi (by norm_num)
      _ ≤ 5 := by norm_num
  · unfold FybbR
    have h1 := abs_G_int_le 1 2 (by omega) hs hc hbs hbc β y
    have heq : (∫ t in Ioi (0 : ℝ), t ^ 1 * Real.exp (-t) * |thetaF t| ^ 2) =
        (4 / Real.pi ^ 2) * ∫ t in Ioi (0 : ℝ), t ^ 3 * (Real.log t) ^ 2 * Real.exp (-t) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      unfold thetaF; rw [pow_one, sq_abs]; ring
    rw [heq] at h1
    calc |G_int 1 2 Real.sin Real.cos β y| ≤ (4 / Real.pi ^ 2) * (61 / 5) :=
          h1.trans (mul_le_mul_of_nonneg_left hJ3 (by positivity))
      _ ≤ (4053 / 10000) * (61 / 5) := mul_le_mul_of_nonneg_right h4pi2 (by norm_num)
      _ ≤ 5 := by norm_num

-- 2D Taylor remainder helper for F, I00R, and Phi on any box [ya, yb] × [ba, bb]
lemma taylor2D_F_I00_Phi {ya yb ba bb yc bc y β : ℝ}
    (hya : 0 ≤ ya) (hyc : yc ∈ Icc ya yb) (hbc : bc ∈ Icc ba bb)
    (hy : y ∈ Icc ya yb) (hβ : β ∈ Icc ba bb) (hba : 0 ≤ ba) :
    let dy := y - yc; let db := β - bc
    |F β y - (F bc yc + dy * F' bc yc + db * FbR bc yc)| ≤
      dy ^ 2 + (14 / 10) * |dy| * |db| + (6 / 10) * db ^ 2 ∧
    |I00R β y - (I00R bc yc + dy * I10R bc yc + db * I01R bc yc)| ≤
      2 * dy ^ 2 + (14 / 10) * |dy| * |db| + (6 / 10) * db ^ 2 ∧
    |Phi β y - (Phi bc yc + dy * (3 * F' bc yc + yc * FyyR bc yc) + db * (2 * FbR bc yc + yc * FybR bc yc))| ≤
      (1 / 2) * (8 + 6 * yb) * dy ^ 2 + (42 / 10 + 5 * yb) * |dy| * |db| + (1 / 2) * (24 / 10 + 5 * yb) * db ^ 2 := by
  dsimp only
  have hcont := F_derivs_continuous
  refine ⟨?_, ?_, ?_⟩
  · have h := taylor2D_bound (f := fun u v => F v u) (fy := fun u v => F' v u) (fb := fun u v => FbR v u)
      (fyy := fun u v => FyyR v u) (fyb := fun u v => FybR v u) (fbb := fun u v => FbbR v u)
      (Myy := 2) (Myb := 14 / 10) (Mbb := 12 / 10) hyc hbc
      (fun u _ v _ => (F_all_derivs v u).1) hcont.1.continuousOn hcont.2.1.continuousOn
      (fun u _ v _ => ⟨(F_all_derivs v u).2.1.1, (F_all_derivs v u).2.1.2, (F_all_derivs v u).2.2.1.1, (F_all_derivs v u).2.2.1.2⟩)
      ⟨hcont.2.2.1.continuousOn, hcont.2.2.2.1.continuousOn, hcont.2.2.2.2.1.continuousOn⟩
      (fun u _ v _ => ⟨(F_second_deriv_bounds v u).1, (F_second_deriv_bounds v u).2.2.1, (F_second_deriv_bounds v u).2.2.2.1⟩)
      hy hβ
    linarith
  · have hF0_d1 : ∀ u : ℝ, HasDerivAt (fun x : ℝ => (1 + x ^ 2)⁻¹) (-2 * u / (1 + u ^ 2) ^ 2) u := fun u => by
      have hd : (1 : ℝ) + u ^ 2 ≠ 0 := by positivity
      have h := ((hasDerivAt_pow 2 u).const_add 1).inv hd
      exact h.congr_deriv (by field_simp [hd]; ring)
    have hF0_d2 : ∀ u : ℝ, HasDerivAt (fun x : ℝ => -2 * x / (1 + x ^ 2) ^ 2) ((6 * u ^ 2 - 2) / (1 + u ^ 2) ^ 3) u := fun u => by
      have hd : (1 : ℝ) + u ^ 2 ≠ 0 := by positivity
      have hd2 : (1 + u ^ 2) ^ 2 ≠ 0 := by positivity
      have h1 : HasDerivAt (fun x : ℝ => -2 * x) (-2) u := by simpa using (hasDerivAt_id u).const_mul (-2)
      have h2 := ((hasDerivAt_pow 2 u).const_add 1).pow 2
      exact (h1.div h2 (by simpa [Pi.pow_apply] using hd2)).congr_deriv (by simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [hd]; ring)
    have hF0_bd : ∀ u : ℝ, |(6 * u ^ 2 - 2) / (1 + u ^ 2) ^ 3| ≤ 2 := fun u => by
      have hd : 0 < (1 + u ^ 2) ^ 3 := by positivity
      rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_le]
      constructor <;> nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]
    have hc_d1 : Continuous fun p : ℝ × ℝ => -2 * p.1 / (1 + p.1 ^ 2) ^ 2 :=
      (continuous_const.mul continuous_fst).div ((continuous_const.add (continuous_fst.pow 2)).pow 2) (fun p => by positivity)
    have hc_d2 : Continuous fun p : ℝ × ℝ => (6 * p.1 ^ 2 - 2) / (1 + p.1 ^ 2) ^ 3 :=
      ((continuous_const.mul (continuous_fst.pow 2)).sub continuous_const).div
        ((continuous_const.add (continuous_fst.pow 2)).pow 3) (fun p => by positivity)
    have h := taylor2D_bound (f := fun u v => (1 + u ^ 2)⁻¹ - F v u)
      (fy := fun u v => -2 * u / (1 + u ^ 2) ^ 2 - F' v u)
      (fb := fun u v => -FbR v u)
      (fyy := fun u v => (6 * u ^ 2 - 2) / (1 + u ^ 2) ^ 3 - FyyR v u)
      (fyb := fun u v => -FybR v u)
      (fbb := fun u v => -FbbR v u)
      (Myy := 4) (Myb := 14 / 10) (Mbb := 12 / 10) hyc hbc
      (fun u _ v _ => ⟨(hF0_d1 u).sub (F_all_derivs v u).1.1, ((hasDerivAt_const v _).sub (F_all_derivs v u).1.2).congr_deriv (by ring)⟩)
      (hc_d1.sub hcont.1).continuousOn
      hcont.2.1.neg.continuousOn
      (fun u _ v _ => ⟨(hF0_d2 u).sub (F_all_derivs v u).2.1.1,
        ((hasDerivAt_const v _).sub (F_all_derivs v u).2.1.2).congr_deriv (by ring),
        (F_all_derivs v u).2.2.1.1.neg, (F_all_derivs v u).2.2.1.2.neg⟩)
      ⟨(hc_d2.sub hcont.2.2.1).continuousOn,
       hcont.2.2.2.1.neg.continuousOn, hcont.2.2.2.2.1.neg.continuousOn⟩
      (fun u _ v _ => ⟨by have := abs_sub ((6 * u ^ 2 - 2) / (1 + u ^ 2) ^ 3) (FyyR v u); linarith [hF0_bd u, (F_second_deriv_bounds v u).1],
        by rw [abs_neg]; exact (F_second_deriv_bounds v u).2.2.1,
        by rw [abs_neg]; exact (F_second_deriv_bounds v u).2.2.2.1⟩)
      hy hβ
    have hi_cur := F_I_identities (y := y) (hba.trans hβ.1)
    have hi_c := F_I_identities (y := yc) (hba.trans hbc.1)
    have heq1 : (1 + y ^ 2)⁻¹ - F β y = I00R β y := by linarith [hi_cur.1]
    have heq2 : (1 + yc ^ 2)⁻¹ - F bc yc = I00R bc yc := by linarith [hi_c.1]
    have heq3 : -2 * yc / (1 + yc ^ 2) ^ 2 - F' bc yc = I10R bc yc := by linarith [hi_c.2.1]
    have heq4 : -FbR bc yc = I01R bc yc := by linarith [hi_c.2.2.2.1]
    rw [heq1, heq2, heq3, heq4] at h; linarith
  · have h := taylor2D_bound (f := fun u v => Phi v u)
      (fy := fun u v => 3 * F' v u + u * FyyR v u)
      (fb := fun u v => 2 * FbR v u + u * FybR v u)
      (fyy := fun u v => 4 * FyyR v u + u * FyyyR v u)
      (fyb := fun u v => 3 * FybR v u + u * FyybR v u)
      (fbb := fun u v => 2 * FbbR v u + u * FybbR v u)
      (Myy := 8 + 6 * yb) (Myb := 42 / 10 + 5 * yb) (Mbb := 24 / 10 + 5 * yb) hyc hbc
      (fun u _ v _ => ⟨by
          unfold Phi
          exact (((F_all_derivs v u).1.1.const_mul 2).add ((hasDerivAt_id u).mul (F_all_derivs v u).2.1.1)).congr_deriv (by simp only [id_eq]; ring),
        by unfold Phi; exact ((F_all_derivs v u).1.2.const_mul 2).add ((F_all_derivs v u).2.1.2.const_mul u)⟩)
      ((hcont.1.const_mul 3).add (continuous_fst.mul hcont.2.2.1)).continuousOn
      ((hcont.2.1.const_mul 2).add (continuous_fst.mul hcont.2.2.2.1)).continuousOn
      (fun u _ v _ => ⟨((F_all_derivs v u).2.1.1.const_mul 3).add ((hasDerivAt_id u).mul (F_all_derivs v u).2.2.2.1.1) |>.congr_deriv (by simp only [id_eq]; ring),
        ((F_all_derivs v u).2.1.2.const_mul 3).add ((F_all_derivs v u).2.2.2.1.2.const_mul u),
        ((F_all_derivs v u).2.2.1.1.const_mul 2).add ((hasDerivAt_id u).mul (F_all_derivs v u).2.2.2.2.1.1) |>.congr_deriv (by simp only [id_eq]; ring),
        ((F_all_derivs v u).2.2.1.2.const_mul 2).add ((F_all_derivs v u).2.2.2.2.1.2.const_mul u)⟩)
      ⟨((hcont.2.2.1.const_mul 4).add (continuous_fst.mul hcont.2.2.2.2.2.1)).continuousOn,
       ((hcont.2.2.2.1.const_mul 3).add (continuous_fst.mul hcont.2.2.2.2.2.2.1)).continuousOn,
       ((hcont.2.2.2.2.1.const_mul 2).add (continuous_fst.mul hcont.2.2.2.2.2.2.2)).continuousOn⟩
      (fun u hu v _ => by
        have hu0 : 0 ≤ u := hya.trans hu.1
        have hbd := F_second_deriv_bounds v u
        refine ⟨?_, ?_, ?_⟩
        · calc |4 * FyyR v u + u * FyyyR v u| ≤ |4 * FyyR v u| + |u * FyyyR v u| := abs_add_le _ _
            _ = 4 * |FyyR v u| + u * |FyyyR v u| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_nonneg hu0]
            _ ≤ 4 * 2 + yb * 6 := by nlinarith [hu.2, hbd.1, hbd.2.1]
            _ = 8 + 6 * yb := by ring
        · calc |3 * FybR v u + u * FyybR v u| ≤ |3 * FybR v u| + |u * FyybR v u| := abs_add_le _ _
            _ = 3 * |FybR v u| + u * |FyybR v u| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_nonneg hu0]
            _ ≤ 3 * (14 / 10) + yb * 5 := by nlinarith [hu.2, hbd.2.2.1, hbd.2.2.2.2.1]
            _ = 42 / 10 + 5 * yb := by ring
        · calc |2 * FbbR v u + u * FybbR v u| ≤ |2 * FbbR v u| + |u * FybbR v u| := abs_add_le _ _
            _ = 2 * |FbbR v u| + u * |FybbR v u| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_nonneg hu0]
            _ ≤ 2 * (12 / 10) + yb * 5 := by nlinarith [hu.2, hbd.2.2.2.1, hbd.2.2.2.2.2]
            _ = 24 / 10 + 5 * yb := by ring)
      hy hβ
    exact h

/-! #### Soundness of `evalBoxFull` and `evalBoxPhiOnly` -/

lemma sq_le_sq_of_abs_le {a b : ℝ} (h : |a| ≤ b) : a ^ 2 ≤ b ^ 2 := by
  rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg a) h 2

lemma pad_err_mem {A : Iv} {x c e : ℝ} {r : ℤ}
    (hc : A.mem c) (hdiff : |x - c| ≤ e) (he : e ≤ (r : ℝ) / SR) :
    (Iv.pad A r).mem x := by
  dsimp only [Iv.mem, Iv.pad]
  rw [abs_le] at hdiff
  push_cast; rw [sub_div, add_div]
  exact ⟨by linarith [hc.1, hdiff.1], by linarith [hc.2, hdiff.2]⟩

lemma cdivN_ge_div (a : ℤ) {d : ℕ} (hd : 0 < d) : (a : ℝ) / (d : ℝ) ≤ (cdivN a d : ℝ) := by
  rw [cdivN_eq a hd]
  simpa using div_le_cdiv (a := a) (Int.natCast_pos.mpr hd)

lemma box_center_radius {A : Iv} {x : ℝ} (hx : A.mem x) :
    let c := fdivN (A.lo + A.hi) 2
    let h := max (A.hi - c) (c - A.lo)
    (c : ℝ) / SR ∈ Icc ((A.lo : ℝ) / SR) ((A.hi : ℝ) / SR) ∧
    (⟨A.lo - c, A.hi - c⟩ : Iv).mem (x - (c : ℝ) / SR) ∧
    |x - (c : ℝ) / SR| ≤ (h : ℝ) / SR ∧ 0 ≤ h := by
  have hle : A.lo ≤ A.hi := Int.cast_le.mp ((div_le_div_iff_of_pos_right SR_pos).mp (hx.1.trans hx.2))
  set c := fdivN (A.lo + A.hi) 2
  have hc_eq : c = fdiv (A.lo + A.hi) 2 := fdivN_eq (A.lo + A.hi) (by norm_num)
  have hc_bounds : A.lo ≤ c ∧ c ≤ A.hi := by
    rw [hc_eq]; dsimp only [fdiv]; omega
  refine ⟨⟨div_le_div_of_nonneg_right (Int.cast_le.mpr hc_bounds.1) SR_pos.le,
           div_le_div_of_nonneg_right (Int.cast_le.mpr hc_bounds.2) SR_pos.le⟩,
          ⟨by push_cast; rw [sub_div]; linarith [hx.1], by push_cast; rw [sub_div]; linarith [hx.2]⟩,
          ?_, by omega⟩
  rw [abs_le]
  have h1 : ((c - A.lo : ℤ) : ℝ) ≤ ((max (A.hi - c) (c - A.lo) : ℤ) : ℝ) := Int.cast_le.mpr (le_max_right _ _)
  have h2 : ((A.hi - c : ℤ) : ℝ) ≤ ((max (A.hi - c) (c - A.lo) : ℤ) : ℝ) := Int.cast_le.mpr (le_max_left _ _)
  rw [Int.cast_sub] at h1 h2
  constructor
  · have : -(((max (A.hi - c) (c - A.lo) : ℤ) : ℝ) / SR) ≤ ((A.lo : ℝ) - (c : ℝ)) / SR := by
      rw [← neg_div, div_le_div_iff_of_pos_right SR_pos]; linarith
    rw [sub_div] at this; linarith [hx.1]
  · have : ((A.hi : ℝ) - (c : ℝ)) / SR ≤ ((max (A.hi - c) (c - A.lo) : ℤ) : ℝ) / SR :=
      div_le_div_of_nonneg_right h2 SR_pos.le
    rw [sub_div] at this; linarith [hx.2]

lemma evalBoxFull_mem {yIv bIv : Iv} {FBox hBox PBox : Iv}
    (heval : evalBoxFull yIv bIv = some (FBox, hBox, PBox))
    (hy_lo : 0 ≤ yIv.lo) (hb_lo : 0 ≤ bIv.lo) (hb_hi : bIv.hi ≤ S)
    {y β : ℝ} (hy : yIv.mem y) (hβ : bIv.mem β) :
    FBox.mem (F β y) ∧ hBox.mem (hfun β y) ∧ PBox.mem (Phi β y) := by
  dsimp only [evalBoxFull] at heval
  set yc := fdivN (yIv.lo + yIv.hi) 2
  set bc := fdivN (bIv.lo + bIv.hi) 2
  cases hyf : yFullTable.find? yc with
  | none => rw [hyf] at heval; simp at heval
  | some ye =>
    cases hbf : bTable.find? bc with
    | none => rw [hyf, hbf] at heval; simp at heval
    | some be =>
      rw [hyf, hbf] at heval
      simp only [Option.some.injEq, Prod.mk.injEq] at heval
      obtain ⟨rfl, rfl, rfl⟩ := heval
      have hye : ye = computeYFull yc := yFullTable_find?_eq hyf
      have hbe : be = computeBEntry bc := bTable_find?_eq hbf
      subst hye hbe
      have hyc_box := box_center_radius hy
      have hbc_box := box_center_radius hβ
      set ycR : ℝ := (yc : ℝ) / SR; set bcR : ℝ := (bc : ℝ) / SR
      have hyc_nn : 0 ≤ yc := by
        have := hyc_box.1.1; have h := Int.cast_le.mp ((div_le_div_iff_of_pos_right SR_pos).mp this); omega
      have hbc_nn : 0 ≤ bc := by
        have := hbc_box.1.1; have h := Int.cast_le.mp ((div_le_div_iff_of_pos_right SR_pos).mp this); omega
      have hbc_le : bc ≤ S := by
        have := hbc_box.1.2; have h := Int.cast_le.mp ((div_le_div_iff_of_pos_right SR_pos).mp this); omega
      have hbcR_0 : 0 ≤ bcR := div_nonneg (int_cast_nn hbc_nn) SR_pos.le
      have hbcR_1 : bcR ≤ 1 := by dsimp only [bcR]; rw [div_le_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast hbc_le
      have hyR_0 : 0 ≤ (yIv.lo : ℝ) / SR := div_nonneg (int_cast_nn hy_lo) SR_pos.le
      have hbR_0 : 0 ≤ (bIv.lo : ℝ) / SR := div_nonneg (int_cast_nn hb_lo) SR_pos.le
      -- Filon center enclosures
      have hYF := computeYFull_mem hyc_nn
      have hBE := computeBEntry_mem hbc_nn
      have herr := filon_total_err (y := ycR) hbcR_0 hbcR_1
      have hb2_mem : (Iv.sq (Iv.pt bc)).mem (bcR ^ 2) := Iv.mem_sq (Iv.mem_pt bc)
      have hpad_b2 : ∀ (E : ℤ), 0 ≤ E → bcR ^ 2 * ((E : ℝ) / SR) ≤ ((cdivN ((Iv.sq (Iv.pt bc)).hi * E) 100000000 : ℤ) : ℝ) / SR := by
        intro E hE
        have h1 : bcR ^ 2 * ((E : ℝ) / SR) ≤ (((Iv.sq (Iv.pt bc)).hi : ℝ) / SR) * ((E : ℝ) / SR) :=
          mul_le_mul_of_nonneg_right hb2_mem.2 (div_nonneg (int_cast_nn hE) SR_pos.le)
        have h2 : (((Iv.sq (Iv.pt bc)).hi : ℝ) / SR) * ((E : ℝ) / SR) =
            ((((Iv.sq (Iv.pt bc)).hi * E : ℤ) : ℝ) / (100000000 : ℝ)) / SR := by push_cast; ring
        exact h1.trans (h2.le.trans (div_le_div_of_nonneg_right (cdivN_ge_div _ (by norm_num)) SR_pos.le))
      have hpad_b1 : ∀ (E : ℤ), 0 ≤ E → bcR * ((E : ℝ) / SR) ≤ ((cdivN (bc * E) 100000000 : ℤ) : ℝ) / SR := by
        intro E hE
        have h2 : bcR * ((E : ℝ) / SR) = (((bc * E : ℤ) : ℝ) / (100000000 : ℝ)) / SR := by
          dsimp only [bcR]; push_cast; ring
        exact h2.le.trans (div_le_div_of_nonneg_right (cdivN_ge_div _ (by norm_num)) SR_pos.le)
      have hI00 : (Iv.pad (dotRaw (computeYFull yc).w0 (computeBEntry bc).g0) (cdivN ((Iv.sq (Iv.pt bc)).hi * E0_0) 100000000)).mem (I00R bcR ycR) :=
        pad_err_mem (dotRaw_mem hYF.1 hBE.1) herr.1 (hpad_b2 E0_0 (by norm_num [E0_0]))
      have hI10 : (Iv.pad (dotRaw (computeYFull yc).w1 (computeBEntry bc).g0) (cdivN ((Iv.sq (Iv.pt bc)).hi * E0_1) 100000000)).mem (I10R bcR ycR) :=
        pad_err_mem (dotRaw_mem hYF.2.1 hBE.1) herr.2.1 (hpad_b2 E0_1 (by norm_num [E0_1]))
      have hI20 : (Iv.pad (dotRaw (computeYFull yc).w2 (computeBEntry bc).g0) (cdivN ((Iv.sq (Iv.pt bc)).hi * E0_2) 100000000)).mem (I20R bcR ycR) :=
        pad_err_mem (dotRaw_mem hYF.2.2 hBE.1) herr.2.2.1 (hpad_b2 E0_2 (by norm_num [E0_2]))
      have hI01 : (Iv.pad (dotRaw (computeYFull yc).w0 (computeBEntry bc).g1) (cdivN (bc * E1_0) 100000000)).mem (I01R bcR ycR) :=
        pad_err_mem (dotRaw_mem hYF.1 hBE.2) herr.2.2.2.1 (hpad_b1 E1_0 (by norm_num [E1_0]))
      have hI11 : (Iv.pad (dotRaw (computeYFull yc).w1 (computeBEntry bc).g1) (cdivN (bc * E1_1) 100000000)).mem (I11R bcR ycR) :=
        pad_err_mem (dotRaw_mem hYF.2.1 hBE.2) herr.2.2.2.2 (hpad_b1 E1_1 (by norm_num [E1_1]))
      -- Exact center values of F, Fy, Fb, Phi, Phiy, Phib
      have h1y2_pos : 0 < (Iv.add Iv.one (Iv.sq (Iv.pt yc))).lo := one_add_sq_lo_pos _
      have hinvd : (Iv.invPos (Iv.add Iv.one (Iv.sq (Iv.pt yc)))).mem ((1 + ycR ^ 2)⁻¹) :=
        Iv.mem_invPos (Iv.mem_add Iv.mem_one (Iv.mem_sq (Iv.mem_pt yc))) h1y2_pos
      have hinvd2 : (Iv.sq (Iv.invPos (Iv.add Iv.one (Iv.sq (Iv.pt yc))))).mem (((1 + ycR ^ 2) ^ 2)⁻¹) := by
        simpa [inv_pow] using Iv.mem_sq hinvd
      have hinvd3 : (Iv.mul (Iv.sq (Iv.invPos (Iv.add Iv.one (Iv.sq (Iv.pt yc))))) (Iv.invPos (Iv.add Iv.one (Iv.sq (Iv.pt yc))))).mem
          (((1 + ycR ^ 2) ^ 3)⁻¹) := by
        have h := Iv.mem_mul hinvd2 hinvd
        rwa [show ((1 + ycR ^ 2) ^ 2)⁻¹ * (1 + ycR ^ 2)⁻¹ = ((1 + ycR ^ 2) ^ 3)⁻¹ by rw [← mul_inv, ← pow_succ]] at h
      have hid := F_I_identities (y := ycR) hbcR_0
      have hFc := Iv.mem_sub hinvd hI00
      rw [← hid.1] at hFc
      have hFyc := Iv.mem_sub (by
        have h := Iv.mem_neg (scaleInt_mem (n := 2) (by norm_num) (scalePos_mem hyc_nn hinvd2))
        have heq : -(((2 : ℤ) : ℝ) * (((yc : ℝ) / SR) * ((1 + ycR ^ 2) ^ 2)⁻¹)) = -2 * ycR / (1 + ycR ^ 2) ^ 2 := by
          dsimp only [ycR]; push_cast; ring
        rwa [heq] at h) hI10
      rw [← hid.2.1] at hFyc
      have hFbc := Iv.mem_neg hI01
      rw [← hid.2.2.2.1] at hFbc
      have hPhic := Iv.mem_sub (by
        have h1 := scaleInt_mem (n := 2) (by norm_num) hinvd2
        have heq : (((2 : ℤ) : ℝ) * ((1 + ycR ^ 2) ^ 2)⁻¹) = 2 / (1 + ycR ^ 2) ^ 2 := by push_cast; ring
        rwa [heq] at h1) (Iv.mem_add (scaleInt_mem (n := 2) (by norm_num) hI00) (scalePos_mem hyc_nn hI10))
      rw [show (((2 : ℤ) : ℝ) * I00R bcR ycR + (yc : ℝ) / SR * I10R bcR ycR) = 2 * I00R bcR ycR + ycR * I10R bcR ycR by
        dsimp only [ycR]; push_cast; ring, ← hid.2.2.2.2.2.1] at hPhic
      have hPhiyc := Iv.mem_sub (by
        have h1 := Iv.mem_neg (scaleInt_mem (n := 8) (by norm_num) (scalePos_mem hyc_nn hinvd3))
        have heq : -(((8 : ℤ) : ℝ) * (((yc : ℝ) / SR) * ((1 + ycR ^ 2) ^ 3)⁻¹)) = -8 * ycR / (1 + ycR ^ 2) ^ 3 := by
          dsimp only [ycR]; push_cast; ring
        rwa [heq] at h1) (Iv.mem_add (scaleInt_mem (n := 3) (by norm_num) hI10) (scalePos_mem hyc_nn hI20))
      rw [show (((3 : ℤ) : ℝ) * I10R bcR ycR + (yc : ℝ) / SR * I20R bcR ycR) = 3 * I10R bcR ycR + ycR * I20R bcR ycR by
        dsimp only [ycR]; push_cast; ring, ← hid.2.2.2.2.2.2.1] at hPhiyc
      have hPhibc := Iv.mem_neg (Iv.mem_add (scaleInt_mem (n := 2) (by norm_num) hI01) (scalePos_mem hyc_nn hI11))
      rw [show -(((2 : ℤ) : ℝ) * I01R bcR ycR + (yc : ℝ) / SR * I11R bcR ycR) = -(2 * I01R bcR ycR + ycR * I11R bcR ycR) by
        dsimp only [ycR]; push_cast; ring, ← hid.2.2.2.2.2.2.2] at hPhibc
      -- Remainder bounds
      set hyI := max (yIv.hi - yc) (yc - yIv.lo)
      set hbI := max (bIv.hi - bc) (bc - bIv.lo)
      set hy2 := cdivN (hyI * hyI) 100000000
      set hyhb := cdivN (hyI * hbI) 100000000
      set hb2 := cdivN (hbI * hbI) 100000000
      have hdy2 : (y - ycR) ^ 2 ≤ (hy2 : ℝ) / SR := by
        have h1 : (y - ycR) ^ 2 ≤ ((hyI : ℝ) / SR) ^ 2 := sq_le_sq_of_abs_le hyc_box.2.2.1
        have h2 : ((hyI : ℝ) / SR) ^ 2 = (((hyI * hyI : ℤ) : ℝ) / (100000000 : ℝ)) / SR := by push_cast; ring
        exact h1.trans (h2.le.trans (div_le_div_of_nonneg_right (cdivN_ge_div _ (by norm_num)) SR_pos.le))
      have hdyhb : |y - ycR| * |β - bcR| ≤ (hyhb : ℝ) / SR := by
        have h1 : |y - ycR| * |β - bcR| ≤ ((hyI : ℝ) / SR) * ((hbI : ℝ) / SR) :=
          mul_le_mul hyc_box.2.2.1 hbc_box.2.2.1 (abs_nonneg _) (div_nonneg (int_cast_nn hyc_box.2.2.2) SR_pos.le)
        have h2 : ((hyI : ℝ) / SR) * ((hbI : ℝ) / SR) = (((hyI * hbI : ℤ) : ℝ) / (100000000 : ℝ)) / SR := by
          push_cast; ring
        exact h1.trans (h2.le.trans (div_le_div_of_nonneg_right (cdivN_ge_div _ (by norm_num)) SR_pos.le))
      have hdb2 : (β - bcR) ^ 2 ≤ (hb2 : ℝ) / SR := by
        have h1 : (β - bcR) ^ 2 ≤ ((hbI : ℝ) / SR) ^ 2 := sq_le_sq_of_abs_le hbc_box.2.2.1
        have h2 : ((hbI : ℝ) / SR) ^ 2 = (((hbI * hbI : ℤ) : ℝ) / (100000000 : ℝ)) / SR := by push_cast; ring
        exact h1.trans (h2.le.trans (div_le_div_of_nonneg_right (cdivN_ge_div _ (by norm_num)) SR_pos.le))
      have htay := taylor2D_F_I00_Phi hyR_0 hyc_box.1 hbc_box.1 hy hβ hbR_0
      have hc14 : (14 / 10 : ℝ) * ((hyhb : ℝ) / SR) ≤ ((cdivN (14 * hyhb) 10 : ℤ) : ℝ) / SR := by
        have h1 : (14 / 10 : ℝ) * ((hyhb : ℝ) / SR) = (((14 * hyhb : ℤ) : ℝ) / (10 : ℝ)) / SR := by push_cast; ring
        exact h1.le.trans (div_le_div_of_nonneg_right (cdivN_ge_div _ (by norm_num)) SR_pos.le)
      have hc6 : (6 / 10 : ℝ) * ((hb2 : ℝ) / SR) ≤ ((cdivN (6 * hb2) 10 : ℤ) : ℝ) / SR := by
        have h1 : (6 / 10 : ℝ) * ((hb2 : ℝ) / SR) = (((6 * hb2 : ℤ) : ℝ) / (10 : ℝ)) / SR := by push_cast; ring
        exact h1.le.trans (div_le_div_of_nonneg_right (cdivN_ge_div _ (by norm_num)) SR_pos.le)
      have hremF : (y - ycR) ^ 2 + (14 / 10) * |y - ycR| * |β - bcR| + (6 / 10) * (β - bcR) ^ 2 ≤
          ((hy2 + cdivN (14 * hyhb) 10 + cdivN (6 * hb2) 10 : ℤ) : ℝ) / SR := by
        push_cast; rw [add_div, add_div]; linarith
      have hremI00 : 2 * (y - ycR) ^ 2 + (14 / 10) * |y - ycR| * |β - bcR| + (6 / 10) * (β - bcR) ^ 2 ≤
          ((2 * hy2 + cdivN (14 * hyhb) 10 + cdivN (6 * hb2) 10 : ℤ) : ℝ) / SR := by
        push_cast; rw [add_div, add_div, mul_div_assoc]; linarith
      set M_yy : ℤ := 8 * S + 6 * yIv.hi
      set M_yb : ℤ := 420000000 + 5 * yIv.hi
      set M_bb : ℤ := 240000000 + 5 * yIv.hi
      have hyhi_nn : 0 ≤ yIv.hi := hy_lo.trans (Int.cast_le.mp ((div_le_div_iff_of_pos_right SR_pos).mp (hy.1.trans hy.2)))
      have hMyy_eq : (8 + 6 * ((yIv.hi : ℝ) / SR)) = (M_yy : ℝ) / SR := by
        dsimp only [M_yy]; push_cast; norm_num [SR, S]; ring
      have hMyb_eq : (42 / 10 + 5 * ((yIv.hi : ℝ) / SR)) = (M_yb : ℝ) / SR := by
        dsimp only [M_yb]; push_cast; norm_num [SR, S]; ring
      have hMbb_eq : (24 / 10 + 5 * ((yIv.hi : ℝ) / SR)) = (M_bb : ℝ) / SR := by
        dsimp only [M_bb]; push_cast; norm_num [SR, S]; ring
      have hremP : (1 / 2) * (8 + 6 * ((yIv.hi : ℝ) / SR)) * (y - ycR) ^ 2 +
          (42 / 10 + 5 * ((yIv.hi : ℝ) / SR)) * |y - ycR| * |β - bcR| +
          (1 / 2) * (24 / 10 + 5 * ((yIv.hi : ℝ) / SR)) * (β - bcR) ^ 2 ≤
          ((cdivN (M_yy * hy2) 200000000 + cdivN (M_yb * hyhb) 100000000 + cdivN (M_bb * hb2) 200000000 : ℤ) : ℝ) / SR := by
        have h1 : (1 / 2) * (8 + 6 * ((yIv.hi : ℝ) / SR)) * (y - ycR) ^ 2 ≤ ((cdivN (M_yy * hy2) 200000000 : ℤ) : ℝ) / SR := by
          rw [hMyy_eq]
          have ha : (1 / 2) * ((M_yy : ℝ) / SR) * (y - ycR) ^ 2 ≤ (1 / 2) * ((M_yy : ℝ) / SR) * ((hy2 : ℝ) / SR) :=
            mul_le_mul_of_nonneg_left hdy2 (by dsimp only [M_yy]; have : (0 : ℝ) ≤ (yIv.hi : ℝ) := int_cast_nn hyhi_nn; positivity)
          have hb : (1 / 2) * ((M_yy : ℝ) / SR) * ((hy2 : ℝ) / SR) = (((M_yy * hy2 : ℤ) : ℝ) / (200000000 : ℝ)) / SR := by
            push_cast; norm_num [SR, S]; ring
          exact ha.trans (hb.le.trans (div_le_div_of_nonneg_right (cdivN_ge_div _ (by norm_num)) SR_pos.le))
        have h2 : (42 / 10 + 5 * ((yIv.hi : ℝ) / SR)) * |y - ycR| * |β - bcR| ≤ ((cdivN (M_yb * hyhb) 100000000 : ℤ) : ℝ) / SR := by
          rw [hMyb_eq, mul_assoc]
          have ha : ((M_yb : ℝ) / SR) * (|y - ycR| * |β - bcR|) ≤ ((M_yb : ℝ) / SR) * ((hyhb : ℝ) / SR) :=
            mul_le_mul_of_nonneg_left hdyhb (by dsimp only [M_yb]; have : (0 : ℝ) ≤ (yIv.hi : ℝ) := int_cast_nn hyhi_nn; positivity)
          have hb : ((M_yb : ℝ) / SR) * ((hyhb : ℝ) / SR) = (((M_yb * hyhb : ℤ) : ℝ) / (100000000 : ℝ)) / SR := by
            push_cast; ring
          exact ha.trans (hb.le.trans (div_le_div_of_nonneg_right (cdivN_ge_div _ (by norm_num)) SR_pos.le))
        have h3 : (1 / 2) * (24 / 10 + 5 * ((yIv.hi : ℝ) / SR)) * (β - bcR) ^ 2 ≤ ((cdivN (M_bb * hb2) 200000000 : ℤ) : ℝ) / SR := by
          rw [hMbb_eq]
          have ha : (1 / 2) * ((M_bb : ℝ) / SR) * (β - bcR) ^ 2 ≤ (1 / 2) * ((M_bb : ℝ) / SR) * ((hb2 : ℝ) / SR) :=
            mul_le_mul_of_nonneg_left hdb2 (by dsimp only [M_bb]; have : (0 : ℝ) ≤ (yIv.hi : ℝ) := int_cast_nn hyhi_nn; positivity)
          have hb : (1 / 2) * ((M_bb : ℝ) / SR) * ((hb2 : ℝ) / SR) = (((M_bb * hb2 : ℤ) : ℝ) / (200000000 : ℝ)) / SR := by
            push_cast; norm_num [SR, S]; ring
          exact ha.trans (hb.le.trans (div_le_div_of_nonneg_right (cdivN_ge_div _ (by norm_num)) SR_pos.le))
        push_cast; rw [add_div, add_div]; linarith
      refine ⟨?_, ?_, ?_⟩
      · exact pad_err_mem (Iv.mem_add hFc (Iv.mem_add (Iv.mem_mul hyc_box.2.1 hFyc) (Iv.mem_mul hbc_box.2.1 hFbc)))
          (by dsimp only [ycR, bcR]; rw [← add_assoc]; exact htay.1) hremF
      · have hI00Box := pad_err_mem (Iv.mem_add hI00 (Iv.mem_add (Iv.mem_mul hyc_box.2.1 hI10) (Iv.mem_mul hbc_box.2.1 hI01)))
          (by dsimp only [ycR, bcR]; rw [← add_assoc]; exact htay.2.1) hremI00
        have hy2_mem : (Iv.sq yIv).mem (y ^ 2) := Iv.mem_sq hy
        have h1y2_pos' : 0 < (Iv.add Iv.one (Iv.sq yIv)).lo := one_add_sq_lo_pos _
        have hh_eq : hfun β y = (1 - (1 + y ^ 2)⁻¹) - y ^ 2 * I00R β y := by
          have hid_y := F_I_identities (y := y) (hbR_0.trans hβ.1)
          unfold hfun; rw [hid_y.1]
          have hden : (1 : ℝ) + y ^ 2 ≠ 0 := by positivity
          field_simp [hden]; ring
        rw [hh_eq]
        exact Iv.mem_sub (Iv.mem_sub Iv.mem_one (Iv.mem_invPos (Iv.mem_add Iv.mem_one hy2_mem) h1y2_pos'))
          (Iv.mem_mul hy2_mem hI00Box)
      · exact pad_err_mem (Iv.mem_add hPhic (Iv.mem_add (Iv.mem_mul hyc_box.2.1 hPhiyc) (Iv.mem_mul hbc_box.2.1 hPhibc)))
          (by dsimp only [ycR, bcR]; rw [← add_assoc]; exact htay.2.2) hremP

lemma evalBoxPhiOnly_mem {yIv bIv : Iv} {PBox : Iv}
    (heval : evalBoxPhiOnly yIv bIv = some PBox)
    (hy_lo : 0 ≤ yIv.lo) (hb_lo : 0 ≤ bIv.lo) (hb_hi : bIv.hi ≤ S)
    {y β : ℝ} (hy : yIv.mem y) (hβ : bIv.mem β) :
    PBox.mem (Phi β y) := by
  dsimp only [evalBoxPhiOnly] at heval
  set yc := fdivN (yIv.lo + yIv.hi) 2
  set bc := fdivN (bIv.lo + bIv.hi) 2
  cases hyf : yPhiTable.find? yc with
  | none => rw [hyf] at heval; simp at heval
  | some ye =>
    cases hbf : bTable.find? bc with
    | none => rw [hyf, hbf] at heval; simp at heval
    | some be =>
      rw [hyf, hbf] at heval
      simp only [Option.some.injEq] at heval
      subst heval
      have hye : ye = computeYPhi yc := yPhiTable_find?_eq hyf
      have hbe : be = computeBEntry bc := bTable_find?_eq hbf
      subst hye hbe
      have hyc_box := box_center_radius hy
      have hbc_box := box_center_radius hβ
      set ycR : ℝ := (yc : ℝ) / SR; set bcR : ℝ := (bc : ℝ) / SR
      have hyc_nn : 0 ≤ yc := by
        have := hyc_box.1.1; have h := Int.cast_le.mp ((div_le_div_iff_of_pos_right SR_pos).mp this); omega
      have hbc_nn : 0 ≤ bc := by
        have := hbc_box.1.1; have h := Int.cast_le.mp ((div_le_div_iff_of_pos_right SR_pos).mp this); omega
      have hbc_le : bc ≤ S := by
        have := hbc_box.1.2; have h := Int.cast_le.mp ((div_le_div_iff_of_pos_right SR_pos).mp this); omega
      have hycR_0 : 0 ≤ ycR := div_nonneg (int_cast_nn hyc_nn) SR_pos.le
      have hbcR_0 : 0 ≤ bcR := div_nonneg (int_cast_nn hbc_nn) SR_pos.le
      have hbcR_1 : bcR ≤ 1 := by dsimp only [bcR]; rw [div_le_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast hbc_le
      have hyR_0 : 0 ≤ (yIv.lo : ℝ) / SR := div_nonneg (int_cast_nn hy_lo) SR_pos.le
      have hbR_0 : 0 ≤ (bIv.lo : ℝ) / SR := div_nonneg (int_cast_nn hb_lo) SR_pos.le
      have hYP := computeYPhi_mem hyc_nn
      have hBE := computeBEntry_mem hbc_nn
      have herr := filon_total_err (y := ycR) hbcR_0 hbcR_1
      have hwp0 := wp_filon_eq ycR (g0F bcR)
      have hwp1 := wp_filon_eq ycR (g1F bcR)
      have hb2_mem : (Iv.sq (Iv.pt bc)).mem (bcR ^ 2) := Iv.mem_sq (Iv.mem_pt bc)
      -- Combined Filon errors for J0, Jy, Jb
      have heP0 : |2 * I00R bcR ycR + ycR * I10R bcR ycR - (List.zipWith (· * ·) (wp0R ycR) (tNodesR.map (g0F bcR))).sum| ≤
          ((cdivN ((Iv.sq (Iv.pt bc)).hi * (2 * E0_0 + cdivN (yc * E0_1) 100000000)) 100000000 : ℤ) : ℝ) / SR := by
        rw [hwp0.1]
        have htri := abs_add_le (2 * (I00R bcR ycR - (List.zipWith (· * ·) (w0R ycR) (tNodesR.map (g0F bcR))).sum))
          (ycR * (I10R bcR ycR - (List.zipWith (· * ·) (w1R ycR) (tNodesR.map (g0F bcR))).sum))
        have heq : 2 * I00R bcR ycR + ycR * I10R bcR ycR -
            (2 * (List.zipWith (· * ·) (w0R ycR) (tNodesR.map (g0F bcR))).sum +
             ycR * (List.zipWith (· * ·) (w1R ycR) (tNodesR.map (g0F bcR))).sum) =
            2 * (I00R bcR ycR - (List.zipWith (· * ·) (w0R ycR) (tNodesR.map (g0F bcR))).sum) +
            ycR * (I10R bcR ycR - (List.zipWith (· * ·) (w1R ycR) (tNodesR.map (g0F bcR))).sum) := by ring
        rw [heq]
        have h1 : |2 * (I00R bcR ycR - (List.zipWith (· * ·) (w0R ycR) (tNodesR.map (g0F bcR))).sum)| ≤
            2 * (bcR ^ 2 * ((E0_0 : ℝ) / SR)) := by
          rw [abs_mul, abs_of_pos (by norm_num)]; exact mul_le_mul_of_nonneg_left herr.1 (by norm_num)
        have h2 : |ycR * (I10R bcR ycR - (List.zipWith (· * ·) (w1R ycR) (tNodesR.map (g0F bcR))).sum)| ≤
            ycR * (bcR ^ 2 * ((E0_1 : ℝ) / SR)) := by
          rw [abs_mul, abs_of_nonneg hycR_0]; exact mul_le_mul_of_nonneg_left herr.2.1 hycR_0
        have hyE : ycR * ((E0_1 : ℝ) / SR) ≤ ((cdivN (yc * E0_1) 100000000 : ℤ) : ℝ) / SR := by
          have ha : ycR * ((E0_1 : ℝ) / SR) = (((yc * E0_1 : ℤ) : ℝ) / (100000000 : ℝ)) / SR := by
            dsimp only [ycR]; push_cast; ring
          exact ha.le.trans (div_le_div_of_nonneg_right (cdivN_ge_div _ (by norm_num)) SR_pos.le)
        have hsum_nn : 0 ≤ ((2 * E0_0 + cdivN (yc * E0_1) 100000000 : ℤ) : ℝ) / SR := by
          have : (0 : ℝ) ≤ ycR * ((E0_1 : ℝ) / SR) := mul_nonneg hycR_0 (by norm_num [E0_1, SR, S])
          push_cast; rw [add_div, mul_div_assoc]; have : (0 : ℝ) ≤ (E0_0 : ℝ) / SR := by norm_num [E0_0, SR, S]
          linarith
        have hE00 : (0 : ℝ) ≤ (E0_0 : ℝ) / SR := by norm_num [E0_0, SR, S]
        have hE01 : (0 : ℝ) ≤ (E0_1 : ℝ) / SR := by norm_num [E0_1, SR, S]
        have h3 : bcR ^ 2 * (2 * ((E0_0 : ℝ) / SR) + ycR * ((E0_1 : ℝ) / SR)) ≤
            (((Iv.sq (Iv.pt bc)).hi : ℝ) / SR) * (((2 * E0_0 + cdivN (yc * E0_1) 100000000 : ℤ) : ℝ) / SR) := by
          refine mul_le_mul hb2_mem.2 ?_ (by positivity) (sq_nonneg bcR |>.trans hb2_mem.2)
          push_cast; rw [add_div, mul_div_assoc]; linarith
        have h4 : (((Iv.sq (Iv.pt bc)).hi : ℝ) / SR) * (((2 * E0_0 + cdivN (yc * E0_1) 100000000 : ℤ) : ℝ) / SR) =
            ((((Iv.sq (Iv.pt bc)).hi * (2 * E0_0 + cdivN (yc * E0_1) 100000000) : ℤ) : ℝ) / (100000000 : ℝ)) / SR := by
          push_cast; ring
        have h5 := div_le_div_of_nonneg_right (cdivN_ge_div ((Iv.sq (Iv.pt bc)).hi * (2 * E0_0 + cdivN (yc * E0_1) 100000000)) (d := 100000000) (by norm_num)) SR_pos.le
        linarith
      have hePy : |3 * I10R bcR ycR + ycR * I20R bcR ycR - (List.zipWith (· * ·) (wp1R ycR) (tNodesR.map (g0F bcR))).sum| ≤
          ((cdivN ((Iv.sq (Iv.pt bc)).hi * (3 * E0_1 + cdivN (yc * E0_2) 100000000)) 100000000 : ℤ) : ℝ) / SR := by
        rw [hwp0.2]
        have htri := abs_add_le (3 * (I10R bcR ycR - (List.zipWith (· * ·) (w1R ycR) (tNodesR.map (g0F bcR))).sum))
          (ycR * (I20R bcR ycR - (List.zipWith (· * ·) (w2R ycR) (tNodesR.map (g0F bcR))).sum))
        have heq : 3 * I10R bcR ycR + ycR * I20R bcR ycR -
            (3 * (List.zipWith (· * ·) (w1R ycR) (tNodesR.map (g0F bcR))).sum +
             ycR * (List.zipWith (· * ·) (w2R ycR) (tNodesR.map (g0F bcR))).sum) =
            3 * (I10R bcR ycR - (List.zipWith (· * ·) (w1R ycR) (tNodesR.map (g0F bcR))).sum) +
            ycR * (I20R bcR ycR - (List.zipWith (· * ·) (w2R ycR) (tNodesR.map (g0F bcR))).sum) := by ring
        rw [heq]
        have h1 : |3 * (I10R bcR ycR - (List.zipWith (· * ·) (w1R ycR) (tNodesR.map (g0F bcR))).sum)| ≤
            3 * (bcR ^ 2 * ((E0_1 : ℝ) / SR)) := by
          rw [abs_mul, abs_of_pos (by norm_num)]; exact mul_le_mul_of_nonneg_left herr.2.1 (by norm_num)
        have h2 : |ycR * (I20R bcR ycR - (List.zipWith (· * ·) (w2R ycR) (tNodesR.map (g0F bcR))).sum)| ≤
            ycR * (bcR ^ 2 * ((E0_2 : ℝ) / SR)) := by
          rw [abs_mul, abs_of_nonneg hycR_0]; exact mul_le_mul_of_nonneg_left herr.2.2.1 hycR_0
        have hyE : ycR * ((E0_2 : ℝ) / SR) ≤ ((cdivN (yc * E0_2) 100000000 : ℤ) : ℝ) / SR := by
          have ha : ycR * ((E0_2 : ℝ) / SR) = (((yc * E0_2 : ℤ) : ℝ) / (100000000 : ℝ)) / SR := by
            dsimp only [ycR]; push_cast; ring
          exact ha.le.trans (div_le_div_of_nonneg_right (cdivN_ge_div _ (by norm_num)) SR_pos.le)
        have hE01 : (0 : ℝ) ≤ (E0_1 : ℝ) / SR := by norm_num [E0_1, SR, S]
        have hE02 : (0 : ℝ) ≤ (E0_2 : ℝ) / SR := by norm_num [E0_2, SR, S]
        have h3 : bcR ^ 2 * (3 * ((E0_1 : ℝ) / SR) + ycR * ((E0_2 : ℝ) / SR)) ≤
            (((Iv.sq (Iv.pt bc)).hi : ℝ) / SR) * (((3 * E0_1 + cdivN (yc * E0_2) 100000000 : ℤ) : ℝ) / SR) := by
          refine mul_le_mul hb2_mem.2 ?_ (by positivity) (sq_nonneg bcR |>.trans hb2_mem.2)
          push_cast; rw [add_div, mul_div_assoc]; linarith
        have h4 : (((Iv.sq (Iv.pt bc)).hi : ℝ) / SR) * (((3 * E0_1 + cdivN (yc * E0_2) 100000000 : ℤ) : ℝ) / SR) =
            ((((Iv.sq (Iv.pt bc)).hi * (3 * E0_1 + cdivN (yc * E0_2) 100000000) : ℤ) : ℝ) / (100000000 : ℝ)) / SR := by
          push_cast; ring
        have h5 := div_le_div_of_nonneg_right (cdivN_ge_div ((Iv.sq (Iv.pt bc)).hi * (3 * E0_1 + cdivN (yc * E0_2) 100000000)) (d := 100000000) (by norm_num)) SR_pos.le
        linarith
      have hePb : |2 * I01R bcR ycR + ycR * I11R bcR ycR - (List.zipWith (· * ·) (wp0R ycR) (tNodesR.map (g1F bcR))).sum| ≤
          ((cdivN (bc * (2 * E1_0 + cdivN (yc * E1_1) 100000000)) 100000000 : ℤ) : ℝ) / SR := by
        rw [hwp1.1]
        have htri := abs_add_le (2 * (I01R bcR ycR - (List.zipWith (· * ·) (w0R ycR) (tNodesR.map (g1F bcR))).sum))
          (ycR * (I11R bcR ycR - (List.zipWith (· * ·) (w1R ycR) (tNodesR.map (g1F bcR))).sum))
        have heq : 2 * I01R bcR ycR + ycR * I11R bcR ycR -
            (2 * (List.zipWith (· * ·) (w0R ycR) (tNodesR.map (g1F bcR))).sum +
             ycR * (List.zipWith (· * ·) (w1R ycR) (tNodesR.map (g1F bcR))).sum) =
            2 * (I01R bcR ycR - (List.zipWith (· * ·) (w0R ycR) (tNodesR.map (g1F bcR))).sum) +
            ycR * (I11R bcR ycR - (List.zipWith (· * ·) (w1R ycR) (tNodesR.map (g1F bcR))).sum) := by ring
        rw [heq]
        have h1 : |2 * (I01R bcR ycR - (List.zipWith (· * ·) (w0R ycR) (tNodesR.map (g1F bcR))).sum)| ≤
            2 * (bcR * ((E1_0 : ℝ) / SR)) := by
          rw [abs_mul, abs_of_pos (by norm_num)]; exact mul_le_mul_of_nonneg_left herr.2.2.2.1 (by norm_num)
        have h2 : |ycR * (I11R bcR ycR - (List.zipWith (· * ·) (w1R ycR) (tNodesR.map (g1F bcR))).sum)| ≤
            ycR * (bcR * ((E1_1 : ℝ) / SR)) := by
          rw [abs_mul, abs_of_nonneg hycR_0]; exact mul_le_mul_of_nonneg_left herr.2.2.2.2 hycR_0
        have hyE : ycR * ((E1_1 : ℝ) / SR) ≤ ((cdivN (yc * E1_1) 100000000 : ℤ) : ℝ) / SR := by
          have ha : ycR * ((E1_1 : ℝ) / SR) = (((yc * E1_1 : ℤ) : ℝ) / (100000000 : ℝ)) / SR := by
            dsimp only [ycR]; push_cast; ring
          exact ha.le.trans (div_le_div_of_nonneg_right (cdivN_ge_div _ (by norm_num)) SR_pos.le)
        have h3 : bcR * (2 * ((E1_0 : ℝ) / SR) + ycR * ((E1_1 : ℝ) / SR)) ≤
            bcR * (((2 * E1_0 + cdivN (yc * E1_1) 100000000 : ℤ) : ℝ) / SR) := by
          refine mul_le_mul_of_nonneg_left ?_ hbcR_0
          push_cast; rw [add_div, mul_div_assoc]; linarith
        have h4 : bcR * (((2 * E1_0 + cdivN (yc * E1_1) 100000000 : ℤ) : ℝ) / SR) =
            (((bc * (2 * E1_0 + cdivN (yc * E1_1) 100000000) : ℤ) : ℝ) / (100000000 : ℝ)) / SR := by
          dsimp only [bcR]; push_cast; ring
        have h5 := div_le_div_of_nonneg_right (cdivN_ge_div (bc * (2 * E1_0 + cdivN (yc * E1_1) 100000000)) (d := 100000000) (by norm_num)) SR_pos.le
        linarith
      have hJ0 := pad_err_mem (dotRaw_mem hYP.1 hBE.1) heP0 le_rfl
      have hJy := pad_err_mem (dotRaw_mem hYP.2 hBE.1) hePy le_rfl
      have hJb := pad_err_mem (dotRaw_mem hYP.1 hBE.2) hePb le_rfl
      have h1y2_pos : 0 < (Iv.add Iv.one (Iv.sq (Iv.pt yc))).lo := one_add_sq_lo_pos _
      have hinvd : (Iv.invPos (Iv.add Iv.one (Iv.sq (Iv.pt yc)))).mem ((1 + ycR ^ 2)⁻¹) :=
        Iv.mem_invPos (Iv.mem_add Iv.mem_one (Iv.mem_sq (Iv.mem_pt yc))) h1y2_pos
      have hinvd2 : (Iv.sq (Iv.invPos (Iv.add Iv.one (Iv.sq (Iv.pt yc))))).mem (((1 + ycR ^ 2) ^ 2)⁻¹) := by
        simpa [inv_pow] using Iv.mem_sq hinvd
      have hinvd3 : (Iv.mul (Iv.sq (Iv.invPos (Iv.add Iv.one (Iv.sq (Iv.pt yc))))) (Iv.invPos (Iv.add Iv.one (Iv.sq (Iv.pt yc))))).mem
          (((1 + ycR ^ 2) ^ 3)⁻¹) := by
        have h := Iv.mem_mul hinvd2 hinvd
        rwa [show ((1 + ycR ^ 2) ^ 2)⁻¹ * (1 + ycR ^ 2)⁻¹ = ((1 + ycR ^ 2) ^ 3)⁻¹ by rw [← mul_inv, ← pow_succ]] at h
      have hid := F_I_identities (y := ycR) hbcR_0
      have hPhic := Iv.mem_sub (by
        have h1 := scaleInt_mem (n := 2) (by norm_num) hinvd2
        have heq : (((2 : ℤ) : ℝ) * ((1 + ycR ^ 2) ^ 2)⁻¹) = 2 / (1 + ycR ^ 2) ^ 2 := by push_cast; ring
        rwa [heq] at h1) hJ0
      rw [← hid.2.2.2.2.2.1] at hPhic
      have hPhiyc := Iv.mem_sub (by
        have h1 := Iv.mem_neg (scaleInt_mem (n := 8) (by norm_num) (scalePos_mem hyc_nn hinvd3))
        have heq : -(((8 : ℤ) : ℝ) * (((yc : ℝ) / SR) * ((1 + ycR ^ 2) ^ 3)⁻¹)) = -8 * ycR / (1 + ycR ^ 2) ^ 3 := by
          dsimp only [ycR]; push_cast; ring
        rwa [heq] at h1) hJy
      rw [← hid.2.2.2.2.2.2.1] at hPhiyc
      have hPhibc := Iv.mem_neg hJb
      rw [← hid.2.2.2.2.2.2.2] at hPhibc
      set hyI := max (yIv.hi - yc) (yc - yIv.lo)
      set hbI := max (bIv.hi - bc) (bc - bIv.lo)
      set hy2 := cdivN (hyI * hyI) 100000000
      set hyhb := cdivN (hyI * hbI) 100000000
      set hb2 := cdivN (hbI * hbI) 100000000
      have hdy2 : (y - ycR) ^ 2 ≤ (hy2 : ℝ) / SR := by
        have h1 : (y - ycR) ^ 2 ≤ ((hyI : ℝ) / SR) ^ 2 := sq_le_sq_of_abs_le hyc_box.2.2.1
        have h2 : ((hyI : ℝ) / SR) ^ 2 = (((hyI * hyI : ℤ) : ℝ) / (100000000 : ℝ)) / SR := by push_cast; ring
        exact h1.trans (h2.le.trans (div_le_div_of_nonneg_right (cdivN_ge_div _ (by norm_num)) SR_pos.le))
      have hdyhb : |y - ycR| * |β - bcR| ≤ (hyhb : ℝ) / SR := by
        have h1 : |y - ycR| * |β - bcR| ≤ ((hyI : ℝ) / SR) * ((hbI : ℝ) / SR) :=
          mul_le_mul hyc_box.2.2.1 hbc_box.2.2.1 (abs_nonneg _) (div_nonneg (int_cast_nn hyc_box.2.2.2) SR_pos.le)
        have h2 : ((hyI : ℝ) / SR) * ((hbI : ℝ) / SR) = (((hyI * hbI : ℤ) : ℝ) / (100000000 : ℝ)) / SR := by
          push_cast; ring
        exact h1.trans (h2.le.trans (div_le_div_of_nonneg_right (cdivN_ge_div _ (by norm_num)) SR_pos.le))
      have hdb2 : (β - bcR) ^ 2 ≤ (hb2 : ℝ) / SR := by
        have h1 : (β - bcR) ^ 2 ≤ ((hbI : ℝ) / SR) ^ 2 := sq_le_sq_of_abs_le hbc_box.2.2.1
        have h2 : ((hbI : ℝ) / SR) ^ 2 = (((hbI * hbI : ℤ) : ℝ) / (100000000 : ℝ)) / SR := by push_cast; ring
        exact h1.trans (h2.le.trans (div_le_div_of_nonneg_right (cdivN_ge_div _ (by norm_num)) SR_pos.le))
      have htay := taylor2D_F_I00_Phi hyR_0 hyc_box.1 hbc_box.1 hy hβ hbR_0
      set M_yy : ℤ := 8 * S + 6 * yIv.hi
      set M_yb : ℤ := 420000000 + 5 * yIv.hi
      set M_bb : ℤ := 240000000 + 5 * yIv.hi
      have hyhi_nn : 0 ≤ yIv.hi := hy_lo.trans (Int.cast_le.mp ((div_le_div_iff_of_pos_right SR_pos).mp (hy.1.trans hy.2)))
      have hMyy_eq : (8 + 6 * ((yIv.hi : ℝ) / SR)) = (M_yy : ℝ) / SR := by
        dsimp only [M_yy]; push_cast; norm_num [SR, S]; ring
      have hMyb_eq : (42 / 10 + 5 * ((yIv.hi : ℝ) / SR)) = (M_yb : ℝ) / SR := by
        dsimp only [M_yb]; push_cast; norm_num [SR, S]; ring
      have hMbb_eq : (24 / 10 + 5 * ((yIv.hi : ℝ) / SR)) = (M_bb : ℝ) / SR := by
        dsimp only [M_bb]; push_cast; norm_num [SR, S]; ring
      have hremP : (1 / 2) * (8 + 6 * ((yIv.hi : ℝ) / SR)) * (y - ycR) ^ 2 +
          (42 / 10 + 5 * ((yIv.hi : ℝ) / SR)) * |y - ycR| * |β - bcR| +
          (1 / 2) * (24 / 10 + 5 * ((yIv.hi : ℝ) / SR)) * (β - bcR) ^ 2 ≤
          ((cdivN (M_yy * hy2) 200000000 + cdivN (M_yb * hyhb) 100000000 + cdivN (M_bb * hb2) 200000000 : ℤ) : ℝ) / SR := by
        have h1 : (1 / 2) * (8 + 6 * ((yIv.hi : ℝ) / SR)) * (y - ycR) ^ 2 ≤ ((cdivN (M_yy * hy2) 200000000 : ℤ) : ℝ) / SR := by
          rw [hMyy_eq]
          have ha : (1 / 2) * ((M_yy : ℝ) / SR) * (y - ycR) ^ 2 ≤ (1 / 2) * ((M_yy : ℝ) / SR) * ((hy2 : ℝ) / SR) :=
            mul_le_mul_of_nonneg_left hdy2 (by dsimp only [M_yy]; have : (0 : ℝ) ≤ (yIv.hi : ℝ) := int_cast_nn hyhi_nn; positivity)
          have hb : (1 / 2) * ((M_yy : ℝ) / SR) * ((hy2 : ℝ) / SR) = (((M_yy * hy2 : ℤ) : ℝ) / (200000000 : ℝ)) / SR := by
            push_cast; norm_num [SR, S]; ring
          exact ha.trans (hb.le.trans (div_le_div_of_nonneg_right (cdivN_ge_div _ (by norm_num)) SR_pos.le))
        have h2 : (42 / 10 + 5 * ((yIv.hi : ℝ) / SR)) * |y - ycR| * |β - bcR| ≤ ((cdivN (M_yb * hyhb) 100000000 : ℤ) : ℝ) / SR := by
          rw [hMyb_eq, mul_assoc]
          have ha : ((M_yb : ℝ) / SR) * (|y - ycR| * |β - bcR|) ≤ ((M_yb : ℝ) / SR) * ((hyhb : ℝ) / SR) :=
            mul_le_mul_of_nonneg_left hdyhb (by dsimp only [M_yb]; have : (0 : ℝ) ≤ (yIv.hi : ℝ) := int_cast_nn hyhi_nn; positivity)
          have hb : ((M_yb : ℝ) / SR) * ((hyhb : ℝ) / SR) = (((M_yb * hyhb : ℤ) : ℝ) / (100000000 : ℝ)) / SR := by
            push_cast; ring
          exact ha.trans (hb.le.trans (div_le_div_of_nonneg_right (cdivN_ge_div _ (by norm_num)) SR_pos.le))
        have h3 : (1 / 2) * (24 / 10 + 5 * ((yIv.hi : ℝ) / SR)) * (β - bcR) ^ 2 ≤ ((cdivN (M_bb * hb2) 200000000 : ℤ) : ℝ) / SR := by
          rw [hMbb_eq]
          have ha : (1 / 2) * ((M_bb : ℝ) / SR) * (β - bcR) ^ 2 ≤ (1 / 2) * ((M_bb : ℝ) / SR) * ((hb2 : ℝ) / SR) :=
            mul_le_mul_of_nonneg_left hdb2 (by dsimp only [M_bb]; have : (0 : ℝ) ≤ (yIv.hi : ℝ) := int_cast_nn hyhi_nn; positivity)
          have hb : (1 / 2) * ((M_bb : ℝ) / SR) * ((hb2 : ℝ) / SR) = (((M_bb * hb2 : ℤ) : ℝ) / (200000000 : ℝ)) / SR := by
            push_cast; norm_num [SR, S]; ring
          exact ha.trans (hb.le.trans (div_le_div_of_nonneg_right (cdivN_ge_div _ (by norm_num)) SR_pos.le))
        push_cast; rw [add_div, add_div]; linarith
      exact pad_err_mem (Iv.mem_add hPhic (Iv.mem_add (Iv.mem_mul hyc_box.2.1 hPhiyc) (Iv.mem_mul hbc_box.2.1 hPhibc)))
        (by dsimp only [ycR, bcR]; rw [← add_assoc]; exact htay.2.2) hremP

/-! #### The 9 Final Region I Theorems -/

lemma checkCover2D_sound_bounded {p : Iv → Iv → Bool} {P : ℝ → ℝ → Prop}
    {Y0 Y1 B0 B1 : ℤ}
    (hsound : ∀ yIv bIv, Y0 ≤ yIv.lo → yIv.hi ≤ Y1 → B0 ≤ bIv.lo → bIv.hi ≤ B1 →
      p yIv bIv = true → ∀ y b, yIv.mem y → bIv.mem b → P y b)
    {t : Cover2D} {ya yb ba bb : ℤ}
    (hY0 : Y0 ≤ ya) (hY1 : yb ≤ Y1) (hB0 : B0 ≤ ba) (hB1 : bb ≤ B1)
    (hok : checkCover2D p t ya yb ba bb = true)
    {y b : ℝ} (hy : (⟨ya, yb⟩ : Iv).mem y) (hb : (⟨ba, bb⟩ : Iv).mem b) : P y b := by
  induction t generalizing ya yb ba bb with
  | leaf => exact hsound ⟨ya, yb⟩ ⟨ba, bb⟩ hY0 hY1 hB0 hB1 hok y b hy hb
  | splitY ym l r ihl ihr =>
    simp only [checkCover2D, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases le_total y ((ym : ℝ) / SR) with hle | hge
    · exact ihl hY0 (hok.1.1.2.trans hY1) hB0 hB1 hok.1.2 ⟨hy.1, hle⟩ hb
    · exact ihr (hY0.trans hok.1.1.1) hY1 hB0 hB1 hok.2 ⟨hge, hy.2⟩ hb
  | splitB bm l r ihl ihr =>
    simp only [checkCover2D, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases le_total b ((bm : ℝ) / SR) with hle | hge
    · exact ihl hY0 hY1 hB0 (hok.1.1.2.trans hB1) hok.1.2 hy ⟨hb.1, hle⟩
    · exact ihr hY0 hY1 (hB0.trans hok.1.1.1) hB1 hok.2 hy ⟨hge, hb.2⟩

lemma checkCover1D_sound_bounded {p : Iv → Bool} {P : ℝ → Prop}
    {B0 B1 : ℤ}
    (hsound : ∀ bIv, B0 ≤ bIv.lo → bIv.hi ≤ B1 → p bIv = true → ∀ b, bIv.mem b → P b)
    {t : Cover1D} {ba bb : ℤ} (hB0 : B0 ≤ ba) (hB1 : bb ≤ B1)
    (hok : checkCover1D p t ba bb = true) {b : ℝ} (hb : (⟨ba, bb⟩ : Iv).mem b) : P b := by
  induction t generalizing ba bb with
  | leaf => exact hsound ⟨ba, bb⟩ hB0 hB1 hok b hb
  | split bm l r ihl ihr =>
    simp only [checkCover1D, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases le_total b ((bm : ℝ) / SR) with hle | hge
    · exact ihl hB0 (hok.1.1.2.trans hB1) hok.1.2 ⟨hb.1, hle⟩
    · exact ihr (hB0.trans hok.1.1.1) hB1 hok.2 ⟨hge, hb.2⟩

theorem regI_0_54 {y β : ℝ} (hy : y ∈ Icc (0 : ℝ) (5 / 4)) (hβ : β ∈ Icc (0 : ℝ) 1) :
    0 ≤ F β y ∧ 0 ≤ Phi β y := by
  refine checkCover2D_sound_bounded (P := fun y' b' => 0 ≤ F b' y' ∧ 0 ≤ Phi b' y')
    (Y0 := 0) (Y1 := 125000000) (B0 := 0) (B1 := S)
    (fun yIv bIv hY0 _ hB0 hB1 hok y' b' hy' hb' => ?_) le_rfl le_rfl le_rfl le_rfl certR1_a_ok
    ⟨by norm_num [SR, S]; linarith [hy.1], by norm_num [SR, S]; linarith [hy.2]⟩
    ⟨by norm_num [SR, S]; linarith [hβ.1], by norm_num [SR, S]; linarith [hβ.2]⟩
  dsimp only [predR1_a] at hok
  cases hev : evalBoxFull yIv bIv with
  | none => rw [hev] at hok; simp at hok
  | some res =>
    rcases res with ⟨fB, hB, pB⟩
    rw [hev] at hok; simp only [decide_eq_true_eq] at hok
    have hm := evalBoxFull_mem hev hY0 hB0 hB1 hy' hb'
    exact ⟨(div_nonneg (int_cast_nn hok.1) SR_pos.le).trans hm.1.1,
           (div_nonneg (int_cast_nn hok.2) SR_pos.le).trans hm.2.2.1⟩

theorem regI_54_2 {y β : ℝ} (hy : y ∈ Icc (5 / 4 : ℝ) 2) (hβ : β ∈ Icc (0 : ℝ) 1) :
    0 ≤ F β y ∧ 3 / 5 ≤ hfun β y ∧ hfun β y ≤ 17 / 20 ∧ 0 ≤ F β y + (y - 1 / 2) * Phi β y := by
  refine checkCover2D_sound_bounded
    (P := fun y' b' => 0 ≤ F b' y' ∧ 3 / 5 ≤ hfun b' y' ∧ hfun b' y' ≤ 17 / 20 ∧ 0 ≤ F b' y' + (y' - 1 / 2) * Phi b' y')
    (Y0 := 125000000) (Y1 := 200000000) (B0 := 0) (B1 := S)
    (fun yIv bIv hY0 _ hB0 hB1 hok y' b' hy' hb' => ?_) le_rfl le_rfl le_rfl le_rfl certR1_b_ok
    ⟨by norm_num [SR, S]; linarith [hy.1], by norm_num [SR, S]; linarith [hy.2]⟩
    ⟨by norm_num [SR, S]; linarith [hβ.1], by norm_num [SR, S]; linarith [hβ.2]⟩
  dsimp only [predR1_b] at hok
  cases hev : evalBoxFull yIv bIv with
  | none => rw [hev] at hok; simp at hok
  | some res =>
    rcases res with ⟨fB, hB, pB⟩
    rw [hev] at hok; simp only [decide_eq_true_eq] at hok
    have hm := evalBoxFull_mem hev (by omega) hB0 hB1 hy' hb'
    have hcomb := Iv.mem_add hm.1 (Iv.mem_mul (Iv.mem_sub hy' (by norm_num [Iv.mem, Iv.pt, SR, S] : (Iv.pt 50000000).mem (1 / 2 : ℝ))) hm.2.2)
    refine ⟨(div_nonneg (int_cast_nn hok.1) SR_pos.le).trans hm.1.1, ?_, ?_,
            (div_nonneg (int_cast_nn hok.2.2.2) SR_pos.le).trans hcomb.1⟩
    · exact (by rw [le_div_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast hok.2.1 : (3 / 5 : ℝ) ≤ (hB.lo : ℝ) / SR).trans hm.2.1.1
    · exact hm.2.1.2.trans (by rw [div_le_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast hok.2.2.1 : (hB.hi : ℝ) / SR ≤ 17 / 20)

theorem regI_2_325 {y β : ℝ} (hy : y ∈ Icc (2 : ℝ) (13 / 4)) (hβ : β ∈ Icc (0 : ℝ) 1) :
    0 ≤ Phi β y := by
  have hleaf : ∀ yIv bIv, 0 ≤ yIv.lo → 0 ≤ bIv.lo → bIv.hi ≤ S →
      predR1_c yIv bIv = true → ∀ y' b', yIv.mem y' → bIv.mem b' → 0 ≤ Phi b' y' := by
    intro yIv bIv hY0 hB0 hB1 hok y' b' hy' hb'
    dsimp only [predR1_c] at hok
    cases hev : evalBoxPhiOnly yIv bIv with
    | none => rw [hev] at hok; simp at hok
    | some pB =>
      rw [hev] at hok; simp only [decide_eq_true_eq] at hok
      have hm := evalBoxPhiOnly_mem hev hY0 hB0 hB1 hy' hb'
      exact (div_nonneg (int_cast_nn hok) SR_pos.le).trans hm.1
  rcases le_total y (21 / 8 : ℝ) with h1 | h1
  · exact checkCover2D_sound_bounded (P := fun y' b' => 0 ≤ Phi b' y')
      (Y0 := 200000000) (Y1 := 262500000) (B0 := 0) (B1 := S)
      (fun yIv bIv hY0 _ hB0 hB1 hok y' b' hy' hb' => hleaf yIv bIv (by omega) hB0 hB1 hok y' b' hy' hb')
      le_rfl le_rfl le_rfl le_rfl certR1_c1_ok
      ⟨by norm_num [SR, S]; linarith [hy.1], by norm_num [SR, S]; linarith⟩
      ⟨by norm_num [SR, S]; linarith [hβ.1], by norm_num [SR, S]; linarith [hβ.2]⟩
  · rcases le_total y (47 / 16 : ℝ) with h2 | h2
    · exact checkCover2D_sound_bounded (P := fun y' b' => 0 ≤ Phi b' y')
        (Y0 := 262500000) (Y1 := 293750000) (B0 := 0) (B1 := S)
        (fun yIv bIv hY0 _ hB0 hB1 hok y' b' hy' hb' => hleaf yIv bIv (by omega) hB0 hB1 hok y' b' hy' hb')
        le_rfl le_rfl le_rfl le_rfl certR1_c2_ok
        ⟨by norm_num [SR, S]; linarith, by norm_num [SR, S]; linarith⟩
        ⟨by norm_num [SR, S]; linarith [hβ.1], by norm_num [SR, S]; linarith [hβ.2]⟩
    · rcases le_total β (1 / 2 : ℝ) with hb | hb
      · exact checkCover2D_sound_bounded (P := fun y' b' => 0 ≤ Phi b' y')
          (Y0 := 293750000) (Y1 := 325000000) (B0 := 0) (B1 := 50000000)
          (fun yIv bIv hY0 _ hB0 hB1 hok y' b' hy' hb' => hleaf yIv bIv (by omega) hB0 (by dsimp only [S]; omega) hok y' b' hy' hb')
          le_rfl le_rfl le_rfl le_rfl certR1_c3_ok
          ⟨by norm_num [SR, S]; linarith, by norm_num [SR, S]; linarith [hy.2]⟩
          ⟨by norm_num [SR, S]; linarith [hβ.1], by norm_num [SR, S]; linarith⟩
      · exact checkCover2D_sound_bounded (P := fun y' b' => 0 ≤ Phi b' y')
          (Y0 := 293750000) (Y1 := 325000000) (B0 := 50000000) (B1 := S)
          (fun yIv bIv hY0 _ hB0 hB1 hok y' b' hy' hb' => hleaf yIv bIv (by omega) (by omega) hB1 hok y' b' hy' hb')
          le_rfl le_rfl le_rfl le_rfl certR1_c4_ok
          ⟨by norm_num [SR, S]; linarith, by norm_num [SR, S]; linarith [hy.2]⟩
          ⟨by norm_num [SR, S]; linarith, by norm_num [SR, S]; linarith [hβ.2]⟩

theorem regI_1d_89 {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) : hfun β (8 / 9) ≤ 3 / 5 := by
  refine checkCover1D_sound_bounded (P := fun b' => hfun b' (8 / 9) ≤ 3 / 5)
    (B0 := 0) (B1 := S) (fun bIv hB0 hB1 hok b' hb' => ?_)
    le_rfl le_rfl certR1_1d_89_ok ⟨by norm_num [SR, S]; linarith [hβ.1], by norm_num [SR, S]; linarith [hβ.2]⟩
  dsimp only [predR1_1d_89] at hok
  cases hev : evalBoxFull (Iv.ofRat 8 9) bIv with
  | none => rw [hev] at hok; simp at hok
  | some res =>
    rcases res with ⟨fB, hB, pB⟩
    rw [hev] at hok; simp only [decide_eq_true_eq] at hok
    have hy89 : (Iv.ofRat 8 9).mem ((8 : ℝ) / 9) := Iv.mem_ofRat (p := 8) (q := 9) (by norm_num)
    have hm := evalBoxFull_mem hev (by decide +kernel) hB0 hB1 hy89 hb'
    exact hm.2.1.2.trans (by rw [div_le_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast hok)

theorem regI_1d_54 {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) : hfun β (5 / 4) ≤ 17 / 20 := by
  refine checkCover1D_sound_bounded (P := fun b' => hfun b' (5 / 4) ≤ 17 / 20)
    (B0 := 0) (B1 := S) (fun bIv hB0 hB1 hok b' hb' => ?_)
    le_rfl le_rfl certR1_1d_54_ok ⟨by norm_num [SR, S]; linarith [hβ.1], by norm_num [SR, S]; linarith [hβ.2]⟩
  dsimp only [predR1_1d_54] at hok
  cases hev : evalBoxFull (Iv.pt 125000000) bIv with
  | none => rw [hev] at hok; simp at hok
  | some res =>
    rcases res with ⟨fB, hB, pB⟩
    rw [hev] at hok; simp only [decide_eq_true_eq] at hok
    have hm := evalBoxFull_mem hev (by norm_num [Iv.pt]) hB0 hB1 (by norm_num [Iv.mem, Iv.pt, SR, S] : (Iv.pt 125000000).mem (5 / 4 : ℝ)) hb'
    exact hm.2.1.2.trans (by rw [div_le_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast hok)

theorem regI_1d_2 {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) : 3 / 5 ≤ hfun β 2 := by
  refine checkCover1D_sound_bounded (P := fun b' => 3 / 5 ≤ hfun b' 2)
    (B0 := 0) (B1 := S) (fun bIv hB0 hB1 hok b' hb' => ?_)
    le_rfl le_rfl certR1_1d_2_ok ⟨by norm_num [SR, S]; linarith [hβ.1], by norm_num [SR, S]; linarith [hβ.2]⟩
  dsimp only [predR1_1d_2] at hok
  cases hev : evalBoxFull (Iv.pt 200000000) bIv with
  | none => rw [hev] at hok; simp at hok
  | some res =>
    rcases res with ⟨fB, hB, pB⟩
    rw [hev] at hok; simp only [decide_eq_true_eq] at hok
    have hm := evalBoxFull_mem hev (by norm_num [Iv.pt]) hB0 hB1 (by norm_num [Iv.mem, Iv.pt, SR, S] : (Iv.pt 200000000).mem (2 : ℝ)) hb'
    exact (by rw [le_div_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast hok : (3 / 5 : ℝ) ≤ (hB.lo : ℝ) / SR).trans hm.2.1.1

theorem regI_1d_3 {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) : 4 / 5 ≤ hfun β 3 := by
  refine checkCover1D_sound_bounded (P := fun b' => 4 / 5 ≤ hfun b' 3)
    (B0 := 0) (B1 := S) (fun bIv hB0 hB1 hok b' hb' => ?_)
    le_rfl le_rfl certR1_1d_3_ok ⟨by norm_num [SR, S]; linarith [hβ.1], by norm_num [SR, S]; linarith [hβ.2]⟩
  dsimp only [predR1_1d_3] at hok
  cases hev : evalBoxFull (Iv.pt 300000000) bIv with
  | none => rw [hev] at hok; simp at hok
  | some res =>
    rcases res with ⟨fB, hB, pB⟩
    rw [hev] at hok; simp only [decide_eq_true_eq] at hok
    have hm := evalBoxFull_mem hev (by norm_num [Iv.pt]) hB0 hB1 (by norm_num [Iv.mem, Iv.pt, SR, S] : (Iv.pt 300000000).mem (3 : ℝ)) hb'
    exact (by rw [le_div_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast hok : (4 / 5 : ℝ) ≤ (hB.lo : ℝ) / SR).trans hm.2.1.1

theorem regI_1d_35 {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) : 17 / 20 ≤ hfun β (7 / 2) := by
  refine checkCover1D_sound_bounded (P := fun b' => 17 / 20 ≤ hfun b' (7 / 2))
    (B0 := 0) (B1 := S) (fun bIv hB0 hB1 hok b' hb' => ?_)
    le_rfl le_rfl certR1_1d_35_ok ⟨by norm_num [SR, S]; linarith [hβ.1], by norm_num [SR, S]; linarith [hβ.2]⟩
  dsimp only [predR1_1d_35] at hok
  cases hev : evalBoxFull (Iv.pt 350000000) bIv with
  | none => rw [hev] at hok; simp at hok
  | some res =>
    rcases res with ⟨fB, hB, pB⟩
    rw [hev] at hok; simp only [decide_eq_true_eq] at hok
    have hm := evalBoxFull_mem hev (by norm_num [Iv.pt]) hB0 hB1 (by norm_num [Iv.mem, Iv.pt, SR, S] : (Iv.pt 350000000).mem (7 / 2 : ℝ)) hb'
    exact (by rw [le_div_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast hok : (17 / 20 : ℝ) ≤ (hB.lo : ℝ) / SR).trans hm.2.1.1

theorem regI_1d_4 {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) : 113 / 121 ≤ hfun β 4 ∧ hfun β 4 ≤ 39 / 40 := by
  refine checkCover1D_sound_bounded (P := fun b' => 113 / 121 ≤ hfun b' 4 ∧ hfun b' 4 ≤ 39 / 40)
    (B0 := 0) (B1 := S) (fun bIv hB0 hB1 hok b' hb' => ?_)
    le_rfl le_rfl certR1_1d_4_ok ⟨by norm_num [SR, S]; linarith [hβ.1], by norm_num [SR, S]; linarith [hβ.2]⟩
  dsimp only [predR1_1d_4] at hok
  cases hev : evalBoxFull (Iv.pt 400000000) bIv with
  | none => rw [hev] at hok; simp at hok
  | some res =>
    rcases res with ⟨fB, hB, pB⟩
    rw [hev] at hok; simp only [decide_eq_true_eq] at hok
    have hm := evalBoxFull_mem hev (by norm_num [Iv.pt]) hB0 hB1 (by norm_num [Iv.mem, Iv.pt, SR, S] : (Iv.pt 400000000).mem (4 : ℝ)) hb'
    constructor
    · have hle : (113 / 121 : ℝ) ≤ (hB.lo : ℝ) / SR := by
        rw [le_div_iff₀ SR_pos]; norm_num [SR, S]
        have hR : ((93388430 : ℤ) : ℝ) ≤ (hB.lo : ℝ) := Int.cast_le.mpr hok.1
        norm_num at hR ⊢; linarith
      exact hle.trans hm.2.1.1
    · exact hm.2.1.2.trans (by rw [div_le_iff₀ SR_pos]; norm_num [SR, S]; exact_mod_cast hok.2)

end FSC_Compact

end

/-! ## Part 5: Truncated moment bound H4 -/
section

namespace FSC_H4

open MeasureTheory Filter Topology Real Set
open scoped Real

noncomputable def c0 : ℝ := 2 / Real.pi

noncomputable def F (β y : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-t) * Real.cos (y * t) * Real.cos ((2 * β / Real.pi) * t * Real.log t)

/-! ### Elementary helpers -/

lemma continuousWithinAt_Ici_of_tendsto_nhdsGT {f : ℝ → ℝ} {a : ℝ}
    (hright : Tendsto f (𝓝[>] a) (𝓝 (f a))) : ContinuousWithinAt f (Ici a) a := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.mp hright ε hε
  refine ⟨δ, hδ, fun x hx hxd => ?_⟩
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hpos
  · simpa using hε
  · exact h hpos hxd

lemma one_sub_cos_le_sq_div_two (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have h1 : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have := Real.cos_two_mul (x / 2)
    have h2 : 2 * (x / 2) = x := by ring
    rw [h2, Real.cos_sq'] at this
    linarith
  rw [h1]
  have hsin : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    nlinarith [sq_abs (Real.sin (x / 2)), sq_abs (x / 2), abs_nonneg (Real.sin (x / 2)), abs_nonneg (x / 2)]
  linarith

lemma one_sub_cos_nonneg (x : ℝ) : 0 ≤ 1 - Real.cos x := by
  linarith [Real.cos_le_one x]

lemma log_sq_le_rpow_neg_half {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (Real.log t) ^ 2 ≤ 16 * t ^ (-(1 / 2 : ℝ)) := by
  have hpos : 0 < t ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos ht0 _
  have hlog : Real.log (t ^ (-(1 / 4 : ℝ))) ≤ t ^ (-(1 / 4 : ℝ)) := by
    linarith [Real.log_le_sub_one_of_pos hpos]
  rw [Real.log_rpow ht0] at hlog
  have hlt : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht0.le ht1)
  have h4 : -Real.log t ≤ 4 * t ^ (-(1 / 4 : ℝ)) := by linarith
  have hsq : (-Real.log t) ^ 2 ≤ (4 * t ^ (-(1 / 4 : ℝ))) ^ 2 := by nlinarith
  have hrpow : (t ^ (-(1 / 4 : ℝ))) ^ 2 = t ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    norm_num
  nlinarith [hrpow]

lemma tendsto_mul_log_sq_zero :
    Tendsto (fun t : ℝ => t * (Real.log t) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have h0 : (0 : ℝ) ^ (1 / 2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
  have hr : Tendsto (fun t : ℝ => t ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ => t ^ (1 / 2 : ℝ)) 0 :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [h0] at h
  have h1 : Tendsto (fun t : ℝ => (16 : ℝ) * t ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa [mul_zero] using hr.const_mul (16 : ℝ)
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    positivity
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hbd := log_sq_le_rpow_neg_half ht.1 ht.2.le
    calc t * (Real.log t) ^ 2 ≤ t * (16 * t ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hbd ht.1.le
      _ = 16 * (t ^ (1 : ℝ) * t ^ (-(1 / 2 : ℝ))) := by rw [Real.rpow_one]; ring
      _ = 16 * t ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add ht.1]; norm_num

lemma integrableOn_exp_neg_Ioi : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi 0) := by
  have h := integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
  exact h.congr_fun (fun t _ => by simp) measurableSet_Ioi

lemma integrableOn_mul_exp_neg_Ioi : IntegrableOn (fun t : ℝ => t * Real.exp (-t)) (Ioi 0) := by
  have hb : IntegrableOn (fun t : ℝ => (2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul 2
  refine hb.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos ht (Real.exp_pos _))]
  have hexp : t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
  calc t * Real.exp (-t) ≤ (2 * Real.exp (t / 2)) * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = 2 * Real.exp (-(1 / 2 : ℝ) * t) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-! ### Exact `F 0 y = 1 / (1 + y^2)` -/

lemma F_zero_eq (y : ℝ) : F 0 y = 1 / (1 + y ^ 2) := by
  unfold F
  simp only [mul_zero, zero_div, zero_mul, Real.cos_zero, mul_one]
  set G : ℝ → ℝ := fun t => -(Real.cos (y * t) - y * Real.sin (y * t)) * Real.exp (-t) / (1 + y ^ 2)
  have hpos : (0 : ℝ) < 1 + y ^ 2 := by positivity
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt G (Real.exp (-t) * Real.cos (y * t)) t := by
    intro t _
    have hc : HasDerivAt (fun x => Real.cos (y * x)) (-Real.sin (y * t) * y) t := by
      simpa using (hasDerivAt_id t |>.const_mul y).cos
    have hs : HasDerivAt (fun x => y * Real.sin (y * x)) (y * (Real.cos (y * t) * y)) t := by
      simpa using ((hasDerivAt_id t |>.const_mul y).sin).const_mul y
    have he : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-t) * (-1)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have hd := ((hc.sub hs).neg.mul he).div_const (1 + y ^ 2)
    refine hd.congr_deriv ?_
    dsimp only [Pi.neg_apply, Pi.sub_apply]
    field_simp [hpos.ne']
    ring
  have hcont : ContinuousWithinAt G (Ici 0) 0 := by
    have : Continuous G := by unfold G; fun_prop
    exact this.continuousWithinAt
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-t) * Real.cos (y * t)) (Ioi 0) := by
    refine integrableOn_exp_neg_Ioi.mono' (by fun_prop) ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have htop : Tendsto G atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ => ((1 + |y|) / (1 + y ^ 2)) * Real.exp (-t)) atTop (𝓝 0) := by
      simpa [mul_zero] using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul ((1 + |y|) / (1 + y ^ 2))
    refine squeeze_zero_norm' ?_ hexp
    filter_upwards with t
    unfold G
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_pos hpos]
    have hnum : |Real.cos (y * t) - y * Real.sin (y * t)| ≤ 1 + |y| := by
      calc |Real.cos (y * t) - y * Real.sin (y * t)|
          ≤ |Real.cos (y * t)| + |y * Real.sin (y * t)| := abs_sub _ _
        _ = |Real.cos (y * t)| + |y| * |Real.sin (y * t)| := by rw [abs_mul]
        _ ≤ 1 + |y| * 1 := add_le_add (Real.abs_cos_le_one _)
            (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
        _ = 1 + |y| := by ring
    calc |Real.cos (y * t) - y * Real.sin (y * t)| * Real.exp (-t) / (1 + y ^ 2)
        ≤ (1 + |y|) * Real.exp (-t) / (1 + y ^ 2) := by gcongr
      _ = (1 + |y|) / (1 + y ^ 2) * Real.exp (-t) := by ring
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htop
  have hG0 : G 0 = -(1 / (1 + y ^ 2)) := by simp [G]; ring
  rw [hG0, zero_sub, neg_neg] at hval
  exact hval

/-! ### Normalization `∫_{Ioi 0} F β y = π / 2` -/

lemma integral_F_Icc_eq (β L : ℝ) (hL : 0 < L) :
    (∫ y in (0 : ℝ)..L, F β y) =
      ∫ t in Ioi (0 : ℝ), (Real.sin (L * t) / t) * Real.exp (-t) *
        Real.cos ((2 * β / Real.pi) * t * Real.log t) := by
  rw [intervalIntegral.integral_of_le hL.le]
  have hprod : Integrable (Function.uncurry fun y t : ℝ =>
      Real.exp (-t) * Real.cos (y * t) * Real.cos ((2 * β / Real.pi) * t * Real.log t))
      ((volume.restrict (Ioc 0 L)).prod (volume.restrict (Ioi 0))) := by
    have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 L) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hb : Integrable (Function.uncurry fun (_ : ℝ) (t : ℝ) => Real.exp (-t))
        ((volume.restrict (Ioc 0 L)).prod (volume.restrict (Ioi 0))) :=
      (h1.mul_prod integrableOn_exp_neg_Ioi).congr (Eventually.of_forall fun p => by simp [Function.uncurry])
    refine hb.mono' ?_ ?_
    · rw [Measure.prod_restrict]
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioc.prod measurableSet_Ioi)
      intro p hp
      have ht0 : p.2 ≠ 0 := ne_of_gt hp.2
      exact (by fun_prop : ContinuousAt (fun q : ℝ × ℝ =>
        Real.exp (-q.2) * Real.cos (q.1 * q.2) * Real.cos ((2 * β / Real.pi) * q.2 * Real.log q.2)) p).continuousWithinAt
    · filter_upwards with p
      simp only [Function.uncurry, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-p.2) * |Real.cos (p.1 * p.2)| * |Real.cos ((2 * β / Real.pi) * p.2 * Real.log p.2)|
          ≤ Real.exp (-p.2) * 1 * 1 := by
            gcongr; exact Real.abs_cos_le_one _; exact Real.abs_cos_le_one _
        _ = Real.exp (-p.2) := by ring
  unfold F
  rw [MeasureTheory.integral_integral_swap hprod]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  have hinner : (∫ y in Ioc (0 : ℝ) L, Real.exp (-t) * Real.cos (y * t) *
      Real.cos ((2 * β / Real.pi) * t * Real.log t)) =
      (Real.sin (L * t) / t) * Real.exp (-t) * Real.cos ((2 * β / Real.pi) * t * Real.log t) := by
    rw [← intervalIntegral.integral_of_le hL.le]
    have hre : (fun y : ℝ => Real.exp (-t) * Real.cos (y * t) *
        Real.cos ((2 * β / Real.pi) * t * Real.log t)) =
        fun y : ℝ => (Real.exp (-t) * Real.cos ((2 * β / Real.pi) * t * Real.log t)) * Real.cos (y * t) := by
      ext y; ring
    rw [hre, intervalIntegral.integral_const_mul]
    have hcos_int : (∫ y in (0 : ℝ)..L, Real.cos (y * t)) = Real.sin (L * t) / t := by
      have hd : ∀ y ∈ uIcc (0 : ℝ) L, HasDerivAt (fun x : ℝ => Real.sin (x * t) / t) (Real.cos (y * t)) y := by
        intro y _
        have h1 := ((hasDerivAt_id y).mul_const t).sin.div_const t
        refine h1.congr_deriv ?_
        simp only [id_eq]; field_simp [ht.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun y => Real.cos (y * t)).intervalIntegrable 0 L)]
      simp
    rw [hcos_int]; ring
  exact hinner

lemma tendsto_integral_F_Icc_atTop (β : ℝ) :
    Tendsto (fun L : ℝ => ∫ y in (0 : ℝ)..L, F β y) atTop (𝓝 (Real.pi / 2)) := by
  set k : ℝ := 2 * β / Real.pi
  set ψ : ℝ → ℝ := fun t => Real.exp (-t) * (1 - Real.cos (k * t * Real.log t)) / t
  set ψ' : ℝ → ℝ := fun t =>
    Real.exp (-t) * (-(1 + 1 / t) * (1 - Real.cos (k * t * Real.log t)) / t +
      Real.sin (k * t * Real.log t) * k * (Real.log t + 1) / t)
  have hψ_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt ψ (ψ' t) t := by
    intro t (ht : 0 < t)
    have hlog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht.ne'
    have hθ : HasDerivAt (fun x : ℝ => k * x * Real.log x) (k * (Real.log t + 1)) t := by
      have h1 : HasDerivAt (fun x : ℝ => k * x) k t := by simpa using (hasDerivAt_id t).const_mul k
      have h2 := h1.mul hlog
      refine h2.congr_deriv ?_
      field_simp [ht.ne']
    have h1mc : HasDerivAt (fun x : ℝ => 1 - Real.cos (k * x * Real.log x))
        (Real.sin (k * t * Real.log t) * (k * (Real.log t + 1))) t := by
      have hcos := hθ.cos
      have := (hasDerivAt_const t (1 : ℝ)).sub hcos
      refine this.congr_deriv ?_; ring
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-t) * (-1)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have hnum := hexp.mul h1mc
    have hquot := hnum.div (hasDerivAt_id t) ht.ne'
    refine hquot.congr_deriv ?_
    dsimp only [ψ', Pi.mul_apply, id_eq]
    field_simp [ht.ne']
    ring
  have hψ'_int : IntegrableOn ψ' (Ioi 0) := by
    have hI01 : IntegrableOn ψ' (Ioc 0 1) := by
      have hrpow : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Ioc 0 1) := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have hb : IntegrableOn (fun t : ℝ => (48 * k ^ 2 + 16 * k ^ 2) * t ^ (-(1 / 2 : ℝ)) + 2 * k ^ 2) (Ioc 0 1) :=
        (hrpow.const_mul _).add (integrableOn_const (by simp))
      refine hb.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
        intro t ht
        have ht0 : t ≠ 0 := ne_of_gt ht.1
        exact (by fun_prop : ContinuousAt ψ' t).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have ht0 : 0 < t := ht.1
        have ht1 : t ≤ 1 := ht.2
        have hlog2 := log_sq_le_rpow_neg_half ht0 ht1
        have hexp1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have h1mc : |1 - Real.cos (k * t * Real.log t)| ≤ (k * t * Real.log t) ^ 2 / 2 := by
          rw [abs_of_nonneg (one_sub_cos_nonneg _)]; exact one_sub_cos_le_sq_div_two _
        have hsin : |Real.sin (k * t * Real.log t)| ≤ |k * t * Real.log t| := Real.abs_sin_le_abs
        have hterm1 : |(1 + 1 / t) * (1 - Real.cos (k * t * Real.log t)) / t| ≤ k ^ 2 * (Real.log t) ^ 2 := by
          rw [abs_div, abs_mul, abs_of_pos ht0, abs_of_pos (by positivity : 0 < 1 + 1 / t)]
          have h1t : 1 + 1 / t ≤ 2 / t := by
            have h1 : 1 ≤ 1 / t := (one_le_div ht0).mpr ht1
            have h2 : 2 / t = 1 / t + 1 / t := by ring
            linarith
          calc (1 + 1 / t) * |1 - Real.cos (k * t * Real.log t)| / t
              ≤ (2 / t) * ((k * t * Real.log t) ^ 2 / 2) / t := by gcongr
            _ = k ^ 2 * (Real.log t) ^ 2 := by field_simp [ht0.ne']
        have hterm2 : |Real.sin (k * t * Real.log t) * k * (Real.log t + 1) / t| ≤
            k ^ 2 * (2 * (Real.log t) ^ 2 + 1) := by
          rw [abs_div, abs_mul, abs_mul, abs_of_pos ht0]
          have habs : |k * t * Real.log t| = |k| * t * |Real.log t| := by
            rw [abs_mul, abs_mul, abs_of_pos ht0]
          have hlp : |Real.log t + 1| ≤ |Real.log t| + 1 := (abs_add_le _ _).trans (by norm_num)
          calc |Real.sin (k * t * Real.log t)| * |k| * |Real.log t + 1| / t
              ≤ (|k| * t * |Real.log t|) * |k| * (|Real.log t| + 1) / t := by
                rw [← habs]; gcongr
            _ = k ^ 2 * ((Real.log t) ^ 2 + |Real.log t|) := by
                have hk2 : |k| ^ 2 = k ^ 2 := sq_abs k
                have hl2 : |Real.log t| * |Real.log t| = (Real.log t) ^ 2 := by rw [← sq, sq_abs]
                field_simp [ht0.ne']
                rw [hk2]; nlinarith [hl2]
            _ ≤ k ^ 2 * (2 * (Real.log t) ^ 2 + 1) := by
                have : |Real.log t| ≤ (Real.log t) ^ 2 + 1 := by nlinarith [sq_abs (Real.log t), sq_nonneg (|Real.log t| - 1)]
                nlinarith [sq_nonneg k]
        dsimp only [ψ']
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hsum : |-(1 + 1 / t) * (1 - Real.cos (k * t * Real.log t)) / t +
            Real.sin (k * t * Real.log t) * k * (Real.log t + 1) / t| ≤
            3 * k ^ 2 * (Real.log t) ^ 2 + k ^ 2 := by
          have htr := abs_add_le (-(1 + 1 / t) * (1 - Real.cos (k * t * Real.log t)) / t)
            (Real.sin (k * t * Real.log t) * k * (Real.log t + 1) / t)
          have hneg : |-(1 + 1 / t) * (1 - Real.cos (k * t * Real.log t)) / t| =
              |(1 + 1 / t) * (1 - Real.cos (k * t * Real.log t)) / t| := by
            rw [neg_mul, neg_div, abs_neg]
          linarith
        have hpos_t : (0 : ℝ) ≤ t ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg ht0.le _
        have hmul1 : Real.exp (-t) * (3 * k ^ 2 * (Real.log t) ^ 2 + k ^ 2) ≤
            1 * (3 * k ^ 2 * (Real.log t) ^ 2 + k ^ 2) :=
          mul_le_mul_of_nonneg_right hexp1 (by positivity)
        calc Real.exp (-t) * |_| ≤ 3 * k ^ 2 * (Real.log t) ^ 2 + k ^ 2 :=
              (mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le).trans (by linarith)
          _ ≤ 3 * k ^ 2 * (16 * t ^ (-(1 / 2 : ℝ))) + k ^ 2 := by gcongr
          _ ≤ (48 * k ^ 2 + 16 * k ^ 2) * t ^ (-(1 / 2 : ℝ)) + 2 * k ^ 2 := by
              nlinarith [sq_nonneg k]
    have hI1inf : IntegrableOn ψ' (Ioi 1) := by
      have hb : IntegrableOn (fun t : ℝ => (4 + |k|) * Real.exp (-t) + |k| * (t * Real.exp (-t))) (Ioi 1) :=
        ((integrableOn_exp_neg_Ioi.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul _).add
          ((integrableOn_mul_exp_neg_Ioi.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul _)
      refine hb.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        intro t ht
        have ht0 : t ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
        exact (by fun_prop : ContinuousAt ψ' t).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
        have ht0 : 0 < t := by linarith
        have h1t : 1 / t ≤ 1 := (div_le_one ht0).mpr ht.le
        have h1mc : |1 - Real.cos (k * t * Real.log t)| ≤ 2 := by
          rw [abs_of_nonneg (one_sub_cos_nonneg _)]; linarith [Real.neg_one_le_cos (k * t * Real.log t)]
        have hlog : 0 ≤ Real.log t := Real.log_nonneg ht.le
        have hlogt : Real.log t ≤ t := by linarith [Real.log_le_sub_one_of_pos ht0]
        dsimp only [ψ']
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have htr := abs_add_le (-(1 + 1 / t) * (1 - Real.cos (k * t * Real.log t)) / t)
          (Real.sin (k * t * Real.log t) * k * (Real.log t + 1) / t)
        have ht1 : |-(1 + 1 / t) * (1 - Real.cos (k * t * Real.log t)) / t| ≤ 4 := by
          rw [neg_mul, neg_div, abs_neg, abs_div, abs_mul, abs_of_pos ht0,
            abs_of_pos (by positivity : 0 < 1 + 1 / t)]
          have hnum : (1 + 1 / t) * |1 - Real.cos (k * t * Real.log t)| ≤ 2 * 2 :=
            mul_le_mul (by linarith) h1mc (abs_nonneg _) (by norm_num)
          exact (div_le_iff₀ ht0).mpr (by nlinarith)
        have ht2 : |Real.sin (k * t * Real.log t) * k * (Real.log t + 1) / t| ≤ |k| * (t + 1) := by
          rw [abs_div, abs_mul, abs_mul, abs_of_pos ht0, abs_of_pos (by linarith : 0 < Real.log t + 1)]
          have hnum : |Real.sin (k * t * Real.log t)| * |k| * (Real.log t + 1) ≤ 1 * |k| * (t + 1) := by
            gcongr; exact Real.abs_sin_le_one _
          have hle_t : |k| * (t + 1) ≤ |k| * (t + 1) * t :=
            le_mul_of_one_le_right (mul_nonneg (abs_nonneg k) (by linarith)) ht.le
          exact (div_le_iff₀ ht0).mpr (by linarith)
        calc Real.exp (-t) * |_| ≤ Real.exp (-t) * (4 + |k| * (t + 1)) :=
              mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
          _ = (4 + |k|) * Real.exp (-t) + |k| * (t * Real.exp (-t)) := by ring
    have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hunion]
    exact hI01.union hI1inf
  have hψ_int : IntegrableOn ψ (Ioi 0) := by
    have hb : IntegrableOn (fun t : ℝ => (2 + 8 * k ^ 2) * Real.exp (-t)) (Ioi 0) :=
      integrableOn_exp_neg_Ioi.const_mul _
    refine hb.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t (ht : 0 < t)
      have ht0 : t ≠ 0 := ht.ne'
      exact (by fun_prop : ContinuousAt ψ t).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      dsimp only [ψ]
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos ht,
        abs_of_nonneg (one_sub_cos_nonneg _)]
      by_cases ht1 : t ≤ 1
      · have h1mc := one_sub_cos_le_sq_div_two (k * t * Real.log t)
        have hsq := log_sq_le_rpow_neg_half ht ht1
        have hr1 : t * t ^ (-(1 / 2 : ℝ)) ≤ 1 := by
          have : t * t ^ (-(1 / 2 : ℝ)) = t ^ (1 / 2 : ℝ) := by
            calc t * t ^ (-(1 / 2 : ℝ)) = t ^ (1 : ℝ) * t ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
              _ = t ^ (1 + -(1 / 2 : ℝ)) := (Real.rpow_add ht _ _).symm
              _ = t ^ (1 / 2 : ℝ) := by norm_num
          rw [this]
          exact Real.rpow_le_one ht.le ht1 (by norm_num)
        calc Real.exp (-t) * (1 - Real.cos (k * t * Real.log t)) / t
            ≤ Real.exp (-t) * ((k * t * Real.log t) ^ 2 / 2) / t := by gcongr
          _ = Real.exp (-t) * (k ^ 2 / 2 * (t * (Real.log t) ^ 2)) := by field_simp [ht.ne']
          _ ≤ Real.exp (-t) * (k ^ 2 / 2 * (t * (16 * t ^ (-(1 / 2 : ℝ))))) := by gcongr
          _ = Real.exp (-t) * (8 * k ^ 2 * (t * t ^ (-(1 / 2 : ℝ)))) := by ring
          _ ≤ Real.exp (-t) * (8 * k ^ 2 * 1) := by gcongr
          _ ≤ (2 + 8 * k ^ 2) * Real.exp (-t) := by nlinarith [Real.exp_pos (-t)]
      · push Not at ht1
        have h1mc : 1 - Real.cos (k * t * Real.log t) ≤ 2 := by linarith [Real.neg_one_le_cos (k * t * Real.log t)]
        calc Real.exp (-t) * (1 - Real.cos (k * t * Real.log t)) / t
            ≤ Real.exp (-t) * 2 / 1 := div_le_div₀ (by positivity) (by gcongr) zero_lt_one ht1.le
          _ ≤ (2 + 8 * k ^ 2) * Real.exp (-t) := by nlinarith [Real.exp_pos (-t), sq_nonneg k]
  have hIBP : ∀ L : ℝ, 0 < L →
      |∫ t in Ioi (0 : ℝ), Real.sin (L * t) * ψ t| ≤ (1 / L) * ∫ t in Ioi (0 : ℝ), |ψ' t| := by
    intro L hL
    set G : ℝ → ℝ := fun t => if t = 0 then 0 else -(1 / L) * Real.cos (L * t) * ψ t
    have hG_deriv : ∀ t ∈ Ioi (0 : ℝ),
        HasDerivAt G (Real.sin (L * t) * ψ t - (1 / L) * Real.cos (L * t) * ψ' t) t := by
      intro t (ht : 0 < t)
      have hev : G =ᶠ[𝓝 t] fun x => -(1 / L) * Real.cos (L * x) * ψ x := by
        filter_upwards [Ioi_mem_nhds ht] with x (hx : 0 < x)
        simp [G, hx.ne']
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      have hc : HasDerivAt (fun x : ℝ => -(1 / L) * Real.cos (L * x)) (Real.sin (L * t)) t := by
        have h1 := ((hasDerivAt_id t).const_mul L).cos.const_mul (-(1 / L))
        refine h1.congr_deriv ?_
        simp only [id_eq]; field_simp [hL.ne']
      have hd := hc.mul (hψ_deriv t ht)
      refine hd.congr_deriv ?_; ring
    have hG_cont0 : ContinuousWithinAt G (Ici 0) 0 := by
      apply continuousWithinAt_Ici_of_tendsto_nhdsGT
      have hG0 : G 0 = 0 := by simp [G]
      rw [hG0]
      have hlim : Tendsto (fun t : ℝ => (k ^ 2 / (2 * L)) * (t * (Real.log t) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
        simpa [mul_zero] using tendsto_mul_log_sq_zero.const_mul (k ^ 2 / (2 * L))
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [G, if_neg ht.ne', ψ, Real.norm_eq_abs, abs_mul, abs_neg, abs_div,
        abs_of_pos hL, abs_of_pos ht, abs_of_pos (Real.exp_pos _), abs_of_nonneg (one_sub_cos_nonneg _),
        one_div, abs_inv]
      have hexp1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h1mc := one_sub_cos_le_sq_div_two (k * t * Real.log t)
      have hnn_mc : 0 ≤ 1 - Real.cos (k * t * Real.log t) := one_sub_cos_nonneg _
      have h1 : L⁻¹ * |Real.cos (L * t)| ≤ L⁻¹ := mul_le_of_le_one_right (inv_nonneg.mpr hL.le) (Real.abs_cos_le_one _)
      have h2 : Real.exp (-t) * (1 - Real.cos (k * t * Real.log t)) * t⁻¹ ≤
          1 * ((k * t * Real.log t) ^ 2 / 2) * t⁻¹ := by gcongr
      calc L⁻¹ * |Real.cos (L * t)| * (Real.exp (-t) * (1 - Real.cos (k * t * Real.log t)) * t⁻¹)
          ≤ L⁻¹ * (1 * ((k * t * Real.log t) ^ 2 / 2) * t⁻¹) :=
            mul_le_mul h1 h2 (by positivity) (inv_nonneg.mpr hL.le)
        _ = k ^ 2 / (2 * L) * (t * (Real.log t) ^ 2) := by field_simp [ht.ne', hL.ne']
    have hG_top : Tendsto G atTop (𝓝 0) := by
      have hlim : Tendsto (fun t : ℝ => (2 / L) * Real.exp (-t)) atTop (𝓝 0) := by
        simpa [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (2 / L)
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t (ht : 1 < t)
      have ht0 : 0 < t := by linarith
      simp only [G, if_neg ht0.ne', ψ, Real.norm_eq_abs, abs_mul, abs_neg, abs_div,
        abs_of_pos hL, abs_of_pos ht0, abs_of_pos (Real.exp_pos _), abs_of_nonneg (one_sub_cos_nonneg _),
        abs_one]
      have h1mc : 1 - Real.cos (k * t * Real.log t) ≤ 2 := by linarith [Real.neg_one_le_cos (k * t * Real.log t)]
      have hnn_mc : 0 ≤ 1 - Real.cos (k * t * Real.log t) := one_sub_cos_nonneg _
      have h1 : 1 / L * |Real.cos (L * t)| ≤ 1 / L := mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
      have h2 : Real.exp (-t) * (1 - Real.cos (k * t * Real.log t)) / t ≤ Real.exp (-t) * 2 / 1 :=
        div_le_div₀ (by positivity) (by gcongr) zero_lt_one ht.le
      calc 1 / L * |Real.cos (L * t)| * (Real.exp (-t) * (1 - Real.cos (k * t * Real.log t)) / t)
          ≤ 1 / L * (Real.exp (-t) * 2 / 1) := mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 2 / L * Real.exp (-t) := by ring
    have hint1 : IntegrableOn (fun t : ℝ => Real.sin (L * t) * ψ t) (Ioi 0) := by
      refine hψ_int.norm.mono' ?_ ?_
      · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hψ_int.aestronglyMeasurable
      · filter_upwards with t
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
    have hint2 : IntegrableOn (fun t : ℝ => (1 / L) * Real.cos (L * t) * ψ' t) (Ioi 0) := by
      refine (hψ'_int.norm.const_mul (1 / L)).mono' ?_ ?_
      · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hψ'_int.aestronglyMeasurable
      · filter_upwards with t
        rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / L)]
        calc 1 / L * |Real.cos (L * t)| * ‖ψ' t‖ ≤ 1 / L * 1 * ‖ψ' t‖ := by
              gcongr; exact Real.abs_cos_le_one _
          _ = 1 / L * ‖ψ' t‖ := by ring
    have hzero := integral_Ioi_of_hasDerivAt_of_tendsto hG_cont0 hG_deriv (hint1.sub hint2) hG_top
    have hG0 : G 0 = 0 := by simp [G]
    rw [hG0, sub_zero, integral_sub hint1 hint2] at hzero
    have heq : (∫ t in Ioi (0 : ℝ), Real.sin (L * t) * ψ t) =
        ∫ t in Ioi (0 : ℝ), (1 / L) * Real.cos (L * t) * ψ' t := sub_eq_zero.mp hzero
    rw [heq]
    calc |∫ t in Ioi (0 : ℝ), (1 / L) * Real.cos (L * t) * ψ' t|
        ≤ ∫ t in Ioi (0 : ℝ), |(1 / L) * Real.cos (L * t) * ψ' t| := abs_integral_le_integral_abs
      _ ≤ ∫ t in Ioi (0 : ℝ), (1 / L) * |ψ' t| := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            (hψ'_int.abs.const_mul _) ?_
          filter_upwards with t
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / L)]
          calc 1 / L * |Real.cos (L * t)| * |ψ' t| ≤ 1 / L * 1 * |ψ' t| := by
                gcongr; exact Real.abs_cos_le_one _
            _ = 1 / L * |ψ' t| := by ring
      _ = (1 / L) * ∫ t in Ioi (0 : ℝ), |ψ' t| := integral_const_mul _ _
  have hsplit : ∀ᶠ L : ℝ in atTop,
      (∫ y in (0 : ℝ)..L, F β y) = Real.arctan L - ∫ t in Ioi (0 : ℝ), Real.sin (L * t) * ψ t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    rw [integral_F_Icc_eq β L hL]
    have h0 : Real.arctan L = ∫ t in Ioi (0 : ℝ), (Real.sin (L * t) / t) * Real.exp (-t) := by
      have ha : (∫ y in (0 : ℝ)..L, F 0 y) = Real.arctan L := by
        simp_rw [F_zero_eq, one_div]
        rw [integral_inv_one_add_sq, Real.arctan_zero, sub_zero]
      rw [← ha, integral_F_Icc_eq 0 L hL]
      simp
    rw [h0]
    have hint_base : IntegrableOn (fun t : ℝ => (Real.sin (L * t) / t) * Real.exp (-t)) (Ioi 0) := by
      refine (integrableOn_exp_neg_Ioi.const_mul L).mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        intro t (ht : 0 < t)
        have ht0 : t ≠ 0 := ht.ne'
        exact (by fun_prop : ContinuousAt (fun x : ℝ => Real.sin (L * x) / x * Real.exp (-x)) t).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos ht, abs_of_pos (Real.exp_pos _)]
        have hs : |Real.sin (L * t)| ≤ L * t := by
          calc |Real.sin (L * t)| ≤ |L * t| := Real.abs_sin_le_abs
            _ = L * t := abs_of_pos (mul_pos hL ht)
        calc |Real.sin (L * t)| / t * Real.exp (-t) ≤ (L * t) / t * Real.exp (-t) := by gcongr
          _ = L * Real.exp (-t) := by field_simp [ht.ne']
    have hint_rem : IntegrableOn (fun t : ℝ => Real.sin (L * t) * ψ t) (Ioi 0) := by
      refine hψ_int.norm.mono' ?_ ?_
      · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hψ_int.aestronglyMeasurable
      · filter_upwards with t
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
    rw [← integral_sub hint_base hint_rem]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    dsimp only [ψ, k]; ring
  have hrem_zero : Tendsto (fun L : ℝ => ∫ t in Ioi (0 : ℝ), Real.sin (L * t) * ψ t) atTop (𝓝 0) := by
    have hlim : Tendsto (fun L : ℝ => (1 / L) * ∫ t in Ioi (0 : ℝ), |ψ' t|) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun L : ℝ => (1 : ℝ) / L) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa [zero_mul] using hdiv.mul_const (∫ t in Ioi (0 : ℝ), |ψ' t|)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    rw [Real.norm_eq_abs]
    exact hIBP L hL
  have hmain := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).sub hrem_zero
  rw [sub_zero] at hmain
  exact hmain.congr' (hsplit.mono fun _ h => h.symm)

lemma integral_F_Ioi_eq (β : ℝ) (hcont : Continuous (F β))
    (hnn : ∀ y, 0 ≤ y → 0 ≤ F β y) (hcap : ∀ y, 0 ≤ y → y ^ 2 * F β y ≤ 6 / 5) :
    IntegrableOn (F β) (Ioi 0) ∧ (∫ y in Ioi (0 : ℝ), F β y) = Real.pi / 2 := by
  have hint : IntegrableOn (F β) (Ioi 0) := by
    have h01 : IntegrableOn (F β) (Ioc 0 1) :=
      (hcont.intervalIntegrable 0 1).1
    have h1inf : IntegrableOn (F β) (Ioi 1) := by
      have hinv2 : IntegrableOn (fun y : ℝ => (6 / 5 : ℝ) * y ^ (-(2 : ℝ))) (Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) zero_lt_one).const_mul _
      refine hinv2.mono' hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
      have hy0 : 0 < y := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn y hy0.le)]
      have hc := hcap y hy0.le
      have hrp : y ^ (-(2 : ℝ)) = (y ^ 2)⁻¹ := by
        rw [Real.rpow_neg hy0.le]; norm_cast
      rw [hrp]
      calc F β y ≤ (6 / 5) / y ^ 2 := (le_div_iff₀ (sq_pos_of_pos hy0)).mpr (by linarith)
        _ = 6 / 5 * (y ^ 2)⁻¹ := by ring
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact h01.union h1inf
  refine ⟨hint, ?_⟩
  have hlim1 := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint tendsto_id
  have hlim2 := tendsto_integral_F_Icc_atTop β
  exact tendsto_nhds_unique hlim1 hlim2

/-! ### Triangle comparison with half-Cauchy -/

lemma triangle_bound (β s : ℝ) (hs : 0 < s) :
    (∫ y in (0 : ℝ)..s, (s - y) * F β y) ≤ s * Real.arctan s - (1 / 2) * Real.log (1 + s ^ 2) := by
  have hFub : ∀ b : ℝ, (∫ y in (0 : ℝ)..s, (s - y) * F b y) =
      ∫ t in Ioi (0 : ℝ), ((1 - Real.cos (s * t)) / t ^ 2) * Real.exp (-t) *
        Real.cos ((2 * b / Real.pi) * t * Real.log t) := by
    intro b
    rw [intervalIntegral.integral_of_le hs.le]
    have hprod : Integrable (Function.uncurry fun y t : ℝ =>
        (s - y) * (Real.exp (-t) * Real.cos (y * t) * Real.cos ((2 * b / Real.pi) * t * Real.log t)))
        ((volume.restrict (Ioc 0 s)).prod (volume.restrict (Ioi 0))) := by
      have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 s) :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      have hb : Integrable (Function.uncurry fun (_ : ℝ) (t : ℝ) => s * Real.exp (-t))
          ((volume.restrict (Ioc 0 s)).prod (volume.restrict (Ioi 0))) :=
        (h1.mul_prod (integrableOn_exp_neg_Ioi.const_mul s)).congr (Eventually.of_forall fun p => by simp [Function.uncurry])
      refine hb.mono' ?_ ?_
      · rw [Measure.prod_restrict]
        refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioc.prod measurableSet_Ioi)
        intro p hp
        have ht0 : p.2 ≠ 0 := ne_of_gt hp.2
        exact (by fun_prop : ContinuousAt (fun q : ℝ × ℝ =>
          (s - q.1) * (Real.exp (-q.2) * Real.cos (q.1 * q.2) *
            Real.cos ((2 * b / Real.pi) * q.2 * Real.log q.2))) p).continuousWithinAt
      · rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with p hp
        simp only [Function.uncurry, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_nonneg (sub_nonneg.mpr hp.1.2)]
        have hsy : s - p.1 ≤ s := by linarith [hp.1.1]
        calc (s - p.1) * (Real.exp (-p.2) * |Real.cos (p.1 * p.2)| * |Real.cos ((2 * b / Real.pi) * p.2 * Real.log p.2)|)
            ≤ s * (Real.exp (-p.2) * 1 * 1) := by
              gcongr; exact Real.abs_cos_le_one _; exact Real.abs_cos_le_one _
          _ = s * Real.exp (-p.2) := by ring
    have heq1 : (∫ y in Ioc (0 : ℝ) s, (s - y) * F b y) =
        ∫ y in Ioc (0 : ℝ) s, ∫ t in Ioi (0 : ℝ),
          (s - y) * (Real.exp (-t) * Real.cos (y * t) * Real.cos ((2 * b / Real.pi) * t * Real.log t)) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
      unfold F; rw [integral_const_mul]
    rw [heq1, MeasureTheory.integral_integral_swap hprod]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    rw [← intervalIntegral.integral_of_le hs.le]
    have hre : (fun y : ℝ => (s - y) * (Real.exp (-t) * Real.cos (y * t) *
        Real.cos ((2 * b / Real.pi) * t * Real.log t))) =
        fun y : ℝ => (Real.exp (-t) * Real.cos ((2 * b / Real.pi) * t * Real.log t)) * ((s - y) * Real.cos (y * t)) := by
      ext y; ring
    rw [hre, intervalIntegral.integral_const_mul]
    have hinner : (∫ y in (0 : ℝ)..s, (s - y) * Real.cos (y * t)) = (1 - Real.cos (s * t)) / t ^ 2 := by
      have hd : ∀ y ∈ uIcc (0 : ℝ) s,
          HasDerivAt (fun x : ℝ => ((s - x) * Real.sin (x * t) / t - Real.cos (x * t) / t ^ 2))
            ((s - y) * Real.cos (y * t)) y := by
        intro y _
        have h1 : HasDerivAt (fun x : ℝ => s - x) (-1) y := by
          have := (hasDerivAt_const y s).sub (hasDerivAt_id y)
          exact this.congr_deriv (by ring)
        have h2 : HasDerivAt (fun x : ℝ => Real.sin (x * t)) (Real.cos (y * t) * t) y := by
          simpa using ((hasDerivAt_id y).mul_const t).sin
        have h3 : HasDerivAt (fun x : ℝ => Real.cos (x * t)) (-Real.sin (y * t) * t) y := by
          simpa using ((hasDerivAt_id y).mul_const t).cos
        have hd0 := ((h1.mul h2).div_const t).sub (h3.div_const (t ^ 2))
        refine hd0.congr_deriv ?_
        field_simp [ht.ne']; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun y => (s - y) * Real.cos (y * t)).intervalIntegrable 0 s)]
      simp [sub_self]
      ring
    rw [hinner]; ring
  have hmono : (∫ y in (0 : ℝ)..s, (s - y) * F β y) ≤ ∫ y in (0 : ℝ)..s, (s - y) * F 0 y := by
    rw [hFub β, hFub 0]
    have hint0 : IntegrableOn (fun t : ℝ => ((1 - Real.cos (s * t)) / t ^ 2) * Real.exp (-t) *
        Real.cos ((2 * 0 / Real.pi) * t * Real.log t)) (Ioi 0) := by
      simp only [mul_zero, zero_div, zero_mul, Real.cos_zero, mul_one]
      refine (integrableOn_exp_neg_Ioi.const_mul (s ^ 2 / 2)).mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        intro t (ht : 0 < t)
        have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht.ne'
        exact (((continuousAt_const.sub (Real.continuous_cos.continuousAt.comp (continuousAt_const.mul continuousAt_id))).div
          (continuousAt_id.pow 2) ht2).mul (Real.continuous_exp.continuousAt.comp continuousAt_id.neg)).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (one_sub_cos_nonneg _),
          abs_of_pos (sq_pos_of_pos ht), abs_of_pos (Real.exp_pos _)]
        have h1mc := one_sub_cos_le_sq_div_two (s * t)
        calc (1 - Real.cos (s * t)) / t ^ 2 * Real.exp (-t)
            ≤ ((s * t) ^ 2 / 2) / t ^ 2 * Real.exp (-t) := by gcongr
          _ = s ^ 2 / 2 * Real.exp (-t) := by field_simp [ht.ne']
    have hintβ : IntegrableOn (fun t : ℝ => ((1 - Real.cos (s * t)) / t ^ 2) * Real.exp (-t) *
        Real.cos ((2 * β / Real.pi) * t * Real.log t)) (Ioi 0) := by
      refine (integrableOn_exp_neg_Ioi.const_mul (s ^ 2 / 2)).mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        intro t (ht : 0 < t)
        have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht.ne'
        have h1 : ContinuousAt (fun x : ℝ => (1 - Real.cos (s * x)) / x ^ 2 * Real.exp (-x)) t :=
          ((continuousAt_const.sub (Real.continuous_cos.continuousAt.comp (continuousAt_const.mul continuousAt_id))).div
            (continuousAt_id.pow 2) ht2).mul (Real.continuous_exp.continuousAt.comp continuousAt_id.neg)
        have h2 : ContinuousAt (fun x : ℝ => Real.cos ((2 * β / Real.pi) * x * Real.log x)) t :=
          Real.continuous_cos.continuousAt.comp ((continuousAt_const.mul continuousAt_id).mul (Real.continuousAt_log ht.ne'))
        exact (h1.mul h2).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_nonneg (one_sub_cos_nonneg _),
          abs_of_pos (sq_pos_of_pos ht), abs_of_pos (Real.exp_pos _)]
        have h1mc := one_sub_cos_le_sq_div_two (s * t)
        calc (1 - Real.cos (s * t)) / t ^ 2 * Real.exp (-t) * |Real.cos ((2 * β / Real.pi) * t * Real.log t)|
            ≤ ((s * t) ^ 2 / 2) / t ^ 2 * Real.exp (-t) * 1 := by
              gcongr; exact Real.abs_cos_le_one _
          _ = s ^ 2 / 2 * Real.exp (-t) := by field_simp [ht.ne']
    refine integral_mono_ae hintβ hint0 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    simp only [mul_zero, zero_div, zero_mul, Real.cos_zero, mul_one]
    have hker : 0 ≤ (1 - Real.cos (s * t)) / t ^ 2 * Real.exp (-t) :=
      mul_nonneg (div_nonneg (one_sub_cos_nonneg _) (sq_nonneg _)) (Real.exp_pos _).le
    exact mul_le_of_le_one_right hker (Real.cos_le_one _)
  have h0_eval : (∫ y in (0 : ℝ)..s, (s - y) * F 0 y) = s * Real.arctan s - (1 / 2) * Real.log (1 + s ^ 2) := by
    have hd : ∀ y ∈ uIcc (0 : ℝ) s,
        HasDerivAt (fun x : ℝ => s * Real.arctan x - (1 / 2) * Real.log (1 + x ^ 2)) ((s - y) * F 0 y) y := by
      intro y _
      have hpos : (0 : ℝ) < 1 + y ^ 2 := by positivity
      have h1 := (Real.hasDerivAt_arctan y).const_mul s
      have h2 := (((hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_pow 2 y)).log hpos.ne').const_mul (1 / 2 : ℝ)
      have hd0 := h1.sub h2
      refine hd0.congr_deriv ?_
      dsimp only [Pi.add_apply]; rw [F_zero_eq]; field_simp [hpos.ne']; ring
    have hc : Continuous (fun y : ℝ => (s - y) * F 0 y) := by
      simp_rw [F_zero_eq]
      refine Continuous.mul (by fun_prop) (continuous_const.div (by fun_prop) fun y => by positivity)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 s)]
    simp
  linarith

lemma cauchy_moment_lower {s : ℝ} (hs : 0 < s) :
    Real.log s + 1 ≤ s * (Real.pi / 2 - Real.arctan s) + (1 / 2) * Real.log (1 + s ^ 2) := by
  set g : ℝ → ℝ := fun x => x * (Real.pi / 2 - Real.arctan x) + (1 / 2) * Real.log (1 + x ^ 2) - Real.log x - 1
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g (Real.pi / 2 - Real.arctan x - 1 / x) x := by
    intro x (hx : 0 < x)
    have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
    have h1 := (hasDerivAt_id x).mul ((hasDerivAt_const x (Real.pi / 2)).sub (Real.hasDerivAt_arctan x))
    have h2 := (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_pow 2 x)).log hpos.ne').const_mul (1 / 2 : ℝ)
    have h3 := Real.hasDerivAt_log hx.ne'
    have hd := ((h1.add h2).sub h3).sub (hasDerivAt_const x (1 : ℝ))
    refine hd.congr_deriv ?_
    dsimp only [Pi.sub_apply, Pi.add_apply, id_eq]
    field_simp [hx.ne', hpos.ne']; ring
  have hanti : AntitoneOn g (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · intro x hx; exact (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx; exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : 0 < x := interior_subset hx
      rw [(hderiv x hx').deriv, sub_nonpos]
      have harc : Real.pi / 2 - Real.arctan x = Real.arctan (1 / x) := by
        rw [one_div, Real.arctan_inv_of_pos hx']
      rw [harc]
      have hmono : MonotoneOn (fun u : ℝ => u - Real.arctan u) (Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact (continuous_id.sub Real.continuous_arctan).continuousOn
        · intro u _; exact ((hasDerivAt_id u).sub (Real.hasDerivAt_arctan u)).differentiableAt.differentiableWithinAt
        · intro u _
          have hd : HasDerivAt (fun v : ℝ => v - Real.arctan v) (1 - 1 / (1 + u ^ 2)) u :=
            (hasDerivAt_id u).sub (Real.hasDerivAt_arctan u)
          rw [hd.deriv, sub_nonneg, div_le_one (by positivity)]
          nlinarith
      have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by positivity : 0 ≤ 1 / x)) (by positivity)
      simp only [Real.arctan_zero, sub_zero] at h0
      linarith
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x * (Real.pi / 2 - Real.arctan x)) atTop (𝓝 1) := by
      have hslope : Tendsto (fun u : ℝ => u⁻¹ * (Real.arctan u - Real.arctan 0)) (𝓝[>] 0) (𝓝 1) := by
        have := (Real.hasDerivAt_arctan 0).tendsto_slope_zero_right
        simpa [smul_eq_mul] using this
      have hinv : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝[>] 0) :=
        tendsto_inv_atTop_nhdsGT_zero
      refine (hslope.comp hinv).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x (hx : 0 < x)
      simp only [Function.comp_apply, Real.arctan_zero, sub_zero, inv_inv]
      rw [Real.arctan_inv_of_pos hx]
    have h2 : Tendsto (fun x : ℝ => (1 / 2) * Real.log (1 + x ^ 2) - Real.log x) atTop (𝓝 0) := by
      have hinv2 : Tendsto (fun x : ℝ => (1 / 2 : ℝ) * Real.log (1 + x ^ (-(2 : ℝ)))) atTop (𝓝 0) := by
        have h0 : Tendsto (fun x : ℝ => (1 : ℝ) + x ^ (-(2 : ℝ))) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_rpow_neg_atTop (by norm_num))
        rw [add_zero] at h0
        simpa [Real.log_one, mul_zero] using ((Real.continuousAt_log one_ne_zero).tendsto.comp h0).const_mul (1 / 2 : ℝ)
      refine hinv2.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x (hx : 0 < x)
      have hrp : x ^ (-(2 : ℝ)) = 1 / x ^ 2 := by rw [Real.rpow_neg hx.le, one_div]; norm_cast
      rw [hrp]
      have heq : 1 + 1 / x ^ 2 = (1 + x ^ 2) / x ^ 2 := by field_simp [hx.ne']; ring
      rw [heq, Real.log_div (by positivity) (by positivity), Real.log_pow]
      push_cast; ring
    have hcomb := (h1.add h2).sub (tendsto_const_nhds (x := (1 : ℝ)))
    rw [add_zero, sub_self] at hcomb
    exact hcomb.congr fun x => by dsimp only [g]; ring
  have hge : 0 ≤ g s := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop s] with x hx
    exact hanti hs (lt_of_lt_of_le hs hx) hx
  dsimp only [g] at hge
  linarith

/-! ### Exact weight loss integral `K_W ≤ 1 / 10` -/

lemma log_one_add_ge_pade {t : ℝ} (ht : 0 ≤ t) : 2 * t / (2 + t) ≤ Real.log (1 + t) := by
  have hmono : MonotoneOn (fun x : ℝ => Real.log (1 + x) - 2 * x / (2 + x)) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · refine ContinuousOn.sub ?_ ?_
      · refine ContinuousOn.log (continuousOn_const.add continuousOn_id) ?_
        intro x hx; linarith [Set.mem_Ici.mp hx]
      · refine ContinuousOn.div (continuousOn_const.mul continuousOn_id)
          (continuousOn_const.add continuousOn_id) ?_
        intro x hx; linarith [Set.mem_Ici.mp hx]
    · intro x hx
      have hx0 : 0 ≤ x := interior_subset hx
      have h1 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + x)) x :=
        (((hasDerivAt_id x).const_add 1).log (by simp only [id_eq]; linarith)).congr_deriv (by simp only [id_eq])
      have h2 : HasDerivAt (fun u : ℝ => 2 * u / (2 + u)) (4 / (2 + x) ^ 2) x :=
        (((hasDerivAt_id x).const_mul 2).div ((hasDerivAt_id x).const_add 2) (by simp only [id_eq]; linarith)).congr_deriv
          (by simp only [id_eq]; field_simp [show (2 : ℝ) + x ≠ 0 by linarith]; ring)
      exact (h1.sub h2).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := interior_subset hx
      have h1 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + x)) x :=
        (((hasDerivAt_id x).const_add 1).log (by simp only [id_eq]; linarith)).congr_deriv (by simp only [id_eq])
      have h2 : HasDerivAt (fun u : ℝ => 2 * u / (2 + u)) (4 / (2 + x) ^ 2) x :=
        (((hasDerivAt_id x).const_mul 2).div ((hasDerivAt_id x).const_add 2) (by simp only [id_eq]; linarith)).congr_deriv
          (by simp only [id_eq]; field_simp [show (2 : ℝ) + x ≠ 0 by linarith]; ring)
      have hd : HasDerivAt (fun u : ℝ => Real.log (1 + u) - 2 * u / (2 + u))
          (1 / (1 + x) - 4 / (2 + x) ^ 2) x := h1.sub h2
      rw [hd.deriv]
      have heq : 1 / (1 + x) - 4 / (2 + x) ^ 2 = x ^ 2 / ((1 + x) * (2 + x) ^ 2) := by
        field_simp [show (1 : ℝ) + x ≠ 0 by linarith, show (2 : ℝ) + x ≠ 0 by linarith]; ring
      rw [heq]; positivity
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [add_zero, Real.log_one, mul_zero, zero_div, sub_self] at h0
  linarith

lemma weight_loss_integral_le {s : ℝ} (hs : 0 < s) :
    (∫ x in ((3 - Real.sqrt 5) * s)..s, (1 - (1 - x / s) / (1 - x / s / 2) ^ 3) / x) ≤ 1 / 10 := by
  set z0 : ℝ := 3 - Real.sqrt 5
  have hsq5_lo : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq5_hi : Real.sqrt 5 < (2.237 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hz0_pos : 0 < z0 := by dsimp only [z0]; linarith
  have hz0_lt1 : z0 < 1 := by dsimp only [z0]; linarith
  set A : ℝ → ℝ := fun x =>
    let u := 1 - x / (2 * s)
    1 / (2 * u ^ 2) - 1 / u + Real.log u
  have hderiv : ∀ x ∈ uIcc (z0 * s) s,
      HasDerivAt A ((1 - (1 - x / s) / (1 - x / s / 2) ^ 3) / x) x := by
    intro x hx
    rw [uIcc_of_le (by nlinarith : z0 * s ≤ s)] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le (mul_pos hz0_pos hs) hx.1
    have h2sx : 0 < 2 * s - x := by linarith [hx.2]
    have hu_eq : 1 - x / (2 * s) = (2 * s - x) / (2 * s) := by field_simp [hs.ne']
    have hu_pos : 0 < 1 - x / (2 * s) := by rw [hu_eq]; positivity
    have hu_deriv : HasDerivAt (fun t : ℝ => 1 - t / (2 * s)) (-(1 / (2 * s))) x := by
      have := (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).div_const (2 * s))
      exact this.congr_deriv (by ring)
    have h1 : HasDerivAt (fun t : ℝ => 1 / (2 * (1 - t / (2 * s)) ^ 2))
        (1 / (2 * s * (1 - x / (2 * s)) ^ 3)) x := by
      have hpow : HasDerivAt (fun t : ℝ => 2 * (1 - t / (2 * s)) ^ 2)
          (2 * (2 * (1 - x / (2 * s)) * (-(1 / (2 * s))))) x := by
        simpa using (hu_deriv.pow 2).const_mul 2
      have hd := (hasDerivAt_const x (1 : ℝ)).div hpow (by positivity)
      refine hd.congr_deriv ?_
      field_simp [hs.ne', hu_pos.ne']; ring
    have h2 : HasDerivAt (fun t : ℝ => 1 / (1 - t / (2 * s)))
        (1 / (2 * s * (1 - x / (2 * s)) ^ 2)) x := by
      have hd := (hasDerivAt_const x (1 : ℝ)).div hu_deriv hu_pos.ne'
      refine hd.congr_deriv ?_
      field_simp [hs.ne', hu_pos.ne']; ring
    have h3 : HasDerivAt (fun t : ℝ => Real.log (1 - t / (2 * s)))
        (-(1 / (2 * s * (1 - x / (2 * s))))) x := by
      have hd := hu_deriv.log hu_pos.ne'
      refine hd.congr_deriv ?_
      field_simp [hs.ne', hu_pos.ne']
    have hd := (h1.sub h2).add h3
    refine hd.congr_deriv ?_
    have hdiv : 1 - x / s / 2 = (2 * s - x) / (2 * s) := by field_simp [hs.ne']
    rw [hdiv, hu_eq]
    field_simp [hs.ne', hx_pos.ne', h2sx.ne']
    ring
  have hcont : ContinuousOn (fun x : ℝ => (1 - (1 - x / s) / (1 - x / s / 2) ^ 3) / x) (uIcc (z0 * s) s) := by
    rw [uIcc_of_le (by nlinarith : z0 * s ≤ s)]
    refine ContinuousOn.div ?_ continuousOn_id (fun x hx => ne_of_gt (lt_of_lt_of_le (mul_pos hz0_pos hs) hx.1))
    refine continuousOn_const.sub (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_)
    have : x / s ≤ 1 := (div_le_one hs).mpr hx.2
    exact pow_ne_zero 3 (by linarith)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  set u1 : ℝ := (Real.sqrt 5 - 1) / 2
  have hu1_pos : 0 < u1 := by dsimp only [u1]; linarith
  have hu1_sq : u1 ^ 2 + u1 = 1 := by
    dsimp only [u1]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hAs : A s = Real.log (1 / 2) := by
    dsimp only [A]
    have h1 : 1 - s / (2 * s) = 1 / 2 := by field_simp [hs.ne']; ring
    rw [h1]; norm_num
  have hAz0 : A (z0 * s) = -(u1 / 2) + Real.log u1 := by
    dsimp only [A]
    have h1 : 1 - z0 * s / (2 * s) = u1 := by
      dsimp only [z0, u1]; field_simp [hs.ne']; ring
    rw [h1]
    have hrat : 1 / (2 * u1 ^ 2) - 1 / u1 = -(u1 / 2) := by
      field_simp [hu1_pos.ne']
      nlinarith [hu1_sq]
    linarith
  rw [hAs, hAz0]
  have hlog_eq : Real.log (1 / 2) - Real.log u1 = -Real.log (Real.sqrt 5 - 1) := by
    rw [← Real.log_div (by norm_num) hu1_pos.ne', ← Real.log_inv]
    congr 1
    dsimp only [u1]
    field_simp [show Real.sqrt 5 - 1 ≠ 0 by linarith]
  have hmain : Real.log (1 / 2) - (-(u1 / 2) + Real.log u1) =
      (Real.sqrt 5 - 1) / 4 - Real.log (1 + (Real.sqrt 5 - 2)) := by
    have h2 : 1 + (Real.sqrt 5 - 2) = Real.sqrt 5 - 1 := by ring
    rw [h2]; dsimp only [u1]; linarith [hlog_eq]
  rw [hmain]
  have hpade := log_one_add_ge_pade (show 0 ≤ Real.sqrt 5 - 2 by linarith)
  have hrat : 2 * (Real.sqrt 5 - 2) / (2 + (Real.sqrt 5 - 2)) ≥ (Real.sqrt 5 - 1) / 4 - 1 / 10 := by
    have hden : 0 < 2 + (Real.sqrt 5 - 2) := by linarith
    rw [ge_iff_le, le_div_iff₀ hden]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  linarith

/-! ### Modular Helpers for `H4` -/

lemma H4_weight_split (β s M_in : ℝ) (hs0 : 0 < s) (hcont : Continuous (F β))
    (hnn : ∀ y, 0 ≤ y → 0 ≤ F β y) (hM_nn : 0 ≤ M_in)
    (hM_bd : ∀ x, (3 - Real.sqrt 5) * s ≤ x → x ≤ s → x ^ 2 * F β x ≤ M_in) :
    (∫ x in (0 : ℝ)..s, x * F β x) - M_in / 10 ≤
      ∫ x in (0 : ℝ)..s, x * ((1 - x / s) / (1 - x / s / 2) ^ 3) * F β x := by
  set W : ℝ → ℝ := fun z => (1 - z) / (1 - z / 2) ^ 3
  set a : ℝ := (3 - Real.sqrt 5) * s
  have hsq5_lo : (2.236 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq5_hi : Real.sqrt 5 < (2.237 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have ha0 : 0 < a := mul_pos (by linarith) hs0
  have has : a ≤ s := by dsimp only [a]; nlinarith
  have hcontW : ContinuousOn (fun x : ℝ => W (x / s)) (Icc 0 s) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
    have : x / s ≤ 1 := (div_le_one hs0).mpr hx.2
    exact pow_ne_zero 3 (by linarith)
  have hcont1 : ContinuousOn (fun x : ℝ => x * (1 - W (x / s)) * F β x) (uIcc 0 s) := by
    rw [uIcc_of_le hs0.le]
    exact (continuousOn_id.mul (continuousOn_const.sub hcontW)).mul hcont.continuousOn
  have hcont1_int : IntervalIntegrable (fun x : ℝ => x * (1 - W (x / s)) * F β x) volume 0 s :=
    hcont1.intervalIntegrable
  have hdiff : (∫ x in (0 : ℝ)..s, x * F β x) - (∫ x in (0 : ℝ)..s, x * W (x / s) * F β x) =
      ∫ x in (0 : ℝ)..s, x * (1 - W (x / s)) * F β x := by
    have hi1 : IntervalIntegrable (fun x => x * F β x) volume 0 s :=
      (continuous_id.mul hcont).intervalIntegrable 0 s
    have hi2 : IntervalIntegrable (fun x => x * W (x / s) * F β x) volume 0 s := by
      have hEq : (fun x => x * W (x / s) * F β x) = fun x => x * F β x - x * (1 - W (x / s)) * F β x := by
        ext x; ring
      rw [hEq]; exact hi1.sub hcont1_int
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine intervalIntegral.integral_congr fun x _ => by ring
  have hpart : (∫ x in (0 : ℝ)..s, x * (1 - W (x / s)) * F β x) =
      (∫ x in (0 : ℝ)..a, x * (1 - W (x / s)) * F β x) +
      (∫ x in a..s, x * (1 - W (x / s)) * F β x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals]
    · exact hcont1_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hs0.le]; exact ⟨ha0.le, has⟩))
    · exact hcont1_int.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le hs0.le]; exact ⟨ha0.le, has⟩))
  have hpart1_le : (∫ x in (0 : ℝ)..a, x * (1 - W (x / s)) * F β x) ≤ 0 := by
    have hle := intervalIntegral.integral_mono_on ha0.le
      (hcont1_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hs0.le]; exact ⟨ha0.le, has⟩)))
      intervalIntegrable_const (f := fun x => x * (1 - W (x / s)) * F β x) (g := fun _ => (0 : ℝ)) ?_
    · simpa using hle
    · intro x hx
      have hWge : 1 ≤ W (x / s) := by
        set z : ℝ := x / s
        have hz0 : 0 ≤ z := div_nonneg hx.1 hs0.le
        have hza : z ≤ 3 - Real.sqrt 5 := (div_le_iff₀ hs0).mpr (by linarith [hx.2])
        have hz2 : 0 < 1 - z / 2 := by linarith
        have hden : 0 < (1 - z / 2) ^ 3 := pow_pos hz2 3
        rw [show W z = (1 - z) / (1 - z / 2) ^ 3 from rfl, one_le_div hden]
        have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
        have hquad : 0 ≤ z ^ 2 - 6 * z + 4 := by
          have h1 : z ≤ 3 - Real.sqrt 5 := hza
          have h2 : z ≤ 3 + Real.sqrt 5 := by linarith
          nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
        have halg : (1 - z) - (1 - z / 2) ^ 3 = (z / 8) * (z ^ 2 - 6 * z + 4) := by ring
        nlinarith [mul_nonneg (by linarith : 0 ≤ z / 8) hquad]
      have hFnn := hnn x hx.1
      nlinarith [mul_nonneg hx.1 hFnn]
  have hpart2_le : (∫ x in a..s, x * (1 - W (x / s)) * F β x) ≤ M_in / 10 := by
    have hcont_loss : ContinuousOn (fun x : ℝ => (1 - W (x / s)) / x) (uIcc a s) := by
      rw [uIcc_of_le has]
      refine ContinuousOn.div (continuousOn_const.sub (hcontW.mono (fun x hx => ⟨le_trans ha0.le hx.1, hx.2⟩)))
        continuousOn_id (fun x hx => (lt_of_lt_of_le ha0 hx.1).ne')
    have hle := intervalIntegral.integral_mono_on has
      (hcont1_int.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le hs0.le]; exact ⟨ha0.le, has⟩)))
      ((hcont_loss.intervalIntegrable (μ := volume)).const_mul M_in) ?_
    · rw [intervalIntegral.integral_const_mul] at hle
      have hloss := weight_loss_integral_le hs0
      exact hle.trans (by nlinarith)
    · intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le ha0 hx.1
      have hWle : W (x / s) ≤ 1 := by
        set z : ℝ := x / s
        have hza : 3 - Real.sqrt 5 ≤ z := (le_div_iff₀ hs0).mpr (by linarith [hx.1])
        have hz1 : z ≤ 1 := (div_le_one hs0).mpr hx.2
        have hz2 : 0 < 1 - z / 2 := by linarith
        have hden : 0 < (1 - z / 2) ^ 3 := pow_pos hz2 3
        rw [show W z = (1 - z) / (1 - z / 2) ^ 3 from rfl, div_le_one hden]
        have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
        have hquad : z ^ 2 - 6 * z + 4 ≤ 0 := by
          have h1 : 0 ≤ z - (3 - Real.sqrt 5) := by linarith
          have h2 : 0 ≤ (3 + Real.sqrt 5) - z := by linarith
          nlinarith [mul_nonneg h1 h2]
        have halg : (1 - z) - (1 - z / 2) ^ 3 = (z / 8) * (z ^ 2 - 6 * z + 4) := by ring
        nlinarith [mul_nonneg (by positivity : 0 ≤ z / 8) (neg_nonneg.mpr hquad)]
      have hM := hM_bd x hx.1 hx.2
      have h1mW : 0 ≤ 1 - W (x / s) := sub_nonneg.mpr hWle
      calc x * (1 - W (x / s)) * F β x = (1 - W (x / s)) / x * (x ^ 2 * F β x) := by
            field_simp [hx0.ne']
        _ ≤ (1 - W (x / s)) / x * M_in := mul_le_mul_of_nonneg_left hM (div_nonneg h1mW hx0.le)
        _ = M_in * ((1 - W (x / s)) / x) := by ring
  linarith

lemma H4_tail_inv {β a b M : ℝ} (ha : 0 < a) (hab : a ≤ b) (hcont : Continuous (F β))
    (hM : ∀ x, a ≤ x → x ≤ b → x ^ 2 * F β x ≤ M) :
    (∫ x in Ioc a b, F β x) ≤ M * (1 / a - 1 / b) := by
  rw [← intervalIntegral.integral_of_le hab]
  have hcont_inv : ContinuousOn (fun x : ℝ => M / x ^ 2) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact continuousOn_const.div (continuousOn_id.pow 2) (fun x hx => pow_ne_zero 2 (by linarith [hx.1]))
  have hle := intervalIntegral.integral_mono_on hab (hcont.intervalIntegrable a b) (hcont_inv.intervalIntegrable (μ := volume))
    (fun x hx => (le_div_iff₀ (sq_pos_of_pos (lt_of_lt_of_le ha hx.1))).mpr (by linarith [hM x hx.1 hx.2]))
  have heval : (∫ x in a..b, M / x ^ 2) = M * (1 / a - 1 / b) := by
    have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun t : ℝ => -M / t) (M / x ^ 2) x := by
      intro x hx
      rw [uIcc_of_le hab] at hx
      have hx0 : x ≠ 0 := by linarith [hx.1]
      have := (hasDerivAt_const x (-M)).div (hasDerivAt_id x) hx0
      refine this.congr_deriv ?_; simp only [id_eq]; field_simp [hx0]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont_inv.intervalIntegrable]
    ring
  linarith

lemma H4_tail_Ioi {β a : ℝ} (ha : 0 < a) (hF_int : IntegrableOn (F β) (Ioi 0))
    (hcap : ∀ y, 0 ≤ y → y ^ 2 * F β y ≤ 6 / 5) :
    (∫ x in Ioi a, F β x) ≤ (6 / 5) / a := by
  have hint_inv : IntegrableOn (fun x : ℝ => (6 / 5 : ℝ) / x ^ 2) (Ioi a) := by
    have h : IntegrableOn (fun x : ℝ => (6 / 5 : ℝ) * x ^ (-(2 : ℝ))) (Ioi a) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) ha).const_mul (6 / 5 : ℝ)
    refine h.congr_fun (fun x (hx : a < x) => ?_) measurableSet_Ioi
    have hx0 : 0 < x := by linarith
    dsimp only; rw [Real.rpow_neg hx0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have hle : (∫ x in Ioi a, F β x) ≤ ∫ x in Ioi a, (6 / 5 : ℝ) / x ^ 2 := by
    refine integral_mono_ae (hF_int.mono_set (Ioi_subset_Ioi ha.le)) hint_inv ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : a < x)
    have hx0 : 0 < x := by linarith
    exact (le_div_iff₀ (sq_pos_of_pos hx0)).mpr (by linarith [hcap x hx0.le])
  have heval : (∫ x in Ioi a, (6 / 5 : ℝ) / x ^ 2) = (6 / 5) / a := by
    have hderiv : ∀ x ∈ Ioi a, HasDerivAt (fun t : ℝ => -(6 / 5 : ℝ) / t) ((6 / 5 : ℝ) / x ^ 2) x := by
      intro x (hx : a < x)
      have hx0 : x ≠ 0 := by linarith
      have := (hasDerivAt_const x (-(6 / 5 : ℝ))).div (hasDerivAt_id x) hx0
      refine this.congr_deriv ?_; simp only [id_eq]; field_simp [hx0]; ring
    have hcont_a : ContinuousWithinAt (fun t : ℝ => -(6 / 5 : ℝ) / t) (Ici a) a :=
      (continuousAt_const.div continuousAt_id ha.ne').continuousWithinAt
    have htop : Tendsto (fun t : ℝ => -(6 / 5 : ℝ) / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont_a hderiv hint_inv htop
    have hneg : 0 - -(6 / 5 : ℝ) / a = (6 / 5) / a := by ring
    linarith
  linarith

lemma log_lin_concave_nonneg {a b d u v x : ℝ} (ha : 0 < a) (hu : 0 < u) (hux : u ≤ x) (hxv : x ≤ v)
    (hlu : 0 ≤ a * Real.log u + b * u + d) (hlv : 0 ≤ a * Real.log v + b * v + d) :
    0 ≤ a * Real.log x + b * x + d := by
  by_cases huv : u = v
  · have : x = u := by linarith
    rw [this]; exact hlu
  · have huv_lt : u < v := lt_of_le_of_ne (hux.trans hxv) huv
    set t : ℝ := (v - x) / (v - u)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : 0 ≤ 1 - t := by
      have : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    have hcomb : t * u + (1 - t) * v = x := by
      dsimp only [t]; field_simp [show v - u ≠ 0 by linarith]; ring
    have hlog_conc : t * Real.log u + (1 - t) * Real.log v ≤ Real.log x := by
      have hx0 : 0 < x := lt_of_lt_of_le hu hux
      have hv0 : 0 < v := hu.trans huv_lt
      have hu_le : Real.log u - Real.log x ≤ u / x - 1 := by
        rw [← Real.log_div hu.ne' hx0.ne']; exact Real.log_le_sub_one_of_pos (by positivity)
      have hv_le : Real.log v - Real.log x ≤ v / x - 1 := by
        rw [← Real.log_div hv0.ne' hx0.ne']; exact Real.log_le_sub_one_of_pos (by positivity)
      have h1 := mul_le_mul_of_nonneg_left hu_le ht0
      have h2 := mul_le_mul_of_nonneg_left hv_le ht1
      have hsum : t * (u / x - 1) + (1 - t) * (v / x - 1) = 0 := by
        have : t * (u / x - 1) + (1 - t) * (v / x - 1) = (t * u + (1 - t) * v) / x - 1 := by ring
        rw [this, hcomb, div_self hx0.ne', sub_self]
      linarith
    have hlin : t * (a * Real.log u + b * u + d) + (1 - t) * (a * Real.log v + b * v + d) ≤
        a * Real.log x + b * x + d := by
      have : t * (a * Real.log u + b * u + d) + (1 - t) * (a * Real.log v + b * v + d) =
          a * (t * Real.log u + (1 - t) * Real.log v) + b * (t * u + (1 - t) * v) + d := by ring
      rw [this, hcomb]
      nlinarith
    nlinarith [mul_nonneg ht0 hlu, mul_nonneg ht1 hlv]

lemma H4_ge4_algebra {s TF I_W : ℝ} (hs4 : 4 ≤ s)
    (hT : TF ≤ (6 / 5) / s)
    (hW : Real.log s + 1 - s * TF - (6 / 5) / 10 ≤ I_W) :
    let L0 := 1 - 2 / s ^ 2
    let D0 := if s ≤ 5 then s / 5 else 1 + Real.log (s / 5)
    0 ≤ L0 * I_W - c0 * D0 * (Real.pi / 2 - TF) := by
  have hs0 : 0 < s := by linarith
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hc0_lo : (0.6366 : ℝ) < c0 := by unfold c0; rw [lt_div_iff₀ Real.pi_pos]; linarith
  have hc0_hi : c0 < (0.6367 : ℝ) := by unfold c0; rw [div_lt_iff₀ Real.pi_pos]; linarith
  have hlog2_lo : (0.693147 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog5_lo : (3 / 2 : ℝ) < Real.log 5 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have he3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have hsq : (Real.exp (3 / 2)) ^ 2 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    have hpow : (Real.exp 1) ^ 3 < (2.72 : ℝ) ^ 3 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
    norm_num at hpow
    have hlt25 : Real.exp 3 < 25 := by linarith
    nlinarith [Real.exp_pos (3 / 2)]
  have hpi : c0 * (Real.pi / 2) = 1 := by unfold c0; field_simp [Real.pi_ne_zero]
  set L0 : ℝ := 1 - 2 / s ^ 2
  have hL0_ge : (7 / 8 : ℝ) ≤ L0 := by
    dsimp only [L0]
    have : 2 / s ^ 2 ≤ 1 / 8 := by rw [div_le_div_iff₀ (sq_pos_of_pos hs0) (by norm_num)]; nlinarith
    linarith
  dsimp only
  by_cases hs5 : s ≤ 5
  · rw [if_pos hs5]
    have hcoeff : 0 ≤ L0 * s - c0 * (s / 5) := by nlinarith
    have hmain : L0 * (Real.log s + 1 - (6 / 5) / 10) - (s / 5) -
        (L0 * s - c0 * (s / 5)) * ((6 / 5) / s) ≤ L0 * I_W - c0 * (s / 5) * (Real.pi / 2 - TF) := by
      have h1 := mul_le_mul_of_nonneg_left hW (show 0 ≤ L0 by linarith)
      have h2 := mul_le_mul_of_nonneg_left hT hcoeff
      nlinarith [hpi]
    have heq1 : (L0 * s - c0 * (s / 5)) * ((6 / 5) / s) = (6 / 5) * L0 - (6 / 25) * c0 := by
      field_simp [hs0.ne']; ring
    have hlog_ge : 2 * Real.log 2 ≤ Real.log s := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      have h := Real.log_le_log (by norm_num) hs4
      rw [this, Real.log_pow] at h; push_cast at h; exact h
    have hprod : (7 / 8) * (2 * Real.log 2 - 8 / 25) ≤ L0 * (Real.log s - 8 / 25) :=
      mul_le_mul hL0_ge (by linarith) (by linarith) (by linarith)
    nlinarith [hmain, heq1, hprod]
  · rw [if_neg hs5]
    push Not at hs5
    have hD0_pos : 0 ≤ 1 + Real.log (s / 5) := by linarith [Real.log_nonneg (show 1 ≤ s / 5 by linarith)]
    have hD0_le : 1 + Real.log (s / 5) ≤ s / 5 := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < s / 5 by positivity)]
    have hcoeff : 0 ≤ L0 * s - c0 * (1 + Real.log (s / 5)) := by nlinarith
    have hmain : L0 * (Real.log s + 1 - (6 / 5) / 10) - (1 + Real.log (s / 5)) -
        (L0 * s - c0 * (1 + Real.log (s / 5))) * ((6 / 5) / s) ≤
        L0 * I_W - c0 * (1 + Real.log (s / 5)) * (Real.pi / 2 - TF) := by
      have h1 := mul_le_mul_of_nonneg_left hW (show 0 ≤ L0 by linarith)
      have h2 := mul_le_mul_of_nonneg_left hT hcoeff
      nlinarith [hpi]
    have heq1 : (L0 * s - c0 * (1 + Real.log (s / 5))) * ((6 / 5) / s) =
        (6 / 5) * L0 - c0 * (1 + Real.log (s / 5)) * ((6 / 5) / s) := by
      field_simp [hs0.ne']
    have hdrop : 0 ≤ c0 * (1 + Real.log (s / 5)) * ((6 / 5) / s) := by positivity
    have hlog_div : Real.log (s / 5) = Real.log s - Real.log 5 := Real.log_div hs0.ne' (by norm_num)
    have hlog_sq_le : Real.log s / s ^ 2 ≤ Real.log 5 / 25 := by
      have hanti : AntitoneOn (fun x : ℝ => Real.log x / x ^ 2) (Ici 5) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici 5)
        · intro x hx
          have hx0 : x ≠ 0 := by linarith [Set.mem_Ici.mp hx]
          exact ((Real.continuousAt_log hx0).div (continuousAt_id.pow 2) (pow_ne_zero 2 hx0)).continuousWithinAt
        · intro x hx
          have hx5 : 5 ≤ x := interior_subset hx
          have hx0 : x ≠ 0 := by linarith
          exact ((Real.hasDerivAt_log hx0).div (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx0)).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx5 : 5 ≤ x := interior_subset hx
          have hx0 : 0 < x := by linarith
          have hd : HasDerivAt (fun u : ℝ => Real.log u / u ^ 2)
              ((1 - 2 * Real.log x) / x ^ 3) x :=
            ((Real.hasDerivAt_log hx0.ne').div (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx0.ne')).congr_deriv
              (by field_simp [hx0.ne']; ring)
          rw [hd.deriv]
          have hlogx : 3 / 2 < Real.log x := hlog5_lo.trans_le (Real.log_le_log (by norm_num) hx5)
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      have h := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs5.le) hs5.le
      simpa [show (5 : ℝ) ^ 2 = 25 by norm_num] using h
    have hrem : L0 * (Real.log s - 8 / 25) - (1 + Real.log (s / 5)) =
        Real.log 5 - 33 / 25 - 2 * (Real.log s / s ^ 2) + 16 / (25 * s ^ 2) := by
      dsimp only [L0]; rw [hlog_div]; field_simp [hs0.ne']; ring
    have hpos16 : 0 ≤ 16 / (25 * s ^ 2) := by positivity
    nlinarith [hmain, heq1, hdrop, hrem, hlog_sq_le, hpos16, hlog5_lo]

lemma H4_lt4_algebra {s TF I_W : ℝ} (hs2 : 2 ≤ s) (hs4 : s < 4)
    (hT : TF ≤ (39 / 40) * (1 / s - 1 / 4) + (6 / 5) / 4)
    (hW : Real.log s + 1 - s * TF - (39 / 40) / 10 ≤ I_W) :
    let L0 := if s < 3 then (3 / 5 : ℝ) else 4 / 5
    0 ≤ L0 * I_W - c0 * (s / 5) * (Real.pi / 2 - TF) := by
  have hs0 : 0 < s := by linarith
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hc0_lo : (0.6366 : ℝ) < c0 := by unfold c0; rw [lt_div_iff₀ Real.pi_pos]; linarith
  have hc0_hi : c0 < (0.6367 : ℝ) := by
    have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
    unfold c0; rw [div_lt_iff₀ Real.pi_pos]; linarith
  have hlog2_lo : (0.693147 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog3_lo : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
  have hpi : c0 * (Real.pi / 2) = 1 := by unfold c0; field_simp [Real.pi_ne_zero]
  have heq : s * ((39 / 40) * (1 / s - 1 / 4) + (6 / 5) / 4) = 39 / 40 + 9 / 160 * s := by
    field_simp [hs0.ne']; ring
  have heq2 : (s / 5) * ((39 / 40) * (1 / s - 1 / 4) + (6 / 5) / 4) = 39 / 200 + 9 / 800 * s := by
    field_simp [hs0.ne']; ring
  have hmul : (0.6366 : ℝ) * (39 / 200 + 9 / 800 * s) ≤ c0 * (39 / 200 + 9 / 800 * s) :=
    mul_le_mul_of_nonneg_right hc0_lo.le (by positivity)
  dsimp only
  by_cases hs3 : s < 3
  · rw [if_pos hs3]
    have hcoeff : 0 ≤ (3 / 5) * s - c0 * (s / 5) := by nlinarith
    have hmain : (3 / 5) * (Real.log s + 1 - (39 / 40) / 10) - (s / 5) -
        ((3 / 5) * s - c0 * (s / 5)) * ((39 / 40) * (1 / s - 1 / 4) + (6 / 5) / 4) ≤
        (3 / 5) * I_W - c0 * (s / 5) * (Real.pi / 2 - TF) := by
      have h1 : (3 / 5) * (Real.log s + 1 - s * TF - (39 / 40) / 10) ≤ (3 / 5) * I_W := by linarith
      have h2 := mul_le_mul_of_nonneg_left hT hcoeff
      nlinarith [hpi]
    have hsimp : (3 / 5) * Real.log s + (-(1 / 5) - (3 / 5) * (9 / 160) + (0.6366 : ℝ) * (9 / 800)) * s +
        ((3 / 5) * (1 - 39 / 400 - 39 / 40) + (0.6366 : ℝ) * (39 / 200)) ≤
        (3 / 5) * (Real.log s + 1 - (39 / 40) / 10) - (s / 5) -
        ((3 / 5) * s - c0 * (s / 5)) * ((39 / 40) * (1 / s - 1 / 4) + (6 / 5) / 4) := by
      nlinarith [heq, heq2, hmul]
    have hconc := log_lin_concave_nonneg (a := 3 / 5)
      (b := -(1 / 5) - (3 / 5) * (9 / 160) + (0.6366 : ℝ) * (9 / 800))
      (d := (3 / 5) * (1 - 39 / 400 - 39 / 40) + (0.6366 : ℝ) * (39 / 200))
      (by norm_num) (by norm_num : (0 : ℝ) < 2) hs2 hs3.le (by linarith) (by linarith)
    linarith
  · rw [if_neg hs3]
    push Not at hs3
    have hcoeff : 0 ≤ (4 / 5) * s - c0 * (s / 5) := by nlinarith
    have hmain : (4 / 5) * (Real.log s + 1 - (39 / 40) / 10) - (s / 5) -
        ((4 / 5) * s - c0 * (s / 5)) * ((39 / 40) * (1 / s - 1 / 4) + (6 / 5) / 4) ≤
        (4 / 5) * I_W - c0 * (s / 5) * (Real.pi / 2 - TF) := by
      have h1 : (4 / 5) * (Real.log s + 1 - s * TF - (39 / 40) / 10) ≤ (4 / 5) * I_W := by linarith
      have h2 := mul_le_mul_of_nonneg_left hT hcoeff
      nlinarith [hpi]
    have hsimp : (4 / 5) * Real.log s + (-(1 / 5) - (4 / 5) * (9 / 160) + (0.6366 : ℝ) * (9 / 800)) * s +
        ((4 / 5) * (1 - 39 / 400 - 39 / 40) + (0.6366 : ℝ) * (39 / 200)) ≤
        (4 / 5) * (Real.log s + 1 - (39 / 40) / 10) - (s / 5) -
        ((4 / 5) * s - c0 * (s / 5)) * ((39 / 40) * (1 / s - 1 / 4) + (6 / 5) / 4) := by
      nlinarith [heq, heq2, hmul]
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]; push_cast; ring
    have hconc := log_lin_concave_nonneg (a := 4 / 5)
      (b := -(1 / 5) - (4 / 5) * (9 / 160) + (0.6366 : ℝ) * (9 / 800))
      (d := (4 / 5) * (1 - 39 / 400 - 39 / 40) + (0.6366 : ℝ) * (39 / 200))
      (by norm_num) (by norm_num : (0 : ℝ) < 3) hs3 hs4.le (by linarith) (by linarith [hlog4])
    linarith

/-! ### Main `H4` Theorem -/

theorem H4_from_bounds (β : ℝ) (hcont : Continuous (F β))
    (hnn : ∀ y, 0 ≤ y → 0 ≤ F β y)
    (hcap4 : ∀ y, 0 ≤ y → y ≤ 4 → y ^ 2 * F β y ≤ 39 / 40)
    (hcap : ∀ y, 0 ≤ y → y ^ 2 * F β y ≤ 6 / 5) :
    ∀ s : ℝ, 2 ≤ s →
      let L := (2 / Real.pi) * (if s < 3 then 3 / 5 else if s < 4 then 4 / 5 else 1 - 2 / s ^ 2)
      let D := (2 / Real.pi) ^ 2 * (if s ≤ 5 then s / 5 else 1 + Real.log (s / 5))
      0 ≤ ∫ x in (0 : ℝ)..s, ((2 / Real.pi) * F β x) *
        (x * ((1 - x / s) / (1 - x / s / 2) ^ 3) * L - D) := by
  intro s hs2
  have hs0 : 0 < s := by linarith
  set L0 : ℝ := if s < 3 then 3 / 5 else if s < 4 then 4 / 5 else 1 - 2 / s ^ 2
  set D0 : ℝ := if s ≤ 5 then s / 5 else 1 + Real.log (s / 5)
  set W : ℝ → ℝ := fun z => (1 - z) / (1 - z / 2) ^ 3
  have hrewrite : (∫ x in (0 : ℝ)..s, ((2 / Real.pi) * F β x) *
      (x * ((1 - x / s) / (1 - x / s / 2) ^ 3) * (c0 * L0) - c0 ^ 2 * D0)) =
      c0 ^ 2 * (L0 * (∫ x in (0 : ℝ)..s, x * W (x / s) * F β x) -
        c0 * D0 * (∫ x in (0 : ℝ)..s, F β x)) := by
    have hcontW : ContinuousOn (fun x : ℝ => x * W (x / s) * F β x) (uIcc 0 s) := by
      rw [uIcc_of_le hs0.le]
      refine (continuousOn_id.mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_)).mul hcont.continuousOn
      have : x / s ≤ 1 := (div_le_one hs0).mpr hx.2
      exact pow_ne_zero 3 (by linarith)
    have hint1 : IntervalIntegrable (fun x => x * W (x / s) * F β x) volume 0 s :=
      hcontW.intervalIntegrable
    have hint2 : IntervalIntegrable (fun x => F β x) volume 0 s := hcont.intervalIntegrable 0 s
    have hfn : (fun x : ℝ => ((2 / Real.pi) * F β x) *
        (x * ((1 - x / s) / (1 - x / s / 2) ^ 3) * (c0 * L0) - c0 ^ 2 * D0)) =
        fun x : ℝ => c0 ^ 2 * (L0 * (x * W (x / s) * F β x) - c0 * D0 * F β x) := by
      ext x; unfold c0 W; ring
    rw [hfn, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hint1.const_mul L0) (hint2.const_mul (c0 * D0)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  change 0 ≤ ∫ x in (0 : ℝ)..s, ((2 / Real.pi) * F β x) *
    (x * ((1 - x / s) / (1 - x / s / 2) ^ 3) * (c0 * L0) - c0 ^ 2 * D0)
  rw [hrewrite]
  refine mul_nonneg (sq_nonneg c0) ?_
  obtain ⟨hF_int, hF_tot⟩ := integral_F_Ioi_eq β hcont hnn hcap
  set TF : ℝ := ∫ x in Ioi s, F β x
  have hI0s : (∫ x in (0 : ℝ)..s, F β x) = Real.pi / 2 - TF := by
    rw [intervalIntegral.integral_of_le hs0.le]
    have hunion : Ioi (0 : ℝ) = Ioc 0 s ∪ Ioi s := (Set.Ioc_union_Ioi_eq_Ioi hs0.le).symm
    have hadd := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hF_int.mono_set Ioc_subset_Ioi_self) (hF_int.mono_set (Ioi_subset_Ioi hs0.le))
    rw [← hunion, hF_tot] at hadd
    linarith
  have hxF_lb : Real.log s + 1 - s * TF ≤ ∫ x in (0 : ℝ)..s, x * F β x := by
    have hsub : (∫ x in (0 : ℝ)..s, x * F β x) =
        s * (∫ x in (0 : ℝ)..s, F β x) - ∫ x in (0 : ℝ)..s, (s - x) * F β x := by
      have hi1 : IntervalIntegrable (fun x => s * F β x) volume 0 s :=
        (continuous_const.mul hcont).intervalIntegrable 0 s
      have hi2 : IntervalIntegrable (fun x => (s - x) * F β x) volume 0 s :=
        ((continuous_const.sub continuous_id).mul hcont).intervalIntegrable 0 s
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr fun x _ => by ring
    rw [hsub, hI0s]
    linarith [triangle_bound β s hs0, cauchy_moment_lower hs0]
  by_cases hs4 : s < 4
  · have hL0 : L0 = if s < 3 then (3 / 5 : ℝ) else 4 / 5 := by
      dsimp only [L0]; split_ifs <;> linarith
    have hD0 : D0 = s / 5 := if_pos (by linarith)
    rw [hL0, hD0, hI0s]
    have hTF : TF ≤ (39 / 40) * (1 / s - 1 / 4) + (6 / 5) / 4 := by
      have hunion : Ioi s = Ioc s 4 ∪ Ioi 4 := (Set.Ioc_union_Ioi_eq_Ioi hs4.le).symm
      have hadd := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hF_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hs0.le)))
        (hF_int.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 4)))
      rw [← hunion] at hadd
      have h1 := H4_tail_inv hs0 hs4.le hcont (fun x hx1 hx2 => hcap4 x (by linarith) hx2)
      have h2 := H4_tail_Ioi (by norm_num : (0 : ℝ) < 4) hF_int hcap
      dsimp only [TF]; linarith
    have hW := H4_weight_split β s (39 / 40) hs0 hcont hnn (by norm_num) (fun x hx1 hx2 => hcap4 x (by
      have hsq5 : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      nlinarith) (by linarith))
    exact H4_lt4_algebra hs2 hs4 hTF (by linarith)
  · push Not at hs4
    have hL0 : L0 = 1 - 2 / s ^ 2 := by dsimp only [L0]; rw [if_neg (by linarith), if_neg (by linarith)]
    have hW := H4_weight_split β s (6 / 5) hs0 hcont hnn (by norm_num) (fun x hx1 _ => hcap x (by
      have hsq5 : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      nlinarith))
    have hT := H4_tail_Ioi hs0 hF_int hcap
    rw [hL0, hI0s]
    exact H4_ge4_algebra hs4 hT (by linarith)

end FSC_H4

end

/-! ## Part 6: Reduction glue (H1..H4 -> R1.H3) -/
section

-- Credit: @JasonZhu314
-- Source: https://arxiv.org/abs/2505.01739 (Section 4)
-- Source: https://arxiv.org/abs/2612.06573 (Sections 1 and 5)
-- The estimates are described in Left to Solve notes 3244615, 3244740,
-- 3244862, 3244944 and 3244977 on the original problem.
-- Here f includes the factor 2/pi. Thus y^2 f(y) equals (2/pi) h(y)
-- in those notes. None of the four hypotheses involves the weight p.

namespace FSC_Glue

open MeasureTheory

/-- Regularity, positivity, and one-sided estimates for the normalized density tail. -/
def H1 : Prop :=
  ∀ β : ℝ, β ∈ Set.Icc (-1 : ℝ) 1 → ∀ f : ℝ → ℝ,
    (∀ y : ℝ, f y = (2 / Real.pi) *
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * Real.cos (y*t) *
        Real.cos ((2*β / Real.pi)*t*Real.log t)) →
    Continuous f ∧ (∀ y, 0 ≤ y → 0 ≤ f y) ∧
      ∀ s y : ℝ, 2 ≤ s → s ≤ y →
        (2 / Real.pi) * (if s < 3 then 3/5 else if s < 4 then 4/5 else 1-2/s^2) ≤ y^2 * f y

/-- Monotonicity on short intervals and comparisons across the gaps.
The three comparisons can use barriers of 0.6, 0.85, and 0.975 for h. -/
def H2 : Prop :=
  ∀ β : ℝ, β ∈ Set.Icc (-1 : ℝ) 1 → ∀ f : ℝ → ℝ,
    (∀ y : ℝ, f y = (2 / Real.pi) *
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * Real.cos (y*t) *
        Real.cos ((2*β / Real.pi)*t*Real.log t)) →
    MonotoneOn (fun y : ℝ => y^2 * f y) (Set.Icc 0 (5/4)) ∧
      MonotoneOn (fun y : ℝ => y^2 * f y) (Set.Icc 2 8) ∧
      (∀ a : ℝ, 1/2 ≤ a → MonotoneOn (fun y : ℝ => (y-a)^2 * f y) (Set.Icc a 8)) ∧
      (∀ u v : ℝ, 0 ≤ u → u ≤ 8/9 → 5/4 ≤ v → u^2 * f u ≤ v^2 * f v) ∧
      (∀ u v : ℝ, 0 ≤ u → u ≤ 2 → 7/2 ≤ v → u^2 * f u ≤ v^2 * f v) ∧
      (∀ u v : ℝ, 0 ≤ u → u ≤ 4 → 8 ≤ v → u^2 * f u ≤ v^2 * f v)

/-- A single monotonicity test for the tail. Subtracting the explicit term
permits y^2 f(y) to decrease beyond 5. The correction is continuous at 5. -/
def H3 : Prop :=
  ∀ β : ℝ, β ∈ Set.Icc (-1 : ℝ) 1 → ∀ f : ℝ → ℝ,
    (∀ y : ℝ, f y = (2 / Real.pi) *
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * Real.cos (y*t) *
        Real.cos ((2*β / Real.pi)*t*Real.log t)) →
    MonotoneOn (fun y : ℝ => y^2 * f y - 2 * (2 / Real.pi)^2 *
      (if 5 ≤ y then 1/y * (1 + Real.log (y/5)) else 1/5)) (Set.Ici 2)

/-- A truncated moment depending on s alone. It can be bounded by comparison
of the truncated absolute first moment with that of a standard Cauchy. -/
def H4 : Prop :=
  ∀ β : ℝ, β ∈ Set.Icc (-1 : ℝ) 1 → ∀ f : ℝ → ℝ,
    (∀ y : ℝ, f y = (2 / Real.pi) *
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * Real.cos (y*t) *
        Real.cos ((2*β / Real.pi)*t*Real.log t)) →
    ∀ s : ℝ, 2 ≤ s →
      let L := (2 / Real.pi) * (if s < 3 then 3/5 else if s < 4 then 4/5 else 1-2/s^2)
      let D := (2 / Real.pi)^2 * (if s ≤ 5 then s/5 else 1 + Real.log (s/5))
      0 ≤ ∫ x in (0 : ℝ)..s, f x * (x * ((1 - x/s) / (1 - x/s/2)^3) * L - D)

lemma small_point (f : ℝ → ℝ) (hn : ∀ y, 0 ≤ y → 0 ≤ f y)
    (hb : MonotoneOn (fun y : ℝ => y^2 * f y) (Set.Icc 0 (5/4)) ∧
      MonotoneOn (fun y : ℝ => y^2 * f y) (Set.Icc 2 8) ∧
      (∀ a : ℝ, 1/2 ≤ a → MonotoneOn (fun y : ℝ => (y-a)^2 * f y) (Set.Icc a 8)) ∧
      (∀ u v : ℝ, 0 ≤ u → u ≤ 8/9 → 5/4 ≤ v → u^2 * f u ≤ v^2 * f v) ∧
      (∀ u v : ℝ, 0 ≤ u → u ≤ 2 → 7/2 ≤ v → u^2 * f u ≤ v^2 * f v) ∧
      (∀ u v : ℝ, 0 ≤ u → u ≤ 4 → 8 ≤ v → u^2 * f u ≤ v^2 * f v))
    {s p x : ℝ} (hs2 : s ≤ 2) (hp1 : p < 1)
    (hfar : 8*(1-p) < s) (hx : 0 ≤ x) (hxs : x ≤ s) :
    (s-x)*f x*f (x+(s-x)/p)/p^2 ≤ (s-x)*f x*f (x+(s-x)/(1-p))/(1-p)^2 := by
  rcases hxs.eq_or_lt with he | hlt
  · subst x
    simp
  obtain ⟨hlo, hhi, hshift, hfirst, hsecond, hlast⟩ := hb
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < 1-p := sub_pos.mpr hp1
  have hd : 0 < s-x := sub_pos.mpr hlt
  let u := x + (s-x)/p
  let v := x + (s-x)/(1-p)
  have hxu : x < u := lt_add_of_pos_right _ (div_pos hd hp0)
  have hu : 0 < u := lt_of_le_of_lt hx hxu
  have huv : u ≤ v :=
    add_le_add_right (div_le_div_of_nonneg_left hd.le hq0 (by linarith : 1-p ≤ p)) x
  have hv : 0 < v := hu.trans_le huv
  have hcap (a : ℝ) (ha : s ≤ a*p) : u ≤ a := by
    change x + (s-x)/p ≤ a
    rw [← le_sub_iff_add_le', div_le_iff₀ hp0]
    nlinarith only [ha, mul_nonneg hx hq0.le]
  have lift_bound (hab : u^2 * f u ≤ v^2 * f v) :
      (u-x)^2 * f u ≤ (v-x)^2 * f v := by
    have hcross : v * (u-x) ≤ u * (v-x) := by
      nlinarith only [mul_le_mul_of_nonneg_left huv hx]
    have hsquare := pow_le_pow_left₀
      (mul_nonneg hv.le (sub_nonneg.mpr hxu.le)) hcross 2
    refine le_of_mul_le_mul_left ?_ (show 0 < v^2 by positivity)
    calc
      _ = (v * (u-x))^2 * f u := by ring
      _ ≤ (u * (v-x))^2 * f u := mul_le_mul_of_nonneg_right hsquare (hn u hu.le)
      _ = (v-x)^2 * (u^2 * f u) := by ring
      _ ≤ (v-x)^2 * (v^2 * f v) := mul_le_mul_of_nonneg_left hab (sq_nonneg _)
      _ = _ := by ring
  have key : (u-x)^2 * f u ≤ (v-x)^2 * f v := by
    rcases le_total 8 v with hv8 | hv8
    · exact lift_bound (hlast u v hu.le (hcap 4 (by linarith)) hv8)
    rcases le_or_gt (1/2 : ℝ) x with hx2 | hx2
    · exact hshift x hx2 ⟨hxu.le, huv.trans hv8⟩ ⟨hxu.le.trans huv, hv8⟩ huv
    apply lift_bound
    rcases le_or_gt s (4/5) with hs4 | hs4
    · have hu8 : u ≤ 8/9 := hcap _ (by linarith)
      rcases le_total v (5/4) with hv5 | hv5
      · exact hlo ⟨hu.le, huv.trans hv5⟩ ⟨hv.le, hv5⟩ huv
      · exact hfirst u v hu.le hu8 hv5
    · have hv7 : 7/2 ≤ v := by
        change 7/2 ≤ x + (s-x)/(1-p)
        rw [← sub_le_iff_le_add', le_div_iff₀ hq0]
        nlinarith only [hs4, hfar, mul_le_mul_of_nonneg_right hx2.le hp0.le]
      rcases le_total u 2 with hu2 | hu2
      · exact hsecond u v hu.le hu2 hv7
      · exact hhi ⟨hu2, huv.trans hv8⟩ ⟨hu2.trans huv, hv8⟩ huv
  refine le_of_mul_le_mul_left ?_ hd
  calc
    _ = f x * ((u-x)^2 * f u) := by
      dsimp only [u]
      rw [add_sub_cancel_left, div_pow]
      ring
    _ ≤ f x * ((v-x)^2 * f v) := mul_le_mul_of_nonneg_left key (hn x hx)
    _ = _ := by
      dsimp only [v]
      rw [add_sub_cancel_left, div_pow]
      ring

lemma kernel_estimates {s p q x : ℝ} (hs : 0 < s) (hpq : q ≤ p)
    (hq : 0 < q) (hsum : p + q = 1) (hx : 0 ≤ x) (hxs : x ≤ s) :
    (x * ((1 - x/s) / (1 - x/s/2)^3) ≤
      s^2 * (s-x) * x * (s-x/2) / ((s-p*x)^2 * (s-q*x)^2)) ∧
    (s^2 * (s-x)^2 ≤ (s-p*x) * (s-q*x)^3) := by
  have hp : 0 < p := hq.trans_le hpq
  have hdiff : 0 ≤ s - x := sub_nonneg.mpr hxs
  have hmid : 0 < s - x / 2 := by linarith
  have hleft : 0 < s - p * x := by
    nlinarith [mul_le_mul_of_nonneg_left hxs hp.le, mul_pos hq hs]
  have hright : s - x / 2 ≤ s - q * x := by
    nlinarith [mul_le_mul_of_nonneg_right hpq hx]
  have hrightpos : 0 < s - q * x := hmid.trans_le hright
  have hprod : (s - p * x) * (s - q * x) = s * (s - x) + p * q * x^2 := by
    rw [show p = 1 - q by linarith]
    ring
  have hover : (s - p * x) * (s - q * x) ≤ (s - x / 2)^2 := by
    rw [hprod]
    nlinarith [sq_nonneg (p * x - q * x),
      congrArg (fun a : ℝ => (a * x)^2) hsum]
  constructor
  · calc
      _ = s^2 * (s-x) * x * (s-x/2) / ((s-x/2)^2)^2 := by
        rw [show 1 - x/s = (s-x)/s by field_simp,
          show 1 - x/s/2 = (s-x/2)/s by field_simp]
        field_simp
      _ ≤ _ := by
        rw [← mul_pow]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by positivity) hover 2)
  · have hlower : s * (s - x) ≤ (s - p * x) * (s - q * x) := by
      rw [hprod]
      exact le_add_of_nonneg_right (by positivity)
    have hsquare : s * (s - x) ≤ (s - q * x)^2 := by
      calc
        _ ≤ (s - x / 2)^2 := by nlinarith [sq_nonneg x]
        _ ≤ _ := pow_le_pow_left₀ hmid.le hright 2
    calc
      _ = (s * (s - x)) * (s * (s - x)) := by ring
      _ ≤ ((s - p * x) * (s - q * x)) * (s - q * x)^2 :=
        mul_le_mul hlower hsquare (by positivity) (by positivity)
      _ = _ := by ring

lemma secant_point {s p q x u v L D F G W : ℝ} (hs : 0 < s) (hq : 0 < q)
    (hpq : q < p) (hsum : p + q = 1) (hx : 0 ≤ x) (hxs : x ≤ s)
    (hu : u = x + (s - x) / p) (hv : v = x + (s - x) / q)
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hG : L ≤ v ^ 2 * G)
    (hsec : u ^ 2 * F - v ^ 2 * G ≤ 2 * D * (1 / u - 1 / v))
    (hk : x * W ≤ s ^ 2 * (s - x) * x * (s - x / 2) / ((s - p * x) ^ 2 * (s - q * x) ^ 2))
    (hb : s ^ 2 * (s - x) ^ 2 ≤ (s - p * x) * (s - q * x) ^ 3) :
    (2 * (p - q) / s ^ 2) * (x * W * L - D) ≤ (s - x) * G / q ^ 2 - (s - x) * F / p ^ 2 := by
  let a := s - p * x
  let b := s - q * x
  have hp : 0 < p := hq.trans hpq
  have hdiff := sub_pos.mpr hpq
  have hrem := sub_nonneg.mpr hxs
  have hmid : 0 ≤ s - x / 2 := by linarith
  have ha : 0 < a := by
    have hps : p * x ≤ p * s := mul_le_mul_of_nonneg_left hxs hp.le
    have hlt : p * s < s := mul_lt_of_lt_one_left hs (by linarith : p < 1)
    exact sub_pos.mpr (hps.trans_lt hlt)
  have hab : a ≤ b := by
    dsimp [a, b]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right hpq.le hx) s
  have hbpos : 0 < b := ha.trans_le hab
  have hav : a = q * v := by
    rw [hv, mul_add, mul_div_cancel₀ _ hq.ne']
    dsimp [a]
    linear_combination -x * hsum
  have hbu : b = p * u := by
    rw [hu, mul_add, mul_div_cancel₀ _ hp.ne']
    dsimp [b]
    linear_combination -x * hsum
  have hup : 0 < u := pos_of_mul_pos_right (hbu ▸ hbpos : 0 < p * u) hp.le
  have hvp : 0 < v := pos_of_mul_pos_right (hav ▸ ha : 0 < q * v) hq.le
  have hrec : 1 / u - 1 / v = (p - q) * (s - x) / (a * b) := by
    have hnum : p * a - q * b = (p - q) * (s - x) := by
      dsimp [a, b]
      linear_combination -(p - q) * x * hsum
    calc
      _ = p / b - q / a := by rw [hav, hbu]; field_simp
      _ = (p * a - q * b) / (a * b) := by field_simp
      _ = _ := by rw [hnum]
  let k := s ^ 2 * (s - x) * x * (s - x / 2) / (a ^ 2 * b ^ 2)
  let c := 2 * (p - q) / s ^ 2
  have hk0 : 0 ≤ k := by dsimp [k]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hcoef : (s - x) / a ^ 2 - (s - x) / b ^ 2 = c * k := by
    have hsq : b ^ 2 - a ^ 2 = 2 * (p - q) * x * (s - x / 2) := by
      dsimp [a, b]
      linear_combination -(p - q) * x ^ 2 * hsum
    calc
      _ = (s - x) * (b ^ 2 - a ^ 2) / (a ^ 2 * b ^ 2) := by field_simp
      _ = _ := by rw [hsq]; dsimp [c, k]; field_simp
  have hmain : c * (x * W * L) ≤ ((s - x) / a ^ 2 - (s - x) / b ^ 2) * (v ^ 2 * G) := by
    rw [hcoef, mul_assoc c]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hk hL).trans (mul_le_mul_of_nonneg_left hG hk0)) hc
  have herr : (s - x) / b ^ 2 * (u ^ 2 * F - v ^ 2 * G) ≤ c * D := by
    have hscale : s ^ 2 * (s - x) ^ 2 / (a * b ^ 3) ≤ 1 :=
      (div_le_one (by positivity : 0 < a * b ^ 3)).mpr hb
    calc
      _ ≤ (s - x) / b ^ 2 * (2 * D * (1 / u - 1 / v)) :=
        mul_le_mul_of_nonneg_left hsec (by positivity)
      _ = c * D * (s ^ 2 * (s - x) ^ 2 / (a * b ^ 3)) := by
        rw [hrec]
        dsimp [c]
        field_simp
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg hc hD) hscale
  have hg : (s - x) * G / q ^ 2 = (s - x) / a ^ 2 * (v ^ 2 * G) := by
    rw [hav]
    field_simp
  have hf : (s - x) * F / p ^ 2 = (s - x) / b ^ 2 * (u ^ 2 * F) := by
    rw [hbu]
    field_simp
  rw [hg, hf, mul_sub]
  exact (sub_le_sub hmain herr).trans_eq (by ring)

lemma response_integrable {f : ℝ → ℝ} (hc : Continuous f) (s r : ℝ) :
    IntervalIntegrable (fun x => (s-x)*f x*f (x+(s-x)/r)/r^2) volume 0 s := by
  apply Continuous.intervalIntegrable
  exact (((continuous_const.sub continuous_id).mul hc).mul
    (hc.comp (continuous_id.add ((continuous_const.sub continuous_id).div_const r)))).div_const _

lemma log_chord {a b s : ℝ} (hb : 0 < b) (hba : b ≤ a) (hs : 0 < s)
    (hmid : 1 ≤ s * (a+b)) :
    a*(1+Real.log (1/(5*a))) - b*(1+Real.log (1/(5*b))) ≤
      (a-b)*(1+Real.log (s/5)) := by
  have ha : 0 < a := hb.trans_le hba
  have h₁ : Real.log (1/(5*a)) - Real.log (s/5) ≤ b/a := by
    rw [← Real.log_div (by positivity) (by positivity),
      show (1/(5*a))/(s/5) = 1/(s*a) by field_simp]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    field_simp
    linarith
  have h₂ : Real.log (1/(5*a)) - Real.log (1/(5*b)) ≤ b/a - 1 := by
    rw [← Real.log_div (by positivity) (by positivity),
      show (1/(5*a))/(1/(5*b)) = b/a by field_simp]
    exact Real.log_le_sub_one_of_pos (by positivity)
  have hzero : (a-b)*(b/a) + b*(b/a - 1) = 0 := by
    field_simp
    ring
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hba),
    mul_le_mul_of_nonneg_left h₂ hb.le, hzero]

lemma log_cross {a b s : ℝ} (hb : 0 < b) (hba : b ≤ 1/5) (ha : 1/5 ≤ a)
    (hs : 0 < s) (hmid : 1 ≤ s * (a+b)) :
    1/5 - b*(1+Real.log (1/(5*b))) ≤ (a-b)*(if s ≤ 5 then s/5 else 1 + Real.log (s/5)) := by
  have hab : 0 < a + b := pos_of_mul_pos_right (zero_lt_one.trans_le hmid) hs.le
  have hdiff : 0 ≤ a - b := sub_nonneg.mpr (hba.trans ha)
  split_ifs with h
  · have hlog : 2 - 5*b ≤ 1 + Real.log (1/(5*b)) := by
      rw [one_div, Real.log_inv]
      linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 5*b)]
    have hbound : 2/5 ≤ (a+b) * (1 + Real.log (1/(5*b))) := by
      calc
        _ ≤ (1/5+b) * (2-5*b) := by
          linarith only [mul_nonneg hb.le (sub_nonneg.mpr hba)]
        _ ≤ (a+b) * (2-5*b) := mul_le_mul_of_nonneg_right
          (add_le_add_left ha b) (by linarith only [hba])
        _ ≤ _ := mul_le_mul_of_nonneg_left hlog hab.le
    apply le_of_mul_le_mul_left _ hab
    linarith only [mul_le_mul_of_nonneg_left hbound hb.le,
      mul_le_mul_of_nonneg_left hmid hdiff]
  · have hlogb : 0 ≤ Real.log (1/(5*b)) :=
      Real.log_nonneg ((one_le_div (by positivity : 0 < 5*b)).mpr (by linarith only [hba]))
    have hlogs : 0 ≤ Real.log (s/5) := Real.log_nonneg (by linarith only [h])
    linarith only [ha, mul_nonneg hb.le hlogb, mul_nonneg hdiff hlogs]

lemma tail_secant {f : ℝ → ℝ}
    (ht : MonotoneOn (fun y : ℝ => y^2 * f y - 2 * (2 / Real.pi)^2 *
      (if 5 ≤ y then 1/y * (1 + Real.log (y/5)) else 1/5)) (Set.Ici 2))
    {s u v : ℝ} (hs : 2 ≤ s) (hu : s ≤ u) (huv : u ≤ v) (hmid : 1 ≤ s/v + s/u) :
    let D := (2 / Real.pi)^2 * (if s ≤ 5 then s/5 else 1 + Real.log (s/5))
    u^2 * f u - v^2 * f v ≤ 2 * D * (1/u - 1/v) := by
  let R : ℝ := if s ≤ 5 then s/5 else 1 + Real.log (s/5)
  have hs0 : 0 < s := by linarith
  have hu0 := hs0.trans_le hu
  have hv0 := hu0.trans_le huv
  have hab := one_div_le_one_div_of_le hu0 huv
  have hmid' : 1 ≤ s * (1/u + 1/v) := by
    rw [mul_add, mul_one_div, mul_one_div, add_comm]
    exact hmid
  have hlog (y : ℝ) (hy : 0 < y) : 1/(5*(1/y)) = y/5 := by
    field_simp
  have hR : 1 + Real.log (s/5) ≤ R := by
    dsimp only [R]
    split
    · linarith [Real.log_le_sub_one_of_pos (show 0 < s/5 by positivity)]
    · exact le_rfl
  have hbound :
      (if 5 ≤ u then 1/u * (1 + Real.log (u/5)) else 1/5) -
      (if 5 ≤ v then 1/v * (1 + Real.log (v/5)) else 1/5) ≤ (1/u - 1/v)*R := by
    by_cases h : 5 ≤ u
    · rw [if_pos h, if_pos (h.trans huv)]
      have b := log_chord (one_div_pos.mpr hv0) hab hs0 hmid'
      rw [hlog u hu0, hlog v hv0] at b
      exact b.trans (mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr hab))
    rw [if_neg h]
    by_cases h' : 5 ≤ v
    · rw [if_pos h']
      have b := log_cross (one_div_pos.mpr hv0)
        (one_div_le_one_div_of_le (by norm_num) h')
        (one_div_le_one_div_of_le hu0 (le_of_not_ge h)) hs0 hmid'
      rw [hlog v hv0] at b
      exact b
    rw [if_neg h', sub_self]
    have hR0 : 0 ≤ R := by
      rw [show R = s/5 from if_pos (by linarith)]
      positivity
    exact mul_nonneg (sub_nonneg.mpr hab) hR0
  have b := ht (show 2 ≤ u from hs.trans hu) (show 2 ≤ v from (hs.trans hu).trans huv) huv
  dsimp only at b ⊢
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hbound
    (show 0 ≤ 2*(2/Real.pi)^2 by positivity)).trans_eq ?_)
  · linarith only [b]
  · unfold R
    ring

lemma inverse_points {s p q x : ℝ} (hs : 0 < s) (hq : 0 < q) (hpq : q < p)
    (hsum : p + q = 1) (hx : 0 ≤ x) (hxs : x ≤ s) :
    let u := x + (s-x)/p
    let v := x + (s-x)/q
    s ≤ u ∧ u ≤ v ∧ 1 ≤ s/v + s/u := by
  have hp := hq.trans hpq
  have hxp : s - x ≤ (s-x)/p := (le_div_iff₀ hp).mpr
    (mul_le_of_le_one_right (sub_nonneg.mpr hxs) (by linarith))
  have hu : s ≤ x + (s-x)/p := by linarith
  have huv : x + (s-x)/p ≤ x + (s-x)/q :=
    add_le_add_right (div_le_div_of_nonneg_left (sub_nonneg.mpr hxs) hq hpq.le) _
  have lower (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) (hy : 0 < x + (s-x)/r) :
      r ≤ s / (x + (s-x)/r) := by
    rw [le_div_iff₀ hy, mul_add, mul_div_cancel₀ _ hr.ne']
    linarith [mul_le_of_le_one_left hx hr1]
  exact ⟨hu, huv, by
    have h1 := lower q hq (by linarith) (hs.trans_le (hu.trans huv))
    have h2 := lower p hp (by linarith) (hs.trans_le hu)
    linarith⟩

lemma integrate_gap (f : ℝ → ℝ) (hc : Continuous f)
    {s p q L D : ℝ} (hs : 0 < s) (hpq : q < p)
    (hm : 0 ≤ ∫ x in (0 : ℝ)..s, f x * (x * ((1 - x/s) / (1 - x/s/2)^3) * L - D))
    (hpt : ∀ x ∈ Set.Icc 0 s,
      (2*(p-q)/s^2) * (f x * (x * ((1 - x/s) / (1 - x/s/2)^3) * L - D)) ≤
        (s-x)*f x*f (x+(s-x)/q)/q^2 - (s-x)*f x*f (x+(s-x)/p)/p^2) :
    (∫ x in (0 : ℝ)..s, (s-x)*f x*f (x+(s-x)/p)/p^2) ≤
      ∫ x in (0 : ℝ)..s, (s-x)*f x*f (x+(s-x)/q)/q^2 := by
  have hw : ContinuousOn (fun x : ℝ => (1 - x/s) / (1 - x/s/2)^3) (Set.Icc 0 s) := by
    refine ContinuousOn.div (continuous_const.sub (continuous_id.div_const s)).continuousOn
      (((continuous_const.sub ((continuous_id.div_const s).div_const 2)).pow 3).continuousOn) ?_
    intro x hx
    have h := (div_le_one hs).mpr hx.2
    exact pow_ne_zero 3 (by change 1 - x/s/2 ≠ 0; linarith)
  have hwt : ContinuousOn (fun x : ℝ =>
      (2*(p-q)/s^2) * (f x * (x * ((1 - x/s) / (1 - x/s/2)^3) * L - D))) (Set.Icc 0 s) :=
    continuousOn_const.mul (hc.continuousOn.mul
      (((continuousOn_id.mul hw).mul continuousOn_const).sub continuousOn_const))
  have b := intervalIntegral.integral_mono_on hs.le
    (hwt.intervalIntegrable_of_Icc hs.le) ((response_integrable hc s q).sub (response_integrable hc s p)) hpt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (response_integrable hc s q) (response_integrable hc s p)] at b
  exact sub_nonneg.mp ((mul_nonneg
    (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hpq.le)) (sq_nonneg s)) hm).trans b)

theorem main : H1 → H2 → H3 → H4 → OMA.R_finance_skewed_cauchy_diversification_order_R1.H3 := by
  intro regular barriers secants moment β hβ s hs f A hf hA p hp hregion
  obtain ⟨hc, hn, lower⟩ := regular β hβ f hf
  have hp0 : 0 < p := by linarith [hp.1]
  have hq : 0 < 1 - p := sub_pos.mpr hp.2
  have hpq : 1 - p < p := by linarith [hp.1]
  have hsum : p + (1 - p) = 1 := by ring
  rw [hA p hp0, hA (1-p) hq]
  by_cases hlarge : 2 ≤ s
  · let L : ℝ := (2 / Real.pi) * (if s < 3 then 3/5 else if s < 4 then 4/5 else 1-2/s^2)
    let D : ℝ := (2 / Real.pi)^2 * (if s ≤ 5 then s/5 else 1 + Real.log (s/5))
    have hL : 0 ≤ L := by
      dsimp only [L]
      apply mul_nonneg (by positivity)
      split
      · norm_num
      split
      · norm_num
      exact sub_nonneg.mpr ((div_le_one (by positivity : 0 < s^2)).mpr (by nlinarith))
    have hD : 0 ≤ D := by
      dsimp only [D]
      apply mul_nonneg (sq_nonneg _)
      split
      · positivity
      · exact add_nonneg zero_le_one (Real.log_nonneg (by linarith))
    apply integrate_gap f hc (L := L) (D := D) hs hpq (moment β hβ f hf s hlarge)
    intro x hx
    obtain ⟨hu, huv, hmid⟩ := inverse_points hs hq hpq hsum hx.1 hx.2
    obtain ⟨hk, hb⟩ := kernel_estimates hs hpq.le hq hsum hx.1 hx.2
    have hsec := tail_secant (secants β hβ f hf) hlarge hu huv hmid
    have hG := lower s _ hlarge (hu.trans huv)
    have hraw := secant_point hs hq hpq hsum hx.1 hx.2 rfl rfl hL hD hG hsec hk hb
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hraw (hn x hx.1)).trans_eq ?_)
    · ring
    · ring
  · apply intervalIntegral.integral_mono_on hs.le (response_integrable hc s p)
      (response_integrable hc s (1-p))
    intro x hx
    exact small_point f hn (barriers β hβ f hf) (le_of_not_ge hlarge) hp.2
      (hregion.resolve_left hlarge) hx.1 hx.2

end FSC_Glue

end

/-! ## Part 7: Final assembly -/
section

namespace FSC_Assembly

open MeasureTheory Filter Topology Real Set
open scoped Real
open FSC

lemma region_III_bounds {β y : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) (hy : 11 ≤ y) :
    1 - 2 / y ^ 2 ≤ hfun β y ∧ hfun β y ≤ 6 / 5 ∧
    -(2 * (2 / Real.pi) * Real.log (y / 5)) ≤ y ^ 3 * Phi β y := by
  have hy0 : 0 < y := by linarith
  have hF_shift : |F β y - ∫ r in (0 : ℝ)..(3 / 2), Real.exp (-y * r) * FSC_Tail.Vfun β r| ≤
      FSC_Tail.CF (3 / 2) * Real.exp (-y * (3 / 2)) := by
    have hcs := F_contour_shift hβ.1 hβ.2 hy0 (by norm_num : (1 : ℝ) ≤ 3 / 2)
    have hhb := F_horiz_bound (y := y) hβ.1 hβ.2 (by norm_num : (1 : ℝ) ≤ 3 / 2)
    have hsub : F β y - ∫ r in (0 : ℝ)..(3 / 2), Real.exp (-y * r) * FSC_Tail.Vfun β r =
        (∫ u in Ioi (0 : ℝ), gC β y (u + (3 / 2 : ℝ) * Complex.I)).re := by
      change F β y - ∫ r in (0 : ℝ)..(3 / 2), Real.exp (-y * r) * Vfun β r = _
      linarith
    rw [hsub]; exact hhb
  have hF'_shift : |F' β y - ∫ r in (0 : ℝ)..(3 / 2), (-r) * (Real.exp (-y * r) * FSC_Tail.Vfun β r)| ≤
      FSC_Tail.CFp (3 / 2) * Real.exp (-y * (3 / 2)) := by
    have hcs := F'_contour_shift hβ.1 hβ.2 hy0 (by norm_num : (1 : ℝ) ≤ 3 / 2)
    have hhb := F'_horiz_bound (y := y) hβ.1 hβ.2 (by norm_num : (1 : ℝ) ≤ 3 / 2)
    have hsub : F' β y - ∫ r in (0 : ℝ)..(3 / 2), (-r) * (Real.exp (-y * r) * FSC_Tail.Vfun β r) =
        (∫ u in Ioi (0 : ℝ), gC' β y (u + (3 / 2 : ℝ) * Complex.I)).re := by
      change F' β y - ∫ r in (0 : ℝ)..(3 / 2), (-r) * (Real.exp (-y * r) * Vfun β r) = _
      linarith
    rw [hsub]; exact hhb
  have hI2 := FSC_Interval.I_gamma_2_bounds
  have hJ3 := FSC_Interval.J_gamma_3_le
  refine ⟨?_, ?_, ?_⟩
  · exact FSC_Tail.region_III_partA hβ.1 hβ.2 hy (F β y) hF_shift hI2.2
  · exact FSC_Tail.region_III_partB hβ.1 hβ.2 hy (F β y) hF_shift hI2.1 hJ3
  · exact FSC_Tail.region_III_partC hβ.1 hβ.2 hy (F β y) (F' β y) hF_shift hF'_shift hI2.1 hI2.2 hJ3

lemma hfun_mono_0_54 {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) :
    MonotoneOn (hfun β) (Icc 0 (5 / 4)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (5 / 4))
    (fun y _ => (hasDerivAt_hfun β y).continuousAt.continuousWithinAt)
    (fun y _ => (hasDerivAt_hfun β y).differentiableAt.differentiableWithinAt) ?_
  intro y hy
  rw [interior_Icc] at hy
  rw [(hasDerivAt_hfun β y).deriv]
  exact mul_nonneg hy.1.le (FSC_Compact.regI_0_54 ⟨hy.1.le, hy.2.le⟩ hβ).2

lemma hfun_mono_2_8 {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) :
    MonotoneOn (hfun β) (Icc 2 8) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 2 8)
    (fun y _ => (hasDerivAt_hfun β y).continuousAt.continuousWithinAt)
    (fun y _ => (hasDerivAt_hfun β y).differentiableAt.differentiableWithinAt) ?_
  intro y hy
  rw [interior_Icc] at hy
  rw [(hasDerivAt_hfun β y).deriv]
  refine mul_nonneg (by linarith [hy.1]) ?_
  rcases le_total y (13 / 4 : ℝ) with h | h
  · exact FSC_Compact.regI_2_325 ⟨hy.1.le, h⟩ hβ
  · exact FSC_Compact.regII_325_8 hβ ⟨h, hy.2.le⟩

lemma F_nonneg_of_Icc01 {β y : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) (hy : 0 ≤ y) : 0 ≤ F β y := by
  rcases le_total y (5 / 4 : ℝ) with h1 | h1
  · exact (FSC_Compact.regI_0_54 ⟨hy, h1⟩ hβ).1
  · rcases le_total y (2 : ℝ) with h2 | h2
    · exact (FSC_Compact.regI_54_2 ⟨h1, h2⟩ hβ).1
    · have hy2 : 0 < y ^ 2 := by positivity
      suffices h : 0 ≤ hfun β y by
        unfold hfun at h; nlinarith
      rcases le_total y (8 : ℝ) with h3 | h3
      · have hle := hfun_mono_2_8 hβ ⟨le_rfl, by norm_num⟩ ⟨h2, h3⟩ h2
        linarith [FSC_Compact.regI_1d_2 hβ]
      · rcases le_total y (11 : ℝ) with h4 | h4
        · linarith [(FSC_Compact.regII_8_11 hβ ⟨h3, h4⟩).1]
        · have h3A := (region_III_bounds hβ h4).1
          have : (2 : ℝ) / y ^ 2 ≤ 2 / 11 ^ 2 := by
            gcongr
          linarith

lemma hfun_lower_ge2 {β s y : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) (hs : 2 ≤ s) (hsy : s ≤ y) :
    (if s < 3 then (3 / 5 : ℝ) else if s < 4 then 4 / 5 else 1 - 2 / s ^ 2) ≤ hfun β y := by
  have hge8 : ∀ z : ℝ, 8 ≤ z → 39 / 40 ≤ hfun β z ∧ 1 - 2 / z ^ 2 ≤ hfun β z := by
    intro z hz
    rcases le_total z 11 with h11 | h11
    · have h := FSC_Compact.regII_8_11 hβ ⟨hz, h11⟩
      exact ⟨h.1, h.2.1⟩
    · have h := (region_III_bounds hβ h11).1
      have hsq : (2 : ℝ) / z ^ 2 ≤ 2 / 11 ^ 2 := by gcongr
      exact ⟨by linarith, h⟩
  split_ifs with hs3 hs4
  · rcases le_total y 8 with hy8 | hy8
    · exact (FSC_Compact.regI_1d_2 hβ).trans (hfun_mono_2_8 hβ ⟨le_rfl, by norm_num⟩ ⟨by linarith, hy8⟩ (by linarith))
    · linarith [(hge8 y hy8).1]
  · push Not at hs3
    rcases le_total y 8 with hy8 | hy8
    · exact (FSC_Compact.regI_1d_3 hβ).trans (hfun_mono_2_8 hβ ⟨by norm_num, by norm_num⟩ ⟨by linarith, hy8⟩ (by linarith))
    · linarith [(hge8 y hy8).1]
  · push Not at hs3 hs4
    rcases le_total y 8 with hy8 | hy8
    · refine le_trans ?_ (hfun_mono_2_8 hβ ⟨by linarith, by linarith⟩ ⟨by linarith, hy8⟩ hsy)
      rcases le_total s (11 / 2 : ℝ) with hs55 | hs55
      · have h1 : 1 - 2 / s ^ 2 ≤ 113 / 121 := by
          have : (2 : ℝ) / (11 / 2 : ℝ) ^ 2 ≤ 2 / s ^ 2 := by gcongr
          linarith
        exact h1.trans ((FSC_Compact.regI_1d_4 hβ).1.trans
          (hfun_mono_2_8 hβ ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ hs4))
      · rcases le_total s 7 with hs7 | hs7
        · have h1 : 1 - 2 / s ^ 2 ≤ 47 / 49 := by
            have : (2 : ℝ) / (7 : ℝ) ^ 2 ≤ 2 / s ^ 2 := by gcongr
            linarith
          exact h1.trans ((FSC_Compact.regII_1d_55 hβ).trans
            (hfun_mono_2_8 hβ ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ hs55))
        · have h1 : 1 - 2 / s ^ 2 ≤ 31 / 32 := by
            have : (2 : ℝ) / (8 : ℝ) ^ 2 ≤ 2 / s ^ 2 := by gcongr; linarith
            linarith
          exact h1.trans ((FSC_Compact.regII_1d_70 hβ).trans
            (hfun_mono_2_8 hβ ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ hs7))
    · have h1 : 1 - 2 / s ^ 2 ≤ 1 - 2 / y ^ 2 := by
        have : (2 : ℝ) / y ^ 2 ≤ 2 / s ^ 2 := by gcongr
        linarith
      exact h1.trans (hge8 y hy8).2

lemma hfun_le_39_40 {β y : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) (hy0 : 0 ≤ y) (hy4 : y ≤ 4) :
    hfun β y ≤ 39 / 40 := by
  rcases le_total y (5 / 4 : ℝ) with h1 | h1
  · have h := hfun_mono_0_54 hβ ⟨hy0, h1⟩ ⟨by norm_num, le_rfl⟩ h1
    linarith [FSC_Compact.regI_1d_54 hβ]
  · rcases le_total y 2 with h2 | h2
    · linarith [(FSC_Compact.regI_54_2 ⟨h1, h2⟩ hβ).2.2.1]
    · have h := hfun_mono_2_8 hβ ⟨h2, by linarith⟩ ⟨by norm_num, by norm_num⟩ hy4
      exact h.trans (FSC_Compact.regI_1d_4 hβ).2

lemma hfun_le_6_5 {β y : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) (hy0 : 0 ≤ y) :
    hfun β y ≤ 6 / 5 := by
  rcases le_total y 4 with h4 | h4
  · linarith [hfun_le_39_40 hβ hy0 h4]
  · rcases le_total y 8 with h8 | h8
    · have h := hfun_mono_2_8 hβ ⟨by linarith, h8⟩ ⟨by norm_num, le_rfl⟩ h8
      exact h.trans (FSC_Compact.regII_8_11 hβ ⟨le_rfl, by norm_num⟩).2.2.1
    · rcases le_total y 11 with h11 | h11
      · exact (FSC_Compact.regII_8_11 hβ ⟨h8, h11⟩).2.2.1
      · exact (region_III_bounds hβ h11).2.1

lemma shifted_mono_of_Icc01 {β a : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) (ha : 1 / 2 ≤ a) :
    MonotoneOn (fun y : ℝ => (y - a) ^ 2 * F β y) (Icc a 8) := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => (y - a) ^ 2 * F β y)
      ((y - a) * (2 * F β y + (y - a) * F' β y)) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => (y - a) ^ 2) (2 * (y - a)) y := by
      have h := (((hasDerivAt_id y).sub_const a).pow 2)
      exact h.congr_deriv (by simp only [id_eq]; ring)
    have h2 := h1.mul (hasDerivAt_F β y)
    exact h2.congr_deriv (by ring)
  refine monotoneOn_of_deriv_nonneg (convex_Icc a 8)
    (fun y _ => (hd y).continuousAt.continuousWithinAt)
    (fun y _ => (hd y).differentiableAt.differentiableWithinAt) ?_
  intro y hy
  rw [interior_Icc] at hy
  rw [(hd y).deriv]
  have hy0 : 0 < y := by linarith [hy.1]
  have hya : 0 ≤ y - a := by linarith [hy.1]
  refine mul_nonneg hya ?_
  suffices hnum : 0 ≤ 2 * a * F β y + (y - a) * Phi β y by
    have hmul : y * (2 * F β y + (y - a) * F' β y) = 2 * a * F β y + (y - a) * Phi β y := by
      unfold Phi; ring
    nlinarith
  have hFnn : 0 ≤ F β y := F_nonneg_of_Icc01 hβ hy0.le
  rcases le_total y (5 / 4 : ℝ) with h1 | h1
  · have hP := (FSC_Compact.regI_0_54 ⟨hy0.le, h1⟩ hβ).2
    nlinarith
  · rcases le_total y 2 with h2 | h2
    · have hcomb := (FSC_Compact.regI_54_2 ⟨h1, h2⟩ hβ).2.2.2
      rcases le_total 0 (Phi β y) with hP | hP
      · nlinarith
      · nlinarith
    · have hP : 0 ≤ Phi β y := by
        rcases le_total y (13 / 4 : ℝ) with h3 | h3
        · exact FSC_Compact.regI_2_325 ⟨h2, h3⟩ hβ
        · exact FSC_Compact.regII_325_8 hβ ⟨h3, hy.2.le⟩
      nlinarith

lemma H3_mono_of_Icc01 {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) :
    MonotoneOn (fun y : ℝ => hfun β y - 2 * (2 / Real.pi) *
      (if 5 ≤ y then 1 / y * (1 + Real.log (y / 5)) else 1 / 5)) (Ici 2) := by
  set G : ℝ → ℝ := fun y => hfun β y - 2 * (2 / Real.pi) *
      (if 5 ≤ y then 1 / y * (1 + Real.log (y / 5)) else 1 / 5)
  set G_hi : ℝ → ℝ := fun y => hfun β y - 2 * (2 / Real.pi) * (1 / y * (1 + Real.log (y / 5)))
  have hG_eq_hi : ∀ y, 5 ≤ y → G y = G_hi y := fun y hy => by simp only [G, G_hi, if_pos hy]
  have hG5 : G 5 = hfun β 5 - 2 * (2 / Real.pi) * (1 / 5) := by
    simp only [G, if_pos le_rfl, div_self (by norm_num : (5 : ℝ) ≠ 0), Real.log_one, add_zero, mul_one]
  have hG_lo : MonotoneOn G (Icc 2 5) := by
    intro x hx y hy hxy
    have hxG : G x = hfun β x - 2 * (2 / Real.pi) * (1 / 5) := by
      rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · exact hG5
      · simp only [G, if_neg (not_le.mpr hlt)]
    have hyG : G y = hfun β y - 2 * (2 / Real.pi) * (1 / 5) := by
      rcases eq_or_lt_of_le hy.2 with rfl | hlt
      · exact hG5
      · simp only [G, if_neg (not_le.mpr hlt)]
    rw [hxG, hyG]
    have hm := hfun_mono_2_8 hβ ⟨hx.1, by linarith [hx.2]⟩ ⟨hy.1, by linarith [hy.2]⟩ hxy
    linarith
  have hG_hi_mono : MonotoneOn G_hi (Ici 5) := by
    have hd : ∀ y : ℝ, 5 ≤ y → HasDerivAt G_hi
        ((y ^ 3 * Phi β y + 2 * (2 / Real.pi) * Real.log (y / 5)) / y ^ 2) y := by
      intro y hy
      have hy0 : y ≠ 0 := by linarith
      have hy5 : y / 5 ≠ 0 := by positivity
      have hlog : HasDerivAt (fun t : ℝ => 1 + Real.log (t / 5)) (1 / y) y := by
        have h1 : HasDerivAt (fun t : ℝ => t / 5) (1 / 5) y := (hasDerivAt_id y).div_const 5
        have h2 := h1.log hy5
        have h3 := (hasDerivAt_const y (1 : ℝ)).add h2
        exact h3.congr_deriv (by field_simp [hy0]; ring)
      have hdiv : HasDerivAt (fun t : ℝ => 1 / t * (1 + Real.log (t / 5)))
          (-Real.log (y / 5) / y ^ 2) y := by
        have heq : (fun t : ℝ => 1 / t * (1 + Real.log (t / 5))) =
            fun t : ℝ => (1 + Real.log (t / 5)) / t := by ext t; ring
        rw [heq]
        have hq := hlog.div (hasDerivAt_id y) hy0
        exact hq.congr_deriv (by simp only [id_eq]; field_simp [hy0]; ring)
      have hsub := (hasDerivAt_hfun β y).sub (hdiv.const_mul (2 * (2 / Real.pi)))
      exact hsub.congr_deriv (by field_simp [hy0]; ring)
    refine monotoneOn_of_deriv_nonneg (convex_Ici 5)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    rw [interior_Ici] at hy
    have hy5 : 5 < y := hy
    rw [(hd y hy5.le).deriv]
    refine div_nonneg ?_ (sq_nonneg y)
    rcases le_total y 8 with hy8 | hy8
    · have hP := FSC_Compact.regII_325_8 hβ ⟨by linarith, hy8⟩
      have hlog : 0 ≤ Real.log (y / 5) := Real.log_nonneg (by linarith)
      have hpi : 0 < 2 / Real.pi := by positivity
      have hy3 : 0 ≤ y ^ 3 := by positivity
      nlinarith
    · rcases le_total y 11 with hy11 | hy11
      · linarith [(FSC_Compact.regII_8_11 hβ ⟨hy8, hy11⟩).2.2.2]
      · linarith [(region_III_bounds hβ hy11).2.2]
  intro x hx y hy hxy
  rcases le_total x 5 with hx5 | hx5
  · rcases le_total y 5 with hy5 | hy5
    · exact hG_lo ⟨hx, hx5⟩ ⟨hy, hy5⟩ hxy
    · exact (hG_lo ⟨hx, hx5⟩ ⟨by norm_num, le_rfl⟩ hx5).trans
        (by rw [hG_eq_hi 5 le_rfl, hG_eq_hi y hy5]; exact hG_hi_mono (le_rfl : (5 : ℝ) ≤ 5) hy5 hy5)
  · rw [hG_eq_hi x hx5, hG_eq_hi y (hx5.trans hxy)]
    exact hG_hi_mono hx5 (hx5.trans hxy) hxy

lemma reduce_beta_nonneg {P : ℝ → Prop} (heven : ∀ β, P (-β) ↔ P β)
    (h01 : ∀ β ∈ Icc (0 : ℝ) 1, P β) : ∀ β ∈ Icc (-1 : ℝ) 1, P β := by
  intro β hβ
  rcases le_total 0 β with h | h
  · exact h01 β ⟨h, hβ.2⟩
  · exact (heven β).mp (h01 (-β) ⟨by linarith, by linarith [hβ.1]⟩)

lemma eq_F_of_hf {β : ℝ} {f : ℝ → ℝ}
    (hf : ∀ y : ℝ, f y = (2 / Real.pi) *
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * Real.cos (y * t) *
        Real.cos ((2 * β / Real.pi) * t * Real.log t)) :
    ∀ y, f y = (2 / Real.pi) * F β y := hf

lemma H1_proof : FSC_Glue.H1 := by
  refine reduce_beta_nonneg ?_ ?_
  · intro β
    have hfun_eq : ∀ y, F (-β) y = F β y := F_neg_beta β
    constructor <;> intro h f hf
    · exact h f (fun y => by rw [hf y]; change (2 / Real.pi) * F β y = (2 / Real.pi) * F (-β) y; rw [hfun_eq])
    · exact h f (fun y => by rw [hf y]; change (2 / Real.pi) * F (-β) y = (2 / Real.pi) * F β y; rw [hfun_eq])
  · intro β hβ f hf
    have hfeq : f = fun y => (2 / Real.pi) * F β y := funext hf
    rw [hfeq]
    have hpi : 0 < 2 / Real.pi := by positivity
    refine ⟨continuous_const.mul (F_continuous β), fun y hy => mul_nonneg hpi.le (F_nonneg_of_Icc01 hβ hy), ?_⟩
    intro s y hs hsy
    have h1 := hfun_lower_ge2 hβ hs hsy
    unfold hfun at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hpi.le
    linarith

lemma H2_proof : FSC_Glue.H2 := by
  refine reduce_beta_nonneg ?_ ?_
  · intro β
    have hfun_eq : ∀ y, F (-β) y = F β y := F_neg_beta β
    constructor <;> intro h f hf
    · exact h f (fun y => by rw [hf y]; change (2 / Real.pi) * F β y = (2 / Real.pi) * F (-β) y; rw [hfun_eq])
    · exact h f (fun y => by rw [hf y]; change (2 / Real.pi) * F (-β) y = (2 / Real.pi) * F β y; rw [hfun_eq])
  · intro β hβ f hf
    have hfeq : f = fun y => (2 / Real.pi) * F β y := funext hf
    rw [hfeq]
    have hpi : 0 < 2 / Real.pi := by positivity
    have hscale : ∀ y : ℝ, y ^ 2 * ((2 / Real.pi) * F β y) = (2 / Real.pi) * hfun β y := by
      intro y; unfold hfun; ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      dsimp only; rw [hscale, hscale]
      exact mul_le_mul_of_nonneg_left (hfun_mono_0_54 hβ hx hy hxy) hpi.le
    · intro x hx y hy hxy
      dsimp only; rw [hscale, hscale]
      exact mul_le_mul_of_nonneg_left (hfun_mono_2_8 hβ hx hy hxy) hpi.le
    · intro a ha x hx y hy hxy
      have hm := shifted_mono_of_Icc01 hβ ha hx hy hxy
      have h1 : (x - a) ^ 2 * ((2 / Real.pi) * F β x) = (2 / Real.pi) * ((x - a) ^ 2 * F β x) := by ring
      have h2 : (y - a) ^ 2 * ((2 / Real.pi) * F β y) = (2 / Real.pi) * ((y - a) ^ 2 * F β y) := by ring
      dsimp only; rw [h1, h2]
      exact mul_le_mul_of_nonneg_left hm hpi.le
    · intro u v hu0 hu89 hv54
      rw [hscale, hscale]
      refine mul_le_mul_of_nonneg_left ?_ hpi.le
      have hu : hfun β u ≤ 3 / 5 :=
        (hfun_mono_0_54 hβ ⟨hu0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hu89).trans (FSC_Compact.regI_1d_89 hβ)
      have hv : 3 / 5 ≤ hfun β v := by
        rcases le_total v 2 with hv2 | hv2
        · exact (FSC_Compact.regI_54_2 ⟨hv54, hv2⟩ hβ).2.1
        · have h := hfun_lower_ge2 hβ (s := 2) le_rfl hv2
          norm_num at h; exact h
      linarith
    · intro u v hu0 hu2 hv35
      rw [hscale, hscale]
      refine mul_le_mul_of_nonneg_left ?_ hpi.le
      have hu : hfun β u ≤ 17 / 20 := by
        rcases le_total u (5 / 4 : ℝ) with hu54 | hu54
        · exact (hfun_mono_0_54 hβ ⟨hu0, hu54⟩ ⟨by norm_num, le_rfl⟩ hu54).trans (FSC_Compact.regI_1d_54 hβ)
        · exact (FSC_Compact.regI_54_2 ⟨hu54, hu2⟩ hβ).2.2.1
      have hv : 17 / 20 ≤ hfun β v := by
        rcases le_total v 8 with hv8 | hv8
        · exact (FSC_Compact.regI_1d_35 hβ).trans
            (hfun_mono_2_8 hβ ⟨by norm_num, by norm_num⟩ ⟨by linarith, hv8⟩ hv35)
        · rcases le_total v 11 with hv11 | hv11
          · linarith [(FSC_Compact.regII_8_11 hβ ⟨hv8, hv11⟩).1]
          · have h := (region_III_bounds hβ hv11).1
            have : (2 : ℝ) / v ^ 2 ≤ 2 / 11 ^ 2 := by gcongr
            linarith
      linarith
    · intro u v hu0 hu4 hv8
      rw [hscale, hscale]
      refine mul_le_mul_of_nonneg_left ?_ hpi.le
      have hu := hfun_le_39_40 hβ hu0 hu4
      have hv : 39 / 40 ≤ hfun β v := by
        rcases le_total v 11 with hv11 | hv11
        · exact (FSC_Compact.regII_8_11 hβ ⟨hv8, hv11⟩).1
        · have h := (region_III_bounds hβ hv11).1
          have : (2 : ℝ) / v ^ 2 ≤ 2 / 11 ^ 2 := by gcongr
          linarith
      linarith

lemma H3_proof : FSC_Glue.H3 := by
  refine reduce_beta_nonneg ?_ ?_
  · intro β
    have hfun_eq : ∀ y, F (-β) y = F β y := F_neg_beta β
    constructor <;> intro h f hf
    · exact h f (fun y => by rw [hf y]; change (2 / Real.pi) * F β y = (2 / Real.pi) * F (-β) y; rw [hfun_eq])
    · exact h f (fun y => by rw [hf y]; change (2 / Real.pi) * F (-β) y = (2 / Real.pi) * F β y; rw [hfun_eq])
  · intro β hβ f hf
    have hfeq : f = fun y => (2 / Real.pi) * F β y := funext hf
    rw [hfeq]
    have hpi : 0 < 2 / Real.pi := by positivity
    intro x hx y hy hxy
    have hrew : ∀ z : ℝ,
        z ^ 2 * ((2 / Real.pi) * F β z) - 2 * (2 / Real.pi) ^ 2 *
          (if 5 ≤ z then 1 / z * (1 + Real.log (z / 5)) else 1 / 5) =
        (2 / Real.pi) * (hfun β z - 2 * (2 / Real.pi) *
          (if 5 ≤ z then 1 / z * (1 + Real.log (z / 5)) else 1 / 5)) := by
      intro z; unfold hfun; ring
    dsimp only; rw [hrew x, hrew y]
    exact mul_le_mul_of_nonneg_left (H3_mono_of_Icc01 hβ hx hy hxy) hpi.le

lemma H4_proof : FSC_Glue.H4 := by
  refine reduce_beta_nonneg ?_ ?_
  · intro β
    have hfun_eq : ∀ y, F (-β) y = F β y := F_neg_beta β
    constructor <;> intro h f hf
    · exact h f (fun y => by rw [hf y]; change (2 / Real.pi) * F β y = (2 / Real.pi) * F (-β) y; rw [hfun_eq])
    · exact h f (fun y => by rw [hf y]; change (2 / Real.pi) * F (-β) y = (2 / Real.pi) * F β y; rw [hfun_eq])
  · intro β hβ f hf
    have hfeq : f = fun y => (2 / Real.pi) * FSC_H4.F β y := funext hf
    rw [hfeq]
    exact FSC_H4.H4_from_bounds β (F_continuous β)
      (fun y hy => F_nonneg_of_Icc01 hβ hy)
      (fun y hy0 hy4 => hfun_le_39_40 hβ hy0 hy4)
      (fun y hy0 => hfun_le_6_5 hβ hy0)

end FSC_Assembly

end

theorem OMA.solution : OMA.R_finance_skewed_cauchy_diversification_order_R1.H3 :=
  FSC_Glue.main FSC_Assembly.H1_proof FSC_Assembly.H2_proof FSC_Assembly.H3_proof FSC_Assembly.H4_proof
