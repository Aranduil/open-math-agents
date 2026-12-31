import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H1_R1
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

-- Step RiemannHypothesis.lagarias_criterion_rhs.R1.H1.R1.H1: hypothesis H1 of reduction RiemannHypothesis.lagarias_criterion_rhs.R1.H1.R1
-- Credit: @megasnappyjay
-- H1 := ∀ x : ℝ, (1 : ℝ) / 2 < x → x < 1 → riemannZeta (x : ℂ) ≠ 0

namespace OMA.Proof_RiemannHypothesis_lagarias_criterion_rhs_R1_H1_R1_H1

open Complex Filter Topology Set

noncomputable def etaTerm (n : ℕ) (s : ℂ) : ℂ :=
  ((2 * n + 1 : ℕ) : ℂ) ^ (-s) - ((2 * n + 2 : ℕ) : ℂ) ^ (-s)

noncomputable def eta (s : ℂ) : ℂ :=
  ∑' n : ℕ, etaTerm n s

private lemma cpow_neg_eq_exp_real {t : ℝ} (ht : 0 < t) (w : ℂ) :
    (t : ℂ) ^ (-w) = Complex.exp (-w * (Real.log t : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'), Complex.ofReal_log ht.le,
    mul_comm]

private lemma norm_etaTerm_le (n : ℕ) {w : ℂ} {r : ℝ} (hr : 0 < r) (hw : r ≤ w.re) :
    ‖etaTerm n w‖ ≤ ‖w‖ / (n + 1 : ℝ) ^ (1 + r) := by
  let a : ℝ := (2 * n + 1 : ℕ)
  let b : ℝ := (2 * n + 2 : ℕ)
  have ha1 : (1 : ℝ) ≤ a := by simp only [a]; norm_cast; omega
  have hab : a ≤ b := by simp only [a, b]; norm_cast; omega
  let f : ℝ → ℂ := fun t => Complex.exp (-w * (Real.log t : ℂ))
  have hderiv : ∀ t ∈ Icc a b,
      HasDerivWithinAt f (f t * (-w * ((t⁻¹ : ℝ) : ℂ))) (Icc a b) t := fun t ht => by
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one (ha1.trans ht.1)
    have h1 : HasDerivAt (fun x : ℝ => (Real.log x : ℂ)) ((t⁻¹ : ℝ) : ℂ) t :=
      (Real.hasDerivAt_log ht0.ne').ofReal_comp
    have h2 : HasDerivAt (fun x : ℝ => -w * (Real.log x : ℂ)) (-w * ((t⁻¹ : ℝ) : ℂ)) t :=
      h1.const_mul (-w)
    exact h2.cexp.hasDerivWithinAt
  have hbound : ∀ t ∈ Icc a b,
      ‖f t * (-w * ((t⁻¹ : ℝ) : ℂ))‖ ≤ ‖w‖ / (n + 1 : ℝ) ^ (1 + r) := fun t ht => by
    have ht1 : 1 ≤ t := ha1.trans ht.1
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have hre : (-w * (Real.log t : ℂ)).re = -w.re * Real.log t := by simp
    have hft : ‖f t‖ = Real.exp (-w.re * Real.log t) := by
      simp only [f, Complex.norm_exp, hre]
    have hnorm : ‖f t * (-w * ((t⁻¹ : ℝ) : ℂ))‖ =
        Real.exp (-w.re * Real.log t) * (‖w‖ * t⁻¹) := by
      rw [norm_mul, norm_mul, hft, norm_neg, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ht0.le)]
    rw [hnorm]
    have hlog : Real.log a ≤ Real.log t := Real.log_le_log (lt_of_lt_of_le zero_lt_one ha1) ht.1
    have hlog0 : 0 ≤ Real.log t := Real.log_nonneg ht1
    have hexp : Real.exp (-w.re * Real.log t) ≤ a ^ (-r) := by
      rw [Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one ha1), mul_comm (Real.log a)]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hinv : t⁻¹ ≤ a⁻¹ := inv_anti₀ (lt_of_lt_of_le zero_lt_one ha1) ht.1
    have hmul : Real.exp (-w.re * Real.log t) * (‖w‖ * t⁻¹) ≤ ‖w‖ * (a ^ (-r) * a⁻¹) := by
      have h1 : Real.exp (-w.re * Real.log t) * t⁻¹ ≤ a ^ (-r) * a⁻¹ :=
        mul_le_mul hexp hinv (inv_nonneg.mpr ht0.le) (Real.rpow_nonneg (by linarith) _)
      have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg w)
      linarith
    have hpow : a ^ (-r) * a⁻¹ = 1 / a ^ (1 + r) := by
      have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha1
      rw [one_div, Real.rpow_add ha0, Real.rpow_one, mul_inv, Real.rpow_neg ha0.le, mul_comm]
    have hna : (n + 1 : ℝ) ≤ a := by simp only [a]; norm_cast; omega
    have hpowle : 1 / a ^ (1 + r) ≤ 1 / (n + 1 : ℝ) ^ (1 + r) := by
      gcongr
    calc Real.exp (-w.re * Real.log t) * (‖w‖ * t⁻¹)
        ≤ ‖w‖ * (a ^ (-r) * a⁻¹) := hmul
      _ = ‖w‖ * (1 / a ^ (1 + r)) := by rw [hpow]
      _ ≤ ‖w‖ * (1 / (n + 1 : ℝ) ^ (1 + r)) := mul_le_mul_of_nonneg_left hpowle (norm_nonneg w)
      _ = ‖w‖ / (n + 1 : ℝ) ^ (1 + r) := by ring
  have hmvt := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (right_mem_Icc.mpr hab) (left_mem_Icc.mpr hab)
  have hdist : ‖a - b‖ = 1 := by
    have : a - b = -1 := by simp only [a, b]; push_cast; ring
    rw [this, norm_neg, norm_one]
  have hfa : f a = ((2 * n + 1 : ℕ) : ℂ) ^ (-w) := by
    simpa [f, a] using (cpow_neg_eq_exp_real (t := a) (by linarith) w).symm
  have hfb : f b = ((2 * n + 2 : ℕ) : ℂ) ^ (-w) := by
    simpa [f, b] using (cpow_neg_eq_exp_real (t := b) (by linarith) w).symm
  simpa [etaTerm, hfa, hfb, hdist] using hmvt

private lemma summable_bound {r : ℝ} (hr : 0 < r) (C : ℝ) :
    Summable (fun n : ℕ => C / (n + 1 : ℝ) ^ (1 + r)) := by
  have hs : Summable (fun n : ℕ => 1 / (n + 1 : ℝ) ^ (1 + r)) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1 + r))
    simpa [Nat.cast_add, Nat.cast_one] using h
  simpa [div_eq_mul_inv, mul_one] using hs.mul_left C

private lemma differentiableOn_eta : DifferentiableOn ℂ eta {s : ℂ | 0 < s.re} := by
  intro z hz
  have hzpos : 0 < z.re := hz
  let r : ℝ := z.re / 2
  have hr : 0 < r := half_pos hzpos
  let U : Set ℂ := Metric.ball z r
  have hdiffU : DifferentiableOn ℂ eta U := by
    apply differentiableOn_tsum_of_summable_norm (summable_bound hr (‖z‖ + r))
    · intro n
      refine (Differentiable.sub ?_ ?_).differentiableOn
      · exact (differentiable_const _).cpow differentiable_neg (fun _ => Or.inl (by norm_cast; omega))
      · exact (differentiable_const _).cpow differentiable_neg (fun _ => Or.inl (by norm_cast; omega))
    · exact Metric.isOpen_ball
    · intro n w hw
      have hdist : ‖w - z‖ < r := by simpa [U, Metric.mem_ball, dist_eq_norm] using hw
      have hre : r ≤ w.re := by
        have h1 : |w.re - z.re| ≤ ‖w - z‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)
        have h2 := (abs_le.mp (h1.trans hdist.le)).1
        dsimp only [r] at h2 ⊢
        linarith
      have hnw : ‖w‖ ≤ ‖z‖ + r := by
        calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
          _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
          _ ≤ r + ‖z‖ := by linarith
          _ = ‖z‖ + r := add_comm _ _
      exact (norm_etaTerm_le n hr hre).trans
        (div_le_div_of_nonneg_right hnw (by positivity))
  exact (hdiffU.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).differentiableWithinAt

private lemma eta_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    eta s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
  let a : ℕ → ℂ := fun n => ((n + 1 : ℕ) : ℂ) ^ (-s)
  have ha_eq : ∀ n : ℕ, a n = 1 / ((n : ℂ) + 1) ^ s := fun n => by
    simp only [a, Complex.cpow_neg, one_div, Nat.cast_add, Nat.cast_one]
  have hzeta : ∑' n : ℕ, a n = riemannZeta s := by
    simp_rw [ha_eq]
    exact (zeta_eq_tsum_one_div_nat_add_one_cpow hs).symm
  have hsum : Summable a := by
    have h := (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)
    refine h.congr fun n => ?_
    rw [ha_eq, Nat.cast_add, Nat.cast_one]
  have heven : Summable (fun k : ℕ => a (2 * k)) :=
    hsum.comp_injective (mul_right_injective₀ (by norm_num : (2 : ℕ) ≠ 0))
  have hodd : Summable (fun k : ℕ => a (2 * k + 1)) :=
    hsum.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ (by norm_num : (2 : ℕ) ≠ 0)))
  have hsplit : (∑' k : ℕ, a (2 * k)) + (∑' k : ℕ, a (2 * k + 1)) = ∑' n : ℕ, a n :=
    (heven.hasSum.even_add_odd hodd.hasSum).tsum_eq.symm
  have hodd_term : ∀ k : ℕ, a (2 * k + 1) = (2 : ℂ) ^ (-s) * a k := fun k => by
    simp only [a]
    have hcast : ((2 * k + 1 + 1 : ℕ) : ℂ) = ((2 : ℝ) : ℂ) * (((k + 1 : ℕ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
    norm_cast
  have hodd_sum : ∑' k : ℕ, a (2 * k + 1) = (2 : ℂ) ^ (-s) * riemannZeta s := by
    simp_rw [hodd_term, tsum_mul_left, hzeta]
  have heven_sum : ∑' k : ℕ, a (2 * k) = (1 - (2 : ℂ) ^ (-s)) * riemannZeta s := by
    rw [hzeta, hodd_sum] at hsplit
    linear_combination hsplit
  have heta_eq : eta s = (∑' k : ℕ, a (2 * k)) - (∑' k : ℕ, a (2 * k + 1)) := by
    have : (fun k : ℕ => etaTerm k s) = fun k => a (2 * k) - a (2 * k + 1) := by
      ext k; rfl
    rw [eta, this, heven.tsum_sub hodd]
  rw [heta_eq, heven_sum, hodd_sum]
  have h2pow : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_one]
  rw [h2pow]
  ring

private lemma eta_mul_eq_zeta1 {s : ℂ} (hs : 0 < s.re) :
    (s - 1) * eta s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta₁ s := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUconn : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hf : AnalyticOnNhd ℂ (fun z : ℂ => (z - 1) * eta z) U :=
    (((differentiable_id.sub (differentiable_const 1)).differentiableOn).mul
      differentiableOn_eta).analyticOnNhd hUopen
  have hg : AnalyticOnNhd ℂ (fun z : ℂ => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta₁ z) U := by
    have hpow : Differentiable ℂ (fun z : ℂ => (2 : ℂ) ^ (1 - z)) :=
      (differentiable_const _).cpow ((differentiable_const 1).sub differentiable_id)
        (fun _ => Or.inl (by norm_num))
    exact (((differentiable_const 1).sub hpow).mul differentiable_riemannZeta₁).differentiableOn.analyticOnNhd hUopen
  have hev : (fun z : ℂ => (z - 1) * eta z) =ᶠ[𝓝 (2 : ℂ)]
      (fun z : ℂ => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta₁ z) := by
    refine Filter.eventuallyEq_of_mem
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)) ?_
    intro z hz
    have hz1 : z ≠ 1 := by
      intro h; subst h; simp at hz
    have hrel : riemannZeta₁ z = (z - 1) * riemannZeta z := by
      rw [riemannZeta_eq_inv_sub_mul hz1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hz1), one_mul]
    dsimp only
    rw [eta_eq_of_one_lt_re hz, hrel]
    ring
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hUconn (show (0 : ℝ) < (2 : ℂ).re by norm_num) hev hs

private lemma riemannZeta_ne_zero_of_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    riemannZeta (x : ℂ) ≠ 0 := by
  have hxre : 0 < (x : ℂ).re := by simpa using hx0
  have hxne1 : (x : ℂ) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have heq := eta_mul_eq_zeta1 hxre
  have hrel : riemannZeta₁ (x : ℂ) = ((x : ℂ) - 1) * riemannZeta (x : ℂ) := by
    rw [riemannZeta_eq_inv_sub_mul hxne1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hxne1), one_mul]
  rw [hrel] at heq
  have heta : eta (x : ℂ) = (1 - (2 : ℂ) ^ (1 - (x : ℂ))) * riemannZeta (x : ℂ) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hxne1)
    linear_combination heq
  let u : ℕ → ℝ := fun n => (2 * n + 1 : ℝ) ^ (-x) - (2 * n + 2 : ℝ) ^ (-x)
  have hterm : ∀ n : ℕ, etaTerm n (x : ℂ) = (u n : ℂ) := fun n => by
    simp only [etaTerm, u, Complex.ofReal_sub]
    congr 1
    · rw [Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * n + 1)]
      push_cast; rfl
    · rw [Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * n + 2)]
      push_cast; rfl
  have hu_nonneg : ∀ n : ℕ, 0 ≤ u n := fun n => by
    simp only [u, sub_nonneg]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have hu0 : 0 < u 0 := by
    simp only [u, Nat.cast_zero, mul_zero, zero_add, Real.one_rpow, sub_pos]
    have : (2 : ℝ) ^ (-x) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    simpa using this
  have hu_sum : Summable u := by
    refine Summable.of_nonneg_of_le hu_nonneg (fun n => ?_) (summable_bound hx0 ‖(x : ℂ)‖)
    have h1 := norm_etaTerm_le n hx0 (by rw [Complex.ofReal_re])
    rw [hterm n, Complex.norm_real, Real.norm_of_nonneg (hu_nonneg n)] at h1
    exact h1
  have hpos : 0 < ∑' n : ℕ, u n :=
    lt_of_lt_of_le hu0 (hu_sum.le_tsum 0 (fun n _ => hu_nonneg n))
  have heta_ne : eta (x : ℂ) ≠ 0 := by
    have : eta (x : ℂ) = ((∑' n : ℕ, u n : ℝ) : ℂ) := by
      simp only [eta, hterm, Complex.ofReal_tsum]
    rw [this, Complex.ofReal_ne_zero]
    exact hpos.ne'
  intro hzero
  rw [hzero, mul_zero] at heta
  exact heta_ne heta

end OMA.Proof_RiemannHypothesis_lagarias_criterion_rhs_R1_H1_R1_H1

theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H1_R1.H1 := by
  intro x hx1 hx2
  exact OMA.Proof_RiemannHypothesis_lagarias_criterion_rhs_R1_H1_R1_H1.riemannZeta_ne_zero_of_Ioo
    (by linarith) hx2
