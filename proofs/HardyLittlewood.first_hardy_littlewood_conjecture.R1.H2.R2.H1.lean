-- Credit: @dynamicwebpaige
import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1_H2_R2

/-!
Proof of `OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1_H2_R2.H1`.
On `[a, c]` with `2 ≤ a` the integrand lies between its endpoint values, which bounds the
integral. Divergence follows since `n / log n ^ d` tends to infinity. For the dyadic limit,
take `a = ⌊n / 2⌋`, `c = n`, and use that the logarithms of any two sequences of size
comparable to `n` are asymptotic.
-/

section
open Filter
open scoped Topology

private lemma integrable_inv_log (d : ℕ) {a c : ℝ} (ha : 2 ≤ a) (hc : 2 ≤ c) :
    IntervalIntegrable (fun t : ℝ => 1 / t.log ^ d) MeasureTheory.volume a c := by
  have h : ∀ t ∈ Set.uIcc a c, 1 < t := fun t ht => by linarith [(le_min ha hc).trans ht.1]
  exact intervalIntegral.intervalIntegrable_one_div
    (fun t ht => (pow_pos (Real.log_pos (h t ht)) d).ne')
    ((Real.continuousOn_log.mono fun t ht => (zero_lt_one.trans (h t ht)).ne').pow d)

private lemma integral_bounds (d : ℕ) {a c : ℝ} (ha : 2 ≤ a) (hac : a ≤ c) :
    (c - a) / c.log ^ d ≤ (∫ t in a..c, 1 / t.log ^ d) ∧
    (∫ t in a..c, 1 / t.log ^ d) ≤ (c - a) / a.log ^ d := by
  have hint := integrable_inv_log d ha (ha.trans hac)
  have h : ∀ t ∈ Set.Icc a c, 1 / c.log ^ d ≤ 1 / t.log ^ d ∧ 1 / t.log ^ d ≤ 1 / a.log ^ d := by
    intro t ht
    have := Real.log_pos (show 1 < a by linarith)
    have := Real.log_le_log (by linarith) ht.1
    have := Real.log_le_log (by linarith [ht.1]) ht.2
    constructor <;> exact one_div_le_one_div_of_le (pow_pos (by linarith) d)
      (pow_le_pow_left₀ (by linarith) (by linarith) d)
  have h1 := intervalIntegral.integral_mono_on hac intervalIntegrable_const hint fun t ht => (h t ht).1
  have h2 := intervalIntegral.integral_mono_on hac hint intervalIntegrable_const fun t ht => (h t ht).2
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one_div] at h1 h2
  exact ⟨h1, h2⟩

private lemma tendsto_log_ratio {u v : ℕ → ℝ} {c e : ℝ} (hc : 0 < c) (he : 0 < e)
    (hu : Tendsto u atTop (𝓝 c)) (hv : Tendsto v atTop (𝓝 e)) :
    Tendsto (fun n : ℕ => Real.log (u n * n) / Real.log (v n * n)) atTop (𝓝 1) := by
  have hv' := Real.tendsto_log_atTop.comp (hv.pos_mul_atTop he tendsto_natCast_atTop_atTop)
  have := (((hu.log hc.ne').sub (hv.log he.ne')).div_atTop hv').add_const 1
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [hv'.eventually_gt_atTop 0, hu.eventually_ne hc.ne', hv.eventually_ne he.ne',
    eventually_ne_atTop 0] with n h1 h2 h3 h4
  have h5 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h4
  simp only [Function.comp_apply] at h1 ⊢
  rw [Real.log_mul h3 h5] at h1 ⊢
  rw [Real.log_mul h2 h5, div_add_one h1.ne']
  ring

theorem OMA.solution : OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1_H2_R2.H1 := by
  intro d
  refine ⟨?_, fun b hb => ?_⟩
  · refine tendsto_atTop_mono' atTop ?_ (((Real.tendsto_exp_div_pow_atTop d).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).atTop_div_const two_pos)
    filter_upwards [eventually_ge_atTop 4] with n hn
    have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
    refine le_trans ?_ (integral_bounds d le_rfl (by linarith)).1
    rw [Function.comp_apply, Function.comp_apply, Real.exp_log (by linarith), div_right_comm]
    gcongr
    linarith
  · have hh : Tendsto (fun n : ℕ => ((n / 2 : ℕ) : ℝ) / n) atTop (𝓝 (1 / 2)) := by
      refine ((tendsto_nat_floor_mul_div_atTop one_half_pos.le).comp
        tendsto_natCast_atTop_atTop).congr fun n => ?_
      rw [Function.comp_apply, one_div_mul_eq_div, Nat.floor_div_ofNat, Nat.floor_natCast]
    have hr : Tendsto (fun n : ℕ => ((n : ℝ) - (n / 2 : ℕ)) / n) atTop (𝓝 (1 / 2)) := by
      rw [← sub_half (1 : ℝ)]
      exact (hh.const_sub 1).congr' ((eventually_ne_atTop 0).mono fun n hn =>
        one_sub_div (Nat.cast_ne_zero.2 hn))
    have T : ∀ (v : ℕ → ℝ) (e : ℝ), 0 < e → Tendsto v atTop (𝓝 e) → Tendsto (fun n : ℕ =>
        ((n : ℝ) - (n / 2 : ℕ)) / n * (Real.log (b * n) / Real.log (v n * n)) ^ d)
        atTop (𝓝 (1 / 2)) := fun v e he hv => by
      simpa using hr.mul ((tendsto_log_ratio hb he tendsto_const_nhds hv).pow d)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (T _ _ one_pos tendsto_const_nhds)
      (T _ _ one_half_pos hh) ?_ ?_
    all_goals
      filter_upwards [eventually_ge_atTop 4,
        (tendsto_natCast_atTop_atTop.const_mul_atTop hb).eventually_gt_atTop 1] with n hn hbn
      have h2 : (2 : ℝ) ≤ (n / 2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ n / 2)
      have hle : ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n 2
      have h0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      obtain ⟨h1, h3⟩ := integral_bounds d h2 hle
      have hpos : 0 ≤ Real.log (b * n) ^ d / n := by
        have := Real.log_pos hbn
        positivity
      rw [intervalIntegral.integral_interval_sub_left (integrable_inv_log d le_rfl (h2.trans hle))
        (integrable_inv_log d le_rfl h2), mul_div_assoc]
    · exact le_of_eq_of_le (by rw [one_mul, div_pow]; ring) (mul_le_mul_of_nonneg_right h1 hpos)
    · exact (mul_le_mul_of_nonneg_right h3 hpos).trans_eq
        (by rw [div_mul_cancel₀ _ h0, div_pow]; ring)

end
