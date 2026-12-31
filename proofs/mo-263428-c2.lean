import OMAStatements.S_mo_263428_c2

section
open OMA.S_mo_263428_c2 Filter Topology Complex

lemma expSum (z : ℂ) : HasSum (fun k : ℕ => z ^ k / (k.factorial : ℂ)) (exp z) :=
  exp_eq_exp_ℂ ▸ NormedSpace.expSeries_div_hasSum_exp z

lemma absTop : Tendsto (fun b : ℝ => |b|) (cocompact ℝ) atTop :=
  tendsto_norm_cocompact_atTop (E := ℝ)

lemma leNorm (a b : ℝ) : |b| ≤ ‖a + b * I‖ := by
  simpa using abs_im_le_norm (a + b * I)

lemma normRatio (a u : ℝ) :
    Tendsto (fun b : ℝ => (a + b * I) / (u + b * I)) (cocompact ℝ) (𝓝 1) := by
  have h := ((tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1
    (tendsto_atTop_mono (leNorm u) absTop))).const_mul (a - u : ℂ)).add_const 1
  rw [mul_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [absTop.eventually_gt_atTop 0] with b hb
  have := norm_pos_iff.1 (hb.trans_le (leNorm u b))
  dsimp
  field_simp
  ring

lemma sumLim (a : ℝ) (z : ℂ) :
    Tendsto (fun b : ℝ => ∑' k : ℕ, (a + b * I) * ((-z) ^ k / (k.factorial * (a + b * I + k))))
      (cocompact ℝ) (𝓝 (exp (-z))) := by
  rw [← (expSum (-z)).tsum_eq]
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun k : ℕ => (|a| + 1) * (‖z‖ ^ k / (k.factorial : ℝ)))
    ((Real.summable_pow_div_factorial ‖z‖).mul_left _) (fun k => ?_) ?_
  · have h := (normRatio a (a + k)).const_mul ((-z) ^ k / (k.factorial : ℂ))
    rw [mul_one] at h
    exact h.congr fun b => by push_cast; field_simp; ring
  · filter_upwards [absTop.eventually_ge_atTop 1] with b hb k
    have h1 : |b| ≤ ‖a + b * I + k‖ := by simpa using abs_im_le_norm (a + b * I + k)
    have h2 : ‖a + b * I‖ ≤ |a| + |b| := (norm_add_le _ _).trans (by simp)
    have h3 : ‖a + b * I‖ / ‖a + b * I + k‖ ≤ |a| + 1 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [abs_nonneg a]
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right h3 (by positivity))
    simp
    ring

theorem OMA.solution : type_of% @OMA.S_mo_263428_c2.main := by
  refine ⟨fun s z hs hz => ?_, fun a c d hc => ?_⟩
  · have hz0 : z ≠ 0 := fun h => by simp [h] at hz
    rw [lowerGamma, ← tsum_mul_left]
    refine HasSum.tsum_eq ((intervalIntegral.hasSum_integral_of_dominated_convergence
      (F := fun (k : ℕ) (t : ℝ) => z ^ s * ((-z) ^ k / k.factorial) * t ^ (s - 1 + k))
      (fun k t => ‖z ^ s * ((-z) ^ k / k.factorial)‖ * t ^ (s.re - 1))
      (fun k => Measurable.aestronglyMeasurable (by fun_prop))
      (fun k => Eventually.of_forall fun t ht => ?_)
      (Eventually.of_forall fun t _ => ((expSum (-z)).summable.mul_left _).norm.mul_right _)
      ?_ (Eventually.of_forall fun t ht => ?_)).congr_fun fun k => ?_)
    · simp at ht
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht.1]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 ?_) (norm_nonneg _)
      simp
    · simp_rw [tsum_mul_right]
      exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
    · simp at ht
      have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.1.ne'
      convert (expSum (-(t * z))).mul_left (t ^ (s - 1) * z ^ s) using 1
      · rfl
      · funext k
        rw [cpow_add _ _ ht0, cpow_natCast, ← mul_neg, mul_pow]
        ring
      · have h1 : ((t : ℂ) * z) ^ (s - 1) = t ^ (s - 1) * z ^ (s - 1) := by
          simp [cpow_def_of_ne_zero, ht0, hz0, log_ofReal_mul ht.1 hz0, ← ofReal_log ht.1.le,
            add_mul, exp_add]
        rw [h1, cpow_sub _ _ hz0, cpow_one]
        field_simp
    · have hne : s + k ≠ 0 := ne_of_apply_ne re (by simp; positivity)
      rw [intervalIntegral.integral_const_mul, integral_cpow]
      · rw [add_right_comm, sub_add_cancel]
        simp [hne, div_eq_mul_inv]
        ring
      · exact Or.inl (by simp; linarith [k.cast_nonneg (α := ℝ)])
  · have hz0 : (c : ℂ) + d * I ≠ 0 := ne_of_apply_ne re (by simpa using hc.ne')
    have h3 := (((sumLim a (c + d * I)).mul (normRatio 0 a)).mul_const (exp (c + d * I))).norm
    rw [mul_one, ← exp_add, neg_add_cancel, exp_zero, norm_one] at h3
    refine Asymptotics.isEquivalent_of_tendsto_one (h3.congr' ?_)
    filter_upwards [absTop.eventually_gt_atTop 0] with b hb
    have hs := (hb.trans_le (leNorm a b)).ne'
    have hp := (Real.rpow_pos_of_pos (norm_pos_iff.2 hz0) a).ne'
    have harg : arg (c + d * I) = Real.arctan (d / c) :=
      (Real.arctan_eq_of_tan_eq (by simp [tan_arg])
        (abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl (by simpa))))).symm
    simp [lowerGamma, tsum_mul_left, norm_cpow_of_ne_zero hz0, harg, norm_exp, Real.exp_sub,
      Real.exp_neg]
    generalize ‖(c : ℂ) + d * I‖ ^ a = P at hp ⊢
    field_simp

end
