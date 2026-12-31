import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_115_R1_H1_R1

/-! Integrated moments of the Riemann zeta function on the critical line. -/

namespace ZetaSmooth

open Complex MeasureTheory

private noncomputable def density (k : ℕ) (t : ℝ) : ℝ :=
  ‖riemannZeta (1 / 2 + I * t)‖ ^ (2 * k)

noncomputable def mass (k : ℕ) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, density k u

noncomputable def primitive (k : ℕ) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, mass k u

private theorem continuous_density (k : ℕ) : Continuous (density k) := by
  have hline : Continuous (fun t : ℝ ↦ (1 / 2 : ℂ) + I * t) :=
    continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
  have hzeta : Continuous (fun t : ℝ ↦ riemannZeta (1 / 2 + I * t)) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have hne : (1 / 2 : ℂ) + I * t ≠ 1 := by
      intro heq
      have hre := congrArg Complex.re heq
      norm_num [Complex.add_re, Complex.mul_re, Complex.div_re] at hre
    exact (differentiableAt_riemannZeta hne).continuousAt.comp'
      (f := fun u : ℝ ↦ (1 / 2 : ℂ) + I * u) (hline.continuousAt (x := t))
  exact hzeta.norm.pow _

private theorem hasDerivAt_mass (k : ℕ) (t : ℝ) : HasDerivAt (mass k) (density k t) t :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_density k).intervalIntegrable 0 t)
    (continuous_density k).stronglyMeasurable.stronglyMeasurableAtFilter
    (continuous_density k).continuousAt

private theorem continuous_mass (k : ℕ) : Continuous (mass k) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_mass k t).continuousAt

private theorem monotone_mass (k : ℕ) : Monotone (mass k) := by
  intro x y hxy
  have hd := continuous_density k
  calc
    mass k x ≤ mass k x + ∫ u in x..y, density k u :=
      le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_forall hxy
        (fun u ↦ pow_nonneg (norm_nonneg _) _))
    _ = mass k y :=
      intervalIntegral.integral_add_adjacent_intervals (hd.intervalIntegrable 0 x)
        (hd.intervalIntegrable x y)

theorem slopes {k : ℕ} {x y : ℝ} (h : x ≤ y) :
    (y - x) * mass k x ≤ primitive k y - primitive k x ∧
      primitive k y - primitive k x ≤ (y - x) * mass k y := by
  have hm := continuous_mass k
  have hdiff : primitive k y - primitive k x = ∫ u in x..y, mass k u := by
    unfold primitive
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hm.intervalIntegrable 0 x) (hm.intervalIntegrable x y), add_sub_cancel_left]
  rw [hdiff]
  constructor
  · simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on (μ := volume) h (continuous_const.intervalIntegrable x y)
        (hm.intervalIntegrable x y) (fun _ hu ↦ monotone_mass k hu.1)
  · simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on (μ := volume) h (hm.intervalIntegrable x y)
        (continuous_const.intervalIntegrable x y) (fun _ hu ↦ monotone_mass k hu.2)

theorem mass_eq (k : ℕ) {t : ℝ} (ht : t ≠ 0) :
    mass k t = t * RiemannZetaMoments.moment k t := by
  simp only [RiemannZetaMoments.moment, one_div, ← mul_assoc, mul_inv_cancel₀ ht, one_mul,
    mass, density]

theorem primitive_eq (k : ℕ) (t : ℝ) :
    primitive k t = ∫ u in (0 : ℝ)..t, (t - u) * ‖riemannZeta (1 / 2 + I * u)‖ ^ (2 * k) := by
  have hzero : mass k 0 = 0 := by simp [mass]
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun u : ℝ ↦ t - u) (v := mass k) (a := 0) (b := t)
    (continuous_const.sub continuous_id).continuousOn (continuous_mass k).continuousOn
    (fun u _ ↦ (hasDerivAt_id u).const_sub t) (fun u _ ↦ hasDerivAt_mass k u)
    (continuous_const.intervalIntegrable 0 t) ((continuous_density k).intervalIntegrable 0 t)
  simpa only [sub_self, zero_mul, hzero, mul_zero, sub_zero, neg_one_mul,
    intervalIntegral.integral_neg, zero_sub, neg_neg, primitive, density] using hparts.symm

end ZetaSmooth

open Filter Real Topology
namespace ZetaSmooth

private theorem log_scale {a : ℝ} (ha : 0<a) :
    Tendsto (fun t : ℝ => log (a*t)/log t) atTop (𝓝 1) := by
  have h : Tendsto (fun t : ℝ => log a/log t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_log_atTop
  have hh := h.add (tendsto_const_nhds (x:=1))
  rw [zero_add] at hh
  apply hh.congr'; filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
  rw [log_mul ha.ne' (by linarith : t≠0)]; field_simp [(log_pos ht).ne']

private theorem eval_scale {F : ℝ → ℝ} {c a : ℝ} (d : ℕ) (ha : 0<a)
    (hF : Tendsto (fun t : ℝ => F t/(t^2*(log t)^d)) atTop (𝓝 (c/2))) :
    Tendsto (fun t : ℝ => F (a*t)/(t^2*(log t)^d)) atTop (𝓝 (a^2*(c/2))) := by
  have hat : Tendsto (fun t : ℝ => a*t) atTop atTop := tendsto_id.const_mul_atTop ha
  have h := (tendsto_const_nhds (x:=a^2)).mul ((hF.comp hat).mul ((log_scale ha).pow d))
  simp only [one_pow,mul_one] at h
  apply h.congr'; filter_upwards [eventually_gt_atTop (1:ℝ),hat.eventually (eventually_gt_atTop 1)] with t ht hat'
  change a^2*((F (a*t)/((a*t)^2*log (a*t)^d))*(log (a*t)/log t)^d)=_
  rw [div_pow]; field_simp [ha.ne',(log_pos ht).ne',(log_pos hat').ne',show t≠0 by linarith]

private theorem secant {F : ℝ → ℝ} {c a b : ℝ} (d : ℕ) (ha : 0<a) (hb : 0<b) (hab : a<b)
    (hF : Tendsto (fun t : ℝ => F t/(t^2*(log t)^d)) atTop (𝓝 (c/2))) :
    Tendsto (fun t : ℝ => (F (b*t)-F (a*t))/((b-a)*t^2*(log t)^d)) atTop (𝓝 (c*(a+b)/2)) := by
  have h := ((eval_scale d hb hF).sub (eval_scale d ha hF)).div_const (b-a)
  rw [show (b^2*(c/2)-a^2*(c/2))/(b-a)=c*(a+b)/2 by field_simp [(sub_pos.mpr hab).ne']; ring] at h
  apply h.congr'; filter_upwards with t; change (_ / _ - _ / _)/_= _
  simp only [div_eq_mul_inv,mul_inv_rev]; ring

/-- A positive main term for the first integral of a monotone mass implies
the predicted unsmoothed main term. The two secants approach from either side. -/
theorem unsmooth {F f : ℝ → ℝ} {c : ℝ} (d : ℕ) (hc : 0<c)
    (slope : ∀ {x y : ℝ}, x≤y → (y-x)*f x≤F y-F x ∧ F y-F x≤(y-x)*f y)
    (hF : Tendsto (fun t : ℝ => F t/(t^2*(log t)^d)) atTop (𝓝 (c/2))) :
    Tendsto (fun t : ℝ => f t/(t*(log t)^d)) atTop (𝓝 c) := by
  apply tendsto_order.mpr; constructor
  · intro l hl
    let a := max (1/2:ℝ) (l/c)
    have ha : 0<a := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left ..)
    have ha1 : a<1 := max_lt (by norm_num) ((div_lt_one hc).mpr hl)
    have hla : l≤a*c := (div_le_iff₀ hc).mp (le_max_right ..)
    have hv : l<c*(a+1)/2 := by nlinarith only [hla,mul_pos (sub_pos.mpr ha1) hc]
    have h := (secant d ha zero_lt_one ha1 hF).eventually (lt_mem_nhds hv)
    filter_upwards [h,eventually_gt_atTop (1:ℝ)] with t ht h1
    simp only [one_mul] at ht
    have ht0 : 0<t := by linarith
    have hlog : 0<(log t)^d := pow_pos (log_pos h1) _
    have hbound := (slope (x:=a*t) (y:=t) (by nlinarith [mul_pos (sub_pos.mpr ha1) ht0])).2
    exact ht.trans_le (by apply (div_le_div_iff₀ (by positivity : 0<(1-a)*t^2*log t^d) (by positivity : 0<t*log t^d)).mpr; nlinarith only [mul_nonneg (sub_nonneg.mpr hbound) (mul_pos ht0 hlog).le])
  · intro u hu
    let b := u/c
    have hb1 : 1<b := (one_lt_div hc).mpr hu
    have hb : 0<b := by linarith
    have hu' : b*c=u := div_mul_cancel₀ _ hc.ne'
    have hv : c*(1+b)/2<u := by nlinarith only [hu',mul_pos (sub_pos.mpr hb1) hc]
    have h := (secant d zero_lt_one hb hb1 hF).eventually (gt_mem_nhds hv)
    filter_upwards [h,eventually_gt_atTop (1:ℝ)] with t ht h1
    simp only [one_mul] at ht
    have ht0 : 0<t := by linarith
    have hlog : 0<(log t)^d := pow_pos (log_pos h1) _
    have hbound := (slope (x:=t) (y:=b*t) (by nlinarith [mul_pos (sub_pos.mpr hb1) ht0])).1
    exact lt_of_le_of_lt (by apply (div_le_div_iff₀ (by positivity : 0<t*log t^d) (by positivity : 0<(b-1)*t^2*log t^d)).mpr; nlinarith only [mul_nonneg (sub_nonneg.mpr hbound) (mul_pos ht0 hlog).le]) ht
end ZetaSmooth

open Filter Real Topology Asymptotics RiemannZetaMoments

namespace ZetaSmooth

theorem recover : OMA.R_RiemannZetaMoments_moment_isEquiv_115_R1_H1_R1.H2 := by
  intro k c hc h
  have hf := unsmooth (F:=primitive k) (f:=mass k) (k^2) hc slopes (by simpa only [primitive_eq] using h)
  apply isEquivalent_of_tendsto_one
  have hh := hf.div_const c
  rw [div_self hc.ne'] at hh
  apply hh.congr'; filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
  have ht' : t≠0 := by linarith
  change mass k t / (t*log t^(k^2)) /c = moment k t / (c*log t^(k^2))
  rw [mass_eq k ht']; field_simp [ht',hc.ne',(log_pos ht).ne']
end ZetaSmooth
theorem OMA.solution : OMA.R_RiemannZetaMoments_moment_isEquiv_115_R1_H1_R1.H2 := ZetaSmooth.recover
