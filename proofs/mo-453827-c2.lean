import OMAStatements.S_mo_453827_c2

open OMA.S_mo_453827_c2
open Filter Set MeasureTheory
open scoped Topology ContDiff

private theorem den_pos (x : ℝ) (hx : |x| < 1) : 0 < 1 - x ^ 2 := by
  rw [abs_lt] at hx
  nlinarith [mul_pos (sub_pos.mpr hx.2) (show 0 < 1 + x by linarith [hx.1])]

private theorem moll_eq (x : ℝ) (hx : |x| < 1) :
    mollifier =ᶠ[𝓝 x] fun y => Real.exp (-1 / (1-y^2)) := by
  filter_upwards [(continuous_abs.continuousAt.eventually_lt continuousAt_const hx)] with y hy
  exact if_pos hy

private theorem den_deriv (x : ℝ) :
    HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-2*x) x := by
  convert (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).pow 2) using 1 <;> try rfl
  simp <;> ring

private theorem moll_deriv (x : ℝ) (hx : |x| < 1) :
    HasDerivAt mollifier ((-2*x) / (1-x^2)^2 * mollifier x) x := by
  have h := ((hasDerivAt_const x (-1 : ℝ)).div (den_deriv x) (den_pos x hx).ne').exp
  have he := moll_eq x hx
  rw [he.eq_of_nhds]
  convert h.congr_of_eventuallyEq he using 1 <;> try rfl
  all_goals
    try simp only [Pi.div_apply]
    ring

private theorem inside_formula (n : ℕ) (x : ℝ) (hx : |x| < 1) :
    iteratedDeriv n mollifier x =
      (mollifierPoly n).eval x / (1-x^2)^(2*n) * mollifier x := by
  induction n generalizing x with
  | zero => simp [mollifierPoly]
  | succ n ih =>
    let t : ℝ := 1 - x^2
    have ht : t ≠ 0 := (den_pos x hx).ne'
    have he : iteratedDeriv n mollifier =ᶠ[𝓝 x]
        fun y => (mollifierPoly n).eval y / (1-y^2)^(2*n) * mollifier y := by
      filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const hx] with y hy
      exact ih y hy
    have hpow : HasDerivAt (fun y : ℝ => (1-y^2)^(2*n))
        ((2*n : ℕ) * t^(2*n-1) * (-2*x)) x := (den_deriv x).pow _
    have hp := ((mollifierPoly n).hasDerivAt x).div hpow (pow_ne_zero _ ht)
    rw [iteratedDeriv_succ, he.deriv_eq]
    change deriv ((((fun y => (mollifierPoly n).eval y) /
       (fun y => (1-y^2)^(2*n))) * mollifier)) x = _
    rw [(hp.mul (moll_deriv x hx)).deriv]
    simp only [Pi.div_apply]
    simp only [mollifierPoly, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C]
    change _ = _ / t^(2*(n+1)) * _
    have hs : t^(2*(n+1)) = t^(2*n)*t^2 := by rw [Nat.mul_succ, pow_add]
    rw [hs]
    cases n with
    | zero => simp [mollifierPoly, t] <;> ring
    | succ n =>
      have hh : 2 * (n+1) = (2 * (n+1)-1)+1 := by omega
      have ht' : t^(2*(n+1)) = t^(2*(n+1)-1)*t := by
        conv_lhs => rw [hh, pow_succ]
      simp only [show 1-x^2 = t from rfl]
      rw [ht']
      simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_succ]
      field_simp [ht, pow_ne_zero _ ht] <;> ring

private theorem moll_smooth : ContDiff ℝ ∞ mollifier := by
  have h : mollifier = fun x => expNegInvGlue (1 - x^2) := by
    funext x
    by_cases hx : |x| < 1
    · simp [mollifier, hx, expNegInvGlue, not_le.mpr (den_pos x hx), div_eq_mul_inv]
    · rw [mollifier, if_neg hx, expNegInvGlue.zero_of_nonpos]
      have h := not_lt.mp hx
      rw [← sq_abs x]
      nlinarith [sq_nonneg (|x| - 1)]
  rw [h]
  exact expNegInvGlue.contDiff.comp (by fun_prop)

private theorem outside (n : ℕ) (x : ℝ) (hx : 1 ≤ |x|) :
    iteratedDeriv n mollifier x = 0 := by
  have H (y : ℝ) (hy : 1 < |y|) : iteratedDeriv n mollifier y = 0 := by
    have he : mollifier =ᶠ[𝓝 y] (fun _ => 0) := by
      filter_upwards [continuousAt_const.eventually_lt continuous_abs.continuousAt hy] with z hz
      exact if_neg (not_lt.mpr (le_of_lt hz))
    rw [he.iteratedDeriv_eq]
    simp
  have hc : IsClosed {y | iteratedDeriv n mollifier y = 0} :=
    isClosed_eq (moll_smooth.continuous_iteratedDeriv n (WithTop.coe_le_coe.mpr le_top)) continuous_const
  rcases le_abs.mp hx with hx | hx
  · have hsub : Ioi (1 : ℝ) ⊆ {y | iteratedDeriv n mollifier y = 0} :=
      fun y hy => H y (lt_of_lt_of_le hy (le_abs_self y))
    exact (closure_minimal hsub hc) (by rwa [closure_Ioi])
  · have hsub : Iio (-1 : ℝ) ⊆ {y | iteratedDeriv n mollifier y = 0} :=
      fun y hy => H y (lt_of_lt_of_le (by simpa using neg_lt_neg (show y < -1 from hy)) (neg_le_abs y))
    exact (closure_minimal hsub hc) (by rw [closure_Iio]; exact (by linarith : x ≤ -1))

private def cd (z : ℂ) : ℂ := 1 - z^2

private noncomputable def cf (z : ℂ) : ℂ := Complex.exp (-1 / cd z)

private theorem cf_smooth (z : ℂ) (hz : cd z ≠ 0) : AnalyticAt ℂ cf z := by
  unfold cf cd at *
  fun_prop

private theorem restrict_deriv (n : ℕ) (x : ℝ) (hx : |x| < 1) :
    iteratedDeriv n mollifier x = (iteratedDeriv n cf (x : ℂ)).re := by
  induction n generalizing x with
  | zero =>
    simp only [iteratedDeriv_zero, mollifier, if_pos hx, cf, cd]
    rw [show (-1 : ℂ) / (1 - (x : ℂ)^2) = ((-1 / (1-x^2) : ℝ) : ℂ) by push_cast; ring]
    rw [← Complex.ofReal_exp, Complex.ofReal_re]
  | succ n ih =>
    have he : iteratedDeriv n mollifier =ᶠ[𝓝 x]
        fun y : ℝ => (iteratedDeriv n cf (y : ℂ)).re := by
      filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const hx] with y hy
      exact ih y hy
    have hz : cd (x : ℂ) ≠ 0 := by
      unfold cd
      exact_mod_cast (den_pos x hx).ne'
    have hd : DifferentiableAt ℂ (iteratedDeriv n cf) (x : ℂ) := by
      rw [iteratedDeriv_eq_iterate]
      exact ((cf_smooth _ hz).iterated_deriv n).differentiableAt
    rw [iteratedDeriv_succ, he.deriv_eq, iteratedDeriv_succ]
    exact hd.hasDerivAt.real_of_complex.deriv

private theorem disk_bound (x : ℝ) (hx : |x| < 1) (z : ℂ)
    (hz : ‖z - (x : ℂ)‖ ≤ (1-x^2)/6) :
    cd z ≠ 0 ∧ ‖cf z‖ ≤ Real.exp (-2 / (3*(1-x^2))) := by
  let t := 1-x^2
  have ht : 0 < t := den_pos x hx
  have ht1 : t ≤ 1 := by dsimp [t]; nlinarith [sq_nonneg x]
  have hxx : ‖(x : ℂ)‖ ≤ 1 := by simpa using hx.le
  have hplus : ‖z + (x : ℂ)‖ ≤ 3 := by
    have h := norm_add_le (z - (x : ℂ)) ((x : ℂ)+(x : ℂ))
    rw [show z - (x : ℂ) + ((x : ℂ)+(x : ℂ)) = z+(x : ℂ) by ring] at h
    linarith [norm_add_le (x : ℂ) (x : ℂ)]
  have hdiff : ‖cd z - (t : ℂ)‖ ≤ t/2 := by
    rw [show cd z - (t : ℂ) = -((z-(x : ℂ))*(z+(x : ℂ))) by
      push_cast [t, cd]; ring, norm_neg, norm_mul]
    calc
      _ ≤ t/6 * 3 := mul_le_mul hz hplus (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hre := (Complex.abs_re_le_norm (cd z - (t : ℂ))).trans hdiff
  rw [Complex.sub_re, Complex.ofReal_re, abs_le] at hre
  have hre' : 0 < (cd z).re := by linarith [hre.1]
  have hne : cd z ≠ 0 := by
    intro h
    simpa [h] using hre'
  have hsq : Complex.normSq (cd z) ≤ 3*t*(cd z).re/2 := by
    have hh := mul_le_mul hdiff hdiff (norm_nonneg _) (by positivity)
    rw [← pow_two, Complex.sq_norm, Complex.normSq_sub] at hh
    simp only [Complex.normSq_ofReal, Complex.conj_ofReal, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hh
    nlinarith [mul_nonneg ht.le (show 0 ≤ 3*t/2 - (cd z).re by linarith [hre.2])]
  refine ⟨hne, ?_⟩
  rw [cf, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  rw [show (-2 / (3*(1-x^2)) : ℝ) = -(2/(3*t)) by ring]
  rw [show (-1 / cd z : ℂ) = -(cd z)⁻¹ by ring, Complex.neg_re,
    Complex.inv_re, neg_le_neg_iff]
  exact (div_le_div_iff₀ (by positivity) (Complex.normSq_pos.mpr hne)).2 (by linarith)

private theorem cauchy_bound (n : ℕ) (x : ℝ) (hx : |x| < 1) :
    |iteratedDeriv n mollifier x| ≤
      (n.factorial : ℝ) * Real.exp (-2 / (3*(1-x^2))) / ((1-x^2)/6)^n := by
  have ht := den_pos x hx
  rw [restrict_deriv n x hx]
  refine (Complex.abs_re_le_norm _).trans
    (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by positivity) ?_ ?_)
  · apply DifferentiableOn.diffContOnCl
    intro z hz
    have hz' := Metric.closure_ball_subset_closedBall hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz'
    exact ((cf_smooth z (disk_bound x hx z hz').1).differentiableAt).differentiableWithinAt
  · intro z hz
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    exact (disk_bound x hx z hz.le).2

private theorem exp_fact (u : ℝ) (hu : 0 ≤ u) (n : ℕ) :
    u^n * Real.exp (-u) ≤ n.factorial := by
  have hn : 0 < (n.factorial : ℝ) := by positivity
  have h := (div_le_iff₀ hn).mp (Real.pow_div_factorial_le_exp u hu n)
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos u)).2 (by simpa [mul_comm] using h)

private theorem scaled (n : ℕ) (x : ℝ) (hx : |x| < 1) :
    let u := 1 / (3*(1-x^2))
    |iteratedDeriv n mollifier x| ≤
      ((n.factorial : ℝ) * 18^n) * (u^n * Real.exp (-2*u)) := by
  dsimp only
  refine (cauchy_bound n x hx).trans (le_of_eq ?_)
  let t := 1-x^2
  have ht : t ≠ 0 := (den_pos x hx).ne'
  change _ * Real.exp (-2/(3*t)) / (t/6)^n =
    _ * ( (1/(3*t))^n * Real.exp (-2*(1/(3*t))))
  rw [show -2*(1/(3*t)) = -2/(3*t) by ring, div_pow]
  simp only [one_div, inv_pow, mul_pow]
  field_simp [ht, pow_ne_zero _ ht] <;> ring
  rw [← mul_pow]
  norm_num

private theorem uniform (n : ℕ) (x : ℝ) :
    |iteratedDeriv n mollifier x| ≤ 18^n * (n.factorial : ℝ)^2 := by
  by_cases hx : |x| < 1
  · refine (scaled n x hx).trans ?_
    let u := 1 / (3*(1-x^2))
    have ht := den_pos x hx
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have h := exp_fact u hu n
    have he : u^n * Real.exp (-2*u) ≤ n.factorial := by
      refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hu n)).trans h
      linarith
    exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (n.factorial : ℝ) * 18^n)).trans
      (le_of_eq (by ring))
  · rw [outside n x (not_lt.mp hx), abs_zero]
    positivity

private theorem half_bound (n : ℕ) (x : ℝ) :
    |iteratedDeriv n mollifier x| ≤ 36^n * ((n.factorial : ℝ) * ((n-2).factorial : ℝ))/2 := by
  rcases n with _ | _ | n
  · simp only [iteratedDeriv_zero, pow_zero, Nat.zero_sub, Nat.factorial_zero,
      Nat.cast_one, mul_one]
    by_cases hx : |x| < 1
    · rw [mollifier, if_pos hx, abs_of_pos (Real.exp_pos _)]
      have ht := den_pos x hx
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      refine (Real.exp_le_exp.mpr (show -1/(1-x^2) ≤ -1 by
        apply (div_le_iff₀ ht).2
        nlinarith [sq_nonneg x])).trans ?_
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) he
    · rw [mollifier, if_neg hx, abs_zero]
      norm_num
  · convert uniform 1 x using 1 <;> norm_num
  · by_cases hx : |x| < 1
    · refine (scaled (n+2) x hx).trans ?_
      let u := 1/(3*(1-x^2))
      have ht := den_pos x hx
      have hu : 0 ≤ u := by dsimp [u]; positivity
      have h₁ := exp_fact u hu n
      have h₂ : u^2 * Real.exp (-u) ≤ 2 := by simpa [Nat.factorial] using exp_fact u hu 2
      have he : u^(n+2) * Real.exp (-2*u) ≤ (n.factorial : ℝ) * 2 := by
        rw [pow_add, show -2*u = -u + -u by ring, Real.exp_add]
        calc
          _ = (u^n * Real.exp (-u)) * (u^2 * Real.exp (-u)) := by ring
          _ ≤ _ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
      have hn : n+1+1 = n+2 := by omega
      rw [hn, Nat.add_sub_cancel]
      refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ ((n+2).factorial : ℝ)*18^(n+2))).trans ?_
      have hp : (18 : ℝ)^n ≤ 36^n := by gcongr <;> norm_num
      have hp' : 4 * (18 : ℝ)^(n+2) ≤ 36^(n+2) := by
        rw [pow_add, pow_add]
        norm_num
        linarith
      nlinarith [mul_le_mul_of_nonneg_right hp' (show 0 ≤ ((n+2).factorial : ℝ) * n.factorial by positivity)]
    · rw [outside _ _ (not_lt.mp hx), abs_zero]
      positivity

private theorem integral_bound (n : ℕ) :
    Integrable (fun x : ℝ => |iteratedDeriv n mollifier x|) ∧
      ∫ x : ℝ, |iteratedDeriv n mollifier x| ≤
        (36 : ℝ)^n * ((n.factorial : ℝ) * ((n-2).factorial : ℝ)) := by
  let f := fun x : ℝ => |iteratedDeriv n mollifier x|
  let K := (36 : ℝ)^n * ((n.factorial : ℝ) * ((n-2).factorial : ℝ))/2
  have hc : Continuous f := (moll_smooth.continuous_iteratedDeriv n (WithTop.coe_le_coe.mpr le_top)).abs
  have hz (x : ℝ) (hx : x ∉ Icc (-1 : ℝ) 1) : f x = 0 := by
    have h : 1 ≤ |x| := by
      by_contra! h
      exact hx ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩
    simp [f, outside n x h]
  have hsub : Function.support f ⊆ Icc (-1 : ℝ) 1 := by
    intro x hx
    by_contra h
    exact hx (hz x h)
  have hs : HasCompactSupport f :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hsub isClosed_Icc)
  have hi := hc.integrable_of_hasCompactSupport hs (μ := volume)
  refine ⟨hi, ?_⟩
  change ∫ x, f x ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  calc
    _ ≤ ∫ _ in Icc (-1 : ℝ) 1, K := by
      exact integral_mono hi.integrableOn
        (integrableOn_const (by simp)) (half_bound n)
    _ = _ := by
      rw [setIntegral_const, measureReal_def, Real.volume_Icc]
      norm_num [K, smul_eq_mul]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_453827_c2.main := by
  refine ⟨moll_deriv, inside_formula, outside, ?_, integral_bound⟩
  intro n x
  exact (uniform n x).trans (by nlinarith [show 0 ≤ (18 : ℝ)^n * (n.factorial : ℝ)^2 by positivity])
