import OMAStatements.S_oeis_a352117
-- Credit: @yongukpark

/-! Yanev and Kotesovec's series for A352117.

Expand the inverse square root by the binomial theorem. On the interval
exp (2x) < 3 / 2, each differentiated series is bounded termwise by a
polynomial times (3 / 4)^k, so it can be differentiated again.
-/

open Filter Topology Finset Real OMA.S_oeis_a352117

private lemma coef_eq (n : ℕ) :
    Ring.choose ((1 / 2 : ℝ) + n - 1) n = (Nat.centralBinom n : ℝ) / 4 ^ n := by
  rw [← Ring.multichoose_eq]
  apply mul_left_cancel₀ (show (n.factorial : ℝ) ≠ 0 by positivity)
  rw [← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, pow_succ, Nat.factorial_succ]
    have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.succ_mul_centralBinom_succ n)
    push_cast at *
    field_simp
    linarith

private noncomputable def c (k : ℕ) : ℝ :=
  (Nat.centralBinom k : ℝ) / 4^k * (1 / 2)^k / √2

private noncomputable def term (n k : ℕ) (x : ℝ) :=
  c k * (2 * (k : ℝ))^n * exp (k * (2 * x))

private lemma base (x : ℝ) (hx : exp (2 * x) < 3 / 2) :
    HasSum (fun k => term 0 k x) (egf x) := by
  have hy : exp (2 * x) / 2 ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, ← ENNReal.ofReal_one, edist_lt_ofReal, dist_zero_right,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have h := (one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2 : ℝ)).hasSum hy
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, coef_eq, zero_add, smul_eq_mul] at h
  convert! h.div_const (√2) using 1
  · funext k
    simp only [term, c, pow_zero, mul_one, exp_nat_mul, div_pow, one_pow]
    ring
  · rw [egf, div_div, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by linarith)]
    ring_nf

theorem OMA.solution : type_of% @OMA.S_oeis_a352117.main := by
  intro n hn
  let t := Set.Iio (log (3 / 2) / 2)
  have ht : IsOpen t := isOpen_Iio
  have h0 : (0 : ℝ) ∈ t := half_pos (log_pos (by norm_num))
  have he (x : ℝ) (hx : x ∈ t) : exp (2 * x) < 3 / 2 := by
    rw [← lt_log_iff_exp_lt (by norm_num)]
    change x < log (3 / 2) / 2 at hx
    linarith
  have bound (m : ℕ) (k : ℕ) (x : ℝ) (hx : x ∈ t) :
      ‖term m k x‖ ≤ 2^m * ((k : ℝ)^m * (3 / 4)^k) := by
    have hc : c k ≤ (1 / 2 : ℝ)^k := by
      have h : (Nat.centralBinom k : ℝ) ≤ 4^k := by exact_mod_cast Nat.centralBinom_le_four_pow k
      have h' : (1 : ℝ) ≤ √2 := by norm_num
      unfold c
      rw [div_le_iff₀ (by positivity)]
      simpa using mul_le_mul_of_nonneg_right (div_le_one_of_le₀ h (by positivity))
        (show 0 ≤ (1 / 2 : ℝ)^k by positivity) |>.trans (le_mul_of_one_le_right (by positivity) h')
    have h : 0 ≤ c k := by unfold c; positivity
    rw [term, Real.norm_of_nonneg (by positivity), exp_nat_mul, mul_right_comm]
    calc
      _ ≤ (1 / 2 : ℝ)^k * (3 / 2)^k * (2 * k)^m := by have := he x hx; gcongr
      _ = _ := by
        rw [← mul_pow, show (1 / 2 : ℝ) * (3 / 2) = 3 / 4 by norm_num, mul_pow (2 : ℝ)]
        ring
  have major (m : ℕ) := (summable_pow_mul_geometric_of_norm_lt_one m
    (by norm_num : ‖(3 / 4 : ℝ)‖ < 1)).mul_left ((2 : ℝ)^m)
  have sums (m : ℕ) : Summable (fun k => term m k 0) :=
    .of_norm_bounded (major m) (fun k => bound m k 0 h0)
  have key (m : ℕ) : iteratedDeriv m egf =ᶠ[𝓝 0] fun x => ∑' k, term m k x := by
    induction m with
    | zero =>
      rw [iteratedDeriv_zero]
      filter_upwards [ht.mem_nhds h0] with x hx
      exact (base x (he x hx)).tsum_eq.symm
    | succ m ih =>
      rw [iteratedDeriv_succ]
      refine ih.deriv.trans ?_
      filter_upwards [ht.mem_nhds h0] with x hx
      have d (k : ℕ) (y : ℝ) (_ : y ∈ t) : HasDerivAt (term m k) (term (m + 1) k y) y := by
        convert! ((((hasDerivAt_id' y).const_mul 2).const_mul (k : ℝ)).exp.const_mul
          (c k * (2 * (k : ℝ))^m)) using 1
        unfold term
        ring
      exact (hasDerivAt_tsum_of_isPreconnected (major (m + 1)) ht isPreconnected_Iio d
        (bound (m + 1)) h0 (sums m) hx).deriv
  have h := (hasSum_nat_add_iff' 1).mpr (sums n).hasSum
  rw [a, (key n).eq_of_nhds]
  simp only [term, mul_zero, exp_zero, mul_one]
  simp only [range_one, sum_singleton, term, Nat.cast_zero, mul_zero, zero_pow hn.ne',
    sub_zero, exp_zero, mul_one] at h
  convert! h using 1
  funext k
  rw [c, Nat.centralBinom_eq_two_mul_choose, Real.rpow_sub (by norm_num),
    Real.rpow_sub (by norm_num), Real.rpow_natCast,
    show (3 : ℝ) * ((k : ℝ) + 1) = ((3 * (k + 1) : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, ← Real.sqrt_eq_rpow, pow_mul]
  push_cast
  rw [mul_pow, div_pow, one_pow, show (2 : ℝ)^3 = 4 * 2 by norm_num, mul_pow]
  ring
