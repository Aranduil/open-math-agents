import OMAReductions.R_wp_grand_riemann_hypothesis_R1_H1_R2_H3_R1

-- Step wp-grand-riemann-hypothesis.R1.H1.R2.H3.R1.H4
-- Credit: @kimihiro64
/-!
Window and autocorrelation transforms, after
constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451,
ForMathlib/Analysis/Mellin/PrimePowerWeight.lean and
ForMathlib/Compatibility02/Zeta.lean.
-/

namespace FieldPrime
open Complex MeasureTheory Set ProbabilityTheory

noncomputable def trap (q x : Real) : Real :=
  8 * volume.real {l : Real | 1 < l /\ l <= 9 / 8 /\ l < x /\ x <= q * l}

noncomputable def corr (q y : Real) : Real :=
  integral (volume.restrict (Ioi (0 : Real))) (fun x => trap q (y * x) * trap q x)

noncomputable def win (q : Real) (z : Complex) : Complex :=
  integral (volume.restrict (Ioc (0 : Real) (Real.log q))) (fun u => exp (z * u))

noncomputable def T (q : Real) (z : Complex) : Complex :=
  8 * (win q z * win (9 / 8) (1 + z))

noncomputable def A (q : Real) (z : Complex) : Complex :=
  T q z * T q (1 - z)

private theorem exp_substitution (g : Real -> Real) :
    integral volume (fun x : Real => Real.exp x * g (Real.exp x)) =
      integral (volume.restrict (Ioi 0)) g := by
  symm
  rw [<- Real.range_exp, <- image_univ]
  simpa using integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn g

theorem A_diff (q : Real) : Differentiable Complex (A q) := by
  have converges (r : Real) : integrableExpSet id (volume.restrict (Ioc 0 (Real.log r))) =
      univ := eq_univ_of_forall fun _ => Continuous.integrableOn_Ioc (by fun_prop)
  have entire (r : Real) : Differentiable Complex (win r) := fun _ =>
    (analyticAt_complexMGF (X := id) (by simp [converges])).differentiableAt
  unfold A T
  fun_prop

theorem win_value {q : Real} (hq : 1 < q) {z : Complex} (hz : Not (z = 0)) :
    win q z = ((q : Complex) ^ z - 1) / z := by
  have pos := one_pos.trans hq
  simp [win, <- intervalIntegral.integral_of_le (Real.log_nonneg hq.le),
    integral_exp_mul_complex hz, cpow_def, pos.ne', ofReal_log pos.le, mul_comm]

theorem A_one {q : Real} (hq : 1 < q) :
    A q 1 = ((17 / 16 * (q - 1) * Real.log q : Real) : Complex) := by
  have h9 : (1 : Real) < 9 / 8 := by norm_num
  have w0 : win q 0 = Real.log q := by simp [win, Real.log_nonneg hq.le]
  have w1 : T q 1 = 17 / 16 * ((q : Complex) - 1) := by
    norm_num [T, win_value hq, win_value h9]
    ring
  have w2 : T q 0 = Real.log q := by
    norm_num [T, w0, win_value h9]
    ring
  rw [A, sub_self, w1, w2]
  push_cast
  rfl

theorem trap_mellin {q : Real} (hq : 1 < q) (z : Complex) :
    let F (u : Real) := (trap q (Real.exp u) : Complex) * exp (z * u)
    Integrable F /\ integral volume F = T q z := by
  let w (r : Real) (s : Complex) := (Ioc 0 (Real.log r)).indicator
    (fun u : Real => exp (s * u))
  have iw (r s) : Integrable (w r s) :=
    (Continuous.integrableOn_Ioc (by fun_prop)).integrable_indicator measurableSet_Ioc
  have val (r s) : integral volume (w r s) = win r s := integral_indicator measurableSet_Ioc
  let mul := ContinuousLinearMap.mul Real Complex
  have cv (u : Real) : (trap q (Real.exp u) : Complex) * exp (z * u) =
      8 * convolution (w (9 / 8) (1 + z)) (w q z) mul volume u := by
    let S := {l : Real | 1 < l /\ l <= 9 / 8 /\ l < Real.exp u /\ Real.exp u <= q * l}
    have mem (x : Real) : Membership.mem S (Real.exp x) <->
        Membership.mem (Ioc 0 (Real.log (9 / 8))) x /\
          Membership.mem (Ioc 0 (Real.log q)) (u - x) := by
      simp [S, Real.le_log_iff_exp_le, one_pos.trans hq, Real.exp_sub,
        -tsub_le_iff_right]
      have iff : Real.exp u / Real.exp x <= q <-> Real.exp u <= q * Real.exp x := by
        constructor
        . intro h
          field_simp at h
          rwa [mul_comm q]
        . intro h
          field_simp
          rwa [mul_comm (Real.exp x)]
      rw [iff]
      tauto
    have positive : S <= Ioi 0 := fun _ h => one_pos.trans h.1
    have length : volume.real S = integral volume
        (fun x : Real => Real.exp x * (S.indicator (fun _ => (1 : Real)) (Real.exp x))) := by
      have hm : MeasurableSet S := by unfold S; measurability
      rw [exp_substitution, setIntegral_indicator hm, inter_eq_right.mpr positive]
      simp
    have integrand (x : Real) :
        ((Real.exp x * S.indicator (fun _ => (1 : Real)) (Real.exp x) : Real) : Complex) *
          exp (z * u) = w (9 / 8) (1 + z) x * w q z (u - x) := by
      by_cases left : Membership.mem (Ioc 0 (Real.log (9 / 8))) x <;>
        by_cases right : Membership.mem (Ioc 0 (Real.log q)) (u - x) <;>
        simp [w, mem, left, right, <- exp_add, -mem_Ioc]
      ring_nf
    unfold trap
    rw [length, ofReal_mul, mul_assoc, <- integral_complex_ofReal, <- integral_mul_const]
    simp [mul, convolution_def, <- integrand]
  have left := iw (9 / 8) (1 + z)
  have right := iw q z
  dsimp only
  simp only [cv, integral_const_mul, integral_convolution mul left right, val]
  exact And.intro ((left.integrable_convolution mul right).const_mul 8)
    (by simp [T, mul, mul_comm])

theorem corr_mellin {q : Real} (hq : 1 < q) (z : Complex) :
    let F (u : Real) := (corr q (Real.exp (-u)) : Complex) * exp (-(z * u))
    Integrable F /\ integral volume F = A q z := by
  let f (s : Complex) (u : Real) := (trap q (Real.exp u) : Complex) * exp (s * u)
  let mul := ContinuousLinearMap.mul Real Complex
  have cv (u : Real) : (corr q (Real.exp (-u)) : Complex) * exp (-(z * u)) =
      convolution (f (1 - z)) (fun x => f z (-x)) mul volume u := by
    rw [corr, <- exp_substitution, <- integral_complex_ofReal, <- integral_mul_const]
    rw [convolution_def]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro t
    have ht : Real.exp (-u) * Real.exp t = Real.exp (-(u - t)) := by
      rw [<- Real.exp_add]; congr 1; ring
    simp only [f, mul, ContinuousLinearMap.mul_apply', ht, ofReal_mul, ofReal_exp,
      ofReal_neg, ofReal_sub]
    simp only [sub_mul, one_mul, mul_neg, mul_sub, exp_sub, exp_neg]
    field_simp
  have left := trap_mellin hq z
  have right := trap_mellin hq (1 - z)
  dsimp only
  simp only [cv]
  have h1 : Integrable (f (1 - z)) := right.1
  have h2 : Integrable (f z) := left.1
  have v1 : integral volume (f (1 - z)) = T q (1 - z) := right.2
  have v2 : integral volume (f z) = T q z := left.2
  refine And.intro (h1.integrable_convolution mul h2.comp_neg) ?_
  rw [integral_convolution mul h1 h2.comp_neg, integral_neg_eq_self (f z), v1, v2]
  exact mul_comm _ _

end FieldPrime

/-! The smooth and rough parts of the scalar prime sum, after
constantterm/gln ForMathlib/LFunction/PrimeError.lean at
9924a353b78b2920c20fdf585ae0e302d6206451. -/

namespace FieldPrime
open Complex MeasureTheory Set LSeries ArithmeticFunction EulerProduct
open scoped Classical

private theorem integrable_sum (mu : Measure Real) (M : Nat -> Real -> Complex)
    (hi : forall i, Integrable (M i) mu)
    (hs : Summable fun i => integral mu (fun u => Norm.norm (M i u))) :
    Integrable (fun u => tsum (fun i => M i u)) mu := by
  refine And.intro (AEStronglyMeasurable.tsum fun i => (hi i).1) ?_
  apply lt_of_le_of_lt (lintegral_mono fun u => enorm_tsum_le_tsum_enorm)
  rw [lintegral_tsum fun i => (hi i).1.enorm]
  simp_rw [<- ofReal_integral_norm_eq_lintegral_enorm (hi _)]
  exact hs.tsum_ofReal_lt_top

private theorem integrate_shifts (W : Real -> Complex) (hW : Integrable W)
    (a : Nat -> Complex) (ha : Summable a) (v : Nat -> Real) :
    Integrable (fun u => tsum fun i => a i * W (v i + u)) /\
    integral volume (fun u => tsum fun i => a i * W (v i + u)) =
      tsum a * integral volume W := by
  have hi (i) := (hW.comp_add_left (v i)).const_mul (a i)
  have hn : Summable (fun i => integral volume (fun u => Norm.norm (a i * W (v i + u)))) := by
    simpa [integral_const_mul, integral_add_left_eq_self (fun x => Norm.norm (W x))]
      using ha.norm.mul_right (integral volume (fun x => Norm.norm (W x)))
  refine And.intro (integrable_sum volume _ hi hn) ?_
  rw [<- integral_tsum_of_summable_integral_norm hi hn]
  simp [integral_const_mul, integral_add_left_eq_self, tsum_mul_right]

private theorem kernel_series {q : Real} (hq : 1 < q)
    (a : Nat -> Complex) (h0 : a 0 = 0) (s : Complex) (conv : LSeriesSummable a s) :
    let F (u : Real) := (tsum fun n : Nat => a n * corr q (n / Real.exp u)) * exp (-(s * u))
    Integrable F /\ integral volume F = LSeries a s * A q s := by
  let W (u : Real) := (corr q (Real.exp (-u)) : Complex) * exp (-(s * u))
  have key (u : Real) (n : Nat) : a n * corr q (n / Real.exp u) * exp (-(s * u)) =
      term a s n * W (-Real.log n + u) := by
    by_cases hn : n = 0
    . simp [hn, h0]
    have hp : 0 < n := Nat.pos_of_ne_zero hn
    have ratio : Real.exp (-(-Real.log n + u)) = n / Real.exp u := by
      simp [neg_add_eq_sub, Real.exp_sub, Real.exp_log, hp]
    have ne : Not ((n : Complex) = 0) := Nat.cast_ne_zero.mpr hn
    have power : exp (-(s * ((-Real.log n + u : Real) : Complex))) =
        (n : Complex) ^ s * exp (-(s * u)) := by
      rw [cpow_def_of_ne_zero ne, <- exp_add]
      push_cast
      congr 1
      ring
    have pn : Not ((n : Complex) ^ s = 0) := by
      rw [cpow_def_of_ne_zero ne]
      exact exp_ne_zero _
    simp only [W, ratio, power, term_of_ne_zero hn]
    field_simp
  have hw : Integrable W /\ integral volume W = A q s := corr_mellin hq s
  dsimp only
  simp only [<- tsum_mul_right, key, <- hw.2]
  exact integrate_shifts W hw.1 (term a s) conv (fun m => -Real.log m)

noncomputable def vm (m : Nat) : Complex := (vonMangoldt m : Real)

noncomputable def small (Q : Nat) := (Nat.smoothNumbers (Q + 1)).indicator vm

theorem small_conv (Q : Nat) (s : Complex) (hs : 0 < s.re) :
    LSeriesSummable (small Q) s := by
  let N := Q + 1
  have bound (n) (mem : Membership.mem (Nat.smoothNumbers N) n) :
      Norm.norm (vm n) <= (N : Real) := by
    rw [vm, norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg, vonMangoldt_apply]
    split
    . rename_i h
      have lt := Nat.mem_smoothNumbers'.mp mem _ (n.minFac_prime h.ne_one) n.minFac_dvd
      exact (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr lt.le)
    . exact Nat.cast_nonneg _
  have lt {p : Nat} (hp : p.Prime) : Norm.norm ((p : Complex) ^ (-s)) < 1 := by
    rw [norm_natCast_cpow_of_pos hp.pos, neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (neg_lt_zero.mpr hs)
  let ch := (riemannZetaSummandHom (ne_zero_of_re_pos hs)).toMonoidHom
  have euler : Summable fun m : Nat.smoothNumbers N => Norm.norm ((m : Complex) ^ (-s)) :=
    (summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric (f := ch) lt N).1
  have eq : term (small Q) s = (Nat.smoothNumbers N).indicator (term vm s) := by
    funext m
    by_cases mem : Membership.mem (Nat.smoothNumbers N) m <;> simp [N] at mem <;>
      simp [term, small, N, mem]
  rw [LSeriesSummable, eq, <- summable_subtype_iff_indicator]
  refine (euler.mul_left (N : Real)).of_norm_bounded fun m => ?_
  change Norm.norm (term vm s m.val) <= _
  rw [term_of_ne_zero m.property.1, div_eq_mul_inv, <- cpow_neg, norm_mul]
  exact mul_le_mul_of_nonneg_right (bound m.val m.property) (norm_nonneg _)

private theorem trap_support {q y : Real} (hq : 1 < q) (hne : Not (trap q y = 0)) :
    1 < y /\ y <= 2 * q := by
  have hex := nonempty_of_measureReal_ne_zero (right_ne_zero_of_mul hne)
  have ht := hex.choose_spec
  exact And.intro (lt_trans ht.1 ht.2.2.1)
    (ht.2.2.2.trans (by nlinarith [ht.2.1]))

private theorem corr_support {q y : Real} (hq : 1 < q) (hne : Not (corr q y = 0)) :
    y <= 2 * q := by
  have h := exists_ne_zero_of_integral_ne_zero hne
  have hm := trap_support hq (left_ne_zero_of_mul h.choose_spec)
  have h1 := (trap_support hq (right_ne_zero_of_mul h.choose_spec)).1
  have hy := pos_of_mul_pos_left (one_pos.trans hm.1) (one_pos.trans h1).le
  exact (le_mul_of_one_le_right hy.le h1.le).trans hm.2

noncomputable def coefs (b : Nat -> Real) (n : Nat) : Complex := b n

noncomputable def trunc (b : Nat -> Real) (Q : Nat) :=
  (Nat.smoothNumbers (Q + 1)).indicator (coefs b)

theorem compare_series (a b : Nat -> Complex) (d : Real)
    (h : forall n, Norm.norm (a n) <= d * Norm.norm (b n))
    (s : Complex) (hb : LSeriesSummable b s) : LSeriesSummable a s := by
  apply ((show Summable (term b s) from hb).norm.mul_left d).of_norm_bounded
  intro n
  by_cases hn : n = 0
  . simp [hn]
  rw [term_of_ne_zero hn, term_of_ne_zero hn, norm_div, norm_div, <- mul_div_assoc]
  exact div_le_div_of_nonneg_right (h n) (norm_nonneg _)

theorem small_control (b : Nat -> Real) (d : Real)
    (bound : forall n, Norm.norm (coefs b n) <= d * Norm.norm (vm n))
    (Q : Nat) (s : Complex) (hs : 0 < s.re) : LSeriesSummable (trunc b Q) s := by
  refine compare_series _ (small Q) d ?_ s (small_conv Q s hs)
  intro n
  by_cases hn : Membership.mem (Nat.smoothNumbers (Q + 1)) n
  . simpa only [trunc, small, indicator_of_mem hn] using bound n
  . simp [trunc, small, hn]

theorem small_reg (b : Nat -> Real) (d : Real)
    (bound : forall n, Norm.norm (coefs b n) <= d * Norm.norm (vm n))
    (Q : Nat) : AnalyticOnNhd Complex (LSeries (trunc b Q)) {s : Complex | 0 < s.re} := by
  have hr := abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (f := trunc b Q)
    (x := 0) (fun y hy => small_control b d bound Q y hy)
  intro s hs
  change 0 < s.re at hs
  exact LSeries_analyticOnNhd _ s (hr.trans_lt (by exact_mod_cast hs))

noncomputable def rough (b : Nat -> Real) (Q : Nat) : Nat -> Real :=
  (compl (Nat.smoothNumbers (Q + 1))).indicator b

noncomputable def prime_sum (b : Nat -> Real) (q : Real) (Q : Nat) (u : Real) : Real :=
  tsum fun n : Nat => rough b Q n * corr q (n / Real.exp u)

theorem prime_integral (b : Nat -> Real) (hb : b 0 = 0)
    (q : Real) (hq : 1 < q) (Q : Nat) (hQ : (2 * q) ^ 2 <= Q)
    (s : Complex) (all : LSeriesSummable (coefs b) s)
    (few : LSeriesSummable (trunc b Q) s) :
    let F (u : Real) := (prime_sum b q Q u : Complex) * exp (-(s * u))
    IntegrableOn F (Ioi 0) /\
      integral (volume.restrict (Ioi 0)) F =
        (LSeries (coefs b) s - LSeries (trunc b Q) s) * A q s := by
  let a (n : Nat) : Complex := (rough b Q n : Real)
  have aeq : a = coefs b - trunc b Q := by
    funext n
    by_cases h : Membership.mem (Nat.smoothNumbers (Q + 1)) n <;> simp [a, coefs, trunc, rough, h]
  have h0 : a 0 = 0 := by
    rw [aeq]
    simp [coefs, trunc, indicator_apply, hb]
  have ha : LSeriesSummable a s := by rw [aeq]; exact all.sub few
  have h := kernel_series hq a h0 s ha
  let F (u : Real) := (prime_sum b q Q u : Complex) * exp (-(s * u))
  have conv : Integrable F /\ integral volume F = LSeries a s * A q s := by
    simpa only [F, prime_sum, ofReal_tsum, ofReal_mul, a] using h
  have vanish (u : Real) (hu : Not (Membership.mem (Ioi 0) u)) : F u = 0 := by
    have hsmall (n : Nat) : rough b Q n * corr q (n / Real.exp u) = 0 := by
      by_cases hn : n = 0
      . have zero : rough b Q 0 = 0 := ofReal_eq_zero.mp h0
        rw [hn, zero, zero_mul]
      by_cases hc : corr q (n / Real.exp u) = 0
      . rw [hc, mul_zero]
      have low := corr_support hq hc
      have pos := Real.exp_pos u
      have limit : Real.exp u <= 1 := Real.exp_le_one_iff.mpr (le_of_not_gt hu)
      have nb : (n : Real) <= 2 * q * Real.exp u := by
        field_simp at low
        nlinarith
      have nq : (n : Real) <= Q := by
        nlinarith [mul_le_mul_of_nonneg_left limit (by linarith : 0 <= 2 * q)]
      have sm := Nat.mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero hn)
        (Nat.lt_succ_of_le (show n <= Q by exact_mod_cast nq))
      simp [rough, sm]
    simp [F, prime_sum, hsmall]
  refine And.intro conv.1.integrableOn ?_
  change integral (volume.restrict (Ioi 0)) F = _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero vanish, conv.2, aeq, LSeries_sub all few]

private theorem basic_integral (r s : Complex) (h : r.re < s.re) :
    IntegrableOn (fun u : Real => exp (r * u) * exp (-(s * u))) (Ioi 0) /\
    integral (volume.restrict (Ioi (0 : Real)))
      (fun u => exp (r * u) * exp (-(s * u))) = 1 / (s - r) := by
  have hr : (r - s).re < 0 := by simpa
  have eq (u : Real) : exp (r * u) * exp (-(s * u)) = exp ((r - s) * u) := by
    rw [<- exp_add, sub_mul, sub_eq_add_neg]
  simp_rw [eq]
  refine And.intro (integrableOn_exp_mul_complex_Ioi hr 0) ?_
  rw [integral_exp_mul_complex_Ioi hr 0]
  simp only [ofReal_zero, mul_zero, exp_zero, <- neg_sub s r, neg_div_neg_eq]

theorem pole_integral (s : Complex) (hs : 1 < s.re) :
    let G (u : Real) := ((Real.exp u : Complex) + 1) * exp (-(s * u))
    IntegrableOn G (Ioi 0) /\
    integral (volume.restrict (Ioi (0 : Real))) G = 1 / (s - 1) + 1 / s := by
  have ha := basic_integral 1 s hs
  have hb := basic_integral 0 s (one_pos.trans hs)
  have hi := ha.1.add hb.1
  have he := integral_add ha.1 hb.1
  rw [ha.2, hb.2] at he
  dsimp only
  rw [show (fun u : Real => ((Real.exp u : Complex) + 1) * exp (-(s * u))) =
      ((fun u : Real => exp (1 * u) * exp (-(s * u))) +
       (fun u : Real => exp (0 * u) * exp (-(s * u)))) by
        funext u; simp [add_mul, ofReal_exp]]
  rw [sub_zero] at he
  exact And.intro hi he


theorem measurable_series (b : Nat -> Real) (q : Real) (Q : Nat) :
    Measurable (prime_sum b q Q) := by
  have ht : Measurable (trap q) := by
    let U := {p : Prod Real Real | 1 < p.2 /\ p.2 <= 9 / 8 /\ p.2 < p.1 /\ p.1 <= q * p.2}
    have hu : MeasurableSet U := by unfold U; measurability
    let g := U.indicator (fun _ => (1 : Real))
    have hg : Measurable g := measurable_const.indicator hu
    have eq : trap q = fun y : Real =>
        8 * integral volume (fun x : Real => g (y, x)) := by
      funext y
      let V := {x : Real | 1 < x /\ x <= 9 / 8 /\ x < y /\ y <= q * x}
      have hv : MeasurableSet V := by unfold V; measurability
      have h : (fun x : Real => g (y, x)) = V.indicator (1 : Real -> Real) := by
        funext x
        simp [g, U, V, indicator_apply]
      rw [h, integral_indicator_one hv]
      rfl
    rw [eq]
    exact measurable_const.mul (hg.stronglyMeasurable.integral_prod_right').measurable
  have hw : Measurable (corr q) := by
    have hg : Measurable (fun p : Prod Real Real => trap q (p.1 * p.2) * trap q p.2) :=
      (ht.comp (measurable_fst.mul measurable_snd)).mul (ht.comp measurable_snd)
    exact (hg.stronglyMeasurable.integral_prod_right').measurable
  exact Measurable.tsum (fun n => measurable_const.mul (hw.comp
    (show Measurable (fun u : Real => (n : Real) / Real.exp u) by fun_prop)))

open NumberField Filter

theorem zeta_derivative (K : Type) [Field K] [NumberField K] (s : Complex)
    (hs : 1 < s.re) :
    logDeriv (fun z => (z - 1) * dedekindZeta K z) s =
      1 / (s - 1) + logDeriv (dedekindZeta K) s := by
  have nz : Not (dedekindZeta K s = 0) := by
    have h := OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2.three_four_one K s.re hs
      (s - s.re) (by simp)
    intro bad
    simp [bad] at h
    exact (not_le_of_gt zero_lt_one) h
  let a (n : Nat) : Complex := Nat.card {I : Ideal (RingOfIntegers K) // I.absNorm = n}
  have bound : abscissaOfAbsConv a <= ((1 : Real) : EReal) := by
    refine abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (f := a) (x := 1) ?_
    intro y hy
    have h := (((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
      (ofReal_ne_zero.2 (dedekindZeta_residue_ne_zero K))).and (Ioc_mem_nhdsGT hy)).exists
    have ht := h.choose_spec
    refine LSeriesSummable.of_re_le_re (s := (h.choose : Complex)) ht.2.2 ?_
    by_contra hdiv
    exact right_ne_zero_of_mul ht.1 (tsum_eq_zero_of_not_summable hdiv)
  have hd : DifferentiableAt Complex (dedekindZeta K) s :=
    (LSeries_analyticOnNhd a s (bound.trans_lt (by exact_mod_cast hs))).differentiableAt
  have hm : Not (s - 1 = 0) := ne_zero_of_re_pos (by simpa)
  have h1 : HasDerivAt (fun z : Complex => z - 1) 1 s :=
    (hasDerivAt_id' s).sub_const _
  rw [logDeriv_mul (f := fun z => z - 1) (g := dedekindZeta K) s hm nz
    h1.differentiableAt hd, logDeriv_apply (fun z => z - 1), h1.deriv]

theorem cleared (q : Real) (hq : 1 < q) (s : Complex) :
    let N (z : Complex) :=
      8 * ((q : Complex) ^ z - 1) * (((9 / 8 : Real) : Complex) ^ (1 + z) - 1)
    let D (z : Complex) := z * (1 + z)
    D s * D (1 - s) * A q s = N s * N (1 - s) := by
  intro N D
  have clear (z : Complex) : D z * T q z = N z := by
    by_cases h0 : z = 0
    . simp [D, N, h0]
    by_cases h1 : 1 + z = 0
    . simp [D, N, h1]
    have h9 : (1 : Real) < 9 / 8 := by norm_num
    unfold D N T
    rw [win_value hq h0, win_value h9 h1]
    field_simp
  unfold A
  rw [mul_mul_mul_comm, clear s, clear (1 - s)]

theorem signed (z a b c l : Complex) :
    (a - c) / (z - 1) - a * b - c / z -
        ((-l - b) * a - c * (1 / (z - 1) + 1 / z)) =
      a * (1 / (z - 1) + l) := by
  simp only [div_eq_mul_inv]
  ring

theorem analytic_part : OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2_H3_R1.H4 := by
  intro K _ _ b data series q hq Q hQ
  let d := data.choose
  have le : forall n, 0 <= b n /\ b n <= d * vonMangoldt n := data.choose_spec.2
  have b0 : b 0 = 0 := le_antisymm (by simpa using (le 0).2) (le 0).1
  have bound (n : Nat) : Norm.norm (coefs b n) <= d * Norm.norm (vm n) := by
    rw [coefs, vm, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (le n).1, abs_of_nonneg vonMangoldt_nonneg]
    exact (le n).2
  let c : Real := 17 / 16 * (q - 1) * Real.log q
  let f (u : Real) : Complex := ((prime_sum b q Q u - c * (Real.exp u + 1) : Real) : Complex)
  have mf : Measurable f := measurable_ofReal.comp
    ((measurable_series b q Q).sub (show Measurable (fun u : Real => c * (Real.exp u + 1)) by
      fun_prop))
  let J (s : Complex) :=
    dslope (A q) 1 s - A q s * LSeries (trunc b Q) s - (c : Complex) / s
  have reg : AnalyticOnNhd Complex J {s : Complex | 0 < s.re} := by
    have hd : Differentiable Complex (dslope (A q) 1) :=
      differentiableOn_univ.mp ((differentiableOn_dslope univ_mem).mpr
        (A_diff q).differentiableOn)
    intro s hs
    have hn : Not (s = 0) := ne_zero_of_re_pos hs
    exact ((hd.analyticAt s).fun_sub (((A_diff q).analyticAt s).fun_mul
      (small_reg b d bound Q s hs))).fun_sub (analyticAt_const.fun_div analyticAt_id hn)
  refine And.intro mf (Exists.intro J (And.intro reg ?_))
  intro N D s hs
  let mu := volume.restrict (Ioi (0 : Real))
  let V (u : Real) := (prime_sum b q Q u : Complex) * exp (-(s * u))
  let R (u : Real) := ((Real.exp u : Complex) + 1) * exp (-(s * u))
  have all := compare_series _ vm d bound s (LSeriesSummable_vonMangoldt hs)
  have few := small_control b d bound Q s (one_pos.trans hs)
  have prime : Integrable V mu /\ integral mu V =
      (LSeries (coefs b) s - LSeries (trunc b Q) s) * A q s :=
    prime_integral b b0 q hq Q hQ s all few
  have pole : Integrable R mu /\ integral mu R = 1 / (s - 1) + 1 / s := pole_integral s hs
  have split : (fun u : Real => f u * exp (-(s * u))) =
      fun u => V u - (c : Complex) * R u := by
    funext u
    unfold f V R
    push_cast
    ring
  have laplace : J s - integral mu (fun u : Real => f u * exp (-(s * u))) =
      A q s * logDeriv (fun z => (z - 1) * dedekindZeta K z) s := by
    have hc : A q 1 = (c : Complex) := A_one hq
    have hm : Not (s - 1 = 0) := ne_zero_of_re_pos (by simpa)
    have l : LSeries (coefs b) s = -logDeriv (dedekindZeta K) s := series s hs
    unfold J
    rw [split, integral_sub prime.1 (pole.1.const_mul (c : Complex)), integral_const_mul,
      prime.2, pole.2, l, zeta_derivative K s hs, dslope_of_ne _ (sub_ne_zero.mp hm),
      slope_def_field, hc]
    exact signed _ _ _ _ _
  change D s * D (1 - s) * (J s - integral mu (fun u => f u * exp (-(s * u)))) =
    N s * N (1 - s) * logDeriv (fun z => (z - 1) * dedekindZeta K z) s
  have id : D s * D (1 - s) * A q s = N s * N (1 - s) := cleared q hq s
  rw [laplace, <- mul_assoc, id]

end FieldPrime

theorem OMA.solution : OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2_H3_R1.H4 := by
  exact FieldPrime.analytic_part
