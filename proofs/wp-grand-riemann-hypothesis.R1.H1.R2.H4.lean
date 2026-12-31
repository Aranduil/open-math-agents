import OMAReductions.R_wp_grand_riemann_hypothesis_R1_H1_R2

-- Step wp-grand-riemann-hypothesis.R1.H1.R2.H4
-- Credit: @kimihiro64
/-!
Window and autocorrelation transforms, after
constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451,
ForMathlib/Analysis/Mellin/PrimePowerWeight.lean and
ForMathlib/Compatibility02/Zeta.lean.
-/

namespace RationalPrime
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

end RationalPrime

/-! The smooth and rough parts of the scalar prime sum, after
constantterm/gln ForMathlib/LFunction/PrimeError.lean at
9924a353b78b2920c20fdf585ae0e302d6206451. -/

namespace RationalPrime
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

theorem small_analytic (Q : Nat) : AnalyticOnNhd Complex (LSeries (small Q))
    {s : Complex | 0 < s.re} := by
  have hr := abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (f := small Q)
    (x := 0) (fun y hy => small_conv Q y hy)
  intro s hs
  change 0 < s.re at hs
  exact LSeries_analyticOnNhd _ s (hr.trans_lt (by exact_mod_cast hs))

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

noncomputable def rough (Q : Nat) : Nat -> Real :=
  (compl (Nat.smoothNumbers (Q + 1))).indicator vonMangoldt

noncomputable def prime_sum (q : Real) (Q : Nat) (u : Real) : Real :=
  tsum fun n : Nat => rough Q n * corr q (n / Real.exp u)

theorem prime_integral (q : Real) (hq : 1 < q) (Q : Nat) (hQ : (2 * q) ^ 2 <= Q)
    (s : Complex) (hs : 1 < s.re) :
    let F (u : Real) := (prime_sum q Q u : Complex) * exp (-(s * u))
    IntegrableOn F (Ioi 0) /\
      integral (volume.restrict (Ioi 0)) F =
        (-deriv riemannZeta s / riemannZeta s - LSeries (small Q) s) * A q s := by
  let a (n : Nat) : Complex := (rough Q n : Real)
  have aeq : a = vm - small Q := by
    funext n
    by_cases h : Membership.mem (Nat.smoothNumbers (Q + 1)) n <;> simp [a, vm, small, rough, h]
  have h0 : a 0 = 0 := by
    rw [aeq]
    simp [vm, small, indicator_apply]
  have all : LSeriesSummable vm s := LSeriesSummable_vonMangoldt hs
  have few := small_conv Q s (one_pos.trans hs)
  have ha : LSeriesSummable a s := by rw [aeq]; exact all.sub few
  have h := kernel_series hq a h0 s ha
  let F (u : Real) := (prime_sum q Q u : Complex) * exp (-(s * u))
  have conv : Integrable F /\ integral volume F = LSeries a s * A q s := by
    simpa only [F, prime_sum, ofReal_tsum, ofReal_mul, a] using h
  have vanish (u : Real) (hu : Not (Membership.mem (Ioi 0) u)) : F u = 0 := by
    have hsmall (n : Nat) : rough Q n * corr q (n / Real.exp u) = 0 := by
      by_cases hn : n = 0
      . have zero : rough Q 0 = 0 := ofReal_eq_zero.mp h0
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
  have le : LSeries vm s = -deriv riemannZeta s / riemannZeta s :=
    LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  rw [le]

end RationalPrime

namespace RationalPrime
open Complex MeasureTheory Set Filter

theorem exists_regular : Exists fun Z : Complex -> Complex =>
    Differentiable Complex Z /\ forall s : Complex, 1 < s.re ->
      Z s = (s - 1) * riemannZeta s /\
      deriv Z s = riemannZeta s + (s - 1) * deriv riemannZeta s := by
  classical
  let f (s : Complex) := (s - 1) * riemannZeta s
  let F := nhdsWithin (1 : Complex) (compl {1})
  let Z := Function.update f 1 (F.limUnder f)
  have h : DifferentiableOn Complex f (univ \ {1}) := by
    intro s hs
    have ne : Not (s = 1) := hs.2
    exact ((differentiableAt_id.sub_const _).mul
      (differentiableAt_riemannZeta ne)).differentiableWithinAt
  have diff : Differentiable Complex Z := by
    apply differentiableOn_univ.mp
    apply Complex.differentiableOn_update_limUnder_of_isLittleO univ_mem h
    apply Asymptotics.isLittleO_of_tendsto
    . intro x hx
      have eq : x = 1 := sub_eq_zero.mp (inv_eq_zero.mp hx)
      rw [eq, sub_self]
    . have tf : Tendsto f F (nhds 1) := riemannZeta_residue_one
      have ts : Tendsto (fun z : Complex => z - 1) F (nhds (1 - 1)) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).sub_const 1
      simpa only [div_inv_eq_mul, sub_self, mul_zero] using
        (tf.sub_const (f 1)).mul ts
  refine Exists.intro Z (And.intro diff ?_)
  intro s hs
  have ne (z : Complex) (hz : 1 < z.re) : Not (z = 1) := by
    intro e
    rw [e, one_re] at hz
    exact lt_irrefl _ hz
  have agree : Filter.EventuallyEq (nhds s) Z f :=
    eventually_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds hs)
      fun z hz => Function.update_of_ne (ne z hz) _ _
  refine And.intro agree.eq_of_nhds ?_
  rw [agree.deriv_eq]
  have hd := ((hasDerivAt_id' s).sub_const 1).mul
    (differentiableAt_riemannZeta (ne s hs)).hasDerivAt
  simpa [f] using! hd.deriv

private theorem integral_derivative (f : Real -> Complex)
    (conv : forall s : Complex, 1 < s.re ->
      IntegrableOn (fun u : Real => f u * exp (-(s * u))) (Set.Ioi 0))
    (s : Complex) (hs : 1 < s.re) :
    IntegrableOn (fun u : Real => -(u : Complex) * f u * exp (-(s * u))) (Set.Ioi 0) /\
    HasDerivAt (fun z : Complex => integral (volume.restrict (Set.Ioi (0 : Real)))
        (fun u => f u * exp (-(z * u))))
      (integral (volume.restrict (Set.Ioi (0 : Real)))
        (fun u => -(u : Complex) * f u * exp (-(s * u)))) s := by
  let mu := volume.restrict (Set.Ioi (0 : Real))
  let F (z : Complex) (u : Real) := f u * exp (-(z * u))
  let G (z : Complex) (u : Real) := F z u * (-(u : Complex))
  let U := {s : Complex | 1 < s.re}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_re
  let a := (s.re + 1) / 2
  let d := (s.re - a) / 2
  have ha : 1 < a := by unfold a; linarith
  have hd : 0 < d := by unfold d a; linarith
  let S := {z : Complex | a + d < z.re}
  have hn : Membership.mem (nhds s) S :=
    (isOpen_lt continuous_const continuous_re).mem_nhds
      (show a + d < s.re by unfold d a; linarith)
  have fa : Integrable (F a) mu := conv a ha
  have fs : Integrable (F s) mu := conv s hs
  have hm : Filter.Eventually (fun z => AEStronglyMeasurable (F z) mu) (nhds s) :=
    eventually_of_mem (ho.mem_nhds hs) fun z hz => (conv z hz).1
  have gm : AEStronglyMeasurable (G s) mu := fs.1.mul (by fun_prop)
  have derivG (u : Real) (z : Complex) : HasDerivAt (fun w => F w u) (G z u) z := by
    simpa only [F, G, Pi.neg_apply, mul_neg, mul_assoc] using!
      ((hasDerivAt_mul_const (x := z) (u : Complex)).neg.cexp.const_mul (f u))
  have domination (u : Real) (hu : 0 < u) (z : Complex) (hz : Membership.mem S z) :
      Norm.norm (G z u) <= Norm.norm (F a u) / d := by
    change a + d < z.re at hz
    have e : u * d <= Real.exp ((z.re - a) * u) := by
      have l : d <= z.re - a := by linarith
      linarith only [mul_le_mul_of_nonneg_right l hu.le, Real.add_one_le_exp ((z.re - a) * u)]
    have main : Real.exp (-(z.re * u)) * (u * d) <= Real.exp (-(a * u)) := by
      apply (mul_le_mul_of_nonneg_left e (Real.exp_pos (-(z.re * u))).le).trans_eq
      rw [<- Real.exp_add]
      congr 1
      ring
    apply le_of_mul_le_mul_right _ hd
    rw [show Norm.norm (F a u) / d * d = Norm.norm (F a u) by field_simp]
    simp only [G, F, norm_mul, norm_neg, norm_exp, neg_re, mul_re, ofReal_re, ofReal_im,
      mul_zero, sub_zero, norm_real, Real.norm_eq_abs, abs_of_pos hu, mul_assoc]
    exact mul_le_mul_of_nonneg_left main (norm_nonneg _)
  have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) hn hm fs gm
    (h_bound := (ae_restrict_mem measurableSet_Ioi).mono (fun u hu => domination u hu))
    (fa.norm.div_const d) (Filter.Eventually.of_forall fun u z _ => derivG u z)
  have geq : G s = fun u : Real => -(u : Complex) * f u * exp (-(s * u)) := by
    funext u
    unfold G F
    ring
  rw [geq] at hder
  exact hder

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

theorem linear_integral (s : Complex) (hs : 1 < s.re) :
    let G (u : Real) := (u : Complex) * (Real.exp (u / 2) : Complex) * exp (-(s * u))
    IntegrableOn G (Ioi 0) /\
    integral (volume.restrict (Ioi (0 : Real))) G = 1 / (s - 1 / 2) ^ 2 := by
  let r : Complex := 1 / 2
  have hr : r.re < 1 := by norm_num [r]
  let g (u : Real) := exp (r * u)
  let L (z : Complex) := integral (volume.restrict (Ioi (0 : Real)))
    (fun u => g u * exp (-(z * u)))
  have hd := integral_derivative g (fun z hz => (basic_integral r z (hr.trans hz)).1) s hs
  have hL : Filter.EventuallyEq (nhds s) L (fun z => 1 / (z - r)) :=
    eventually_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds (hr.trans hs))
      fun z hz => (basic_integral r z hz).2
  have ne : Not (s - r = 0) := fun e => (hr.trans hs).ne (congrArg re (sub_eq_zero.mp e).symm)
  have hv : deriv L s = -1 / (s - r) ^ 2 := by
    rw [hL.deriv_eq]
    simpa [one_div] using! (((hasDerivAt_id' s).sub_const r).inv ne).deriv
  have ge (u : Real) : g u = Real.exp (u / 2) := by
    rw [ofReal_exp]
    unfold g r
    congr 1
    push_cast
    ring
  dsimp only
  have di := hd.2.deriv
  change deriv L s = _ at di
  rw [hv] at di
  simp only [ge, neg_mul, integral_neg, neg_div, neg_inj] at di
  refine And.intro ?_ di.symm
  have hi : IntegrableOn (fun u : Real =>
      -(-(u : Complex) * g u * exp (-(s * u)))) (Ioi 0) := hd.1.neg
  simpa only [ge, neg_mul, neg_neg] using hi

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

end RationalPrime

namespace RationalPrime
open Complex Filter MeasureTheory Set

private theorem combine_terms (z v p a c b k : Complex)
    (hz : Not (z = 0)) (hv : Not (v = 0))
    (hs : Not (z - 1 = 0)) :
    k * (1 / (z - 1 / 2) ^ 2) - ((-p / v - b) * a - c * (1 / (z - 1) + 1 / z)) =
      (k * ((z - 1) * v) / (z - 1 / 2) ^ 2 + a * (v + (z - 1) * p) +
        ((z - 1) * v) * (a * b - (a - c) / (z - 1) + c / z)) / ((z - 1) * v) := by
  field_simp
  ring

theorem scalar : OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2.H4 := by
  intro q hq Q hQ C _
  let c : Real := 17 / 16 * (q - 1) * Real.log q
  let h (u : Real) := 2 * C * u * Real.exp (u / 2) -
    (prime_sum q Q u - c * (Real.exp u + 1))
  let U := Metric.ball (3 / 2 : Complex) 1
  let Z := exists_regular.choose
  have hZ : Differentiable Complex Z := exists_regular.choose_spec.1
  let k : Complex := ((2 * C : Real) : Complex)
  let M (s : Complex) :=
    k * Z s / (s - 1 / 2) ^ 2 + A q s * deriv Z s +
      Z s * (A q s * LSeries (small Q) s - dslope (A q) 1 s + (c : Complex) / s)
  have regular : DifferentiableOn Complex M U := by
    have hd : Differentiable Complex (dslope (A q) 1) :=
      differentiableOn_univ.mp ((differentiableOn_dslope univ_mem).mpr
        (A_diff q).differentiableOn)
    intro s hs
    have pos : 1 / 2 < s.re := by
      change dist s (3 / 2 : Complex) < 1 at hs
      rw [dist_comm, dist_eq_norm] at hs
      have v := (re_le_norm _).trans_lt hs
      norm_num at v
      linarith
    have hn : Not (s = 0) := ne_zero_of_re_pos (by linarith)
    have ht : Not (s - 1 / 2 = 0) := ne_zero_of_re_pos (by norm_num; linarith)
    have hsml := (small_analytic Q s (show 0 < s.re by linarith)).differentiableAt
    have ha := A_diff q
    have hz' := hZ.deriv
    apply DifferentiableAt.differentiableWithinAt
    unfold M
    have d1 : DifferentiableAt Complex (fun y => k * Z y / (y - 1 / 2) ^ 2) s :=
      ((differentiableAt_const k).mul (hZ s)).div
        ((differentiableAt_id.sub_const _).pow _) (pow_ne_zero 2 ht)
    have d2 : DifferentiableAt Complex (fun y => A q y * deriv Z y) s :=
      (ha s).mul (hz' s)
    have d3 : DifferentiableAt Complex (fun y => (c : Complex) / y) s :=
      (differentiableAt_const _).div differentiableAt_id hn
    exact (d1.add d2).add ((hZ s).mul ((((ha s).mul hsml).sub (hd s)).add d3))
  refine Exists.intro M (And.intro regular ?_)
  intro s hs
  let mu := volume.restrict (Ioi (0 : Real))
  let W (u : Real) := (u : Complex) * (Real.exp (u / 2) : Complex) * exp (-(s * u))
  let V (u : Real) := (prime_sum q Q u : Complex) * exp (-(s * u))
  let R (u : Real) := ((Real.exp u : Complex) + 1) * exp (-(s * u))
  have lin : Integrable W mu /\ integral mu W = 1 / (s - 1 / 2) ^ 2 := linear_integral s hs
  have prime : Integrable V mu /\ integral mu V =
      (-deriv riemannZeta s / riemannZeta s - LSeries (small Q) s) * A q s :=
    prime_integral q hq Q hQ s hs
  have pole : Integrable R mu /\ integral mu R = 1 / (s - 1) + 1 / s := pole_integral s hs
  have split : (fun u : Real => (h u : Complex) * exp (-(s * u))) =
      fun u => k * W u - (V u - (c : Complex) * R u) := by
    funext u
    unfold h W V R k
    push_cast
    ring
  change Integrable (fun u : Real => (h u : Complex) * exp (-(s * u))) mu /\
    integral mu (fun u : Real => (h u : Complex) * exp (-(s * u))) =
      M s / ((s - 1) * riemannZeta s)
  rw [split]
  have i1 := lin.1.const_mul k
  have i3 := pole.1.const_mul (c : Complex)
  refine And.intro (i1.sub (prime.1.sub i3)) ?_
  have i2 : Integrable (fun u => V u - (c : Complex) * R u) mu := prime.1.sub i3
  rw [integral_sub i1 i2, integral_sub prime.1 i3, integral_const_mul,
    integral_const_mul, lin.2, prime.2, pole.2]
  have hs0 := ne_zero_of_re_pos (s := s) (one_pos.trans hs)
  have hs1 : Not (s - 1 = 0) := ne_zero_of_re_pos (by simpa)
  have _hhalf : Not (s - 1 / 2 = 0) := ne_zero_of_re_pos (by norm_num; linarith)
  have evalZ : Z s = (s - 1) * riemannZeta s /\
      deriv Z s = riemannZeta s + (s - 1) * deriv riemannZeta s :=
    exists_regular.choose_spec.2 s hs
  have hc : A q 1 = (c : Complex) := A_one hq
  unfold M
  rw [dslope_of_ne _ (sub_ne_zero.mp hs1), slope_def_field, hc, evalZ.1, evalZ.2]
  exact combine_terms _ _ _ _ _ _ _ hs0 (riemannZeta_ne_zero_of_one_le_re hs.le) hs1

end RationalPrime

theorem OMA.solution : OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2.H4 := by
  exact RationalPrime.scalar
