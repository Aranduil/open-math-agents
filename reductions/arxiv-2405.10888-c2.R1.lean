import OMAStatements.S_arxiv_2405_10888_c2

-- Reduction arxiv-2405.10888-c2.R1 of The fourth moment of the Hurwitz zeta function
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_arxiv_2405_10888_c2_R1

open Filter MeasureTheory
open scoped Topology BigOperators

/-- Local alias for the irrationality exponent < 3 condition (definitionally equal to the
private predicate in the statement module). -/
private def HasIrrExpLt3 (α : ℝ) : Prop :=
  ∃ μ : ℝ, μ < 3 ∧ ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
    1 / (q : ℝ) ^ μ ≤ |α - (p : ℝ) / q|

/-- Local alias for the normalized Hurwitz zeta function on the critical line
(definitionally equal to the private helper in the statement module). -/
private noncomputable def normZeta (α T t : ℝ) : ℂ :=
  HurwitzZeta.hurwitzZeta (α : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I) /
    (Real.sqrt (Real.log T) : ℂ)

/-! ### Section 1: Continuity and interval integrability of normalized Hurwitz zeta -/

/-- For every T > 0, t ↦ normZeta α T t is continuous on [T, 2T] because 1/2 + it ≠ 1. -/
private lemma continuousOn_normZeta (α T : ℝ) (hT : 0 < T) :
    ContinuousOn (fun t : ℝ => normZeta α T t) (Set.uIcc T (2 * T)) := by
  intro t ht
  have ht_ge : T ≤ t := by
    rw [Set.uIcc_of_le (by linarith)] at ht
    exact ht.1
  have hs_ne : (1 / 2 : ℂ) + (t : ℂ) * Complex.I ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
    linarith
  have hdiff : DifferentiableAt ℂ (HurwitzZeta.hurwitzZeta (α : UnitAddCircle))
      ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) :=
    HurwitzZeta.differentiableAt_hurwitzZeta (α : UnitAddCircle) hs_ne
  have hcont_line : Continuous (fun u : ℝ => (1 / 2 : ℂ) + (u : ℂ) * Complex.I) := by
    fun_prop
  have hcont_at : ContinuousAt (fun u : ℝ =>
      HurwitzZeta.hurwitzZeta (α : UnitAddCircle) ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)) t :=
    ContinuousAt.comp (g := HurwitzZeta.hurwitzZeta (α : UnitAddCircle))
      (f := fun u : ℝ => (1 / 2 : ℂ) + (u : ℂ) * Complex.I)
      hdiff.continuousAt hcont_line.continuousAt
  exact (hcont_at.div_const _).continuousWithinAt

/-! ### Section 2: Exact circular complex Gaussian integrals and moments -/

/-- Elementary upper bound r^(2k) * exp(-r^2) <= k! * 2^k * exp(-r^2 / 2) for all r : R. -/
private lemma pow_two_mul_exp_neg_sq_le (k : ℕ) (r : ℝ) :
    r ^ (2 * k) * Real.exp (-r ^ 2) ≤
      (k.factorial : ℝ) * 2 ^ k * Real.exp (-(1 / 2 : ℝ) * r ^ 2) := by
  have hnonneg : 0 ≤ r ^ 2 / 2 := by positivity
  have hexp : (r ^ 2 / 2) ^ k / (k.factorial : ℝ) ≤ Real.exp (r ^ 2 / 2) :=
    Real.pow_div_factorial_le_exp (r ^ 2 / 2) hnonneg k
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have hpow : (r ^ 2 / 2) ^ k ≤ (k.factorial : ℝ) * Real.exp (r ^ 2 / 2) := by
    rwa [div_le_iff₀ hfac, mul_comm] at hexp
  have hr2k : r ^ (2 * k) = 2 ^ k * (r ^ 2 / 2) ^ k := by
    rw [pow_mul, div_pow, ← mul_div_assoc, mul_comm (2 ^ k), mul_div_cancel_right₀ _ (by positivity)]
  have hexp_mul : Real.exp (r ^ 2 / 2) * Real.exp (-r ^ 2) = Real.exp (-(1 / 2 : ℝ) * r ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    r ^ (2 * k) * Real.exp (-r ^ 2)
        = 2 ^ k * (r ^ 2 / 2) ^ k * Real.exp (-r ^ 2) := by rw [hr2k]
    _ ≤ 2 ^ k * ((k.factorial : ℝ) * Real.exp (r ^ 2 / 2)) * Real.exp (-r ^ 2) := by
        gcongr
    _ = (k.factorial : ℝ) * 2 ^ k * (Real.exp (r ^ 2 / 2) * Real.exp (-r ^ 2)) := by ring
    _ = (k.factorial : ℝ) * 2 ^ k * Real.exp (-(1 / 2 : ℝ) * r ^ 2) := by rw [hexp_mul]

/-- Radial Gaussian odd-power integrability on (0, infty). -/
private lemma integrableOn_pow_odd_exp_neg_sq (k : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ (2 * k + 1) * Real.exp (-r ^ 2)) (Set.Ioi 0) := by
  have hbase : IntegrableOn (fun r : ℝ => r * Real.exp (-(1 / 2 : ℝ) * r ^ 2)) (Set.Ioi 0) := by
    have h1 := integrable_mul_cexp_neg_mul_sq (b := (1 / 2 : ℂ)) (by norm_num)
    have h2 : Integrable (fun r : ℝ => (r * Real.exp (-(1 / 2 : ℝ) * r ^ 2) : ℂ))
        (volume.restrict (Set.Ioi 0)) := by
      refine h1.integrableOn.congr (Filter.Eventually.of_forall fun r => ?_)
      simp [Complex.ofReal_exp]
    have h3 : Integrable (fun r : ℝ =>
        ((r : ℂ) * (Real.exp (-(1 / 2 : ℝ) * r ^ 2) : ℂ)).re) (volume.restrict (Set.Ioi 0)) := h2.re
    exact h3.congr (Filter.Eventually.of_forall fun r => by
      dsimp only
      rw [← Complex.ofReal_mul, Complex.ofReal_re])
  have hdom : IntegrableOn
      (fun r : ℝ => ((k.factorial : ℝ) * 2 ^ k) * (r * Real.exp (-(1 / 2 : ℝ) * r ^ 2)))
      (Set.Ioi 0) :=
    hbase.const_mul _
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hrpos : 0 ≤ r := le_of_lt hr
  rw [Real.norm_of_nonneg (by positivity)]
  have hle := pow_two_mul_exp_neg_sq_le k r
  calc
    r ^ (2 * k + 1) * Real.exp (-r ^ 2)
        = r * (r ^ (2 * k) * Real.exp (-r ^ 2)) := by ring
    _ ≤ r * ((k.factorial : ℝ) * 2 ^ k * Real.exp (-(1 / 2 : ℝ) * r ^ 2)) :=
        mul_le_mul_of_nonneg_left hle hrpos
    _ = (k.factorial : ℝ) * 2 ^ k * (r * Real.exp (-(1 / 2 : ℝ) * r ^ 2)) := by ring

/-- Exact radial Gaussian moments: int_0^infty r^(2k+1) exp(-r^2) dr = k! / 2. -/
private theorem integral_pow_odd_exp_neg_sq_Ioi (k : ℕ) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ (2 * k + 1) * Real.exp (-r ^ 2) = (k.factorial : ℝ) / 2 := by
  induction k with
  | zero =>
    have hF : ∀ r ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun x : ℝ => -(1 / 2 : ℝ) * Real.exp (-x ^ 2))
          (r ^ (2 * 0 + 1) * Real.exp (-r ^ 2)) r := by
      intro r _
      have h1 : HasDerivAt (fun x : ℝ => -x ^ 2) (-(2 * r)) r := by
        simpa using (hasDerivAt_pow 2 r).fun_neg
      have h2 := (Real.hasDerivAt_exp (-r ^ 2)).comp r h1
      exact (h2.const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
    have hlim : Tendsto (fun x : ℝ => -(1 / 2 : ℝ) * Real.exp (-x ^ 2)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun x : ℝ => x ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num)
      have hexp : Tendsto (fun x : ℝ => Real.exp (-x ^ 2)) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq
      simpa using hexp.const_mul (-(1 / 2 : ℝ))
    have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hF (integrableOn_pow_odd_exp_neg_sq 0) hlim
    rw [hint]
    simp
  | succ k ih =>
    let F : ℝ → ℝ := fun x => -(1 / 2 : ℝ) * x ^ (2 * k + 2) * Real.exp (-x ^ 2)
    have hF : ∀ r ∈ Set.Ici (0 : ℝ),
        HasDerivAt F
          (r ^ (2 * (k + 1) + 1) * Real.exp (-r ^ 2) -
            ((k + 1 : ℕ) : ℝ) * (r ^ (2 * k + 1) * Real.exp (-r ^ 2))) r := by
      intro r _
      have hp : HasDerivAt (fun x : ℝ => -(1 / 2 : ℝ) * x ^ (2 * k + 2))
          (-(1 / 2 : ℝ) * ((2 * k + 2 : ℕ) * r ^ (2 * k + 1))) r := by
        simpa using (hasDerivAt_pow (2 * k + 2) r).const_mul (-(1 / 2 : ℝ))
      have he : HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2)) (Real.exp (-r ^ 2) * -(2 * r)) r := by
        have h1 : HasDerivAt (fun x : ℝ => -x ^ 2) (-(2 * r)) r := by
          simpa using (hasDerivAt_pow 2 r).fun_neg
        exact (Real.hasDerivAt_exp (-r ^ 2)).comp r h1
      exact (hp.mul he).congr_deriv (by push_cast; ring)
    have hlim : Tendsto F atTop (𝓝 0) := by
      have hdom : Tendsto (fun x : ℝ =>
          ((k + 1).factorial : ℝ) * 2 ^ (k + 1) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) atTop (𝓝 0) := by
        have hsq : Tendsto (fun x : ℝ => (1 / 2 : ℝ) * x ^ 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num)).const_mul_atTop (by norm_num)
        have hexp : Tendsto (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) atTop (𝓝 0) := by
          have := Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq
          refine this.congr fun x => ?_
          dsimp only [Function.comp_apply]
          congr 1
          ring
        simpa using hexp.const_mul (((k + 1).factorial : ℝ) * 2 ^ (k + 1))
      have hpos_lim : Tendsto (fun x : ℝ => x ^ (2 * (k + 1)) * Real.exp (-x ^ 2)) atTop (𝓝 0) :=
        squeeze_zero (fun x => mul_nonneg (by rw [pow_mul]; positivity) (Real.exp_pos _).le)
          (fun x => pow_two_mul_exp_neg_sq_le (k + 1) x) hdom
      have hmul := hpos_lim.const_mul (-(1 / 2 : ℝ))
      simp only [mul_zero] at hmul
      refine hmul.congr fun x => ?_
      dsimp [F]
      have h2k : 2 * (k + 1) = 2 * k + 2 := by ring
      rw [h2k, mul_assoc]
    have hint_diff : IntegrableOn
        (fun r : ℝ => r ^ (2 * (k + 1) + 1) * Real.exp (-r ^ 2) -
          ((k + 1 : ℕ) : ℝ) * (r ^ (2 * k + 1) * Real.exp (-r ^ 2))) (Set.Ioi 0) :=
      (integrableOn_pow_odd_exp_neg_sq (k + 1)).sub
        ((integrableOn_pow_odd_exp_neg_sq k).const_mul _)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hF hint_diff hlim
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, sub_zero] at hftc
    rw [integral_sub (integrableOn_pow_odd_exp_neg_sq (k + 1))
        ((integrableOn_pow_odd_exp_neg_sq k).const_mul _),
      integral_const_mul, ih] at hftc
    have hval : ∫ r in Set.Ioi (0 : ℝ), r ^ (2 * (k + 1) + 1) * Real.exp (-r ^ 2) =
        ((k + 1 : ℕ) : ℝ) * ((k.factorial : ℝ) / 2) := by
      linarith
    rw [hval, Nat.factorial_succ]
    push_cast
    ring

/-- Angular orthogonality on (-pi, pi): int_{-pi}^{pi} exp(i d theta) dtheta = 2 pi delta_{d,0}. -/
private lemma integral_cexp_int_mul_I_Ioo (d : ℤ) :
    ∫ θ in Set.Ioo (-Real.pi) Real.pi, Complex.exp ((d : ℂ) * (θ : ℂ) * Complex.I) =
      if d = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hd : d = 0
  · subst hd
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, ↓reduceIte, integral_const,
      MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter]
    rw [Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]), Complex.real_smul, mul_one]
    push_cast
    ring
  · simp only [hd, ↓reduceIte]
    have hIoo : ∫ θ in Set.Ioo (-Real.pi) Real.pi, Complex.exp ((d : ℂ) * (θ : ℂ) * Complex.I) =
        ∫ θ in (-Real.pi)..Real.pi, Complex.exp ((d : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [hIoo]
    have hdI : (d : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hd) Complex.I_ne_zero
    let G : ℝ → ℂ := fun θ => Complex.exp ((d : ℂ) * (θ : ℂ) * Complex.I) / ((d : ℂ) * Complex.I)
    have hG : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt G (Complex.exp ((d : ℂ) * (θ : ℂ) * Complex.I)) θ := by
      intro θ _
      have hlin : HasDerivAt (fun x : ℝ => (d : ℂ) * (x : ℂ) * Complex.I)
          ((d : ℂ) * Complex.I) θ := by
        have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
        have h2 := (h1.const_mul (d : ℂ)).mul_const Complex.I
        simpa using h2
      have hexp : HasDerivAt (fun x : ℝ => Complex.exp ((d : ℂ) * (x : ℂ) * Complex.I))
          (Complex.exp ((d : ℂ) * (θ : ℂ) * Complex.I) * ((d : ℂ) * Complex.I)) θ :=
        (Complex.hasDerivAt_exp _).comp θ hlin
      exact (hexp.div_const ((d : ℂ) * Complex.I)).congr_deriv (mul_div_cancel_right₀ _ hdI)
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp ((d : ℂ) * (θ : ℂ) * Complex.I))
        volume (-Real.pi) Real.pi :=
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint]
    dsimp [G]
    have hper : Complex.exp ((d : ℂ) * (Real.pi : ℂ) * Complex.I) =
        Complex.exp ((d : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I) := by
      have hdiff : (d : ℂ) * (Real.pi : ℂ) * Complex.I =
          (d : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I + (d : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self]

/-- Exact circular complex Gaussian mixed moments:
(1 / pi) int_C z^m (conj z)^n exp(-|z|^2) dz = delta_{m,n} m!. -/
private theorem gaussian_moment (m n : ℕ) :
    (1 / (Real.pi : ℂ)) *
        ∫ z : ℂ, z ^ m * (starRingEnd ℂ z) ^ n * (Real.exp (-‖z‖ ^ 2) : ℂ) =
      if m = n then (m.factorial : ℂ) else 0 := by
  rw [← Complex.integral_comp_polarCoord_symm]
  have hcongr :
      ∫ p in polarCoord.target,
          p.1 • ((Complex.polarCoord.symm p) ^ m *
            (starRingEnd ℂ (Complex.polarCoord.symm p)) ^ n *
            (Real.exp (-‖Complex.polarCoord.symm p‖ ^ 2) : ℂ)) =
        ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ((p.1 ^ (m + n + 1) * Real.exp (-p.1 ^ 2) : ℝ) : ℂ) *
            Complex.exp ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (p.2 : ℂ) * Complex.I) := by
    refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
    have hr : 0 < p.1 := hp.1
    rw [Complex.norm_polarCoord_symm, Complex.polarCoord_symm_apply, abs_of_pos hr]
    have heuler : (Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I =
        Complex.exp ((p.2 : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have hconj : starRingEnd ℂ ((p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I)) =
        (p.1 : ℂ) * Complex.exp (-((p.2 : ℂ) * Complex.I)) := by
      rw [heuler, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      simp [Complex.conj_I]
    rw [hconj, heuler, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    rw [Complex.real_smul]
    have hexp_comb :
        Complex.exp ((m : ℂ) * ((p.2 : ℂ) * Complex.I)) *
          Complex.exp ((n : ℂ) * -((p.2 : ℂ) * Complex.I)) =
        Complex.exp ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (p.2 : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      (p.1 : ℂ) *
          ((p.1 : ℂ) ^ m * Complex.exp ((m : ℂ) * ((p.2 : ℂ) * Complex.I)) *
            ((p.1 : ℂ) ^ n * Complex.exp ((n : ℂ) * -((p.2 : ℂ) * Complex.I))) *
            (Real.exp (-p.1 ^ 2) : ℂ))
          = ((p.1 ^ (m + n + 1) * Real.exp (-p.1 ^ 2) : ℝ) : ℂ) *
              (Complex.exp ((m : ℂ) * ((p.2 : ℂ) * Complex.I)) *
                Complex.exp ((n : ℂ) * -((p.2 : ℂ) * Complex.I))) := by
          rw [Complex.ofReal_mul, Complex.ofReal_pow, pow_add, pow_add, pow_one]
          ring
      _ = ((p.1 ^ (m + n + 1) * Real.exp (-p.1 ^ 2) : ℝ) : ℂ) *
            Complex.exp ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (p.2 : ℂ) * Complex.I) := by rw [hexp_comb]
  have hprod :
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ((p.1 ^ (m + n + 1) * Real.exp (-p.1 ^ 2) : ℝ) : ℂ) *
            Complex.exp ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (p.2 : ℂ) * Complex.I) =
        (∫ r in Set.Ioi (0 : ℝ), ((r ^ (m + n + 1) * Real.exp (-r ^ 2) : ℝ) : ℂ)) *
          ∫ θ in Set.Ioo (-Real.pi) Real.pi,
            Complex.exp ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
    rw [Measure.volume_eq_prod]
    exact setIntegral_prod_mul
      (fun r : ℝ => ((r ^ (m + n + 1) * Real.exp (-r ^ 2) : ℝ) : ℂ))
      (fun θ : ℝ => Complex.exp ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I))
      (Set.Ioi (0 : ℝ)) (Set.Ioo (-Real.pi) Real.pi)
  rw [hcongr, hprod, integral_cexp_int_mul_I_Ioo]
  by_cases hmn : m = n
  · subst hmn
    simp only [sub_self, ↓reduceIte]
    have hrad :
        (∫ r in Set.Ioi (0 : ℝ), ((r ^ (m + m + 1) * Real.exp (-r ^ 2) : ℝ) : ℂ)) =
          ((m.factorial : ℂ) / 2) := by
      have hofR :
          ∫ r in Set.Ioi (0 : ℝ), ((r ^ (m + m + 1) * Real.exp (-r ^ 2) : ℝ) : ℂ) =
            ((∫ r in Set.Ioi (0 : ℝ), r ^ (m + m + 1) * Real.exp (-r ^ 2) : ℝ) : ℂ) :=
        integral_ofReal
      rw [hofR]
      have h2m : m + m + 1 = 2 * m + 1 := by ring
      rw [h2m, integral_pow_odd_exp_neg_sq_Ioi m]
      simp
    rw [hrad]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
  · have hsub : (m : ℤ) - (n : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmn)
    simp [hmn, hsub]

/-- Integrability of ‖z‖^(2k) * exp(-‖z‖^2) on C. -/
private lemma integrable_norm_pow_two_mul_exp (k : ℕ) :
    Integrable (fun z : ℂ => ‖z‖ ^ (2 * k) * Real.exp (-‖z‖ ^ 2)) := by
  have hgauss : Integrable (fun z : ℂ => Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2)) := by
    have h1 : Integrable (fun p : ℝ × ℝ => Real.exp (-(1 / 2 : ℝ) * p.1 ^ 2) *
        Real.exp (-(1 / 2 : ℝ) * p.2 ^ 2)) :=
      (integrable_exp_neg_mul_sq (by norm_num)).mul_prod
        (integrable_exp_neg_mul_sq (by norm_num))
    have h2 : Integrable (fun p : ℝ × ℝ => Real.exp (-(1 / 2 : ℝ) * (p.1 ^ 2 + p.2 ^ 2))) := by
      refine h1.congr (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      rw [← Real.exp_add]
      congr 1
      ring
    have h3 := (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding).mpr h2
    refine h3.congr (Filter.Eventually.of_forall fun z => ?_)
    have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    simpa [Complex.measurableEquivRealProd, Complex.equivRealProd_apply] using
      congrArg (fun t => Real.exp (-(1 / 2 : ℝ) * t)) hnorm.symm
  refine (hgauss.const_mul ((k.factorial : ℝ) * 2 ^ k)).mono' (by fun_prop) ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_two_mul_exp_neg_sq_le k ‖z‖

/-- Exact real diagonal Gaussian moments: (1 / pi) int_C ‖z‖^(2k) exp(-‖z‖^2) dz = k!. -/
private theorem gaussian_norm_pow_two (k : ℕ) :
    (1 / Real.pi) * ∫ z : ℂ, ‖z‖ ^ (2 * k) * Real.exp (-‖z‖ ^ 2) = (k.factorial : ℝ) := by
  have h := gaussian_moment k k
  simp only [↓reduceIte] at h
  have heq : ∀ z : ℂ, z ^ k * (starRingEnd ℂ z) ^ k * (Real.exp (-‖z‖ ^ 2) : ℂ) =
      ((‖z‖ ^ (2 * k) * Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ) := by
    intro z
    rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_mul]
    push_cast
    rfl
  have hofR : ∫ z : ℂ, ((‖z‖ ^ (2 * k) * Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ) =
      ((∫ z : ℂ, ‖z‖ ^ (2 * k) * Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ) := integral_ofReal
  simp_rw [heq] at h
  rw [hofR] at h
  have hre := congrArg Complex.re h
  simpa using hre

/-- Gaussian probability normalization: (1 / pi) int_C exp(-‖z‖^2) dz = 1. -/
private theorem gaussian_integral_one :
    (1 / Real.pi) * ∫ z : ℂ, Real.exp (-‖z‖ ^ 2) = 1 := by
  have h := gaussian_norm_pow_two 0
  simp only [mul_zero, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one] at h
  exact h

/-- Integrability of any bounded continuous function against the Gaussian weight on C. -/
private lemma integrable_mul_gaussian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℂ → E} (hg_cont : Continuous g) {M : ℝ} (hg_bdd : ∀ z : ℂ, ‖g z‖ ≤ M) :
    Integrable (fun z : ℂ => (Real.exp (-‖z‖ ^ 2)) • g z) := by
  have h0 : Integrable (fun z : ℂ => Real.exp (-‖z‖ ^ 2)) := by
    simpa using integrable_norm_pow_two_mul_exp 0
  refine (h0.const_mul (max M 0)).mono' (by fun_prop) ?_
  filter_upwards with z
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hg_bdd z).trans (le_max_left M 0)) (Real.exp_pos _).le

/-! ### Section 3: Elementary exp(i u) Taylor remainder and Method of Moments -/

/-- Elementary Taylor remainder for exp(i u) on R:
‖exp(i u) - sum_{k < N} (i u)^k / k!‖ <= |u|^N / N!. -/
private theorem norm_exp_I_mul_sub_sum_le (u : ℝ) (N : ℕ) :
    ‖Complex.exp ((u : ℂ) * Complex.I) -
        ∑ k ∈ Finset.range N, ((u : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)‖ ≤
      |u| ^ N / (N.factorial : ℝ) := by
  have hnonneg : ∀ (n : ℕ) (t : ℝ), 0 ≤ t →
      ‖Complex.exp ((t : ℂ) * Complex.I) -
          ∑ k ∈ Finset.range n, ((t : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)‖ ≤
        t ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro t _
      simp [Complex.norm_exp_ofReal_mul_I]
    | succ n ih =>
      intro t ht
      let R : ℕ → ℝ → ℂ := fun m x =>
        Complex.exp ((x : ℂ) * Complex.I) -
          ∑ k ∈ Finset.range m, ((x : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (R (n + 1)) (Complex.I * R n x) x := by
        intro x _
        have hexp : HasDerivAt (fun y : ℝ => Complex.exp ((y : ℂ) * Complex.I))
            (Complex.I * Complex.exp ((x : ℂ) * Complex.I)) x := by
          have h1 : HasDerivAt (fun y : ℝ => (y : ℂ) * Complex.I) Complex.I x := by
            simpa using Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
          have h2 : HasDerivAt (fun y : ℝ => Complex.exp ((y : ℂ) * Complex.I))
              (Complex.exp ((x : ℂ) * Complex.I) * Complex.I) x :=
            (Complex.hasDerivAt_exp _).comp x h1
          exact h2.congr_deriv (mul_comm _ _)
        have hsum : HasDerivAt
            (fun y : ℝ => ∑ k ∈ Finset.range (n + 1), ((y : ℂ) * Complex.I) ^ k / (k.factorial : ℂ))
            (Complex.I * ∑ k ∈ Finset.range n, ((x : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)) x := by
          have hterm : ∀ k ∈ Finset.range (n + 1),
              HasDerivAt (fun y : ℝ => ((y : ℂ) * Complex.I) ^ k / (k.factorial : ℂ))
                (if k = 0 then 0 else
                  Complex.I * (((x : ℂ) * Complex.I) ^ (k - 1) / ((k - 1).factorial : ℂ))) x := by
            intro k _
            cases k with
            | zero =>
              simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ↓reduceIte]
              exact hasDerivAt_const x (1 : ℂ)
            | succ k =>
              simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
              have h1 : HasDerivAt (fun y : ℝ => (y : ℂ) * Complex.I) Complex.I x := by
                simpa using Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
              have h2 : HasDerivAt (fun y : ℝ => ((y : ℂ) * Complex.I) ^ (k + 1))
                  (((k + 1 : ℕ) : ℂ) * ((x : ℂ) * Complex.I) ^ k * Complex.I) x := by
                simpa [mul_assoc] using h1.fun_pow (k + 1)
              refine (h2.div_const ((k + 1).factorial : ℂ)).congr_deriv ?_
              rw [Nat.factorial_succ]
              push_cast
              have hk : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
              field_simp [hk]
          have hfin := HasDerivAt.fun_sum hterm
          refine hfin.congr_deriv ?_
          rw [Finset.sum_range_succ']
          simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel, Finset.mul_sum]
        refine (hexp.fun_sub hsum).congr_deriv ?_
        dsimp [R]
        ring
      have hR0 : R (n + 1) 0 = 0 := by
        dsimp [R]
        rw [Finset.sum_range_succ']
        simp
      have hint : IntervalIntegrable (fun x : ℝ => Complex.I * R n x) volume 0 t :=
        Continuous.intervalIntegrable (by dsimp [R]; fun_prop) 0 t
      have hftc : ∫ x in (0 : ℝ)..t, Complex.I * R n x = R (n + 1) t := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hR0, sub_zero]
      have hbd : ‖∫ x in (0 : ℝ)..t, Complex.I * R n x‖ ≤
          ∫ x in (0 : ℝ)..t, x ^ n / (n.factorial : ℝ) := by
        refine intervalIntegral.norm_integral_le_of_norm_le ht ?_
          (Continuous.intervalIntegrable (by fun_prop) 0 t)
        refine Filter.Eventually.of_forall fun x hx => ?_
        rw [norm_mul, Complex.norm_I, one_mul]
        exact ih x (le_of_lt hx.1)
      rw [hftc] at hbd
      have hpow_int : ∫ x in (0 : ℝ)..t, x ^ n / (n.factorial : ℝ) =
          t ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero,
          div_div, Nat.factorial_succ]
        push_cast
        ring
      exact hbd.trans_eq hpow_int
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    exact hnonneg N u hu
  · have hconj :
        starRingEnd ℂ (Complex.exp ((u : ℂ) * Complex.I) -
            ∑ k ∈ Finset.range N, ((u : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)) =
          Complex.exp (((-u : ℝ) : ℂ) * Complex.I) -
            ∑ k ∈ Finset.range N, (((-u : ℝ) : ℂ) * Complex.I) ^ k / (k.factorial : ℂ) := by
      rw [map_sub, ← Complex.exp_conj, map_sum]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_div₀, map_pow, map_natCast,
        Complex.ofReal_neg]
      congr 1
      · congr 1
        ring
      · refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        ring
    rw [← Complex.norm_conj, hconj, abs_of_nonpos hu]
    exact hnonneg N (-u) (neg_nonneg.mpr hu)

/-- Inner product representation on C: (inner R xi z : C) = (1/2) * (conj xi * z + xi * conj z). -/
private lemma complex_inner_eq (ξ z : ℂ) :
    ((inner ℝ ξ z : ℝ) : ℂ) = (1 / 2 : ℂ) * (starRingEnd ℂ ξ * z + ξ * starRingEnd ℂ z) := by
  apply Complex.ext
  · simp [Complex.inner]
    ring
  · simp [Complex.inner]
    ring

/-- Polynomial approximation: if all mixed moments of Z_T converge to Gaussian moments, then
the average of every Taylor truncation of exp(i <xi, Z_T>) converges to the Gaussian integral. -/
private lemma taylor_poly_tendsto_of_moments
    {Z : ℝ → ℝ → ℂ}
    (hCont : ∀ T : ℝ, 0 < T → ContinuousOn (Z T) (Set.uIcc T (2 * T)))
    (hMom : ∀ m n : ℕ,
      Tendsto (fun T : ℝ => (1 / (T : ℂ)) *
          ∫ t in T..(2 * T), (Z T t) ^ m * (starRingEnd ℂ (Z T t)) ^ n)
        atTop (𝓝 (if m = n then (m.factorial : ℂ) else 0)))
    (ξ : ℂ) (K : ℕ) :
    Tendsto
      (fun T : ℝ => (1 / (T : ℂ)) *
        ∫ t in T..(2 * T),
          ∑ k ∈ Finset.range (2 * K),
            (((inner ℝ ξ (Z T t) : ℝ) : ℂ) * Complex.I) ^ k / (k.factorial : ℂ))
      atTop
      (𝓝 ((1 / (Real.pi : ℂ)) *
        ∫ z : ℂ,
          (∑ k ∈ Finset.range (2 * K),
            (((inner ℝ ξ z : ℝ) : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)) *
            (Real.exp (-‖z‖ ^ 2) : ℂ))) := by
  have hexpand : ∀ (k : ℕ) (z : ℂ),
      (((inner ℝ ξ z : ℝ) : ℂ) * Complex.I) ^ k / (k.factorial : ℂ) =
        ∑ j ∈ Finset.range (k + 1),
          (((1 / 2 : ℂ) * Complex.I) ^ k / (k.factorial : ℂ) *
            ((k.choose j : ℂ) * (starRingEnd ℂ ξ) ^ j * ξ ^ (k - j))) *
          (z ^ j * (starRingEnd ℂ z) ^ (k - j)) := by
    intro k z
    have hinner : (((inner ℝ ξ z : ℝ) : ℂ) * Complex.I) =
        ((1 / 2 : ℂ) * Complex.I) * (starRingEnd ℂ ξ * z + ξ * starRingEnd ℂ z) := by
      rw [complex_inner_eq]
      ring
    rw [hinner, mul_pow, add_pow, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, mul_pow]
    ring
  have hterm : ∀ m n : ℕ,
      Tendsto (fun T : ℝ => (1 / (T : ℂ)) *
          ∫ t in T..(2 * T), (Z T t) ^ m * (starRingEnd ℂ (Z T t)) ^ n)
        atTop
        (𝓝 ((1 / (Real.pi : ℂ)) *
          ∫ z : ℂ, z ^ m * (starRingEnd ℂ z) ^ n * (Real.exp (-‖z‖ ^ 2) : ℂ))) := by
    intro m n
    rw [gaussian_moment m n]
    exact hMom m n
  have hint_mon : ∀ m n : ℕ,
      Integrable (fun z : ℂ => z ^ m * (starRingEnd ℂ z) ^ n * (Real.exp (-‖z‖ ^ 2) : ℂ)) := by
    intro m n
    have hdom : Integrable (fun z : ℂ =>
        (1 + ‖z‖ ^ (2 * (m + n))) * Real.exp (-‖z‖ ^ 2)) := by
      have h0 : Integrable (fun z : ℂ => Real.exp (-‖z‖ ^ 2)) := by
        simpa using integrable_norm_pow_two_mul_exp 0
      have h1 := integrable_norm_pow_two_mul_exp (m + n)
      refine (h0.add h1).congr (Filter.Eventually.of_forall fun z => by
        simp only [Pi.add_apply]; ring)
    refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with z
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← pow_add]
    have hle : ‖z‖ ^ (m + n) ≤ 1 + ‖z‖ ^ (2 * (m + n)) := by
      rcases le_or_gt ‖z‖ 1 with h1 | h1
      · have : ‖z‖ ^ (m + n) ≤ 1 := pow_le_one₀ (norm_nonneg z) h1
        linarith [pow_nonneg (norm_nonneg z) (2 * (m + n))]
      · have : ‖z‖ ^ (m + n) ≤ ‖z‖ ^ (2 * (m + n)) :=
          pow_le_pow_right₀ h1.le (by omega)
        linarith
    exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  have hterm_k : ∀ k : ℕ,
      Tendsto
        (fun T : ℝ => (1 / (T : ℂ)) *
          ∫ t in T..(2 * T), (((inner ℝ ξ (Z T t) : ℝ) : ℂ) * Complex.I) ^ k / (k.factorial : ℂ))
        atTop
        (𝓝 ((1 / (Real.pi : ℂ)) *
          ∫ z : ℂ,
            ((((inner ℝ ξ z : ℝ) : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)) *
              (Real.exp (-‖z‖ ^ 2) : ℂ))) := by
    intro k
    have hsum_tend :
        Tendsto
          (fun T : ℝ => ∑ j ∈ Finset.range (k + 1),
            (((1 / 2 : ℂ) * Complex.I) ^ k / (k.factorial : ℂ) *
              ((k.choose j : ℂ) * (starRingEnd ℂ ξ) ^ j * ξ ^ (k - j))) *
            ((1 / (T : ℂ)) * ∫ t in T..(2 * T),
              (Z T t) ^ j * (starRingEnd ℂ (Z T t)) ^ (k - j)))
          atTop
          (𝓝 (∑ j ∈ Finset.range (k + 1),
            (((1 / 2 : ℂ) * Complex.I) ^ k / (k.factorial : ℂ) *
              ((k.choose j : ℂ) * (starRingEnd ℂ ξ) ^ j * ξ ^ (k - j))) *
            ((1 / (Real.pi : ℂ)) * ∫ z : ℂ,
              z ^ j * (starRingEnd ℂ z) ^ (k - j) * (Real.exp (-‖z‖ ^ 2) : ℂ)))) :=
      tendsto_finsetSum _ fun j _ => (hterm j (k - j)).const_mul _
    have hlhs_ev :
        (fun T : ℝ => ∑ j ∈ Finset.range (k + 1),
            (((1 / 2 : ℂ) * Complex.I) ^ k / (k.factorial : ℂ) *
              ((k.choose j : ℂ) * (starRingEnd ℂ ξ) ^ j * ξ ^ (k - j))) *
            ((1 / (T : ℂ)) * ∫ t in T..(2 * T),
              (Z T t) ^ j * (starRingEnd ℂ (Z T t)) ^ (k - j))) =ᶠ[atTop]
          (fun T : ℝ => (1 / (T : ℂ)) *
            ∫ t in T..(2 * T),
              (((inner ℝ ξ (Z T t) : ℝ) : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      simp_rw [hexpand k]
      rw [intervalIntegral.integral_finsetSum]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [intervalIntegral.integral_const_mul]
        ring
      · intro j _
        have hcz := hCont T hT
        have hcont_j : ContinuousOn
            (fun t : ℝ => (((1 / 2 : ℂ) * Complex.I) ^ k / (k.factorial : ℂ) *
              ((k.choose j : ℂ) * (starRingEnd ℂ ξ) ^ j * ξ ^ (k - j))) *
              ((Z T t) ^ j * (starRingEnd ℂ (Z T t)) ^ (k - j)))
            (Set.uIcc T (2 * T)) :=
          continuousOn_const.mul
            ((hcz.pow j).mul ((Complex.continuous_conj.comp_continuousOn hcz).pow (k - j)))
        exact hcont_j.intervalIntegrable
    have hrhs_eq :
        (∑ j ∈ Finset.range (k + 1),
          (((1 / 2 : ℂ) * Complex.I) ^ k / (k.factorial : ℂ) *
            ((k.choose j : ℂ) * (starRingEnd ℂ ξ) ^ j * ξ ^ (k - j))) *
          ((1 / (Real.pi : ℂ)) * ∫ z : ℂ,
            z ^ j * (starRingEnd ℂ z) ^ (k - j) * (Real.exp (-‖z‖ ^ 2) : ℂ))) =
        (1 / (Real.pi : ℂ)) *
          ∫ z : ℂ,
            ((((inner ℝ ξ z : ℝ) : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)) *
              (Real.exp (-‖z‖ ^ 2) : ℂ) := by
      simp_rw [hexpand k, Finset.sum_mul]
      rw [integral_finsetSum]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hmul : ∀ z : ℂ,
            (((1 / 2 : ℂ) * Complex.I) ^ k / (k.factorial : ℂ) *
              ((k.choose j : ℂ) * (starRingEnd ℂ ξ) ^ j * ξ ^ (k - j))) *
              (z ^ j * (starRingEnd ℂ z) ^ (k - j)) * (Real.exp (-‖z‖ ^ 2) : ℂ) =
            (((1 / 2 : ℂ) * Complex.I) ^ k / (k.factorial : ℂ) *
              ((k.choose j : ℂ) * (starRingEnd ℂ ξ) ^ j * ξ ^ (k - j))) *
              (z ^ j * (starRingEnd ℂ z) ^ (k - j) * (Real.exp (-‖z‖ ^ 2) : ℂ)) := fun z => by ring
        simp_rw [hmul, integral_const_mul]
        ring
      · intro j _
        have hmul : (fun z : ℂ =>
            (((1 / 2 : ℂ) * Complex.I) ^ k / (k.factorial : ℂ) *
              ((k.choose j : ℂ) * (starRingEnd ℂ ξ) ^ j * ξ ^ (k - j))) *
              (z ^ j * (starRingEnd ℂ z) ^ (k - j)) * (Real.exp (-‖z‖ ^ 2) : ℂ)) =
          (fun z : ℂ =>
            (((1 / 2 : ℂ) * Complex.I) ^ k / (k.factorial : ℂ) *
              ((k.choose j : ℂ) * (starRingEnd ℂ ξ) ^ j * ξ ^ (k - j))) *
              (z ^ j * (starRingEnd ℂ z) ^ (k - j) * (Real.exp (-‖z‖ ^ 2) : ℂ))) := by
          ext z; ring
        rw [hmul]
        exact (hint_mon j (k - j)).const_mul _
    rw [← hrhs_eq]
    exact hsum_tend.congr' hlhs_ev
  have hsum_all := tendsto_finsetSum (Finset.range (2 * K)) fun k _ => hterm_k k
  have hlhs_all :
      (fun T : ℝ => ∑ k ∈ Finset.range (2 * K), (1 / (T : ℂ)) *
          ∫ t in T..(2 * T), (((inner ℝ ξ (Z T t) : ℝ) : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)) =ᶠ[atTop]
        (fun T : ℝ => (1 / (T : ℂ)) *
          ∫ t in T..(2 * T), ∑ k ∈ Finset.range (2 * K),
            (((inner ℝ ξ (Z T t) : ℝ) : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
    intro k _
    have hcz := hCont T hT
    have hcont_in : ContinuousOn (fun t : ℝ => inner ℝ ξ (Z T t)) (Set.uIcc T (2 * T)) :=
      continuousOn_const.inner hcz
    have hcont_k : ContinuousOn
        (fun t : ℝ => (((inner ℝ ξ (Z T t) : ℝ) : ℂ) * Complex.I) ^ k / (k.factorial : ℂ))
        (Set.uIcc T (2 * T)) :=
      (((Complex.continuous_ofReal.comp_continuousOn hcont_in).mul continuousOn_const).pow k).div_const _
    exact hcont_k.intervalIntegrable
  have hrhs_all :
      (∑ k ∈ Finset.range (2 * K), (1 / (Real.pi : ℂ)) *
        ∫ z : ℂ, ((((inner ℝ ξ z : ℝ) : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)) *
          (Real.exp (-‖z‖ ^ 2) : ℂ)) =
      (1 / (Real.pi : ℂ)) *
        ∫ z : ℂ, (∑ k ∈ Finset.range (2 * K),
          (((inner ℝ ξ z : ℝ) : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)) *
          (Real.exp (-‖z‖ ^ 2) : ℂ) := by
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum, Finset.mul_sum]
    intro k _
    have hdom : Integrable (fun z : ℂ =>
        (‖ξ‖ ^ k / (k.factorial : ℝ)) * ((1 + ‖z‖ ^ (2 * k)) * Real.exp (-‖z‖ ^ 2))) := by
      have h0 : Integrable (fun z : ℂ => Real.exp (-‖z‖ ^ 2)) := by
        simpa using integrable_norm_pow_two_mul_exp 0
      have h1 := integrable_norm_pow_two_mul_exp k
      exact ((h0.add h1).congr (Filter.Eventually.of_forall fun z => by
        simp only [Pi.add_apply]; ring)).const_mul _
    refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with z
    rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hcs : ‖inner ℝ ξ z‖ ≤ ‖ξ‖ * ‖z‖ := norm_inner_le_norm ξ z
    have hpow1 : ‖inner ℝ ξ z‖ ^ k ≤ (‖ξ‖ * ‖z‖) ^ k :=
      pow_le_pow_left₀ (norm_nonneg _) hcs k
    have hpow2 : ‖z‖ ^ k ≤ 1 + ‖z‖ ^ (2 * k) := by
      rcases le_or_gt ‖z‖ 1 with h1 | h1
      · linarith [pow_le_one₀ (n := k) (norm_nonneg z) h1, pow_nonneg (norm_nonneg z) (2 * k)]
      · linarith [pow_le_pow_right₀ h1.le (show k ≤ 2 * k by omega)]
    rw [mul_pow] at hpow1
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    calc
      ‖inner ℝ ξ z‖ ^ k / (k.factorial : ℝ) * Real.exp (-‖z‖ ^ 2)
          ≤ (‖ξ‖ ^ k * ‖z‖ ^ k) / (k.factorial : ℝ) * Real.exp (-‖z‖ ^ 2) := by gcongr
      _ ≤ (‖ξ‖ ^ k * (1 + ‖z‖ ^ (2 * k))) / (k.factorial : ℝ) * Real.exp (-‖z‖ ^ 2) := by gcongr
      _ = ‖ξ‖ ^ k / (k.factorial : ℝ) * ((1 + ‖z‖ ^ (2 * k)) * Real.exp (-‖z‖ ^ 2)) := by ring
  rw [← hrhs_all]
  exact hsum_all.congr' hlhs_all

/-- Unconditional complex Method of Moments -> Characteristic Functions on C. -/
private theorem charFun_tendsto_of_moments
    {Z : ℝ → ℝ → ℂ}
    (hCont : ∀ T : ℝ, 0 < T → ContinuousOn (Z T) (Set.uIcc T (2 * T)))
    (hMom : ∀ m n : ℕ,
      Tendsto (fun T : ℝ => (1 / (T : ℂ)) *
          ∫ t in T..(2 * T), (Z T t) ^ m * (starRingEnd ℂ (Z T t)) ^ n)
        atTop (𝓝 (if m = n then (m.factorial : ℂ) else 0)))
    (ξ : ℂ) :
    Tendsto
      (fun T : ℝ => (1 / (T : ℂ)) *
        ∫ t in T..(2 * T), Complex.exp (((inner ℝ ξ (Z T t) : ℝ) : ℂ) * Complex.I))
      atTop
      (𝓝 ((1 / (Real.pi : ℂ)) *
        ∫ z : ℂ, Complex.exp (((inner ℝ ξ z : ℝ) : ℂ) * Complex.I) *
          (Real.exp (-‖z‖ ^ 2) : ℂ))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail_zero : Tendsto (fun K : ℕ => 3 * (‖ξ‖ ^ 2) ^ K / (K.factorial : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun K : ℕ => (‖ξ‖ ^ 2) ^ K / (K.factorial : ℝ)) atTop (𝓝 0) :=
      (Real.summable_pow_div_factorial (‖ξ‖ ^ 2)).tendsto_atTop_zero
    simpa [mul_div_assoc] using h1.const_mul (3 : ℝ)
  rcases (Metric.tendsto_atTop.mp htail_zero) (ε / 3) (by positivity) with ⟨K, hK⟩
  have hKbound : 3 * (‖ξ‖ ^ 2) ^ K / (K.factorial : ℝ) < ε / 3 := by
    have := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this
  have hfac_sq : (K.factorial : ℝ) * (K.factorial : ℝ) ≤ ((2 * K).factorial : ℝ) := by
    have hdvd : K.factorial * K.factorial ∣ (K + K).factorial :=
      Nat.factorial_mul_factorial_dvd_factorial_add K K
    have hle : K.factorial * K.factorial ≤ (2 * K).factorial := by
      rw [two_mul]
      exact Nat.le_of_dvd (Nat.factorial_pos _) hdvd
    exact_mod_cast hle
  have hratio : ((K.factorial : ℝ) + 1) / ((2 * K).factorial : ℝ) ≤ 2 / (K.factorial : ℝ) := by
    have hKp : (0 : ℝ) < (K.factorial : ℝ) := by positivity
    have h2Kp : (0 : ℝ) < ((2 * K).factorial : ℝ) := by positivity
    have h1 : (1 : ℝ) ≤ (K.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos K
    rw [div_le_div_iff₀ h2Kp hKp]
    nlinarith
  have hrem_small :
      ‖ξ‖ ^ (2 * K) * ((K.factorial : ℝ) + 1) / ((2 * K).factorial : ℝ) < ε / 3 := by
    have h1 : ‖ξ‖ ^ (2 * K) = (‖ξ‖ ^ 2) ^ K := by rw [pow_mul]
    have hle : ‖ξ‖ ^ (2 * K) * ((K.factorial : ℝ) + 1) / ((2 * K).factorial : ℝ) ≤
        2 * (‖ξ‖ ^ 2) ^ K / (K.factorial : ℝ) := by
      rw [h1, mul_div_assoc]
      calc
        (‖ξ‖ ^ 2) ^ K * (((K.factorial : ℝ) + 1) / ((2 * K).factorial : ℝ))
            ≤ (‖ξ‖ ^ 2) ^ K * (2 / (K.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = 2 * (‖ξ‖ ^ 2) ^ K / (K.factorial : ℝ) := by ring
    have hle2 : 2 * (‖ξ‖ ^ 2) ^ K / (K.factorial : ℝ) ≤
        3 * (‖ξ‖ ^ 2) ^ K / (K.factorial : ℝ) := by
      gcongr
      norm_num
    exact lt_of_le_of_lt (hle.trans hle2) hKbound
  have hdiag_real :
      Tendsto (fun T : ℝ => (1 / T) * ∫ t in T..(2 * T), ‖Z T t‖ ^ (2 * K))
        atTop (𝓝 (K.factorial : ℝ)) := by
    have hm := hMom K K
    simp only [↓reduceIte] at hm
    have hre := Complex.continuous_re.continuousAt.tendsto.comp hm
    refine hre.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T _
    dsimp only [Function.comp_apply]
    have heq : ∀ t : ℝ, (Z T t) ^ K * (starRingEnd ℂ (Z T t)) ^ K =
        ((‖Z T t‖ ^ (2 * K) : ℝ) : ℂ) := by
      intro t
      rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_mul]
      push_cast
      rfl
    simp_rw [heq, intervalIntegral.integral_ofReal]
    simp
  have hdiag_ev : ∀ᶠ T : ℝ in atTop,
      (1 / T) * ∫ t in T..(2 * T), ‖Z T t‖ ^ (2 * K) ≤ (K.factorial : ℝ) + 1 := by
    have := (Metric.tendsto_atTop.mp hdiag_real) 1 zero_lt_one
    rcases this with ⟨T0, hT0⟩
    filter_upwards [eventually_ge_atTop T0] with T hT
    have hd := hT0 T hT
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  have hpoly := taylor_poly_tendsto_of_moments hCont hMom ξ K
  have hpoly_ev : ∀ᶠ T : ℝ in atTop,
      dist
        ((1 / (T : ℂ)) * ∫ t in T..(2 * T),
          ∑ k ∈ Finset.range (2 * K),
            (((inner ℝ ξ (Z T t) : ℝ) : ℂ) * Complex.I) ^ k / (k.factorial : ℂ))
        ((1 / (Real.pi : ℂ)) * ∫ z : ℂ,
          (∑ k ∈ Finset.range (2 * K),
            (((inner ℝ ξ z : ℝ) : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)) *
            (Real.exp (-‖z‖ ^ 2) : ℂ)) < ε / 3 :=
    Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp hpoly) (ε / 3) (by positivity))
  have hall_ev := hdiag_ev.and (hpoly_ev.and (eventually_gt_atTop (0 : ℝ)))
  rcases Filter.eventually_atTop.mp hall_ev with ⟨T1, hT1⟩
  refine ⟨T1, fun T hT => ?_⟩
  rcases hT1 T hT with ⟨hdiag_T, hpoly_T, hTpos⟩
  let P : ℂ → ℂ := fun z =>
    ∑ k ∈ Finset.range (2 * K),
      (((inner ℝ ξ z : ℝ) : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)
  let E : ℂ → ℂ := fun z => Complex.exp (((inner ℝ ξ z : ℝ) : ℂ) * Complex.I)
  have hrem_pt : ∀ z : ℂ, ‖E z - P z‖ ≤ ‖ξ‖ ^ (2 * K) / ((2 * K).factorial : ℝ) * ‖z‖ ^ (2 * K) := by
    intro z
    have h1 := norm_exp_I_mul_sub_sum_le (inner ℝ ξ z) (2 * K)
    have h2 : |inner ℝ ξ z| ≤ ‖ξ‖ * ‖z‖ := by
      simpa [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) ξ z
    have h3 : |inner ℝ ξ z| ^ (2 * K) ≤ (‖ξ‖ * ‖z‖) ^ (2 * K) :=
      pow_le_pow_left₀ (abs_nonneg _) h2 (2 * K)
    rw [mul_pow] at h3
    calc
      ‖E z - P z‖ ≤ |inner ℝ ξ z| ^ (2 * K) / ((2 * K).factorial : ℝ) := h1
      _ ≤ (‖ξ‖ ^ (2 * K) * ‖z‖ ^ (2 * K)) / ((2 * K).factorial : ℝ) := by gcongr
      _ = ‖ξ‖ ^ (2 * K) / ((2 * K).factorial : ℝ) * ‖z‖ ^ (2 * K) := by ring
  have hcz := hCont T hTpos
  have hE_int : IntervalIntegrable (fun t => E (Z T t)) volume T (2 * T) := by
    have hcont : ContinuousOn (fun t => E (Z T t)) (Set.uIcc T (2 * T)) := by
      dsimp [E]
      have hin : ContinuousOn (fun t => inner ℝ ξ (Z T t)) (Set.uIcc T (2 * T)) :=
        continuousOn_const.inner hcz
      exact Complex.continuous_exp.comp_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn hin).mul continuousOn_const)
    exact hcont.intervalIntegrable
  have hP_int : IntervalIntegrable (fun t => P (Z T t)) volume T (2 * T) := by
    have hcont : ContinuousOn (fun t => P (Z T t)) (Set.uIcc T (2 * T)) := by
      dsimp [P]
      refine continuousOn_finsetSum (Finset.range (2 * K)) fun k _ => ?_
      have hin : ContinuousOn (fun t => inner ℝ ξ (Z T t)) (Set.uIcc T (2 * T)) :=
        continuousOn_const.inner hcz
      exact (((Complex.continuous_ofReal.comp_continuousOn hin).mul continuousOn_const).pow k).div_const _
    exact hcont.intervalIntegrable
  have hnorm_int : IntervalIntegrable (fun t => ‖Z T t‖ ^ (2 * K)) volume T (2 * T) :=
    ((continuous_norm.comp_continuousOn hcz).pow (2 * K)).intervalIntegrable
  have hd1 :
      dist ((1 / (T : ℂ)) * ∫ t in T..(2 * T), E (Z T t))
        ((1 / (T : ℂ)) * ∫ t in T..(2 * T), P (Z T t)) < ε / 3 := by
    rw [dist_eq_norm, ← mul_sub, ← intervalIntegral.integral_sub hE_int hP_int, norm_mul]
    have hTnorm : ‖(1 / (T : ℂ))‖ = 1 / T := by
      rw [one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hTpos.le, one_div]
    rw [hTnorm]
    have hbd : ‖∫ t in T..(2 * T), (E (Z T t) - P (Z T t))‖ ≤
        ∫ t in T..(2 * T), ‖ξ‖ ^ (2 * K) / ((2 * K).factorial : ℝ) * ‖Z T t‖ ^ (2 * K) := by
      refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
        (hnorm_int.const_mul _)
      filter_upwards with t _
      exact hrem_pt (Z T t)
    rw [intervalIntegral.integral_const_mul] at hbd
    have hstep1 :
        (1 / T) * ‖∫ t in T..(2 * T), (E (Z T t) - P (Z T t))‖ ≤
          ‖ξ‖ ^ (2 * K) / ((2 * K).factorial : ℝ) *
            ((1 / T) * ∫ t in T..(2 * T), ‖Z T t‖ ^ (2 * K)) := by
      calc
        (1 / T) * ‖∫ t in T..(2 * T), (E (Z T t) - P (Z T t))‖
            ≤ (1 / T) * (‖ξ‖ ^ (2 * K) / ((2 * K).factorial : ℝ) *
                ∫ t in T..(2 * T), ‖Z T t‖ ^ (2 * K)) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = ‖ξ‖ ^ (2 * K) / ((2 * K).factorial : ℝ) *
              ((1 / T) * ∫ t in T..(2 * T), ‖Z T t‖ ^ (2 * K)) := by ring
    have hstep2 :
        ‖ξ‖ ^ (2 * K) / ((2 * K).factorial : ℝ) *
            ((1 / T) * ∫ t in T..(2 * T), ‖Z T t‖ ^ (2 * K)) ≤
          ‖ξ‖ ^ (2 * K) * ((K.factorial : ℝ) + 1) / ((2 * K).factorial : ℝ) := by
      calc
        ‖ξ‖ ^ (2 * K) / ((2 * K).factorial : ℝ) *
            ((1 / T) * ∫ t in T..(2 * T), ‖Z T t‖ ^ (2 * K))
            ≤ ‖ξ‖ ^ (2 * K) / ((2 * K).factorial : ℝ) * ((K.factorial : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hdiag_T (by positivity)
        _ = ‖ξ‖ ^ (2 * K) * ((K.factorial : ℝ) + 1) / ((2 * K).factorial : ℝ) := by ring
    exact lt_of_le_of_lt (hstep1.trans hstep2) hrem_small
  have hE_g_int : Integrable (fun z : ℂ => E z * (Real.exp (-‖z‖ ^ 2) : ℂ)) := by
    have h1 := integrable_mul_gaussian (g := E) (by dsimp [E]; fun_prop) (M := 1) fun z => by
      dsimp [E]
      rw [Complex.norm_exp_ofReal_mul_I]
    refine h1.congr (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [Complex.real_smul, mul_comm]
  have hP_g_int : Integrable (fun z : ℂ => P z * (Real.exp (-‖z‖ ^ 2) : ℂ)) := by
    have h0 := integrable_norm_pow_two_mul_exp K
    have hdiff_int : Integrable (fun z : ℂ => (E z - P z) * (Real.exp (-‖z‖ ^ 2) : ℂ)) := by
      refine (h0.const_mul (‖ξ‖ ^ (2 * K) / ((2 * K).factorial : ℝ))).mono'
        (by dsimp [E, P]; fun_prop) ?_
      filter_upwards with z
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc
        ‖E z - P z‖ * Real.exp (-‖z‖ ^ 2)
            ≤ (‖ξ‖ ^ (2 * K) / ((2 * K).factorial : ℝ) * ‖z‖ ^ (2 * K)) * Real.exp (-‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (hrem_pt z) (Real.exp_pos _).le
        _ = ‖ξ‖ ^ (2 * K) / ((2 * K).factorial : ℝ) * (‖z‖ ^ (2 * K) * Real.exp (-‖z‖ ^ 2)) := by
          ring
    have heq : (fun z : ℂ => P z * (Real.exp (-‖z‖ ^ 2) : ℂ)) =
        fun z => E z * (Real.exp (-‖z‖ ^ 2) : ℂ) - (E z - P z) * (Real.exp (-‖z‖ ^ 2) : ℂ) := by
      ext z; ring
    rw [heq]
    exact hE_g_int.sub hdiff_int
  have hd3 :
      dist ((1 / (Real.pi : ℂ)) * ∫ z : ℂ, P z * (Real.exp (-‖z‖ ^ 2) : ℂ))
        ((1 / (Real.pi : ℂ)) * ∫ z : ℂ, E z * (Real.exp (-‖z‖ ^ 2) : ℂ)) < ε / 3 := by
    rw [dist_comm, dist_eq_norm, ← mul_sub, ← integral_sub hE_g_int hP_g_int, norm_mul]
    have hpinorm : ‖(1 / (Real.pi : ℂ))‖ = 1 / Real.pi := by
      rw [one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, one_div]
    rw [hpinorm]
    have hbd :
        ‖∫ z : ℂ, (E z * (Real.exp (-‖z‖ ^ 2) : ℂ) - P z * (Real.exp (-‖z‖ ^ 2) : ℂ))‖ ≤
          ∫ z : ℂ, ‖ξ‖ ^ (2 * K) / ((2 * K).factorial : ℝ) *
            (‖z‖ ^ (2 * K) * Real.exp (-‖z‖ ^ 2)) := by
      refine norm_integral_le_of_norm_le ((integrable_norm_pow_two_mul_exp K).const_mul _) ?_
      filter_upwards with z
      rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc
        ‖E z - P z‖ * Real.exp (-‖z‖ ^ 2)
            ≤ (‖ξ‖ ^ (2 * K) / ((2 * K).factorial : ℝ) * ‖z‖ ^ (2 * K)) * Real.exp (-‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (hrem_pt z) (Real.exp_pos _).le
        _ = ‖ξ‖ ^ (2 * K) / ((2 * K).factorial : ℝ) * (‖z‖ ^ (2 * K) * Real.exp (-‖z‖ ^ 2)) := by
          ring
    rw [integral_const_mul] at hbd
    have hstep1 :
        (1 / Real.pi) *
            ‖∫ z : ℂ, (E z * (Real.exp (-‖z‖ ^ 2) : ℂ) - P z * (Real.exp (-‖z‖ ^ 2) : ℂ))‖ ≤
          ‖ξ‖ ^ (2 * K) / ((2 * K).factorial : ℝ) * (K.factorial : ℝ) := by
      calc
        (1 / Real.pi) *
            ‖∫ z : ℂ, (E z * (Real.exp (-‖z‖ ^ 2) : ℂ) - P z * (Real.exp (-‖z‖ ^ 2) : ℂ))‖
            ≤ (1 / Real.pi) * (‖ξ‖ ^ (2 * K) / ((2 * K).factorial : ℝ) *
                ∫ z : ℂ, ‖z‖ ^ (2 * K) * Real.exp (-‖z‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = ‖ξ‖ ^ (2 * K) / ((2 * K).factorial : ℝ) *
              ((1 / Real.pi) * ∫ z : ℂ, ‖z‖ ^ (2 * K) * Real.exp (-‖z‖ ^ 2)) := by ring
        _ = ‖ξ‖ ^ (2 * K) / ((2 * K).factorial : ℝ) * (K.factorial : ℝ) := by
          rw [gaussian_norm_pow_two K]
    have hstep2 :
        ‖ξ‖ ^ (2 * K) / ((2 * K).factorial : ℝ) * (K.factorial : ℝ) ≤
          ‖ξ‖ ^ (2 * K) * ((K.factorial : ℝ) + 1) / ((2 * K).factorial : ℝ) := by
      rw [div_mul_eq_mul_div]
      gcongr
      linarith
    exact lt_of_le_of_lt (hstep1.trans hstep2) hrem_small
  calc
    dist ((1 / (T : ℂ)) * ∫ t in T..(2 * T), E (Z T t))
        ((1 / (Real.pi : ℂ)) * ∫ z : ℂ, E z * (Real.exp (-‖z‖ ^ 2) : ℂ))
        ≤ dist ((1 / (T : ℂ)) * ∫ t in T..(2 * T), E (Z T t))
            ((1 / (T : ℂ)) * ∫ t in T..(2 * T), P (Z T t)) +
          dist ((1 / (T : ℂ)) * ∫ t in T..(2 * T), P (Z T t))
            ((1 / (Real.pi : ℂ)) * ∫ z : ℂ, P z * (Real.exp (-‖z‖ ^ 2) : ℂ)) +
          dist ((1 / (Real.pi : ℂ)) * ∫ z : ℂ, P z * (Real.exp (-‖z‖ ^ 2) : ℂ))
            ((1 / (Real.pi : ℂ)) * ∫ z : ℂ, E z * (Real.exp (-‖z‖ ^ 2) : ℂ)) := by
        linarith [dist_triangle
          ((1 / (T : ℂ)) * ∫ t in T..(2 * T), E (Z T t))
          ((1 / (T : ℂ)) * ∫ t in T..(2 * T), P (Z T t))
          ((1 / (Real.pi : ℂ)) * ∫ z : ℂ, E z * (Real.exp (-‖z‖ ^ 2) : ℂ)),
          dist_triangle
          ((1 / (T : ℂ)) * ∫ t in T..(2 * T), P (Z T t))
          ((1 / (Real.pi : ℂ)) * ∫ z : ℂ, P z * (Real.exp (-‖z‖ ^ 2) : ℂ))
          ((1 / (Real.pi : ℂ)) * ∫ z : ℂ, E z * (Real.exp (-‖z‖ ^ 2) : ℂ))]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-! ### Section 4: 2D Torus Stone-Weierstrass & Tightness -> Weak Convergence on C -/

/-- Periodicized compactly-supported cutoff on UnitAddTorus (Fin 2). -/
private noncomputable def periodicCutoff (f : BoundedContinuousFunction ℂ ℝ) (R : ℝ)
    (p : Fin 2 → ℝ) : ℂ :=
  let L : ℝ := 6 * R
  let z : ℂ := ⟨L * (p 0 - (round (p 0) : ℝ)), L * (p 1 - (round (p 1) : ℝ))⟩
  let χ : ℝ := max 0 (min 1 (2 - ‖z‖ / R))
  ((f z * χ : ℝ) : ℂ)

private lemma periodicCutoff_add_int (f : BoundedContinuousFunction ℂ ℝ) (R : ℝ)
    (p : Fin 2 → ℝ) (m : Fin 2 → ℤ) :
    periodicCutoff f R (fun i => p i + (m i : ℝ)) = periodicCutoff f R p := by
  unfold periodicCutoff
  have h0 : p 0 + (m 0 : ℝ) - (round (p 0 + (m 0 : ℝ)) : ℝ) = p 0 - (round (p 0) : ℝ) := by
    rw [round_add_intCast]
    push_cast
    ring
  have h1 : p 1 + (m 1 : ℝ) - (round (p 1 + (m 1 : ℝ)) : ℝ) = p 1 - (round (p 1) : ℝ) := by
    rw [round_add_intCast]
    push_cast
    ring
  simp only [h0, h1]

private lemma continuous_periodicCutoff (f : BoundedContinuousFunction ℂ ℝ) {R : ℝ} (hR : 0 < R) :
    Continuous (periodicCutoff f R) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hbd : |p 0 - (round (p 0) : ℝ)| < 2 / 5 ∧ |p 1 - (round (p 1) : ℝ)| < 2 / 5
  · rcases hbd with ⟨h0, h1⟩
    let k0 : ℤ := round (p 0)
    let k1 : ℤ := round (p 1)
    have hopen : IsOpen {q : Fin 2 → ℝ | |q 0 - (k0 : ℝ)| < 9 / 20 ∧ |q 1 - (k1 : ℝ)| < 9 / 20} :=
      (isOpen_lt (continuous_abs.comp ((continuous_apply 0).sub continuous_const)) continuous_const).inter
        (isOpen_lt (continuous_abs.comp ((continuous_apply 1).sub continuous_const)) continuous_const)
    have hp_mem : p ∈ {q : Fin 2 → ℝ | |q 0 - (k0 : ℝ)| < 9 / 20 ∧ |q 1 - (k1 : ℝ)| < 9 / 20} := by
      exact ⟨by linarith, by linarith⟩
    have hev : periodicCutoff f R =ᶠ[𝓝 p]
        fun q =>
          let z : ℂ := ⟨6 * R * (q 0 - (k0 : ℝ)), 6 * R * (q 1 - (k1 : ℝ))⟩
          ((f z * max 0 (min 1 (2 - ‖z‖ / R)) : ℝ) : ℂ) := by
      filter_upwards [hopen.mem_nhds hp_mem] with q hq
      have hr0 : round (q 0) = k0 := by
        rw [round_eq_iff]
        have := abs_lt.mp hq.1
        constructor <;> linarith
      have hr1 : round (q 1) = k1 := by
        rw [round_eq_iff]
        have := abs_lt.mp hq.2
        constructor <;> linarith
      simp only [periodicCutoff, hr0, hr1]
    have hcont_loc : Continuous (fun q : Fin 2 → ℝ =>
        let z : ℂ := ⟨6 * R * (q 0 - (k0 : ℝ)), 6 * R * (q 1 - (k1 : ℝ))⟩
        ((f z * max 0 (min 1 (2 - ‖z‖ / R)) : ℝ) : ℂ)) := by
      have hz : Continuous (fun q : Fin 2 → ℝ =>
          (⟨6 * R * (q 0 - (k0 : ℝ)), 6 * R * (q 1 - (k1 : ℝ))⟩ : ℂ)) := by
        have h0c : Continuous (fun q : Fin 2 → ℝ => 6 * R * (q 0 - (k0 : ℝ))) :=
          continuous_const.mul ((continuous_apply (0 : Fin 2)).sub continuous_const)
        have h1c : Continuous (fun q : Fin 2 → ℝ => 6 * R * (q 1 - (k1 : ℝ))) :=
          continuous_const.mul ((continuous_apply (1 : Fin 2)).sub continuous_const)
        have hsumc : Continuous (fun q : Fin 2 → ℝ =>
            ((6 * R * (q 0 - (k0 : ℝ)) : ℝ) : ℂ) +
              ((6 * R * (q 1 - (k1 : ℝ)) : ℝ) : ℂ) * Complex.I) :=
          (Complex.continuous_ofReal.comp h0c).add
            ((Complex.continuous_ofReal.comp h1c).mul continuous_const)
        refine hsumc.congr fun q => ?_
        apply Complex.ext <;> simp
      exact Complex.continuous_ofReal.comp
        ((f.continuous.comp hz).mul
          (continuous_const.max
            (continuous_const.min
              (continuous_const.sub ((continuous_norm.comp hz).div_const R)))))
    exact hcont_loc.continuousAt.congr hev.symm
  · have hlarge : 2 / 5 ≤ |p 0 - (round (p 0) : ℝ)| ∨ 2 / 5 ≤ |p 1 - (round (p 1) : ℝ)| := by
      by_contra h
      push Not at h
      exact hbd h
    have hsub_ge : ∀ (x y : ℝ), |x - (round x : ℝ)| ≥ 2 / 5 → |y - x| < 1 / 20 →
        |y - (round y : ℝ)| > 7 / 20 := by
      intro x y hx hy
      have h1 : ∀ k : ℤ, |x - (k : ℝ)| ≥ 2 / 5 := by
        intro k
        by_cases hk : k = round x
        · subst hk; exact hx
        · have hne : (round x : ℝ) ≠ (k : ℝ) := fun h => hk (by exact_mod_cast h.symm)
          have hgap : (1 : ℝ) ≤ |(round x : ℝ) - (k : ℝ)| := by
            have h1 : (1 : ℤ) ≤ |round x - k| := Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hk))
            have h2 : ((1 : ℤ) : ℝ) ≤ ((|round x - k| : ℤ) : ℝ) := by exact_mod_cast h1
            simpa [Int.cast_abs, Int.cast_sub] using h2
          have hhalf : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
          have htri : |(round x : ℝ) - (k : ℝ)| ≤ |(round x : ℝ) - x| + |x - (k : ℝ)| := by
            have := abs_add_le ((round x : ℝ) - x) (x - (k : ℝ))
            simpa [sub_add_sub_cancel] using this
          rw [abs_sub_comm (round x : ℝ) x] at htri
          linarith
      have hky := h1 (round y)
      have htri : |x - (round y : ℝ)| ≤ |x - y| + |y - (round y : ℝ)| := by
        have := abs_add_le (x - y) (y - (round y : ℝ))
        simpa [sub_add_sub_cancel] using this
      rw [abs_sub_comm] at hy
      linarith
    have hzero_ev : periodicCutoff f R =ᶠ[𝓝 p] fun _ => 0 := by
      rcases hlarge with h0 | h1
      · have hopen : IsOpen {q : Fin 2 → ℝ | |q 0 - p 0| < 1 / 20} :=
          isOpen_lt (continuous_abs.comp ((continuous_apply 0).sub continuous_const)) continuous_const
        have hp_mem : p ∈ {q : Fin 2 → ℝ | |q 0 - p 0| < 1 / 20} := by
          simp
        filter_upwards [hopen.mem_nhds hp_mem] with q hq
        have hq0 := hsub_ge (p 0) (q 0) h0 hq
        dsimp [periodicCutoff]
        set z : ℂ := ⟨6 * R * (q 0 - (round (q 0) : ℝ)), 6 * R * (q 1 - (round (q 1) : ℝ))⟩
        have hz_re : |z.re| > 2 * R := by
          change |6 * R * (q 0 - (round (q 0) : ℝ))| > 2 * R
          rw [abs_mul, abs_of_pos (by positivity)]
          nlinarith
        have hznorm : 2 * R < ‖z‖ := lt_of_lt_of_le hz_re (Complex.abs_re_le_norm z)
        have hdiv : 2 < ‖z‖ / R := by rwa [lt_div_iff₀ hR]
        have hchi : max 0 (min 1 (2 - ‖z‖ / R)) = 0 := by
          rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        simp [hchi]
      · have hopen : IsOpen {q : Fin 2 → ℝ | |q 1 - p 1| < 1 / 20} :=
          isOpen_lt (continuous_abs.comp ((continuous_apply 1).sub continuous_const)) continuous_const
        have hp_mem : p ∈ {q : Fin 2 → ℝ | |q 1 - p 1| < 1 / 20} := by
          simp
        filter_upwards [hopen.mem_nhds hp_mem] with q hq
        have hq1 := hsub_ge (p 1) (q 1) h1 hq
        dsimp [periodicCutoff]
        set z : ℂ := ⟨6 * R * (q 0 - (round (q 0) : ℝ)), 6 * R * (q 1 - (round (q 1) : ℝ))⟩
        have hz_im : |z.im| > 2 * R := by
          change |6 * R * (q 1 - (round (q 1) : ℝ))| > 2 * R
          rw [abs_mul, abs_of_pos (by positivity)]
          nlinarith
        have hznorm : 2 * R < ‖z‖ := lt_of_lt_of_le hz_im (Complex.abs_im_le_norm z)
        have hdiv : 2 < ‖z‖ / R := by rwa [lt_div_iff₀ hR]
        have hchi : max 0 (min 1 (2 - ‖z‖ / R)) = 0 := by
          rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        simp [hchi]
    exact continuousAt_const.congr hzero_ev.symm

/-- Quotient map from R^2 to UnitAddTorus (Fin 2). -/
private def torusProj : (Fin 2 → ℝ) → UnitAddTorus (Fin 2) :=
  fun p i => (p i : UnitAddCircle)

private lemma isOpenQuotientMap_torusProj : IsOpenQuotientMap torusProj := by
  have hcoord : ∀ i : Fin 2, IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)) := fun _ =>
    QuotientAddGroup.isOpenQuotientMap_mk
  exact IsOpenQuotientMap.piMap hcoord

/-- Continuous descent of periodicCutoff to C(UnitAddTorus (Fin 2), C). -/
private lemma periodicCutoff_eq_of_torusProj_eq (f : BoundedContinuousFunction ℂ ℝ) (R : ℝ)
    {p q : Fin 2 → ℝ} (hpq : torusProj p = torusProj q) :
    periodicCutoff f R p = periodicCutoff f R q := by
  have hdiff : ∀ i : Fin 2, ∃ m : ℤ, p i = q i + (m : ℝ) := by
    intro i
    have hi : (p i : UnitAddCircle) = (q i : UnitAddCircle) := congr_fun hpq i
    rw [QuotientAddGroup.eq_iff_sub_mem] at hi
    rcases hi with ⟨m, hm⟩
    have hm' : (m : ℝ) = p i - q i := by
      simpa [zsmul_eq_mul, mul_one] using hm
    refine ⟨m, ?_⟩
    linarith
  choose m hm using hdiff
  have hpeq : p = fun i => q i + (m i : ℝ) := funext hm
  rw [hpeq]
  exact periodicCutoff_add_int f R q m

private noncomputable def torusCutoff (f : BoundedContinuousFunction ℂ ℝ) {R : ℝ} (hR : 0 < R) :
    C(UnitAddTorus (Fin 2), ℂ) := by
  let liftFun : UnitAddTorus (Fin 2) → ℂ := fun u =>
    periodicCutoff f R (Classical.choose (isOpenQuotientMap_torusProj.surjective u))
  have hlift_eq : ∀ p : Fin 2 → ℝ, liftFun (torusProj p) = periodicCutoff f R p := by
    intro p
    exact periodicCutoff_eq_of_torusProj_eq f R
      (Classical.choose_spec (isOpenQuotientMap_torusProj.surjective (torusProj p)))
  have hcont : Continuous liftFun := by
    rw [isOpenQuotientMap_torusProj.isQuotientMap.continuous_iff]
    have : liftFun ∘ torusProj = periodicCutoff f R := funext hlift_eq
    rw [this]
    exact continuous_periodicCutoff f hR
  exact ⟨liftFun, hcont⟩

private lemma torusCutoff_apply_proj (f : BoundedContinuousFunction ℂ ℝ) {R : ℝ} (hR : 0 < R)
    (p : Fin 2 → ℝ) :
    torusCutoff f hR (torusProj p) = periodicCutoff f R p := by
  unfold torusCutoff
  dsimp only [ContinuousMap.coe_mk]
  exact periodicCutoff_eq_of_torusProj_eq f R
    (Classical.choose_spec (isOpenQuotientMap_torusProj.surjective (torusProj p)))

/-- Complex-to-torus projection z ↦ (z.re / (6R), z.im / (6R)) mod Z^2. -/
private noncomputable def toTorus (R : ℝ) (z : ℂ) : UnitAddTorus (Fin 2) :=
  torusProj ![z.re / (6 * R), z.im / (6 * R)]

private lemma continuous_toTorus (R : ℝ) : Continuous (toTorus R) := by
  unfold toTorus torusProj
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact QuotientAddGroup.continuous_mk.comp (Complex.continuous_re.div_const _)
  · exact QuotientAddGroup.continuous_mk.comp (Complex.continuous_im.div_const _)

/-- Pointwise quadratic tail bound between f(z) and torusCutoff f hR (toTorus R z). -/
private lemma norm_sub_torusCutoff_le (f : BoundedContinuousFunction ℂ ℝ) {R : ℝ} (hR : 0 < R)
    (z : ℂ) :
    ‖((f z : ℝ) : ℂ) - torusCutoff f hR (toTorus R z)‖ ≤
      2 * (‖f‖ + 1) * (‖z‖ ^ 2 / R ^ 2) := by
  unfold toTorus
  rw [torusCutoff_apply_proj]
  have hMf : ∀ w : ℂ, |f w| ≤ ‖f‖ + 1 := fun w =>
    (f.norm_coe_le_norm w).trans (by linarith)
  rcases le_or_gt ‖z‖ R with hle | hgt
  · have h6R : 0 < 6 * R := by linarith
    have hre : |z.re / (6 * R)| ≤ 1 / 6 := by
      rw [abs_div, abs_of_pos h6R, div_le_iff₀ h6R]
      have := (Complex.abs_re_le_norm z).trans hle
      linarith
    have him : |z.im / (6 * R)| ≤ 1 / 6 := by
      rw [abs_div, abs_of_pos h6R, div_le_iff₀ h6R]
      have := (Complex.abs_im_le_norm z).trans hle
      linarith
    have hr0 : round (z.re / (6 * R)) = 0 := by
      rw [round_eq_iff]
      have := abs_le.mp hre
      constructor <;> norm_num <;> linarith
    have hr1 : round (z.im / (6 * R)) = 0 := by
      rw [round_eq_iff]
      have := abs_le.mp him
      constructor <;> norm_num <;> linarith
    have hval : periodicCutoff f R ![z.re / (6 * R), z.im / (6 * R)] = ((f z : ℝ) : ℂ) := by
      unfold periodicCutoff
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hr0, hr1,
        Int.cast_zero, sub_zero]
      have hz0 : 6 * R * (z.re / (6 * R)) = z.re := mul_div_cancel₀ _ (by positivity)
      have hz1 : 6 * R * (z.im / (6 * R)) = z.im := mul_div_cancel₀ _ (by positivity)
      have hzeq : (⟨6 * R * (z.re / (6 * R)), 6 * R * (z.im / (6 * R))⟩ : ℂ) = z := by
        apply Complex.ext <;> simp [hz0, hz1]
      rw [hzeq]
      have hdiv : ‖z‖ / R ≤ 1 := (div_le_one hR).mpr hle
      have hchi : max 0 (min 1 (2 - ‖z‖ / R)) = 1 := by
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      simp [hchi]
    rw [hval, sub_self, norm_zero]
    positivity
  · have hcut_le : ‖periodicCutoff f R ![z.re / (6 * R), z.im / (6 * R)]‖ ≤ ‖f‖ + 1 := by
      unfold periodicCutoff
      dsimp only
      set w : ℂ := _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hchi0 : 0 ≤ max 0 (min 1 (2 - ‖w‖ / R)) := le_max_left _ _
      have hchi1 : max 0 (min 1 (2 - ‖w‖ / R)) ≤ 1 :=
        max_le zero_le_one (min_le_left _ _)
      rw [abs_of_nonneg hchi0]
      calc
        |f w| * max 0 (min 1 (2 - ‖w‖ / R)) ≤ (‖f‖ + 1) * 1 :=
          mul_le_mul (hMf w) hchi1 hchi0 (by positivity)
        _ = ‖f‖ + 1 := mul_one _
    have h1 : ‖((f z : ℝ) : ℂ) - periodicCutoff f R ![z.re / (6 * R), z.im / (6 * R)]‖ ≤
        2 * (‖f‖ + 1) := by
      have hf1 : ‖((f z : ℝ) : ℂ)‖ ≤ ‖f‖ + 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact hMf z
      calc
        ‖((f z : ℝ) : ℂ) - periodicCutoff f R ![z.re / (6 * R), z.im / (6 * R)]‖
            ≤ ‖((f z : ℝ) : ℂ)‖ + ‖periodicCutoff f R ![z.re / (6 * R), z.im / (6 * R)]‖ :=
          norm_sub_le _ _
        _ ≤ (‖f‖ + 1) + (‖f‖ + 1) := add_le_add hf1 hcut_le
        _ = 2 * (‖f‖ + 1) := by ring
    have hsq : 1 ≤ ‖z‖ ^ 2 / R ^ 2 := by
      rw [one_le_div (by positivity)]
      nlinarith
    calc
      ‖((f z : ℝ) : ℂ) - periodicCutoff f R ![z.re / (6 * R), z.im / (6 * R)]‖
          ≤ 2 * (‖f‖ + 1) * 1 := by linarith
      _ ≤ 2 * (‖f‖ + 1) * (‖z‖ ^ 2 / R ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)

/-- Every 2D Fourier monomial composed with toTorus R is a characteristic function exp(i <xi, z>). -/
private lemma mFourier_comp_toTorus (R : ℝ) (n : Fin 2 → ℤ) (z : ℂ) :
    UnitAddTorus.mFourier n (toTorus R z) =
      Complex.exp (((inner ℝ (⟨2 * Real.pi * (n 0) / (6 * R),
        2 * Real.pi * (n 1) / (6 * R)⟩ : ℂ) z : ℝ) : ℂ) * Complex.I) := by
  unfold UnitAddTorus.mFourier toTorus torusProj
  simp only [ContinuousMap.coe_mk, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    fourier_coe_apply, Complex.ofReal_one, div_one, ← Complex.exp_add]
  congr 1
  simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_intCast]
  ring

/-- Unconditional 2D Torus Levy Continuity Theorem + L^2 Tightness -> Weak Convergence on C. -/
private theorem weak_tendsto_of_charFun_and_tight
    {Z : ℝ → ℝ → ℂ}
    (hCont : ∀ T : ℝ, 0 < T → ContinuousOn (Z T) (Set.uIcc T (2 * T)))
    (hChar : ∀ ξ : ℂ,
      Tendsto
        (fun T : ℝ => (1 / (T : ℂ)) *
          ∫ t in T..(2 * T), Complex.exp (((inner ℝ ξ (Z T t) : ℝ) : ℂ) * Complex.I))
        atTop
        (𝓝 ((1 / (Real.pi : ℂ)) *
          ∫ z : ℂ, Complex.exp (((inner ℝ ξ z : ℝ) : ℂ) * Complex.I) *
            (Real.exp (-‖z‖ ^ 2) : ℂ))))
    (hTight : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      (1 / T) * ∫ t in T..(2 * T), ‖Z T t‖ ^ 2 ≤ C)
    (f : BoundedContinuousFunction ℂ ℝ) :
    Tendsto
      (fun T : ℝ => (1 / T) * ∫ t in T..(2 * T), f (Z T t))
      atTop
      (𝓝 ((1 / Real.pi) * ∫ z : ℂ, f z * Real.exp (-‖z‖ ^ 2))) := by
  rcases hTight with ⟨C, hC_nonneg, hTight_ev⟩
  have hcomplex :
      Tendsto
        (fun T : ℝ => (1 / (T : ℂ)) * ∫ t in T..(2 * T), ((f (Z T t) : ℝ) : ℂ))
        atTop
        (𝓝 ((1 / (Real.pi : ℂ)) * ∫ z : ℂ, ((f z : ℝ) : ℂ) * (Real.exp (-‖z‖ ^ 2) : ℂ))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let M : ℝ := ‖f‖ + 1
    have hM_pos : 0 < M := by dsimp [M]; positivity
    let R : ℝ := Real.sqrt (12 * M * (C + 1) / ε) + 1
    have hR_pos : 0 < R := by dsimp [R]; positivity
    have hR_sq : 12 * M * (C + 1) / ε < R ^ 2 := by
      have h1 : 0 ≤ Real.sqrt (12 * M * (C + 1) / ε) := Real.sqrt_nonneg _
      have h2 : (Real.sqrt (12 * M * (C + 1) / ε)) ^ 2 = 12 * M * (C + 1) / ε :=
        Real.sq_sqrt (by positivity)
      dsimp [R]
      nlinarith
    have htail_C : 2 * M * C / R ^ 2 < ε / 6 := by
      have h1 : 2 * M * C ≤ 2 * M * (C + 1) := by nlinarith
      rw [div_lt_iff₀ (by positivity)]
      have h2 : 12 * M * (C + 1) < R ^ 2 * ε := (div_lt_iff₀ hε).mp hR_sq
      nlinarith
    have htail_1 : 2 * M / R ^ 2 < ε / 6 := by
      have h1 : 2 * M ≤ 2 * M * (C + 1) := by nlinarith
      rw [div_lt_iff₀ (by positivity)]
      have h2 : 12 * M * (C + 1) < R ^ 2 * ε := (div_lt_iff₀ hε).mp hR_sq
      nlinarith
    let G : C(UnitAddTorus (Fin 2), ℂ) := torusCutoff f hR_pos
    have hdense := UnitAddTorus.span_mFourier_closure_eq_top (d := Fin 2)
    have hG_mem : G ∈ closure (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin 2))) :
        Set C(UnitAddTorus (Fin 2), ℂ)) := by
      change G ∈ (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin 2)))).topologicalClosure
      rw [hdense]
      trivial
    rcases Metric.mem_closure_iff.mp hG_mem (ε / 6) (by positivity) with ⟨P, hP_span, hGP⟩
    have hPG : ∀ z : ℂ, ‖G (toTorus R z) - P (toTorus R z)‖ ≤ ε / 6 := by
      intro z
      have := ContinuousMap.norm_coe_le_norm (G - P) (toTorus R z)
      rw [← dist_eq_norm] at this
      exact this.trans hGP.le
    have hP_tend :
        Tendsto
          (fun T : ℝ => (1 / (T : ℂ)) * ∫ t in T..(2 * T), P (toTorus R (Z T t)))
          atTop
          (𝓝 ((1 / (Real.pi : ℂ)) * ∫ z : ℂ, P (toTorus R z) * (Real.exp (-‖z‖ ^ 2) : ℂ))) := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hP_span
      · rintro _ ⟨n, rfl⟩
        have hcomp : ∀ z : ℂ, UnitAddTorus.mFourier n (toTorus R z) =
            Complex.exp (((inner ℝ (⟨2 * Real.pi * (n 0) / (6 * R),
              2 * Real.pi * (n 1) / (6 * R)⟩ : ℂ) z : ℝ) : ℂ) * Complex.I) :=
          mFourier_comp_toTorus R n
        simp_rw [hcomp]
        exact hChar _
      · simp
      · intro P1 P2 _ _ h1 h2
        have hsum := h1.add h2
        have hP1_g : Integrable (fun z : ℂ => P1 (toTorus R z) * (Real.exp (-‖z‖ ^ 2) : ℂ)) := by
          have hi := integrable_mul_gaussian (g := fun z => P1 (toTorus R z))
            (P1.continuous.comp (continuous_toTorus R)) (M := ‖P1‖)
            (fun z => P1.norm_coe_le_norm _)
          exact hi.congr (Filter.Eventually.of_forall fun z => by
            dsimp only; rw [Complex.real_smul, mul_comm])
        have hP2_g : Integrable (fun z : ℂ => P2 (toTorus R z) * (Real.exp (-‖z‖ ^ 2) : ℂ)) := by
          have hi := integrable_mul_gaussian (g := fun z => P2 (toTorus R z))
            (P2.continuous.comp (continuous_toTorus R)) (M := ‖P2‖)
            (fun z => P2.norm_coe_le_norm _)
          exact hi.congr (Filter.Eventually.of_forall fun z => by
            dsimp only; rw [Complex.real_smul, mul_comm])
        have hrhs :
            ((1 / (Real.pi : ℂ)) * ∫ z : ℂ, P1 (toTorus R z) * (Real.exp (-‖z‖ ^ 2) : ℂ)) +
              ((1 / (Real.pi : ℂ)) * ∫ z : ℂ, P2 (toTorus R z) * (Real.exp (-‖z‖ ^ 2) : ℂ)) =
            (1 / (Real.pi : ℂ)) *
              ∫ z : ℂ, (P1 + P2) (toTorus R z) * (Real.exp (-‖z‖ ^ 2) : ℂ) := by
          rw [← mul_add, ← integral_add hP1_g hP2_g]
          congr 1
          refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          simp [add_mul]
        rw [hrhs] at hsum
        refine hsum.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        have h1i : IntervalIntegrable (fun t => P1 (toTorus R (Z T t))) volume T (2 * T) :=
          ((P1.continuous.comp (continuous_toTorus R)).comp_continuousOn (hCont T hT)).intervalIntegrable
        have h2i : IntervalIntegrable (fun t => P2 (toTorus R (Z T t))) volume T (2 * T) :=
          ((P2.continuous.comp (continuous_toTorus R)).comp_continuousOn (hCont T hT)).intervalIntegrable
        rw [← mul_add, ← intervalIntegral.integral_add h1i h2i]
        rfl
      · intro c P1 _ h1
        have hsmul := h1.const_mul c
        have hrhs :
            c * ((1 / (Real.pi : ℂ)) * ∫ z : ℂ, P1 (toTorus R z) * (Real.exp (-‖z‖ ^ 2) : ℂ)) =
              (1 / (Real.pi : ℂ)) *
                ∫ z : ℂ, (c • P1) (toTorus R z) * (Real.exp (-‖z‖ ^ 2) : ℂ) := by
          have hfeq : (fun z : ℂ => (c • P1) (toTorus R z) * (Real.exp (-‖z‖ ^ 2) : ℂ)) =
              fun z => c * (P1 (toTorus R z) * (Real.exp (-‖z‖ ^ 2) : ℂ)) := by
            ext z
            simp [mul_assoc]
          rw [hfeq, integral_const_mul]
          ring
        rw [hrhs] at hsmul
        refine hsmul.congr fun T => ?_
        have hfeq : (fun t => (c • P1) (toTorus R (Z T t))) =
            fun t => c * P1 (toTorus R (Z T t)) := by
          ext t
          simp
        rw [hfeq, intervalIntegral.integral_const_mul]
        ring
    have hP_ev : ∀ᶠ T : ℝ in atTop,
        dist ((1 / (T : ℂ)) * ∫ t in T..(2 * T), P (toTorus R (Z T t)))
          ((1 / (Real.pi : ℂ)) * ∫ z : ℂ, P (toTorus R z) * (Real.exp (-‖z‖ ^ 2) : ℂ)) < ε / 6 :=
      Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp hP_tend) (ε / 6) (by positivity))
    have hall := hTight_ev.and (hP_ev.and (eventually_gt_atTop (0 : ℝ)))
    rcases Filter.eventually_atTop.mp hall with ⟨T0, hT0⟩
    refine ⟨T0, fun T hT => ?_⟩
    rcases hT0 T hT with ⟨hT_tight, hT_P, hTpos⟩
    have hcz := hCont T hTpos
    have hf_int : IntervalIntegrable (fun t => ((f (Z T t) : ℝ) : ℂ)) volume T (2 * T) :=
      ((Complex.continuous_ofReal.comp f.continuous).comp_continuousOn hcz).intervalIntegrable
    have hG_int : IntervalIntegrable (fun t => G (toTorus R (Z T t))) volume T (2 * T) :=
      ((G.continuous.comp (continuous_toTorus R)).comp_continuousOn hcz).intervalIntegrable
    have hP_int : IntervalIntegrable (fun t => P (toTorus R (Z T t))) volume T (2 * T) :=
      ((P.continuous.comp (continuous_toTorus R)).comp_continuousOn hcz).intervalIntegrable
    have hnorm2_int : IntervalIntegrable (fun t => ‖Z T t‖ ^ 2) volume T (2 * T) :=
      ((continuous_norm.comp_continuousOn hcz).pow 2).intervalIntegrable
    have hTnorm : ‖(1 / (T : ℂ))‖ = 1 / T := by
      rw [one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hTpos.le, one_div]
    have hpinorm : ‖(1 / (Real.pi : ℂ))‖ = 1 / Real.pi := by
      rw [one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, one_div]
    have hd1 :
        dist ((1 / (T : ℂ)) * ∫ t in T..(2 * T), ((f (Z T t) : ℝ) : ℂ))
          ((1 / (T : ℂ)) * ∫ t in T..(2 * T), G (toTorus R (Z T t))) < ε / 6 := by
      rw [dist_eq_norm, ← mul_sub, ← intervalIntegral.integral_sub hf_int hG_int, norm_mul, hTnorm]
      have hbd : ‖∫ t in T..(2 * T), (((f (Z T t) : ℝ) : ℂ) - G (toTorus R (Z T t)))‖ ≤
          ∫ t in T..(2 * T), (2 * M / R ^ 2) * ‖Z T t‖ ^ 2 := by
        refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
          (hnorm2_int.const_mul _)
        filter_upwards with t _
        have := norm_sub_torusCutoff_le f hR_pos (Z T t)
        dsimp [G, M] at this ⊢
        linarith [show 2 * (‖f‖ + 1) * (‖Z T t‖ ^ 2 / R ^ 2) =
          2 * (‖f‖ + 1) / R ^ 2 * ‖Z T t‖ ^ 2 by ring]
      rw [intervalIntegral.integral_const_mul] at hbd
      have hstep :
          (1 / T) * ‖∫ t in T..(2 * T), (((f (Z T t) : ℝ) : ℂ) - G (toTorus R (Z T t)))‖ ≤
            2 * M * C / R ^ 2 := by
        calc
          (1 / T) * ‖∫ t in T..(2 * T), (((f (Z T t) : ℝ) : ℂ) - G (toTorus R (Z T t)))‖
              ≤ (1 / T) * ((2 * M / R ^ 2) * ∫ t in T..(2 * T), ‖Z T t‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
          _ = (2 * M / R ^ 2) * ((1 / T) * ∫ t in T..(2 * T), ‖Z T t‖ ^ 2) := by ring
          _ ≤ (2 * M / R ^ 2) * C := mul_le_mul_of_nonneg_left hT_tight (by positivity)
          _ = 2 * M * C / R ^ 2 := by ring
      exact lt_of_le_of_lt hstep htail_C
    have hd2 :
        dist ((1 / (T : ℂ)) * ∫ t in T..(2 * T), G (toTorus R (Z T t)))
          ((1 / (T : ℂ)) * ∫ t in T..(2 * T), P (toTorus R (Z T t))) ≤ ε / 6 := by
      rw [dist_eq_norm, ← mul_sub, ← intervalIntegral.integral_sub hG_int hP_int, norm_mul, hTnorm]
      have hbd : ‖∫ t in T..(2 * T), (G (toTorus R (Z T t)) - P (toTorus R (Z T t)))‖ ≤
          (ε / 6) * |2 * T - T| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => hPG (Z T t)
      have hlen : |2 * T - T| = T := by
        rw [show 2 * T - T = T by ring, abs_of_pos hTpos]
      rw [hlen] at hbd
      calc
        (1 / T) * ‖∫ t in T..(2 * T), (G (toTorus R (Z T t)) - P (toTorus R (Z T t)))‖
            ≤ (1 / T) * ((ε / 6) * T) := mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = ε / 6 := by field_simp [hTpos.ne']
    have hf_g : Integrable (fun z : ℂ => ((f z : ℝ) : ℂ) * (Real.exp (-‖z‖ ^ 2) : ℂ)) := by
      have hi := integrable_mul_gaussian (g := fun z => ((f z : ℝ) : ℂ))
        (Complex.continuous_ofReal.comp f.continuous) (M := ‖f‖)
        (fun z => by simpa [Complex.norm_real] using f.norm_coe_le_norm z)
      exact hi.congr (Filter.Eventually.of_forall fun z => by
        dsimp only; rw [Complex.real_smul, mul_comm])
    have hG_g : Integrable (fun z : ℂ => G (toTorus R z) * (Real.exp (-‖z‖ ^ 2) : ℂ)) := by
      have hi := integrable_mul_gaussian (g := fun z => G (toTorus R z))
        (G.continuous.comp (continuous_toTorus R)) (M := ‖G‖)
        (fun z => G.norm_coe_le_norm _)
      exact hi.congr (Filter.Eventually.of_forall fun z => by
        dsimp only; rw [Complex.real_smul, mul_comm])
    have hP_g : Integrable (fun z : ℂ => P (toTorus R z) * (Real.exp (-‖z‖ ^ 2) : ℂ)) := by
      have hi := integrable_mul_gaussian (g := fun z => P (toTorus R z))
        (P.continuous.comp (continuous_toTorus R)) (M := ‖P‖)
        (fun z => P.norm_coe_le_norm _)
      exact hi.congr (Filter.Eventually.of_forall fun z => by
        dsimp only; rw [Complex.real_smul, mul_comm])
    have hd4 :
        dist ((1 / (Real.pi : ℂ)) * ∫ z : ℂ, P (toTorus R z) * (Real.exp (-‖z‖ ^ 2) : ℂ))
          ((1 / (Real.pi : ℂ)) * ∫ z : ℂ, G (toTorus R z) * (Real.exp (-‖z‖ ^ 2) : ℂ)) ≤ ε / 6 := by
      rw [dist_comm, dist_eq_norm, ← mul_sub, ← integral_sub hG_g hP_g, norm_mul, hpinorm]
      have h0 : Integrable (fun z : ℂ => Real.exp (-‖z‖ ^ 2)) := by
        simpa using integrable_norm_pow_two_mul_exp 0
      have hbd :
          ‖∫ z : ℂ, (G (toTorus R z) * (Real.exp (-‖z‖ ^ 2) : ℂ) -
              P (toTorus R z) * (Real.exp (-‖z‖ ^ 2) : ℂ))‖ ≤
            ∫ z : ℂ, (ε / 6) * Real.exp (-‖z‖ ^ 2) := by
        refine norm_integral_le_of_norm_le (h0.const_mul (ε / 6)) ?_
        filter_upwards with z
        rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_right (hPG z) (Real.exp_pos _).le
      rw [integral_const_mul] at hbd
      calc
        (1 / Real.pi) *
            ‖∫ z : ℂ, (G (toTorus R z) * (Real.exp (-‖z‖ ^ 2) : ℂ) -
              P (toTorus R z) * (Real.exp (-‖z‖ ^ 2) : ℂ))‖
            ≤ (1 / Real.pi) * ((ε / 6) * ∫ z : ℂ, Real.exp (-‖z‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = (ε / 6) * ((1 / Real.pi) * ∫ z : ℂ, Real.exp (-‖z‖ ^ 2)) := by ring
        _ = ε / 6 := by rw [gaussian_integral_one, mul_one]
    have hd5 :
        dist ((1 / (Real.pi : ℂ)) * ∫ z : ℂ, G (toTorus R z) * (Real.exp (-‖z‖ ^ 2) : ℂ))
          ((1 / (Real.pi : ℂ)) * ∫ z : ℂ, ((f z : ℝ) : ℂ) * (Real.exp (-‖z‖ ^ 2) : ℂ)) < ε / 6 := by
      rw [dist_comm, dist_eq_norm, ← mul_sub, ← integral_sub hf_g hG_g, norm_mul, hpinorm]
      have h1 : Integrable (fun z : ℂ => ‖z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) := by
        simpa using integrable_norm_pow_two_mul_exp 1
      have hbd :
          ‖∫ z : ℂ, (((f z : ℝ) : ℂ) * (Real.exp (-‖z‖ ^ 2) : ℂ) -
              G (toTorus R z) * (Real.exp (-‖z‖ ^ 2) : ℂ))‖ ≤
            ∫ z : ℂ, (2 * M / R ^ 2) * (‖z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) := by
        refine norm_integral_le_of_norm_le (h1.const_mul _) ?_
        filter_upwards with z
        rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        have := norm_sub_torusCutoff_le f hR_pos z
        dsimp [G, M] at this ⊢
        calc
          ‖((f z : ℝ) : ℂ) - torusCutoff f hR_pos (toTorus R z)‖ * Real.exp (-‖z‖ ^ 2)
              ≤ (2 * (‖f‖ + 1) * (‖z‖ ^ 2 / R ^ 2)) * Real.exp (-‖z‖ ^ 2) :=
            mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
          _ = 2 * (‖f‖ + 1) / R ^ 2 * (‖z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) := by ring
      rw [integral_const_mul] at hbd
      have hg1 : (1 / Real.pi) * ∫ z : ℂ, ‖z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) = 1 := by
        simpa using gaussian_norm_pow_two 1
      have hstep :
          (1 / Real.pi) *
              ‖∫ z : ℂ, (((f z : ℝ) : ℂ) * (Real.exp (-‖z‖ ^ 2) : ℂ) -
                G (toTorus R z) * (Real.exp (-‖z‖ ^ 2) : ℂ))‖ ≤
            2 * M / R ^ 2 := by
        calc
          (1 / Real.pi) *
              ‖∫ z : ℂ, (((f z : ℝ) : ℂ) * (Real.exp (-‖z‖ ^ 2) : ℂ) -
                G (toTorus R z) * (Real.exp (-‖z‖ ^ 2) : ℂ))‖
              ≤ (1 / Real.pi) * ((2 * M / R ^ 2) * ∫ z : ℂ, ‖z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
          _ = (2 * M / R ^ 2) * ((1 / Real.pi) * ∫ z : ℂ, ‖z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) := by ring
          _ = 2 * M / R ^ 2 := by rw [hg1, mul_one]
      exact lt_of_le_of_lt hstep htail_1
    have htri :
        dist ((1 / (T : ℂ)) * ∫ t in T..(2 * T), ((f (Z T t) : ℝ) : ℂ))
          ((1 / (Real.pi : ℂ)) * ∫ z : ℂ, ((f z : ℝ) : ℂ) * (Real.exp (-‖z‖ ^ 2) : ℂ)) ≤
        dist ((1 / (T : ℂ)) * ∫ t in T..(2 * T), ((f (Z T t) : ℝ) : ℂ))
          ((1 / (T : ℂ)) * ∫ t in T..(2 * T), G (toTorus R (Z T t))) +
        dist ((1 / (T : ℂ)) * ∫ t in T..(2 * T), G (toTorus R (Z T t)))
          ((1 / (T : ℂ)) * ∫ t in T..(2 * T), P (toTorus R (Z T t))) +
        dist ((1 / (T : ℂ)) * ∫ t in T..(2 * T), P (toTorus R (Z T t)))
          ((1 / (Real.pi : ℂ)) * ∫ z : ℂ, P (toTorus R z) * (Real.exp (-‖z‖ ^ 2) : ℂ)) +
        dist ((1 / (Real.pi : ℂ)) * ∫ z : ℂ, P (toTorus R z) * (Real.exp (-‖z‖ ^ 2) : ℂ))
          ((1 / (Real.pi : ℂ)) * ∫ z : ℂ, G (toTorus R z) * (Real.exp (-‖z‖ ^ 2) : ℂ)) +
        dist ((1 / (Real.pi : ℂ)) * ∫ z : ℂ, G (toTorus R z) * (Real.exp (-‖z‖ ^ 2) : ℂ))
          ((1 / (Real.pi : ℂ)) * ∫ z : ℂ, ((f z : ℝ) : ℂ) * (Real.exp (-‖z‖ ^ 2) : ℂ)) := by
      set a0 := (1 / (T : ℂ)) * ∫ t in T..(2 * T), ((f (Z T t) : ℝ) : ℂ)
      set a1 := (1 / (T : ℂ)) * ∫ t in T..(2 * T), G (toTorus R (Z T t))
      set a2 := (1 / (T : ℂ)) * ∫ t in T..(2 * T), P (toTorus R (Z T t))
      set a3 := (1 / (Real.pi : ℂ)) * ∫ z : ℂ, P (toTorus R z) * (Real.exp (-‖z‖ ^ 2) : ℂ)
      set a4 := (1 / (Real.pi : ℂ)) * ∫ z : ℂ, G (toTorus R z) * (Real.exp (-‖z‖ ^ 2) : ℂ)
      set a5 := (1 / (Real.pi : ℂ)) * ∫ z : ℂ, ((f z : ℝ) : ℂ) * (Real.exp (-‖z‖ ^ 2) : ℂ)
      linarith [dist_triangle a0 a1 a5, dist_triangle a1 a2 a5,
        dist_triangle a2 a3 a5, dist_triangle a3 a4 a5]
    linarith
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hcomplex
  have hrhs_re :
      ((1 / (Real.pi : ℂ)) * ∫ z : ℂ, ((f z : ℝ) : ℂ) * (Real.exp (-‖z‖ ^ 2) : ℂ)).re =
        (1 / Real.pi) * ∫ z : ℂ, f z * Real.exp (-‖z‖ ^ 2) := by
    have heq : (fun z : ℂ => ((f z : ℝ) : ℂ) * (Real.exp (-‖z‖ ^ 2) : ℂ)) =
        fun z => ((f z * Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ) := by
      ext z; push_cast; rfl
    have hint_ofR : ∫ z : ℂ, ((f z * Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ) =
        ((∫ z : ℂ, f z * Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ) := integral_ofReal
    rw [heq, hint_ofR]
    simp
  rw [hrhs_re] at hre
  refine hre.congr fun T => ?_
  dsimp only [Function.comp_apply]
  rw [intervalIntegral.integral_ofReal]
  simp

/-- H1: Settled second-moment asymptotic (Rane 1983 / Heap-Sahay arXiv:2405.10888):
(1 / T) int_T^{2T} ‖zeta(1/2 + it, alpha) / sqrt(log T)‖^2 dt -> 1.
Provides L^2 tightness and the k = 1 diagonal moment. -/
def H1 : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → Irrational α →
    (∃ μ : ℝ, μ < 3 ∧ ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, 1 / (q : ℝ) ^ μ ≤ |α - (p : ℝ) / q|) →
    Tendsto
      (fun T : ℝ => (1 / T) * ∫ t in T..(2 * T),
        ‖HurwitzZeta.hurwitzZeta (α : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I) /
          (Real.sqrt (Real.log T) : ℂ)‖ ^ 2)
      atTop (𝓝 (1 : ℝ))

/-- H2: Open Heap-Sahay Conjecture 1 (higher diagonal even moments k >= 2):
(1 / T) int_T^{2T} ‖zeta(1/2 + it, alpha) / sqrt(log T)‖^(2k) dt -> k!. -/
def H2 : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → Irrational α →
    (∃ μ : ℝ, μ < 3 ∧ ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, 1 / (q : ℝ) ^ μ ≤ |α - (p : ℝ) / q|) →
    ∀ k : ℕ, 2 ≤ k →
      Tendsto
        (fun T : ℝ => (1 / T) * ∫ t in T..(2 * T),
          ‖HurwitzZeta.hurwitzZeta (α : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I) /
            (Real.sqrt (Real.log T) : ℂ)‖ ^ (2 * k))
        atTop (𝓝 (k.factorial : ℝ))

/-- H3: Open off-diagonal phase cancellation for m < n (m > n follows unconditionally by
complex conjugation symmetry):
(1 / T) int_T^{2T} Z_t^m (conj Z_t)^n dt -> 0. -/
def H3 : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → Irrational α →
    (∃ μ : ℝ, μ < 3 ∧ ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, 1 / (q : ℝ) ^ μ ≤ |α - (p : ℝ) / q|) →
    ∀ m n : ℕ, m < n →
      Tendsto
        (fun T : ℝ => (1 / (T : ℂ)) * ∫ t in T..(2 * T),
          (HurwitzZeta.hurwitzZeta (α : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I) /
            (Real.sqrt (Real.log T) : ℂ)) ^ m *
          (starRingEnd ℂ
            (HurwitzZeta.hurwitzZeta (α : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I) /
              (Real.sqrt (Real.log T) : ℂ))) ^ n)
        atTop (𝓝 (0 : ℂ))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2405_10888_c2.main := by
  intro h1 h2 h3 α hα0 hα1 hIrr hExp f
  have hCont : ∀ T : ℝ, 0 < T → ContinuousOn (normZeta α T) (Set.uIcc T (2 * T)) :=
    fun T hT => continuousOn_normZeta α T hT
  have hSecond : Tendsto (fun T : ℝ => (1 / T) * ∫ t in T..(2 * T), ‖normZeta α T t‖ ^ 2)
      atTop (𝓝 (1 : ℝ)) := h1 α hα0 hα1 hIrr hExp
  have hTight : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      (1 / T) * ∫ t in T..(2 * T), ‖normZeta α T t‖ ^ 2 ≤ C := by
    refine ⟨2, by norm_num, ?_⟩
    rcases (Metric.tendsto_atTop.mp hSecond) 1 zero_lt_one with ⟨T0, hT0⟩
    filter_upwards [eventually_ge_atTop T0] with T hT
    have hd := hT0 T hT
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  have hMom : ∀ m n : ℕ,
      Tendsto (fun T : ℝ => (1 / (T : ℂ)) *
          ∫ t in T..(2 * T), (normZeta α T t) ^ m * (starRingEnd ℂ (normZeta α T t)) ^ n)
        atTop (𝓝 (if m = n then (m.factorial : ℂ) else 0)) := by
    intro m n
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · simp only [ne_of_lt hlt, ↓reduceIte]
      exact h3 α hα0 hα1 hIrr hExp m n hlt
    · simp only [↓reduceIte]
      have hreal : Tendsto (fun T : ℝ => (1 / T) * ∫ t in T..(2 * T), ‖normZeta α T t‖ ^ (2 * m))
          atTop (𝓝 (m.factorial : ℝ)) := by
        cases m with
        | zero =>
          simp only [mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one]
          have hev : (fun T : ℝ => (1 / T) * ∫ _ in T..(2 * T), (1 : ℝ)) =ᶠ[atTop] fun _ => 1 := by
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
            field_simp [hT.ne']
            ring
          exact tendsto_const_nhds.congr' hev.symm
        | succ m' =>
          cases m' with
          | zero => simpa using hSecond
          | succ m'' => exact h2 α hα0 hα1 hIrr hExp (m'' + 2) (by omega)
      have hcast := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
      refine hcast.congr fun T => ?_
      dsimp only [Function.comp_apply]
      have heq : ∀ t : ℝ, (normZeta α T t) ^ m * (starRingEnd ℂ (normZeta α T t)) ^ m =
          ((‖normZeta α T t‖ ^ (2 * m) : ℝ) : ℂ) := by
        intro t
        rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_mul]
        push_cast
        rfl
      simp_rw [heq, intervalIntegral.integral_ofReal]
      simp
    · simp only [ne_of_gt hgt, ↓reduceIte]
      have hsw := h3 α hα0 hα1 hIrr hExp n m hgt
      have hconj := Complex.continuous_conj.continuousAt.tendsto.comp hsw
      simp only [map_zero] at hconj
      refine hconj.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      dsimp only [Function.comp_apply]
      rw [map_mul, map_div₀, map_one, Complex.conj_ofReal]
      congr 1
      change starRingEnd ℂ (∫ t in T..(2 * T),
          (normZeta α T t) ^ n * (starRingEnd ℂ (normZeta α T t)) ^ m) =
        ∫ t in T..(2 * T), (normZeta α T t) ^ m * (starRingEnd ℂ (normZeta α T t)) ^ n
      have hint_nm : IntervalIntegrable
          (fun t => (normZeta α T t) ^ n * (starRingEnd ℂ (normZeta α T t)) ^ m) volume T (2 * T) :=
        (((hCont T hT).pow n).mul
          ((Complex.continuous_conj.comp_continuousOn (hCont T hT)).pow m)).intervalIntegrable
      have hconj_int :
          starRingEnd ℂ (∫ t in T..(2 * T),
              (normZeta α T t) ^ n * (starRingEnd ℂ (normZeta α T t)) ^ m) =
            ∫ t in T..(2 * T),
              starRingEnd ℂ ((normZeta α T t) ^ n * (starRingEnd ℂ (normZeta α T t)) ^ m) := by
        simpa [Complex.conjCLE_apply] using
          (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint_nm).symm
      rw [hconj_int]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp [mul_comm]
  exact weak_tendsto_of_charFun_and_tight hCont
    (charFun_tendsto_of_moments hCont hMom) hTight f

end OMA.R_arxiv_2405_10888_c2_R1
