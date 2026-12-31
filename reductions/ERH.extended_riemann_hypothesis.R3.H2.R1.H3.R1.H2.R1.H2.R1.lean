import OMAReductions.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R1_H2_R1
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Topology
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.RingTheory.Ideal.Int

-- Credit: @zainhash

/-! The lower-collar problem through a one-sided mean bound for degree-one primes.

The logarithm of the pole-cleared zeta quotient has an Euler germ determined
by the centered count and a holomorphic correction. A bound for the integral of
its negative part gives a holomorphic correction and leaves a positive
Laplace transform for the positive part. Positivity
rules out a convergence boundary inside the proposed zero-free half-plane.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R1_H2_R1_H2_R1

open Complex Filter Set Asymptotics MeasureTheory Finset NumberField
open scoped Topology ENNReal NNReal

private theorem absNorm_map_int (I : Ideal (𝓞 ℚ)) :
    (I.map (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ)).absNorm = I.absNorm := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact (Nat.card_congr
    (Ideal.quotientEquiv I _ Rat.ringOfIntegersEquiv rfl).toEquiv).symm

private theorem rational_ideal_norm_fiber (n : ℕ) :
    Nat.card {I : Ideal (𝓞 ℚ) // I.absNorm = n} = 1 := by
  let e := Rat.ringOfIntegersEquiv
  let J : Ideal (𝓞 ℚ) := Ideal.span {(n : 𝓞 ℚ)}
  have hmap : J.map (e : 𝓞 ℚ →+* ℤ) = Ideal.span {(n : ℤ)} := by
    simp [J, Ideal.map_span]
  have hJ : J.absNorm = n := by
    rw [← absNorm_map_int J, hmap]
    simpa [Ideal.absNorm_apply, Submodule.cardQuot_apply] using Int.card_ideal_quot n
  let u : {I : Ideal (𝓞 ℚ) // I.absNorm = n} := ⟨J, hJ⟩
  have hUnique (I : {I : Ideal (𝓞 ℚ) // I.absNorm = n}) : I = u := by
    apply Subtype.ext
    change I.1 = J
    apply e.idealComapOrderIso.symm.injective
    simp only [RingEquiv.idealComapOrderIso_symm_apply]
    change I.1.map (e : 𝓞 ℚ →+* ℤ) = J.map (e : 𝓞 ℚ →+* ℤ)
    rw [hmap, ← Int.ideal_span_absNorm_eq_self (I.1.map (e : 𝓞 ℚ →+* ℤ)),
      absNorm_map_int, I.2]
  let : Unique {I : Ideal (𝓞 ℚ) // I.absNorm = n} := ⟨⟨u⟩, hUnique⟩
  exact Nat.card_unique

/-- Mathlib's rational norm-fiber series has the usual complex zeta germ. -/
private theorem rational_dedekindZeta_eq (s : ℂ) (hs : 1 < s.re) :
    dedekindZeta ℚ s = riemannZeta s := by
  rw [← LSeries_one_eq_riemannZeta hs, dedekindZeta]
  simp only [rational_ideal_norm_fiber, Nat.cast_one]
  rfl

/-- Equality on the right germ extends to the upper part of the strip,
including its real boundary. The union below avoids the pole at one. -/
private theorem eqOn_upperBand_of_right {A B : ℂ → ℂ} {r : ℝ} (hr : r < 1)
    (hA : AnalyticOnNhd ℂ A ({z : ℂ | r < z.re} ∩ {1}ᶜ))
    (hB : AnalyticOnNhd ℂ B ({z : ℂ | r < z.re} ∩ {1}ᶜ))
    (hAB : ∀ z : ℂ, 1 < z.re → A z = B z) {z : ℂ}
    (hz : r < z.re) (hz₁ : z ≠ 1) (hzi : 0 ≤ z.im) :
    A z = B z := by
  -- The upper half-strip with strict inequality in the real part is
  -- joined to the right germ above the real axis; continuity adds real points.
  let U : Set ℂ := {z | r < z.re} ∩ {z | 0 < z.im}
  let V : Set ℂ := {z | 1 < z.re}
  have hU₁ : U ⊆ ({z : ℂ | r < z.re} ∩ {1}ᶜ) := by
    rintro w ⟨hw, hi⟩
    refine ⟨hw, ?_⟩
    rintro (he : w = 1)
    subst w
    simp at hi
  have hV₁ : V ⊆ ({z : ℂ | r < z.re} ∩ {1}ᶜ) := by
    intro w hw
    change 1 < w.re at hw
    refine ⟨hr.trans hw, ?_⟩
    rintro (he : w = 1)
    subst w
    simp at hw
  have hU : Convex ℝ U :=
    (convex_halfSpace_gt Complex.reLm.isLinear r).inter
      (convex_halfSpace_gt Complex.imLm.isLinear 0)
  have hV : Convex ℝ V := convex_halfSpace_gt Complex.reLm.isLinear 1
  have hInt : (U ∩ V).Nonempty := by
    refine ⟨2 + Complex.I, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · change r < (2 + Complex.I).re
      simp
      linarith
    · change 0 < (2 + Complex.I).im
      norm_num
    · change 1 < (2 + Complex.I).re
      norm_num
  have hconn := IsPreconnected.union' hInt hU.isPreconnected hV.isPreconnected
  have h₂ : (2 : ℂ) ∈ U ∪ V := Or.inr (by change 1 < (2 : ℂ).re; norm_num)
  have hN : V ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by change 1 < (2 : ℂ).re; norm_num)
  have hEq : EqOn A B (U ∪ V) :=
    (hA.mono (union_subset hU₁ hV₁)).eqOn_of_preconnected_of_eventuallyEq
      (hB.mono (union_subset hU₁ hV₁)) hconn h₂
      ((show ∀ᶠ w in 𝓝 (2 : ℂ), w ∈ V from hN).mono fun w hw => hAB w hw)
  rcases hzi.lt_or_eq with hi | hi
  · exact hEq (Or.inl ⟨hz, hi⟩)
  · have hzA : AnalyticAt ℂ A z := hA z ⟨hz, hz₁⟩
    have hzB : AnalyticAt ℂ B z := hB z ⟨hz, hz₁⟩
    let γ (t : ℝ) := z + t * Complex.I
    have hc : ContinuousAt γ 0 := by fun_prop
    have ht : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 z) := by
      simpa [γ] using hc.mono_left nhdsWithin_le_nhds
    have hAB' : (fun t => A (γ t)) =ᶠ[𝓝[>] (0 : ℝ)] fun t => B (γ t) := by
      filter_upwards [self_mem_nhdsWithin] with t ht'
      apply hEq (Or.inl ⟨?_, ?_⟩)
      · simpa [γ, Complex.mul_re] using hz
      · simpa [γ, Complex.mul_im, ← hi] using ht'
    exact tendsto_nhds_unique ((hzA.continuousAt.tendsto.comp ht).congr' hAB')
      (hzB.continuousAt.tendsto.comp ht)

/-- The pole-cleared Dedekind zeta function over a totally real or CM field. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (∀ x : K, ∃ y : K, ∀ φ : K →+* ℂ, φ y = star (φ x)) →
    ∃ W : ℂ → ℂ, Differentiable ℂ W ∧
      (∀ z : ℂ, 1 < z.re → W z = (z - 1) * dedekindZeta K z) ∧
      ∀ z : ℂ, 3 / 4 < z.re → W z ≠ 0

/-- A dyadic integral bound for the negative part of the linearly smoothed
excess of degree-one prime ideals over rational primes outside the totally
real and CM families. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (¬ ∀ x : K, ∃ y : K, ∀ φ : K →+* ℂ, φ y = star (φ x)) →
    let a : ℕ → ℝ := fun n =>
      (Nat.card {p : Ideal (𝓞 K) // p.IsPrime ∧ p ≠ ⊥ ∧ p.absNorm.Prime ∧ p.absNorm = n} : ℝ) -
        (if n.Prime then 1 else 0)
    let S : ℝ → ℝ := fun t =>
      ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, a n * max 0 (1 - (n : ℝ) / t)
    ∀ b : ℝ, 3 / 4 < b → b < 1 →
      ∃ C : ℝ, ∀ T ≥ 1, (∫ t in T..(2 * T), max 0 (-S t)) ≤ C * T ^ (b + 1)

/-- The convergent Euler germ and its holomorphic higher-degree correction,
with the pole cleared before continuing the Dedekind factor. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (¬ ∀ x : K, ∃ y : K, ∀ φ : K →+* ℂ, φ y = star (φ x)) →
    let a : ℕ → ℝ := fun n =>
      (Nat.card {p : Ideal (𝓞 K) // p.IsPrime ∧ p ≠ ⊥ ∧ p.absNorm.Prime ∧ p.absNorm = n} : ℝ) -
        (if n.Prime then 1 else 0)
    let S : ℝ → ℝ := fun t =>
      ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, a n * max 0 (1 - (n : ℝ) / t)
    Continuous S ∧ (∀ t < 1, S t = 0) ∧ S =O[atTop] (fun t : ℝ => t) ∧
      ∃ W E : ℂ → ℂ, Differentiable ℂ W ∧ DifferentiableOn ℂ E {z : ℂ | 1 / 2 < z.re} ∧
        ∀ z : ℂ, 1 < z.re → W z = (z - 1) * dedekindZeta K z ∧
          dedekindZeta K z = riemannZeta z *
            Complex.exp (z * (z + 1) * mellin (fun t => (S t : ℂ)) (-z) + E z)

section

private theorem norm_exp_moment (n : ℕ) {b d : ℝ} (hd : 0 < d) {z : ℂ} (hz : b + d ≤ z.re)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖(-(t : ℂ)) ^ n * Complex.exp (-z * t)‖ ≤
      ((n.factorial : ℝ) / d ^ n) * Real.exp (-b * t) := by
  have hfac : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h₁ : t ^ n ≤ ((n.factorial : ℝ) / d ^ n) * Real.exp (d * t) := by
    have he := Real.pow_div_factorial_le_exp (d * t) (mul_nonneg hd.le ht) n
    rw [mul_pow, div_le_iff₀ hfac] at he
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (pow_pos hd _)).mpr (by simpa [mul_comm] using he)
  have ha : ‖(-(t : ℂ)) ^ n * Complex.exp (-z * t)‖ =
      t ^ n * Real.exp (-z.re * t) := by
    simp [Complex.norm_exp, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht,
      Complex.mul_re]
  rw [ha]
  calc
    _ ≤ ((n.factorial : ℝ) / d ^ n) * Real.exp (d * t) * Real.exp (-z.re * t) :=
      mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le
    _ = ((n.factorial : ℝ) / d ^ n) * Real.exp ((d - z.re) * t) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := by
      gcongr
      linarith

private theorem continuous_integrand (n : ℕ) (s : ℂ) :
    Continuous fun t : ℝ => (-(t : ℂ)) ^ n * Complex.exp (-s * t) := by
  fun_prop

private theorem integrable_moment (μ : Measure ℝ) (hμ : ∀ᵐ t ∂μ, 0 ≤ t)
    (n : ℕ) {b : ℝ} (hb : Integrable (fun t : ℝ => Real.exp (-b * t)) μ)
    {s : ℂ} (hs : b < s.re) :
    Integrable (fun t : ℝ => (-(t : ℂ)) ^ n * Complex.exp (-s * t)) μ := by
  let d := s.re - b
  refine (hb.const_mul ((n.factorial : ℝ) / d ^ n)).mono'
    (continuous_integrand n s).aestronglyMeasurable ?_
  filter_upwards [hμ] with t ht
  exact norm_exp_moment n (sub_pos.mpr hs) (by change b + (s.re - b) ≤ s.re; linarith) ht

private theorem hasDerivAt_moment (μ : Measure ℝ) (hμ : ∀ᵐ t ∂μ, 0 ≤ t)
    (n : ℕ) {b : ℝ} (hb : Integrable (fun t : ℝ => Real.exp (-b * t)) μ)
    {s : ℂ} (hs : b < s.re) :
    HasDerivAt ((fun w : ℂ => ∫ t : ℝ, (-(t : ℂ)) ^ n * Complex.exp (-w * t) ∂μ)) ((∫ t : ℝ, (-(t : ℂ)) ^ (n + 1) * Complex.exp (-s * t) ∂μ)) s := by
  let d := (s.re - b) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  let F (z : ℂ) (t : ℝ) := (-(t : ℂ)) ^ n * Complex.exp (-z * t)
  let F' (z : ℂ) (t : ℝ) := (-(t : ℂ)) ^ (n + 1) * Complex.exp (-z * t)
  let B (t : ℝ) := ((n + 1).factorial / d ^ (n + 1)) * Real.exp (-b * t)
  have hN : Metric.ball s d ∈ 𝓝 s := Metric.ball_mem_nhds s hd
  have hI : Integrable (F s) μ := integrable_moment μ hμ n hb hs
  have hB : Integrable B μ := hb.const_mul _
  have hF : ∀ᶠ z : ℂ in 𝓝 s, AEStronglyMeasurable (F z) μ :=
    Eventually.of_forall fun z => (continuous_integrand n z).aestronglyMeasurable
  have hF' : AEStronglyMeasurable (F' s) μ :=
    (continuous_integrand (n + 1) s).aestronglyMeasurable
  have hDom : ∀ᵐ t : ℝ ∂μ, ∀ z ∈ Metric.ball s d, ‖F' z t‖ ≤ B t := by
    filter_upwards [hμ] with t ht z hz
    have hbz : b + d ≤ z.re := by
      have hdz : ‖s - z‖ < d := by simpa [Metric.mem_ball, dist_comm, dist_eq_norm] using hz
      have hRe := (Complex.re_le_norm (s - z)).trans hdz.le
      simp only [Complex.sub_re] at hRe
      dsimp [d] at hRe ⊢
      linarith
    exact norm_exp_moment (n + 1) hd hbz ht
  have hdF : ∀ᵐ t : ℝ ∂μ, ∀ z ∈ Metric.ball s d,
      HasDerivAt (fun y => F y t) (F' z t) z := by
    refine Eventually.of_forall fun t z _ => ?_
    have hh := ((hasDerivAt_id z).neg.mul_const (t : ℂ)).cexp.const_mul ((-(t : ℂ))^n)
    refine hh.congr_deriv ?_
    simp only [Pi.neg_apply, id_eq, neg_mul, one_mul, F', pow_succ]
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hN hF hI hF' hDom hB hdF).2

private theorem iteratedDeriv_moment (μ : Measure ℝ) (hμ : ∀ᵐ t ∂μ, 0 ≤ t)
    {b : ℝ} (hb : Integrable (fun t : ℝ => Real.exp (-b * t)) μ)
    (n : ℕ) {s : ℂ} (hs : b < s.re) :
    iteratedDeriv n ((fun w : ℂ => ∫ t : ℝ, (-(t : ℂ)) ^ 0 * Complex.exp (-w * t) ∂μ)) s = (∫ t : ℝ, (-(t : ℂ)) ^ n * Complex.exp (-s * t) ∂μ) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv n ((fun w : ℂ => ∫ t : ℝ, (-(t : ℂ)) ^ 0 * Complex.exp (-w * t) ∂μ)) =ᶠ[𝓝 s] (fun w : ℂ => ∫ t : ℝ, (-(t : ℂ)) ^ n * Complex.exp (-w * t) ∂μ) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
      exact ih hz
    rw [he.deriv_eq]
    exact (hasDerivAt_moment μ hμ n hb hs).deriv

/-- If the positive Taylor integrals are summable, monotone convergence
extends the actual Laplace integral to the indicated abscissa. -/
private theorem integrable_exp_of_positive_moments (μ : Measure ℝ)
    (hμ : ∀ᵐ t ∂μ, 0 ≤ t) {x d : ℝ} (hd : 0 ≤ d)
    (hI : ∀ n : ℕ, Integrable (fun t : ℝ =>
      Real.exp (-x * t) * ((d * t) ^ n / n.factorial)) μ)
    (hS : Summable fun n : ℕ => ∫ t : ℝ,
      Real.exp (-x * t) * ((d * t) ^ n / n.factorial) ∂μ) :
    Integrable (fun t : ℝ => Real.exp (-(x - d) * t)) μ := by
  let f (n : ℕ) (t : ℝ) := Real.exp (-x * t) * ((d * t) ^ n / n.factorial)
  have hnonneg (n : ℕ) : 0 ≤ᵐ[μ] f n := by
    filter_upwards [hμ] with t ht
    exact mul_nonneg (Real.exp_pos _).le
      (div_nonneg (pow_nonneg (mul_nonneg hd ht) _) (Nat.cast_nonneg _))
  have hpoint : (fun t : ℝ => ENNReal.ofReal (Real.exp (-(x - d) * t))) =ᵐ[μ]
      fun t => ∑' n, ENNReal.ofReal (f n t) := by
    filter_upwards [hμ] with t ht
    have hExp : HasSum (fun n : ℕ => (d * t) ^ n / (n.factorial : ℝ)) (Real.exp (d * t)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    have hf := hExp.mul_left (Real.exp (-x * t))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by
      exact mul_nonneg (Real.exp_pos _).le
        (div_nonneg (pow_nonneg (mul_nonneg hd ht) _) (Nat.cast_nonneg _))) hf.summable,
      hf.tsum_eq, ← Real.exp_add]
    congr 2
    ring
  apply (lintegral_ofReal_ne_top_iff_integrable
    (by fun_prop) (Eventually.of_forall fun _ => (Real.exp_pos _).le)).mp
  rw [lintegral_congr_ae hpoint, lintegral_tsum fun n => (hI n).1.aemeasurable.ennreal_ofReal]
  simp_rw [← ofReal_integral_eq_lintegral_ofReal (hI _) (hnonneg _)]
  exact hS.tsum_ofReal_ne_top

/-- Analytic continuation to the left of a real Taylor center gives
actual leftward integrability for a positive measure. -/
private theorem integrable_of_taylor_extension (μ : Measure ℝ)
    (hμ : ∀ᵐ t ∂μ, 0 ≤ t) {b x d : ℝ} (hb : Integrable (fun t : ℝ => Real.exp (-b * t)) μ)
    (hx : b < x) (hd : 0 ≤ d)
    {F : ℂ → ℂ} {P : FormalMultilinearSeries ℂ ℂ ℂ} {R : ℝ≥0∞}
    (hF : F =ᶠ[𝓝 (x : ℂ)] (fun w : ℂ => ∫ t : ℝ, (-(t : ℂ)) ^ 0 * Complex.exp (-w * t) ∂μ))
    (hP : HasFPowerSeriesOnBall F P (x : ℂ) R) (hdR : ENNReal.ofReal d < R) :
    Integrable (fun t : ℝ => Real.exp (-(x - d) * t)) μ := by
  let M (n : ℕ) (t : ℝ) := t ^ n * Real.exp (-x * t)
  have hM (n : ℕ) : Integrable (M n) μ := by
    refine (integrable_moment μ hμ n hb (s := (x : ℂ)) (by simpa using hx)).norm.congr ?_
    filter_upwards [hμ] with t ht
    simp [M, Complex.norm_exp, Complex.mul_re, Real.norm_of_nonneg ht]
  have hMpos (n : ℕ) : 0 ≤ ∫ t : ℝ, M n t ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hμ] with t ht
    exact mul_nonneg (pow_nonneg ht _) (Real.exp_pos _).le
  have hMn (n : ℕ) : ‖(∫ t : ℝ, (-(t : ℂ)) ^ n * Complex.exp (-(x : ℂ) * t) ∂μ)‖ = ∫ t : ℝ, M n t ∂μ := by
    have he : (∫ t : ℝ, (-(t : ℂ)) ^ n * Complex.exp (-(x : ℂ) * t) ∂μ) = (-1 : ℂ)^n * (∫ t : ℝ, M n t ∂μ : ℝ) := by
      rw [← integral_complex_ofReal, ← integral_const_mul]
      apply integral_congr_ae
      refine Eventually.of_forall fun t => ?_
      change (-(t : ℂ)) ^ n * Complex.exp (-(x : ℂ) * t) = (-1 : ℂ) ^ n * (M n t : ℂ)
      rw [show -(t : ℂ) = (-1 : ℂ) * t by ring, mul_pow]
      simp only [M, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp,
        Complex.ofReal_neg, mul_assoc]
    rw [he, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_real,
      Real.norm_of_nonneg (hMpos n)]
  obtain ⟨r, hcoeff⟩ := hP.analyticAt.hasFPowerSeriesAt
  have hTaylor := hcoeff.exchange_radius hP
  have hMem : (-(d : ℂ)) ∈ Metric.eball (0 : ℂ) R := by
    rw [Metric.mem_eball, edist_zero_right, enorm_neg]
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hd]
    exact hdR
  have hTaylorSum := (hTaylor.hasSum hMem).summable.norm
  apply integrable_exp_of_positive_moments μ hμ hd
  · intro n
    refine ((hM n).const_mul (d ^ n / n.factorial)).congr ?_
    refine Eventually.of_forall fun t => ?_
    dsimp [M]
    rw [mul_pow]
    ring
  · refine hTaylorSum.congr fun n => ?_
    simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff,
      FormalMultilinearSeries.coeff_ofScalars, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, norm_mul, norm_pow, norm_neg, norm_div, Complex.norm_natCast,
      norm_real, Real.norm_of_nonneg hd]
    rw [hF.iteratedDeriv_eq n, iteratedDeriv_moment μ hμ hb n (s := (x : ℂ)) (by simpa using hx),
      hMn]
    calc
      _ = (d ^ n / n.factorial) * (∫ t : ℝ, M n t ∂μ) := by ring
      _ = _ := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        refine Eventually.of_forall fun t => ?_
        simp only [M, mul_pow]
        ring

/-- Landau's real-boundary principle for a positive Laplace transform. A
continuation at the real boundary forces the integral to converge to its left. -/
private theorem exists_integrable_lt_of_analytic_boundary (μ : Measure ℝ)
    (hμ : ∀ᵐ t ∂μ, 0 ≤ t) {α : ℝ}
    (hAbove : ∀ b : ℝ, α < b → Integrable (fun t : ℝ => Real.exp (-b * t)) μ)
    {F : ℂ → ℂ} (hF : AnalyticAt ℂ F (α : ℂ))
    (hEq : ∀ᶠ z : ℂ in 𝓝 (α : ℂ), α < z.re → F z = (∫ t : ℝ, (-(t : ℂ)) ^ 0 * Complex.exp (-z * t) ∂μ)) :
    ∃ y : ℝ, y < α ∧ Integrable (fun t : ℝ => Real.exp (-y * t)) μ := by
  obtain ⟨P, R, hP⟩ := hF
  obtain ⟨ρ, hρ, hρR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hP.r_pos
  have hρ' : 0 < (ρ : ℝ) := by exact_mod_cast hρ
  have hρR' : ENNReal.ofReal (ρ : ℝ) < R := by simpa using hρR
  obtain ⟨ε, hε, hεEq⟩ := Metric.mem_nhds_iff.mp (show
    {z : ℂ | α < z.re → F z = (∫ t : ℝ, (-(t : ℂ)) ^ 0 * Complex.exp (-z * t) ∂μ)} ∈ 𝓝 (α : ℂ) from hEq)
  let c := min ε (ρ : ℝ) / 4
  have hc : 0 < c := div_pos (lt_min hε hρ') (by norm_num)
  have hcε : c < ε := by
    have h := min_le_left ε (ρ : ℝ)
    dsimp [c]
    linarith
  have hcρ : 2 * c + c < (ρ : ℝ) := by
    have h := min_le_right ε (ρ : ℝ)
    dsimp [c]
    linarith
  let x := α + c
  let b := α + c / 2
  have hb : α < b := by dsimp [b]; linarith
  have hbx : b < x := by dsimp [b, x]; linarith
  have hxBall : (x : ℂ) ∈ Metric.ball (α : ℂ) ε := by
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, norm_real,
      show x - α = c by dsimp [x]; ring, Real.norm_of_nonneg hc.le]
    exact hcε
  have hEventually : F =ᶠ[𝓝 (x : ℂ)] (fun w : ℂ => ∫ t : ℝ, (-(t : ℂ)) ^ 0 * Complex.exp (-w * t) ∂μ) := by
    have hB : ∀ᶠ z in 𝓝 (x : ℂ), z ∈ Metric.ball (α : ℂ) ε :=
      Metric.isOpen_ball.mem_nhds hxBall
    have hR : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), α < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by change α < (x : ℂ).re; rw [ofReal_re]; dsimp [x]; linarith)
    filter_upwards [hB, hR] with z hz hz'
    exact hεEq hz hz'
  have hcnorm : ((‖(c : ℂ)‖₊ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal c := by
    rw [← enorm_eq_nnnorm, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hc.le]
  have hcR : ((‖(c : ℂ)‖₊ : ℝ≥0) : ℝ≥0∞) < R := by
    rw [hcnorm]
    exact ((ENNReal.ofReal_lt_ofReal_iff hρ').mpr (show c < (ρ : ℝ) by linarith)).trans hρR' 
  have hP' := hP.changeOrigin hcR
  have hLeft : ENNReal.ofReal (2 * c) < R - (‖(c : ℂ)‖₊ : ℝ≥0∞) := by
    rw [hcnorm]
    apply ((ENNReal.addLECancellable_iff_ne.mpr ENNReal.ofReal_ne_top).lt_tsub_iff_right).2
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ 2 * c) hc.le]
    exact ((ENNReal.ofReal_lt_ofReal_iff hρ').mpr hcρ).trans hρR'
  rw [← Complex.ofReal_add] at hP'
  refine ⟨x - 2 * c, by dsimp [x]; linarith, ?_⟩
  exact integrable_of_taylor_extension μ hμ (hAbove b hb) hbx (by positivity)
    hEventually hP' hLeft

private theorem moment_zero_ofReal (μ : Measure ℝ) (x : ℝ) :
    (∫ t : ℝ, (-(t : ℂ)) ^ 0 * Complex.exp (-(x : ℂ) * t) ∂μ) = (∫ t : ℝ, Real.exp (-x * t) ∂μ : ℝ) := by
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    simp [← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_neg]

/-- Exponentiating the positive transform still cannot hide its real
abscissa: positivity excludes a zero there, and the local logarithm
would otherwise give a forbidden analytic continuation. -/
private theorem exp_has_no_analytic_boundary (μ : Measure ℝ) (hμ : ∀ᵐ t ∂μ, 0 ≤ t)
    {α : ℝ} (hα : 0 < α)
    (hAbove : ∀ b : ℝ, α < b → Integrable (fun t : ℝ => Real.exp (-b * t)) μ)
    (hBelow : ∀ b : ℝ, b < α → ¬ Integrable (fun t : ℝ => Real.exp (-b * t)) μ)
    {F : ℂ → ℂ} (hF : AnalyticAt ℂ F (α : ℂ))
    (hEq : ∀ᶠ z : ℂ in 𝓝 (α : ℂ), α < z.re →
      F z = Complex.exp (z * (z + 1) * (∫ t : ℝ, (-(t : ℂ)) ^ 0 * Complex.exp (-z * t) ∂μ))) :
    False := by
  let J (z : ℂ) := z * (z + 1)
  let M := (fun w : ℂ => ∫ t : ℝ, (-(t : ℂ)) ^ 0 * Complex.exp (-w * t) ∂μ)
  let D : Set ℂ := {z : ℂ | α < z.re}
  have hOpenD : IsOpen D := isOpen_lt continuous_const Complex.continuous_re
  have hM : AnalyticOnNhd ℂ M D := by
    apply DifferentiableOn.analyticOnNhd _ hOpenD
    intro z hz
    obtain ⟨b, hb, hbz⟩ := exists_between (show α < z.re from hz)
    exact (hasDerivAt_moment μ hμ 0 (hAbove b hb) hbz).differentiableAt.differentiableWithinAt
  have hval (x : ℝ) : J x * M x =
      ((x * (x + 1) * ∫ t : ℝ, Real.exp (-x * t) ∂μ : ℝ) : ℂ) := by
    change (x : ℂ) * ((x : ℂ) + 1) * (∫ t : ℝ, (-(t : ℂ)) ^ 0 * Complex.exp (-(x : ℂ) * t) ∂μ) = _
    rw [moment_zero_ofReal]
    push_cast
    rfl
  have hαRe : 1 ≤ (F (α : ℂ)).re := by
    have hT : Tendsto (fun x : ℝ => (F (x : ℂ)).re) (𝓝[>] α) (𝓝 (F (α : ℂ)).re) := by
      exact (Complex.continuous_re.continuousAt.comp (hF.continuousAt.comp
        Complex.continuous_ofReal.continuousAt)).tendsto.mono_left nhdsWithin_le_nhds
    apply ge_of_tendsto hT
    have hmap : Tendsto ((↑) : ℝ → ℂ) (𝓝[>] α) (𝓝 (α : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [hmap.eventually hEq, self_mem_nhdsWithin] with x hx hAl
    have hx' : α < x := hAl
    have he : F (x : ℂ) = Complex.exp (J (x : ℂ) * M (x : ℂ)) := hx (by simpa using hx')
    rw [he, hval, ← Complex.ofReal_exp, Complex.ofReal_re]
    apply Real.one_le_exp_iff.mpr
    exact mul_nonneg (mul_nonneg (hα.trans hx').le (by linarith))
      (integral_nonneg fun _ => (Real.exp_pos _).le)
  have hslit : F (α : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (zero_lt_one.trans_le hαRe))
  have hJ (z : ℂ) (hz : 0 < z.re) : J z ≠ 0 := by
    apply mul_ne_zero
    · rintro rfl
      simp at hz
    · intro he
      have h := congrArg Complex.re he
      simp at h
      linarith
  let G (z : ℂ) := Complex.log (F z) / J z
  have hGa : AnalyticAt ℂ G (α : ℂ) := by
    exact (hF.clog hslit).div (analyticAt_id.mul (analyticAt_id.add analyticAt_const))
      (hJ _ (by simpa using hα))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (show {z : ℂ | AnalyticAt ℂ G z ∧ (α < z.re → F z = Complex.exp (J z * M z))}
      ∈ 𝓝 (α : ℂ) from hGa.eventually_analyticAt.and hEq)
  let U : Set ℂ := Metric.ball (α : ℂ) ε ∩ D
  have hU : IsOpen U := Metric.isOpen_ball.inter hOpenD
  have hUconn : IsPreconnected U := ((convex_ball (α : ℂ) ε).inter
    (convex_halfSpace_gt Complex.reLm.isLinear α)).isPreconnected
  have hGU : AnalyticOnNhd ℂ G U := fun z hz => (hball hz.1).1
  have hMU : AnalyticOnNhd ℂ M U := hM.mono inter_subset_right
  let x : ℝ := α + ε / 2
  have hx : (x : ℂ) ∈ U := by
    constructor
    · rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, norm_real]
      have he : x - α = ε / 2 := by dsimp [x]; ring
      rw [he, Real.norm_of_nonneg (by positivity)]
      linarith
    · change α < (x : ℂ).re
      rw [ofReal_re]
      dsimp [x]
      linarith
  have hc : ContinuousAt (fun z => (J z * M z).im) (x : ℂ) :=
    Complex.continuous_im.continuousAt.comp
      ((show ContinuousAt J (x : ℂ) by unfold J; fun_prop).mul (hMU (x : ℂ) hx).continuousAt)
  have hX : (J (x : ℂ) * M (x : ℂ)).im = 0 := by rw [hval, ofReal_im]
  have hAt : (J (x : ℂ) * M (x : ℂ)).im ∈ Ioo (-Real.pi) Real.pi := by
    rw [hX]
    exact ⟨neg_neg_of_pos Real.pi_pos, Real.pi_pos⟩
  have hcN : ∀ᶠ z in 𝓝 (x : ℂ), (J z * M z).im ∈ Ioo (-Real.pi) Real.pi :=
    hc (isOpen_Ioo.mem_nhds hAt)
  have hre : G =ᶠ[𝓝 (x : ℂ)] M := by
    have hN : ∀ᶠ z in 𝓝 (x : ℂ), z ∈ U := hU.mem_nhds hx
    filter_upwards [hN, hcN] with z hz hzIm
    have hzr : α < z.re := hz.2
    change Complex.log (F z) / J z = M z
    rw [(hball hz.1).2 hzr, Complex.log_exp hzIm.1 hzIm.2.le,
      mul_div_cancel_left₀ _ (hJ z (hα.trans hzr))]
  have hOn := hGU.eqOn_of_preconnected_of_eventuallyEq hMU hUconn hx hre
  have hGerm : ∀ᶠ z : ℂ in 𝓝 (α : ℂ), α < z.re → G z = M z := by
    have hN : ∀ᶠ z in 𝓝 (α : ℂ), z ∈ Metric.ball (α : ℂ) ε :=
      Metric.ball_mem_nhds _ hε
    exact hN.mono fun z hz hr => hOn ⟨hz, hr⟩
  obtain ⟨y, hy, hI⟩ := exists_integrable_lt_of_analytic_boundary μ hμ hAbove hGa hGerm
  exact hBelow y hy hI

/-- A holomorphic exponential germ with a positive Laplace exponent is
zero-free throughout the half-plane to which the exponential extends. -/
private theorem zeroFree_of_positive_laplace_germ (μ : Measure ℝ) (hμ : ∀ᵐ t ∂μ, 0 ≤ t)
    {r q : ℝ} (hr : 0 < r)
    (hInit : ∃ b : ℝ, Integrable (fun t : ℝ => Real.exp (-b * t)) μ)
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F {z : ℂ | r < z.re})
    (hGerm : ∀ z : ℂ, q < z.re → F z = Complex.exp (z * (z + 1) * (∫ t : ℝ, (-(t : ℂ)) ^ 0 * Complex.exp (-z * t) ∂μ))) :
    ∀ z : ℂ, r < z.re → F z ≠ 0 := by
  let S : Set ℝ := {b | r < b ∧ Integrable (fun t : ℝ => Real.exp (-b * t)) μ}
  have hMono {a b : ℝ} (hab : a ≤ b) (ha : Integrable (fun t : ℝ => Real.exp (-a * t)) μ) :
      Integrable (fun t : ℝ => Real.exp (-b * t)) μ := by
    refine ha.mono' (by fun_prop) ?_
    filter_upwards [hμ] with t ht
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hab) ht)
  have hS : S.Nonempty := by
    obtain ⟨b, hb⟩ := hInit
    refine ⟨max b r + 1, ?_, hMono (by linarith [le_max_left b r]) hb⟩
    linarith [le_max_right b r]
  have hBdd : BddBelow S := ⟨r, fun _ hx => hx.1.le⟩
  let α := sInf S
  have hrα : r ≤ α := le_csInf hS fun _ hb => hb.1.le
  have hAbove (b : ℝ) (hb : α < b) : Integrable (fun t : ℝ => Real.exp (-b * t)) μ := by
    obtain ⟨a, ha, ha'⟩ := exists_lt_of_csInf_lt hS hb
    exact hMono ha'.le ha.2
  let M := (fun w : ℂ => ∫ t : ℝ, (-(t : ℂ)) ^ 0 * Complex.exp (-w * t) ∂μ)
  let U : Set ℂ := {z | α < z.re}
  let V (z : ℂ) := Complex.exp (z * (z + 1) * M z)
  have hOpenU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hMU : AnalyticOnNhd ℂ M U := by
    apply DifferentiableOn.analyticOnNhd _ hOpenU
    intro z hz
    obtain ⟨b, hb, hbz⟩ := exists_between (show α < z.re from hz)
    exact (hasDerivAt_moment μ hμ 0 (hAbove b hb) hbz).differentiableAt.differentiableWithinAt
  have hVU : AnalyticOnNhd ℂ V U :=
    ((analyticOnNhd_id.mul (analyticOnNhd_id.add analyticOnNhd_const)).mul hMU).cexp
  have hFU : AnalyticOnNhd ℂ F U := hF.mono (fun _ hz => hrα.trans_lt hz)
  let z₀ : ℂ := ((max q α + 1 : ℝ) : ℂ)
  have hz₀ : z₀ ∈ U := by
    change α < (((max q α + 1 : ℝ) : ℂ)).re
    rw [ofReal_re]
    linarith [le_max_right q α]
  have hq₀ : q < z₀.re := by
    change q < max q α + 1
    linarith [le_max_left q α]
  have hN : ∀ᶠ z in 𝓝 z₀, q < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hq₀
  have hEq := hFU.eqOn_of_preconnected_of_eventuallyEq hVU
    (convex_halfSpace_gt Complex.reLm.isLinear α).isPreconnected hz₀
    (hN.mono hGerm)
  have hαr : α ≤ r := by
    by_contra! hlt
    have hBelow (b : ℝ) (hb : b < α) : ¬ Integrable (fun t : ℝ => Real.exp (-b * t)) μ := by
      intro hi
      obtain ⟨a, ha, ha'⟩ := exists_between (max_lt_iff.mpr ⟨hlt, hb⟩)
      have ha₀ : r < a := (le_max_left r b).trans_lt ha
      have ha₁ : b ≤ a := (le_max_right r b).trans ha.le
      exact (not_le_of_gt ha') (csInf_le hBdd ⟨ha₀, hMono ha₁ hi⟩)
    exact exp_has_no_analytic_boundary μ hμ (hr.trans hlt) hAbove hBelow
      (hF (α : ℂ) (by simpa using hlt))
      (Eventually.of_forall fun z hz => hEq (show z ∈ U from hz))
  intro z hz
  rw [hEq (show z ∈ U from hαr.trans_lt hz)]
  exact Complex.exp_ne_zero _



private theorem positive_measure_of_cutoff (A : ℝ → ℝ) (hA : Measurable A)
    (hNonneg : ∀ t > 1, 0 ≤ A t) (hZero : ∀ t < 1, A t = 0) :
    ∃ μ : Measure ℝ, (∀ᵐ t ∂μ, 0 ≤ t) ∧
      (∀ v : ℝ, IntegrableOn (fun t : ℝ => A t * t ^ (-v - 1)) (Ioi 1) →
        Integrable (fun t : ℝ => Real.exp (-v * t)) μ) ∧
      ∀ z : ℂ, (∫ t : ℝ, (-(t : ℂ)) ^ 0 * Complex.exp (-z * t) ∂μ) = mellin (fun t => (A t : ℂ)) (-z) := by
  let ν := volume.restrict (Ioi (1 : ℝ))
  let w (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (A t / t)
  let ω := ν.withDensity w
  let μ := ω.map Real.log
  have hwM : Measurable w := (hA.div measurable_id).ennreal_ofReal
  have hwFin : ∀ᵐ x ∂ν, w x < ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hν : ∀ᵐ t : ℝ ∂ν, 1 < t := ae_restrict_mem measurableSet_Ioi
  have hω : ∀ᵐ t : ℝ ∂ω, 1 < t := (withDensity_absolutelyContinuous ν w).ae_le hν
  have hμ : ∀ᵐ t ∂μ, 0 ≤ t := by
    apply (ae_map_iff Real.measurable_log.aemeasurable measurableSet_Ici).2
    exact hω.mono fun t ht => Real.log_nonneg ht.le
  have hwEq {t : ℝ} (ht : 1 < t) : (w t).toReal = A t / t :=
    ENNReal.toReal_ofReal (div_nonneg (hNonneg t ht) (zero_lt_one.trans ht).le)
  refine ⟨μ, hμ, ?_, ?_⟩
  · intro v hv
    refine (integrable_map_measure (by fun_prop) Real.measurable_log.aemeasurable).2 ?_
    apply (integrable_withDensity_iff_integrable_smul' hwM hwFin).2
    refine hv.congr ?_
    filter_upwards [hν] with t ht
    have ht₀ := zero_lt_one.trans ht
    have he : Real.exp (-v * Real.log t) = t ^ (-v) := by
      rw [Real.rpow_def_of_pos ht₀, mul_comm]
    simp only [Function.comp_apply, smul_eq_mul, hwEq ht, he]
    rw [Real.rpow_sub ht₀, Real.rpow_one]
    ring
  · intro z
    simp only [pow_zero, one_mul]
    rw [integral_map Real.measurable_log.aemeasurable (by fun_prop),
      integral_withDensity_eq_integral_toReal_smul hwM hwFin]
    calc
      _ = ∫ t in Ioi (1 : ℝ), (t : ℂ)^(-z - 1) * (A t : ℂ) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        change 1 < t at ht
        have ht₀ := zero_lt_one.trans ht
        have ht₁ : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₀.ne'
        have he : Complex.exp (-z * (Real.log t : ℂ)) = (t : ℂ)^(-z) := by
          rw [Complex.cpow_def_of_ne_zero ht₁, ofReal_log ht₀.le, mul_comm]
        rw [hwEq ht, Complex.real_smul, he, Complex.ofReal_div,
          Complex.cpow_sub _ _ ht₁, Complex.cpow_one]
        ring
      _ = _ := by
        unfold mellin
        simp only [smul_eq_mul]
        rw [← integral_Ici_eq_integral_Ioi]
        symm
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        · intro t ht
          change 1 ≤ t at ht
          exact zero_lt_one.trans_le ht
        · exact fun t ht => by rw [hZero t (lt_of_not_ge ht.2), ofReal_zero, mul_zero]

private theorem cutoff_mellin_integrable (S : ℝ → ℝ) (hCont : ContinuousOn S (Ioi 0))
    (hZero : ∀ t < 1, S t = 0) (hTop : S =O[atTop] fun t : ℝ => t ^ (1 : ℝ))
    {z : ℂ} (hz : 1 < z.re) : MellinConvergent (fun t => (S t : ℂ)) (-z) := by
  have hSB (d : ℝ) : (fun t => (S t : ℂ)) =O[𝓝[>] (0 : ℝ)] fun t : ℝ => t ^ (-d) := by
    apply IsBigO.of_bound 1
    have hN : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 :=
      nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (show (0 : ℝ) ∈ Iio (1 : ℝ) by norm_num))
    filter_upwards [hN] with t ht
    rw [hZero t ht, ofReal_zero, norm_zero, one_mul]
    exact norm_nonneg _
  have hST : (fun t => (S t : ℂ)) =O[atTop] fun t : ℝ => t ^ (-(-1 : ℝ)) := by
    rw [← isBigO_norm_left]
    simpa only [norm_real, neg_neg] using hTop.norm_left
  apply mellinConvergent_of_isBigO_rpow
    ((Complex.continuous_ofReal.comp_continuousOn hCont).locallyIntegrableOn measurableSet_Ioi)
    hST (by simpa only [neg_re, neg_lt_neg_iff] using hz) (hSB ((-z).re - 1))
  linarith

private theorem zeroFree_of_weighted_negative_part (S : ℝ → ℝ) (hMeas : Measurable S)
    (hCont : ContinuousOn S (Ioi 0)) (hZero : ∀ t < 1, S t = 0)
    {b : ℝ} (hb : 0 < b)
    (hTop : S =O[atTop] (fun t : ℝ => t))
    (hNeg : IntegrableOn (fun t : ℝ => max 0 (-S t) * t ^ (-b - 1)) (Ioi 1))
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F {z : ℂ | b < z.re})
    (hGerm : ∀ z : ℂ, 1 < z.re → F z = Complex.exp (z * (z + 1) *
      mellin (fun t => (S t : ℂ)) (-z))) : ∀ z : ℂ, b < z.re → F z ≠ 0 := by
  let P (t : ℝ) := max 0 (S t)
  let N (t : ℝ) := max 0 (-S t)
  have hPc : ContinuousOn P (Ioi 0) := continuousOn_const.sup hCont
  have hNc : ContinuousOn N (Ioi 0) := continuousOn_const.sup hCont.neg
  have hPm : Measurable P := measurable_const.sup hMeas
  have hNm : Measurable N := measurable_const.sup hMeas.neg
  have hP₀ (t : ℝ) (ht : t < 1) : P t = 0 := by simp [P, hZero t ht]
  have hN₀ (t : ℝ) (ht : t < 1) : N t = 0 := by simp [N, hZero t ht]
  have hPt : P =O[atTop] (fun t : ℝ => t ^ (1 : ℝ)) := by
    have hPS : P =O[atTop] S := isBigO_of_le atTop fun t => by
      have hP₀ : 0 ≤ P t := le_max_left _ _
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hP₀]
      exact max_le (abs_nonneg _) (le_abs_self _)
    exact hPS.trans (by simpa only [Real.rpow_one] using hTop)
  obtain ⟨μp, hμp, hPi, hPg⟩ := positive_measure_of_cutoff P hPm
    (fun _ _ => le_max_left _ _) hP₀
  obtain ⟨μn, hμn, hNi, hNg⟩ := positive_measure_of_cutoff N hNm
    (fun _ _ => le_max_left _ _) hN₀
  have hInit : ∃ v : ℝ, Integrable (fun t : ℝ => Real.exp (-v * t)) μp := by
    refine ⟨2, hPi 2 ?_⟩
    have hPB : P =O[𝓝[>] (0 : ℝ)] fun t : ℝ => t ^ (3 : ℝ) := by
      apply IsBigO.of_bound 1
      have hN : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 :=
        nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (show (0 : ℝ) ∈ Iio (1 : ℝ) by norm_num))
      filter_upwards [hN] with t ht
      rw [hP₀ t ht, norm_zero, one_mul]
      exact norm_nonneg _
    have hi : IntegrableOn (fun t : ℝ => t ^ (-(2 : ℝ) - 1) * P t) (Ioi 0) :=
      mellin_convergent_of_isBigO_scalar (hPc.locallyIntegrableOn measurableSet_Ioi)
        (a := -1) (b := -3) (by simpa only [neg_neg] using hPt) (by norm_num)
        (by simpa only [neg_neg] using hPB) (by norm_num)
    simpa only [mul_comm] using hi.mono_set (Ioi_subset_Ioi zero_le_one)
  have hNa : AnalyticOnNhd ℂ ((fun w : ℂ => ∫ t : ℝ, (-(t : ℂ)) ^ 0 * Complex.exp (-w * t) ∂μn)) {z : ℂ | b < z.re} := by
    apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
    intro z hz
    exact (hasDerivAt_moment μn hμn 0 (hNi b hNeg) hz).differentiableAt.differentiableWithinAt
  let G (z : ℂ) := F z * Complex.exp (z * (z + 1) * (∫ t : ℝ, (-(t : ℂ)) ^ 0 * Complex.exp (-z * t) ∂μn))
  have hGa : AnalyticOnNhd ℂ G {z : ℂ | b < z.re} :=
    hF.mul (((analyticOnNhd_id.mul (analyticOnNhd_id.add analyticOnNhd_const)).mul hNa).cexp)
  have hGg (z : ℂ) (hz : 1 < z.re) : G z = Complex.exp (z * (z + 1) * (∫ t : ℝ, (-(t : ℂ)) ^ 0 * Complex.exp (-z * t) ∂μp)) := by
    have hSconv := cutoff_mellin_integrable S hCont hZero
      (by simpa only [Real.rpow_one] using hTop) hz
    have hNconv : MellinConvergent (fun t => (N t : ℂ)) (-z) := by
      unfold MellinConvergent IntegrableOn at hSconv ⊢
      apply hSconv.mono (by fun_prop)
      refine Eventually.of_forall fun t => ?_
      simp only [norm_smul, norm_real, Real.norm_eq_abs]
      have hNn : 0 ≤ N t := le_max_left _ _
      rw [abs_of_nonneg hNn]
      exact mul_le_mul_of_nonneg_left (max_le (abs_nonneg _) (neg_le_abs _)) (norm_nonneg _)
    have hPN (t : ℝ) : (S t : ℂ) + (N t : ℂ) = (P t : ℂ) := by
      rw [← Complex.ofReal_add]
      congr 1
      dsimp [P, N]
      by_cases ht : 0 ≤ S t
      · rw [max_eq_right ht, max_eq_left (neg_nonpos.mpr ht), add_zero]
      · rw [max_eq_left (le_of_not_ge ht), max_eq_right (by linarith), add_neg_cancel]
    have hMellin : mellin (fun t => (P t : ℂ)) (-z) =
        mellin (fun t => (S t : ℂ)) (-z) + mellin (fun t => (N t : ℂ)) (-z) := by
      simpa only [hPN] using (hasMellin_add hSconv hNconv).2
    unfold G
    rw [hGerm z hz, hNg z, hPg z, hMellin, ← Complex.exp_add]
    congr 1
    ring
  intro z hz h0
  exact (zeroFree_of_positive_laplace_germ μp hμp hb hInit hGa hGg z hz) (by simp [G, h0])


private theorem integrable_of_dyadic_bound {f : ℝ → ℝ} (hf : Continuous f)
    (hf₀ : ∀ x ≥ 1, 0 ≤ f x) {a b C : ℝ} (hab : a < b) (hb : 0 < b)
    (hDyadic : ∀ T ≥ 1, (∫ t in T..(2 * T), f t) ≤ C * T ^ (a + 1)) :
    IntegrableOn (fun t : ℝ => f t * t ^ (-b - 1)) (Ioi 1) := by
  let T (k : ℕ) := (2 : ℝ) ^ k
  let I (k : ℕ) := Ico (T k) (T (k + 1))
  let w (t : ℝ) := f t * t ^ (-b - 1)
  have hT (k : ℕ) : 1 ≤ T k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hT₀ (k : ℕ) : 0 < T k := zero_lt_one.trans_le (hT k)
  have hTd (k : ℕ) : T (k + 1) = 2 * T k := by simp [T, pow_succ, mul_comm]
  have hCover : (⋃ k, I k) = Ici (1 : ℝ) := by
    ext t
    simp only [mem_iUnion, Set.mem_Ici]
    constructor
    · rintro ⟨k, hk⟩
      exact (hT k).trans hk.1
    · intro ht
      exact exists_nat_pow_near ht (by norm_num : (1 : ℝ) < 2)
  have hWi (k : ℕ) : IntegrableOn w (I k) := by
    have hCw : ContinuousOn w (Icc (T k) (T (k + 1))) := by
      refine hf.continuousOn.mul (continuousOn_of_forall_continuousAt fun t ht => ?_)
      exact Real.continuousAt_rpow_const _ _ (.inl ((hT₀ k).trans_le ht.1).ne')
    exact hCw.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hBound (k : ℕ) : (∫ t in I k, ‖w t‖) ≤ C * ((2 : ℝ) ^ (a - b)) ^ k := by
    have hfw (t : ℝ) (ht : t ∈ I k) : 0 ≤ w t :=
      mul_nonneg (hf₀ t ((hT k).trans ht.1)) (Real.rpow_nonneg ((hT₀ k).le.trans ht.1) _)
    have hi : IntegrableOn f (I k) := hf.continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
    calc
      _ = ∫ t in I k, w t :=
        setIntegral_congr_fun measurableSet_Ico fun t ht => Real.norm_of_nonneg (hfw t ht)
      _ ≤ ∫ t in I k, f t * (T k) ^ (-b - 1) := by
        refine setIntegral_mono_on (hWi k) (hi.mul_const _) measurableSet_Ico fun t ht => ?_
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (hT₀ k) ht.1 (by linarith)) (hf₀ t ((hT k).trans ht.1))
      _ = (∫ t in T k..(2 * T k), f t) * (T k) ^ (-b - 1) := by
        rw [MeasureTheory.integral_mul_const, intervalIntegral.integral_of_le (by linarith [hT k])]
        change (∫ t in Ico (T k) (T (k + 1)), f t) * _ = _
        rw [hTd, integral_Ico_eq_integral_Ioc]
      _ ≤ (C * (T k) ^ (a + 1)) * (T k) ^ (-b - 1) :=
        mul_le_mul_of_nonneg_right (hDyadic (T k) (hT k)) (Real.rpow_nonneg (hT₀ k).le _)
      _ = _ := by
        rw [mul_assoc, ← Real.rpow_add (hT₀ k), show a + 1 + (-b - 1) = a - b by ring]
        congr 1
        simp only [T, ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
        rw [mul_comm]
  have hr₀ : 0 ≤ (2 : ℝ) ^ (a - b) := Real.rpow_nonneg (by norm_num) _
  have hr₁ : (2 : ℝ) ^ (a - b) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hab)
  have hs : Summable fun k => ∫ t in I k, ‖w t‖ :=
    ((summable_geometric_of_lt_one hr₀ hr₁).mul_left C).of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _) hBound
  have hW := integrableOn_iUnion_of_summable_integral_norm hWi hs
  rw [hCover] at hW
  exact hW.mono_set Ioi_subset_Ici_self


end

private theorem poleClearedAgreement (K : Type) [Field K] [NumberField K]
    {W Z : ℂ → ℂ} (hW : Differentiable ℂ W)
    (hAg : ∀ z : ℂ, 1 < z.re → W z = (z - 1) * dedekindZeta K z)
    (hZ : ERH.IsDedekindZeta K Z) {s : ℂ} (hs : 3 / 4 < s.re)
    (hs1 : s ≠ 1) (him : 0 ≤ s.im) : W s = (s - 1) * Z s := by
  have hWA : AnalyticOnNhd ℂ W ({z : ℂ | (3 / 4 : ℝ) < z.re} ∩ {1}ᶜ) :=
    (hW.differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ _)
  have hZA : AnalyticOnNhd ℂ Z ({z : ℂ | (3 / 4 : ℝ) < z.re} ∩ {1}ᶜ) :=
    (hZ.1.analyticOnNhd isOpen_compl_singleton).mono inter_subset_right
  exact eqOn_upperBand_of_right (by norm_num : (3 / 4 : ℝ) < 1) hWA
    ((analyticOnNhd_id.sub analyticOnNhd_const).mul hZA)
    (fun z hz => by
      change W z = (z - 1) * Z z
      rw [hAg z hz, hZ.2 z hz]) hs hs1 him

theorem main : H1 → H2 → H3 → OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R1_H2_R1.H2 := by
  intro hKnown hCount hEuler K _ _ Z hZ s hs htop him
  have hs1 : s.re < 1 := htop.trans_lt (by norm_num)
  have hsne : s ≠ 1 := by rintro rfl; simp at hs1
  by_cases hK : ∀ x : K, ∃ y : K, ∀ φ : K →+* ℂ, φ y = star (φ x)
  · obtain ⟨W, hW, hWg, hWne⟩ := hKnown K hK
    intro hZero
    exact hWne s hs ((poleClearedAgreement K hW hWg hZ hs hsne him).trans
      (by rw [hZero, mul_zero]))
  let a : ℕ → ℝ := fun n =>
    (Nat.card {p : Ideal (𝓞 K) // p.IsPrime ∧ p ≠ ⊥ ∧ p.absNorm.Prime ∧ p.absNorm = n} : ℝ) -
      (if n.Prime then 1 else 0)
  let S (t : ℝ) := ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, a n * max 0 (1 - (n : ℝ) / t)
  obtain ⟨hS, hSz, hSlinear, W, E, hW, hE, hGerm⟩ := hEuler K hK
  change Continuous S at hS
  change (∀ t < 1, S t = 0) at hSz
  change S =O[atTop] (fun t : ℝ => t) at hSlinear
  let b := (3 / 4 + s.re) / 2
  have hb : 3 / 4 < b := by dsimp [b]; linarith
  have hbs : b < s.re := by dsimp [b]; linarith
  have hb1 : b < 1 := hbs.trans hs1
  obtain ⟨a₀, ha₀, hab⟩ := exists_between hb
  obtain ⟨C, hC⟩ := hCount K hK a₀ ha₀ (hab.trans hb1)
  have hb₀ : 0 < b := (show (0 : ℝ) < 3 / 4 by norm_num).trans hb
  have hSneg : IntegrableOn (fun t : ℝ => max 0 (-S t) * t ^ (-b - 1)) (Ioi 1) :=
    integrable_of_dyadic_bound (continuous_const.sup hS.neg) (fun _ _ => le_max_left _ _)
      hab hb₀ hC
  have hRatConj (x : ℚ) : ∃ y : ℚ, ∀ φ : ℚ →+* ℂ, φ y = star (φ x) := by
    refine ⟨x, fun φ => ?_⟩
    rw [show φ x = (x : ℂ) from map_ratCast φ x]
    simp
  obtain ⟨R, hR, hRg, hRne⟩ := hKnown ℚ hRatConj
  let F (z : ℂ) := (W z / R z) * Complex.exp (-E z)
  let U : Set ℂ := {z : ℂ | b < z.re}
  have hEA : AnalyticOnNhd ℂ E U :=
    (hE.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)).mono
      fun _ hz => ((show (1 / 2 : ℝ) < 3 / 4 by norm_num).trans hb).trans hz
  have hFA : AnalyticOnNhd ℂ F U := by
    have hWA := (hW.differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ U)
    have hRA := (hR.differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ U)
    exact (hWA.div hRA fun z hz => hRne z (hb.trans hz)).mul hEA.neg.cexp
  have hFG (z : ℂ) (hz : 1 < z.re) :
      F z = Complex.exp (z * (z + 1) * mellin (fun t => (S t : ℂ)) (-z)) := by
    obtain ⟨hWz, hζz⟩ := hGerm z hz
    have hRz : R z = (z - 1) * riemannZeta z := by
      rw [hRg z hz, rational_dedekindZeta_eq z hz]
    have hRz' : (z - 1) * riemannZeta z ≠ 0 := by
      rw [← hRz]
      exact hRne z ((show (3 / 4 : ℝ) < 1 by norm_num).trans hz)
    change dedekindZeta K z = riemannZeta z *
      Complex.exp (z * (z + 1) * mellin (fun t => (S t : ℂ)) (-z) + E z) at hζz
    unfold F
    rw [hWz, hζz, hRz, ← mul_assoc, mul_div_cancel_left₀ _ hRz', ← Complex.exp_add]
    congr 1
    ring
  have hFne := zeroFree_of_weighted_negative_part S hS.measurable hS.continuousOn hSz hb₀
    hSlinear hSneg hFA hFG s hbs
  intro hZero
  have hW0 := (poleClearedAgreement K hW (fun z hz => (hGerm z hz).1) hZ hs hsne him).trans
    (show (s - 1) * Z s = 0 by rw [hZero, mul_zero])
  exact hFne (by simp [F, hW0])

end OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R1_H2_R1_H2_R1
