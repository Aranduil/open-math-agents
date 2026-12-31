import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1

-- Step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1
-- Credit: @vince-gonzalez

/-!
# One spatial decay rate for all fields gives an energy gap for one-field states

Let `u` be a one-field vector with a compactly supported test function, and let `ν` be the
energy-momentum measure of `u` minus its vacuum component.

1. Boosts carry one-field vectors to one-field vectors, so the assumed decay at rate `c` along
   the first axis holds in every direction `a * time + b * axis` with `b ^ 2 - a ^ 2 = 1`
   (`boosted_decay`). The rate is the same; only the constant depends on the direction.
2. Because `ν` lives on the forward cone, its Fourier transform at `R` times such a direction
   extends to a bounded analytic function on the unit disk. The unit circle gives the real
   spacelike directions and the centre gives the imaginary time `R` (`wave`).
3. Jensen's inequality bounds the logarithm at the centre by its average on the circle. Divided
   by `R`, the average tends to at most `-c`, so `∫ exp (-R * time) dν` decays exponentially and
   `ν` has no mass in `time < c / 4` (`no_low_energy`).

The bound `c / 4` does not depend on the field or the test function, which gives one `k`.
-/

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Metric
open scoped Topology Real InnerProductSpace

noncomputable section

namespace OMA.YMSpatialDecayGap

/-- Jensen's inequality for the positive logarithm. -/
lemma jensen_posLog {F : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hF : AnalyticOnNhd ℂ F (closedBall 0 r)) (h0 : F 0 ≠ 0) :
    Real.log ‖F 0‖ ≤ Real.circleAverage (fun z => Real.posLog ‖F z‖) 0 r := by
  have hF' : AnalyticOnNhd ℂ F (closedBall 0 |r|) := by rwa [abs_of_pos hr]
  have hj := hF'.circleAverage_log_norm hr.ne' h0
  have hn : 0 ≤ ∑ᶠ u, (MeromorphicOn.divisor F (closedBall 0 |r|) u : ℝ) *
      Real.log (r * ‖(0 : ℂ) - u‖⁻¹) := by
    refine finsum_nonneg fun u => ?_
    by_cases hu : u ∈ closedBall (0 : ℂ) |r|
    · refine mul_nonneg (by exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hF' u) ?_
      rcases eq_or_ne u 0 with rfl | hne
      · simp
      · have hp : 0 < ‖(0 : ℂ) - u‖ := by simpa using hne
        apply Real.log_nonneg
        rw [← div_eq_mul_inv, one_le_div hp]
        simpa [abs_of_pos hr] using hu
    · simp [hu]
  have h1 : Real.log ‖F 0‖ ≤ Real.circleAverage (fun z => Real.log ‖F z‖) 0 r := by
    rw [hj]
    linarith
  refine h1.trans (Real.circleAverage_mono ?_ ?_ fun z _ => le_max_right 0 _)
  · exact (hF'.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  · apply ContinuousOn.circleIntegrable hr.le
    exact Real.continuous_posLog.comp_continuousOn
      ((hF.continuousOn.mono sphere_subset_closedBall).norm)

/-- Jensen's inequality up to the unit circle, for a bounded function that may fail to
extend continuously at `1` and `-1`. -/
lemma jensen_boundary {F : ℂ → ℂ} {M : ℝ} (hd : DifferentiableOn ℂ F (ball 0 1))
    (hc : ContinuousOn F (closedBall 0 1 \ {1, -1})) (hM : ∀ w ∈ closedBall (0 : ℂ) 1, ‖F w‖ ≤ M)
    (h0 : F 0 ≠ 0) :
    Real.log ‖F 0‖ ≤ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, Real.posLog ‖F (circleMap 0 1 θ)‖ := by
  let r : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hr0 : ∀ n, 0 < r n := fun n => by
    have : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    simp only [r]
    linarith
  have hr1 : ∀ n, r n < 1 := fun n => by
    have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    simp only [r]
    linarith
  have hrl : Tendsto r atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop))
    simpa [r] using h
  have hmem : ∀ n θ, circleMap 0 (r n) θ ∈ ball (0 : ℂ) 1 := fun n θ => by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos (hr0 n)]
    exact hr1 n
  have hnice : ∀ w ∈ ball (0 : ℂ) 1, w ∈ closedBall (0 : ℂ) 1 \ {1, -1} := by
    intro w hw
    refine ⟨ball_subset_closedBall hw, ?_⟩
    rintro (h | h) <;> · rw [h] at hw; simp at hw
  have hj : ∀ n, Real.log ‖F 0‖ ≤
      (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, Real.posLog ‖F (circleMap 0 (r n) θ)‖ := by
    intro n
    exact jensen_posLog (hr0 n)
      ((hd.analyticOnNhd isOpen_ball).mono (closedBall_subset_ball (hr1 n))) h0
  have hbad : ∀ᵐ θ : ℝ, circleMap 0 1 θ ∈ closedBall (0 : ℂ) 1 \ {1, -1} := by
    have hcount : ({θ : ℝ | circleMap 0 1 θ ∈ ({1, -1} : Set ℂ)}).Countable := by
      refine (Set.countable_range fun n : ℤ => (n : ℝ) * π).mono ?_
      intro θ hθ
      have hs : Real.sin θ = 0 := by
        have him := congrArg Complex.im (show circleMap 0 1 θ = Complex.exp (θ * Complex.I) by
          simp [circleMap])
        rw [Complex.exp_ofReal_mul_I_im] at him
        rw [← him]
        rcases hθ with h | h
        · rw [h]; simp
        · rw [h]; simp
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hs
      exact ⟨n, hn⟩
    filter_upwards [hcount.ae_notMem volume] with θ hθ
    exact ⟨by simp [circleMap], hθ⟩
  have hlim : Tendsto (fun n => ∫ θ in (0 : ℝ)..2 * π, Real.posLog ‖F (circleMap 0 (r n) θ)‖)
      atTop (𝓝 (∫ θ in (0 : ℝ)..2 * π, Real.posLog ‖F (circleMap 0 1 θ)‖)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => Real.posLog M) ?_ ?_ intervalIntegrable_const ?_
    · refine Eventually.of_forall fun n => ?_
      have : Continuous fun θ => Real.posLog ‖F (circleMap 0 (r n) θ)‖ :=
        Real.continuous_posLog.comp (continuous_norm.comp
          (hd.continuousOn.comp_continuous (continuous_circleMap 0 (r n)) (hmem n)))
      exact this.aestronglyMeasurable
    · refine Eventually.of_forall fun n => Eventually.of_forall fun θ _ => ?_
      rw [Real.norm_of_nonneg Real.posLog_nonneg]
      exact Real.posLog_le_posLog (norm_nonneg _) (hM _ (ball_subset_closedBall (hmem n θ)))
    · filter_upwards [hbad] with θ hθ _
      have h1 : Tendsto (fun n => circleMap 0 (r n) θ) atTop
          (𝓝[closedBall (0 : ℂ) 1 \ {1, -1}] (circleMap 0 1 θ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => hnice _ (hmem n θ)⟩
        have : Continuous fun ρ : ℝ => circleMap 0 ρ θ := by
          unfold circleMap
          fun_prop
        exact (this.tendsto 1).comp hrl
      exact (Real.continuous_posLog.tendsto _).comp ((hc _ hθ).tendsto.comp h1).norm
  exact ge_of_tendsto' (hlim.const_mul _) hj

lemma cayley_re (w : ℂ) : ((1 + w) / (1 - w)).re =
    (1 - Complex.normSq w) / Complex.normSq (1 - w) := by
  rw [Complex.div_re, ← add_div]
  congr 1
  simp [Complex.normSq_apply]
  ring

lemma cayley_re' (w : ℂ) : ((1 - w) / (1 + w)).re =
    (1 - Complex.normSq w) / Complex.normSq (1 + w) := by
  have := cayley_re (-w)
  simpa [sub_eq_add_neg] using this

/-- The complexified plane wave, on the disk of complex unit directions. -/
def wave (R x y : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (-(R / 2 : ℂ) * (x * ((1 + w) / (1 - w)) + y * ((1 - w) / (1 + w))))

lemma wave_norm {R x y : ℝ} (hR : 0 ≤ R) (hx : 0 ≤ x) (hy : 0 ≤ y) {w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) 1) : ‖wave R x y w‖ ≤ 1 := by
  have h1 : 0 ≤ 1 - Complex.normSq w := by
    rw [mem_closedBall_zero_iff] at hw
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  have ha : 0 ≤ ((1 + w) / (1 - w)).re := by
    rw [cayley_re]
    exact div_nonneg h1 (Complex.normSq_nonneg _)
  have hb : 0 ≤ ((1 - w) / (1 + w)).re := by
    rw [cayley_re']
    exact div_nonneg h1 (Complex.normSq_nonneg _)
  rw [wave, Complex.norm_exp, Real.exp_le_one_iff]
  have he : (-(R / 2 : ℂ) * (x * ((1 + w) / (1 - w)) + y * ((1 - w) / (1 + w)))).re =
      -((R / 2) * (x * ((1 + w) / (1 - w)).re + y * ((1 - w) / (1 + w)).re)) := by
    have : (-(R / 2 : ℂ)) = ((-(R / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    ring
  rw [he]
  have := mul_nonneg (by linarith : (0 : ℝ) ≤ R / 2)
    (add_nonneg (mul_nonneg hx ha) (mul_nonneg hy hb))
  linarith

lemma wave_measurable {E : Type*} [MeasurableSpace E] {x y : E → ℝ} (hx : Measurable x)
    (hy : Measurable y) (R : ℝ) (w : ℂ) : Measurable fun p => wave R (x p) (y p) w := by
  unfold wave
  fun_prop

lemma wave_diff (R x y : ℝ) {w : ℂ} (h1 : 1 - w ≠ 0) (h2 : 1 + w ≠ 0) :
    HasDerivAt (wave R x y) (wave R x y w * (-(R / 2 : ℂ) *
      (x * deriv (fun w : ℂ => (1 + w) / (1 - w)) w +
        y * deriv (fun w : ℂ => (1 - w) / (1 + w)) w))) w := by
  have ha : DifferentiableAt ℂ (fun w : ℂ => (1 + w) / (1 - w)) w :=
    DifferentiableAt.div (by fun_prop) (by fun_prop) h1
  have hb : DifferentiableAt ℂ (fun w : ℂ => (1 - w) / (1 + w)) w :=
    DifferentiableAt.div (by fun_prop) (by fun_prop) h2
  exact (((ha.hasDerivAt.const_mul (x : ℂ)).add (hb.hasDerivAt.const_mul (y : ℂ))).const_mul
    (-(R / 2 : ℂ))).cexp

lemma ne_of_mem_disk {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1 \ {1, -1}) :
    1 - w ≠ 0 ∧ 1 + w ≠ 0 := by
  refine ⟨fun h => hw.2 (Or.inl (sub_eq_zero.1 h).symm), fun h => hw.2 (Or.inr ?_)⟩
  exact (neg_eq_of_add_eq_zero_right h).symm

lemma ball_nice {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : w ∈ closedBall (0 : ℂ) 1 \ {1, -1} := by
  refine ⟨ball_subset_closedBall hw, ?_⟩
  rintro (h | h) <;> · rw [h] at hw; simp at hw

section
variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsFiniteMeasure ν] {x y : E → ℝ}

lemma wave_int_diff (hx : Measurable x) (hy : Measurable y) (hx0 : ∀ᵐ p ∂ν, 0 ≤ x p)
    (hy0 : ∀ᵐ p ∂ν, 0 ≤ y p) {R : ℝ} (hR : 0 ≤ R) :
    DifferentiableOn ℂ (fun w => ∫ p, wave R (x p) (y p) w ∂ν) (ball 0 1) := by
  intro w₀ hw₀
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 isOpen_ball w₀ hw₀
  have hin : ∀ w ∈ ball w₀ (ε / 2), closedBall w (ε / 4) ⊆ ball (0 : ℂ) 1 := by
    intro w hw z hz
    apply hsub
    rw [mem_ball] at hw ⊢
    rw [mem_closedBall] at hz
    linarith [dist_triangle z w w₀]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν)
    (F := fun w p => wave R (x p) (y p) w)
    (F' := fun w p => wave R (x p) (y p) w * (-(R / 2 : ℂ) *
      (x p * deriv (fun w : ℂ => (1 + w) / (1 - w)) w +
        y p * deriv (fun w : ℂ => (1 - w) / (1 + w)) w)))
    (bound := fun _ => 1 / (ε / 4)) (ball_mem_nhds w₀ (half_pos hε)) ?_ ?_ ?_ ?_
    (integrable_const _) ?_).2.differentiableAt.differentiableWithinAt
  · exact Eventually.of_forall fun w => (wave_measurable hx hy R w).aestronglyMeasurable
  · refine Integrable.of_bound (wave_measurable hx hy R w₀).aestronglyMeasurable 1 ?_
    filter_upwards [hx0, hy0] with p h1 h2
    exact wave_norm hR h1 h2 (ball_subset_closedBall hw₀)
  · refine Measurable.aestronglyMeasurable ?_
    have := wave_measurable hx hy R w₀
    fun_prop
  · filter_upwards [hx0, hy0] with p h1 h2 w hw
    have hwin : w ∈ ball (0 : ℂ) 1 := hin w hw (mem_closedBall_self (by linarith))
    obtain ⟨n1, n2⟩ := ne_of_mem_disk (ball_nice hwin)
    rw [← (wave_diff R (x p) (y p) n1 n2).deriv]
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith) ?_ ?_
    · refine DifferentiableOn.diffContOnCl fun z hz => ?_
      have hz' : z ∈ ball (0 : ℂ) 1 := hin w hw (closure_ball_subset_closedBall hz)
      obtain ⟨m1, m2⟩ := ne_of_mem_disk (ball_nice hz')
      exact (wave_diff R (x p) (y p) m1 m2).differentiableAt.differentiableWithinAt
    · intro z hz
      exact wave_norm hR h1 h2 (ball_subset_closedBall (hin w hw (sphere_subset_closedBall hz)))
  · refine Eventually.of_forall fun p w hw => ?_
    have hwin : w ∈ ball (0 : ℂ) 1 := hin w hw (mem_closedBall_self (by linarith))
    obtain ⟨n1, n2⟩ := ne_of_mem_disk (ball_nice hwin)
    exact wave_diff R (x p) (y p) n1 n2

lemma wave_int_cont (hx : Measurable x) (hy : Measurable y) (hx0 : ∀ᵐ p ∂ν, 0 ≤ x p)
    (hy0 : ∀ᵐ p ∂ν, 0 ≤ y p) {R : ℝ} (hR : 0 ≤ R) :
    ContinuousOn (fun w => ∫ p, wave R (x p) (y p) w ∂ν) (closedBall 0 1 \ {1, -1}) := by
  intro w hw
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall fun w => (wave_measurable hx hy R w).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with z hz
    filter_upwards [hx0, hy0] with p h1 h2
    exact wave_norm hR h1 h2 hz.1
  · refine Eventually.of_forall fun p => ?_
    obtain ⟨n1, n2⟩ := ne_of_mem_disk hw
    exact (wave_diff R (x p) (y p) n1 n2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Decay at one rate in every spacelike direction leaves no low energy. -/
theorem no_low_energy {t s : E → ℝ} (ht : Measurable t) (hs : Measurable s)
    (hcone : ∀ᵐ p ∂ν, |s p| ≤ t p) {c : ℝ} (hc : 0 < c)
    (hdec : ∀ a b : ℝ, b ^ 2 - a ^ 2 = 1 → ∃ A : ℝ, ∀ R : ℝ, 0 ≤ R →
      ‖∫ p, Complex.exp (((R * (a * t p + b * s p) : ℝ) : ℂ) * Complex.I) ∂ν‖ ≤
        A * Real.exp (-(c * R))) :
    ν {p | t p < c / 4} = 0 := by
  by_contra hne
  let x : E → ℝ := fun p => t p + s p
  let y : E → ℝ := fun p => t p - s p
  have hx : Measurable x := ht.add hs
  have hy : Measurable y := ht.sub hs
  have hx0 : ∀ᵐ p ∂ν, 0 ≤ x p := by
    filter_upwards [hcone] with p hp
    have := (abs_le.1 hp).1
    simp only [x]
    linarith
  have hy0 : ∀ᵐ p ∂ν, 0 ≤ y p := by
    filter_upwards [hcone] with p hp
    have := (abs_le.1 hp).2
    simp only [y]
    linarith
  let F : ℝ → ℂ → ℂ := fun R w => ∫ p, wave R (x p) (y p) w ∂ν
  let M : ℝ := ν.real univ
  have hM0 : 0 ≤ M := measureReal_nonneg
  have hFM : ∀ R, 0 ≤ R → ∀ w ∈ closedBall (0 : ℂ) 1, ‖F R w‖ ≤ M := by
    intro R hR w hw
    have h := norm_integral_le_of_norm_le_const (μ := ν) (f := fun p => wave R (x p) (y p) w)
      (C := 1) (by
        filter_upwards [hx0, hy0] with p h1 h2
        exact wave_norm hR h1 h2 hw)
    simpa [M] using h
  let m : ℝ := ν.real {p | t p < c / 4}
  have hm : 0 < m := ENNReal.toReal_pos hne (measure_ne_top _ _)
  have hlow : ∀ R, 0 ≤ R → m * Real.exp (-(R * (c / 4))) ≤ ‖F R 0‖ := by
    intro R hR
    have h1 : F R 0 = ((∫ p, Real.exp (-(R * t p)) ∂ν : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [wave, x, y]
      push_cast
      congr 1
      simp
      ring
    have hi : Integrable (fun p => Real.exp (-(R * t p))) ν := by
      refine Integrable.of_bound (by fun_prop) 1 ?_
      filter_upwards [hcone] with p hp
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
      have := mul_nonneg hR ((abs_nonneg _).trans hp)
      linarith
    have h2 := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun p => Real.exp_nonneg (-(R * t p))) hi
      (Real.exp (-(R * (c / 4))))
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun p => Real.exp_nonneg _)]
    refine le_trans ?_ h2
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    refine measureReal_mono ?_
    intro p hp
    have hp' : t p < c / 4 := hp
    change Real.exp (-(R * (c / 4))) ≤ Real.exp (-(R * t p))
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_left hp'.le hR
    linarith
  have hedge : ∀ w ∈ sphere (0 : ℂ) 1 \ {1, -1}, ∃ A : ℝ, ∀ R, 0 ≤ R →
      ‖F R w‖ ≤ A * Real.exp (-(c * R)) := by
    intro w hw
    have hw1 : Complex.normSq w = 1 := by
      rw [Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 hw.1]
      norm_num
    obtain ⟨n1, n2⟩ := ne_of_mem_disk ⟨sphere_subset_closedBall hw.1, hw.2⟩
    let α : ℝ := ((1 + w) / (1 - w)).im
    have hα : (1 + w) / (1 - w) = α * Complex.I := by
      apply Complex.ext
      · rw [cayley_re, hw1]
        simp
      · simp [α]
    have hα0 : α ≠ 0 := by
      intro h
      rw [h] at hα
      simp only [Complex.ofReal_zero, zero_mul, div_eq_zero_iff] at hα
      tauto
    have hβ : (1 - w) / (1 + w) = -((α⁻¹ : ℝ) : ℂ) * Complex.I := by
      rw [← inv_div, hα, mul_inv, Complex.inv_I]
      push_cast
      ring
    obtain ⟨A, hA⟩ := hdec (-(α - α⁻¹) / 2) (-(α + α⁻¹) / 2) (by field_simp; ring)
    refine ⟨A, fun R hR => ?_⟩
    have he : F R w = ∫ p, Complex.exp (((R * (-(α - α⁻¹) / 2 * t p +
        -(α + α⁻¹) / 2 * s p) : ℝ) : ℂ) * Complex.I) ∂ν := by
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [wave, x, y, hα, hβ]
      congr 1
      push_cast
      ring
    rw [he]
    exact hA R hR
  -- the averaged boundary logarithm
  let G : ℕ → ℝ → ℝ := fun n θ =>
    (((n : ℝ) + 1))⁻¹ * Real.posLog (‖F ((n : ℝ) + 1) (circleMap 0 1 θ)‖ *
      Real.exp (c * ((n : ℝ) + 1)))
  have hn0 : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hbad : ∀ᵐ θ : ℝ, circleMap 0 1 θ ∈ sphere (0 : ℂ) 1 \ {1, -1} := by
    have hcount : ({θ : ℝ | circleMap 0 1 θ ∈ ({1, -1} : Set ℂ)}).Countable := by
      refine (Set.countable_range fun n : ℤ => (n : ℝ) * π).mono ?_
      intro θ hθ
      have hs : Real.sin θ = 0 := by
        have him := congrArg Complex.im (show circleMap 0 1 θ = Complex.exp (θ * Complex.I) by
          simp [circleMap])
        rw [Complex.exp_ofReal_mul_I_im] at him
        rw [← him]
        rcases hθ with h | h
        · rw [h]; simp
        · rw [h]; simp
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hs
      exact ⟨n, hn⟩
    filter_upwards [hcount.ae_notMem volume] with θ hθ
    exact ⟨by simp [circleMap], hθ⟩
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hGlim : Tendsto (fun n => ∫ θ in (0 : ℝ)..2 * π, G n θ) atTop (𝓝 0) := by
    suffices h : Tendsto (fun n => ∫ θ in (0 : ℝ)..2 * π, G n θ) atTop
        (𝓝 (∫ θ in (0 : ℝ)..2 * π, (0 : ℝ))) by simpa using h
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => Real.posLog M + c) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun n => ?_
      have hcont : ContinuousOn (fun θ => G n θ)
          {θ : ℝ | circleMap 0 1 θ ∈ sphere (0 : ℂ) 1 \ {1, -1}} := by
        refine continuousOn_const.mul (Real.continuous_posLog.comp_continuousOn
          (ContinuousOn.mul ?_ continuousOn_const))
        refine ((wave_int_cont hx hy hx0 hy0 (hn0 n).le).comp
          (continuous_circleMap 0 1).continuousOn fun θ hθ => ?_).norm
        exact ⟨sphere_subset_closedBall hθ.1, hθ.2⟩
      have hopen : MeasurableSet {θ : ℝ | circleMap 0 1 θ ∈ sphere (0 : ℂ) 1 \ {1, -1}} :=
        (continuous_circleMap 0 1).measurable
          (isClosed_sphere.measurableSet.diff (Set.toFinite _).measurableSet)
      have := hcont.aestronglyMeasurable (μ := volume) hopen
      have hall : volume.restrict {θ : ℝ | circleMap 0 1 θ ∈ sphere (0 : ℂ) 1 \ {1, -1}} =
          volume := Measure.restrict_eq_self_of_ae_mem hbad
      rw [hall] at this
      exact this.restrict
    · refine Eventually.of_forall fun n => Eventually.of_forall fun θ _ => ?_
      have hb : Real.posLog (‖F ((n : ℝ) + 1) (circleMap 0 1 θ)‖ * Real.exp (c * ((n : ℝ) + 1))) ≤
          Real.posLog M + c * ((n : ℝ) + 1) := by
        refine Real.posLog_mul.trans (add_le_add ?_ ?_)
        · exact Real.posLog_le_posLog (norm_nonneg _)
            (hFM _ (hn0 n).le _ (by simp [circleMap]))
        · change max 0 (Real.log (Real.exp (c * ((n : ℝ) + 1)))) ≤ _
          rw [Real.log_exp]
          exact max_le (by have := hn0 n; positivity) le_rfl
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 (hn0 n).le) Real.posLog_nonneg)]
      calc _ ≤ ((n : ℝ) + 1)⁻¹ * (Real.posLog M + c * ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hb (inv_nonneg.2 (hn0 n).le)
        _ = ((n : ℝ) + 1)⁻¹ * Real.posLog M + c := by
            have := (hn0 n).ne'
            field_simp
        _ ≤ Real.posLog M + c := by
            have h1 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
              have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
              linarith)
            have := mul_le_mul_of_nonneg_right h1 (Real.posLog_nonneg (x := M))
            linarith
    · exact intervalIntegrable_const
    · filter_upwards [hbad] with θ hθ _
      obtain ⟨A, hA⟩ := hedge _ hθ
      refine squeeze_zero (g := fun n : ℕ => ((n : ℝ) + 1)⁻¹ * Real.posLog A)
        (fun n => mul_nonneg (inv_nonneg.2 (hn0 n).le) Real.posLog_nonneg) (fun n => ?_) ?_
      · refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (hn0 n).le)
        refine Real.posLog_le_posLog (by positivity) ?_
        calc _ ≤ A * Real.exp (-(c * ((n : ℝ) + 1))) * Real.exp (c * ((n : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right (hA _ (hn0 n).le) (Real.exp_nonneg _)
          _ = A := by
              rw [mul_assoc, ← Real.exp_add]
              simp
      · simpa using hinv.mul_const (Real.posLog A)
  have hmain : ∀ n : ℕ, ((n : ℝ) + 1)⁻¹ * Real.log m + 3 * c / 4 ≤
      (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, G n θ := by
    intro n
    let R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := hn0 n
    let e : ℂ := ((Real.exp (c * R) : ℝ) : ℂ)
    have he : ∀ z : ℂ, ‖z * e‖ = ‖z‖ * Real.exp (c * R) := fun z => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hpos : 0 < ‖F R 0‖ := lt_of_lt_of_le (by positivity) (hlow R hR.le)
    have hj := jensen_boundary (F := fun w => F R w * e) (M := M * Real.exp (c * R))
      ((wave_int_diff hx hy hx0 hy0 hR.le).mul_const e)
      ((wave_int_cont hx hy hx0 hy0 hR.le).mul continuousOn_const)
      (fun w hw => by
        rw [he]
        exact mul_le_mul_of_nonneg_right (hFM R hR.le w hw) (Real.exp_nonneg _))
      (by
        rw [← norm_pos_iff, he]
        positivity)
    simp only [he] at hj
    have hl : Real.log m - R * (c / 4) + c * R ≤ Real.log (‖F R 0‖ * Real.exp (c * R)) := by
      rw [Real.log_mul hpos.ne' (Real.exp_ne_zero _), Real.log_exp]
      have := Real.log_le_log (by positivity) (hlow R hR.le)
      rw [Real.log_mul hm.ne' (Real.exp_ne_zero _), Real.log_exp] at this
      linarith
    have hG : ∫ θ in (0 : ℝ)..2 * π, G n θ = R⁻¹ * ∫ θ in (0 : ℝ)..2 * π,
        Real.posLog (‖F R (circleMap 0 1 θ)‖ * Real.exp (c * R)) := by
      rw [← intervalIntegral.integral_const_mul]
    rw [hG]
    have h3 := mul_le_mul_of_nonneg_left (hl.trans hj) (inv_nonneg.2 hR.le)
    calc _ = R⁻¹ * (Real.log m - R * (c / 4) + c * R) := by
          have := hR.ne'
          change R⁻¹ * Real.log m + 3 * c / 4 = _
          field_simp
          ring
      _ ≤ _ := h3
      _ = _ := by ring
  have hleft : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * Real.log m + 3 * c / 4) atTop
      (𝓝 (0 * Real.log m + 3 * c / 4)) := (hinv.mul_const _).add_const _
  have := le_of_tendsto_of_tendsto' hleft (hGlim.const_mul (2 * π)⁻¹) hmain
  simp only [zero_mul, mul_zero, zero_add] at this
  linarith
end

/-- The boost in the plane of the first space axis and time. -/
def boostMatrix (a b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![b, 0, 0, a; 0, 1, 0, 0; 0, 0, 1, 0; a, 0, 0, b]

def boostMap (a b : ℝ) : Spacetime →L[ℝ] Spacetime :=
  LinearMap.toContinuousLinearMap (Matrix.toLpLin 2 2 (boostMatrix a b))

lemma boost_apply (a b : ℝ) (x : Spacetime) (i : Axis) :
    boostMap a b x i = (boostMatrix a b).mulVec x.ofLp i := rfl

lemma boost0 (a b : ℝ) (x : Spacetime) : boostMap a b x 0 = b * x 0 + a * x 3 := by
  rw [boost_apply]; simp [boostMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
lemma boost1 (a b : ℝ) (x : Spacetime) : boostMap a b x 1 = x 1 := by
  rw [boost_apply]; simp [boostMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
lemma boost2 (a b : ℝ) (x : Spacetime) : boostMap a b x 2 = x 2 := by
  rw [boost_apply]; simp [boostMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
lemma boost3 (a b : ℝ) (x : Spacetime) : boostMap a b x 3 = a * x 0 + b * x 3 := by
  rw [boost_apply]; simp [boostMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

lemma boost_inv {a b : ℝ} (h : b ^ 2 - a ^ 2 = 1) (x : Spacetime) :
    boostMap a b (boostMap (-a) b x) = x := by
  ext i
  fin_cases i
  · change boostMap a b (boostMap (-a) b x) 0 = x 0
    rw [boost0, boost0, boost3]
    linear_combination (x 0) * h
  · change boostMap a b (boostMap (-a) b x) 1 = x 1
    rw [boost1, boost1]
  · change boostMap a b (boostMap (-a) b x) 2 = x 2
    rw [boost2, boost2]
  · change boostMap a b (boostMap (-a) b x) 3 = x 3
    rw [boost3, boost0, boost3]
    linear_combination (x 3) * h

lemma boost_det {a b : ℝ} (h : b ^ 2 - a ^ 2 = 1) :
    LinearMap.det (boostMap a b).toLinearMap = 1 := by
  have h1 : LinearMap.det (boostMap a b).toLinearMap = (boostMatrix a b).det := by
    change LinearMap.det (Matrix.toLpLin 2 2 (boostMatrix a b)) = _
    rw [Matrix.toLpLin_eq_toLin, LinearMap.det_toLin]
  rw [h1]
  simp [boostMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  linear_combination h

lemma spatial_sq (x : Spacetime) : ‖spatial x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

lemma boost_square {a b : ℝ} (h : b ^ 2 - a ^ 2 = 1) (x : Spacetime) :
    minkowskiSquare (boostMap a b x) = minkowskiSquare x := by
  unfold minkowskiSquare
  rw [spatial_sq, spatial_sq, boost0, boost1, boost2]
  change boostMap a b x 3 ^ 2 - _ = x 3 ^ 2 - _
  rw [boost3]
  linear_combination (x 3 ^ 2 - x 0 ^ 2) * h

lemma cone_iff (x : Spacetime) : x ∈ forwardCone ↔ 0 ≤ x 3 ∧ 0 ≤ minkowskiSquare x := by
  change ‖spatial x‖ ≤ x 3 ↔ _ ∧ 0 ≤ x 3 ^ 2 - ‖spatial x‖ ^ 2
  constructor
  · intro h
    have := norm_nonneg (spatial x)
    exact ⟨this.trans h, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    exact le_of_sq_le_sq (by linarith) h1

lemma cone_axis {x : Spacetime} (h : x ∈ forwardCone) : |x 0| ≤ x 3 := by
  have h1 : ‖spatial x‖ ≤ x 3 := h
  refine le_trans ?_ h1
  refine abs_le_of_sq_le_sq (by rw [spatial_sq]; nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)])
    (norm_nonneg _)

lemma boost_cone {a b : ℝ} (hb : 0 < b) (h : b ^ 2 - a ^ 2 = 1) {x : Spacetime}
    (hx : x ∈ forwardCone) : boostMap a b x ∈ forwardCone := by
  rw [cone_iff, boost_square h, boost3]
  refine ⟨?_, ((cone_iff x).1 hx).2⟩
  have h1 := cone_axis hx
  have h2 : |a| ≤ b := abs_le_of_sq_le_sq (by linarith) hb.le
  have h3 : |a * x 0| ≤ b * x 3 := by
    rw [abs_mul]
    exact mul_le_mul h2 h1 (abs_nonneg _) hb.le
  linarith [(abs_le.1 h3).1]

def boostUnit {a b : ℝ} (h : b ^ 2 - a ^ 2 = 1) : (Spacetime →L[ℝ] Spacetime)ˣ where
  val := boostMap a b
  inv := boostMap (-a) b
  val_inv := by
    ext1 x
    exact boost_inv h x
  inv_val := by
    ext1 x
    have := boost_inv (a := -a) (b := b) (by linarith [neg_sq a]) x
    rwa [neg_neg] at this

def boost {a b : ℝ} (hb : 0 < b) (h : b ^ 2 - a ^ 2 = 1) : ProperLorentz :=
  ⟨boostUnit h, boost_det h, boost_square h, fun x => ⟨fun hx => by
    have h' : b ^ 2 - (-a) ^ 2 = 1 := by linarith [neg_sq a]
    have h1 := boost_cone hb h' hx
    have h2 : boostMap (-a) b (boostMap a b x) = x := by
      have := boost_inv h' x
      rwa [neg_neg] at this
    change boostMap (-a) b (boostMap a b x) ∈ forwardCone at h1
    rwa [h2] at h1, fun hx => boost_cone hb h hx⟩⟩

/-- Translations are moved through a symmetry by its inverse linear part. -/
lemma translate_conj {H : HilbertSpace} {L : FieldLabels} (A : PoincareAction H L)
    (g : A.Symmetry) (x y : Spacetime) (hxy : (A.coordinates g).1.val.val y = x) :
    A.pureTranslation x * g = g * A.pureTranslation y := by
  apply A.coordinates.injective
  apply Prod.ext
  · apply Subtype.ext
    rw [(A.productCoordinates _ _).1, (A.productCoordinates _ _).1,
      (A.translationCoordinates x).1, (A.translationCoordinates y).1, one_mul, mul_one]
  · rw [(A.productCoordinates _ _).2, (A.productCoordinates _ _).2,
      (A.translationCoordinates x).1, (A.translationCoordinates x).2,
      (A.translationCoordinates y).2, hxy]
    change (A.coordinates g).2 + x = _
    exact add_comm _ _

lemma inner_of_norm {H : HilbertSpace} (U : H.Operator) (hU : ∀ v, ‖U v‖ = ‖v‖)
    (v w : H.carrier) : inner ℂ (U v) (U w) = inner ℂ v w :=
  LinearIsometry.inner_map_map (⟨U.toLinearMap, hU⟩ : H.carrier →ₗᵢ[ℂ] H.carrier) v w

/-- Decay along the first axis, for all fields, gives decay along every boosted axis. -/
lemma boosted_decay {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)
    (hT : T.Axioms) {c : ℝ}
    (hdec : ∀ (l : L.carrier) (f : YangMills.TestFunction),
      HasCompactSupport (f : Spacetime → ℂ) →
      let u := (T.fields.field l f T.fields.vacuum).1
      ∃ A : ℝ, ∀ R : ℝ,
        ‖inner ℂ u (T.translations.operator (EuclideanSpace.single (0 : Axis) R) u) -
          inner ℂ u T.fields.vacuum.1 * inner ℂ T.fields.vacuum.1 u‖ ≤
            A * Real.exp (-(c * |R|)))
    (l : L.carrier) (f : YangMills.TestFunction) (hf : HasCompactSupport (f : Spacetime → ℂ))
    {a b : ℝ} (hb : 0 < b) (h : b ^ 2 - a ^ 2 = 1) :
    let u := (T.fields.field l f T.fields.vacuum).1
    ∃ A : ℝ, ∀ R : ℝ,
      ‖inner ℂ u (T.translations.operator
          (boostMap (-a) b (EuclideanSpace.single (0 : Axis) R)) u) -
        inner ℂ u T.fields.vacuum.1 * inner ℂ T.fields.vacuum.1 u‖ ≤
          A * Real.exp (-(c * |R|)) := by
  intro u
  let g : T.poincare.Symmetry := T.poincare.coordinates.symm (boost hb h, 0)
  have hg : T.poincare.coordinates g = (boost hb h, 0) := T.poincare.coordinates.apply_symm_apply _
  let U := T.poincare.onStates g
  let f' := T.poincare.onTests g f
  have hf' : HasCompactSupport (f' : Spacetime → ℂ) := by
    have he : (f' : Spacetime → ℂ) = (f : Spacetime → ℂ) ∘ boostMap (-a) b := by
      ext x
      change T.poincare.onTests g f x = _
      rw [T.poincare.pullback, hg]
      simp only [sub_zero]
      rfl
    rw [he]
    refine hf.comp_isClosedEmbedding (g := boostMap (-a) b) ?_
    exact (ContinuousLinearEquiv.unitsEquiv ℝ Spacetime (boostUnit h)⁻¹).toHomeomorph.isClosedEmbedding
  obtain ⟨A, hA⟩ := hdec (T.poincare.onLabels g l) f' hf'
  have hvac : U T.fields.vacuum.1 = T.fields.vacuum.1 := hT.w2.vacuumInvariant g
  have hu : (T.fields.field (T.poincare.onLabels g l) f' T.fields.vacuum).1 = U u := by
    have h1 := hT.w2.fieldCovariance g l f T.fields.vacuum
    have h2 : (⟨T.poincare.onStates g T.fields.vacuum.1,
        hT.w2.domainInvariant g T.fields.vacuum.2⟩ : T.fields.domain) = T.fields.vacuum :=
      Subtype.ext hvac
    rw [h2] at h1
    exact h1.symm
  have hU := inner_of_norm U (T.poincare.unitary g)
  refine ⟨A, fun R => ?_⟩
  have h1 := hA R
  simp only [hu] at h1
  let y := boostMap (-a) b (EuclideanSpace.single (0 : Axis) R)
  have hy : (T.poincare.coordinates g).1.val.val y = EuclideanSpace.single (0 : Axis) R := by
    rw [hg]
    exact boost_inv h _
  have hcomm : T.translations.operator (EuclideanSpace.single (0 : Axis) R) (U u) =
      U (T.translations.operator y u) := by
    rw [← T.translationCompatibility, ← T.translationCompatibility]
    have := congrArg T.poincare.onStates (translate_conj T.poincare g _ y hy)
    rw [T.poincare.composition, T.poincare.composition] at this
    exact DFunLike.congr_fun this u
  have hv1 : inner ℂ (U u) T.fields.vacuum.1 = inner ℂ u T.fields.vacuum.1 := by
    rw [← hU u, hvac]
  have hv2 : inner ℂ T.fields.vacuum.1 (U u) = inner ℂ T.fields.vacuum.1 u := by
    rw [← hU _ u, hvac]
  rw [hcomm, hU, hv1, hv2] at h1
  exact h1

/-- The vacuum has all its energy-momentum at the origin. -/
lemma vacuum_diagonal {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)
    (hT : T.Axioms) :
    T.energyMomentum.diagonal T.fields.vacuum.1 = Measure.dirac 0 := by
  apply Measure.ext_of_charFun
  ext x
  rw [hT.w0.spectralRepresentation, charFun_dirac, ← T.translationCompatibility,
    hT.w2.vacuumInvariant, inner_self_eq_norm_sq_to_K, hT.w1.domain.normalizedVacuum]
  simp

lemma projection_zero {H : HilbertSpace} (P : EnergyMomentumMeasure H) {S : Set Spacetime}
    (hS : MeasurableSet S) {u : H.carrier} (h : P.diagonal u S = 0) : P.projection S u = 0 := by
  have h1 := P.diagonalIdentity hS u
  rw [Measure.real, h] at h1
  have h2 : inner ℂ (P.projection S u) (P.projection S u) = (0 : ℂ) := by
    rw [← ContinuousLinearMap.adjoint_inner_right, P.selfAdjoint hS]
    have h3 := DFunLike.congr_fun (P.intersection hS hS) u
    rw [Set.inter_self] at h3
    change P.projection S (P.projection S u) = P.projection S u at h3
    rw [h3, ← h1]
    simp
  exact inner_self_eq_zero.1 h2

theorem gap_of_spatial_decay {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)
    (hT : T.Axioms) {c : ℝ} (hc : 0 < c)
    (hdec : ∀ (l : L.carrier) (f : YangMills.TestFunction),
      HasCompactSupport (f : Spacetime → ℂ) →
      let u := (T.fields.field l f T.fields.vacuum).1
      ∃ A : ℝ, ∀ R : ℝ,
        ‖inner ℂ u (T.translations.operator (EuclideanSpace.single (0 : Axis) R) u) -
          inner ℂ u T.fields.vacuum.1 * inner ℂ T.fields.vacuum.1 u‖ ≤
            A * Real.exp (-(c * |R|)))
    (l : L.carrier) (f : YangMills.TestFunction) (hf : HasCompactSupport (f : Spacetime → ℂ))
    {δ : ℝ} (hδ : δ < c / 4) :
    T.energyMomentum.projection {p | 0 < time p ∧ time p < δ}
      (T.fields.field l f T.fields.vacuum).1 = 0 := by
  let Ω := T.fields.vacuum.1
  let u := (T.fields.field l f T.fields.vacuum).1
  let v := u - inner ℂ Ω u • Ω
  have hΩ : inner ℂ Ω Ω = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hT.w1.domain.normalizedVacuum]
    simp
  have hTΩ : ∀ x, T.translations.operator x Ω = Ω := fun x => by
    rw [← T.translationCompatibility]
    exact hT.w2.vacuumInvariant _
  have hΩT : ∀ x w, inner ℂ Ω (T.translations.operator x w) = inner ℂ Ω w := fun x w => by
    have := inner_of_norm _ (T.translations.unitary x) Ω w
    rwa [hTΩ] at this
  have hchar : ∀ x, charFun (T.energyMomentum.diagonal v) x =
      inner ℂ u (T.translations.operator x u) - inner ℂ u Ω * inner ℂ Ω u := by
    intro x
    rw [hT.w0.spectralRepresentation]
    simp only [v, map_sub, map_smul, hTΩ, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, hΩT, hΩ, inner_conj_symm]
    ring
  have hmt : Measurable (time : Spacetime → ℝ) := by
    unfold time
    fun_prop
  have hms : Measurable (fun p : Spacetime => p 0) := by fun_prop
  have hconeMeas : MeasurableSet forwardCone := by
    have : (forwardCone : Set Spacetime) = {x | ‖spatial x‖ ≤ time x} := rfl
    rw [this]
    refine measurableSet_le ?_ hmt
    refine Measurable.norm ?_
    unfold spatial
    fun_prop
  have hcone : ∀ᵐ p ∂(T.energyMomentum.diagonal v), |p 0| ≤ time p := by
    have h1 := T.energyMomentum.diagonalIdentity hconeMeas.compl v
    rw [hT.w0.positiveEnergy] at h1
    have h2 : (T.energyMomentum.diagonal v).real forwardConeᶜ = 0 := by
      have : ((T.energyMomentum.diagonal v).real forwardConeᶜ : ℂ) = 0 := by
        rw [h1]
        simp
      exact_mod_cast this
    have h3 : (T.energyMomentum.diagonal v) forwardConeᶜ = 0 :=
      (measureReal_eq_zero_iff).1 h2
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with p hp
    exact cone_axis (not_not.1 hp)
  have hpos : ∀ a b : ℝ, 0 < b → b ^ 2 - a ^ 2 = 1 → ∃ A : ℝ, ∀ R : ℝ,
      ‖∫ p, Complex.exp (((R * (a * time p + b * p 0) : ℝ) : ℂ) * Complex.I)
        ∂(T.energyMomentum.diagonal v)‖ ≤ A * Real.exp (-(c * |R|)) := by
    intro a b hb h
    obtain ⟨A, hA⟩ := boosted_decay T hT hdec l f hf hb (a := -a) (by linarith [neg_sq a])
    refine ⟨A, fun R => ?_⟩
    have h1 := hA R
    rw [← hchar, charFun_apply] at h1
    refine le_of_eq_of_le ?_ h1
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    have h2 : inner ℝ p (boostMap (- -a) b (EuclideanSpace.single (0 : Axis) R)) =
        R * (a * time p + b * p 0) := by
      rw [PiLp.inner_apply, Fin.sum_univ_four, boost0, boost1, boost2, boost3]
      simp
      change _ = R * (a * p 3 + b * p 0)
      ring
    simp only [h2]
  have hmain := no_low_energy (ν := T.energyMomentum.diagonal v) hmt hms hcone hc (by
    intro a b h
    have hb0 : b ≠ 0 := by
      rintro rfl
      nlinarith [sq_nonneg a]
    rcases lt_or_gt_of_ne hb0 with hb | hb
    · obtain ⟨A, hA⟩ := hpos (-a) (-b) (by linarith) (by linarith [neg_sq a, neg_sq b])
      refine ⟨A, fun R hR => ?_⟩
      have h1 := hA (-R)
      rw [abs_neg, abs_of_nonneg hR] at h1
      refine le_of_eq_of_le ?_ h1
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      have h2 : R * (a * time p + b * p 0) = -R * (-a * time p + -b * p 0) := by ring
      simp only [h2]
    · obtain ⟨A, hA⟩ := hpos a b hb h
      refine ⟨A, fun R hR => ?_⟩
      have h1 := hA R
      rwa [abs_of_nonneg hR] at h1)
  let S : Set Spacetime := {p | 0 < time p ∧ time p < δ}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const hmt).inter (measurableSet_lt hmt measurable_const)
  have hv : T.energyMomentum.projection S v = 0 := by
    refine projection_zero _ hS (measure_mono_null ?_ hmain)
    intro p hp
    exact hp.2.trans hδ
  have hΩ0 : T.energyMomentum.projection S Ω = 0 := by
    refine projection_zero _ hS ?_
    rw [vacuum_diagonal T hT, Measure.dirac_apply' _ hS]
    have : (0 : Spacetime) ∉ S := fun h => lt_irrefl (0 : ℝ) h.1
    simp [this]
  have hu : u = v + inner ℂ Ω u • Ω := by simp [v]
  change T.energyMomentum.projection S u = 0
  rw [hu, map_add, map_smul, hv, hΩ0]
  simp

end OMA.YMSpatialDecayGap

end

open OMA.YMSpatialDecayGap in
theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1.H2 := by
  intro g C order T _ _ _ _ hp _ _ h
  obtain ⟨c, hc, hdec⟩ := h
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < c / 4 by linarith)
  exact ⟨k, fun l f hf =>
    gap_of_spatial_decay T.theory hp.reconstruction.wightman hc hdec l f hf hk⟩
