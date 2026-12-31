import OMAStatements.S_mo_220490_c2

open MeasureTheory Set Metric Filter Topology
open scoped Real Interval

namespace OMA.S_mo_220490_c2

section resolventFacts

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem isResolventAt_unique {T : H →ₗ.[ℂ] H} {z : ℂ} {R R' : H →L[ℂ] H}
    (h : IsResolventAt T z R) (h' : IsResolventAt T z R') : R = R' := by
  ext y
  obtain ⟨hy, e⟩ := h'.1 y
  have h2 := h.2 ⟨R' y, hy⟩
  rw [e] at h2
  exact h2

theorem isResolventAt_perturb {T : H →ₗ.[ℂ] H} {z0 z : ℂ} {R0 : H →L[ℂ] H}
    (h : IsResolventAt T z0 R0) (hz : ‖(z - z0) • R0‖ < 1) :
    IsResolventAt T z (R0 * Ring.inverse (1 - (z - z0) • R0)) := by
  have hu : IsUnit (1 - (z - z0) • R0) := isUnit_one_sub_of_norm_lt_one hz
  have hVU : (1 - (z - z0) • R0) * Ring.inverse (1 - (z - z0) • R0) = 1 :=
    Ring.mul_inverse_cancel _ hu
  have hUV : Ring.inverse (1 - (z - z0) • R0) * (1 - (z - z0) • R0) = 1 :=
    Ring.inverse_mul_cancel _ hu
  have hcomm : R0 * (1 - (z - z0) • R0) = (1 - (z - z0) • R0) * R0 := by
    simp [mul_sub, sub_mul]
  have hcomm' : R0 * Ring.inverse (1 - (z - z0) • R0)
      = Ring.inverse (1 - (z - z0) • R0) * R0 := by
    calc R0 * Ring.inverse (1 - (z - z0) • R0)
        = (Ring.inverse (1 - (z - z0) • R0) * (1 - (z - z0) • R0)) *
            (R0 * Ring.inverse (1 - (z - z0) • R0)) := by rw [hUV, one_mul]
      _ = Ring.inverse (1 - (z - z0) • R0) * (R0 * (1 - (z - z0) • R0)) *
            Ring.inverse (1 - (z - z0) • R0) := by rw [hcomm]; simp only [mul_assoc]
      _ = Ring.inverse (1 - (z - z0) • R0) * R0 := by
          rw [mul_assoc, mul_assoc, hVU, mul_one]
  constructor
  · intro x
    obtain ⟨hy, e⟩ := h.1 (Ring.inverse (1 - (z - z0) • R0) x)
    refine ⟨hy, ?_⟩
    have hx : (1 - (z - z0) • R0) (Ring.inverse (1 - (z - z0) • R0) x) = x := by
      have := congrArg (fun A : H →L[ℂ] H => A x) hVU
      simpa using this
    have e2 : T ⟨R0 (Ring.inverse (1 - (z - z0) • R0) x), hy⟩
        = Ring.inverse (1 - (z - z0) • R0) x
          + z0 • R0 (Ring.inverse (1 - (z - z0) • R0) x) := eq_add_of_sub_eq e
    change T ⟨R0 (Ring.inverse (1 - (z - z0) • R0) x), hy⟩
        - z • R0 (Ring.inverse (1 - (z - z0) • R0) x) = x
    rw [e2]
    refine Eq.trans ?_ hx
    change _ = Ring.inverse (1 - (z - z0) • R0) x
      - (z - z0) • R0 (Ring.inverse (1 - (z - z0) • R0) x)
    module
  · intro x
    have e := h.2 x
    rw [hcomm']
    change Ring.inverse (1 - (z - z0) • R0) (R0 (T x - z • (x : H))) = x
    have e3 : R0 (T x - z • (x : H)) = (1 - (z - z0) • R0) (x : H) := by
      have : T x - z • (x : H) = (T x - z0 • (x : H)) - (z - z0) • (x : H) := by module
      rw [this, map_sub, e, map_smul]
      simp
    rw [e3]
    have := congrArg (fun A : H →L[ℂ] H => A (x : H)) hUV
    simpa using this

theorem resolvent_isResolventAt {T : H →ₗ.[ℂ] H} {z : ℂ} (h : z ∉ opSpectrum T) :
    IsResolventAt T z (resolvent T z) := by
  have h' : ∃ R : H →L[ℂ] H, IsResolventAt T z R := by
    simpa [opSpectrum] using h
  unfold resolvent
  rw [dif_pos h']
  exact Classical.choose_spec h'

theorem resolvent_near {T : H →ₗ.[ℂ] H} {z0 : ℂ} (h0 : z0 ∉ opSpectrum T) :
    ∀ᶠ z in 𝓝 z0, z ∉ opSpectrum T ∧
      resolvent T z = resolvent T z0 * Ring.inverse (1 - (z - z0) • resolvent T z0) := by
  have hc : ContinuousAt (fun z : ℂ => ‖(z - z0) • resolvent T z0‖) z0 := by fun_prop
  have hlt : ‖(z0 - z0) • resolvent T z0‖ < 1 := by simp
  filter_upwards [hc.eventually_lt continuousAt_const hlt] with z hz
  have hp := isResolventAt_perturb (resolvent_isResolventAt h0) hz
  have hz' : z ∉ opSpectrum T := by
    intro hmem
    exact hmem ⟨_, hp⟩
  exact ⟨hz', isResolventAt_unique (resolvent_isResolventAt hz') hp⟩

theorem isClosed_opSpectrum (T : H →ₗ.[ℂ] H) : IsClosed (opSpectrum T) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z0 h0
  filter_upwards [resolvent_near h0] with z hz using hz.1

theorem differentiableAt_resolvent {T : H →ₗ.[ℂ] H} {z0 : ℂ} (h0 : z0 ∉ opSpectrum T) :
    DifferentiableAt ℂ (resolvent T) z0 := by
  have hu : IsUnit (1 - (z0 - z0) • resolvent T z0) := by simp
  have h1 : DifferentiableAt ℂ (fun z : ℂ => 1 - (z - z0) • resolvent T z0) z0 := by fun_prop
  have h2 : DifferentiableAt ℂ
      (fun z : ℂ => Ring.inverse (1 - (z - z0) • resolvent T z0)) z0 := by
    change DifferentiableAt ℂ
      (Ring.inverse ∘ fun z : ℂ => 1 - (z - z0) • resolvent T z0) z0
    exact DifferentiableAt.comp z0 (differentiableAt_inverse (𝕜 := ℂ) hu) h1
  have h3 : DifferentiableAt ℂ
      (fun z : ℂ => resolvent T z0 * Ring.inverse (1 - (z - z0) • resolvent T z0)) z0 :=
    (differentiableAt_const _).mul h2
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [resolvent_near h0] with z hz using hz.2

end resolventFacts

end OMA.S_mo_220490_c2

namespace OMA.S_mo_220490_c2

section complexFacts

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem intervalIntegrable_curve {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ) {F : ℂ → E}
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousAt F (γ t)) :
    IntervalIntegrable (fun t => deriv γ t • F (γ t)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  have h1 : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  refine h1.continuousOn.smul ?_
  intro t ht
  exact (ContinuousAt.comp (f := γ) (hF t ht) hγ.continuous.continuousAt).continuousWithinAt

theorem contourIntegral_eq_zero_of_ball {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ) (hcl : γ 0 = γ 1)
    {f : ℂ → E} {c : ℂ} {M : ℝ} (hf : DifferentiableOn ℂ f (ball c M))
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball c M) : contourIntegral γ f = 0 := by
  obtain ⟨g, hg⟩ := hf.isExactOn_ball
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (g ∘ γ) (deriv γ t • f (γ t)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact HasDerivAt.scomp t (hg (γ t) (hK t ht))
      (hγ.differentiable one_ne_zero t).hasDerivAt
  have hint : IntervalIntegrable (fun t => deriv γ t • f (γ t)) volume 0 1 :=
    intervalIntegrable_curve hγ (fun t ht =>
      (hf.differentiableAt (isOpen_ball.mem_nhds (hK t ht))).continuousAt)
  unfold contourIntegral
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp [hcl]

theorem winding_eq {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ) (hcl : γ 0 = γ 1) {w ζ : ℂ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, dist ζ w < dist (γ t) w) :
    contourIntegral γ (fun z => (z - ζ)⁻¹) = contourIntegral γ (fun z => (z - w)⁻¹) := by
  have hne1 : ∀ t ∈ Icc (0 : ℝ) 1, γ t - w ≠ 0 := by
    intro t ht e
    have h1 := h t ht
    have h0 := dist_nonneg (x := ζ) (y := w)
    rw [sub_eq_zero] at e
    rw [e, dist_self] at h1
    linarith
  have hne2 : ∀ t ∈ Icc (0 : ℝ) 1, γ t - ζ ≠ 0 := by
    intro t ht e
    rw [sub_eq_zero] at e
    have h1 := h t ht
    rw [e] at h1
    exact lt_irrefl _ h1
  have hi1 : IntervalIntegrable (fun t => deriv γ t • (γ t - ζ)⁻¹) volume 0 1 :=
    intervalIntegrable_curve (E := ℂ) hγ (F := fun z => (z - ζ)⁻¹) (fun t ht =>
      ContinuousAt.inv₀ (by fun_prop) (hne2 t ht))
  have hi2 : IntervalIntegrable (fun t => deriv γ t • (γ t - w)⁻¹) volume 0 1 :=
    intervalIntegrable_curve (E := ℂ) hγ (F := fun z => (z - w)⁻¹) (fun t ht =>
      ContinuousAt.inv₀ (by fun_prop) (hne1 t ht))
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => Complex.log ((γ t - ζ) / (γ t - w)))
        (deriv γ t • (γ t - ζ)⁻¹ - deriv γ t • (γ t - w)⁻¹) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hg : HasDerivAt γ (deriv γ t) t := (hγ.differentiable one_ne_zero t).hasDerivAt
    have hq : HasDerivAt (fun t => (γ t - ζ) / (γ t - w))
        ((deriv γ t * (γ t - w) - (γ t - ζ) * deriv γ t) / (γ t - w) ^ 2) t :=
      (hg.sub_const ζ).div (hg.sub_const w) (hne1 t ht)
    have hs : (γ t - ζ) / (γ t - w) ∈ Complex.slitPlane := by
      have e : (γ t - ζ) / (γ t - w) = 1 - (ζ - w) / (γ t - w) := by
        have := hne1 t ht
        field_simp
        ring
      rw [e, Complex.mem_slitPlane_iff]
      left
      have hn : ‖(ζ - w) / (γ t - w)‖ < 1 := by
        rw [norm_div, div_lt_one (norm_pos_iff.mpr (hne1 t ht))]
        simpa [dist_eq_norm] using h t ht
      have h2 := (abs_le.mp (Complex.abs_re_le_norm ((ζ - w) / (γ t - w)))).2
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have h3 := hq.clog_real hs
    convert h3 using 1
    have a1 := hne1 t ht
    have a2 := hne2 t ht
    simp only [smul_eq_mul]
    field_simp
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi1.sub hi2)
  rw [intervalIntegral.integral_sub hi1 hi2] at key
  simp only [hcl, sub_self] at key
  unfold contourIntegral
  exact sub_eq_zero.mp key

theorem annulus_formula {f : ℂ → E} {w z : ℂ} {r R : ℝ} (hr : 0 < r) (hz1 : r < dist z w)
    (hz2 : dist z w < R) (hf : ∀ x ∈ closedBall w R, x ≠ w → DifferentiableAt ℂ f x) :
    (2 * (π : ℂ) * Complex.I) • f z
      = (∮ ζ in C(w, R), (ζ - z)⁻¹ • f ζ) - ∮ ζ in C(w, r), (ζ - z)⁻¹ • f ζ := by
  have hrR : r < R := hz1.trans hz2
  have hzw : z ≠ w := fun e => by rw [e, dist_self] at hz1; linarith
  have hfz : DifferentiableAt ℂ f z := hf z (mem_closedBall.mpr hz2.le) hzw
  have hq : ∀ x ∈ closedBall w R \ ball w r,
      ContinuousAt (dslope f z) x ∧ (x ≠ z → DifferentiableAt ℂ (dslope f z) x) := by
    intro x hx
    have hxw : x ≠ w := by
      rintro rfl
      exact hx.2 (mem_ball_self hr)
    have hfx := hf x hx.1 hxw
    by_cases hxz : x = z
    · subst hxz
      exact ⟨continuousAt_dslope_same.mpr hfz, fun h => absurd rfl h⟩
    · have h1 := (differentiableAt_dslope_of_ne hxz).mpr hfx
      exact ⟨h1.continuousAt, fun _ => h1⟩
  have key := Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
    (f := dslope f z) hr hrR.le (countable_singleton z)
    (fun x hx => (hq x hx).1.continuousWithinAt)
    (fun x hx => (hq x ⟨ball_subset_closedBall hx.1.1,
      fun h => hx.1.2 (ball_subset_closedBall h)⟩).2 hx.2)
  have ev : ∀ ρ : ℝ, 0 < ρ → ρ ≤ R → dist z w ≠ ρ →
      (∮ ζ in C(w, ρ), dslope f z ζ)
        = (∮ ζ in C(w, ρ), (ζ - z)⁻¹ • f ζ) - (∮ ζ in C(w, ρ), (ζ - z)⁻¹) • f z := by
    intro ρ hρ hρR hzρ
    have hne : ∀ ζ ∈ sphere w ρ, ζ ≠ z := by
      rintro ζ hζ rfl
      exact hzρ (mem_sphere.mp hζ)
    have hc1 : ContinuousOn (fun ζ : ℂ => (ζ - z)⁻¹) (sphere w ρ) := by
      intro ζ hζ
      exact (ContinuousAt.inv₀ (f := fun ζ : ℂ => ζ - z) (by fun_prop)
        (sub_ne_zero.mpr (hne ζ hζ))).continuousWithinAt
    have hc2 : ContinuousOn f (sphere w ρ) := by
      intro ζ hζ
      refine (hf ζ ?_ ?_).continuousAt.continuousWithinAt
      · exact mem_closedBall.mpr ((mem_sphere.mp hζ).le.trans hρR)
      · rintro rfl
        rw [mem_sphere, dist_self] at hζ
        linarith
    rw [circleIntegral.integral_congr hρ.le
      (g := fun ζ => (ζ - z)⁻¹ • f ζ - (ζ - z)⁻¹ • f z)
      (fun ζ hζ => by
        simp only
        rw [dslope_of_ne _ (hne ζ hζ), slope_def_module, smul_sub])]
    have hi1 : CircleIntegrable (fun ζ => (ζ - z)⁻¹ • f ζ) w ρ :=
      (hc1.smul hc2).circleIntegrable hρ.le
    have hi2 : CircleIntegrable (fun ζ => (ζ - z)⁻¹ • f z) w ρ :=
      (hc1.smul continuousOn_const).circleIntegrable hρ.le
    rw [circleIntegral.integral_sub hi1 hi2, circleIntegral.integral_smul_const]
  rw [ev R (hr.trans hrR) le_rfl hz2.ne, ev r hr hrR.le hz1.ne'] at key
  rw [circleIntegral.integral_sub_inv_of_mem_ball (mem_ball.mpr hz2)] at key
  have hfar : ∀ x ∈ closedBall w r, x - z ≠ 0 := by
    intro x hx e
    rw [sub_eq_zero] at e
    rw [e] at hx
    exact absurd (mem_closedBall.mp hx) (not_le.mpr hz1)
  have h0 : (∮ ζ in C(w, r), (ζ - z)⁻¹) = 0 := by
    apply Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le
      countable_empty
    · intro x hx
      exact (ContinuousAt.inv₀ (f := fun ζ : ℂ => ζ - z) (by fun_prop)
        (hfar x hx)).continuousWithinAt
    · intro x hx
      exact DifferentiableAt.inv (h := fun ζ : ℂ => ζ - z) (by fun_prop)
        (hfar x (ball_subset_closedBall hx.1))
  rw [h0, zero_smul, sub_zero] at key
  rw [← key]
  abel

theorem continuous_deriv_circleMap (w : ℂ) (r : ℝ) : Continuous (deriv (circleMap w r)) := by
  have e : deriv (circleMap w r) = fun θ => circleMap 0 r θ * Complex.I :=
    funext (deriv_circleMap w r)
  rw [e]
  exact (continuous_circleMap 0 r).mul continuous_const

theorem differentiableAt_cauchyOuter {φ : ℂ → E} {w : ℂ} {r : ℝ} (hr : 0 < r)
    (hφ : ContinuousOn φ (sphere w r)) {z0 : ℂ} (hz0 : z0 ∉ sphere w r) :
    DifferentiableAt ℂ (fun z => ∮ ζ in C(w, r), (ζ - z)⁻¹ • φ ζ) z0 := by
  obtain ⟨d, hd, hball⟩ :=
    Metric.isOpen_iff.mp (isClosed_sphere (x := w) (ε := r)).isOpen_compl z0 hz0
  obtain ⟨C, hC⟩ := (isCompact_sphere w r).exists_bound_of_continuousOn hφ
  have hfar : ∀ z ∈ ball z0 (d / 2), ∀ θ : ℝ, d / 2 ≤ ‖circleMap w r θ - z‖ := by
    intro z hz θ
    have h1 : circleMap w r θ ∉ ball z0 d :=
      fun h => hball h (circleMap_mem_sphere w hr.le θ)
    rw [mem_ball, not_lt] at h1
    have h2 := mem_ball.mp hz
    have h3 := dist_triangle (circleMap w r θ) z z0
    rw [← dist_eq_norm]
    linarith
  have hne : ∀ z ∈ ball z0 (d / 2), ∀ θ : ℝ, circleMap w r θ - z ≠ 0 := by
    intro z hz θ e
    have h1 := hfar z hz θ
    rw [e, norm_zero] at h1
    linarith
  have hφc : Continuous fun θ => φ (circleMap w r θ) :=
    hφ.comp_continuous (continuous_circleMap w r) (circleMap_mem_sphere w hr.le)
  have hcont : ∀ z ∈ ball z0 (d / 2),
      Continuous (fun θ : ℝ => deriv (circleMap w r) θ •
        ((circleMap w r θ - z)⁻¹ • φ (circleMap w r θ))) ∧
      Continuous (fun θ : ℝ => deriv (circleMap w r) θ •
        (((circleMap w r θ - z)⁻¹) ^ 2 • φ (circleMap w r θ))) := by
    intro z hz
    have hinv : Continuous fun θ => (circleMap w r θ - z)⁻¹ :=
      ((continuous_circleMap w r).sub continuous_const).inv₀ (hne z hz)
    exact ⟨(continuous_deriv_circleMap w r).smul (hinv.smul hφc),
      (continuous_deriv_circleMap w r).smul ((hinv.pow 2).smul hφc)⟩
  have h0 : z0 ∈ ball z0 (d / 2) := mem_ball_self (half_pos hd)
  have hdom := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 2 * π)
    (F := fun z θ => deriv (circleMap w r) θ •
        ((circleMap w r θ - z)⁻¹ • φ (circleMap w r θ)))
    (F' := fun z θ => deriv (circleMap w r) θ •
        (((circleMap w r θ - z)⁻¹) ^ 2 • φ (circleMap w r θ)))
    (x₀ := z0) (s := ball z0 (d / 2)) (bound := fun _ => |r| * (((d / 2)⁻¹) ^ 2 * C))
    (ball_mem_nhds z0 (half_pos hd))
    (by
      filter_upwards [ball_mem_nhds z0 (half_pos hd)] with z hz
      exact (hcont z hz).1.aestronglyMeasurable)
    ((hcont z0 h0).1.intervalIntegrable _ _)
    ((hcont z0 h0).2.aestronglyMeasurable)
    (Eventually.of_forall fun θ _ z hz => by
      rw [norm_smul, norm_smul, norm_pow, norm_inv]
      have h1 : ‖deriv (circleMap w r) θ‖ = |r| := by simp [deriv_circleMap]
      rw [h1]
      have h2 : ‖circleMap w r θ - z‖⁻¹ ≤ (d / 2)⁻¹ :=
        inv_anti₀ (half_pos hd) (hfar z hz θ)
      have h3 : ‖φ (circleMap w r θ)‖ ≤ C := hC _ (circleMap_mem_sphere w hr.le θ)
      gcongr)
    intervalIntegrable_const
    (Eventually.of_forall fun θ _ z hz => by
      have h1 : HasDerivAt (fun z : ℂ => (circleMap w r θ - z)⁻¹)
          (((circleMap w r θ - z)⁻¹) ^ 2) z := by
        have h2 := ((hasDerivAt_id z).const_sub (circleMap w r θ)).inv (hne z hz θ)
        exact h2.congr_deriv (by simp [inv_pow])
      exact (h1.smul_const _).const_smul _)
  exact hdom.2.differentiableAt

theorem interval_swap {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {G : ℝ → ℝ → E}
    (hG : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ Icc c d)) :
    (∫ t in a..b, ∫ θ in c..d, G t θ) = ∫ θ in c..d, ∫ t in a..b, G t θ := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  apply MeasureTheory.integral_integral_swap
  rw [Measure.prod_restrict]
  have h1 : IntegrableOn (Function.uncurry G) (Icc a b ×ˢ Icc c d) (volume.prod volume) :=
    hG.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact h1.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem contourIntegral_cauchyOuter {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ) (hcl : γ 0 = γ 1)
    {φ : ℂ → E} {w : ℂ} {r : ℝ} (hr : 0 < r) (hφ : ContinuousOn φ (sphere w r))
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, r < dist (γ t) w) :
    contourIntegral γ (fun z => ∮ ζ in C(w, r), (ζ - z)⁻¹ • φ ζ)
      = -(contourIntegral γ (fun z => (z - w)⁻¹) • ∮ ζ in C(w, r), φ ζ) := by
  have hG : ContinuousOn (Function.uncurry (fun (t θ : ℝ) => deriv γ t •
      (deriv (circleMap w r) θ • ((circleMap w r θ - γ t)⁻¹ • φ (circleMap w r θ)))))
      (Icc 0 1 ×ˢ Icc 0 (2 * π)) := by
    have h1 : Continuous fun p : ℝ × ℝ => deriv γ p.1 :=
      (hγ.continuous_deriv le_rfl).comp continuous_fst
    have h2 : Continuous fun p : ℝ × ℝ => deriv (circleMap w r) p.2 :=
      (continuous_deriv_circleMap w r).comp continuous_snd
    have h3 : ContinuousOn (fun p : ℝ × ℝ => (circleMap w r p.2 - γ p.1)⁻¹)
        (Icc 0 1 ×ˢ Icc 0 (2 * π)) := by
      apply ContinuousOn.inv₀
      · exact (((continuous_circleMap w r).comp continuous_snd).sub
          (hγ.continuous.comp continuous_fst)).continuousOn
      · rintro ⟨t, θ⟩ ⟨ht, -⟩ e
        have h := hK t ht
        rw [sub_eq_zero] at e
        simp only at e
        rw [← e, mem_sphere.mp (circleMap_mem_sphere w hr.le θ)] at h
        exact lt_irrefl _ h
    have h4 : Continuous fun p : ℝ × ℝ => φ (circleMap w r p.2) :=
      (hφ.comp_continuous (continuous_circleMap w r)
        (circleMap_mem_sphere w hr.le)).comp continuous_snd
    exact h1.continuousOn.smul (h2.continuousOn.smul (h3.smul h4.continuousOn))
  have hswap := interval_swap zero_le_one (by positivity : (0 : ℝ) ≤ 2 * π) hG
  have hL : contourIntegral γ (fun z => ∮ ζ in C(w, r), (ζ - z)⁻¹ • φ ζ)
      = ∫ t in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..2 * π, deriv γ t •
      (deriv (circleMap w r) θ • ((circleMap w r θ - γ t)⁻¹ • φ (circleMap w r θ))) := by
    unfold contourIntegral circleIntegral
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only
    rw [intervalIntegral.integral_smul]
  have hR : ∀ θ : ℝ, (∫ t in (0 : ℝ)..1, deriv γ t •
      (deriv (circleMap w r) θ • ((circleMap w r θ - γ t)⁻¹ • φ (circleMap w r θ))))
      = (-(contourIntegral γ (fun z => (z - w)⁻¹))) •
        (deriv (circleMap w r) θ • φ (circleMap w r θ)) := by
    intro θ
    have hw := winding_eq hγ hcl (w := w) (ζ := circleMap w r θ) (fun t ht => by
      rw [mem_sphere.mp (circleMap_mem_sphere w hr.le θ)]
      exact hK t ht)
    rw [← hw]
    unfold contourIntegral
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_smul_const]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have e : (circleMap w r θ - γ t)⁻¹ = -(γ t - circleMap w r θ)⁻¹ := by
      rw [← neg_sub, inv_neg]
    simp only [e, smul_eq_mul, smul_smul]
    congr 1
    ring
  rw [hL, hswap]
  rw [intervalIntegral.integral_congr (fun θ _ => hR θ), intervalIntegral.integral_smul]
  unfold circleIntegral
  rw [neg_smul]

end complexFacts

end OMA.S_mo_220490_c2

namespace OMA.S_mo_220490_c2

section residueFacts

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem residue_finite {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ) (hcl : γ 0 = γ 1) {c : ℂ} {M : ℝ}
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball c M) (ρ : ℂ → ℝ) :
    ∀ (F : Finset ℂ) (f : ℂ → E),
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ F) →
      (∀ x ∈ ball c M, x ∉ F → DifferentiableAt ℂ f x) →
      (∀ w ∈ F, 0 < ρ w ∧ closedBall w (ρ w) ⊆ ball c M ∧
        ∀ w' ∈ F, w' ∈ closedBall w (ρ w) → w' = w) →
      contourIntegral γ f = ∑ w ∈ F,
        ((2 * (π : ℂ) * Complex.I)⁻¹ * contourIntegral γ (fun z => (z - w)⁻¹)) •
          ∮ ζ in C(w, ρ w), f ζ := by
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro f _ hf _
    rw [Finset.sum_empty]
    exact contourIntegral_eq_zero_of_ball hγ hcl
      (fun x hx => (hf x hx (Finset.notMem_empty x)).differentiableWithinAt) hK
  | insert w F' hw ih =>
    intro f hγF hf hρ
    classical
    obtain ⟨hρw, hρB, hρiso⟩ := hρ w (Finset.mem_insert_self w F')
    have hZc : IsClosed (γ '' Icc (0 : ℝ) 1 ∪ ⋃ w' ∈ F', closedBall w' (ρ w')) :=
      ((isCompact_Icc.image hγ.continuous).isClosed).union
        (isClosed_biUnion_finset fun w' _ => isClosed_closedBall)
    have hwZ : w ∉ γ '' Icc (0 : ℝ) 1 ∪ ⋃ w' ∈ F', closedBall w' (ρ w') := by
      rintro (⟨t, ht, e⟩ | h)
      · exact hγF t ht (e ▸ Finset.mem_insert_self w F')
      · simp only [mem_iUnion, exists_prop] at h
        obtain ⟨w', hw', h⟩ := h
        have e := (hρ w' (Finset.mem_insert_of_mem hw')).2.2 w (Finset.mem_insert_self w F') h
        exact hw (e ▸ hw')
    obtain ⟨ε, hε, hεZ⟩ := Metric.isOpen_iff.mp hZc.isOpen_compl w hwZ
    obtain ⟨r, hr, hrρ, hrε⟩ : ∃ r : ℝ, 0 < r ∧ r < ρ w ∧ r < ε :=
      ⟨min (ε / 2) (ρ w / 2), lt_min (half_pos hε) (half_pos hρw),
        (min_le_right _ _).trans_lt (half_lt_self hρw),
        (min_le_left _ _).trans_lt (half_lt_self hε)⟩
    have hfarZ : ∀ y ∈ γ '' Icc (0 : ℝ) 1 ∪ ⋃ w' ∈ F', closedBall w' (ρ w'),
        r < dist y w := by
      intro y hy
      by_contra h
      rw [not_lt] at h
      exact hεZ (mem_ball.mpr (h.trans_lt hrε)) hy
    have hfw : ∀ x ∈ closedBall w (ρ w), x ≠ w → DifferentiableAt ℂ f x := by
      intro x hx hxw
      refine hf x (hρB hx) ?_
      intro hxF
      exact hxw (hρiso x hxF hx)
    have hfs : ∀ ρ' : ℝ, 0 < ρ' → ρ' ≤ ρ w → ContinuousOn f (sphere w ρ') := by
      intro ρ' h0 hle x hx
      refine (hfw x (mem_closedBall.mpr ((mem_sphere.mp hx).le.trans hle))
        ?_).continuousAt.continuousWithinAt
      rintro rfl
      rw [mem_sphere, dist_self] at hx
      linarith
    have hhd : ∀ x, dist x w ≠ r → DifferentiableAt ℂ
        (fun z => -((2 * (π : ℂ) * Complex.I)⁻¹ • ∮ ζ in C(w, r), (ζ - z)⁻¹ • f ζ)) x := by
      intro x hx
      exact ((differentiableAt_cauchyOuter hr (hfs r hr hrρ.le)
        (fun hm => hx (mem_sphere.mp hm))).const_smul _).neg
    have hgd : ∀ x ∈ ball w (ρ w), DifferentiableAt ℂ
        (fun z => (2 * (π : ℂ) * Complex.I)⁻¹ • ∮ ζ in C(w, ρ w), (ζ - z)⁻¹ • f ζ) x := by
      have hci : CircleIntegrable f w (ρ w) :=
        (hfs (ρ w) hρw le_rfl).circleIntegrable hρw.le
      obtain ⟨R, hR⟩ : ∃ R : NNReal, (R : ℝ) = ρ w := ⟨⟨ρ w, hρw.le⟩, rfl⟩
      have hRpos : 0 < R := NNReal.coe_pos.mp (by rw [hR]; exact hρw)
      rw [← hR] at hci ⊢
      have hdo := (hasFPowerSeriesOn_cauchy_integral hci hRpos).differentiableOn (𝕜 := ℂ)
      rw [Metric.eball_coe] at hdo
      exact fun x hx => hdo.differentiableAt (isOpen_ball.mem_nhds hx)
    have hfg : ∀ y, r < dist y w → dist y w < ρ w →
        f y = (2 * (π : ℂ) * Complex.I)⁻¹ • (∮ ζ in C(w, ρ w), (ζ - y)⁻¹ • f ζ)
          + -((2 * (π : ℂ) * Complex.I)⁻¹ • ∮ ζ in C(w, r), (ζ - y)⁻¹ • f ζ) := by
      intro y h1 h2
      have e := annulus_formula hr h1 h2 hfw
      rw [← sub_eq_add_neg, ← smul_sub, ← e, smul_smul,
        inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_smul]
    obtain ⟨φ, hφdef⟩ : ∃ φ : ℂ → E, ∀ z, φ z = if z ∈ ball w (ρ w)
        then (2 * (π : ℂ) * Complex.I)⁻¹ • ∮ ζ in C(w, ρ w), (ζ - z)⁻¹ • f ζ
        else f z - -((2 * (π : ℂ) * Complex.I)⁻¹ • ∮ ζ in C(w, r), (ζ - z)⁻¹ • f ζ) :=
      ⟨_, fun _ => rfl⟩
    have hφe : ∀ y, r < dist y w →
        φ y = f y - -((2 * (π : ℂ) * Complex.I)⁻¹ • ∮ ζ in C(w, r), (ζ - y)⁻¹ • f ζ) := by
      intro y hy
      by_cases hyb : y ∈ ball w (ρ w)
      · rw [hφdef, if_pos hyb]
        rw [eq_sub_iff_add_eq]
        exact (hfg y hy (mem_ball.mp hyb)).symm
      · rw [hφdef, if_neg hyb]
    have hφd : ∀ x ∈ ball c M, x ∉ F' → DifferentiableAt ℂ φ x := by
      intro x hx hxF
      by_cases hxb : x ∈ ball w (ρ w)
      · refine (hgd x hxb).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ball.mem_nhds hxb] with y hy
        rw [hφdef, if_pos hy]
      · have hxr : r < dist x w :=
          hrρ.trans_le (not_lt.mp (fun h => hxb (mem_ball.mpr h)))
        have hxw : x ≠ w := by
          rintro rfl
          rw [dist_self] at hxr
          linarith
        have hfx : DifferentiableAt ℂ f x :=
          hf x hx (by simp [Finset.mem_insert, hxw, hxF])
        refine (hfx.sub (hhd x hxr.ne')).congr_of_eventuallyEq ?_
        have hnh : {y | r < dist y w} ∈ 𝓝 x :=
          (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hxr
        filter_upwards [hnh] with y hy using hφe y hy
    have ihφ := ih φ (fun t ht hm => hγF t ht (Finset.mem_insert_of_mem hm)) hφd
      (fun w' hw' => by
        obtain ⟨a, b, c'⟩ := hρ w' (Finset.mem_insert_of_mem hw')
        exact ⟨a, b, fun w'' hw'' => c' w'' (Finset.mem_insert_of_mem hw'')⟩)
    have hγfar : ∀ t ∈ Icc (0 : ℝ) 1, r < dist (γ t) w :=
      fun t ht => hfarZ _ (Or.inl (mem_image_of_mem γ ht))
    have hsplit : contourIntegral γ f = contourIntegral γ φ + contourIntegral γ
        (fun z => -((2 * (π : ℂ) * Complex.I)⁻¹ • ∮ ζ in C(w, r), (ζ - z)⁻¹ • f ζ)) := by
      unfold contourIntegral
      rw [← intervalIntegral.integral_add]
      · refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le zero_le_one] at ht
        simp only
        rw [hφe _ (hγfar t ht), ← smul_add]
        congr 1
        abel
      · exact intervalIntegrable_curve hγ fun t ht => (hφd _ (hK t ht)
          (fun hm => hγF t ht (Finset.mem_insert_of_mem hm))).continuousAt
      · exact intervalIntegrable_curve hγ fun t ht => (hhd _ (hγfar t ht).ne').continuousAt
    have hh_int : contourIntegral γ
        (fun z => -((2 * (π : ℂ) * Complex.I)⁻¹ • ∮ ζ in C(w, r), (ζ - z)⁻¹ • f ζ))
        = ((2 * (π : ℂ) * Complex.I)⁻¹ * contourIntegral γ (fun z => (z - w)⁻¹)) •
          ∮ ζ in C(w, ρ w), f ζ := by
      have h1 := contourIntegral_cauchyOuter hγ hcl hr (hfs r hr hrρ.le) hγfar
      have h2 : (∮ ζ in C(w, r), f ζ) = ∮ ζ in C(w, ρ w), f ζ := by
        symm
        apply Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hr hrρ.le
          countable_empty
        · intro x hx
          refine (hfw x hx.1 ?_).continuousAt.continuousWithinAt
          rintro rfl
          exact hx.2 (mem_ball_self hr)
        · intro x hx
          refine hfw x (ball_subset_closedBall hx.1.1) ?_
          rintro rfl
          exact hx.1.2 (mem_closedBall_self hr.le)
      have h3 : contourIntegral γ
          (fun z => -((2 * (π : ℂ) * Complex.I)⁻¹ • ∮ ζ in C(w, r), (ζ - z)⁻¹ • f ζ))
          = -((2 * (π : ℂ) * Complex.I)⁻¹ •
            contourIntegral γ (fun z => ∮ ζ in C(w, r), (ζ - z)⁻¹ • f ζ)) := by
        unfold contourIntegral
        simp only [smul_neg]
        rw [intervalIntegral.integral_neg]
        congr 1
        rw [← intervalIntegral.integral_smul]
        refine intervalIntegral.integral_congr fun t _ => ?_
        rw [smul_comm]
      rw [h3, h1, h2, smul_neg, neg_neg, smul_smul]
    have hsum : ∀ w' ∈ F', (∮ ζ in C(w', ρ w'), φ ζ) = ∮ ζ in C(w', ρ w'), f ζ := by
      intro w' hw'
      obtain ⟨a, b, c'⟩ := hρ w' (Finset.mem_insert_of_mem hw')
      have hfar' : ∀ y ∈ closedBall w' (ρ w'), r < dist y w := fun y hy =>
        hfarZ y (Or.inr (by
          simp only [mem_iUnion, exists_prop]
          exact ⟨w', hw', hy⟩))
      have hfc : ContinuousOn f (sphere w' (ρ w')) := by
        intro x hx
        have hxc : x ∈ closedBall w' (ρ w') := sphere_subset_closedBall hx
        refine (hf x (b hxc) ?_).continuousAt.continuousWithinAt
        intro hxF
        have e := c' x hxF hxc
        rw [e, mem_sphere, dist_self] at hx
        linarith
      have hhc : ContinuousOn
          (fun z => -((2 * (π : ℂ) * Complex.I)⁻¹ • ∮ ζ in C(w, r), (ζ - z)⁻¹ • f ζ))
          (closedBall w' (ρ w')) :=
        fun x hx => (hhd x (hfar' x hx).ne').continuousAt.continuousWithinAt
      rw [circleIntegral.integral_congr a.le
        (g := fun y => f y - -((2 * (π : ℂ) * Complex.I)⁻¹ •
          ∮ ζ in C(w, r), (ζ - y)⁻¹ • f ζ))
        (fun y hy => hφe y (hfar' y (sphere_subset_closedBall hy)))]
      rw [circleIntegral.integral_sub (hfc.circleIntegrable a.le)
        ((hhc.mono sphere_subset_closedBall).circleIntegrable a.le)]
      rw [Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable a.le
        countable_empty hhc
        (fun x hx => hhd x (hfar' x (ball_subset_closedBall hx.1)).ne'), sub_zero]
    rw [Finset.sum_insert hw, hsplit, ihφ, hh_int, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun w' hw' => by rw [hsum w' hw']

end residueFacts

section assembly

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem contour_eq_sum (T : H →ₗ.[ℂ] H) {γ : ℝ → ℂ} {S : Finset ℂ}
    (hS : (S : Set ℂ) ⊆ opSpectrum T) (hγ : Encircles γ (opSpectrum T) (S : Set ℂ))
    {M : ℝ} (hK : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball (0 : ℂ) M)
    (hSM : ∀ w ∈ S, w ∈ ball (0 : ℂ) M) (F : Finset ℂ)
    (hF : ∀ w, w ∈ F ↔ w ∈ opSpectrum T ∧ w ∈ ball (0 : ℂ) M) (ρ : ℂ → ℝ)
    (hρ : ∀ w ∈ F, 0 < ρ w ∧ closedBall w (ρ w) ⊆ ball (0 : ℂ) M ∧
      ∀ w' ∈ F, w' ∈ closedBall w (ρ w) → w' = w) :
    contourIntegral γ (resolvent T) = ∑ w ∈ S, ∮ ζ in C(w, ρ w), resolvent T ζ := by
  obtain ⟨h1, h2, h3, h4⟩ := hγ
  have e := residue_finite h1 h2 hK ρ F (resolvent T)
    (fun t ht hm => h3 t ht ((hF _).mp hm).1)
    (fun x hx hxF => differentiableAt_resolvent (fun hm => hxF ((hF x).mpr ⟨hm, hx⟩))) hρ
  rw [e]
  have hSF : S ⊆ F := fun w hw => (hF w).mpr ⟨hS hw, hSM w hw⟩
  refine (Finset.sum_subset hSF ?_).symm.trans ?_
  · intro w hwF hwS
    rw [h4 w ((hF w).mp hwF).1, if_neg (by exact_mod_cast hwS), mul_zero, zero_smul]
  · refine Finset.sum_congr rfl fun w hw => ?_
    rw [h4 w (hS hw), if_pos (by exact_mod_cast hw),
      inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_smul]

end assembly

end OMA.S_mo_220490_c2

theorem OMA.solution : type_of% @OMA.S_mo_220490_c2.main := by
  intro H _ _ _ T _ hdisc S hS γ δ hγ hδ
  have hb : Bornology.IsBounded
      (γ '' Icc (0 : ℝ) 1 ∪ ((S : Set ℂ) ∪ ⋃ μ ∈ S, δ μ '' Icc (0 : ℝ) 1)) := by
    refine ((isCompact_Icc.image hγ.1.continuous).isBounded).union
      (S.finite_toSet.isBounded.union ?_)
    exact (Bornology.isBounded_biUnion_finset S).mpr fun μ hμ =>
      (isCompact_Icc.image (hδ μ hμ).1.continuous).isBounded
  obtain ⟨M, hM⟩ := hb.subset_ball (0 : ℂ)
  have hfin : (OMA.S_mo_220490_c2.opSpectrum T ∩ ball (0 : ℂ) M).Finite := by
    by_contra hinf
    obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
      (isCompact_closedBall (0 : ℂ) M) (inter_subset_right.trans ball_subset_closedBall)
    rw [accPt_iff_nhds] at hx
    have hxσ : x ∈ OMA.S_mo_220490_c2.opSpectrum T := by
      rw [← (OMA.S_mo_220490_c2.isClosed_opSpectrum T).closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨y, ⟨hy1, hy2⟩, -⟩ := hx (ball x ε) (ball_mem_nhds x hε)
      exact ⟨y, hy2.1, by rw [dist_comm]; exact hy1⟩
    obtain ⟨ε, hε, hiso⟩ := hdisc x hxσ
    obtain ⟨y, ⟨hy1, hy2⟩, hne⟩ := hx (ball x ε) (ball_mem_nhds x hε)
    exact hne (hiso y hy2.1 hy1)
  have hF : ∀ w, w ∈ hfin.toFinset ↔
      w ∈ OMA.S_mo_220490_c2.opSpectrum T ∧ w ∈ ball (0 : ℂ) M := fun w => by
    rw [Set.Finite.mem_toFinset]
    exact Iff.rfl
  have hex : ∀ w : ℂ, ∃ ρ : ℝ, w ∈ hfin.toFinset →
      (0 < ρ ∧ closedBall w ρ ⊆ ball (0 : ℂ) M ∧
        ∀ w' ∈ hfin.toFinset, w' ∈ closedBall w ρ → w' = w) := by
    intro w
    by_cases hw : w ∈ hfin.toFinset
    · obtain ⟨hwσ, hwB⟩ := (hF w).mp hw
      obtain ⟨ε, hε, hiso⟩ := hdisc w hwσ
      obtain ⟨ε', hε', hsub⟩ := Metric.isOpen_iff.mp isOpen_ball w hwB
      refine ⟨min (ε / 2) (ε' / 2), fun _ =>
        ⟨lt_min (half_pos hε) (half_pos hε'), ?_, ?_⟩⟩
      · exact (closedBall_subset_ball
          ((min_le_right _ _).trans_lt (half_lt_self hε'))).trans hsub
      · intro w' hw' hmem
        exact hiso w' ((hF w').mp hw').1 ((mem_closedBall.mp hmem).trans_lt
          ((min_le_left _ _).trans_lt (half_lt_self hε)))
    · exact ⟨0, fun h => absurd h hw⟩
  choose ρ hρ using hex
  have e1 := OMA.S_mo_220490_c2.contour_eq_sum T hS hγ
    (fun t ht => hM (Or.inl (mem_image_of_mem γ ht)))
    (fun w hw => hM (Or.inr (Or.inl hw))) hfin.toFinset hF ρ hρ
  have e2 : ∀ μ ∈ S, OMA.S_mo_220490_c2.contourIntegral (δ μ)
      (OMA.S_mo_220490_c2.resolvent T) = ∮ ζ in C(μ, ρ μ), OMA.S_mo_220490_c2.resolvent T ζ := by
    intro μ hμ
    have e3 := OMA.S_mo_220490_c2.contour_eq_sum T (S := {μ}) (γ := δ μ)
      (by simpa using hS hμ) (by simpa using hδ μ hμ)
      (fun t ht => hM (Or.inr (Or.inr (by
        simp only [mem_iUnion, exists_prop]
        exact ⟨μ, hμ, mem_image_of_mem _ ht⟩))))
      (by simpa using hM (Or.inr (Or.inl hμ))) hfin.toFinset hF ρ hρ
    simpa using e3
  unfold OMA.S_mo_220490_c2.spectralProjection
  rw [e1, Finset.smul_sum]
  exact Finset.sum_congr rfl fun μ hμ => by rw [e2 μ hμ]
