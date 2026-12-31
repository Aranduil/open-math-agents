import OMAStatements.S_mo_369029_c2
import Mathlib

namespace OMA.P_mo_369029_c2

open MeasureTheory Set Filter Topology OMA.S_mo_369029_c2

lemma norm_grad {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient f y‖ = ‖fderiv ℝ f y‖ := by
  simp [gradient]

lemma profile (d : ℕ) (hd : 0 < d) : ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) g ∧ (∀ y, 1 < ‖y‖ → g y = 0) ∧ ‖fderiv ℝ g 0‖ = 1 ∧
      ∃ C : ℝ, ∀ y, ‖fderiv ℝ g y‖ ≤ C := by
  let β : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1/2, 1, by norm_num, by norm_num⟩
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun y => β y * innerSL ℝ e y) :=
    β.contDiff.mul (innerSL ℝ e).contDiff
  have hz : ∀ y, 1 < ‖y‖ → β y * innerSL ℝ e y = 0 := by
    intro y hy
    rw [β.zero_of_le_dist (by simpa [β] using hy.le), zero_mul]
  have hc : HasCompactSupport (fun y => β y * innerSL ℝ e y) := β.hasCompactSupport.mul_right
  refine ⟨_, hg, hz, ?_, ?_⟩
  · have h1 : (fun y => β y * innerSL ℝ e y) =ᶠ[𝓝 0] innerSL ℝ e := by
      filter_upwards [β.eventuallyEq_one] with y hy
      simp [hy]
    rw [h1.fderiv_eq, ContinuousLinearMap.fderiv, innerSL_apply_norm, he]
  · exact (hc.fderiv ℝ).exists_bound_of_continuous (hg.continuous_fderiv (by simp))

lemma partA (d : ℕ) (hd : 0 < d) (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsOpen Ω)
    (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ Ω) (M : ℝ) :
    ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω ∧
          M * Real.sqrt (∫ y in Ω, ‖gradient f y‖ ^ 2) < ‖gradient f x‖ := by
  obtain ⟨g, hg, hz, h1, C, hC⟩ := profile d hd
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ x hx
  set V := (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1)
  have hlim : Tendsto (fun ε : ℝ => |M| * Real.sqrt (C ^ 2 * (ε ^ d * V))) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous (fun ε : ℝ => |M| * Real.sqrt (C ^ 2 * (ε ^ d * V))) := by fun_prop
    have h := this.tendsto 0
    simp only [zero_pow hd.ne', zero_mul, mul_zero, Real.sqrt_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < r := nhdsWithin_le_nhds (gt_mem_nhds hr)
  have ev' : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, h2, h3, hε⟩ := ((hlim.eventually (gt_mem_nhds one_pos)).and (ev.and ev')).exists
  have hball : Metric.closedBall x ε ⊆ Ω := (Metric.closedBall_subset_ball h3).trans hrΩ
  let f := fun y => ε * g (ε⁻¹ • (y - x))
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := by fun_prop
  have hts : tsupport f ⊆ Metric.closedBall x ε := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro y hy
    by_contra hn
    apply hy
    have : 1 < ‖ε⁻¹ • (y - x)‖ := by
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hn
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hε.le, inv_mul_eq_div, one_lt_div hε]
      exact hn
    simp [f, hz _ this]
  have hd' : ∀ y, fderiv ℝ f y = fderiv ℝ g (ε⁻¹ • (y - x)) := by
    intro y
    have hG : HasFDerivAt g (fderiv ℝ g (ε⁻¹ • (y - x))) (ε⁻¹ • (y - x)) :=
      (hg.differentiable (by simp) _).hasFDerivAt
    have hL : HasFDerivAt (fun y => ε⁻¹ • (y - x))
        (ε⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) y :=
      ((hasFDerivAt_id y).sub_const x).const_smul ε⁻¹
    have := (hG.comp y hL).const_mul ε
    have e : fderiv ℝ f y = _ := this.fderiv
    rw [e]
    ext v
    simp [hε.ne']
  refine ⟨f, hf, HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x ε)
    (subset_closure.trans hts), hts.trans hball, ?_⟩
  have hx1 : ‖gradient f x‖ = 1 := by rw [norm_grad, hd']; simpa using h1
  rw [hx1]
  have hI : ∫ y in Ω, ‖gradient f y‖ ^ 2 ≤ C ^ 2 * (ε ^ d * V) := by
    have e1 : ∫ y in Ω, ‖gradient f y‖ ^ 2 = ∫ y in Metric.closedBall x ε, ‖gradient f y‖ ^ 2 := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet hball ?_
      intro y hy
      have : fderiv ℝ f y = 0 := by
        by_contra hne
        exact hy.2 (hts (support_fderiv_subset ℝ hne))
      rw [norm_grad, this]; simp
    have e2 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Metric.closedBall x ε)
      (f := fun y => ‖gradient f y‖ ^ 2) (C := C ^ 2) measure_closedBall_lt_top (by
        intro y _
        rw [norm_grad, hd', norm_pow, norm_norm]
        exact pow_le_pow_left₀ (norm_nonneg _) (hC _) 2)
    have e3 : (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall x ε)
        = ε ^ d * V := by
      rw [Measure.addHaar_real_closedBall _ _ hε.le]; simp [V]
    rw [e1, ← e3]
    exact (le_abs_self _).trans e2
  have h5 := Real.sqrt_le_sqrt hI
  have h6 := mul_le_mul_of_nonneg_left h5 (abs_nonneg M)
  have h7 := mul_le_mul_of_nonneg_right (le_abs_self M)
    (Real.sqrt_nonneg (∫ y in Ω, ‖gradient f y‖ ^ 2))
  exact (h7.trans h6).trans_lt h2

lemma key (Ω : Set ℝ) (hΩ : IsOpen Ω) (a l x : ℝ) (hl : 0 < l) (hI : Icc a (a + l) ⊆ Ω)
    (hx : x ∈ Icc a (a + l)) (f f' f'' : ℝ → ℝ) (h : IsH2 Ω f f' f'') :
    |f' x| ^ 2 ≤ Real.sqrt (2 / l + 2 * l) ^ 2 *
      ((∫ y in Ω, |f' y| ^ 2) + ∫ y in Ω, |f'' y| ^ 2) := by
  have hm : volume.restrict (Icc a (a + l)) ≤ volume.restrict Ω := Measure.restrict_mono hI le_rfl
  have i1 : IntegrableOn (fun y => |f' y| ^ 2) Ω := by simpa [IntegrableOn] using h.memLp'.integrable_sq
  have i2 : IntegrableOn (fun y => |f'' y| ^ 2) Ω := by simpa [IntegrableOn] using h.memLp''.integrable_sq
  have i3 : IntegrableOn (fun y => |f'' y|) (Icc a (a + l)) :=
    ((h.memLp''.mono_measure hm).integrable (by norm_num)).abs
  set A := ∫ y in Ω, |f' y| ^ 2
  set B := ∫ y in Ω, |f'' y| ^ 2
  set J := ∫ y in Icc a (a + l), |f'' y|
  have hvol : volume.real (Icc a (a + l)) = l := by simp [hl.le]
  have jA : ∫ y in Icc a (a + l), |f' y| ^ 2 ≤ A :=
    setIntegral_mono_set i1 (Eventually.of_forall fun y => by positivity) hI.eventuallyLE
  have jB : ∫ y in Icc a (a + l), |f'' y| ^ 2 ≤ B :=
    setIntegral_mono_set i2 (Eventually.of_forall fun y => by positivity) hI.eventuallyLE
  -- Cauchy-Schwarz, from the integral of `(|f''| - J / l)^2`
  have hJ : J ^ 2 ≤ l * B := by
    have q : 0 ≤ ∫ y in Icc a (a + l), (|f'' y| - J / l) ^ 2 :=
      integral_nonneg fun y => by positivity
    have q2 : ∫ y in Icc a (a + l), (|f'' y| - J / l) ^ 2 =
        (∫ y in Icc a (a + l), |f'' y| ^ 2) - 2 * (J / l) * J + l * (J / l) ^ 2 := by
      have : ∀ y, (|f'' y| - J / l) ^ 2 = |f'' y| ^ 2 - 2 * (J / l) * |f'' y| + (J / l) ^ 2 :=
        fun y => by ring
      simp_rw [this]
      rw [integral_add, integral_sub, integral_const_mul, setIntegral_const, hvol, smul_eq_mul]
      · exact i2.mono_set hI
      · exact i3.const_mul _
      · exact (i2.mono_set hI).sub (i3.const_mul _)
      · exact integrableOn_const (by simp)
    have q3 : (∫ y in Icc a (a + l), |f'' y| ^ 2) - 2 * (J / l) * J + l * (J / l) ^ 2
        = (∫ y in Icc a (a + l), |f'' y| ^ 2) - J ^ 2 / l := by
      field_simp; ring
    rw [q2, q3] at q
    have : J ^ 2 / l ≤ B := by linarith
    rw [div_le_iff₀ hl] at this
    linarith
  have hp : ∀ y ∈ Icc a (a + l), |f' x| ^ 2 ≤ 2 * |f' y| ^ 2 + 2 * (l * B) := by
    intro y hy
    have hs : uIcc x y ⊆ Icc a (a + l) := (ordConnected_Icc).uIcc_subset hx hy
    have e := h.integral_eq x (hI hx) y (hI hy) (hs.trans hI)
    have b : |f' y - f' x| ≤ J := by
      rw [e]
      refine (intervalIntegral.norm_integral_le_integral_norm_uIoc (f := f'') (μ := volume)).trans ?_
      exact setIntegral_mono_set i3 (Eventually.of_forall fun y => abs_nonneg _)
        (uIoc_subset_uIcc.trans hs).eventuallyLE
    have b2 : (f' y - f' x) ^ 2 ≤ J ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) b 2
    rw [sq_abs, sq_abs]
    nlinarith [sq_nonneg (2 * f' y - f' x)]
  have i4 : IntegrableOn (fun y => 2 * |f' y| ^ 2) (Icc a (a + l)) := (i1.mono_set hI).const_mul 2
  have i5 : IntegrableOn (fun _ : ℝ => 2 * (l * B)) (Icc a (a + l)) := integrableOn_const (by simp)
  have i6 : IntegrableOn (fun y => 2 * |f' y| ^ 2 + 2 * (l * B)) (Icc a (a + l)) := by
    unfold IntegrableOn at i4 i5 ⊢
    exact i4.add i5
  have hint : l * |f' x| ^ 2 ≤ 2 * A + l * (2 * (l * B)) := by
    have m := setIntegral_mono_on (μ := volume) (s := Icc a (a + l))
      (f := fun _ => |f' x| ^ 2) (g := fun y => 2 * |f' y| ^ 2 + 2 * (l * B))
      (integrableOn_const (by simp))
      i6 measurableSet_Icc hp
    rw [integral_add i4 i5,
      integral_const_mul, setIntegral_const, setIntegral_const, hvol, smul_eq_mul, smul_eq_mul] at m
    linarith
  have hA : 0 ≤ A := integral_nonneg fun y => by positivity
  have hB : 0 ≤ B := integral_nonneg fun y => by positivity
  rw [Real.sq_sqrt (by positivity)]
  have : |f' x| ^ 2 ≤ 2 / l * A + 2 * l * B := by
    have : |f' x| ^ 2 ≤ (2 * A + l * (2 * (l * B))) / l := by
      rw [le_div_iff₀ hl]; linarith
    refine this.trans (le_of_eq ?_)
    field_simp
  have p1 : 0 ≤ 2 / l * B := by positivity
  have p2 : 0 ≤ 2 * l * A := by positivity
  nlinarith

end OMA.P_mo_369029_c2

open OMA.P_mo_369029_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_369029_c2.main := by
  refine ⟨partA, ?_, ?_⟩
  · intro Ω hΩ x hx
    obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ x hx
    refine ⟨Real.sqrt (2 / (r / 2) + 2 * (r / 2)), by positivity, fun f f' f'' h => ?_⟩
    refine key Ω hΩ x (r / 2) x (by positivity) (fun y hy => hrΩ ?_)
      ⟨le_rfl, by linarith⟩ f f' f'' h
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  · rintro Ω hΩ hc ⟨p, hp⟩
    obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ p hp
    have hq : p + r / 2 ∈ Ω := hrΩ (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    refine ⟨Real.sqrt (2 / (r / 4) + 2 * (r / 4)), by positivity, fun f f' f'' h x hx => ?_⟩
    rcases le_total x (p + r / 4) with hxp | hxp
    · refine key Ω hΩ x (r / 4) x (by positivity) (fun y hy => hc.out hx hq ⟨hy.1, ?_⟩)
        ⟨le_rfl, by linarith⟩ f f' f'' h
      linarith [hy.2]
    · refine key Ω hΩ (x - r / 4) (r / 4) x (by positivity) (fun y hy => hc.out hp hx ⟨?_, ?_⟩)
        ⟨by linarith, by linarith⟩ f f' f'' h
      · linarith [hy.1]
      · linarith [hy.2]
