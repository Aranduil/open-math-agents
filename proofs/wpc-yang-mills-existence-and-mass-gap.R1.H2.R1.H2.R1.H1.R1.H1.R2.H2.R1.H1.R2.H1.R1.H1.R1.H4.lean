import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1

-- Step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1.H4: hypothesis H4 of reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1
-- Credit: @vince-gonzalez

/-!
# The Ward identity at real times from the Euclidean stress tensor

1. Relabelling and adding windows gives the Euclidean identity around any group of points
   (`ward_group`). Slab windows of growing radius turn it into a difference of two charges at
   different times; the decay removes the sides (`slab`).
2. On the segment `t w + i h` the slab identity holds for `w = i r` after rescaling the time of
   the charge (`slab_imag`). Both sides are holomorphic in `w`, so it holds at `w = 1`
   (`slab_complex`).
3. A power bound in the height for a function and its derivatives in the times gives a bound
   which is uniform down to height zero (`uniform_core`, `tube_uniform`). A spatial cutoff is not
   seen by these derivatives, so the error of the window is uniformly small (`window_error`) and
   the limits in the window and in the height can be exchanged (`window_limit`).
4. The same uniform bound and Taylor's formula differentiate the boundary value of a translated
   word (`shift_limit`). The boundary limit gives the statement for words (`ward_limit`).
-/

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff

noncomputable section

namespace OMA.YMLimitIdentity

/-- The part of the properties of a hierarchy which is used. -/
structure Props {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (order : ℕ → ℕ) : Prop where
  reconstruction : T.Reconstructed

section calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The integral of a derivative of a compactly supported function vanishes. -/
lemma integral_deriv_zero (μ : Measure E) [μ.IsAddHaarMeasure] {F : E → ℂ}
    (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) (v : E) : ∫ x, fderiv ℝ F x v ∂μ = 0 := by
  have hd : Continuous fun x => fderiv ℝ F x v :=
    (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc : HasCompactSupport fun x => fderiv ℝ F x v := hc.fderiv_apply (𝕜 := ℝ) v
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (𝕜 := ℂ)
    (f := fun _ : E => (1 : ℂ)) (g := F) (v := v) (by simp)
    (by simpa using hd.integrable_of_hasCompactSupport hdc)
    (by simpa using hF.continuous.integrable_of_hasCompactSupport hc)
    (by fun_prop) (fun x _ => hF.differentiable (by simp) x)
  simpa using h

/-- A test function times a function which is smooth near its support. -/
lemma smooth_mul {G f : E → ℂ} {U : Set E} (hU : IsOpen U) (hG : ContDiff ℝ ∞ G)
    (hs : tsupport G ⊆ U) (hf : ContDiffOn ℝ ∞ f U) : ContDiff ℝ ∞ fun x => G x * f x := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ U
  · exact hG.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hx))
  · have h0 : (fun x => G x * f x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hs h)] with y hy
      rw [hy]
      simp
    exact contDiffAt_const.congr_of_eventuallyEq h0

/-- Integration by parts against a function which is smooth near the support of the test. -/
lemma by_parts (μ : Measure E) [μ.IsAddHaarMeasure] {G f : E → ℂ} {U : Set E} (hU : IsOpen U)
    (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G) (hs : tsupport G ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) (v : E) :
    Integrable (fun x => fderiv ℝ G x v * f x) μ ∧ Integrable (fun x => G x * fderiv ℝ f x v) μ ∧
    ∫ x, fderiv ℝ G x v * f x ∂μ = -∫ x, G x * fderiv ℝ f x v ∂μ := by
  have hG' : ContDiff ℝ ∞ fun x => fderiv ℝ G x v :=
    (hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hc' : HasCompactSupport fun x => fderiv ℝ G x v := hc.fderiv_apply (𝕜 := ℝ) v
  have hs' : tsupport (fun x => fderiv ℝ G x v) ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ v).trans hs
  have hf' : ContDiffOn ℝ ∞ (fun x => fderiv ℝ f x v) U :=
    (hf.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const
  have i1 : Integrable (fun x => fderiv ℝ G x v * f x) μ :=
    (smooth_mul hU hG' hs' hf).continuous.integrable_of_hasCompactSupport hc'.mul_right
  have i2 : Integrable (fun x => G x * fderiv ℝ f x v) μ :=
    (smooth_mul hU hG hs hf').continuous.integrable_of_hasCompactSupport hc.mul_right
  refine ⟨i1, i2, ?_⟩
  have h := integral_deriv_zero μ (smooth_mul hU hG hs hf) hc.mul_right v
  have e : ∀ x, fderiv ℝ (fun x => G x * f x) x v =
      fderiv ℝ G x v * f x + G x * fderiv ℝ f x v := by
    intro x
    by_cases hx : x ∈ U
    · rw [fderiv_fun_mul (hG.differentiable (by simp) x)
        ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    · have hn := notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hs h)
      have h0 : (fun x => G x * f x) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hn] with y hy
        rw [hy]
        simp
      rw [h0.fderiv_eq, hn.fderiv_eq, hn.eq_of_nhds]
      simp
  simp_rw [e] at h
  rw [integral_add i1 i2] at h
  exact eq_neg_of_add_eq_zero_left h

end calculus

lemma partial_sub {χ φ : Spacetime → ℝ} (hχ : ContDiff ℝ ∞ χ) (hφ : ContDiff ℝ ∞ φ) (a : Axis)
    (y : Spacetime) : Maxwell.partialD a (fun y => χ y - φ y) y =
      Maxwell.partialD a χ y - Maxwell.partialD a φ y := by
  unfold Maxwell.partialD
  rw [fderiv_fun_sub (hχ.differentiable (by simp) y) (hφ.differentiable (by simp) y)]
  rfl

/-- A translation window exists around the first of finitely many distinct points. -/
lemma exists_window {n : ℕ} (x : Points (n + 1)) (hx : x ∈ WilsonFamily.separated (n + 1)) :
    ∃ χ, TranslationWindow x χ := by
  have hx : ∀ i : Fin n, x i.succ ≠ x 0 := fun i h => (Fin.succ_ne_zero i) (hx h)
  have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i : Fin n, r < dist (x i.succ) (x 0) := by
    refine eventually_all.2 fun i => ?_
    exact mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (dist_pos.2 (hx i)))
  obtain ⟨r, hr, hr0⟩ := (h1.and self_mem_nhdsWithin).exists
  have hr0 : 0 < r := hr0
  let b : ContDiffBump (x 0) := ⟨r / 2, r, by positivity, by linarith⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, b.eventuallyEq_one, fun i hi => ?_⟩
  rw [b.tsupport_eq] at hi
  exact absurd (mem_closedBall.1 hi) (not_le.2 (hr i))

section
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- The Euclidean translation identity along the first axis. -/
def EuclidWard (s : Axis → Axis → T.Field 4) : Prop :=
  ∀ (n : ℕ) (f : Fin (n + 1) → T.Tag) (x : Points (n + 1)),
    x ∈ WilsonFamily.separated (n + 1) → ∀ χ : Spacetime → ℝ, TranslationWindow x χ →
      -∑ a, ∫ y, ((Maxwell.partialD a χ y : ℝ) : ℂ) *
        stressCorrelation T (some T.selected) s f x a 0 y =
      fderiv ℝ (T.correlation (some T.selected) f) x (PiLp.single 2 0 (EuclideanSpace.single 0 1))

/-- Points away from finitely many given ones. -/
def away {n : ℕ} (x : Points n) : Set Spacetime := {y | ∀ i, y ≠ x i}

lemma away_open {n : ℕ} (x : Points n) : IsOpen (away x) := by
  have : away x = ⋂ i, {y | y ≠ x i} := by ext; simp [away]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_ne

lemma cons_separated {n : ℕ} {x : Points n} (hx : x ∈ WilsonFamily.separated n) {y : Spacetime}
    (hy : y ∈ away x) :
    (WithLp.toLp 2 (Fin.cons y x.ofLp) : Points (n + 1)) ∈ WilsonFamily.separated (n + 1) := by
  change Function.Injective (Fin.cons y x.ofLp : Fin (n + 1) → Spacetime)
  refine Fin.cons_injective_iff.2 ⟨?_, hx⟩
  rintro ⟨i, hi⟩
  exact hy i hi.symm

lemma stress_smooth {order : ℕ → ℕ} (hp : Props T order) (s : Axis → Axis → T.Field 4)
    {n : ℕ} (f : Fin (n + 1) → T.Tag) {x : Points (n + 1)}
    (hx : x ∈ WilsonFamily.separated (n + 1)) (a b : Axis) :
    ContDiffOn ℝ ∞ (stressCorrelation T (some T.selected) s f x a b) (away x) := by
  refine (hp.reconstruction.smooth (some T.selected) (Fin.cons ⟨4, s a b⟩ f)).comp
    (ContDiff.contDiffOn ?_) fun y hy => cons_separated hx hy
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (n + 1 + 1) => Spacetime).symm.contDiff.comp
    (contDiff_pi.2 fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [Fin.cons_zero]
    exact contDiff_id
  · simpa using contDiff_const

/-- Smeared Euclidean conservation away from the other points. -/
theorem euclid_smeared {order : ℕ → ℕ} (hp : Props T order) {s : Axis → Axis → T.Field 4}
    (hw : EuclidWard T s) {n : ℕ} (f : Fin (n + 1) → T.Tag) {x : Points (n + 1)}
    (hx : x ∈ WilsonFamily.separated (n + 1)) {φ : Spacetime → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφ' : HasCompactSupport φ) (hφx : tsupport φ ⊆ away x) :
    ∑ a, ∫ y, ((Maxwell.partialD a φ y : ℝ) : ℂ) *
      stressCorrelation T (some T.selected) s f x a 0 y = 0 := by
  obtain ⟨χ, hχ⟩ := exists_window x hx
  have hφi : ∀ i, x i ∉ tsupport φ := fun i h => hφx h i rfl
  have hχ2 : TranslationWindow x (fun y => χ y - φ y) := by
    refine ⟨hχ.1.sub hφ, hχ.2.1.sub hφ', ?_, fun i hi => ?_⟩
    · filter_upwards [hχ.2.2.1, notMem_tsupport_iff_eventuallyEq.1 (hφi 0)] with y h1 h2
      rw [h1, h2]
      simp
    · rcases tsupport_sub χ φ hi with h | h
      · exact hχ.2.2.2 i h
      · exact hφi i.succ h
  -- derivatives of windows are supported away from all points
  have hint : ∀ {χ : Spacetime → ℝ}, TranslationWindow x χ → ∀ a, Integrable fun y =>
      ((Maxwell.partialD a χ y : ℝ) : ℂ) *
        stressCorrelation T (some T.selected) s f x a 0 y := by
    intro χ hχ a
    have h1 : ContDiff ℝ ∞ fun y => ((Maxwell.partialD a χ y : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp
        ((hχ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
    have h2 : HasCompactSupport fun y => ((Maxwell.partialD a χ y : ℝ) : ℂ) :=
      (hχ.2.1.fderiv_apply (𝕜 := ℝ) _).comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
    have h3 : tsupport (fun y => ((Maxwell.partialD a χ y : ℝ) : ℂ)) ⊆ away x := by
      intro y hy i hi
      subst hi
      revert hy
      refine Fin.cases ?_ (fun i => ?_) i
      · refine notMem_tsupport_iff_eventuallyEq.2 ?_
        filter_upwards [hχ.2.2.1.eventuallyEq_nhds] with y hy
        simp [Maxwell.partialD, hy.fderiv_eq]
      · refine notMem_tsupport_iff_eventuallyEq.2 ?_
        filter_upwards [(notMem_tsupport_iff_eventuallyEq.1 (hχ.2.2.2 i)).eventuallyEq_nhds]
          with y hy
        simp [Maxwell.partialD, hy.fderiv_eq]
    exact (smooth_mul (away_open x) h1 h3
      (stress_smooth T hp s f hx a 0)).continuous.integrable_of_hasCompactSupport h2.mul_right
  have e := (hw n f x hx χ hχ).trans (hw n f x hx _ hχ2).symm
  have hd : ∀ a (y : Spacetime), ((Maxwell.partialD a φ y : ℝ) : ℂ) *
      stressCorrelation T (some T.selected) s f x a 0 y =
      ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T (some T.selected) s f x a 0 y -
      ((Maxwell.partialD a (fun y => χ y - φ y) y : ℝ) : ℂ) *
        stressCorrelation T (some T.selected) s f x a 0 y := by
    intro a y
    rw [partial_sub hχ.1 hφ]
    push_cast
    ring
  simp_rw [hd]
  rw [Finset.sum_congr rfl fun a _ => integral_sub (hint hχ a) (hint hχ2 a),
    Finset.sum_sub_distrib, neg_inj.1 e, sub_self]

/-- Pointwise Euclidean conservation away from the other points. -/
theorem euclid_pointwise {order : ℕ → ℕ} (hp : Props T order) {s : Axis → Axis → T.Field 4}
    (hw : EuclidWard T s) {n : ℕ} (f : Fin (n + 1) → T.Tag) {x : Points (n + 1)}
    (hx : x ∈ WilsonFamily.separated (n + 1)) {y : Spacetime} (hy : y ∈ away x) :
    ∑ a, fderiv ℝ (stressCorrelation T (some T.selected) s f x a 0) y
      (EuclideanSpace.single a 1) = 0 := by
  let S := fun a => stressCorrelation T (some T.selected) s f x a 0
  let D : Spacetime → ℂ := fun y => ∑ a, fderiv ℝ (S a) y (EuclideanSpace.single a 1)
  have hS : ∀ a, ContDiffOn ℝ ∞ (S a) (away x) := fun a => stress_smooth T hp s f hx a 0
  have hD : ContinuousOn D (away x) := by
    refine continuousOn_finsetSum _ fun a _ => ?_
    exact ((hS a).continuousOn_fderiv_of_isOpen (away_open x) (by simp)).clm_apply
      continuousOn_const
  have hae := (away_open x).ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) (f := D)
    (hD.locallyIntegrableOn (away_open x).measurableSet) (fun φ hφ hφ' hφx => by
      have h1 := euclid_smeared T hp hw f hx hφ hφ' hφx
      let G : Spacetime → ℂ := fun y => (φ y : ℂ)
      have hG : ContDiff ℝ ∞ G := Complex.ofRealCLM.contDiff.comp hφ
      have hG' : HasCompactSupport G := hφ'.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
      have hGx : tsupport G ⊆ away x :=
        (tsupport_comp_subset (g := fun r : ℝ => (r : ℂ)) (by simp) φ).trans hφx
      have hdG : ∀ a y, fderiv ℝ G y (EuclideanSpace.single a 1) =
          ((Maxwell.partialD a φ y : ℝ) : ℂ) := by
        intro a y
        have := (Complex.ofRealCLM.hasFDerivAt.comp y
          (hφ.differentiable (by simp) y).hasFDerivAt).fderiv
        change fderiv ℝ G y = _ at this
        rw [this]
        rfl
      have hb := fun a => by_parts volume (away_open x) hG hG' hGx (hS a)
        (EuclideanSpace.single a 1)
      have h2 : ∀ y, φ y • D y = ∑ a, G y * fderiv ℝ (S a) y (EuclideanSpace.single a 1) := by
        intro y
        simp only [D, G, Complex.real_smul, Finset.mul_sum]
      simp_rw [h2]
      rw [integral_finsetSum _ fun a _ => (hb a).2.1]
      have h3 : ∀ a, ∫ y, G y * fderiv ℝ (S a) y (EuclideanSpace.single a 1) =
          -∫ y, ((Maxwell.partialD a φ y : ℝ) : ℂ) * S a y := by
        intro a
        have := (hb a).2.2
        simp_rw [hdG] at this
        rw [this, neg_neg]
      simp_rw [h3]
      rw [Finset.sum_neg_distrib, h1, neg_zero])
  have h0 : D =ᵐ[volume.restrict (away x)] fun _ => 0 :=
    (ae_restrict_iff' (away_open x).measurableSet).2 hae
  exact Measure.eqOn_open_of_ae_eq h0 (away_open x) hD continuousOn_const hy

end

section strip
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

lemma meas_deriv {K : ℂ → X → ℂ} {p e : ℂ} (he : e ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hd : ∀ᵐ x ∂ν, DifferentiableAt ℂ (fun w => K w x) p)
    (hm : ∀ t : ℝ, |t| < ε → AEStronglyMeasurable (K (p + t * e)) ν) :
    AEStronglyMeasurable (fun x => deriv (fun w => K w x) p) ν := by
  let u : ℕ → ℝ := fun k => ε / (k + 2)
  have hu0 : ∀ k, 0 < u k := fun k => by positivity
  have hu : ∀ k, |u k| < ε := by
    intro k
    rw [abs_of_pos (hu0 k), div_lt_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hut : Tendsto u atTop (𝓝 0) := by
    refine Tendsto.div_atTop tendsto_const_nhds ?_
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h0 : AEStronglyMeasurable (K p) ν := by simpa using hm 0 (by simpa using hε)
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun k x => ((u k : ℂ) * e)⁻¹ * (K (p + u k * e) x - K p x))
    (fun k => ((hm _ (hu k)).sub h0).const_mul _) ?_
  filter_upwards [hd] with x hx
  have h1 := hx.hasDerivAt.tendsto_slope_zero
  have h2 : Tendsto (fun k => (u k : ℂ) * e) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
    · have : Tendsto (fun k => ((u k : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).comp hut
      simpa using this.mul_const e
    · exact mul_ne_zero (by exact_mod_cast (hu0 k).ne') he
  exact h1.comp h2

/-- Measurability along a short segment spreads to every disc of holomorphy. -/
lemma meas_disc {K : ℂ → X → ℂ} {c e : ℂ} (he : e ≠ 0) (hen : ‖e‖ = 1) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hd : ∀ᵐ x ∂ν, DifferentiableOn ℂ (fun w => K w x) (ball c δ))
    (hm : ∀ t : ℝ, |t| < ε → AEStronglyMeasurable (K (c + t * e)) ν) :
    ∀ w ∈ ball c δ, AEStronglyMeasurable (K w) ν := by
  let ε' := min ε δ
  have hε' : 0 < ε' := lt_min hε hδ
  have hin : ∀ t : ℝ, |t| < ε' → c + t * e ∈ ball c δ := by
    intro t ht
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, hen, mul_one, Complex.norm_real]
    exact ht.trans_le (min_le_right _ _)
  have hit : ∀ n : ℕ, ∀ t : ℝ, |t| < ε' →
      AEStronglyMeasurable (fun x => iteratedDeriv n (fun w => K w x) (c + t * e)) ν := by
    intro n
    induction n with
    | zero =>
      intro t ht
      simpa using hm t (ht.trans_le (min_le_left _ _))
    | succ n ih =>
      intro t ht
      simp_rw [iteratedDeriv_succ]
      refine meas_deriv (K := fun w x => iteratedDeriv n (fun w => K w x) w) he
        (sub_pos.2 ht) ?_ fun s hs => ?_
      · filter_upwards [hd] with x hx
        have h1 : ContDiffOn ℂ ∞ (fun w => K w x) (ball c δ) := hx.contDiffOn isOpen_ball
        have h3 : ∀ n, DifferentiableOn ℂ (iteratedDeriv n fun w => K w x) (ball c δ) := by
          intro n
          induction n with
          | zero => simpa using hx
          | succ n ih =>
            rw [iteratedDeriv_succ]
            exact ih.deriv isOpen_ball
        exact (h3 n _ (hin t ht)).differentiableAt (isOpen_ball.mem_nhds (hin t ht))
      · have h1 : |t + s| < ε' := (abs_add_le _ _).trans_lt (by linarith)
        have h2 := ih (t + s) h1
        have h3 : c + ((t + s : ℝ) : ℂ) * e = c + t * e + s * e := by push_cast; ring
        rwa [h3] at h2
  intro w hw
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n x => ∑ k ∈ Finset.range n, (k.factorial : ℂ)⁻¹ • (w - c) ^ k •
      iteratedDeriv k (fun w => K w x) c)
    (fun n => ?_) ?_
  · refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
    have := hit k 0 (by simpa using hε')
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
    exact (this.const_smul ((w - c) ^ k)).const_smul ((k.factorial : ℂ)⁻¹)
  · filter_upwards [hd] with x hx
    exact (Complex.hasSum_taylorSeries_on_ball hx hw).tendsto_sum_nat

/-- The horizontal strip around the real axis. -/
def strip (δ : ℝ) : Set ℂ := {w | |w.im| < δ}

lemma strip_open (δ : ℝ) : IsOpen (strip δ) :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

lemma strip_preconnected (δ : ℝ) : IsPreconnected (strip δ) := by
  have : strip δ = Complex.imLm ⁻¹' Ioo (-δ) δ := by
    ext w
    simp [strip, abs_lt]
  rw [this]
  exact ((convex_Ioo _ _).linear_preimage Complex.imLm).isPreconnected

lemma ball_strip {δ r : ℝ} : ball (r : ℂ) δ ⊆ strip δ := by
  intro w hw
  have h1 := Complex.abs_im_le_norm (w - r)
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at h1
  exact h1.trans_lt (by simpa [dist_eq_norm] using hw)

lemma meas_strip {K : ℂ → X → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ᵐ x ∂ν, DifferentiableOn ℂ (fun w => K w x) (strip δ))
    (hm : ∀ t : ℝ, |t| < δ → AEStronglyMeasurable (K (t * Complex.I)) ν) :
    ∀ w ∈ strip δ, AEStronglyMeasurable (K w) ν := by
  have h1 : ∀ n : ℕ, ∀ r : ℝ, |r| ≤ n * (δ / 2) →
      ∀ w ∈ ball (r : ℂ) δ, AEStronglyMeasurable (K w) ν := by
    intro n
    induction n with
    | zero =>
      intro r hr
      have hr0 : r = 0 := abs_nonpos_iff.1 (by simpa using hr)
      subst hr0
      refine meas_disc Complex.I_ne_zero (by simp) hδ hδ
        (hd.mono fun x hx => hx.mono ball_strip) fun t ht => ?_
      simpa using hm t ht
    | succ n ih =>
      intro r hr
      obtain ⟨r', hr', hrr⟩ : ∃ r' : ℝ, |r'| ≤ n * (δ / 2) ∧ |r - r'| ≤ δ / 2 := by
        push_cast at hr
        have hn : 0 ≤ (n : ℝ) * (δ / 2) := by positivity
        rcases le_total 0 r with h | h
        · rw [abs_of_nonneg h] at hr
          refine ⟨min r (n * (δ / 2)), ?_, ?_⟩
          · rw [abs_of_nonneg (le_min h hn)]
            exact min_le_right _ _
          · rcases le_total r (n * (δ / 2)) with h' | h'
            · rw [min_eq_left h', sub_self, abs_zero]; positivity
            · rw [min_eq_right h', abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos h] at hr
          refine ⟨max r (-(n * (δ / 2))), ?_, ?_⟩
          · rw [abs_of_nonpos (max_le h (by linarith))]
            linarith [le_max_right r (-(n * (δ / 2)))]
          · rcases le_total (-(n * (δ / 2))) r with h' | h'
            · rw [max_eq_left h', sub_self, abs_zero]; positivity
            · rw [max_eq_right h', abs_of_nonpos (by linarith)]; linarith
      refine meas_disc Complex.I_ne_zero (by simp) (show 0 < δ / 2 by positivity) hδ
        (hd.mono fun x hx => hx.mono ball_strip) fun t ht => ih r' hr' _ ?_
      rw [mem_ball, dist_eq_norm]
      have e : (r : ℂ) + t * Complex.I - r' = ((r - r' : ℝ) : ℂ) + t * Complex.I := by
        push_cast; ring
      rw [e]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      linarith
  intro w hw
  obtain ⟨n, hn⟩ := exists_nat_ge (|w.re| / (δ / 2))
  refine h1 n w.re ((div_le_iff₀ (by positivity)).1 hn) w ?_
  rw [mem_ball, dist_eq_norm]
  have e : w - (w.re : ℂ) = w.im * Complex.I := by
    apply Complex.ext <;> simp
  rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
  exact hw

/-- Local domination: near each parameter the family has an integrable majorant. -/
def Dominated (K : ℂ → X → ℂ) (δ : ℝ) (ν : Measure X) : Prop :=
  ∀ c ∈ strip δ, ∃ R : ℝ, 0 < R ∧ ∃ B : X → ℝ, Integrable B ν ∧
    ∀ᵐ x ∂ν, ∀ w ∈ ball c R, ‖K w x‖ ≤ B x

lemma strip_integrable {K : ℂ → X → ℂ} {δ : ℝ}
    (hm : ∀ w ∈ strip δ, AEStronglyMeasurable (K w) ν) (hb : Dominated K δ ν) {Q : X → ℂ}
    (hQ : AEStronglyMeasurable Q ν) {q : ℝ} (hq : ∀ x, ‖Q x‖ ≤ q) {c : ℂ} (hc : c ∈ strip δ) :
    Integrable (fun x => Q x * K c x) ν := by
  obtain ⟨R, hR, B, hB, h⟩ := hb c hc
  refine Integrable.mono' (hB.const_mul q) (hQ.mul (hm c hc)) ?_
  filter_upwards [h] with x hx
  rw [norm_mul]
  exact mul_le_mul (hq x) (hx c (mem_ball_self hR)) (norm_nonneg _) ((norm_nonneg _).trans (hq x))

/-- A dominated holomorphic family has a holomorphic integral. -/
lemma strip_holomorphic {K : ℂ → X → ℂ} {δ : ℝ}
    (hd : ∀ᵐ x ∂ν, DifferentiableOn ℂ (fun w => K w x) (strip δ))
    (hm : ∀ w ∈ strip δ, AEStronglyMeasurable (K w) ν) (hb : Dominated K δ ν) {Q : X → ℂ}
    (hQ : AEStronglyMeasurable Q ν) {q : ℝ} (hq : ∀ x, ‖Q x‖ ≤ q) :
    DifferentiableOn ℂ (fun w => ∫ x, Q x * K w x ∂ν) (strip δ) := by
  intro c hc
  obtain ⟨R0, hR0, B, hB, h⟩ := hb c hc
  obtain ⟨R1, hR1, hsub⟩ := Metric.isOpen_iff.1 (strip_open δ) c hc
  let R := min R0 R1
  have hR : 0 < R := lt_min hR0 hR1
  have hin : ∀ w ∈ ball c (R / 2), closedBall w (R / 4) ⊆ ball c R := by
    intro w hw y hy
    have h1 := mem_ball.1 hw
    have h2 := mem_closedBall.1 hy
    exact mem_ball.2 ((dist_triangle y w c).trans_lt (by linarith))
  have hst : ball c R ⊆ strip δ := (ball_subset_ball (min_le_right _ _)).trans hsub
  have hmc : AEStronglyMeasurable (fun x => deriv (fun w => K w x) c) ν := by
    refine meas_deriv (e := 1) one_ne_zero hR1
      (hd.mono fun x hx => (hx c hc).differentiableAt ((strip_open δ).mem_nhds hc))
      fun t ht => hm _ (hsub ?_)
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, mul_one, Complex.norm_real]
    exact ht
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (x₀ := c)
    (s := ball c (R / 2)) (F := fun w x => Q x * K w x)
    (F' := fun w x => Q x * deriv (fun w => K w x) w) (bound := fun x => q * (B x / (R / 4)))
    (ball_mem_nhds c (by positivity))
    (by filter_upwards [(strip_open δ).mem_nhds hc] with w hw using hQ.mul (hm w hw))
    (strip_integrable hm hb hQ hq hc) (hQ.mul hmc) ?_ ((hB.div_const _).const_mul q) ?_
  · exact key.2.differentiableAt.differentiableWithinAt
  · filter_upwards [hd, h] with x hx hBx w hw
    rw [norm_mul]
    have h1 : ‖deriv (fun w => K w x) w‖ ≤ B x / (R / 4) := by
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ?_ fun y hy =>
        hBx y (ball_subset_ball (min_le_left _ _) (hin w hw (sphere_subset_closedBall hy)))
      exact ((hx.mono hst).mono (hin w hw)).diffContOnCl_ball Subset.rfl
    exact mul_le_mul (hq x) h1 (norm_nonneg _) ((norm_nonneg _).trans (hq x))
  · filter_upwards [hd] with x hx w hw
    have hw' : w ∈ strip δ := hst (ball_subset_ball (by linarith) hw)
    exact ((hx w hw').differentiableAt ((strip_open δ).mem_nhds hw')).hasDerivAt.const_mul _

/-- A holomorphic function on the strip which vanishes on the imaginary segment is zero. -/
lemma strip_zero {L : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ) (hL : DifferentiableOn ℂ L (strip δ))
    (h0 : ∀ t : ℝ, |t| < δ → L (t * Complex.I) = 0) : ∀ w ∈ strip δ, L w = 0 := by
  have ha := hL.analyticOnNhd (strip_open δ)
  refine ha.eqOn_zero_of_preconnected_of_frequently_eq_zero (strip_preconnected δ) (z₀ := 0)
    (by simpa [strip] using hδ) ?_
  let u : ℕ → ℝ := fun k => δ / (k + 2)
  have hu0 : ∀ k, 0 < u k := fun k => by positivity
  have hut : Tendsto u atTop (𝓝 0) := by
    refine Tendsto.div_atTop tendsto_const_nhds ?_
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun k => (u k : ℂ) * Complex.I) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
    · have : Tendsto (fun k => ((u k : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).comp hut
      simpa using this.mul_const Complex.I
    · exact mul_ne_zero (by exact_mod_cast (hu0 k).ne') Complex.I_ne_zero
  refine h2.frequently (Eventually.of_forall fun k => h0 _ ?_).frequently
  rw [abs_of_pos (hu0 k), div_lt_iff₀ (by positivity)]
  nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

end strip

section
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- Local integrable domination of the continued correlations at interior complex times. -/
def Dom : Prop :=
  ∀ (n : ℕ) (v : Fin n → T.Tag), ∀ z ∈ Hierarchy.orderedTube n, ∀ R : ℝ,
    ∃ ε : ℝ, 0 < ε ∧ ∃ B : Points n → ℝ, Integrable B ∧
      ∀ᵐ x : Points n, ‖x‖ < R → ∀ w ∈ ball z ε,
        ‖T.continuation v w (Hierarchy.spatialPoints x)‖ ≤ B x

/-- Pointwise conservation at any slot of a separated configuration. -/
lemma slot_pointwise {order : ℕ → ℕ} (hp : Props T order) {s : Axis → Axis → T.Field 4}
    (hw : EuclidWard T s) {n : ℕ} (v : Fin (n + 2) → T.Tag) (p : Fin (n + 2))
    {y : Points (n + 2)} (hy : y ∈ WilsonFamily.separated (n + 2)) :
    ∑ a : Axis, fderiv ℝ (T.correlation (some T.selected) (Function.update v p ⟨4, s a 0⟩)) y
      (PiLp.single 2 p (EuclideanSpace.single a 1)) = 0 := by
  have hyi : Function.Injective y.ofLp := hy
  let f : Fin (n + 1) → T.Tag := Fin.removeNth p v
  let x : Points (n + 1) := WithLp.toLp 2 (Fin.removeNth p y.ofLp)
  have hx : x ∈ WilsonFamily.separated (n + 1) := by
    change Function.Injective (Fin.removeNth p y.ofLp)
    exact fun i j h => Fin.succAbove_right_injective (hyi h)
  have hyp : y p ∈ away x := fun i h => Fin.succAbove_ne p i (hyi h).symm
  rw [← euclid_pointwise T hp hw f hx hyp]
  refine Finset.sum_congr rfl fun a _ => ?_
  let c : T.Tag := ⟨4, s a 0⟩
  let G := T.correlation (some T.selected) (Function.update v p c)
  let m : Spacetime → Points (n + 2) := fun q => y + PiLp.single 2 p (q - y p)
  have hm : ∀ q, (m q).ofLp = Function.update y.ofLp p q := by
    intro q
    funext i
    by_cases h : i = p
    · subst h
      simp [m]
    · simp [m, h]
  have key : stressCorrelation T (some T.selected) s f x a 0 =ᶠ[𝓝 (y p)] fun q => G (m q) := by
    filter_upwards [(away_open x).mem_nhds hyp] with q hq
    have e1 : (Fin.cons c f : Fin (n + 2) → T.Tag) = Function.update v p c ∘ p.cycleRange.symm := by
      rw [← Fin.insertNth_comp_cycleRange_symm, Fin.insertNth_removeNth]
    have e2 : (Fin.cons q x.ofLp : Fin (n + 2) → Spacetime) = (m q).ofLp ∘ p.cycleRange.symm := by
      rw [hm, ← Fin.insertNth_comp_cycleRange_symm, Fin.insertNth_removeNth]
    have h1 : m q ∈ WilsonFamily.separated (n + 2) := by
      have h2 : Function.Injective (Fin.cons q x.ofLp : Fin (n + 2) → Spacetime) :=
        cons_separated hx hq
      rw [e2] at h2
      exact (Equiv.injective_comp _ _).1 h2
    unfold stressCorrelation
    change T.correlation (some T.selected) (Fin.cons c f) (WithLp.toLp 2 (Fin.cons q x.ofLp)) = _
    rw [e1, e2]
    exact hp.reconstruction.permutation _ _ _ h1 _
  rw [key.fderiv_eq]
  have hm0 : m (y p) = y := by simp [m]
  have hG : DifferentiableAt ℝ G (m (y p)) := by
    rw [hm0]
    exact ((hp.reconstruction.smooth _ _).contDiffAt
      ((WilsonFamily.separated (n + 2)).isOpen.mem_nhds hy)).differentiableAt (by simp)
  let S : Spacetime →L[ℝ] Points (n + 2) :=
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (n + 2) => Spacetime).symm :
      (Fin (n + 2) → Spacetime) →L[ℝ] Points (n + 2)).comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin (n + 2) => Spacetime) p)
  have hm' : HasFDerivAt m S (y p) := by
    have h1 : m = fun q => S q + (y - S (y p)) := by
      funext q
      have h2 : S (q - y p) = S q - S (y p) := map_sub S _ _
      change y + S (q - y p) = _
      rw [h2]
      abel
    rw [h1]
    exact S.hasFDerivAt.add_const _
  have h2 := (hG.hasFDerivAt.comp (y p) hm').fderiv
  change fderiv ℝ G y _ = fderiv ℝ (G ∘ m) (y p) _
  rw [h2, hm0]
  rfl

/-- The segment of times stays ordered under small perturbations. -/
lemma exists_delta {N : ℕ} {s : Fin N → ℝ} (hs : StrictMono s) {R : ℝ} (hR : 0 ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : Fin N → ℝ, (∀ i, |t i| ≤ R) → ∀ y : ℝ, |y| < δ →
      StrictMono fun i => s i + y * t i := by
  have h1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i j : Fin N, i < j → δ * (2 * R) < s j - s i := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i < j
    · have h2 : Tendsto (fun δ : ℝ => δ * (2 * R)) (𝓝[>] 0) (𝓝 0) := by
        have : Continuous fun δ : ℝ => δ * (2 * R) := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      filter_upwards [h2.eventually (gt_mem_nhds (sub_pos.2 (hs hij)))] with δ hδ _ using hδ
    · exact Eventually.of_forall fun δ h => absurd h hij
  obtain ⟨δ, h, hδ⟩ := (h1.and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ, fun t ht y hy i j hij => ?_⟩
  have h3 := h i j hij
  have h4 : |y * (t j - t i)| ≤ δ * (2 * R) := by
    rw [abs_mul]
    refine mul_le_mul hy.le ?_ (abs_nonneg _) (le_of_lt hδ)
    have := abs_sub (t j) (t i)
    linarith [ht i, ht j, abs_sub (t j) (t i)]
  have h5 := neg_abs_le (y * (t j - t i))
  change s i + y * t i < s j + y * t j
  nlinarith

/-- The complex times on the segment through a real configuration. -/
def seg {N : ℕ} (s : Fin N → ℝ) (w : ℂ) (x : Points N) : Fin N → ℂ :=
  fun i => (time (x i) : ℂ) * w + (s i : ℂ) * Complex.I

/-- The family of continued correlations on that segment. -/
def fam {N : ℕ} (v : Fin N → T.Tag) (s : Fin N → ℝ) (w : ℂ) (x : Points N) : ℂ :=
  T.continuation v (seg s w x) (Hierarchy.spatialPoints x)

lemma time_le {N : ℕ} (x : Points N) (i : Fin N) : |time (x i)| ≤ ‖x‖ :=
  (PiLp.norm_apply_le (x i) (timeAxis)).trans (PiLp.norm_apply_le x i)

lemma seg_mem {N : ℕ} {s : Fin N → ℝ} {R δ : ℝ}
    (hδ : ∀ t : Fin N → ℝ, (∀ i, |t i| ≤ R) → ∀ y : ℝ, |y| < δ → StrictMono fun i => s i + y * t i)
    {x : Points N} (hx : ‖x‖ ≤ R) {w : ℂ} (hw : w ∈ strip δ) :
    seg s w x ∈ Hierarchy.orderedTube N := by
  have := hδ (fun i => time (x i)) (fun i => (time_le x i).trans hx) w.im hw
  change StrictMono fun i => (seg s w x i).im
  convert this using 2 with i
  simp [seg]
  ring

lemma fam_holo {order : ℕ → ℕ} (hp : Props T order) {N : ℕ} (v : Fin N → T.Tag)
    {s : Fin N → ℝ} {R δ : ℝ}
    (hδ : ∀ t : Fin N → ℝ, (∀ i, |t i| ≤ R) → ∀ y : ℝ, |y| < δ → StrictMono fun i => s i + y * t i)
    {x : Points N} (hx : ‖x‖ ≤ R) : DifferentiableOn ℂ (fun w => fam T v s w x) (strip δ) := by
  refine (hp.reconstruction.analytic v (Hierarchy.spatialPoints x)).comp
    (f := fun w => seg s w x) ?_ fun w hw => seg_mem hδ hx hw
  refine Differentiable.differentiableOn (differentiable_pi.2 fun i => ?_)
  unfold seg
  fun_prop

lemma fam_dom (hD : Dom T) {N : ℕ} (v : Fin N → T.Tag) {s : Fin N → ℝ} {R δ : ℝ} (hR : 0 ≤ R)
    (hδ : ∀ t : Fin N → ℝ, (∀ i, |t i| ≤ R) → ∀ y : ℝ, |y| < δ → StrictMono fun i => s i + y * t i) :
    Dominated (fam T v s) δ (volume.restrict (ball (0 : Points N) R)) := by
  intro c hc
  have h0 : ∀ z : Fin N → ℂ, ∃ ε : ℝ, 0 < ε ∧ ∃ B : Points N → ℝ, Integrable B ∧
      (z ∈ Hierarchy.orderedTube N → ∀ᵐ x : Points N, ‖x‖ < R → ∀ w ∈ ball z ε,
        ‖T.continuation v w (Hierarchy.spatialPoints x)‖ ≤ B x) := by
    intro z
    by_cases hz : z ∈ Hierarchy.orderedTube N
    · obtain ⟨ε, hε, B, hB, h⟩ := hD N v z hz R
      exact ⟨ε, hε, B, hB, fun _ => h⟩
    · exact ⟨1, one_pos, 0, integrable_zero _ _ _, fun h => absurd h hz⟩
  choose ε hε B hB h using h0
  have hcont : Continuous fun x : Points N => seg s c x := by
    refine continuous_pi fun i => ?_
    unfold seg time
    fun_prop
  have hZ : IsCompact ((fun x : Points N => seg s c x) '' closedBall 0 R) :=
    (isCompact_closedBall 0 R).image hcont
  obtain ⟨t, htZ, hcov⟩ := hZ.elim_nhds_subcover (fun z => ball z (ε z / 2))
    fun z _ => ball_mem_nhds z (half_pos (hε z))
  have h1 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ z ∈ t, ρ < ε z / 2 :=
    (Filter.eventually_all_finset t).2 fun z _ =>
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos (hε z)))
  obtain ⟨ρ, hρt, hρ⟩ := (h1.and self_mem_nhdsWithin).exists
  have hρ : 0 < ρ := hρ
  refine ⟨ρ / (R + 1), by positivity, fun x => ∑ z ∈ t, |B z x|,
    integrable_finsetSum _ fun z _ => (hB z).abs.restrict, ?_⟩
  have h2 : ∀ᵐ x : Points N, ∀ z ∈ t, ‖x‖ < R → ∀ w ∈ ball z (ε z),
      ‖T.continuation v w (Hierarchy.spatialPoints x)‖ ≤ B z x := by
    refine (Filter.eventually_all_finset t).2 fun z hz => h z ?_
    obtain ⟨x, hx, rfl⟩ := htZ z hz
    exact seg_mem hδ (by simpa using hx) hc
  filter_upwards [ae_restrict_of_ae h2, ae_restrict_mem measurableSet_ball] with x hx hxR w hw
  have hxR : ‖x‖ < R := by simpa using hxR
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hcov ⟨x, by simpa using hxR.le, rfl⟩)
  have h3 : dist (seg s w x) (seg s c x) ≤ ρ := by
    refine (dist_pi_le_iff hρ.le).2 fun i => ?_
    rw [dist_eq_norm]
    have e : seg s w x i - seg s c x i = (time (x i) : ℂ) * (w - c) := by unfold seg; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h4 : ‖w - c‖ ≤ ρ / (R + 1) := by
      rw [← dist_eq_norm]; exact (mem_ball.1 hw).le
    calc |time (x i)| * ‖w - c‖ ≤ (R + 1) * (ρ / (R + 1)) :=
          mul_le_mul (by linarith [time_le x i]) h4 (norm_nonneg _) (by positivity)
      _ = ρ := by field_simp
  have h5 : seg s w x ∈ ball z (ε z) := by
    refine mem_ball.2 ((dist_triangle _ (seg s c x) _).trans_lt ?_)
    have := mem_ball.1 hxz
    have := hρt z hz
    linarith
  refine (hx z hz hxR _ h5).trans ((le_abs_self _).trans ?_)
  exact Finset.single_le_sum (f := fun z => |B z x|) (fun z _ => abs_nonneg _) hz

/-- Rescaling of the time of one point. -/
def resc1 (τ : ℝ) : Spacetime →L[ℝ] Spacetime :=
  ContinuousLinearMap.id ℝ Spacetime + (τ - 1) •
    (EuclideanSpace.proj (3 : Axis) : Spacetime →L[ℝ] ℝ).smulRight (EuclideanSpace.single 3 1)

/-- The linear part of the map which rescales all times. -/
def resc {N : ℕ} (τ : ℝ) : Points N →L[ℝ] Points N :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin N => Spacetime).symm :
    (Fin N → Spacetime) →L[ℝ] Points N).comp
    (ContinuousLinearMap.pi fun i => (resc1 τ).comp (PiLp.proj 2 (fun _ : Fin N => Spacetime) i))

lemma resc_apply {N : ℕ} (τ : ℝ) (x : Points N) (i : Fin N) :
    resc τ x i = x i + EuclideanSpace.single (3 : Axis) ((τ - 1) * x i 3) := by
  change x i + (τ - 1) • (x i 3 • (EuclideanSpace.single (3 : Axis) (1 : ℝ) : Spacetime)) = _
  congr 1
  ext j
  by_cases h : j = 3 <;> simp [h]

/-- The Euclidean configuration at height `s` with times rescaled by `τ`. -/
def conf {N : ℕ} (s : Fin N → ℝ) (τ : ℝ) (x : Points N) : Points N :=
  resc τ x + WithLp.toLp 2 fun i => EuclideanSpace.single (3 : Axis) (s i)

lemma conf_time {N : ℕ} (s : Fin N → ℝ) (τ : ℝ) (x : Points N) (i : Fin N) :
    time (conf s τ x i) = s i + τ * time (x i) := by
  change (resc τ x i + EuclideanSpace.single (3 : Axis) (s i)) 3 = s i + τ * x i 3
  rw [resc_apply]
  simp
  ring

lemma conf_spatial {N : ℕ} (s : Fin N → ℝ) (τ : ℝ) (x : Points N) :
    Hierarchy.spatialPoints (conf s τ x) = Hierarchy.spatialPoints x := by
  funext i
  ext j
  change (resc τ x i + EuclideanSpace.single (3 : Axis) (s i)) j.castSucc = x i j.castSucc
  rw [resc_apply]
  have : j.castSucc ≠ (3 : Axis) := (Fin.castSucc_lt_last j).ne
  simp [this]

lemma fam_imag {order : ℕ → ℕ} (hp : Props T order) {N : ℕ} (v : Fin N → T.Tag)
    {s : Fin N → ℝ} {τ : ℝ} {x : Points N} (h : StrictMono fun i => time (conf s τ x i)) :
    fam T v s (τ * Complex.I) x = T.correlation (some T.selected) v (conf s τ x) := by
  rw [← hp.reconstruction.root v (conf s τ x) h, conf_spatial]
  unfold fam
  congr 1
  funext i
  change _ = (time (conf s τ x i) : ℂ) * Complex.I
  rw [conf_time]
  unfold seg
  push_cast
  ring

lemma ordered_separated {N : ℕ} {x : Points N} (h : StrictMono fun i => time (x i)) :
    x ∈ WilsonFamily.separated N := by
  change Function.Injective x.ofLp
  intro i j hij
  exact h.injective (by simp only [hij])

lemma resc_single {N : ℕ} (τ : ℝ) (p : Fin N) (a : Axis) :
    resc τ (PiLp.single 2 p (EuclideanSpace.single a 1) : Points N) =
      (if a = 3 then τ else 1) • (PiLp.single 2 p (EuclideanSpace.single a 1) : Points N) := by
  ext i j
  rw [resc_apply]
  by_cases hi : i = p
  · subst hi
    by_cases ha : a = 3
    · subst ha
      by_cases hj : j = 3 <;> [(subst hj; simp); simp [hj]]
    · by_cases hj : j = 3 <;> [(subst hj; simp [ha, Ne.symm ha]); simp [ha, hj]]
  · by_cases ha : a = 3 <;> simp [hi, ha]

lemma conf_smooth {N : ℕ} (s : Fin N → ℝ) (τ : ℝ) :
    ContDiff ℝ ∞ (conf s τ : Points N → Points N) := (resc τ).contDiff.add contDiff_const

lemma chain_eigen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → ℂ} {A : E → E}
    {L : E →L[ℝ] E} {x v : E} {c : ℝ} (hG : DifferentiableAt ℝ G (A x)) (hA : HasFDerivAt A L x)
    (hv : L v = c • v) : fderiv ℝ (fun x => G (A x)) x v = (c : ℂ) * fderiv ℝ G (A x) v := by
  have h := (hG.hasFDerivAt.comp x hA).fderiv
  change fderiv ℝ (G ∘ A) x v = _
  rw [h, ContinuousLinearMap.comp_apply, hv, map_smul, Complex.real_smul]

/-- The derivative of a rescaled correlation in one coordinate direction. -/
lemma conf_deriv {order : ℕ → ℕ} (hp : Props T order) {N : ℕ} (V : Fin N → T.Tag)
    (h : Fin N → ℝ) (τ : ℝ) (p : Fin N) (a : Axis) {x : Points N}
    (hx : conf h τ x ∈ WilsonFamily.separated N) :
    fderiv ℝ (fun x => T.correlation (some T.selected) V (conf h τ x)) x
        (PiLp.single 2 p (EuclideanSpace.single a 1)) = (if a = 3 then (τ : ℂ) else 1) *
      fderiv ℝ (T.correlation (some T.selected) V) (conf h τ x)
        (PiLp.single 2 p (EuclideanSpace.single a 1)) := by
  have h3 : HasFDerivAt (conf h τ) (resc τ) x := (resc τ).hasFDerivAt.add_const _
  have h4 : DifferentiableAt ℝ (T.correlation (some T.selected) V) (conf h τ x) :=
    ((hp.reconstruction.smooth _ V).contDiffAt
      ((WilsonFamily.separated N).isOpen.mem_nhds hx)).differentiableAt (by simp)
  rw [chain_eigen h4 h3 (resc_single τ p a)]
  by_cases ha : a = 3 <;> simp only [ha, if_true, if_false, Complex.ofReal_one]

/-- The coefficients of the continued divergence. -/
def coef (a : Axis) (w : ℂ) : ℂ := if a = 3 then 1 else -Complex.I * w

lemma coef_diff (a : Axis) : Differentiable ℂ (coef a) := by
  change Differentiable ℂ fun w : ℂ => if a = 3 then (1 : ℂ) else -Complex.I * w
  by_cases ha : a = 3
  · simp only [ha, if_true]
    fun_prop
  · simp only [ha, if_false]
    fun_prop

lemma coef_mul (a : Axis) (τ : ℝ) :
    coef a (τ * Complex.I) * (if a = 3 then (τ : ℂ) else 1) = τ := by
  unfold coef
  by_cases ha : a = 3
  · simp [ha]
  · simp only [ha, if_false, mul_one]
    linear_combination (-(τ : ℂ)) * Complex.I_mul_I

/-- Smeared conservation at purely imaginary times. -/
lemma imag_smeared {order : ℕ → ℕ} (hp : Props T order) {s : Axis → Axis → T.Field 4}
    (hw : EuclidWard T s) {n : ℕ} (v : Fin (n + 2) → T.Tag) (p : Fin (n + 2))
    {h : Fin (n + 2) → ℝ} {Φ : Points (n + 2) → ℂ} (hΦ : ContDiff ℝ ∞ Φ)
    (hΦ' : HasCompactSupport Φ) (τ : ℝ)
    (hU : ∀ x ∈ tsupport Φ, conf h τ x ∈ WilsonFamily.separated (n + 2)) :
    ∑ a : Axis, coef a (τ * Complex.I) * ∫ x : Points (n + 2),
      fderiv ℝ Φ x (PiLp.single 2 p (EuclideanSpace.single a 1)) *
        T.correlation (some T.selected) (Function.update v p ⟨4, s a 0⟩) (conf h τ x) = 0 := by
  let e : Axis → Points (n + 2) := fun a => PiLp.single 2 p (EuclideanSpace.single a 1)
  let V : Axis → Fin (n + 2) → T.Tag := fun a => Function.update v p ⟨4, s a 0⟩
  let U : Set (Points (n + 2)) := conf h τ ⁻¹' (WilsonFamily.separated (n + 2) : Set _)
  have hUo : IsOpen U := (WilsonFamily.separated (n + 2)).isOpen.preimage (conf_smooth h τ).continuous
  let f : Axis → Points (n + 2) → ℂ := fun a x =>
    T.correlation (some T.selected) (V a) (conf h τ x)
  have hf : ∀ a, ContDiffOn ℝ ∞ (f a) U := fun a =>
    (hp.reconstruction.smooth _ (V a)).comp (conf_smooth h τ).contDiffOn fun x hx => hx
  have hb := fun a => by_parts volume hUo hΦ hΦ' hU (hf a) (e a)
  calc _ = ∑ a, -∫ x, coef a (τ * Complex.I) * (Φ x * fderiv ℝ (f a) x (e a)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        have := (hb a).2.2
        change coef a (τ * Complex.I) * (∫ x, fderiv ℝ Φ x (e a) * f a x) = _
        rw [this, integral_const_mul, mul_neg]
    _ = -∫ x, ∑ a, coef a (τ * Complex.I) * (Φ x * fderiv ℝ (f a) x (e a)) := by
        rw [integral_finsetSum _ fun a _ => (hb a).2.1.const_mul _, Finset.sum_neg_distrib]
    _ = -∫ x : Points (n + 2), (0 : ℂ) := by
        congr 2
        funext x
        by_cases hx : x ∈ U
        · have h4 := slot_pointwise T hp hw v p (y := conf h τ x) hx
          calc _ = ∑ a, (τ * Φ x) *
                fderiv ℝ (T.correlation (some T.selected) (V a)) (conf h τ x) (e a) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                have h2 : fderiv ℝ (f a) x (e a) = _ := conf_deriv T hp (V a) h τ p a hx
                rw [h2]
                linear_combination (Φ x * fderiv ℝ (T.correlation (some T.selected) (V a))
                  (conf h τ x) (e a)) * coef_mul a τ
            _ = 0 := by rw [← Finset.mul_sum, h4, mul_zero]
        · have : Φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hU x h)
          simp [this]
    _ = 0 := by simp

/-- Smeared conservation at interior complex times. -/
theorem complex_smeared {order : ℕ → ℕ} (hp : Props T order) {s : Axis → Axis → T.Field 4}
    (hw : EuclidWard T s) (hD : Dom T) {n : ℕ} (v : Fin (n + 2) → T.Tag) (p : Fin (n + 2))
    {h : Fin (n + 2) → ℝ} (hh : StrictMono h) {Φ : Points (n + 2) → ℂ} (hΦ : ContDiff ℝ ∞ Φ)
    (hΦ' : HasCompactSupport Φ) :
    ∑ a : Axis, (if a = 3 then Complex.I else 1) * ∫ x : Points (n + 2),
      fderiv ℝ Φ x (PiLp.single 2 p (EuclideanSpace.single a 1)) *
        fam T (Function.update v p ⟨4, s a 0⟩) h 1 x = 0 := by
  obtain ⟨R, hR, hsub⟩ := hΦ'.isCompact.isBounded.subset_ball_lt 0 (0 : Points (n + 2))
  obtain ⟨δ, hδ0, hδ⟩ := exists_delta hh hR.le
  let ν : Measure (Points (n + 2)) := volume.restrict (ball 0 R)
  let e : Axis → Points (n + 2) := fun a => PiLp.single 2 p (EuclideanSpace.single a 1)
  let V : Axis → Fin (n + 2) → T.Tag := fun a => Function.update v p ⟨4, s a 0⟩
  let Q : Axis → Points (n + 2) → ℂ := fun a x => fderiv ℝ Φ x (e a)
  have hQc : ∀ a, Continuous (Q a) := fun a =>
    (hΦ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hQb : ∀ a, ∃ q, ∀ x, ‖Q a x‖ ≤ q := fun a =>
    (hQc a).bounded_above_of_compact_support (hΦ'.fderiv_apply (𝕜 := ℝ) (e a))
  have hQ0 : ∀ a x, x ∉ ball (0 : Points (n + 2)) R → Q a x = 0 := by
    intro a x hx
    exact image_eq_zero_of_notMem_tsupport fun h =>
      hx (hsub (tsupport_fderiv_apply_subset ℝ (e a) h))
  have hord : ∀ τ : ℝ, |τ| < δ → ∀ x ∈ ball (0 : Points (n + 2)) R,
      StrictMono fun i => time (conf h τ x i) := by
    intro τ hτ x hx
    simp_rw [conf_time]
    exact hδ _ (fun i => (time_le x i).trans (by simpa using (mem_ball.1 hx).le)) τ hτ
  have hd : ∀ a, ∀ᵐ x ∂ν, DifferentiableOn ℂ (fun w => fam T (V a) h w x) (strip δ) := by
    intro a
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact fam_holo T hp (V a) hδ (by simpa using (mem_ball.1 hx).le)
  have hm : ∀ a, ∀ w ∈ strip δ, AEStronglyMeasurable (fam T (V a) h w) ν := by
    intro a
    refine meas_strip hδ0 (hd a) fun τ hτ => ?_
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_ball
    refine ContinuousOn.congr (f := fun x => T.correlation (some T.selected) (V a) (conf h τ x)) ?_
      fun x hx => fam_imag T hp (V a) (hord τ hτ x hx)
    exact (hp.reconstruction.smooth _ (V a)).continuousOn.comp (conf_smooth h τ).continuous.continuousOn
      fun x hx => ordered_separated (hord τ hτ x hx)
  let L : ℂ → ℂ := fun w => ∑ a, coef a w * ∫ x, Q a x * fam T (V a) h w x ∂ν
  have hL : DifferentiableOn ℂ L (strip δ) := by
    refine DifferentiableOn.fun_sum fun a _ => DifferentiableOn.mul
      (coef_diff a).differentiableOn ?_
    obtain ⟨q, hq⟩ := hQb a
    exact strip_holomorphic (hd a) (hm a) (fam_dom T hD (V a) hR.le hδ)
      (hQc a).aestronglyMeasurable hq
  have hfull : ∀ a (f : Points (n + 2) → ℂ), ∫ x, Q a x * f x ∂ν = ∫ x, Q a x * f x := by
    intro a f
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hQ0 a x hx, zero_mul]
  have hL0 : ∀ τ : ℝ, |τ| < δ → L (τ * Complex.I) = 0 := by
    intro τ hτ
    have h1 := imag_smeared T hp hw v p hΦ hΦ' τ fun x hx =>
      ordered_separated (hord τ hτ x (hsub hx))
    rw [← h1]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    refine Eq.trans ?_ (hfull a _)
    refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    simp only [fam_imag T hp (V a) (hord τ hτ x hx), V]
  have h1 := strip_zero hδ0 hL hL0 1 (by simpa [strip] using hδ0)
  have h2 : Complex.I * L 1 = 0 := by rw [h1, mul_zero]
  rw [← h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hfull a]
  by_cases ha : a = 3
  · simp [coef, ha, Q, V, e]
  · rw [if_neg ha]
    change 1 * (∫ x, Q a x * fam T (V a) h 1 x) = _
    simp only [coef, ha, if_false]
    linear_combination (∫ x, Q a x * fam T (V a) h 1 x) * Complex.I_mul_I

end

section
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- The divergence of a test function paired with the stress correlations. -/
def pair (S : Axis → Spacetime → ℂ) (φ : Spacetime → ℝ) : ℂ :=
  ∑ a, ∫ y, ((Maxwell.partialD a φ y : ℝ) : ℂ) * S a y

/-- Smooth compactly supported functions which are constant near every point of `x`. -/
def Flat {n : ℕ} (x : Points n) (φ : Spacetime → ℝ) (c : Fin n → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ ∀ i, φ =ᶠ[𝓝 (x i)] fun _ => c i

lemma flat_partial {n : ℕ} {x : Points n} {φ : Spacetime → ℝ} {c : Fin n → ℝ}
    (h : Flat x φ c) (a : Axis) :
    ContDiff ℝ ∞ (fun y => ((Maxwell.partialD a φ y : ℝ) : ℂ)) ∧
    HasCompactSupport (fun y => ((Maxwell.partialD a φ y : ℝ) : ℂ)) ∧
    tsupport (fun y => ((Maxwell.partialD a φ y : ℝ) : ℂ)) ⊆ away x := by
  refine ⟨Complex.ofRealCLM.contDiff.comp
    ((h.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const),
    (h.2.1.fderiv_apply (𝕜 := ℝ) _).comp_left (g := fun r : ℝ => (r : ℂ)) (by simp), ?_⟩
  intro y hy i hi
  subst hi
  revert hy
  refine notMem_tsupport_iff_eventuallyEq.2 ?_
  filter_upwards [(h.2.2 i).eventuallyEq_nhds] with y hy
  simp [Maxwell.partialD, hy.fderiv_eq]

lemma flat_integrable {n : ℕ} {x : Points n} {φ : Spacetime → ℝ} {c : Fin n → ℝ}
    (h : Flat x φ c) {S : Axis → Spacetime → ℂ} (hS : ∀ a, ContDiffOn ℝ ∞ (S a) (away x))
    (a : Axis) : Integrable fun y => ((Maxwell.partialD a φ y : ℝ) : ℂ) * S a y :=
  (smooth_mul (away_open x) (flat_partial h a).1 (flat_partial h a).2.2
    (hS a)).continuous.integrable_of_hasCompactSupport (flat_partial h a).2.1.mul_right

lemma flat_sub {n : ℕ} {x : Points n} {φ ψ : Spacetime → ℝ} {c d : Fin n → ℝ}
    (h : Flat x φ c) (h' : Flat x ψ d) :
    Flat x (fun y => φ y - ψ y) (fun i => c i - d i) := by
  refine ⟨h.1.sub h'.1, h.2.1.sub h'.2.1, fun i => ?_⟩
  filter_upwards [h.2.2 i, h'.2.2 i] with y h1 h2
  rw [h1, h2]

lemma pair_sub {n : ℕ} {x : Points n} {φ ψ : Spacetime → ℝ} {c d : Fin n → ℝ}
    (h : Flat x φ c) (h' : Flat x ψ d) {S : Axis → Spacetime → ℂ}
    (hS : ∀ a, ContDiffOn ℝ ∞ (S a) (away x)) :
    pair S (fun y => φ y - ψ y) = pair S φ - pair S ψ := by
  unfold pair
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← integral_sub (flat_integrable h hS a) (flat_integrable h' hS a)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [partial_sub h.1 h'.1]
  push_cast
  ring

/-- Relabelling of the points as a linear map. -/
def perm {n : ℕ} (π : Equiv.Perm (Fin n)) : Points n →L[ℝ] Points n :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => Spacetime).symm :
    (Fin n → Spacetime) →L[ℝ] Points n).comp
    (ContinuousLinearMap.pi fun i => PiLp.proj 2 (fun _ : Fin n => Spacetime) (π i))

lemma perm_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Points n) :
    perm π x = WithLp.toLp 2 (x.ofLp ∘ π) := rfl

lemma perm_single {n : ℕ} (π : Equiv.Perm (Fin n)) {i j : Fin n} (h : π j = i) (e : Spacetime) :
    perm π (PiLp.single 2 i e : Points n) = PiLp.single 2 j e := by
  ext k : 1
  change (PiLp.single 2 i e : Points n) (π k) = _
  by_cases hk : k = j
  · subst hk
    rw [h]
    simp
  · have : π k ≠ i := fun h' => hk (π.injective (h'.trans h.symm))
    simp [hk, this]

lemma chain_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G G' : E → ℂ}
    {L : E →L[ℝ] E} {x v : E} (h : G =ᶠ[𝓝 x] G' ∘ L) (hG : DifferentiableAt ℝ G' (L x)) :
    fderiv ℝ G x v = fderiv ℝ G' (L x) (L v) := by
  rw [h.fderiv_eq, (hG.hasFDerivAt.comp x L.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]

/-- The translation identity around an arbitrary point. -/
lemma ward_at {order : ℕ → ℕ} (hp : Props T order) {s : Axis → Axis → T.Field 4}
    (hw : EuclidWard T s) {n : ℕ} (f : Fin (n + 1) → T.Tag) {x : Points (n + 1)}
    (hx : x ∈ WilsonFamily.separated (n + 1)) (i : Fin (n + 1)) {χ : Spacetime → ℝ}
    (hχ : Flat x χ fun j => if j = i then 1 else 0) :
    -pair (fun a => stressCorrelation T (some T.selected) s f x a 0) χ =
      fderiv ℝ (T.correlation (some T.selected) f) x
        (PiLp.single 2 i (EuclideanSpace.single 0 1)) := by
  let π : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i
  have hπ0 : π 0 = i := Equiv.swap_apply_left 0 i
  have hsep : ∀ {z : Points (n + 1)}, z ∈ WilsonFamily.separated (n + 1) →
      perm π z ∈ WilsonFamily.separated (n + 1) := by
    intro z hz
    have hz : Function.Injective z.ofLp := hz
    exact hz.comp π.injective
  have hwin : TranslationWindow (perm π x) χ := by
    refine ⟨hχ.1, hχ.2.1, ?_, fun j => ?_⟩
    · have := hχ.2.2 i
      simp only [if_true] at this
      change χ =ᶠ[𝓝 (x (π 0))] _
      rw [hπ0]
      exact this
    · have hj : π j.succ ≠ i := fun h => Fin.succ_ne_zero j (π.injective (h.trans hπ0.symm))
      have := hχ.2.2 (π j.succ)
      simp only [hj, if_false] at this
      exact notMem_tsupport_iff_eventuallyEq.2 this
  have h1 := hw n (f ∘ π) (perm π x) (hsep hx) χ hwin
  let π' : Equiv.Perm (Fin (n + 2)) := Equiv.Perm.decomposeFin.symm (0, π)
  have hc : ∀ {α : Type} (a : α) (z : Fin (n + 1) → α),
      (Fin.cons a (z ∘ π) : Fin (n + 2) → α) = (Fin.cons a z : Fin (n + 2) → α) ∘ π' := by
    intro α a z
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [π']
    · simp [π']
  have hS : ∀ a, ∀ y ∈ away x, stressCorrelation T (some T.selected) s (f ∘ π) (perm π x) a 0 y =
      stressCorrelation T (some T.selected) s f x a 0 y := by
    intro a y hy
    unfold stressCorrelation
    have e2 : (Fin.cons y (perm π x).ofLp : Fin (n + 2) → Spacetime) =
        (Fin.cons y x.ofLp : Fin (n + 2) → Spacetime) ∘ π' := hc y x.ofLp
    have e1 : (Fin.cons (⟨4, s a 0⟩ : T.Tag) (f ∘ π) : Fin (n + 2) → T.Tag) =
        (Fin.cons (⟨4, s a 0⟩ : T.Tag) f : Fin (n + 2) → T.Tag) ∘ π' := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [π']
      · simp [π']
    rw [e1, e2]
    exact hp.reconstruction.permutation _ _ _ (cons_separated hx hy) π'
  have hnull : ∀ᵐ y : Spacetime, y ∈ away x := by
    have h2 : volume (Set.range x.ofLp) = 0 := (Set.finite_range x.ofLp).measure_zero _
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with y hy j hj
    exact hy ⟨j, hj.symm⟩
  have h3 : pair (fun a => stressCorrelation T (some T.selected) s (f ∘ π) (perm π x) a 0) χ =
      pair (fun a => stressCorrelation T (some T.selected) s f x a 0) χ := by
    refine Finset.sum_congr rfl fun a _ => integral_congr_ae ?_
    filter_upwards [hnull] with y hy
    simp only [hS a y hy]
  rw [← h3]
  refine Eq.trans h1 ?_
  have h4 : T.correlation (some T.selected) f =ᶠ[𝓝 x]
      T.correlation (some T.selected) (f ∘ π) ∘ perm π := by
    filter_upwards [(WilsonFamily.separated (n + 1)).isOpen.mem_nhds hx] with z hz
    exact (hp.reconstruction.permutation _ f z hz π).symm
  have h5 : DifferentiableAt ℝ (T.correlation (some T.selected) (f ∘ π)) (perm π x) :=
    ((hp.reconstruction.smooth _ _).contDiffAt
      ((WilsonFamily.separated (n + 1)).isOpen.mem_nhds (hsep hx))).differentiableAt (by simp)
  rw [chain_linear h4 h5, perm_single π hπ0]

/-- A small window around one of the points. -/
lemma exists_flat {n : ℕ} {x : Points n} (hx : x ∈ WilsonFamily.separated n) (i : Fin n) :
    ∃ χ, Flat x χ fun j => if j = i then 1 else 0 := by
  have hx : Function.Injective x.ofLp := hx
  have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ j : Fin n, j ≠ i → r < dist (x j) (x i) := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : j = i
    · exact Eventually.of_forall fun r h => absurd hj h
    · filter_upwards [mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (dist_pos.2 fun h => hj (hx h)))] with r hr _ using hr
  obtain ⟨r, hr, hr0⟩ := (h1.and self_mem_nhdsWithin).exists
  have hr0 : 0 < r := hr0
  let b : ContDiffBump (x i) := ⟨r / 2, r, by positivity, by linarith⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, fun j => ?_⟩
  by_cases hj : j = i
  · subst hj
    simp only [if_true]
    exact b.eventuallyEq_one
  · simp only [hj, if_false]
    refine notMem_tsupport_iff_eventuallyEq.1 fun h => ?_
    rw [b.tsupport_eq] at h
    exact absurd (mem_closedBall.1 h) (not_le.2 (hr j hj))

/-- The translation identity around an arbitrary group of points. -/
theorem ward_group {order : ℕ → ℕ} (hp : Props T order) {s : Axis → Axis → T.Field 4}
    (hw : EuclidWard T s) {n : ℕ} (f : Fin (n + 1) → T.Tag) {x : Points (n + 1)}
    (hx : x ∈ WilsonFamily.separated (n + 1)) (I : Finset (Fin (n + 1))) :
    ∀ {χ : Spacetime → ℝ}, Flat x χ (fun j => if j ∈ I then 1 else 0) →
    -pair (fun a => stressCorrelation T (some T.selected) s f x a 0) χ =
      ∑ i ∈ I, fderiv ℝ (T.correlation (some T.selected) f) x
        (PiLp.single 2 i (EuclideanSpace.single 0 1)) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    intro χ hχ
    have h := euclid_smeared T hp hw f hx hχ.1 hχ.2.1 fun y hy i hi => by
      subst hi
      have := hχ.2.2 i
      simp only [Finset.notMem_empty, if_false] at this
      exact notMem_tsupport_iff_eventuallyEq.2 this hy
    rw [Finset.sum_empty, neg_eq_zero]
    exact h
  | insert i I hi ih =>
    intro χ hχ
    obtain ⟨b, hb⟩ := exists_flat hx i
    have hS := fun a => stress_smooth T hp s f hx a 0
    have h1 : Flat x (fun y => χ y - b y) (fun j => if j ∈ I then 1 else 0) := by
      refine ⟨(flat_sub hχ hb).1, (flat_sub hχ hb).2.1, fun j => ?_⟩
      refine ((flat_sub hχ hb).2.2 j).trans (Eventually.of_forall fun y => ?_)
      by_cases hj : j = i
      · subst hj
        simp [hi]
      · simp [hj]
    have h2 := ih h1
    rw [pair_sub hχ hb hS] at h2
    rw [Finset.sum_insert hi, ← h2, ← ward_at T hp hw f hx i hb]
    ring

end

section slab

/-- The primitive of the difference of two time profiles. -/
def prim (ρ₁ ρ₂ : ℝ → ℝ) (L : ℝ) (t : ℝ) : ℝ := ∫ u in L..t, (ρ₂ u - ρ₁ u)

lemma prim_deriv {ρ₁ ρ₂ : ℝ → ℝ} (h1 : Continuous ρ₁) (h2 : Continuous ρ₂) (L t : ℝ) :
    HasDerivAt (prim ρ₁ ρ₂ L) (ρ₂ t - ρ₁ t) t :=
  intervalIntegral.integral_hasDerivAt_right ((h2.sub h1).intervalIntegrable _ _)
    (h2.sub h1).aestronglyMeasurable.stronglyMeasurableAtFilter (h2.sub h1).continuousAt

lemma prim_smooth {ρ₁ ρ₂ : ℝ → ℝ} (h1 : ContDiff ℝ ∞ ρ₁) (h2 : ContDiff ℝ ∞ ρ₂) (L : ℝ) :
    ContDiff ℝ ∞ (prim ρ₁ ρ₂ L) := by
  refine contDiff_infty_iff_deriv.2
    ⟨fun t => (prim_deriv h1.continuous h2.continuous L t).differentiableAt, ?_⟩
  have : deriv (prim ρ₁ ρ₂ L) = fun t => ρ₂ t - ρ₁ t :=
    funext fun t => (prim_deriv h1.continuous h2.continuous L t).deriv
  rw [this]
  exact h2.sub h1

/-- The profiles are supported in two disjoint time zones, the second one earlier. -/
structure Zones (ρ₁ ρ₂ : ℝ → ℝ) (a b c d : ℝ) : Prop where
  s1 : ContDiff ℝ ∞ ρ₁
  s2 : ContDiff ℝ ∞ ρ₂
  ab : a < b
  bc : b ≤ c
  cd : c < d
  z2 : ∀ t, t ∉ Icc a b → ρ₂ t = 0
  z1 : ∀ t, t ∉ Icc c d → ρ₁ t = 0
  m2 : ∫ t, ρ₂ t = 1
  m1 : ∫ t, ρ₁ t = 1

variable {ρ₁ ρ₂ : ℝ → ℝ} {a b c d : ℝ}

lemma interval_full {ρ : ℝ → ℝ} {a b L t : ℝ} (h : ∀ t, t ∉ Icc a b → ρ t = 0)
    (hL : L < a) (hLt : L ≤ t) (ht : b ≤ t) : ∫ u in L..t, ρ u = ∫ u, ρ u := by
  rw [intervalIntegral.integral_of_le hLt]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => h u fun h' => hu ?_
  exact ⟨hL.trans_le h'.1, h'.2.trans ht⟩

lemma interval_none {ρ : ℝ → ℝ} {a b L t : ℝ} (h : ∀ t, t ∉ Icc a b → ρ t = 0)
    (hL : L < a) (ht : t < a) : ∫ u in L..t, ρ u = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
  intro u hu
  refine h u fun h' => ?_
  have := hu.2
  have h2 : u < a := this.trans_lt (max_lt hL ht)
  exact absurd h'.1 (not_le.2 h2)

lemma prim_split (hz : Zones ρ₁ ρ₂ a b c d) (L t : ℝ) :
    prim ρ₁ ρ₂ L t = (∫ u in L..t, ρ₂ u) - ∫ u in L..t, ρ₁ u :=
  intervalIntegral.integral_sub (hz.s2.continuous.intervalIntegrable _ _)
    (hz.s1.continuous.intervalIntegrable _ _)

lemma prim_before (hz : Zones ρ₁ ρ₂ a b c d) {t : ℝ} (ht : t < a) :
    prim ρ₁ ρ₂ (a - 1) t = 0 := by
  have := hz.ab; have := hz.bc; have := hz.cd
  rw [prim_split hz, interval_none hz.z2 (by linarith) ht,
    interval_none hz.z1 (by linarith) (by linarith), sub_zero]

lemma prim_between (hz : Zones ρ₁ ρ₂ a b c d) {t : ℝ} (h1 : b ≤ t) (h2 : t < c) :
    prim ρ₁ ρ₂ (a - 1) t = 1 := by
  have := hz.ab; have := hz.bc; have := hz.cd
  rw [prim_split hz, interval_full hz.z2 (by linarith) (by linarith) h1,
    interval_none hz.z1 (by linarith) h2, hz.m2, sub_zero]

lemma prim_after (hz : Zones ρ₁ ρ₂ a b c d) {t : ℝ} (ht : d ≤ t) :
    prim ρ₁ ρ₂ (a - 1) t = 0 := by
  have := hz.ab; have := hz.bc; have := hz.cd
  rw [prim_split hz, interval_full hz.z2 (by linarith) (by linarith) (by linarith),
    interval_full hz.z1 (by linarith) (by linarith) ht, hz.m1, hz.m2, sub_self]

/-- The spatial part as a linear map. -/
def spL : Spacetime →L[ℝ] Space :=
  ((EuclideanSpace.equiv (Fin 3) ℝ).symm : (Fin 3 → ℝ) →L[ℝ] Space).comp
    (ContinuousLinearMap.pi fun i => EuclideanSpace.proj (Fin.castSucc i))

lemma spL_apply (y : Spacetime) : spL y = spatial y := rfl

/-- A fixed cutoff in space. -/
def bump : ContDiffBump (0 : Space) := ⟨1, 2, one_pos, one_lt_two⟩

lemma bump_smooth : ContDiff ℝ ∞ (bump : Space → ℝ) := bump.contDiff

/-- The slab window of radius `k + 1`. -/
def win (θ : ℝ → ℝ) (k : ℕ) (y : Spacetime) : ℝ :=
  bump (((k : ℝ) + 1)⁻¹ • spatial y) * θ (time y)

lemma win_smooth {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (k : ℕ) : ContDiff ℝ ∞ (win θ k) := by
  have h1 : ContDiff ℝ ∞ fun y : Spacetime => ((k : ℝ) + 1)⁻¹ • spL y :=
    (((k : ℝ) + 1)⁻¹ • spL).contDiff
  have h2 : ContDiff ℝ ∞ (time : Spacetime → ℝ) := by unfold time; fun_prop
  exact (bump.contDiff.comp h1).mul (hθ.comp h2)

lemma norm_sq_split (y : Spacetime) : ‖y‖ ^ 2 = ‖spatial y‖ ^ 2 + time y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [spatial, time, timeAxis]

lemma win_compact {θ : ℝ → ℝ} {A : ℝ} (hθ : ∀ t, A < |t| → θ t = 0) (k : ℕ) :
    HasCompactSupport (win θ k) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Spacetime) (2 * (k + 1) + |A|))
    fun y hy => ?_
  by_contra h
  have h1 : bump (((k : ℝ) + 1)⁻¹ • spatial y) ≠ 0 := left_ne_zero_of_mul h
  have h2 : θ (time y) ≠ 0 := right_ne_zero_of_mul h
  have h3 : |time y| ≤ |A| := (not_lt.1 fun h' => h2 (hθ _ h')).trans (le_abs_self A)
  have h4 : ‖spatial y‖ ≤ 2 * (k + 1) := by
    have : ((k : ℝ) + 1)⁻¹ • spatial y ∈ ball (0 : Space) 2 := by
      have := bump.support_eq ▸ (Function.mem_support.2 h1)
      exact this
    rw [mem_ball, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
      inv_mul_lt_iff₀ (by positivity)] at this
    linarith
  refine hy (mem_closedBall_zero_iff.2 (abs_le_of_sq_le_sq' ?_ (by positivity)).2)
  rw [norm_sq_split]
  have h5 : time y ^ 2 ≤ |A| ^ 2 := by rw [← sq_abs]; gcongr
  have h6 : ‖spatial y‖ ^ 2 ≤ (2 * ((k : ℝ) + 1)) ^ 2 := by gcongr
  nlinarith [abs_nonneg A, mul_nonneg (show (0 : ℝ) ≤ 2 * (k + 1) by positivity) (abs_nonneg A)]

lemma win_time {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (k : ℕ) (y : Spacetime) :
    Maxwell.partialD 3 (win θ k) y = bump (((k : ℝ) + 1)⁻¹ • spatial y) * deriv θ (time y) := by
  have h1 := ((win_smooth hθ k).differentiable (by simp) y).hasFDerivAt.hasLineDerivAt
    (EuclideanSpace.single (3 : Axis) (1 : ℝ))
  have hs : ∀ r : ℝ, spatial (y + r • EuclideanSpace.single (3 : Axis) (1 : ℝ)) = spatial y := by
    intro r
    ext j
    have : j.castSucc ≠ (3 : Axis) := (Fin.castSucc_lt_last j).ne
    simp [spatial, this]
  have ht : ∀ r : ℝ, time (y + r • EuclideanSpace.single (3 : Axis) (1 : ℝ)) = time y + r := by
    intro r
    change (y + r • EuclideanSpace.single (3 : Axis) (1 : ℝ)) 3 = y 3 + r
    simp
  have h2 : HasLineDerivAt ℝ (win θ k) (bump (((k : ℝ) + 1)⁻¹ • spatial y) * deriv θ (time y)) y
      (EuclideanSpace.single (3 : Axis) (1 : ℝ)) := by
    have h3 : HasDerivAt (fun r : ℝ => θ (time y + r)) (deriv θ (time y)) 0 := by
      have h4 : HasDerivAt θ (deriv θ (time y)) (time y + 0) := by
        rw [add_zero]
        exact (hθ.differentiable (by simp) _).hasDerivAt
      exact h4.comp_const_add (time y) 0
    refine (h3.const_mul _).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    simp only [win, hs, ht]
  exact h1.unique h2

lemma win_space {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (k : ℕ) (y : Spacetime) {a : Axis}
    (ha : a ≠ 3) : Maxwell.partialD a (win θ k) y =
      ((k : ℝ) + 1)⁻¹ * fderiv ℝ bump (((k : ℝ) + 1)⁻¹ • spatial y)
        (spatial (EuclideanSpace.single a 1)) * θ (time y) := by
  have h1 := ((win_smooth hθ k).differentiable (by simp) y).hasFDerivAt.hasLineDerivAt
    (EuclideanSpace.single a (1 : ℝ))
  have ht : ∀ r : ℝ, time (y + r • EuclideanSpace.single a (1 : ℝ)) = time y := by
    intro r
    change (y + r • EuclideanSpace.single a (1 : ℝ)) 3 = y 3
    simp [Ne.symm ha]
  have h2 : HasLineDerivAt ℝ (win θ k) (((k : ℝ) + 1)⁻¹ *
      fderiv ℝ bump (((k : ℝ) + 1)⁻¹ • spatial y) (spatial (EuclideanSpace.single a 1)) *
        θ (time y)) y (EuclideanSpace.single a (1 : ℝ)) := by
    have h3 := ((bump_smooth.differentiable (by simp)
      (((k : ℝ) + 1)⁻¹ • spatial y)).hasFDerivAt).hasLineDerivAt
      (((k : ℝ) + 1)⁻¹ • spatial (EuclideanSpace.single a (1 : ℝ)))
    rw [map_smul, smul_eq_mul] at h3
    have h4 : HasDerivAt (fun r : ℝ => bump (((k : ℝ) + 1)⁻¹ • spatial y +
      r • ((k : ℝ) + 1)⁻¹ • spatial (EuclideanSpace.single a (1 : ℝ)))) _ 0 := h3
    refine (h4.mul_const (θ (time y))).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    simp only [win, ht]
    congr 2
    simp only [← spL_apply]
    rw [map_add, map_smul, smul_add, smul_comm r]
  exact h1.unique h2

end slab

section
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- **The Euclidean slab identity.** The charge in a time zone after the points of the group `I`
minus the charge in a time zone before them is the sum of the derivatives in these points. -/
theorem slab {order : ℕ → ℕ} (hp : Props T order) {s : Axis → Axis → T.Field 4}
    (hw : EuclidWard T s) {n : ℕ} (f : Fin (n + 1) → T.Tag) {x : Points (n + 1)}
    (hx : x ∈ WilsonFamily.separated (n + 1)) {M ρ : ℝ}
    (hdec : ∀ (a : Axis) (y : Spacetime), ρ ≤ ‖y‖ →
      ‖stressCorrelation T (some T.selected) s f x a 0 y‖ ≤ M * (1 + ‖y‖) ^ (-5 : ℝ))
    {ρ₁ ρ₂ : ℝ → ℝ} {a b c d : ℝ} (hz : Zones ρ₁ ρ₂ a b c d) (I : Finset (Fin (n + 1)))
    (hI : ∀ i ∈ I, b < time (x i) ∧ time (x i) < c)
    (hI' : ∀ i ∉ I, time (x i) < a ∨ d < time (x i)) :
    Integrable (fun y : Spacetime => ((ρ₁ (time y) - ρ₂ (time y) : ℝ) : ℂ) *
      stressCorrelation T (some T.selected) s f x 3 0 y) ∧
    ∫ y : Spacetime, ((ρ₁ (time y) - ρ₂ (time y) : ℝ) : ℂ) *
      stressCorrelation T (some T.selected) s f x 3 0 y =
    ∑ i ∈ I, fderiv ℝ (T.correlation (some T.selected) f) x
      (PiLp.single 2 i (EuclideanSpace.single 0 1)) := by
  classical
  let S := fun a : Axis => stressCorrelation T (some T.selected) s f x a 0
  have hS : ∀ a, ContDiffOn ℝ ∞ (S a) (away x) := fun a => stress_smooth T hp s f hx a 0
  let θ := prim ρ₁ ρ₂ (a - 1)
  have hθ : ContDiff ℝ ∞ θ := prim_smooth hz.s1 hz.s2 _
  have hθd : ∀ t, deriv θ t = ρ₂ t - ρ₁ t := fun t =>
    (prim_deriv hz.s1.continuous hz.s2.continuous _ t).deriv
  have hab := hz.ab; have hbc := hz.bc; have hcd := hz.cd
  let A := |a| + |d|
  have hθ0 : ∀ t, A < |t| → θ t = 0 := by
    intro t ht
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h] at ht
      exact prim_after hz (by linarith [le_abs_self d, abs_nonneg a])
    · rw [abs_of_neg h] at ht
      exact prim_before hz (by linarith [neg_abs_le a, abs_nonneg d])
  -- near a point the profile is constant
  have hθx : ∀ i, ∀ᶠ t in 𝓝 (time (x i)), θ t = if i ∈ I then 1 else 0 := by
    intro i
    by_cases hi : i ∈ I
    · simp only [hi, if_true]
      filter_upwards [Ioo_mem_nhds (hI i hi).1 (hI i hi).2] with t ht
      exact prim_between hz ht.1.le ht.2
    · simp only [hi, if_false]
      rcases hI' i hi with h | h
      · filter_upwards [Iio_mem_nhds h] with t ht using prim_before hz ht
      · filter_upwards [Ioi_mem_nhds h] with t ht using prim_after hz (le_of_lt ht)
  have hct : Continuous (time : Spacetime → ℝ) := by unfold time; fun_prop
  have hcs : Continuous (spatial : Spacetime → Space) := spL.continuous
  have hsn : ∀ y : Spacetime, ‖spatial y‖ ≤ ‖y‖ := fun y => by
    refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg y)).2
    rw [norm_sq_split]
    nlinarith [sq_nonneg (time y)]
  have hflat : ∀ᶠ k : ℕ in atTop, Flat x (win θ k) fun j => if j ∈ I then 1 else 0 := by
    have h1 : ∀ᶠ k : ℕ in atTop, ∀ i, ‖x i‖ < (k : ℝ) + 1 := by
      refine eventually_all.2 fun i => ?_
      filter_upwards [eventually_ge_atTop ⌈‖x i‖⌉₊] with k hk
      exact (Nat.ceil_le.1 hk).trans_lt (lt_add_one _)
    filter_upwards [h1] with k hk
    refine ⟨win_smooth hθ k, win_compact hθ0 k, fun i => ?_⟩
    have h2 : ∀ᶠ y in 𝓝 (x i), ‖spatial y‖ < (k : ℝ) + 1 :=
      hcs.norm.continuousAt.eventually (gt_mem_nhds ((hsn _).trans_lt (hk i)))
    filter_upwards [h2, hct.continuousAt.eventually (hθx i)] with y h3 h4
    have h5 : bump (((k : ℝ) + 1)⁻¹ • spatial y) = 1 := by
      refine bump.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ?_)
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
      exact (inv_mul_le_iff₀ (by positivity)).2 (by simpa [bump] using h3.le)
    simp only [win, h5, one_mul]
    exact h4
  -- the two kinds of terms
  have hM : Integrable fun y : Spacetime => (1 + ‖y‖) ^ (-5 : ℝ) := by
    refine integrable_one_add_norm ?_
    simp
    norm_num
  have hbb : ∀ z, ‖(bump z : ℝ)‖ ≤ 1 := fun z => by
    rw [Real.norm_of_nonneg bump.nonneg]
    exact bump.le_one
  -- the time term
  let D : Spacetime → ℂ := fun y => ((ρ₂ (time y) - ρ₁ (time y) : ℝ) : ℂ)
  have hDs : ContDiff ℝ ∞ D := by
    have h2 : ContDiff ℝ ∞ (time : Spacetime → ℝ) := by unfold time; fun_prop
    exact Complex.ofRealCLM.contDiff.comp ((hz.s2.comp h2).sub (hz.s1.comp h2))
  have hDx : tsupport D ⊆ away x := by
    intro y hy i hi
    subst hi
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ hy
    have h1 : ∀ᶠ t in 𝓝 (time (x i)), ρ₂ t - ρ₁ t = 0 := by
      by_cases hi : i ∈ I
      · filter_upwards [Ioo_mem_nhds (hI i hi).1 (hI i hi).2] with t ht
        rw [hz.z2 t fun h => absurd h.2 (not_le.2 ht.1), hz.z1 t fun h => absurd h.1 (not_le.2 ht.2),
          sub_zero]
      · rcases hI' i hi with h | h
        · filter_upwards [Iio_mem_nhds h] with t ht
          have ht : t < a := ht
          rw [hz.z2 t fun h => absurd h.1 (not_le.2 ht), hz.z1 t fun h => by linarith [h.1],
            sub_zero]
        · filter_upwards [Ioi_mem_nhds h] with t ht
          have ht : d < t := ht
          rw [hz.z2 t fun h => by linarith [h.2], hz.z1 t fun h => absurd h.2 (not_le.2 ht),
            sub_zero]
    filter_upwards [hct.continuousAt.eventually h1] with y hy
    simp only [D, hy, Complex.ofReal_zero, Pi.zero_apply]
  have hDc : Continuous fun y => D y * S 3 y := (smooth_mul (away_open x) hDs hDx (hS 3)).continuous
  have hDb : ∃ B, ∀ y, ‖D y‖ ≤ B := by
    have h1 : HasCompactSupport fun t => ρ₂ t - ρ₁ t :=
      (HasCompactSupport.intro isCompact_Icc hz.z2).sub (HasCompactSupport.intro isCompact_Icc hz.z1)
    obtain ⟨B, hB⟩ := h1.exists_bound_of_continuous (hz.s2.continuous.sub hz.s1.continuous)
    exact ⟨B, fun y => (Complex.norm_real _).trans_le (hB (time y))⟩
  obtain ⟨B, hB⟩ := hDb
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hDi : Integrable fun y => D y * S 3 y := by
    refine (hDc.locallyIntegrable).integrable_of_isBigO_cocompact (g := fun y => (1 + ‖y‖) ^ (-5 : ℝ))
      ?_ (hM.integrableAtFilter _)
    refine Asymptotics.IsBigO.of_bound (B * M) ?_
    have h1 : ∀ᶠ y : Spacetime in cocompact Spacetime, ρ ≤ ‖y‖ :=
      tendsto_norm_cocompact_atTop.eventually_ge_atTop ρ
    filter_upwards [h1] with y hy
    rw [norm_mul, Real.norm_of_nonneg (by positivity), mul_assoc]
    exact mul_le_mul (hB y) (hdec 3 y hy) (norm_nonneg _) hB0
  have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have t3 : Tendsto (fun k : ℕ => ∫ y, ((Maxwell.partialD 3 (win θ k) y : ℝ) : ℂ) * S 3 y) atTop
      (𝓝 (∫ y, D y * S 3 y)) := by
    have e : ∀ k y, ((Maxwell.partialD 3 (win θ k) y : ℝ) : ℂ) * S 3 y =
        ((bump (((k : ℝ) + 1)⁻¹ • spatial y) : ℝ) : ℂ) * (D y * S 3 y) := by
      intro k y
      rw [win_time hθ, hθd]
      simp only [D]
      push_cast
      ring
    simp_rw [e]
    refine tendsto_integral_of_dominated_convergence (fun y => ‖D y * S 3 y‖) (fun k => ?_)
      hDi.norm (fun k => Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
    · refine ((Complex.continuous_ofReal.comp (bump.continuous.comp ?_)).mul hDc).aestronglyMeasurable
      exact (((k : ℝ) + 1)⁻¹ • spL).continuous
    · rw [norm_mul, Complex.norm_real]
      exact mul_le_of_le_one_left (norm_nonneg _) (hbb _)
    · have h1 : Tendsto (fun k : ℕ => bump (((k : ℝ) + 1)⁻¹ • spatial y)) atTop (𝓝 (bump 0)) := by
        refine (bump.continuous.tendsto 0).comp ?_
        simpa using hinv.smul_const (spatial y)
      have h2 : bump (0 : Space) = 1 := bump.one_of_mem_closedBall (by simp [bump])
      rw [h2] at h1
      have h3 := ((Complex.continuous_ofReal.tendsto 1).comp h1).mul_const (D y * S 3 y)
      simpa using h3
  -- the side terms
  have ts : ∀ a : Axis, a ≠ 3 → Tendsto (fun k : ℕ =>
      ∫ y, ((Maxwell.partialD a (win θ k) y : ℝ) : ℂ) * S a y) atTop (𝓝 0) := by
    intro a ha
    obtain ⟨B1, hB1⟩ : ∃ B1, ∀ z, ‖fderiv ℝ bump z (spatial (EuclideanSpace.single a 1))‖ ≤ B1 :=
      (bump.hasCompactSupport.fderiv_apply (𝕜 := ℝ) _).exists_bound_of_continuous
        ((bump_smooth.continuous_fderiv (by simp)).clm_apply continuous_const)
    obtain ⟨B2, hB2⟩ : ∃ B2, ∀ t, ‖θ t‖ ≤ B2 := by
      refine HasCompactSupport.exists_bound_of_continuous (HasCompactSupport.intro
        (isCompact_Icc (a := -A) (b := A)) fun t ht => hθ0 t ?_) hθ.continuous
      by_contra h
      exact ht (abs_le.1 (not_lt.1 h))
    have h10 : 0 ≤ B1 := (norm_nonneg _).trans (hB1 0)
    have h20 : 0 ≤ B2 := (norm_nonneg _).trans (hB2 0)
    have hbound : ∀ᶠ k : ℕ in atTop, ∀ y, ‖((Maxwell.partialD a (win θ k) y : ℝ) : ℂ) * S a y‖ ≤
        ((k : ℝ) + 1)⁻¹ * (B1 * B2 * |M|) * (1 + ‖y‖) ^ (-5 : ℝ) := by
      filter_upwards [eventually_ge_atTop ⌈ρ⌉₊] with k hk y
      have hk : ρ ≤ k := Nat.ceil_le.1 hk
      rw [win_space hθ k y ha]
      by_cases hy : ‖spatial y‖ < (k : ℝ) + 1
      · have h1 : fderiv ℝ bump (((k : ℝ) + 1)⁻¹ • spatial y) = 0 := by
          have h2 : (bump : Space → ℝ) =ᶠ[𝓝 (((k : ℝ) + 1)⁻¹ • spatial y)] fun _ => 1 := by
            have h3 : ((k : ℝ) + 1)⁻¹ • spatial y ∈ ball (0 : Space) 1 := by
              rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
              exact (inv_mul_lt_iff₀ (by positivity)).2 (by simpa using hy)
            filter_upwards [isOpen_ball.mem_nhds h3] with z hz
            exact bump.one_of_mem_closedBall (ball_subset_closedBall hz)
          rw [h2.fderiv_eq]
          simp
        rw [h1]
        simp only [ContinuousLinearMap.zero_apply, mul_zero, zero_mul, Complex.ofReal_zero, norm_zero]
        positivity
      · have h1 : ρ ≤ ‖y‖ := by linarith [hsn y, not_lt.1 hy]
        rw [norm_mul, Complex.norm_real, norm_mul, norm_mul, norm_inv,
          Real.norm_of_nonneg (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)]
        have h3 : ‖S a y‖ ≤ |M| * (1 + ‖y‖) ^ (-5 : ℝ) :=
          (hdec a y h1).trans (mul_le_mul_of_nonneg_right (le_abs_self M) (by positivity))
        calc _ ≤ ((k : ℝ) + 1)⁻¹ * B1 * B2 * (|M| * (1 + ‖y‖) ^ (-5 : ℝ)) := by
              gcongr
              · exact hB1 _
              · exact hB2 _
          _ = _ := by ring
    have h1 : Tendsto (fun k : ℕ => ∫ y : Spacetime,
        ((k : ℝ) + 1)⁻¹ * (B1 * B2 * |M|) * (1 + ‖y‖) ^ (-5 : ℝ)) atTop (𝓝 0) := by
      simp_rw [integral_const_mul]
      have := (hinv.mul_const (B1 * B2 * |M|)).mul_const (∫ y : Spacetime, (1 + ‖y‖) ^ (-5 : ℝ))
      simpa using this
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hbound] with k hk
    exact norm_integral_le_of_norm_le (hM.const_mul _) (Eventually.of_forall hk)
  have tall : Tendsto (fun k : ℕ => pair S (win θ k)) atTop (𝓝 (∫ y, D y * S 3 y)) := by
    have h1 : Tendsto (fun k : ℕ => pair S (win θ k)) atTop
        (𝓝 (∑ a : Axis, if a = 3 then ∫ y, D y * S 3 y else 0)) := by
      refine tendsto_finsetSum _ fun a _ => ?_
      by_cases ha : a = 3
      · subst ha
        simpa using t3
      · simpa [ha] using ts a ha
    simpa using h1
  have hconst : ∀ᶠ k : ℕ in atTop, pair S (win θ k) =
      -∑ i ∈ I, fderiv ℝ (T.correlation (some T.selected) f) x
        (PiLp.single 2 i (EuclideanSpace.single 0 1)) := by
    filter_upwards [hflat] with k hk
    rw [← ward_group T hp hw f hx I hk, neg_neg]
  have hval := tendsto_nhds_unique tall (tendsto_const_nhds.congr' (hconst.mono fun k h => h.symm))
  have hneg : ∀ y : Spacetime, ((ρ₁ (time y) - ρ₂ (time y) : ℝ) : ℂ) * S 3 y = -(D y * S 3 y) := by
    intro y
    simp only [D]
    push_cast
    ring
  constructor
  · exact (hDi.neg).congr (Eventually.of_forall fun y => (hneg y).symm)
  · change ∫ y : Spacetime, ((ρ₁ (time y) - ρ₂ (time y) : ℝ) : ℂ) * S 3 y = _
    simp_rw [hneg]
    rw [integral_neg, hval, neg_neg]

end

section
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- Vanishing on half of the imaginary segment is enough. -/
lemma strip_zero_pos {L : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ) (hL : DifferentiableOn ℂ L (strip δ))
    (h0 : ∀ t : ℝ, 0 < t → t < δ → L (t * Complex.I) = 0) : ∀ w ∈ strip δ, L w = 0 := by
  have ha := hL.analyticOnNhd (strip_open δ)
  refine ha.eqOn_zero_of_preconnected_of_frequently_eq_zero (strip_preconnected δ) (z₀ := 0)
    (by simpa [strip] using hδ) ?_
  let u : ℕ → ℝ := fun k => δ / (k + 2)
  have hu0 : ∀ k, 0 < u k := fun k => by positivity
  have hut : Tendsto u atTop (𝓝 0) := by
    refine Tendsto.div_atTop tendsto_const_nhds ?_
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun k => (u k : ℂ) * Complex.I) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
    · have : Tendsto (fun k => ((u k : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).comp hut
      simpa using this.mul_const Complex.I
    · exact mul_ne_zero (by exact_mod_cast (hu0 k).ne') Complex.I_ne_zero
  refine h2.frequently (Eventually.of_forall fun k => h0 _ (hu0 k) ?_).frequently
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- Insert a point in a configuration. -/
def join {m : ℕ} (p : Fin (m + 1)) (y : Spacetime) (x : Points m) : Points (m + 1) :=
  WithLp.toLp 2 (Fin.insertNth (α := fun _ => Spacetime) p y x.ofLp)

/-- Insert an entry in a list of entries. -/
def ins {α : Type} {m : ℕ} (p : Fin (m + 1)) (a : α) (f : Fin m → α) : Fin (m + 1) → α :=
  Fin.insertNth (α := fun _ => α) p a f

@[simp] lemma ins_same {α : Type} {m : ℕ} (p : Fin (m + 1)) (a : α) (f : Fin m → α) :
    ins p a f p = a := Fin.insertNth_apply_same _ _ _
@[simp] lemma ins_succ {α : Type} {m : ℕ} (p : Fin (m + 1)) (a : α) (f : Fin m → α) (i : Fin m) :
    ins p a f (p.succAbove i) = f i := Fin.insertNth_apply_succAbove _ _ _ _
@[simp] lemma join_same {m : ℕ} (p : Fin (m + 1)) (y : Spacetime) (x : Points m) :
    join p y x p = y := by
  unfold join
  exact Fin.insertNth_apply_same (α := fun _ => Spacetime) p y x.ofLp
@[simp] lemma join_succ {m : ℕ} (p : Fin (m + 1)) (y : Spacetime) (x : Points m) (i : Fin m) :
    join p y x (p.succAbove i) = x i := by
  unfold join
  exact Fin.insertNth_apply_succAbove (α := fun _ => Spacetime) p y x.ofLp i

lemma join_time {m : ℕ} (p : Fin (m + 1)) (y : Spacetime) (x : Points m) (i : Fin (m + 1)) :
    time (join p y x i) = ins p (time y) (fun i => time (x i)) i := by
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove p i <;> simp

lemma join_cont {m : ℕ} (p : Fin (m + 1)) :
    Continuous fun q : Spacetime × Points m => join p q.1 q.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  obtain rfl | ⟨i, rfl⟩ := Fin.eq_self_or_eq_succAbove p i
  · simpa using continuous_fst
  · have : Continuous fun q : Spacetime × Points m => q.2 i :=
      (PiLp.continuous_apply 2 _ i).comp continuous_snd
    simpa using this

/-- Bounded times stay in the tube. -/
lemma seg_mem_time {N : ℕ} {s : Fin N → ℝ} {R δ : ℝ}
    (hδ : ∀ t : Fin N → ℝ, (∀ i, |t i| ≤ R) → ∀ y : ℝ, |y| < δ → StrictMono fun i => s i + y * t i)
    {x : Points N} (hx : ∀ i, |time (x i)| ≤ R) {w : ℂ} (hw : w ∈ strip δ) :
    seg s w x ∈ Hierarchy.orderedTube N := by
  have := hδ (fun i => time (x i)) hx w.im hw
  change StrictMono fun i => (seg s w x i).im
  convert this using 2 with i
  simp [seg]
  ring

/-- Local decay of a continued correlation in the position of one insertion. -/
def SlotDom {m : ℕ} (V : Fin (m + 1) → T.Tag) (p : Fin (m + 1)) : Prop :=
  ∀ z ∈ Hierarchy.orderedTube (m + 1), ∀ R : ℝ, ∃ ε : ℝ, 0 < ε ∧ ∃ M : ℝ,
    ∀ x : Points m, ‖x‖ ≤ R → ∀ y : Spacetime, ∀ w ∈ ball z ε,
      ‖T.continuation V w (Hierarchy.spatialPoints (join p y x))‖ ≤
        M * (1 + ‖spatial y‖) ^ (-5 : ℝ)

/-- Time slab times ball. -/
def slabMeas (m : ℕ) (R : ℝ) : Measure (Spacetime × Points m) :=
  (volume.restrict {y : Spacetime | |time y| ≤ R}).prod (volume.restrict (ball (0 : Points m) R))

lemma time_cont : Continuous (time : Spacetime → ℝ) := by unfold time; fun_prop

lemma slab_closed (R : ℝ) : MeasurableSet {y : Spacetime | |time y| ≤ R} :=
  (isClosed_le time_cont.abs continuous_const).measurableSet

lemma slab_mem (m : ℕ) (R : ℝ) : ∀ᵐ q ∂(slabMeas m R), |time q.1| ≤ R ∧ ‖q.2‖ < R := by
  unfold slabMeas
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem ((slab_closed R).prod measurableSet_ball)] with q hq
  exact ⟨hq.1, by simpa using hq.2⟩

lemma join_bound {m : ℕ} (p : Fin (m + 1)) {y : Spacetime} {x : Points m} {R : ℝ}
    (h1 : |time y| ≤ R) (h2 : ‖x‖ ≤ R) (i : Fin (m + 1)) : |time (join p y x i)| ≤ R := by
  rw [join_time]
  obtain rfl | ⟨i, rfl⟩ := Fin.eq_self_or_eq_succAbove p i
  · simpa using h1
  · simpa using (time_le x i).trans h2

/-- The family with one inserted point. -/
def jam {m : ℕ} (V : Fin (m + 1) → T.Tag) (σ : Fin (m + 1) → ℝ) (p : Fin (m + 1)) (w : ℂ)
    (q : Spacetime × Points m) : ℂ := fam T V σ w (join p q.1 q.2)

lemma jam_holo {order : ℕ → ℕ} (hp : Props T order) {m : ℕ} (V : Fin (m + 1) → T.Tag)
    {σ : Fin (m + 1) → ℝ} (p : Fin (m + 1)) {R δ : ℝ}
    (hδ : ∀ t : Fin (m + 1) → ℝ, (∀ i, |t i| ≤ R) → ∀ y : ℝ, |y| < δ →
      StrictMono fun i => σ i + y * t i) :
    ∀ᵐ q ∂(slabMeas m R), DifferentiableOn ℂ (fun w => jam T V σ p w q) (strip δ) := by
  filter_upwards [slab_mem m R] with q hq
  refine (hp.reconstruction.analytic V (Hierarchy.spatialPoints (join p q.1 q.2))).comp
    (f := fun w => seg σ w (join p q.1 q.2)) ?_ fun w hw =>
      seg_mem_time hδ (join_bound p hq.1 hq.2.le) hw
  refine Differentiable.differentiableOn (differentiable_pi.2 fun i => ?_)
  unfold seg
  fun_prop

lemma jam_meas {order : ℕ → ℕ} (hp : Props T order) {m : ℕ} (V : Fin (m + 1) → T.Tag)
    {σ : Fin (m + 1) → ℝ} (p : Fin (m + 1)) {R δ : ℝ} (hδ0 : 0 < δ)
    (hδ : ∀ t : Fin (m + 1) → ℝ, (∀ i, |t i| ≤ R) → ∀ y : ℝ, |y| < δ →
      StrictMono fun i => σ i + y * t i) :
    ∀ w ∈ strip δ, AEStronglyMeasurable (jam T V σ p w) (slabMeas m R) := by
  refine meas_strip hδ0 (jam_holo T hp V p hδ) fun τ hτ => ?_
  have hord : ∀ q ∈ {y : Spacetime | |time y| ≤ R} ×ˢ ball (0 : Points m) R,
      StrictMono fun i => time (conf σ τ (join p q.1 q.2) i) := by
    intro q hq
    simp_rw [conf_time]
    exact hδ _ (join_bound p hq.1 (by simpa using (mem_ball.1 hq.2).le)) τ hτ
  unfold slabMeas
  rw [Measure.prod_restrict]
  refine ContinuousOn.aestronglyMeasurable ?_ ((slab_closed R).prod measurableSet_ball)
  refine ContinuousOn.congr (f := fun q : Spacetime × Points m =>
    T.correlation (some T.selected) V (conf σ τ (join p q.1 q.2))) ?_
    fun q hq => fam_imag T hp V (hord q hq)
  exact (hp.reconstruction.smooth _ V).continuousOn.comp
    ((conf_smooth σ τ).continuous.comp (join_cont p)).continuousOn
    fun q hq => ordered_separated (hord q hq)

lemma weight_slab {y : Spacetime} {R : ℝ} (h : |time y| ≤ R) :
    (1 + ‖spatial y‖) ^ (-5 : ℝ) ≤ (1 + R) ^ (5 : ℝ) * (1 + ‖y‖) ^ (-5 : ℝ) := by
  have hR : 0 ≤ R := (abs_nonneg _).trans h
  have h1 : ‖y‖ ≤ ‖spatial y‖ + |time y| := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [norm_sq_split, ← sq_abs (time y)]
    nlinarith [mul_nonneg (norm_nonneg (spatial y)) (abs_nonneg (time y))]
  have h2 : 1 + ‖y‖ ≤ (1 + R) * (1 + ‖spatial y‖) := by
    nlinarith [mul_nonneg hR (norm_nonneg (spatial y))]
  have h3 : (1 + ‖y‖) ^ (5 : ℝ) ≤ (1 + R) ^ (5 : ℝ) * (1 + ‖spatial y‖) ^ (5 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) h2 (by norm_num)
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  linarith

lemma weight_int : Integrable fun y : Spacetime => (1 + ‖y‖) ^ (-5 : ℝ) := by
  refine integrable_one_add_norm ?_
  simp
  norm_num

lemma jam_dom {m : ℕ} {V : Fin (m + 1) → T.Tag} {p : Fin (m + 1)} (hV : SlotDom T V p)
    {σ : Fin (m + 1) → ℝ} {R δ : ℝ} (hR : 0 ≤ R)
    (hδ : ∀ t : Fin (m + 1) → ℝ, (∀ i, |t i| ≤ R) → ∀ y : ℝ, |y| < δ →
      StrictMono fun i => σ i + y * t i) :
    Dominated (jam T V σ p) δ (slabMeas m R) := by
  intro c hc
  have h0 : ∀ z : Fin (m + 1) → ℂ, ∃ ε : ℝ, 0 < ε ∧ ∃ M : ℝ,
      (z ∈ Hierarchy.orderedTube (m + 1) → ∀ x : Points m, ‖x‖ ≤ R → ∀ y : Spacetime,
        ∀ w ∈ ball z ε, ‖T.continuation V w (Hierarchy.spatialPoints (join p y x))‖ ≤
          M * (1 + ‖spatial y‖) ^ (-5 : ℝ)) := by
    intro z
    by_cases hz : z ∈ Hierarchy.orderedTube (m + 1)
    · obtain ⟨ε, hε, M, h⟩ := hV z hz R
      exact ⟨ε, hε, M, fun _ => h⟩
    · exact ⟨1, one_pos, 0, fun h => absurd h hz⟩
  choose ε hε M h using h0
  let zt : ℝ × Points m → Fin (m + 1) → ℂ := fun q i =>
    ((ins p q.1 (fun i => time (q.2 i)) i : ℝ) : ℂ) * c + (σ i : ℂ) * Complex.I
  have hzt : ∀ y x, seg σ c (join p y x) = zt (time y, x) := by
    intro y x
    funext i
    simp only [seg, zt, join_time]
  have hcont : Continuous zt := by
    refine continuous_pi fun i => ?_
    have h9 : Continuous fun q : ℝ × Points m => ins p q.1 (fun i => time (q.2 i)) i := ?_
    · exact ((Complex.continuous_ofReal.comp h9).mul continuous_const).add continuous_const
    obtain rfl | ⟨i, rfl⟩ := Fin.eq_self_or_eq_succAbove p i
    · simpa using continuous_fst
    · have : Continuous fun q : ℝ × Points m => time (q.2 i) :=
        time_cont.comp ((PiLp.continuous_apply 2 _ i).comp continuous_snd)
      simpa using this
  obtain ⟨t, htZ, hcov⟩ := ((isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_closedBall (0 : Points m) R) |>.image hcont).elim_nhds_subcover
    (fun z => ball z (ε z / 2)) fun z _ => ball_mem_nhds z (half_pos (hε z))
  have h1 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ z ∈ t, ρ < ε z / 2 :=
    (Filter.eventually_all_finset t).2 fun z _ =>
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos (hε z)))
  obtain ⟨ρ, hρt, hρ⟩ := (h1.and self_mem_nhdsWithin).exists
  have hρ : 0 < ρ := hρ
  have htube : ∀ z ∈ t, z ∈ Hierarchy.orderedTube (m + 1) := by
    intro z hz
    obtain ⟨q, hq, rfl⟩ := htZ z hz
    have h2 : zt q = seg σ c (join p (EuclideanSpace.single 3 q.1) q.2) := by
      have h3 : time (EuclideanSpace.single 3 q.1 : Spacetime) = q.1 := by simp [time, timeAxis]
      rw [hzt, h3]
    rw [h2]
    refine seg_mem_time hδ (join_bound p ?_ (by simpa using hq.2)) hc
    simpa [time, timeAxis, abs_le] using hq.1
  have : IsFiniteMeasure (volume.restrict (ball (0 : Points m) R)) :=
    ⟨by simpa using measure_ball_lt_top⟩
  let M' := (∑ z ∈ t, |M z|) * (1 + R) ^ (5 : ℝ)
  refine ⟨ρ / (R + 1), by positivity, fun q => M' * (1 + ‖q.1‖) ^ (-5 : ℝ),
    (weight_int.restrict.const_mul M').comp_fst _, ?_⟩
  filter_upwards [slab_mem m R] with q hq w hw
  have hq1 : (time q.1, q.2) ∈ Icc (-R) R ×ˢ closedBall (0 : Points m) R :=
    ⟨abs_le.1 hq.1, by simpa using hq.2.le⟩
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hcov ⟨_, hq1, rfl⟩)
  have h3 : dist (seg σ w (join p q.1 q.2)) (seg σ c (join p q.1 q.2)) ≤ ρ := by
    refine (dist_pi_le_iff hρ.le).2 fun i => ?_
    rw [dist_eq_norm]
    have e : seg σ w (join p q.1 q.2) i - seg σ c (join p q.1 q.2) i =
        (time (join p q.1 q.2 i) : ℂ) * (w - c) := by unfold seg; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h4 : ‖w - c‖ ≤ ρ / (R + 1) := by
      rw [← dist_eq_norm]; exact (mem_ball.1 hw).le
    calc |time (join p q.1 q.2 i)| * ‖w - c‖ ≤ (R + 1) * (ρ / (R + 1)) :=
          mul_le_mul (by linarith [join_bound p hq.1 hq.2.le i]) h4 (norm_nonneg _) (by positivity)
      _ = ρ := by field_simp
  have h5 : seg σ w (join p q.1 q.2) ∈ ball z (ε z) := by
    refine mem_ball.2 ((dist_triangle _ (seg σ c (join p q.1 q.2)) _).trans_lt ?_)
    have h6 := mem_ball.1 hxz
    rw [← hzt] at h6
    have := hρt z hz
    linarith
  refine (h z (htube z hz) q.2 hq.2.le q.1 _ h5).trans ?_
  have h7 : M z ≤ ∑ z ∈ t, |M z| := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun z => |M z|) (fun z _ => abs_nonneg _) hz)
  calc M z * (1 + ‖spatial q.1‖) ^ (-5 : ℝ)
      ≤ (∑ z ∈ t, |M z|) * ((1 + R) ^ (5 : ℝ) * (1 + ‖q.1‖) ^ (-5 : ℝ)) :=
        mul_le_mul h7 (weight_slab hq.1) (by positivity)
          (Finset.sum_nonneg fun z _ => abs_nonneg _)
    _ = M' * (1 + ‖q.1‖) ^ (-5 : ℝ) := by simp only [M']; ring

end

section
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- Rescale the time of a point and move it to height `γ`. -/
def mv (γ τ : ℝ) (y : Spacetime) : Spacetime := resc1 τ y + EuclideanSpace.single (3 : Axis) γ

lemma mv_apply (γ τ : ℝ) (y : Spacetime) (j : Axis) :
    mv γ τ y j = if j = 3 then γ + τ * y 3 else y j := by
  change y j + (τ - 1) * (y 3 * (EuclideanSpace.single (3 : Axis) (1 : ℝ) : Spacetime) j) +
    (EuclideanSpace.single (3 : Axis) γ : Spacetime) j = _
  by_cases h : j = 3
  · subst h
    simp
    ring
  · simp [h]

lemma mv_time (γ τ : ℝ) (y : Spacetime) : time (mv γ τ y) = γ + τ * time y := by
  change mv γ τ y 3 = γ + τ * y 3
  rw [mv_apply]
  simp

lemma conf_apply {N : ℕ} (s : Fin N → ℝ) (τ : ℝ) (x : Points N) (i : Fin N) :
    conf s τ x i = mv (s i) τ (x i) := rfl

lemma conf_join {m : ℕ} (p : Fin (m + 1)) (γ : ℝ) (a : Fin m → ℝ) (τ : ℝ) (y : Spacetime)
    (x : Points m) : conf (ins p γ a) τ (join p y x) = join p (mv γ τ y) (conf a τ x) := by
  ext i : 1
  rw [conf_apply]
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove p i
  · simp
  · simp [conf_apply]

lemma resc1_det (τ : ℝ) : LinearMap.det (resc1 τ : Spacetime →ₗ[ℝ] Spacetime) = τ := by
  let b := (EuclideanSpace.basisFun Axis ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have h : LinearMap.toMatrix b b (resc1 τ : Spacetime →ₗ[ℝ] Spacetime) =
      Matrix.diagonal fun j : Axis => if j = 3 then τ else 1 := by
    ext i j
    have h1 : (resc1 τ (EuclideanSpace.single j (1 : ℝ))) i =
        mv 0 τ (EuclideanSpace.single j (1 : ℝ)) i := by simp [mv]
    rw [LinearMap.toMatrix_apply]
    simp only [b, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe]
    rw [h1, mv_apply, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;> simp
  rw [h, Matrix.det_diagonal, Fin.prod_univ_four]
  simp

lemma mv_emb (γ : ℝ) {τ : ℝ} (hτ : 0 < τ) : MeasurableEmbedding (mv γ τ) := by
  refine Continuous.measurableEmbedding ((resc1 τ).continuous.add continuous_const) fun y z h => ?_
  ext j
  have h1 := congrArg (fun u : Spacetime => u j) h
  simp only [mv_apply] at h1
  by_cases hj : j = 3
  · subst hj
    simpa [hτ.ne'] using h1
  · simpa [hj] using h1

lemma mv_map (γ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    Measure.map (mv γ τ) volume = ENNReal.ofReal τ⁻¹ • (volume : Measure Spacetime) := by
  have h1 := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure Spacetime)
    (f := (resc1 τ : Spacetime →ₗ[ℝ] Spacetime)) (by rw [resc1_det]; exact hτ.ne')
  rw [resc1_det, abs_of_pos (inv_pos.2 hτ)] at h1
  have h2 : mv γ τ = (fun y => y + EuclideanSpace.single (3 : Axis) γ) ∘ (resc1 τ) := rfl
  rw [h2, ← Measure.map_map (measurable_add_const _) (resc1 τ).continuous.measurable]
  change Measure.map _ (Measure.map (resc1 τ : Spacetime →ₗ[ℝ] Spacetime) volume) = _
  rw [h1, Measure.map_smul, map_add_right_eq_self]

lemma mv_integral (γ : ℝ) {τ : ℝ} (hτ : 0 < τ) (F : Spacetime → ℂ) :
    ∫ y, F (mv γ τ y) = (τ⁻¹ : ℝ) • ∫ y, F y := by
  rw [← (mv_emb γ hτ).integral_map, mv_map γ hτ, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.2 hτ.le)]

/-- The correlation with the stress tensor inserted at any slot. -/
lemma corr_join {order : ℕ → ℕ} (hp : Props T order) (s : Axis → Axis → T.Field 4) {n : ℕ}
    (v : Fin (n + 1) → T.Tag) (p : Fin (n + 2)) (a : Axis) {X : Points (n + 1)}
    (hX : X ∈ WilsonFamily.separated (n + 1)) {y : Spacetime} (hy : y ∈ away X) :
    T.correlation (some T.selected) (ins p ⟨4, s a 0⟩ v) (join p y X) =
      stressCorrelation T (some T.selected) s v X a 0 y := by
  have e1 : (Fin.cons (⟨4, s a 0⟩ : T.Tag) v : Fin (n + 2) → T.Tag) =
      ins p ⟨4, s a 0⟩ v ∘ p.cycleRange.symm := (Fin.insertNth_comp_cycleRange_symm _ _ _).symm
  have e2 : (Fin.cons y X.ofLp : Fin (n + 2) → Spacetime) =
      (join p y X).ofLp ∘ p.cycleRange.symm := (Fin.insertNth_comp_cycleRange_symm _ _ _).symm
  have h1 : join p y X ∈ WilsonFamily.separated (n + 2) := by
    have h2 : Function.Injective (Fin.cons y X.ofLp : Fin (n + 2) → Spacetime) :=
      cons_separated hX hy
    rw [e2] at h2
    exact (Equiv.injective_comp _ _).1 h2
  unfold stressCorrelation
  rw [e1, e2]
  exact (hp.reconstruction.permutation _ _ _ h1 _).symm

/-- One time zone away from all points gives an integrable charge density. -/
lemma zone_int {order : ℕ → ℕ} (hp : Props T order) {s : Axis → Axis → T.Field 4} {n : ℕ}
    (f : Fin (n + 1) → T.Tag) {x : Points (n + 1)} (hx : x ∈ WilsonFamily.separated (n + 1))
    {M ρ : ℝ} (hdec : ∀ (a : Axis) (y : Spacetime), ρ ≤ ‖y‖ →
      ‖stressCorrelation T (some T.selected) s f x a 0 y‖ ≤ M * (1 + ‖y‖) ^ (-5 : ℝ))
    {r : ℝ → ℝ} {a b : ℝ} (hr : ContDiff ℝ ∞ r) (h0 : ∀ t, t ∉ Icc a b → r t = 0)
    (hI : ∀ i, time (x i) < a ∨ b < time (x i)) :
    Integrable fun y : Spacetime => ((r (time y) : ℝ) : ℂ) *
      stressCorrelation T (some T.selected) s f x 3 0 y := by
  let D : Spacetime → ℂ := fun y => ((r (time y) : ℝ) : ℂ)
  have h2 : ContDiff ℝ ∞ (time : Spacetime → ℝ) := by unfold time; fun_prop
  have hDs : ContDiff ℝ ∞ D := Complex.ofRealCLM.contDiff.comp (hr.comp h2)
  have hDx : tsupport D ⊆ away x := by
    intro y hy i hi
    subst hi
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ hy
    have h1 : ∀ᶠ t in 𝓝 (time (x i)), r t = 0 := by
      rcases hI i with h | h
      · filter_upwards [Iio_mem_nhds h] with t ht
        exact h0 t fun h => absurd h.1 (not_le.2 ht)
      · filter_upwards [Ioi_mem_nhds h] with t ht
        exact h0 t fun h => absurd h.2 (not_le.2 ht)
    filter_upwards [time_cont.continuousAt.eventually h1] with y hy
    simp only [D, hy, Complex.ofReal_zero, Pi.zero_apply]
  have hDc := (smooth_mul (away_open x) hDs hDx (stress_smooth T hp s f hx 3 0)).continuous
  obtain ⟨B, hB⟩ := (HasCompactSupport.intro isCompact_Icc h0).exists_bound_of_continuous
    hr.continuous
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine hDc.locallyIntegrable.integrable_of_isBigO_cocompact
    (g := fun y => (1 + ‖y‖) ^ (-5 : ℝ)) ?_ (weight_int.integrableAtFilter _)
  refine Asymptotics.IsBigO.of_bound (B * M) ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop ρ] with y hy
  rw [norm_mul, Real.norm_of_nonneg (by positivity), mul_assoc]
  exact mul_le_mul ((Complex.norm_real _).trans_le (hB _)) (hdec 3 y hy) (norm_nonneg _) hB0

/-- The profile of the charge after rescaling its time. -/
def prof (r : ℝ → ℝ) (γ τ t : ℝ) : ℝ := τ⁻¹ * r ((t - γ) / τ)

lemma prof_charge (r : ℝ → ℝ) (γ : ℝ) {τ : ℝ} (hτ : 0 < τ) (S : Spacetime → ℂ) :
    ∫ y, ((r (time y) : ℝ) : ℂ) * S (mv γ τ y) =
      ∫ y, ((prof r γ τ (time y) : ℝ) : ℂ) * S y := by
  have h := mv_integral γ hτ fun y => ((r ((time y - γ) / τ) : ℝ) : ℂ) * S y
  have e : ∀ y, (time (mv γ τ y) - γ) / τ = time y := fun y => by
    rw [mv_time]; field_simp; ring
  simp only [e] at h
  rw [h, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [prof, Complex.real_smul]
  push_cast
  ring

lemma prof_zero {r : ℝ → ℝ} {R : ℝ} (h : ∀ t, t ∉ Icc (-R) R → r t = 0) (γ : ℝ) {τ : ℝ}
    (hτ : 0 < τ) : ∀ t, t ∉ Icc (γ - τ * R) (γ + τ * R) → prof r γ τ t = 0 := by
  intro t ht
  unfold prof
  rw [h, mul_zero]
  intro h'
  refine ht ⟨?_, ?_⟩
  · have := (le_div_iff₀ hτ).1 h'.1
    nlinarith
  · have := (div_le_iff₀ hτ).1 h'.2
    nlinarith

lemma prof_mass (r : ℝ → ℝ) (γ : ℝ) {τ : ℝ} (hτ : 0 < τ) : ∫ t, prof r γ τ t = ∫ t, r t := by
  unfold prof
  rw [integral_const_mul, integral_sub_right_eq_self (fun t => r (t / τ)) γ,
    Measure.integral_comp_div, abs_of_pos hτ, smul_eq_mul, inv_mul_cancel_left₀ hτ.ne']

lemma prof_smooth {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (γ τ : ℝ) : ContDiff ℝ ∞ (prof r γ τ) :=
  contDiff_const.mul (hr.comp ((contDiff_id.sub contDiff_const).div_const τ))

/-- The charge at a slot, smeared, on the imaginary segment. -/
lemma jam_imag {order : ℕ → ℕ} (hp : Props T order) {s : Axis → Axis → T.Field 4} {n : ℕ}
    (v : Fin (n + 1) → T.Tag) (p : Fin (n + 2)) {γ : ℝ} {a : Fin (n + 1) → ℝ} {R δ : ℝ}
    (hδ : ∀ t : Fin (n + 2) → ℝ, (∀ i, |t i| ≤ R) → ∀ y : ℝ, |y| < δ →
      StrictMono fun i => ins p γ a i + y * t i)
    {r : ℝ → ℝ} (hr : ∀ t, t ∉ Icc (-R) R → r t = 0) {τ : ℝ} (hτ : 0 < τ) (hτδ : τ < δ)
    {x : Points (n + 1)} (hx : ‖x‖ ≤ R) (hX : conf a τ x ∈ WilsonFamily.separated (n + 1)) :
    ∫ y in {y : Spacetime | |time y| ≤ R}, ((r (time y) : ℝ) : ℂ) *
      jam T (ins p ⟨4, s 3 0⟩ v) (ins p γ a) p (τ * Complex.I) (y, x) =
    ∫ y, ((prof r γ τ (time y) : ℝ) : ℂ) *
      stressCorrelation T (some T.selected) s v (conf a τ x) 3 0 y := by
  rw [← prof_charge r γ hτ]
  have hout : ∀ y ∉ {y : Spacetime | |time y| ≤ R}, ((r (time y) : ℝ) : ℂ) *
      stressCorrelation T (some T.selected) s v (conf a τ x) 3 0 (mv γ τ y) = 0 := by
    intro y hy
    rw [hr _ fun h => hy (abs_le.2 h)]
    simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  · refine setIntegral_congr_fun (slab_closed R) fun y hy => ?_
    have hy : |time y| ≤ R := hy
    have hs := hδ (fun i => time (join p y x i)) (join_bound p hy hx) τ (by rwa [abs_of_pos hτ])
    have hs' : StrictMono fun i => time (conf (ins p γ a) τ (join p y x) i) := by
      simpa only [conf_time] using hs
    have h1 : fam T (ins p ⟨4, s 3 0⟩ v) (ins p γ a) (τ * Complex.I) (join p y x) = _ :=
      fam_imag T hp _ hs'
    simp only [jam]
    rw [h1, conf_join, corr_join T hp s v p 3 hX]
    intro i hi
    have h2 := (ordered_separated hs' : Function.Injective _)
    rw [conf_join] at h2
    refine Fin.succAbove_ne p i (h2 ?_).symm
    change join p (mv γ τ y) (conf a τ x) p = join p (mv γ τ y) (conf a τ x) (p.succAbove i)
    simpa using hi

/-- Comparing the heights of two slots. -/
lemma slot_gap {n : ℕ} {p : Fin (n + 2)} {γ : ℝ} {a : Fin (n + 1) → ℝ} {R δ : ℝ} (hR : 0 ≤ R)
    (hs : StrictMono (ins p γ a))
    (hδ : ∀ t : Fin (n + 2) → ℝ, (∀ i, |t i| ≤ R) → ∀ y : ℝ, |y| < δ →
      StrictMono fun i => ins p γ a i + y * t i) {τ : ℝ} (hτ : 0 < τ) (hτδ : τ < δ)
    {x : Points (n + 1)} (hx : ‖x‖ ≤ R) (i : Fin (n + 1)) :
    (γ < a i → γ + τ * R < time (conf a τ x i)) ∧
      (a i < γ → time (conf a τ x i) < γ - τ * R) := by
  have key : ∀ t : ℝ, |t| ≤ R → StrictMono fun j =>
      ins p γ a j + τ * ins p t (fun i => time (x i)) j := by
    intro t ht
    refine hδ _ (fun j => ?_) τ (by rwa [abs_of_pos hτ])
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove p j
    · simpa using ht
    · simpa using (time_le x j).trans hx
  rw [conf_time]
  constructor
  · intro h
    have h1 : p < p.succAbove i := hs.lt_iff_lt.1 (by simpa using h)
    simpa using key R (by rw [abs_of_nonneg hR]) h1
  · intro h
    have h1 : p.succAbove i < p := hs.lt_iff_lt.1 (by simpa using h)
    have := key (-R) (by rw [abs_neg, abs_of_nonneg hR]) h1
    simp only [ins_same, ins_succ] at this
    linarith

end

section
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- Decay of the stress insertion at fixed separated points. -/
def EuclidDecay (s : Axis → Axis → T.Field 4) : Prop :=
  ∀ {n : ℕ} (f : Fin (n + 1) → T.Tag), ∀ x ∈ WilsonFamily.separated (n + 1),
    ∃ M ρ : ℝ, ∀ (a : Axis) (y : Spacetime), ρ ≤ ‖y‖ →
      ‖stressCorrelation T (some T.selected) s f x a 0 y‖ ≤ M * (1 + ‖y‖) ^ (-5 : ℝ)

/-- The charge at height `γ`, inserted at slot `p`, at one configuration on the imaginary segment. -/
def layer (s : Axis → Axis → T.Field 4) {n : ℕ} (v : Fin (n + 1) → T.Tag) (a : Fin (n + 1) → ℝ)
    (r : ℝ → ℝ) (R : ℝ) (p : Fin (n + 2)) (γ : ℝ) (w : ℂ) (x : Points (n + 1)) : ℂ :=
  ∫ y in {y : Spacetime | |time y| ≤ R}, ((r (time y) : ℝ) : ℂ) *
    jam T (ins p ⟨4, s 3 0⟩ v) (ins p γ a) p w (y, x)

/-- **The slab identity on the imaginary segment**, for two heights of the charge. -/
theorem slab_imag {order : ℕ → ℕ} (hp : Props T order) {s : Axis → Axis → T.Field 4}
    (hw : EuclidWard T s) (hdec : EuclidDecay T s) {n : ℕ} (v : Fin (n + 1) → T.Tag)
    {a : Fin (n + 1) → ℝ} {p q : Fin (n + 2)} {γ γ' R δ : ℝ} (hR : 0 < R) (hγ : γ' < γ)
    (hsp : StrictMono (ins p γ a)) (hsq : StrictMono (ins q γ' a))
    (hp' : ∀ t : Fin (n + 2) → ℝ, (∀ i, |t i| ≤ R) → ∀ y : ℝ, |y| < δ →
      StrictMono fun i => ins p γ a i + y * t i)
    (hq' : ∀ t : Fin (n + 2) → ℝ, (∀ i, |t i| ≤ R) → ∀ y : ℝ, |y| < δ →
      StrictMono fun i => ins q γ' a i + y * t i)
    (hne : ∀ i, a i ≠ γ ∧ a i ≠ γ')
    {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hr0 : ∀ t, t ∉ Icc (-R) R → r t = 0) (hr1 : ∫ t, r t = 1)
    {τ : ℝ} (hτ : 0 < τ) (hτδ : τ < δ) (hτγ : 2 * τ * R ≤ γ - γ')
    {x : Points (n + 1)} (hx : ‖x‖ ≤ R) :
    layer T s v a r R p γ (τ * Complex.I) x - layer T s v a r R q γ' (τ * Complex.I) x =
      ∑ i ∈ Finset.univ.filter (fun i => γ' < a i ∧ a i < γ),
        fderiv ℝ (T.correlation (some T.selected) v) (conf a τ x)
          (PiLp.single 2 i (EuclideanSpace.single 0 1)) := by
  classical
  have gp := slot_gap hR.le hsp hp' hτ hτδ hx
  have gq := slot_gap hR.le hsq hq' hτ hτδ hx
  have ha : StrictMono fun i => time (conf a τ x i) := by
    have h1 := hp' (ins p 0 fun i => time (x i)) (fun j => by
      obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove p j
      · simpa using hR.le
      · simpa using (time_le x j).trans hx) τ (by rwa [abs_of_pos hτ])
    intro i j hij
    have := h1 (Fin.strictMono_succAbove p hij)
    simpa [conf_time] using this
  have hX : conf a τ x ∈ WilsonFamily.separated (n + 1) := ordered_separated ha
  obtain ⟨M, ρ, hM⟩ := hdec v _ hX
  have hτR : 0 < τ * R := by positivity
  have hz : Zones (prof r γ τ) (prof r γ' τ) (γ' - τ * R) (γ' + τ * R) (γ - τ * R) (γ + τ * R) :=
    { s1 := prof_smooth hr _ _
      s2 := prof_smooth hr _ _
      ab := by linarith
      bc := by linarith
      cd := by linarith
      z2 := prof_zero hr0 _ hτ
      z1 := prof_zero hr0 _ hτ
      m2 := by rw [prof_mass r _ hτ, hr1]
      m1 := by rw [prof_mass r _ hτ, hr1] }
  have key := (slab T hp hw v hX hM hz (Finset.univ.filter fun i => γ' < a i ∧ a i < γ)
    (fun i hi => by
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hi).2
      exact ⟨(gq i).1 h1, (gp i).2 h2⟩)
    (fun i hi => by
      have h3 : ¬(γ' < a i ∧ a i < γ) := fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      rcases lt_or_gt_of_ne (hne i).2 with h | h
      · exact Or.inl ((gq i).2 h)
      · rcases lt_or_gt_of_ne (hne i).1 with h' | h'
        · exact absurd ⟨h, h'⟩ h3
        · exact Or.inr ((gp i).1 h'))).2
  have i1 := zone_int T hp v hX hM (prof_smooth hr γ τ) (prof_zero hr0 γ hτ) fun i => by
    rcases lt_or_gt_of_ne (hne i).1 with h | h
    exacts [Or.inl ((gp i).2 h), Or.inr ((gp i).1 h)]
  have i2 := zone_int T hp v hX hM (prof_smooth hr γ' τ) (prof_zero hr0 γ' hτ) fun i => by
    rcases lt_or_gt_of_ne (hne i).2 with h | h
    exacts [Or.inl ((gq i).2 h), Or.inr ((gq i).1 h)]
  unfold layer
  rw [jam_imag T hp v p hp' hr0 hτ hτδ hx hX, jam_imag T hp v q hq' hr0 hτ hτδ hx hX,
    ← integral_sub i1 i2, ← key]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  push_cast
  ring

/-- The layer, smeared in the other points, is one integral over the product. -/
lemma layer_smeared {order : ℕ → ℕ} (hp : Props T order) {s : Axis → Axis → T.Field 4} {n : ℕ}
    (v : Fin (n + 1) → T.Tag) {a : Fin (n + 1) → ℝ} {p : Fin (n + 2)} {γ R δ : ℝ} (hR : 0 < R)
    (hδ0 : 0 < δ)
    (hp' : ∀ t : Fin (n + 2) → ℝ, (∀ i, |t i| ≤ R) → ∀ y : ℝ, |y| < δ →
      StrictMono fun i => ins p γ a i + y * t i)
    (hV : SlotDom T (ins p ⟨4, s 3 0⟩ v) p) {r : ℝ → ℝ} (hr : Continuous r)
    (hr0 : ∀ t, t ∉ Icc (-R) R → r t = 0) {χ : Points (n + 1) → ℂ} (hχ : Continuous χ)
    (hχ' : HasCompactSupport χ) :
    DifferentiableOn ℂ (fun w => ∫ x in ball (0 : Points (n + 1)) R, χ x * layer T s v a r R p γ w x)
      (strip δ) ∧ ∀ w ∈ strip δ, Integrable (fun x => χ x * layer T s v a r R p γ w x)
        (volume.restrict (ball 0 R)) := by
  let K := jam T (ins p ⟨4, s 3 0⟩ v) (ins p γ a) p
  let Q : Spacetime × Points (n + 1) → ℂ := fun q => χ q.2 * ((r (time q.1) : ℝ) : ℂ)
  have hQ : Continuous Q := (hχ.comp continuous_snd).mul
    (Complex.continuous_ofReal.comp (hr.comp (time_cont.comp continuous_fst)))
  obtain ⟨B, hB⟩ := hχ'.exists_bound_of_continuous hχ
  obtain ⟨B', hB'⟩ := (HasCompactSupport.intro isCompact_Icc hr0).exists_bound_of_continuous hr
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hQb : ∀ q, ‖Q q‖ ≤ B * B' := fun q => by
    rw [norm_mul]
    exact mul_le_mul (hB _) ((Complex.norm_real _).trans_le (hB' _)) (norm_nonneg _) hB0
  have hd := jam_holo T hp (ins p ⟨4, s 3 0⟩ v) p hp'
  have hm := jam_meas T hp (ins p ⟨4, s 3 0⟩ v) p hδ0 hp'
  have hD := jam_dom T hV hR.le hp'
  have hI : ∀ w ∈ strip δ, Integrable (fun q => Q q * K w q) (slabMeas (n + 1) R) := fun w hw =>
    strip_integrable hm hD hQ.aestronglyMeasurable hQb hw
  have e : ∀ w x, ∫ y in {y : Spacetime | |time y| ≤ R}, Q (y, x) * K w (y, x) =
      χ x * layer T s v a r R p γ w x := by
    intro w x
    unfold layer
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [Q, K]
    ring
  have hF : ∀ w ∈ strip δ, ∫ x in ball (0 : Points (n + 1)) R, χ x * layer T s v a r R p γ w x =
      ∫ q, Q q * K w q ∂(slabMeas (n + 1) R) := by
    intro w hw
    have h1 := integral_prod_symm (μ := volume.restrict {y : Spacetime | |time y| ≤ R})
      (ν := volume.restrict (ball (0 : Points (n + 1)) R)) (fun q => Q q * K w q) (hI w hw)
    simp only [e] at h1
    exact h1.symm
  refine ⟨(strip_holomorphic hd hm hD hQ.aestronglyMeasurable hQb).congr hF, fun w hw => ?_⟩
  have h1 := (hI w hw).integral_prod_right
  simp only [e] at h1
  exact h1

end

section uniform

/-- One integration removes half a power of the singularity. -/
lemma gain_half {f f' : ℝ → ℂ} {C : ℝ} {j : ℕ} (hC : 0 ≤ C)
    (hd : ∀ r ∈ Ioc (0 : ℝ) 1, HasDerivAt f (f' r) r) (hc : ContinuousOn f' (Ioc 0 1))
    (h1 : ‖f 1‖ ≤ C) (hb : ∀ r ∈ Ioc (0 : ℝ) 1, ‖f' r‖ ≤ C * (√r)⁻¹ ^ (j + 1)) :
    ∀ r ∈ Ioc (0 : ℝ) 1, ‖f r‖ ≤ 3 * C * (√r)⁻¹ ^ j := by
  intro r hr
  have hsub : ∀ u ∈ uIcc r 1, u ∈ Ioc (0 : ℝ) 1 := by
    intro u hu
    rw [uIcc_of_le hr.2] at hu
    exact ⟨hr.1.trans_le hu.1, hu.2⟩
  have hq : 1 ≤ (√r)⁻¹ := (one_le_inv₀ (Real.sqrt_pos.2 hr.1)).2 (Real.sqrt_le_one.2 hr.2)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) (f' := f') (a := r) (b := 1)
    (fun u hu => hd u (hsub u hu))
    ((hc.mono fun u hu => hsub u hu).intervalIntegrable)
  have hs : ∀ u ∈ uIcc r 1, HasDerivAt (fun u => 2 * (C * (√r)⁻¹ ^ j) * √u)
      (C * (√r)⁻¹ ^ j * (√u)⁻¹) u := by
    intro u hu
    have hu0 := (hsub u hu).1
    refine ((Real.hasDerivAt_sqrt hu0.ne').const_mul (2 * (C * (√r)⁻¹ ^ j))).congr_deriv ?_
    have h9 : √u ≠ 0 := (Real.sqrt_pos.2 hu0).ne'
    rw [one_div, mul_inv]
    ring
  have hcg : ContinuousOn (fun u => C * (√r)⁻¹ ^ j * (√u)⁻¹) (uIcc r 1) :=
    continuousOn_const.mul (Real.continuous_sqrt.continuousOn.inv₀ fun u hu =>
      (Real.sqrt_pos.2 (hsub u hu).1).ne')
  have e2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hs hcg.intervalIntegrable
  have h2 : ‖∫ u in r..1, f' u‖ ≤ ∫ u in r..1, C * (√r)⁻¹ ^ j * (√u)⁻¹ := by
    refine intervalIntegral.norm_integral_le_of_norm_le hr.2 (Eventually.of_forall fun u hu => ?_)
      hcg.intervalIntegrable
    have hu' : u ∈ Ioc (0 : ℝ) 1 := ⟨hr.1.trans hu.1, hu.2⟩
    refine (hb u hu').trans ?_
    rw [pow_succ, ← mul_assoc]
    have h3 : (√u)⁻¹ ≤ (√r)⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.2 hr.1) (Real.sqrt_le_sqrt hu.1.le)
    gcongr
  have h4 : f r = f 1 - ∫ u in r..1, f' u := by rw [e]; ring
  have h5 : 1 ≤ (√r)⁻¹ ^ j := one_le_pow₀ hq
  have h6 : C ≤ C * (√r)⁻¹ ^ j := le_mul_of_one_le_right hC h5
  rw [h4]
  refine (norm_sub_le _ _).trans ?_
  rw [e2] at h2
  have h7 : 0 ≤ 2 * (C * (√r)⁻¹ ^ j) * √r := by positivity
  rw [Real.sqrt_one] at h2
  linarith

/-- If all derivatives obey the same power bound then the function is bounded. -/
lemma uniform_core (j : ℕ) : ∀ {F : ℕ → ℝ → ℂ} {c : ℂ} {C : ℝ}, ‖c‖ ≤ 1 → 0 ≤ C →
    (∀ m, ∀ r ∈ Ioc (0 : ℝ) 1, HasDerivAt (F m) (c * F (m + 1) r) r) →
    (∀ m ≤ j, ∀ r ∈ Ioc (0 : ℝ) 1, ‖F m r‖ ≤ C * (√r)⁻¹ ^ j) →
    ∀ r ∈ Ioc (0 : ℝ) 1, ‖F 0 r‖ ≤ 3 ^ j * C := by
  induction j with
  | zero =>
    intro F c C _ _ _ h r hr
    simpa using h 0 le_rfl r hr
  | succ j ih =>
    intro F c C hc hC hd h r hr
    have h1 : ∀ m ≤ j, ∀ r ∈ Ioc (0 : ℝ) 1, ‖F m r‖ ≤ 3 * C * (√r)⁻¹ ^ j := by
      intro m hm
      refine gain_half hC (hd m) (fun r hr => ?_) ?_ fun r hr => ?_
      · exact ((hd (m + 1) r hr).continuousAt.const_mul c).continuousWithinAt
      · simpa using h m (by omega) 1 ⟨one_pos, le_rfl⟩
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (h (m + 1) (by omega) r hr)
    have h2 := ih hc (by positivity) hd h1 r hr
    calc _ ≤ 3 ^ j * (3 * C) := h2
      _ = 3 ^ (j + 1) * C := by ring

/-- Differentiating a translated test function under the integral. -/
lemma shift_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {ν : Measure E} {Θ k : E → ℂ}
    (hΘ : ContDiff ℝ ∞ Θ) (hΘ' : HasCompactSupport Θ) (hk : Integrable k ν) (u : E) :
    HasDerivAt (fun a : ℝ => ∫ x, Θ (x - a • u) * k x ∂ν) (-∫ x, fderiv ℝ Θ x u * k x ∂ν) 0 := by
  have hΘc : Continuous fun x => fderiv ℝ Θ x u :=
    (hΘ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨q, hq⟩ := hΘ'.exists_bound_of_continuous hΘ.continuous
  obtain ⟨q', hq'⟩ := (hΘ'.fderiv_apply (𝕜 := ℝ) u).exists_bound_of_continuous hΘc
  have hcs : ∀ a : ℝ, Continuous fun x : E => x - a • u := fun a => continuous_id.sub continuous_const
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (𝕜 := ℝ) (x₀ := (0 : ℝ))
    (s := univ) (F := fun a x => Θ (x - a • u) * k x)
    (F' := fun a x => -(fderiv ℝ Θ (x - a • u) u) * k x) (bound := fun x => q' * ‖k x‖) univ_mem
    (Eventually.of_forall fun a => (hΘ.continuous.comp (hcs a)).aestronglyMeasurable.mul hk.1)
    (Integrable.mono' (hk.norm.const_mul q)
      ((hΘ.continuous.comp (hcs 0)).aestronglyMeasurable.mul hk.1)
      (Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hq _) (norm_nonneg _)))
    ((hΘc.comp (hcs 0)).neg.aestronglyMeasurable.mul hk.1)
    (Eventually.of_forall fun x a _ => by
      rw [norm_mul, norm_neg]
      exact mul_le_mul_of_nonneg_right (hq' _) (norm_nonneg _))
    (hk.norm.const_mul q')
    (Eventually.of_forall fun x a _ => by
      have h1 : HasDerivAt (fun a : ℝ => x - a • u) (-u) a := by
        simpa using ((hasDerivAt_id a).smul_const u).const_sub x
      have h3 := ((hΘ.differentiable (by simp) (x - a • u)).hasFDerivAt.comp_hasDerivAt a h1).mul_const
        (k x)
      rw [map_neg] at h3
      exact h3)
  refine key.2.congr_deriv ?_
  rw [← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp

/-- The derivative in the imaginary direction from the one in the real direction. -/
lemma imag_deriv {L : ℂ → ℂ} {D : ℂ} (hL : DifferentiableAt ℂ L 0)
    (h : HasDerivAt (fun a : ℝ => L a) D 0) (r : ℝ) :
    HasDerivAt (fun t : ℝ => L (((t - r : ℝ) : ℂ) * Complex.I)) (D * Complex.I) r := by
  have h1 : HasDerivAt (fun a : ℝ => L a) (deriv L 0) 0 :=
    HasDerivAt.comp_ofReal (z := 0) (by simpa using hL.hasDerivAt)
  have h7 : HasDerivAt (fun t : ℝ => ((t - r : ℝ) : ℂ) * Complex.I) Complex.I r := by
    have := (((hasDerivAt_id r).sub_const r).ofReal_comp).mul_const Complex.I
    simpa using this
  have h8 : HasDerivAt L (deriv L 0) (((r - r : ℝ) : ℂ) * Complex.I) := by
    simpa using hL.hasDerivAt
  rw [← h1.unique h]
  exact h8.comp r h7

end uniform

section
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- The continued correlation at fixed heights is measurable in the positions. -/
lemma fam_meas {order : ℕ → ℕ} (hp : Props T order) {N : ℕ} (v : Fin N → T.Tag)
    {s : Fin N → ℝ} (hs : StrictMono s) {R : ℝ} (hR : 0 ≤ R) :
    AEStronglyMeasurable (fam T v s 1) (volume.restrict (ball (0 : Points N) R)) := by
  obtain ⟨δ, hδ0, hδ⟩ := exists_delta hs hR
  have hord : ∀ τ : ℝ, |τ| < δ → ∀ x ∈ ball (0 : Points N) R,
      StrictMono fun i => time (conf s τ x i) := by
    intro τ hτ x hx
    simp_rw [conf_time]
    exact hδ _ (fun i => (time_le x i).trans (by simpa using (mem_ball.1 hx).le)) τ hτ
  refine meas_strip (K := fam T v s) hδ0 ?_ (fun τ hτ => ?_) 1 (by simpa [strip] using hδ0)
  · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact fam_holo T hp v hδ (by simpa using (mem_ball.1 hx).le)
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_ball
    refine ContinuousOn.congr (f := fun x => T.correlation (some T.selected) v (conf s τ x)) ?_
      fun x hx => fam_imag T hp v (hord τ hτ x hx)
    exact (hp.reconstruction.smooth _ v).continuousOn.comp
      (conf_smooth s τ).continuous.continuousOn fun x hx => ordered_separated (hord τ hτ x hx)

/-- The family along a common direction of the times. -/
def lin {N : ℕ} (v : Fin N → T.Tag) (h : Fin N → ℝ) (ζ : ℂ) (x : Points N) : ℂ :=
  T.continuation v (fun i => (time (x i) : ℂ) + ζ * h i) (Hierarchy.spatialPoints x)

lemma lin_eq {N : ℕ} (v : Fin N → T.Tag) (h : Fin N → ℝ) (r : ℝ) (x : Points N) :
    lin T v h (r * Complex.I) x = fam T v (fun i => r * h i) 1 x := by
  unfold lin fam
  congr 1
  funext i
  unfold seg
  push_cast
  ring

lemma lin_mem {N : ℕ} {h : Fin N → ℝ} (hh : StrictMono h) {ζ : ℂ} (hζ : 0 < ζ.im)
    (x : Points N) : (fun i => (time (x i) : ℂ) + ζ * h i) ∈ Hierarchy.orderedTube N := by
  change StrictMono fun i => ((time (x i) : ℂ) + ζ * h i).im
  intro i j hij
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero,
    zero_add]
  exact mul_lt_mul_of_pos_left (hh hij) hζ

/-- Near each interior parameter the family is dominated on bounded sets. -/
lemma lin_dom (hD : Dom T) {N : ℕ} (v : Fin N → T.Tag) {h : Fin N → ℝ} (hh : StrictMono h)
    {R : ℝ} (hR : 0 ≤ R) {c : ℂ} (hc : 0 < c.im) :
    ∃ R' : ℝ, 0 < R' ∧ ∃ B : Points N → ℝ, Integrable B (volume.restrict (ball 0 R)) ∧
      ∀ᵐ x ∂(volume.restrict (ball (0 : Points N) R)), ∀ w ∈ ball c R', ‖lin T v h w x‖ ≤ B x := by
  let z : ℂ → Points N → Fin N → ℂ := fun ζ x i => (time (x i) : ℂ) + ζ * h i
  have h0 : ∀ y : Fin N → ℂ, ∃ ε : ℝ, 0 < ε ∧ ∃ B : Points N → ℝ, Integrable B ∧
      (y ∈ Hierarchy.orderedTube N → ∀ᵐ x : Points N, ‖x‖ < R → ∀ w ∈ ball y ε,
        ‖T.continuation v w (Hierarchy.spatialPoints x)‖ ≤ B x) := by
    intro y
    by_cases hy : y ∈ Hierarchy.orderedTube N
    · obtain ⟨ε, hε, B, hB, h⟩ := hD N v y hy R
      exact ⟨ε, hε, B, hB, fun _ => h⟩
    · exact ⟨1, one_pos, 0, integrable_zero _ _ _, fun h => absurd h hy⟩
  choose ε hε B hB hb using h0
  have hcont : Continuous (z c) := by
    refine continuous_pi fun i => ?_
    simp only [z]
    unfold time
    fun_prop
  obtain ⟨t, htZ, hcov⟩ := ((isCompact_closedBall (0 : Points N) R).image hcont).elim_nhds_subcover
    (fun y => ball y (ε y / 2)) fun y _ => ball_mem_nhds y (half_pos (hε y))
  have h1 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ y ∈ t, ρ < ε y / 2 :=
    (Filter.eventually_all_finset t).2 fun y _ =>
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos (hε y)))
  obtain ⟨ρ, hρt, hρ⟩ := (h1.and self_mem_nhdsWithin).exists
  have hρ : 0 < ρ := hρ
  refine ⟨ρ / (‖h‖ + 1), by positivity, fun x => ∑ y ∈ t, |B y x|,
    integrable_finsetSum _ fun y _ => (hB y).abs.restrict, ?_⟩
  have h2 : ∀ᵐ x : Points N, ∀ y ∈ t, ‖x‖ < R → ∀ w ∈ ball y (ε y),
      ‖T.continuation v w (Hierarchy.spatialPoints x)‖ ≤ B y x := by
    refine (Filter.eventually_all_finset t).2 fun y hy => hb y ?_
    obtain ⟨x, _, rfl⟩ := htZ y hy
    exact lin_mem hh hc x
  filter_upwards [ae_restrict_of_ae h2, ae_restrict_mem measurableSet_ball] with x hx hxR w hw
  have hxR : ‖x‖ < R := by simpa using hxR
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov ⟨x, by simpa using hxR.le, rfl⟩)
  have h3 : dist (z w x) (z c x) ≤ ρ := by
    refine (dist_pi_le_iff hρ.le).2 fun i => ?_
    rw [dist_eq_norm]
    have e : z w x i - z c x i = (w - c) * h i := by simp only [z]; ring
    rw [e, norm_mul, Complex.norm_real]
    have h4 : ‖w - c‖ ≤ ρ / (‖h‖ + 1) := by
      rw [← dist_eq_norm]; exact (mem_ball.1 hw).le
    calc ‖w - c‖ * ‖h i‖ ≤ (ρ / (‖h‖ + 1)) * (‖h‖ + 1) :=
          mul_le_mul h4 (by linarith [norm_le_pi_norm h i]) (norm_nonneg _) (by positivity)
      _ = ρ := by field_simp
  have h5 : z w x ∈ ball y (ε y) := by
    refine mem_ball.2 ((dist_triangle _ (z c x) _).trans_lt ?_)
    have := mem_ball.1 hxy
    have := hρt y hy
    linarith
  refine (hx y hy hxR _ h5).trans ((le_abs_self _).trans ?_)
  exact Finset.single_le_sum (f := fun y => |B y x|) (fun y _ => abs_nonneg _) hy

/-- The common direction of the times as a configuration. -/
def dirc {N : ℕ} (h : Fin N → ℝ) : Points N :=
  WithLp.toLp 2 fun i => EuclideanSpace.single (3 : Axis) (h i)

lemma lin_shift {N : ℕ} (v : Fin N → T.Tag) (h : Fin N → ℝ) (c : ℂ) (a : ℝ) (x : Points N) :
    lin T v h (c + a) (x - a • dirc h) = lin T v h c x := by
  unfold lin
  congr 1
  · funext i
    have : time ((x - a • dirc h) i) = time (x i) - a * h i := by
      change x i 3 - a * (EuclideanSpace.single (3 : Axis) (h i) : Spacetime) 3 = x i 3 - a * h i
      simp
    rw [this]
    push_cast
    ring
  · funext i
    ext j
    change x i j.castSucc - a * (EuclideanSpace.single (3 : Axis) (h i) : Spacetime) j.castSucc =
      x i j.castSucc
    have : j.castSucc ≠ (3 : Axis) := (Fin.castSucc_lt_last j).ne
    simp [this]

/-- Changing the height moves a derivative onto the test function. -/
theorem height_deriv {order : ℕ → ℕ} (hp : Props T order) (hD : Dom T) {N : ℕ}
    (v : Fin N → T.Tag) {h : Fin N → ℝ} (hh : StrictMono h) {Θ : Points N → ℂ}
    (hΘ : ContDiff ℝ ∞ Θ) (hΘ' : HasCompactSupport Θ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r : ℝ => ∫ x, Θ x * lin T v h (r * Complex.I) x)
      (-Complex.I * ∫ x, fderiv ℝ Θ x (dirc h) * lin T v h (r * Complex.I) x) r := by
  let u := dirc h
  obtain ⟨R₀, hR₀, hsub₀⟩ := hΘ'.isCompact.isBounded.subset_ball_lt 0 (0 : Points N)
  let R := R₀ + ‖u‖
  have hR : 0 < R := by positivity
  have hsub : tsupport Θ ⊆ ball 0 R := hsub₀.trans (ball_subset_ball (by simp [R]))
  let ν : Measure (Points N) := volume.restrict (ball 0 R)
  let c : ℂ := r * Complex.I
  have hc : c.im = r := by simp [c]
  let K : ℂ → Points N → ℂ := fun w x => lin T v h (c + w) x
  have him : ∀ w ∈ strip r, 0 < (c + w).im := by
    intro w hw
    rw [Complex.add_im, hc]
    linarith [neg_abs_le w.im, show |w.im| < r from hw]
  have hd : ∀ᵐ x ∂ν, DifferentiableOn ℂ (fun w => K w x) (strip r) := by
    refine Eventually.of_forall fun x => ?_
    refine (hp.reconstruction.analytic v (Hierarchy.spatialPoints x)).comp
      (f := fun w : ℂ => fun i => (time (x i) : ℂ) + (c + w) * h i) ?_
      fun w hw => lin_mem hh (him w hw) x
    exact Differentiable.differentiableOn (differentiable_pi.2 fun i => by fun_prop)
  have hmI : ∀ t : ℝ, 0 < t → AEStronglyMeasurable (lin T v h (t * Complex.I)) ν := by
    intro t ht
    refine (fam_meas T hp v (s := fun i => t * h i)
      (fun i j hij => mul_lt_mul_of_pos_left (hh hij) ht) hR.le).congr ?_
    exact Eventually.of_forall fun x => (lin_eq T v h t x).symm
  have hm : ∀ w ∈ strip r, AEStronglyMeasurable (K w) ν := by
    refine meas_strip hr hd fun t ht => ?_
    have := hmI (r + t) (by linarith [neg_abs_le t])
    have e : ((r + t : ℝ) : ℂ) * Complex.I = c + t * Complex.I := by
      simp only [c]; push_cast; ring
    rwa [e] at this
  have hdom : Dominated K r ν := by
    intro w hw
    obtain ⟨R', hR', B, hB, h1⟩ := lin_dom T hD v hh hR.le (him w hw)
    refine ⟨R', hR', B, hB, h1.mono fun x hx y hy => hx (c + y) ?_⟩
    rw [mem_ball, dist_add_left]
    exact hy
  obtain ⟨q, hq⟩ := hΘ'.exists_bound_of_continuous hΘ.continuous
  let L : ℂ → ℂ := fun w => ∫ x, Θ x * K w x ∂ν
  have hL : DifferentiableOn ℂ L (strip r) :=
    strip_holomorphic hd hm hdom hΘ.continuous.aestronglyMeasurable hq
  have h0 : (0 : ℂ) ∈ strip r := by simpa [strip] using hr
  have hfull : ∀ (Ψ f : Points N → ℂ), (∀ x, x ∉ ball (0 : Points N) R → Ψ x = 0) →
      ∫ x, Ψ x * f x ∂ν = ∫ x, Ψ x * f x := fun Ψ f hΨ =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hΨ x hx, zero_mul]
  have hΘ0 : ∀ x, x ∉ ball (0 : Points N) R → Θ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hsub h)
  let Θ' : Points N → ℂ := fun x => fderiv ℝ Θ x u
  have hΘ'0 : ∀ x, x ∉ ball (0 : Points N) R → Θ' x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hsub (tsupport_fderiv_apply_subset ℝ u h))
  -- the derivative in a real direction
  have hreal : HasDerivAt (fun a : ℝ => L a) (-∫ x, Θ' x * K 0 x) 0 := by
    have hshift : ∀ a : ℝ, |a| < 1 → L a = ∫ x, Θ (x - a • u) * K 0 x ∂ν := by
      intro a ha
      have h1 : ∀ x, x ∉ ball (0 : Points N) R → Θ (x - a • u) = 0 := by
        intro x hx
        refine image_eq_zero_of_notMem_tsupport fun h => hx ?_
        have h2 := mem_ball_zero_iff.1 (hsub₀ h)
        have h3 : ‖a • u‖ ≤ ‖u‖ := by
          rw [norm_smul]
          exact mul_le_of_le_one_left (norm_nonneg _) ha.le
        have h4 : ‖x‖ ≤ ‖x - a • u‖ + ‖a • u‖ := by simpa using norm_add_le (x - a • u) (a • u)
        exact mem_ball_zero_iff.2 (by simp only [R]; linarith)
      simp only [L]
      rw [hfull Θ _ hΘ0, hfull (fun x => Θ (x - a • u)) _ h1]
      rw [← integral_sub_right_eq_self (fun x => Θ x * K a x) (a • u)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change Θ (x - a • u) * lin T v h (c + a) (x - a • dirc h) = Θ (x - a • u) * lin T v h (c + 0) x
      rw [lin_shift, add_zero]
    have hK0 : Integrable (K 0) ν := by
      have := strip_integrable hm hdom (Q := fun _ => 1) aestronglyMeasurable_const
        (q := 1) (by simp) h0
      simpa using this
    have h5 := (shift_deriv hΘ hΘ' hK0 u).congr_of_eventuallyEq (f₁ := fun a : ℝ => L a) (by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with a ha
      exact hshift a (by simpa using ha))
    rw [← hfull Θ' _ hΘ'0]
    exact h5
  -- change of height
  have h6 := imag_deriv (hL.differentiableAt ((strip_open r).mem_nhds h0)) hreal r
  refine (h6.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · simp only [L]
    rw [hfull Θ _ hΘ0]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [K, c]
    congr 2
    push_cast
    ring
  · simp only [K, add_zero, Θ', c, u]
    ring

end

section
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- Repeated derivatives along the common direction of the times. -/
def ders {N : ℕ} (h : Fin N → ℝ) (Θ : Points N → ℂ) : ℕ → Points N → ℂ
  | 0 => Θ
  | m + 1 => fun x => fderiv ℝ (ders h Θ m) x (dirc h)

lemma ders_nice {N : ℕ} (h : Fin N → ℝ) {Θ : Points N → ℂ} (hΘ : ContDiff ℝ ∞ Θ)
    (hΘ' : HasCompactSupport Θ) (m : ℕ) :
    ContDiff ℝ ∞ (ders h Θ m) ∧ HasCompactSupport (ders h Θ m) := by
  induction m with
  | zero => exact ⟨hΘ, hΘ'⟩
  | succ m ih =>
    exact ⟨(ih.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
      ih.2.fderiv_apply (𝕜 := ℝ) _⟩

/-- **Uniformity down to real time.** If the smeared continued correlations, tested with the
derivatives of `Θ`, grow at most like `r ^ (-K)`, then they are bounded for `0 < r ≤ 1`, by a
constant which depends only on `K` and on the constants of these bounds. -/
theorem tube_uniform {order : ℕ → ℕ} (hp : Props T order) (hD : Dom T) {N : ℕ}
    (v : Fin N → T.Tag) {h : Fin N → ℝ} (hh : StrictMono h) {Θ : Points N → ℂ}
    (hΘ : ContDiff ℝ ∞ Θ) (hΘ' : HasCompactSupport Θ) {K : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ m ≤ 2 * K, ∀ r ∈ Ioc (0 : ℝ) 1,
      ‖∫ x, ders h Θ m x * lin T v h (r * Complex.I) x‖ ≤ A * r⁻¹ ^ K) :
    ∀ r ∈ Ioc (0 : ℝ) 1, ‖∫ x, Θ x * lin T v h (r * Complex.I) x‖ ≤ 3 ^ (2 * K) * A := by
  refine uniform_core (2 * K) (F := fun m r => ∫ x, ders h Θ m x * lin T v h (r * Complex.I) x)
    (c := -Complex.I) (by simp) hA (fun m r hr => ?_) fun m hm r hr => ?_
  · exact height_deriv T hp hD v hh (ders_nice h hΘ hΘ' m).1 (ders_nice h hΘ hΘ' m).2 hr.1
  · refine (hb m hm r hr).trans_eq ?_
    have e : (√r)⁻¹ ^ 2 = r⁻¹ := by rw [inv_pow, Real.sq_sqrt hr.1.le]
    rw [pow_mul, e]

end

section
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- The charge density `s 3 0` at height `γ`, inserted at slot `p`, integrated over all of space
and against the time profile `r`, at the complex times `time x + i a`. -/
def charge (s : Axis → Axis → T.Field 4) {n : ℕ} (v : Fin (n + 1) → T.Tag) (a : Fin (n + 1) → ℝ)
    (r : ℝ → ℝ) (p : Fin (n + 2)) (γ : ℝ) (x : Points (n + 1)) : ℂ :=
  ∫ y : Spacetime, ((r (time y) : ℝ) : ℂ) *
    fam T (ins p ⟨4, s 3 0⟩ v) (ins p γ a) 1 (join p y x)

lemma layer_one (s : Axis → Axis → T.Field 4) {n : ℕ} (v : Fin (n + 1) → T.Tag)
    (a : Fin (n + 1) → ℝ) {r : ℝ → ℝ} {R : ℝ} (hr0 : ∀ t, t ∉ Icc (-R) R → r t = 0)
    (p : Fin (n + 2)) (γ : ℝ) (x : Points (n + 1)) :
    layer T s v a r R p γ 1 x = charge T s v a r p γ x := by
  unfold layer charge jam
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
  rw [hr0 _ fun h => hy (abs_le.2 h)]
  simp

/-- Moving a spatial derivative onto the test function on the imaginary segment. -/
lemma move_deriv {order : ℕ → ℕ} (hp : Props T order) {N : ℕ} (v : Fin N → T.Tag)
    {a : Fin N → ℝ} {τ R : ℝ} {χ : Points N → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχ' : HasCompactSupport χ)
    (hsub : tsupport χ ⊆ ball 0 R)
    (hord : ∀ x ∈ ball (0 : Points N) R, StrictMono fun i => time (conf a τ x i)) (i : Fin N) :
    Integrable (fun x => χ x * fderiv ℝ (T.correlation (some T.selected) v) (conf a τ x)
      (PiLp.single 2 i (EuclideanSpace.single 0 1))) (volume.restrict (ball 0 R)) ∧
    ∫ x in ball (0 : Points N) R, χ x * fderiv ℝ (T.correlation (some T.selected) v) (conf a τ x)
      (PiLp.single 2 i (EuclideanSpace.single 0 1)) =
    -∫ x in ball (0 : Points N) R, fderiv ℝ χ x (PiLp.single 2 i (EuclideanSpace.single 0 1)) *
      fam T v a (τ * Complex.I) x := by
  let e : Points N := PiLp.single 2 i (EuclideanSpace.single 0 1)
  let U : Set (Points N) := conf a τ ⁻¹' (WilsonFamily.separated N : Set _)
  have hUo : IsOpen U := (WilsonFamily.separated N).isOpen.preimage (conf_smooth a τ).continuous
  let f : Points N → ℂ := fun x => T.correlation (some T.selected) v (conf a τ x)
  have hf : ContDiffOn ℝ ∞ f U :=
    (hp.reconstruction.smooth _ v).comp (conf_smooth a τ).contDiffOn fun x hx => hx
  have hbU : ball (0 : Points N) R ⊆ U := fun x hx => ordered_separated (hord x hx)
  obtain ⟨h1, h2, h3⟩ := by_parts volume hUo hχ hχ' (hsub.trans hbU) hf e
  have hfd : ∀ x ∈ ball (0 : Points N) R, fderiv ℝ f x e =
      fderiv ℝ (T.correlation (some T.selected) v) (conf a τ x) e := by
    intro x hx
    have := conf_deriv T hp v a τ i 0 (hbU hx)
    rw [if_neg (by decide), one_mul] at this
    exact this
  have hχ0 : ∀ x, x ∉ ball (0 : Points N) R → χ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hsub h)
  have hχ1 : ∀ x, x ∉ ball (0 : Points N) R → fderiv ℝ χ x e = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (f := fun x => fderiv ℝ χ x e)
      fun h => hx (hsub (tsupport_fderiv_apply_subset ℝ e h))
  constructor
  · refine (h2.restrict (s := ball 0 R)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [hfd x hx]
  · calc _ = ∫ x in ball (0 : Points N) R, χ x * fderiv ℝ f x e :=
          setIntegral_congr_fun measurableSet_ball fun x hx => by
            change _ = χ x * fderiv ℝ f x e
            rw [hfd x hx]
      _ = ∫ x, χ x * fderiv ℝ f x e :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hχ0 x hx, zero_mul]
      _ = -∫ x, fderiv ℝ χ x e * f x := by rw [h3, neg_neg]
      _ = -∫ x in ball (0 : Points N) R, fderiv ℝ χ x e * f x := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hχ1 x hx, zero_mul]]
      _ = _ := by
          congr 1
          refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
          change fderiv ℝ χ x e * f x = fderiv ℝ χ x e * fam T v a (τ * Complex.I) x
          rw [fam_imag T hp v (hord x hx)]

/-- **The slab identity at complex times.** The charge inserted at height `γ` minus the charge
inserted at the lower height `γ'` is the sum of the derivatives of the fields between them. -/
theorem slab_complex {order : ℕ → ℕ} (hp : Props T order) {s : Axis → Axis → T.Field 4}
    (hw : EuclidWard T s) (hdec : EuclidDecay T s) (hD : Dom T) {n : ℕ} (v : Fin (n + 1) → T.Tag)
    {a : Fin (n + 1) → ℝ} (ha : StrictMono a) {p q : Fin (n + 2)} {γ γ' : ℝ} (hγ : γ' < γ)
    (hsp : StrictMono (ins p γ a)) (hsq : StrictMono (ins q γ' a))
    (hVp : SlotDom T (ins p ⟨4, s 3 0⟩ v) p) (hVq : SlotDom T (ins q ⟨4, s 3 0⟩ v) q)
    {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hr0 : HasCompactSupport r) (hr1 : ∫ t, r t = 1)
    {χ : Points (n + 1) → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχ' : HasCompactSupport χ) :
    (∫ x, χ x * charge T s v a r p γ x) - (∫ x, χ x * charge T s v a r q γ' x) =
      -∑ i ∈ Finset.univ.filter (fun i => γ' < a i ∧ a i < γ),
        ∫ x, fderiv ℝ χ x (PiLp.single 2 i (EuclideanSpace.single 0 1)) * fam T v a 1 x := by
  classical
  obtain ⟨R₁, hR₁, hsub₁⟩ := hχ'.isCompact.isBounded.subset_ball_lt 0 (0 : Points (n + 1))
  obtain ⟨R₂, hR₂, hsub₂⟩ := hr0.isCompact.isBounded.subset_ball_lt 0 (0 : ℝ)
  let R := max R₁ R₂
  have hR : 0 < R := hR₁.trans_le (le_max_left _ _)
  have hsub : tsupport χ ⊆ ball 0 R := hsub₁.trans (ball_subset_ball (le_max_left _ _))
  have hr0' : ∀ t, t ∉ Icc (-R) R → r t = 0 := by
    intro t ht
    refine image_eq_zero_of_notMem_tsupport fun h => ht ?_
    have h1 := mem_ball_zero_iff.1 (hsub₂ h)
    exact abs_le.1 (h1.le.trans (le_max_right _ _))
  obtain ⟨δ₁, h10, h1⟩ := exists_delta hsp hR.le
  obtain ⟨δ₂, h20, h2⟩ := exists_delta hsq hR.le
  obtain ⟨δ₃, h30, h3⟩ := exists_delta ha hR.le
  let δ := min δ₁ (min δ₂ δ₃)
  have hδ0 : 0 < δ := lt_min h10 (lt_min h20 h30)
  have d1 : δ ≤ δ₁ := min_le_left _ _
  have d2 : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have d3 : δ ≤ δ₃ := (min_le_right _ _).trans (min_le_right _ _)
  have h1' := fun t ht y (hy : |y| < δ) => h1 t ht y (hy.trans_le d1)
  have h2' := fun t ht y (hy : |y| < δ) => h2 t ht y (hy.trans_le d2)
  have h3' := fun t ht y (hy : |y| < δ) => h3 t ht y (hy.trans_le d3)
  let I := Finset.univ.filter (fun i => γ' < a i ∧ a i < γ)
  let e : Fin (n + 1) → Points (n + 1) := fun i => PiLp.single 2 i (EuclideanSpace.single 0 1)
  let ν : Measure (Points (n + 1)) := volume.restrict (ball 0 R)
  have lp := layer_smeared T hp v hR hδ0 h1' hVp hr.continuous hr0' hχ.continuous hχ'
  have lq := layer_smeared T hp v hR hδ0 h2' hVq hr.continuous hr0' hχ.continuous hχ'
  have hd : ∀ᵐ x ∂ν, DifferentiableOn ℂ (fun w => fam T v a w x) (strip δ) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact fam_holo T hp v h3' (by simpa using (mem_ball.1 hx).le)
  have hord : ∀ τ : ℝ, |τ| < δ → ∀ x ∈ ball (0 : Points (n + 1)) R,
      StrictMono fun i => time (conf a τ x i) := by
    intro τ hτ x hx
    simp_rw [conf_time]
    exact h3' _ (fun i => (time_le x i).trans (by simpa using (mem_ball.1 hx).le)) τ hτ
  have hm : ∀ w ∈ strip δ, AEStronglyMeasurable (fam T v a w) ν := by
    refine meas_strip hδ0 hd fun τ hτ => ?_
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_ball
    refine ContinuousOn.congr (f := fun x => T.correlation (some T.selected) v (conf a τ x)) ?_
      fun x hx => fam_imag T hp v (hord τ hτ x hx)
    exact (hp.reconstruction.smooth _ v).continuousOn.comp (conf_smooth a τ).continuous.continuousOn
      fun x hx => ordered_separated (hord τ hτ x hx)
  let P : ℂ → ℂ := fun w => ∫ x in ball (0 : Points (n + 1)) R, χ x * layer T s v a r R p γ w x
  let Q : ℂ → ℂ := fun w => ∫ x in ball (0 : Points (n + 1)) R, χ x * layer T s v a r R q γ' w x
  let D : ℂ → ℂ := fun w => ∑ i ∈ I, ∫ x, fderiv ℝ χ x (e i) * fam T v a w x ∂ν
  have hDd : DifferentiableOn ℂ D (strip δ) := by
    refine DifferentiableOn.fun_sum fun i _ => ?_
    have hc : Continuous fun x => fderiv ℝ χ x (e i) :=
      (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
    obtain ⟨b, hb⟩ := (hχ'.fderiv_apply (𝕜 := ℝ) (e i)).exists_bound_of_continuous hc
    exact strip_holomorphic hd hm (fam_dom T hD v hR.le h3') hc.aestronglyMeasurable hb
  let L : ℂ → ℂ := fun w => P w - Q w + D w
  have hL : DifferentiableOn ℂ L (strip δ) := (lp.1.sub lq.1).add hDd
  -- the identity on a short imaginary segment
  let δ' := min δ ((γ - γ') / (2 * R))
  have hδ' : 0 < δ' := lt_min hδ0 (div_pos (sub_pos.2 hγ) (by positivity))
  have hne : ∀ i, a i ≠ γ ∧ a i ≠ γ' := by
    intro i
    constructor
    · intro h
      exact Fin.succAbove_ne p i (hsp.injective (by simpa using h))
    · intro h
      exact Fin.succAbove_ne q i (hsq.injective (by simpa using h))
  have hL0 : ∀ τ : ℝ, 0 < τ → τ < δ' → L (τ * Complex.I) = 0 := by
    intro τ hτ hτ'
    have hτδ : τ < δ := hτ'.trans_le (min_le_left _ _)
    have hτa : |τ| < δ := by rwa [abs_of_pos hτ]
    have hτγ : 2 * τ * R ≤ γ - γ' := by
      have := (lt_div_iff₀ (by positivity)).1 (hτ'.trans_le (min_le_right _ _))
      linarith
    have hs : (τ : ℂ) * Complex.I ∈ strip δ := by simpa [strip] using hτa
    have mv := fun i => move_deriv T hp v hχ hχ' hsub (hord τ hτa) i
    have e1 : P (τ * Complex.I) - Q (τ * Complex.I) = -D (τ * Complex.I) := by
      simp only [P, Q, D]
      rw [← integral_sub (lp.2 _ hs) (lq.2 _ hs), ← Finset.sum_neg_distrib]
      calc _ = ∫ x in ball (0 : Points (n + 1)) R, ∑ i ∈ I,
            χ x * fderiv ℝ (T.correlation (some T.selected) v) (conf a τ x) (e i) := by
            refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
            rw [← mul_sub, slab_imag T hp hw hdec v hR hγ hsp hsq h1' h2' hne hr hr0' hr1 hτ hτδ hτγ
              (by simpa using (mem_ball.1 hx).le), Finset.mul_sum]
        _ = ∑ i ∈ I, ∫ x in ball (0 : Points (n + 1)) R,
            χ x * fderiv ℝ (T.correlation (some T.selected) v) (conf a τ x) (e i) :=
            integral_finsetSum _ fun i _ => (mv i).1
        _ = _ := Finset.sum_congr rfl fun i _ => (mv i).2
    simp only [L]
    rw [e1, neg_add_cancel]
  have hδδ : strip δ' ⊆ strip δ := fun w (hw : |w.im| < δ') => hw.trans_le (min_le_left _ _)
  have h1m : (1 : ℂ) ∈ strip δ' := by simpa [strip] using hδ'
  have fin := strip_zero_pos hδ' (hL.mono hδδ) hL0 1 h1m
  have hχ0 : ∀ x, x ∉ ball (0 : Points (n + 1)) R → χ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hsub h)
  have eP : P 1 = ∫ x, χ x * charge T s v a r p γ x := by
    simp only [P, layer_one T s v a hr0']
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hχ0 x hx, zero_mul]
  have eQ : Q 1 = ∫ x, χ x * charge T s v a r q γ' x := by
    simp only [Q, layer_one T s v a hr0']
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hχ0 x hx, zero_mul]
  have eD : D 1 = ∑ i ∈ I, ∫ x, fderiv ℝ χ x (e i) * fam T v a 1 x := by
    refine Finset.sum_congr rfl fun i _ => ?_
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have h0 : fderiv ℝ χ x (e i) = 0 := image_eq_zero_of_notMem_tsupport
      (f := fun x => fderiv ℝ χ x (e i))
      fun h => hx (hsub (tsupport_fderiv_apply_subset ℝ (e i) h))
    rw [h0, zero_mul]
  exact (congrArg₂ (· - ·) eP eQ).symm.trans
    ((eq_neg_of_add_eq_zero_left fin).trans (congrArg Neg.neg eD))

end

section split

/-- The other points. -/
def rest {m : ℕ} (p : Fin (m + 1)) (X : Points (m + 1)) : Points m :=
  WithLp.toLp 2 fun i => X (p.succAbove i)

lemma rest_apply {m : ℕ} (p : Fin (m + 1)) (X : Points (m + 1)) (i : Fin m) :
    rest p X i = X (p.succAbove i) := rfl

@[simp] lemma rest_join {m : ℕ} (p : Fin (m + 1)) (y : Spacetime) (x : Points m) :
    rest p (join p y x) = x := by
  ext i : 1
  rw [rest_apply, join_succ]

lemma join_rest {m : ℕ} (p : Fin (m + 1)) (X : Points (m + 1)) : join p (X p) (rest p X) = X := by
  ext i : 1
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove p i
  · rw [join_same]
  · rw [join_succ, rest_apply]

lemma norm_split {m : ℕ} (p : Fin (m + 1)) (X : Points (m + 1)) :
    ‖X‖ ^ 2 = ‖X p‖ ^ 2 + ‖rest p X‖ ^ 2 := by
  have h1 := PiLp.norm_sq_eq_of_L2 _ X
  have h2 := PiLp.norm_sq_eq_of_L2 _ (rest p X)
  rw [h1, h2, Fin.sum_univ_succAbove _ p]
  rfl

/-- Splitting off one point is an isometry. -/
def splitL {m : ℕ} (p : Fin (m + 1)) : Points (m + 1) ≃ₗᵢ[ℝ] WithLp 2 (Spacetime × Points m) where
  toFun X := WithLp.toLp 2 (X p, rest p X)
  invFun q := join p q.fst q.snd
  map_add' X Y := rfl
  map_smul' c X := rfl
  left_inv X := join_rest p X
  right_inv q := by
    change WithLp.toLp 2 (join p q.fst q.snd p, rest p (join p q.fst q.snd)) = q
    rw [join_same, rest_join]
    rfl
  norm_map' X := by
    have h : ‖(WithLp.toLp 2 (X p, rest p X) : WithLp 2 (Spacetime × Points m))‖ ^ 2 = ‖X‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      exact (norm_split p X).symm
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

lemma join_mp {m : ℕ} (p : Fin (m + 1)) :
    MeasurePreserving (fun q : Spacetime × Points m => join p q.1 q.2)
      ((volume : Measure Spacetime).prod volume) volume :=
  (splitL p).symm.measurePreserving.comp (WithLp.volume_preserving_toLp _ _)

lemma join_emb {m : ℕ} (p : Fin (m + 1)) :
    MeasurableEmbedding (fun q : Spacetime × Points m => join p q.1 q.2) := by
  refine (join_cont p).measurableEmbedding fun q q' h => ?_
  have h1 : join p q.1 q.2 = join p q'.1 q'.2 := h
  refine Prod.ext ?_ ?_
  · have := congrArg (fun X : Points (m + 1) => X p) h1
    simpa using this
  · have := congrArg (rest p) h1
    simpa using this

lemma rest_cont {m : ℕ} (p : Fin (m + 1)) : ContDiff ℝ ∞ (rest p) := by
  refine contDiff_piLp' 2 fun i => ?_
  change ContDiff ℝ ∞ fun X : Points (m + 1) => X (p.succAbove i)
  fun_prop

end split

section tail

/-- The function without space cutoff: test function in the other points, time profile at `p`. -/
def base {m : ℕ} (p : Fin (m + 1)) (χ : Points m → ℂ) (r : ℝ → ℝ) (X : Points (m + 1)) : ℂ :=
  χ (rest p X) * ((r (time (X p)) : ℝ) : ℂ)

/-- The space cutoff at `p`. -/
def cut {m : ℕ} (p : Fin (m + 1)) (β : Space → ℝ) (X : Points (m + 1)) : ℂ :=
  ((β (spatial (X p)) : ℝ) : ℂ)

variable {m : ℕ} {p : Fin (m + 1)} {χ : Points m → ℂ} {r : ℝ → ℝ} {β : Space → ℝ}
  {h : Fin (m + 1) → ℝ}

lemma base_smooth (hχ : ContDiff ℝ ∞ χ) (hr : ContDiff ℝ ∞ r) : ContDiff ℝ ∞ (base p χ r) := by
  have h1 : ContDiff ℝ ∞ fun X : Points (m + 1) => time (X p) := by unfold time; fun_prop
  exact (hχ.comp (rest_cont p)).mul (Complex.ofRealCLM.contDiff.comp (hr.comp h1))

lemma cut_smooth (hβ : ContDiff ℝ ∞ β) : ContDiff ℝ ∞ (cut p β : Points (m + 1) → ℂ) := by
  have h1 : ContDiff ℝ ∞ fun X : Points (m + 1) => X p := by fun_prop
  exact Complex.ofRealCLM.contDiff.comp (hβ.comp (spL.contDiff.comp h1))

lemma ders_smooth {N : ℕ} (h : Fin N → ℝ) {Θ : Points N → ℂ} (hΘ : ContDiff ℝ ∞ Θ) (k : ℕ) :
    ContDiff ℝ ∞ (ders h Θ k) := by
  induction k with
  | zero => exact hΘ
  | succ k ih => exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma cut_flat (hβ : ContDiff ℝ ∞ β) (X : Points (m + 1)) :
    fderiv ℝ (cut p β : Points (m + 1) → ℂ) X (dirc h) = 0 := by
  have h1 := (((cut_smooth (p := p) hβ).differentiable (by simp)) X).hasFDerivAt.hasLineDerivAt
    (dirc h)
  have h2 : HasLineDerivAt ℝ (cut p β : Points (m + 1) → ℂ) 0 X (dirc h) := by
    have e : ∀ t : ℝ, cut p β (X + t • dirc h) = cut p β X := by
      intro t
      have : spatial ((X + t • dirc h) p) = spatial (X p) := by
        ext j
        change X p j.castSucc + t * (EuclideanSpace.single (3 : Axis) (h p) : Spacetime) j.castSucc =
          X p j.castSucc
        have : j.castSucc ≠ (3 : Axis) := (Fin.castSucc_lt_last j).ne
        simp [this]
      simp only [cut, this]
    unfold HasLineDerivAt
    simp only [e]
    exact hasDerivAt_const _ _
  exact h1.unique h2

lemma flat_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F G : E → ℂ} {x v : E}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) (h : fderiv ℝ F x v = 0) :
    fderiv ℝ (fun y => F y * G y) x v = F x * fderiv ℝ G x v := by
  have h3 : fderiv ℝ (fun y => F y * G y) x = _ := (hF.hasFDerivAt.mul hG.hasFDerivAt).fderiv
  rw [h3]
  simp [h]

/-- The cutoff passes through all derivatives in the times. -/
lemma ders_cut (hβ : ContDiff ℝ ∞ β) {G : Points (m + 1) → ℂ} (hG : ContDiff ℝ ∞ G) (k : ℕ) :
    ders h (fun X => cut p β X * G X) k = fun X => cut p β X * ders h G k X := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext X
    change fderiv ℝ (ders h (fun X => cut p β X * G X) k) X (dirc h) = _
    rw [ih]
    exact flat_mul ((cut_smooth hβ).differentiable (by simp) X)
      ((ders_smooth h hG k).differentiable (by simp) X) (cut_flat hβ X)

lemma ders_inv {N : ℕ} {h : Fin N → ℝ} {G : Points N → ℂ} {c : Points N}
    (hG : ∀ X, G (X + c) = G X) (k : ℕ) (X : Points N) : ders h G k (X + c) = ders h G k X := by
  induction k generalizing X with
  | zero => exact hG X
  | succ k ih =>
    change fderiv ℝ (ders h G k) (X + c) (dirc h) = fderiv ℝ (ders h G k) X (dirc h)
    rw [← fderiv_comp_add_right]
    simp only [ih]

lemma ders_off {N : ℕ} {h : Fin N → ℝ} {G : Points N → ℂ} {S : Set (Points N)} (hS : IsClosed S)
    (hG : ∀ X ∉ S, G X = 0) (k : ℕ) : ∀ X ∉ S, ders h G k X = 0 := by
  induction k with
  | zero => exact hG
  | succ k ih =>
    intro X hX
    have h1 : ders h G k =ᶠ[𝓝 X] fun _ => 0 := by
      filter_upwards [hS.isOpen_compl.mem_nhds hX] with Y hY using ih Y hY
    change fderiv ℝ (ders h G k) X (dirc h) = 0
    rw [h1.fderiv_eq]
    simp

/-- The region of the test functions. -/
def region (p : Fin (m + 1)) (R : ℝ) : Set (Points (m + 1)) :=
  {X | |time (X p)| ≤ R ∧ ‖rest p X‖ ≤ R}

lemma region_closed (p : Fin (m + 1)) (R : ℝ) : IsClosed (region p R) := by
  have h1 : Continuous fun X : Points (m + 1) => X p := PiLp.continuous_apply 2 _ p
  exact (isClosed_le (time_cont.comp h1).abs continuous_const).inter
    (isClosed_le (rest_cont p).continuous.norm continuous_const)

lemma base_off {R : ℝ} (hχ : ∀ x, R < ‖x‖ → χ x = 0) (hr : ∀ t, R < |t| → r t = 0) :
    ∀ X ∉ region p R, base p χ r X = 0 := by
  intro X hX
  unfold base
  by_cases h1 : |time (X p)| ≤ R
  · rw [hχ _ (not_le.1 fun h2 => hX ⟨h1, h2⟩), zero_mul]
  · rw [hr _ (not_le.1 h1)]
    simp

/-- All derivatives in the times of the uncut function are bounded. -/
lemma ders_bound (hχs : ContDiff ℝ ∞ χ) (hrs : ContDiff ℝ ∞ r) {R : ℝ} (hR : 0 ≤ R)
    (hχ : ∀ x, R < ‖x‖ → χ x = 0) (hr : ∀ t, R < |t| → r t = 0) (k : ℕ) :
    ∃ q : ℝ, 0 ≤ q ∧ ∀ X, ‖ders h (base p χ r) k X‖ ≤ q := by
  obtain ⟨q, hq⟩ := (isCompact_closedBall (0 : Points (m + 1)) (2 * R)).exists_bound_of_continuousOn
    (ders_smooth h (base_smooth (p := p) hχs hrs) k).continuous.continuousOn
  refine ⟨max q 0, le_max_right _ _, fun X => ?_⟩
  by_cases hX : X ∈ region p R
  · let e : Spacetime := EuclideanSpace.single (3 : Axis) (time (X p)) - X p
    have he : time e = 0 := by
      change (EuclideanSpace.single (3 : Axis) (time (X p)) : Spacetime) 3 - X p 3 = 0
      simp [time, timeAxis]
    let c : Points (m + 1) := PiLp.single 2 p e
    have hcp : ∀ Y : Points (m + 1), (Y + c) p = Y p + e := fun Y => by simp [c]
    have hcr : ∀ Y : Points (m + 1), rest p (Y + c) = rest p Y := by
      intro Y
      ext i : 1
      have : p.succAbove i ≠ p := Fin.succAbove_ne p i
      simp [rest_apply, c, this]
    have h1 : ∀ Y, base p χ r (Y + c) = base p χ r Y := by
      intro Y
      have h2 : time (Y p + e) = time (Y p) := by
        change Y p 3 + time e = Y p 3
        rw [he, add_zero]
      unfold base
      rw [hcr, hcp, h2]
    rw [← ders_inv h1 k X]
    refine (hq _ (mem_closedBall_zero_iff.2 ?_)).trans (le_max_left _ _)
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [norm_split p, hcr, hcp]
    have h3 : X p + e = EuclideanSpace.single (3 : Axis) (time (X p)) := by simp [e]
    rw [h3, PiLp.norm_single, Real.norm_eq_abs]
    have h4 : |time (X p)| ^ 2 ≤ R ^ 2 := by gcongr; exact hX.1
    have h5 : ‖rest p X‖ ^ 2 ≤ R ^ 2 := by gcongr; exact hX.2
    nlinarith [sq_nonneg R]
  · rw [ders_off (region_closed p R) (base_off hχ hr) k X hX, norm_zero]
    exact le_max_right _ _

/-- The part of the time slab outside a ball in space. -/
def outer (R ρ : ℝ) : Set Spacetime := {y | |time y| ≤ R ∧ ρ < ‖spatial y‖}

/-- The weight left outside the window. -/
def tail (R ρ : ℝ) : ℝ := ∫ y in outer R ρ, (1 + ‖spatial y‖) ^ (-5 : ℝ)

lemma outer_meas (R ρ : ℝ) : MeasurableSet (outer R ρ) :=
  (slab_closed R).inter (isOpen_lt continuous_const spL.continuous.norm).measurableSet

lemma slab_weight (R : ℝ) : IntegrableOn (fun y : Spacetime => (1 + ‖spatial y‖) ^ (-5 : ℝ))
    {y | |time y| ≤ R} := by
  have hc : Continuous fun y : Spacetime => (1 + ‖spatial y‖) ^ (-5 : ℝ) := by
    refine Continuous.rpow_const (continuous_const.add spL.continuous.norm) fun y => Or.inl ?_
    positivity
  refine Integrable.mono' (weight_int.restrict.const_mul ((1 + R) ^ (5 : ℝ)))
    hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (slab_closed R)] with y hy
  rw [Real.norm_of_nonneg (by positivity)]
  exact weight_slab hy

lemma tail_nonneg (R ρ : ℝ) : 0 ≤ tail R ρ := integral_nonneg fun y => by positivity

lemma tail_zero (R : ℝ) : Tendsto (fun k : ℕ => tail R k) atTop (𝓝 0) := by
  have h1 := tendsto_setIntegral_of_antitone (μ := (volume : Measure Spacetime))
    (f := fun y => (1 + ‖spatial y‖) ^ (-5 : ℝ)) (s := fun k : ℕ => outer R k)
    (fun k => outer_meas R k) (fun i j hij y hy => ⟨hy.1, (Nat.cast_le.2 hij).trans_lt hy.2⟩)
    ⟨0, (slab_weight R).mono_set fun y hy => hy.1⟩
  have h2 : ⋂ k : ℕ, outer R k = ∅ := by
    refine eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt ‖spatial y‖
    exact absurd (mem_iInter.1 hy k).2 (not_lt.2 hk.le)
  rw [h2, setIntegral_empty] at h1
  exact h1

end tail

section
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- Decay of the continued correlation in the insertion at `p`, with a power of the height. -/
def TubeDecay {m : ℕ} (V : Fin (m + 1) → T.Tag) (p : Fin (m + 1)) (h : Fin (m + 1) → ℝ) : Prop :=
  ∀ R : ℝ, ∃ (A : ℝ) (K : ℕ), 0 ≤ A ∧ ∀ r ∈ Ioc (0 : ℝ) 1, ∀ X ∈ region p R,
    ‖lin T V h (r * Complex.I) X‖ ≤ A * r⁻¹ ^ K * (1 + ‖spatial (X p)‖) ^ (-5 : ℝ)

/-- One integral over the outer region. -/
lemma outer_bound {m : ℕ} {p : Fin (m + 1)} {F : Points (m + 1) → ℂ} {R ρ c : ℝ} (hc : 0 ≤ c)
    (h : ∀ X, ‖F X‖ ≤ c * (region p R ∩ {X | ρ < ‖spatial (X p)‖}).indicator
      (fun X => (1 + ‖spatial (X p)‖) ^ (-5 : ℝ)) X) :
    ‖∫ X, F X‖ ≤ c * (tail R ρ * volume.real (closedBall (0 : Points m) R)) := by
  rw [← (join_mp p).integral_comp (join_emb p)]
  let f1 : Spacetime → ℝ := (outer R ρ).indicator fun y => (1 + ‖spatial y‖) ^ (-5 : ℝ)
  let f2 : Points m → ℝ := (closedBall (0 : Points m) R).indicator fun _ => 1
  have i1 : Integrable f1 := (integrable_indicator_iff (outer_meas R ρ)).2
    ((slab_weight R).mono_set fun y hy => hy.1)
  have i2 : Integrable f2 := (integrable_indicator_iff measurableSet_closedBall).2
    (integrableOn_const (measure_closedBall_lt_top).ne)
  have e : ∫ q : Spacetime × Points m, c * (f1 q.1 * f2 q.2) ∂((volume : Measure Spacetime).prod volume) =
      c * (tail R ρ * volume.real (closedBall (0 : Points m) R)) := by
    rw [integral_const_mul, integral_prod_mul]
    congr 2
    · exact integral_indicator (outer_meas R ρ)
    · simp only [f2]
      rw [integral_indicator measurableSet_closedBall]
      simp
  rw [← e]
  refine norm_integral_le_of_norm_le ((i1.mul_prod i2).const_mul c) (Eventually.of_forall fun q => ?_)
  refine (h _).trans (mul_le_mul_of_nonneg_left ?_ hc)
  by_cases hq : join p q.1 q.2 ∈ region p R ∩ {X | ρ < ‖spatial (X p)‖}
  · rw [indicator_of_mem hq]
    simp only [region, mem_inter_iff, mem_setOf_eq, join_same, rest_join] at hq
    have h1 : q.1 ∈ outer R ρ := ⟨hq.1.1, hq.2⟩
    have h2 : q.2 ∈ closedBall (0 : Points m) R := mem_closedBall_zero_iff.2 hq.1.2
    simp only [f1, f2, indicator_of_mem h1, indicator_of_mem h2, mul_one, join_same]
    exact le_rfl
  · rw [indicator_of_notMem hq]
    exact mul_nonneg (indicator_nonneg (fun y _ => by positivity) _)
      (indicator_nonneg (fun _ _ => zero_le_one) _)

/-- **The window error, uniformly down to real time.** A cutoff which vanishes up to radius `ρ`
contributes at most a constant times the weight outside, for all heights at once. -/
theorem window_tail {order : ℕ → ℕ} (hp : Props T order) (hD : Dom T) {m : ℕ}
    {V : Fin (m + 1) → T.Tag} {p : Fin (m + 1)} {h : Fin (m + 1) → ℝ} (hh : StrictMono h)
    (hV : TubeDecay T V p h) {χ : Points m → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχ' : HasCompactSupport χ)
    {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hr' : HasCompactSupport r) :
    ∃ R B : ℝ, 0 ≤ B ∧ ∀ (β : Space → ℝ) (ρ : ℝ), ContDiff ℝ ∞ β → HasCompactSupport β →
      (∀ z, |β z| ≤ 1) → (∀ z, ‖z‖ ≤ ρ → β z = 0) → ∀ t ∈ Ioc (0 : ℝ) 1,
        ‖∫ X, cut p β X * base p χ r X * lin T V h (t * Complex.I) X‖ ≤ B * tail R ρ := by
  obtain ⟨R₁, hR₁, hs₁⟩ := hχ'.isCompact.isBounded.subset_ball_lt 0 (0 : Points m)
  obtain ⟨R₂, hR₂, hs₂⟩ := hr'.isCompact.isBounded.subset_ball_lt 0 (0 : ℝ)
  let R := max R₁ R₂
  have hR : 0 < R := hR₁.trans_le (le_max_left _ _)
  have h1 : ∀ x, R < ‖x‖ → χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h' =>
    absurd ((mem_ball_zero_iff.1 (hs₁ h')).trans_le (le_max_left R₁ R₂)) (not_lt.2 hx.le)
  have h2 : ∀ t, R < |t| → r t = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h' =>
    absurd ((mem_ball_zero_iff.1 (hs₂ h')).trans_le (le_max_right R₁ R₂)) (not_lt.2 hx.le)
  obtain ⟨A, K, hA, hAK⟩ := hV R
  choose q hq0 hq using fun k => ders_bound (h := h) (p := p) hχ hr hR.le h1 h2 k
  let Q := ∑ k ∈ Finset.range (2 * K + 1), q k
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun k _ => hq0 k
  let v := volume.real (closedBall (0 : Points m) R)
  have hv : 0 ≤ v := measureReal_nonneg
  refine ⟨R, 3 ^ (2 * K) * (Q * A * v), by positivity, fun β ρ hβ hβ' hβ1 hβ0 t ht => ?_⟩
  let Θ : Points (m + 1) → ℂ := fun X => cut p β X * base p χ r X
  have hΘ : ContDiff ℝ ∞ Θ := (cut_smooth hβ).mul (base_smooth hχ hr)
  have hΘ' : HasCompactSupport Θ := by
    obtain ⟨R₃, hR₃, hs₃⟩ := hβ'.isCompact.isBounded.subset_ball_lt 0 (0 : Space)
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Points (m + 1)) (R₃ + R + R))
      fun X hX => ?_
    by_contra h'
    have h3 : β (spatial (X p)) ≠ 0 := fun h => h' (by simp [Θ, cut, h])
    have h4 : X ∈ region p R := by
      by_contra h
      exact h' (by simp only [Θ]; rw [base_off h1 h2 X h, mul_zero])
    have h5 : ‖spatial (X p)‖ ≤ R₃ := by
      have := hs₃ (subset_tsupport _ (Function.mem_support.2 h3))
      exact (mem_ball_zero_iff.1 this).le
    refine hX (mem_closedBall_zero_iff.2 (abs_le_of_sq_le_sq' ?_ (by positivity)).2)
    rw [norm_split p, norm_sq_split, ← sq_abs (time (X p))]
    have h6 : ‖spatial (X p)‖ ^ 2 ≤ R₃ ^ 2 := by gcongr
    have h7 : |time (X p)| ^ 2 ≤ R ^ 2 := by gcongr; exact h4.1
    have h8 : ‖rest p X‖ ^ 2 ≤ R ^ 2 := by gcongr; exact h4.2
    nlinarith [mul_pos hR₃ hR, mul_pos hR hR]
  have key := tube_uniform T hp hD V hh hΘ hΘ' (K := K) (A := Q * A * v * tail R ρ)
    (by have := tail_nonneg R ρ; positivity) (fun k hk t ht => ?_) t ht
  · refine key.trans_eq ?_
    ring
  · have ht0 := ht.1
    have e : ders h Θ k = fun X => cut p β X * ders h (base p χ r) k X :=
      ders_cut hβ (base_smooth hχ hr) k
    rw [e]
    refine (outer_bound (p := p) (R := R) (ρ := ρ) (c := Q * (A * t⁻¹ ^ K)) (by positivity)
      fun X => ?_).trans_eq (by ring)
    by_cases hX : X ∈ region p R ∩ {X | ρ < ‖spatial (X p)‖}
    · change ‖cut p β X * ders h (base p χ r) k X * lin T V h (t * Complex.I) X‖ ≤ _
      rw [indicator_of_mem hX, norm_mul, norm_mul]
      have h3 : ‖cut p β X‖ ≤ 1 := (Complex.norm_real _).trans_le (hβ1 _)
      have h4 : ‖ders h (base p χ r) k X‖ ≤ Q := (hq k X).trans
        (Finset.single_le_sum (fun k _ => hq0 k) (Finset.mem_range.2 (by omega)))
      have h5 : ‖cut p β X‖ * ‖ders h (base p χ r) k X‖ ≤ Q :=
        (mul_le_of_le_one_left (norm_nonneg _) h3).trans h4
      rw [mul_assoc Q]
      exact mul_le_mul h5 (hAK t ht X hX.1) (norm_nonneg _) hQ
    · rw [indicator_of_notMem hX, mul_zero]
      refine le_of_eq (norm_eq_zero.2 ?_)
      change cut p β X * ders h (base p χ r) k X * lin T V h (t * Complex.I) X = 0
      by_cases h3 : X ∈ region p R
      · have h4 : β (spatial (X p)) = 0 := hβ0 _ (not_lt.1 fun h => hX ⟨h3, h⟩)
        simp [cut, h4]
      · rw [ders_off (region_closed p R) (base_off h1 h2) k X h3]
        simp

end

section
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- The spatial window of radius `k + 1`. -/
def bw (k : ℕ) (z : Space) : ℝ := bump (((k : ℝ) + 1)⁻¹ • z)

lemma bw_smooth (k : ℕ) : ContDiff ℝ ∞ (bw k) :=
  bump_smooth.comp (contDiff_const_smul (((k : ℝ) + 1)⁻¹))

lemma bw_compact (k : ℕ) : HasCompactSupport (bw k) :=
  bump.hasCompactSupport.comp_smul (by positivity)

lemma bw_one {k : ℕ} {z : Space} (h : ‖z‖ ≤ (k : ℝ) + 1) : bw k z = 1 := by
  refine bump.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ?_)
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
  exact (inv_mul_le_iff₀ (by positivity)).2 (by simpa [bump] using h)

lemma lin_meas {order : ℕ → ℕ} (hp : Props T order) {N : ℕ} (v : Fin N → T.Tag)
    {h : Fin N → ℝ} (hh : StrictMono h) {t : ℝ} (ht : 0 < t) :
    AEStronglyMeasurable (lin T v h (t * Complex.I)) volume := by
  have h1 : ∀ k : ℕ, AEStronglyMeasurable (lin T v h (t * Complex.I))
      (volume.restrict (ball (0 : Points N) k)) := fun k =>
    (fam_meas T hp v (s := fun i => t * h i)
      (fun i j hij => mul_lt_mul_of_pos_left (hh hij) ht) (Nat.cast_nonneg k)).congr
      (Eventually.of_forall fun x => (lin_eq T v h t x).symm)
  have h2 := AEStronglyMeasurable.iUnion h1
  rwa [iUnion_ball_nat, Measure.restrict_univ] at h2

/-- Without the space cutoff the smeared correlation is still absolutely integrable. -/
lemma full_int {order : ℕ → ℕ} (hp : Props T order) {m : ℕ} {V : Fin (m + 1) → T.Tag}
    {p : Fin (m + 1)} {h : Fin (m + 1) → ℝ} (hh : StrictMono h) (hV : TubeDecay T V p h)
    {χ : Points m → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχ' : HasCompactSupport χ)
    {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hr' : HasCompactSupport r) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    Integrable fun X => base p χ r X * lin T V h (t * Complex.I) X := by
  obtain ⟨R₁, hR₁, hs₁⟩ := hχ'.isCompact.isBounded.subset_ball_lt 0 (0 : Points m)
  obtain ⟨R₂, hR₂, hs₂⟩ := hr'.isCompact.isBounded.subset_ball_lt 0 (0 : ℝ)
  let R := max R₁ R₂
  have hR : 0 < R := hR₁.trans_le (le_max_left _ _)
  have h1 : ∀ x, R < ‖x‖ → χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h' =>
    absurd ((mem_ball_zero_iff.1 (hs₁ h')).trans_le (le_max_left R₁ R₂)) (not_lt.2 hx.le)
  have h2 : ∀ t, R < |t| → r t = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h' =>
    absurd ((mem_ball_zero_iff.1 (hs₂ h')).trans_le (le_max_right R₁ R₂)) (not_lt.2 hx.le)
  obtain ⟨A, K, hA, hAK⟩ := hV R
  obtain ⟨q, hq0, hq⟩ := ders_bound (h := h) (p := p) hχ hr hR.le h1 h2 0
  have ht0 := ht.1
  refine ((join_mp p).integrable_comp_emb (join_emb p)).1 ?_
  let f1 : Spacetime → ℝ := {y : Spacetime | |time y| ≤ R}.indicator
    fun y => (1 + ‖spatial y‖) ^ (-5 : ℝ)
  let f2 : Points m → ℝ := (closedBall (0 : Points m) R).indicator fun _ => 1
  have i1 : Integrable f1 := (integrable_indicator_iff (slab_closed R)).2 (slab_weight R)
  have i2 : Integrable f2 := (integrable_indicator_iff measurableSet_closedBall).2
    (integrableOn_const (measure_closedBall_lt_top).ne)
  refine Integrable.mono' ((i1.mul_prod i2).const_mul (q * (A * t⁻¹ ^ K))) ?_
    (Eventually.of_forall fun z => ?_)
  · exact ((base_smooth hχ hr).continuous.aestronglyMeasurable.mul
      (lin_meas T hp V hh ht.1)).comp_measurePreserving (join_mp p)
  · by_cases hz : join p z.1 z.2 ∈ region p R
    · have h3 := hAK t ht _ hz
      simp only [region, mem_setOf_eq, join_same, rest_join] at hz
      have h4 : z.1 ∈ {y : Spacetime | |time y| ≤ R} := hz.1
      have h5 : z.2 ∈ closedBall (0 : Points m) R := mem_closedBall_zero_iff.2 hz.2
      simp only [f1, f2, indicator_of_mem h4, indicator_of_mem h5, mul_one, Function.comp_apply]
      rw [norm_mul, mul_assoc q]
      rw [join_same] at h3
      exact mul_le_mul (hq _) h3 (norm_nonneg _) hq0
    · simp only [Function.comp_apply]
      rw [base_off h1 h2 _ hz, zero_mul, norm_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (indicator_nonneg (fun y _ => by positivity) _)
        (indicator_nonneg (fun _ _ => zero_le_one) _))

/-- **The error of the window**: it tends to zero uniformly in the height. -/
theorem window_error {order : ℕ → ℕ} (hp : Props T order) (hD : Dom T) {m : ℕ}
    {V : Fin (m + 1) → T.Tag} {p : Fin (m + 1)} {h : Fin (m + 1) → ℝ} (hh : StrictMono h)
    (hV : TubeDecay T V p h) {χ : Points m → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχ' : HasCompactSupport χ)
    {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hr' : HasCompactSupport r) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ k, ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖(∫ X, base p χ r X * lin T V h (t * Complex.I) X) -
        ∫ X, cut p (bw k) X * base p χ r X * lin T V h (t * Complex.I) X‖ ≤ ε k := by
  obtain ⟨R, B, hB, hb⟩ := window_tail T hp hD hh hV hχ hχ' hr hr'
  refine ⟨fun k => B * tail R k, by simpa using (tail_zero R).const_mul B, fun k t ht => ?_⟩
  have hI := full_int T hp hh hV hχ hχ' hr hr' ht
  have hc1 : ∀ l X, ‖cut p (bw l) X‖ ≤ 1 := fun l X => by
    have h0 : 0 ≤ bw l (spatial (X p)) := bump.nonneg
    have h1 : bw l (spatial (X p)) ≤ 1 := bump.le_one
    unfold cut
    rwa [Complex.norm_real, Real.norm_of_nonneg h0]
  have hIc : ∀ l, Integrable fun X => cut p (bw l) X * base p χ r X * lin T V h (t * Complex.I) X := by
    intro l
    simp_rw [mul_assoc]
    exact hI.bdd_mul (cut_smooth (bw_smooth l)).continuous.aestronglyMeasurable
      (Eventually.of_forall (hc1 l))
  have hlim : Tendsto (fun l : ℕ => (∫ X, cut p (bw l) X * base p χ r X * lin T V h (t * Complex.I) X) -
      ∫ X, cut p (bw k) X * base p χ r X * lin T V h (t * Complex.I) X) atTop
      (𝓝 ((∫ X, base p χ r X * lin T V h (t * Complex.I) X) -
        ∫ X, cut p (bw k) X * base p χ r X * lin T V h (t * Complex.I) X)) := by
    refine Tendsto.sub_const ?_ _
    refine tendsto_integral_of_dominated_convergence
      (fun X => ‖base p χ r X * lin T V h (t * Complex.I) X‖) (fun l => (hIc l).1) hI.norm
      (fun l => Eventually.of_forall fun X => ?_) (Eventually.of_forall fun X => ?_)
    · rw [mul_assoc, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hc1 l X)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈‖spatial (X p)‖⌉₊] with l hl
      have h1 : ‖spatial (X p)‖ ≤ (l : ℝ) + 1 := (Nat.ceil_le.1 hl).trans (by linarith)
      simp [cut, bw_one h1]
  refine le_of_tendsto hlim.norm ?_
  filter_upwards [eventually_ge_atTop k] with l hl
  have e : (∫ X, cut p (bw l) X * base p χ r X * lin T V h (t * Complex.I) X) -
      ∫ X, cut p (bw k) X * base p χ r X * lin T V h (t * Complex.I) X =
      ∫ X, cut p (fun z => bw l z - bw k z) X * base p χ r X * lin T V h (t * Complex.I) X := by
    rw [← integral_sub (hIc l) (hIc k)]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only [cut]
    push_cast
    ring
  rw [e]
  refine hb _ k ((bw_smooth l).sub (bw_smooth k)) ((bw_compact l).sub (bw_compact k))
    (fun z => ?_) (fun z hz => ?_) t ht
  · have a1 : 0 ≤ bw l z := bump.nonneg
    have a2 : bw l z ≤ 1 := bump.le_one
    have a3 : 0 ≤ bw k z := bump.nonneg
    have a4 : bw k z ≤ 1 := bump.le_one
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have h1 : (k : ℝ) ≤ l := Nat.cast_le.2 hl
    rw [bw_one (by linarith), bw_one (by linarith), sub_self]

/-- The uncut integral is the smeared charge of the slab identity. -/
lemma full_charge {order : ℕ → ℕ} (hp : Props T order) {s : Axis → Axis → T.Field 4} {n : ℕ}
    (v : Fin (n + 1) → T.Tag) {a : Fin (n + 1) → ℝ} {p : Fin (n + 2)} {γ : ℝ}
    (hh : StrictMono (ins p γ a)) (hV : TubeDecay T (ins p ⟨4, s 3 0⟩ v) p (ins p γ a))
    {χ : Points (n + 1) → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχ' : HasCompactSupport χ)
    {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hr' : HasCompactSupport r) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    ∫ X, base p χ r X * lin T (ins p ⟨4, s 3 0⟩ v) (ins p γ a) (t * Complex.I) X =
      ∫ x, χ x * charge T s v (fun i => t * a i) r p (t * γ) x := by
  have hI := full_int T hp hh hV hχ hχ' hr hr' ht
  have hI' := ((join_mp p).integrable_comp_emb (join_emb p)).2 hI
  rw [← (join_mp p).integral_comp (join_emb p)]
  refine (integral_prod_symm _ hI').trans ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [charge, Function.comp_apply]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have e : (fun i => t * ins p γ a i) = ins p (t * γ) fun i => t * a i := by
    funext i
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove p i <;> simp
  simp only [base, rest_join, join_same]
  rw [lin_eq, e]
  ring

/-- **The window limit.** If the windowed terms have boundary values, and the derivative term has
the boundary value `d`, then the difference of the two windowed terms tends to `d`. -/
theorem window_limit {order : ℕ → ℕ} (hp : Props T order) {s : Axis → Axis → T.Field 4}
    (hw : EuclidWard T s) (hdec : EuclidDecay T s) (hD : Dom T) {n : ℕ} (v : Fin (n + 1) → T.Tag)
    {a : Fin (n + 1) → ℝ} (ha : StrictMono a) {p q : Fin (n + 2)} {γ γ' : ℝ} (hγ : γ' < γ)
    (hsp : StrictMono (ins p γ a)) (hsq : StrictMono (ins q γ' a))
    (hVp : SlotDom T (ins p ⟨4, s 3 0⟩ v) p) (hVq : SlotDom T (ins q ⟨4, s 3 0⟩ v) q)
    (hTp : TubeDecay T (ins p ⟨4, s 3 0⟩ v) p (ins p γ a))
    (hTq : TubeDecay T (ins q ⟨4, s 3 0⟩ v) q (ins q γ' a))
    {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hr0 : HasCompactSupport r) (hr1 : ∫ t, r t = 1)
    {χ : Points (n + 1) → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχ' : HasCompactSupport χ)
    {P Q : ℕ → ℂ} {d : ℂ}
    (hP : ∀ k, Tendsto (fun t : ℝ => ∫ X, cut p (bw k) X * base p χ r X *
      lin T (ins p ⟨4, s 3 0⟩ v) (ins p γ a) (t * Complex.I) X) (𝓝[>] 0) (𝓝 (P k)))
    (hQ : ∀ k, Tendsto (fun t : ℝ => ∫ X, cut q (bw k) X * base q χ r X *
      lin T (ins q ⟨4, s 3 0⟩ v) (ins q γ' a) (t * Complex.I) X) (𝓝[>] 0) (𝓝 (Q k)))
    (hd : Tendsto (fun t : ℝ => -∑ i ∈ Finset.univ.filter (fun i => γ' < a i ∧ a i < γ),
      ∫ x, fderiv ℝ χ x (PiLp.single 2 i (EuclideanSpace.single 0 1)) *
        lin T v a (t * Complex.I) x) (𝓝[>] 0) (𝓝 d)) :
    Tendsto (fun k => P k - Q k) atTop (𝓝 d) := by
  obtain ⟨ε₁, he1, h1⟩ := window_error T hp hD hsp hTp hχ hχ' hr hr0
  obtain ⟨ε₂, he2, h2⟩ := window_error T hp hD hsq hTq hχ hχ' hr hr0
  have key : ∀ k, ‖P k - Q k - d‖ ≤ ε₁ k + ε₂ k := by
    intro k
    refine le_of_tendsto (((hP k).sub (hQ k)).sub hd).norm ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have e : (∫ X, base p χ r X * lin T (ins p ⟨4, s 3 0⟩ v) (ins p γ a) (t * Complex.I) X) -
        (∫ X, base q χ r X * lin T (ins q ⟨4, s 3 0⟩ v) (ins q γ' a) (t * Complex.I) X) =
        -∑ i ∈ Finset.univ.filter (fun i => γ' < a i ∧ a i < γ),
          ∫ x, fderiv ℝ χ x (PiLp.single 2 i (EuclideanSpace.single 0 1)) *
            lin T v a (t * Complex.I) x := by
      rw [full_charge T hp v hsp hTp hχ hχ' hr hr0 ht, full_charge T hp v hsq hTq hχ hχ' hr hr0 ht]
      have m1 : ∀ {N : ℕ} {f : Fin N → ℝ}, StrictMono f → StrictMono fun i => t * f i :=
        fun hf i j hij => mul_lt_mul_of_pos_left (hf hij) ht.1
      have m2 : ∀ (p : Fin (n + 2)) (γ : ℝ), (fun i => t * ins p γ a i) =
          ins p (t * γ) fun i => t * a i := by
        intro p γ
        funext i
        obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove p i <;> simp
      rw [slab_complex T hp hw hdec hD v (m1 ha) (mul_lt_mul_of_pos_left hγ ht.1)
        (m2 p γ ▸ m1 hsp) (m2 q γ' ▸ m1 hsq) hVp hVq hr hr0 hr1 hχ hχ']
      simp only [mul_lt_mul_iff_right₀ ht.1, lin_eq]
    rw [← e]
    have h3 := (norm_sub_le _ _).trans (add_le_add (h1 k t ht) (h2 k t ht))
    rw [← norm_neg]
    refine le_trans (le_of_eq ?_) h3
    congr 1
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun k => norm_nonneg _) key (by simpa using he1.add he2)

end

section growth
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- Tempered growth of the continued correlations in the ordered tube. -/
def Growth : Prop :=
  ∀ (n : ℕ) (v : Fin n → T.Tag), ∃ (A : ℝ) (K : ℕ), ∀ (z : Fin n → ℂ), ∀ δ ∈ Ioc (0 : ℝ) 1,
    (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X : Fin n → Space,
      ‖T.continuation v z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K

/-- Tempered growth with decay in the position of the stress insertion. -/
def StressDecay (s : Axis → Axis → T.Field 4) : Prop :=
  ∀ (n : ℕ) (v : Fin n → T.Tag) (p : Fin (n + 1)), ∃ (A : ℝ) (K : ℕ), ∀ (z : Fin (n + 1) → ℂ),
    ∀ δ ∈ Ioc (0 : ℝ) 1, (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X : Fin (n + 1) → Space,
      ‖T.continuation (ins p ⟨4, s 3 0⟩ v) z X‖ ≤
        A * ((1 + ‖z‖ + ‖fun i => X (p.succAbove i)‖) / δ) ^ K * (1 + ‖X p‖) ^ (-5 : ℝ)

lemma gap_exists {N : ℕ} {h : Fin N → ℝ} (hh : StrictMono h) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ i j, i < j → δ ≤ h j - h i := by
  have h1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i j, i < j → δ ≤ h j - h i := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i < j
    · have h2 : (0 : ℝ) < h j - h i := sub_pos.2 (hh hij)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h2)] with δ hδ _ using le_of_lt hδ
    · exact Eventually.of_forall fun δ h => absurd h hij
  obtain ⟨δ, h2, h3⟩ := (h1.and (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).exists
  exact ⟨δ, h3, h2⟩

lemma spatial_le (y : Spacetime) : ‖spatial y‖ ≤ ‖y‖ := by
  refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg y)).2
  rw [norm_sq_split]
  nlinarith [sq_nonneg (time y)]

lemma points_le {N : ℕ} (x : Points N) : ‖Hierarchy.spatialPoints x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
    (spatial_le (x i)).trans (PiLp.norm_apply_le x i)

/-- A ball in the tube with a uniform gap. -/
lemma ball_gap {N : ℕ} {z : Fin N → ℂ} (hz : z ∈ Hierarchy.orderedTube N) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ w ∈ ball z δ, ‖w‖ ≤ ‖z‖ + 1 ∧ ∀ i j, i < j → δ ≤ (w j).im - (w i).im := by
  have hz : StrictMono fun i => (z i).im := hz
  obtain ⟨δ, hδ, h⟩ := gap_exists hz
  refine ⟨δ / 3, ⟨by linarith [hδ.1], by linarith [hδ.1, hδ.2]⟩, fun w hw => ⟨?_, fun i j hij => ?_⟩⟩
  · have h1 : ‖w - z‖ < δ / 3 := by rw [← dist_eq_norm]; exact hw
    have h2 := norm_add_le (w - z) z
    rw [sub_add_cancel] at h2
    linarith [hδ.1, hδ.2]
  · have h1 : ∀ i, |(w i).im - (z i).im| ≤ δ / 3 := fun i => by
      rw [← Complex.sub_im]
      refine (Complex.abs_im_le_norm _).trans ?_
      have := (dist_le_pi_dist w z i).trans (mem_ball.1 hw).le
      rwa [dist_eq_norm] at this
    have h2 := abs_le.1 (h1 i)
    have h3 := abs_le.1 (h1 j)
    have h4 := h i j hij
    linarith [h2.1, h2.2, h3.1, h3.2]

lemma pow_bound {A x y δ : ℝ} {K : ℕ} (hδ : 0 < δ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    A * (x / δ) ^ K ≤ |A| * (y / δ) ^ K :=
  mul_le_mul (le_abs_self A) (pow_le_pow_left₀ (by positivity) (by gcongr) K) (by positivity)
    (abs_nonneg A)

lemma growth_dom (hG : Growth T) : Dom T := by
  intro n v z hz R
  obtain ⟨A, K, h⟩ := hG n v
  obtain ⟨δ, hδ, hb⟩ := ball_gap hz
  refine ⟨δ, hδ.1, (closedBall (0 : Points n) R).indicator fun _ =>
    |A| * ((1 + (‖z‖ + 1) + R) / δ) ^ K, (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (measure_closedBall_lt_top).ne), Eventually.of_forall fun x hx w hw => ?_⟩
  rw [indicator_of_mem (mem_closedBall_zero_iff.2 hx.le)]
  obtain ⟨h1, h2⟩ := hb w hw
  refine (h w δ hδ h2 _).trans (pow_bound hδ.1 (by positivity) ?_)
  linarith [points_le x]

lemma rest_points {m : ℕ} (p : Fin (m + 1)) (X : Points (m + 1)) :
    (fun i => Hierarchy.spatialPoints X (p.succAbove i)) = Hierarchy.spatialPoints (rest p X) := rfl

lemma decay_slot {s : Axis → Axis → T.Field 4} (hS : StressDecay T s) {m : ℕ}
    (v : Fin m → T.Tag) (p : Fin (m + 1)) : SlotDom T (ins p ⟨4, s 3 0⟩ v) p := by
  intro z hz R
  obtain ⟨A, K, h⟩ := hS m v p
  obtain ⟨δ, hδ, hb⟩ := ball_gap hz
  refine ⟨δ, hδ.1, |A| * ((1 + (‖z‖ + 1) + R) / δ) ^ K, fun x hx y w hw => ?_⟩
  obtain ⟨h1, h2⟩ := hb w hw
  have h3 := h w δ hδ h2 (Hierarchy.spatialPoints (join p y x))
  rw [rest_points, rest_join] at h3
  have h4 : Hierarchy.spatialPoints (join p y x) p = spatial y := by
    change spatial (join p y x p) = _
    rw [join_same]
  rw [h4] at h3
  refine h3.trans (mul_le_mul_of_nonneg_right (pow_bound hδ.1 (by positivity) ?_) (by positivity))
  linarith [points_le x]

/-- The complex times at height `t`. -/
lemma lin_gap {N : ℕ} {h : Fin N → ℝ} {δ t : ℝ} (hδ : ∀ i j, i < j → δ ≤ h j - h i) (ht : 0 < t)
    (x : Points N) : ∀ i j, i < j → t * δ ≤
      ((time (x j) : ℂ) + (t * Complex.I) * h j).im - ((time (x i) : ℂ) + (t * Complex.I) * h i).im := by
  intro i j hij
  have := mul_le_mul_of_nonneg_left (hδ i j hij) ht.le
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
    Complex.I_re, Complex.I_im]
  linarith

lemma lin_norm {N : ℕ} {h : Fin N → ℝ} {t R : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) {x : Points N}
    (hR : 0 ≤ R) (hx : ∀ i, |time (x i)| ≤ R) :
    ‖fun i => (time (x i) : ℂ) + (t * Complex.I) * h i‖ ≤ R + ‖h‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg ht.1.le]
  exact add_le_add (hx i) ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (norm_le_pi_norm h i))

lemma split_power (A y : ℝ) {t δ : ℝ} (K : ℕ) :
    A * (y / (t * δ)) ^ K = A * (y / δ) ^ K * t⁻¹ ^ K := by
  rw [mul_assoc, ← mul_pow]
  congr 2
  rw [div_mul_eq_div_div, div_div, mul_comm t δ, ← div_div, div_eq_mul_inv _ t]

lemma growth_lin (hG : Growth T) {N : ℕ} (v : Fin N → T.Tag) {h : Fin N → ℝ} (hh : StrictMono h)
    {R : ℝ} (hR : 0 ≤ R) : ∃ (A : ℝ) (K : ℕ), 0 ≤ A ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x : Points N, ‖x‖ ≤ R →
      ‖lin T v h (t * Complex.I) x‖ ≤ A * t⁻¹ ^ K := by
  obtain ⟨A, K, hA⟩ := hG N v
  obtain ⟨δ, hδ, hg⟩ := gap_exists hh
  have hδ0 := hδ.1
  refine ⟨|A| * ((1 + (R + ‖h‖) + R) / δ) ^ K, K, by positivity, fun t ht x hx => ?_⟩
  have h0 : 0 < t * δ := mul_pos ht.1 hδ.1
  refine (hA _ (t * δ) ⟨h0, mul_le_one₀ ht.2 hδ.1.le hδ.2⟩ (lin_gap hg ht.1 x) _).trans ?_
  rw [← split_power]
  refine pow_bound h0 (by positivity) ?_
  have h1 := lin_norm (h := h) ht hR fun i => (time_le x i).trans hx
  linarith [points_le x]

lemma decay_tube {s : Axis → Axis → T.Field 4} (hS : StressDecay T s) {m : ℕ}
    (v : Fin m → T.Tag) (p : Fin (m + 1)) {h : Fin (m + 1) → ℝ} (hh : StrictMono h) :
    TubeDecay T (ins p ⟨4, s 3 0⟩ v) p h := by
  intro R
  obtain ⟨A, K, hA⟩ := hS m v p
  obtain ⟨δ, hδ, hg⟩ := gap_exists hh
  have hδ0 := hδ.1
  refine ⟨|A| * ((1 + (|R| + ‖h‖) + |R|) / δ) ^ K, K, by positivity, fun t ht X hX => ?_⟩
  have h0 : 0 < t * δ := mul_pos ht.1 hδ.1
  have h3 := hA _ (t * δ) ⟨h0, mul_le_one₀ ht.2 hδ.1.le hδ.2⟩ (lin_gap hg ht.1 X)
    (Hierarchy.spatialPoints X)
  rw [rest_points] at h3
  refine h3.trans ?_
  rw [← split_power]
  refine mul_le_mul_of_nonneg_right (pow_bound h0 (by positivity) ?_) (by positivity)
  have hX2 : ‖rest p X‖ ≤ |R| := hX.2.trans (le_abs_self R)
  have h1 := lin_norm (h := h) ht (abs_nonneg R) (x := X) fun i => by
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove p i
    · exact hX.1.trans (le_abs_self R)
    · exact (time_le (rest p X) j).trans hX2
  linarith [points_le (rest p X)]

end growth

section shift

/-- Taylor's estimate from a bound of the second derivative. -/
lemma taylor_two {f f' f'' : ℝ → ℂ} {B : ℝ} (h1 : ∀ r ∈ ball (0 : ℝ) 1, HasDerivAt f (f' r) r)
    (h2 : ∀ r ∈ ball (0 : ℝ) 1, HasDerivAt f' (f'' r) r) (hB : ∀ r ∈ ball (0 : ℝ) 1, ‖f'' r‖ ≤ B)
    {r : ℝ} (hr : r ∈ ball (0 : ℝ) 1) : ‖f r - f 0 - r * f' 0‖ ≤ B * |r| ^ 2 := by
  have h0 : (0 : ℝ) ∈ ball (0 : ℝ) 1 := mem_ball_self one_pos
  have a1 : ∀ u ∈ ball (0 : ℝ) 1, ‖f' u - f' 0‖ ≤ B * |u| := by
    intro u hu
    have := (convex_ball (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (h2 x hx).hasDerivWithinAt) hB h0 hu
    simpa using this
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 h0)
  have hs : closedBall (0 : ℝ) |r| ⊆ ball 0 1 := closedBall_subset_ball (by simpa using hr)
  have a2 := (convex_closedBall (0 : ℝ) |r|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u : ℝ => f u - u * f' 0) (f' := fun u => f' u - f' 0) (C := B * |r|)
    (fun x hx => by
      have h3 : HasDerivAt (fun u : ℝ => (u : ℂ) * f' 0) (f' 0) x := by
        simpa using ((hasDerivAt_id x).ofReal_comp).mul_const (f' 0)
      exact ((h1 x (hs hx)).sub h3).hasDerivWithinAt)
    (fun x hx => (a1 x (hs hx)).trans (mul_le_mul_of_nonneg_left (by simpa using hx) hB0))
    (mem_closedBall_self (abs_nonneg r)) (y := r) (by simp)
  have e : f r - r * f' 0 - (f 0 - (0 : ℝ) * f' 0) = f r - f 0 - r * f' 0 := by push_cast; ring
  rw [e] at a2
  refine a2.trans_eq ?_
  rw [sub_zero, Real.norm_eq_abs]
  ring

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

lemma trans_fderiv {N : ℕ} (Θ : Points N → ℂ) (c e x : Points N) :
    fderiv ℝ (fun x => Θ (x - c)) x e = fderiv ℝ Θ (x - c) e := by
  simp only [sub_eq_add_neg]
  rw [fderiv_comp_add_right]

lemma trans_ders {N : ℕ} (h : Fin N → ℝ) (Θ : Points N → ℂ) (c : Points N) (k : ℕ) :
    ders h (fun x => Θ (x - c)) k = fun x => ders h Θ k (x - c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext x
    change fderiv ℝ (ders h (fun x => Θ (x - c)) k) x (dirc h) = _
    rw [ih]
    exact trans_fderiv _ _ _ _

/-- The smeared correlation is bounded uniformly in the height and in bounded translations. -/
lemma trans_uniform {order : ℕ → ℕ} (hp : Props T order) (hG : Growth T) {N : ℕ}
    (v : Fin N → T.Tag) {h : Fin N → ℝ} (hh : StrictMono h) {Θ : Points N → ℂ}
    (hΘ : ContDiff ℝ ∞ Θ) (hΘ' : HasCompactSupport Θ) (c : ℝ) (hc : 0 ≤ c) :
    ∃ B : ℝ, ∀ e : Points N, ‖e‖ ≤ c → ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖∫ x, Θ (x - e) * lin T v h (t * Complex.I) x‖ ≤ B := by
  obtain ⟨R, hR, hs⟩ := hΘ'.isCompact.isBounded.subset_ball_lt 0 (0 : Points N)
  obtain ⟨A, K, hA, hAK⟩ := growth_lin T hG v hh (R := R + c) (by positivity)
  have hb : ∀ k, ∃ q : ℝ, ∀ x, ‖ders h Θ k x‖ ≤ q := fun k =>
    (ders_nice h hΘ hΘ' k).2.exists_bound_of_continuous (ders_nice h hΘ hΘ' k).1.continuous
  choose q hq using hb
  have hq0 : ∀ k, 0 ≤ q k := fun k => (norm_nonneg _).trans (hq k 0)
  let Q := ∑ k ∈ Finset.range (2 * K + 1), q k
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun k _ => hq0 k
  let V := volume.real (closedBall (0 : Points N) (R + c))
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨3 ^ (2 * K) * (Q * A * V), fun e he t ht => ?_⟩
  refine tube_uniform T hp (growth_dom T hG) v hh (Θ := fun x => Θ (x - e))
    (hΘ.comp (contDiff_id.sub contDiff_const)) (hΘ'.comp_homeomorph (Homeomorph.subRight e))
    (K := K) (by positivity) (fun k hk t ht => ?_) t ht
  have ht0 := ht.1
  rw [trans_ders]
  have h1 : ∀ x, x ∉ closedBall (0 : Points N) (R + c) → ders h Θ k (x - e) = 0 := by
    intro x hx
    refine ders_off (isClosed_closedBall (x := (0 : Points N)) (ε := R)) (fun X hX =>
      image_eq_zero_of_notMem_tsupport fun h' => hX (ball_subset_closedBall (hs h'))) k _ fun h' => hx ?_
    have h2 := mem_closedBall_zero_iff.1 h'
    have h3 := norm_add_le (x - e) e
    rw [sub_add_cancel] at h3
    exact mem_closedBall_zero_iff.2 (by linarith)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0 : Points N) (R + c))
    fun x hx => by
      change ders h Θ k (x - e) * _ = 0
      rw [h1 x hx, zero_mul]]
  refine (norm_setIntegral_le_of_norm_le_const (C := Q * (A * t⁻¹ ^ K)) measure_closedBall_lt_top
    fun x hx => ?_).trans_eq (by ring)
  rw [norm_mul]
  exact mul_le_mul ((hq k _).trans (Finset.single_le_sum (fun k _ => hq0 k)
    (Finset.mem_range.2 (by omega)))) (hAK t ht x (mem_closedBall_zero_iff.1 hx)) (norm_nonneg _) hQ

/-- The smeared correlation of a translated test function is differentiable in the translation. -/
lemma trans_deriv {order : ℕ → ℕ} (hp : Props T order) (hG : Growth T) {N : ℕ}
    (v : Fin N → T.Tag) {h : Fin N → ℝ} (hh : StrictMono h) {Θ : Points N → ℂ}
    (hΘ : ContDiff ℝ ∞ Θ) (hΘ' : HasCompactSupport Θ) (u : Points N) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) {r : ℝ} (hr : r ∈ ball (0 : ℝ) 1) :
    HasDerivAt (fun r : ℝ => ∫ x, Θ (x - r • u) * lin T v h (t * Complex.I) x)
      (-∫ x, fderiv ℝ Θ (x - r • u) u * lin T v h (t * Complex.I) x) r := by
  obtain ⟨R, hR, hs⟩ := hΘ'.isCompact.isBounded.subset_ball_lt 0 (0 : Points N)
  let S : Set (Points N) := closedBall 0 (R + ‖u‖)
  have hS : MeasurableSet S := measurableSet_closedBall
  obtain ⟨A, K, hA, hAK⟩ := growth_lin T hG v hh (R := R + ‖u‖) (by positivity)
  have hk : Integrable (lin T v h (t * Complex.I)) (volume.restrict S) := by
    refine Integrable.mono' (g := fun _ => A * t⁻¹ ^ K)
      (integrableOn_const (measure_closedBall_lt_top).ne) (lin_meas T hp v hh ht.1).restrict ?_
    filter_upwards [ae_restrict_mem hS] with x hx
    exact hAK t ht x (mem_closedBall_zero_iff.1 hx)
  have hoff : ∀ a ∈ ball (0 : ℝ) 1, ∀ x, x ∉ S → x - a • u ∉ tsupport Θ := by
    intro a ha x hx h'
    have h2 := mem_ball_zero_iff.1 (hs h')
    have h3 := norm_add_le (x - a • u) (a • u)
    rw [sub_add_cancel, norm_smul] at h3
    have h4 : ‖a‖ * ‖u‖ ≤ ‖u‖ := mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.1 ha).le
    exact hx (mem_closedBall_zero_iff.2 (by linarith))
  have key := shift_deriv (ν := volume.restrict S) (Θ := fun x => Θ (x - r • u))
    (hΘ.comp (contDiff_id.sub contDiff_const)) (hΘ'.comp_homeomorph (Homeomorph.subRight (r • u))) hk u
  have key2 : HasDerivAt (fun a : ℝ => ∫ x in S, Θ (x - a • u) * lin T v h (t * Complex.I) x)
      (-∫ x in S, fderiv ℝ Θ (x - r • u) u * lin T v h (t * Complex.I) x) r := by
    have h1 := HasDerivAt.comp_sub_const r r (f := fun a : ℝ =>
      ∫ x in S, Θ (x - a • u - r • u) * lin T v h (t * Complex.I) x) (by rw [sub_self]; exact key)
    simp only [trans_fderiv] at h1
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun a => ?_)
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have : x - (a - r) • u - r • u = x - a • u := by rw [sub_smul]; abel
    simp only [this]
  have e1 : ∀ a ∈ ball (0 : ℝ) 1, ∫ x, Θ (x - a • u) * lin T v h (t * Complex.I) x =
      ∫ x in S, Θ (x - a • u) * lin T v h (t * Complex.I) x := fun a ha =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (hoff a ha x hx), zero_mul]).symm
  have e2 : ∫ x, fderiv ℝ Θ (x - r • u) u * lin T v h (t * Complex.I) x =
      ∫ x in S, fderiv ℝ Θ (x - r • u) u * lin T v h (t * Complex.I) x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (f := fun x => fderiv ℝ Θ x u)
        fun h' => hoff r hr x hx (tsupport_fderiv_apply_subset ℝ u h'), zero_mul]).symm
  rw [e2]
  refine key2.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hr] with a ha using e1 a ha

/-- **Differentiating the boundary value under a translation of the test function.** -/
theorem shift_limit {order : ℕ → ℕ} (hp : Props T order) (hG : Growth T) {N : ℕ}
    (v : Fin N → T.Tag) {h : Fin N → ℝ} (hh : StrictMono h) {Θ : Points N → ℂ}
    (hΘ : ContDiff ℝ ∞ Θ) (hΘ' : HasCompactSupport Θ) (u : Points N) {V : ℝ → ℂ} {d : ℂ}
    (hV : ∀ r, Tendsto (fun t : ℝ => ∫ x, Θ (x - r • u) * lin T v h (t * Complex.I) x) (𝓝[>] 0)
      (𝓝 (V r)))
    (hd : Tendsto (fun t : ℝ => -∫ x, fderiv ℝ Θ x u * lin T v h (t * Complex.I) x) (𝓝[>] 0) (𝓝 d)) :
    HasDerivAt V d 0 := by
  let Θ₁ : Points N → ℂ := fun x => fderiv ℝ Θ x u
  let Θ₂ : Points N → ℂ := fun x => fderiv ℝ Θ₁ x u
  have h1 : ContDiff ℝ ∞ Θ₁ := (hΘ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have h1' : HasCompactSupport Θ₁ := hΘ'.fderiv_apply (𝕜 := ℝ) u
  have h2 : ContDiff ℝ ∞ Θ₂ := (h1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have h2' : HasCompactSupport Θ₂ := h1'.fderiv_apply (𝕜 := ℝ) u
  obtain ⟨B, hB⟩ := trans_uniform T hp hG v hh h2 h2' ‖u‖ (norm_nonneg u)
  have key : ∀ r ∈ ball (0 : ℝ) 1, ‖V r - V 0 - r * d‖ ≤ B * |r| ^ 2 := by
    intro r hr
    refine le_of_tendsto (((hV r).sub (hV 0)).sub (hd.const_mul (r : ℂ))).norm ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have := taylor_two (B := B)
      (f := fun r => ∫ x, Θ (x - r • u) * lin T v h (t * Complex.I) x)
      (f' := fun r => -∫ x, Θ₁ (x - r • u) * lin T v h (t * Complex.I) x)
      (f'' := fun r => -(-∫ x, Θ₂ (x - r • u) * lin T v h (t * Complex.I) x))
      (fun r hr => trans_deriv T hp hG v hh hΘ hΘ' u ht hr)
      (fun r hr => (trans_deriv T hp hG v hh h1 h1' u ht hr).neg)
      (fun r hr => by
        rw [neg_neg]
        refine hB (r • u) ?_ t ht
        rw [norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.1 hr).le) hr
    simpa only [zero_smul, sub_zero] using this
  rw [hasDerivAt_iff_isLittleO]
  have h5 : (fun r : ℝ => V r - V 0 - (r - 0) • d) =O[𝓝 0] fun r : ℝ => r ^ 2 := by
    refine Asymptotics.IsBigO.of_bound B ?_
    filter_upwards [ball_mem_nhds (0 : ℝ) one_pos] with r hr
    have := key r hr
    rw [norm_pow, Real.norm_eq_abs, sub_zero, Complex.real_smul]
    exact this
  refine h5.trans_isLittleO ?_
  simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two

end shift

section
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

lemma tensor_smooth {N : ℕ} (t : Fin N → YangMills.TestFunction) :
    ContDiff ℝ ∞ (Hierarchy.tensorTest t) := by
  unfold Hierarchy.tensorTest
  refine contDiff_prod fun i _ => ?_
  exact ((t i).smooth ⊤).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N => Spacetime) i).contDiff

lemma tensor_compact {N : ℕ} {t : Fin N → YangMills.TestFunction}
    (ht : ∀ i, HasCompactSupport (t i : Spacetime → ℂ)) :
    HasCompactSupport (Hierarchy.tensorTest t) := by
  have h1 : IsCompact (univ.pi fun i => tsupport (t i : Spacetime → ℂ)) :=
    isCompact_univ_pi fun i => ht i
  refine HasCompactSupport.intro (h1.image
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin N => Spacetime).symm.continuous) fun x hx => ?_
  by_contra h
  refine hx ⟨x.ofLp, fun i _ => subset_tsupport _ ?_, rfl⟩
  exact fun h0 => h (Finset.prod_eq_zero (Finset.mem_univ i) h0)

/-- The derivative of a product test in one slot is the product test of the derivative. -/
lemma tensor_deriv {N : ℕ} (t : Fin N → YangMills.TestFunction) (p : Fin N)
    (q : YangMills.TestFunction) (e : Spacetime) (x : Points N) :
    fderiv ℝ (Hierarchy.tensorTest (Function.update t p q)) x (PiLp.single 2 p e) =
      Hierarchy.tensorTest (Function.update t p (LineDeriv.lineDerivOp e q)) x := by
  have hs : ∀ (q : YangMills.TestFunction) (y : Points N),
      Hierarchy.tensorTest (Function.update t p q) y =
        q (y p) * ∏ i ∈ Finset.univ.erase p, t i (y i) := by
    intro q y
    unfold Hierarchy.tensorTest
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p)]
    congr 1
    · simp
    · exact Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
  have h1 : HasLineDerivAt ℝ (Hierarchy.tensorTest (Function.update t p q))
      (fderiv ℝ (Hierarchy.tensorTest (Function.update t p q)) x (PiLp.single 2 p e)) x
      (PiLp.single 2 p e) :=
    ((tensor_smooth _).differentiable (by simp) x).hasFDerivAt.hasLineDerivAt _
  have h2 : HasLineDerivAt ℝ (Hierarchy.tensorTest (Function.update t p q))
      (fderiv ℝ q (x p) e * ∏ i ∈ Finset.univ.erase p, t i (x i)) x (PiLp.single 2 p e) := by
    have h3 : HasDerivAt (fun r : ℝ => q (x p + r • e)) (fderiv ℝ q (x p) e) 0 :=
      (q.differentiableAt (x := x p)).hasFDerivAt.hasLineDerivAt e
    refine (h3.mul_const _).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    change Hierarchy.tensorTest (Function.update t p q) (x + r • PiLp.single 2 p e) = _
    rw [hs]
    congr 1
    · simp
    · exact Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
  rw [h1.unique h2, hs, SchwartzMap.lineDerivOp_apply_eq_fderiv]

end
section
variable {H : HilbertSpace} {L : FieldLabels} (F : FieldSystem H L)

/-- A product of smeared fields applied to a vector. -/
def wd (v : List (L.carrier × YangMills.TestFunction)) (ψ : F.domain) : F.domain :=
  v.foldr (fun a φ => F.field a.1 a.2 φ) ψ

lemma vector_eq (v : List (L.carrier × YangMills.TestFunction)) :
    F.vector v = wd F v F.vacuum := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change F.field a.1 a.2 (F.vector v) = F.field a.1 a.2 (wd F v F.vacuum)
    rw [ih]

lemma wd_smul (v : List (L.carrier × YangMills.TestFunction)) (c : ℂ) (ψ : F.domain) :
    wd F v (c • ψ) = c • wd F v ψ := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change F.field a.1 a.2 (wd F v (c • ψ)) = c • F.field a.1 a.2 (wd F v ψ)
    rw [ih, map_smul]

end


section assembly

lemma ofFn_ins {α : Type} (A B : List α) (x : α) {N : ℕ} (hN : N = (A ++ B).length)
    (p : Fin (N + 1)) (hp : (p : ℕ) = A.length) :
    List.ofFn (ins p x fun i : Fin N => (A ++ B)[(i : ℕ)]'(hN ▸ i.2)) = A ++ x :: B := by
  refine List.ext_getElem (by simp [hN]; omega) fun i h1 h2 => ?_
  rw [List.getElem_ofFn]
  have hi : i < N + 1 := by simpa using h1
  obtain h | ⟨j, h⟩ := Fin.eq_self_or_eq_succAbove p ⟨i, hi⟩
  · have h3 : i = A.length := (congrArg Fin.val h).trans hp
    rw [h, ins_same]
    subst h3
    simp
  · rw [h, ins_succ]
    rcases lt_or_ge (j : ℕ) A.length with h4 | h4
    · have h5 : i = j := by
        have := congrArg Fin.val h
        rwa [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by simpa [hp] using h4))] at this
      subst h5
      simp [List.getElem_append_left h4]
    · have h5 : i = j + 1 := by
        have := congrArg Fin.val h
        rwa [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (by simpa [hp] using h4))] at this
      subst h5
      rw [List.getElem_append_right h4, List.getElem_append_right (by omega)]
      simp only [show (j : ℕ) + 1 - A.length = (j - A.length) + 1 by omega, List.getElem_cons_succ]

lemma ins_mono {n : ℕ} {a : Fin n → ℝ} (ha : StrictMono a) {p : Fin (n + 1)} {γ : ℝ}
    (h1 : ∀ i : Fin n, (i : ℕ) < p → a i < γ) (h2 : ∀ i : Fin n, (p : ℕ) ≤ i → γ < a i) :
    StrictMono (ins p γ a) := by
  intro i j hij
  obtain rfl | ⟨i, rfl⟩ := Fin.eq_self_or_eq_succAbove p i
  · obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove i j
    · exact absurd hij (lt_irrefl _)
    · rw [ins_same, ins_succ]
      exact h2 j (Fin.le_def.1 (Fin.lt_succAbove_iff_le_castSucc _ _ |>.1 hij))
  · obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove p j
    · rw [ins_same, ins_succ]
      exact h1 i (Fin.lt_def.1 (Fin.succAbove_lt_iff_castSucc_lt _ _ |>.1 hij))
    · rw [ins_succ, ins_succ]
      exact ha ((Fin.strictMono_succAbove p).lt_iff_lt.1 hij)

lemma tensor_ins {n : ℕ} (p : Fin (n + 1)) (f : YangMills.TestFunction)
    (t : Fin n → YangMills.TestFunction) (X : Points (n + 1)) :
    Hierarchy.tensorTest (ins p f t) X = f (X p) * Hierarchy.tensorTest t (rest p X) := by
  unfold Hierarchy.tensorTest
  rw [Fin.prod_univ_succAbove _ p]
  simp only [ins_same, ins_succ]
  rfl

/-- The test function of a window. -/
lemma window_test {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hr' : HasCompactSupport r) (k : ℕ) :
    ∃ f : YangMills.TestFunction, ∀ x, f x = ((r (time x) * bw k (spatial x) : ℝ) : ℂ) := by
  obtain ⟨R, hR, hs⟩ := hr'.isCompact.isBounded.subset_ball_lt 0 (0 : ℝ)
  have h0 : ∀ t, R < |t| → r t = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h' =>
    absurd (mem_ball_zero_iff.1 (hs h')) (not_lt.2 hx.le)
  have h1 : HasCompactSupport fun x : Spacetime => ((r (time x) * bw k (spatial x) : ℝ) : ℂ) := by
    have h2 := (win_compact h0 k).comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
    have e : (fun x : Spacetime => ((r (time x) * bw k (spatial x) : ℝ) : ℂ)) =
        (fun r : ℝ => (r : ℂ)) ∘ win r k := by
      funext x
      simp only [Function.comp_apply, win, bw]
      rw [mul_comm]
    rw [e]
    exact h2
  have h2 : ContDiff ℝ ∞ fun x : Spacetime => ((r (time x) * bw k (spatial x) : ℝ) : ℂ) := by
    have h3 : ContDiff ℝ ∞ (time : Spacetime → ℝ) := by unfold time; fun_prop
    exact Complex.ofRealCLM.contDiff.comp ((hr.comp h3).mul ((bw_smooth k).comp spL.contDiff))
  exact ⟨h1.toSchwartzMap h2, fun x => rfl⟩

lemma supp_bound (w : List (α × YangMills.TestFunction))
    (hK : ∀ a ∈ w, HasCompactSupport (a.2 : Spacetime → ℂ)) :
    ∃ R : ℝ, ∀ a ∈ w, ∀ z ∈ tsupport (a.2 : Spacetime → ℂ), ‖z‖ ≤ R := by
  induction w with
  | nil => exact ⟨0, by simp⟩
  | cons b w ih =>
    obtain ⟨R, hR⟩ := ih fun a ha => hK a (List.mem_cons_of_mem _ ha)
    obtain ⟨R', _, hR'⟩ := (hK b List.mem_cons_self).isCompact.isBounded.subset_ball_lt 0
      (0 : Spacetime)
    refine ⟨max R R', fun a ha z hz => ?_⟩
    rcases List.mem_cons.1 ha with rfl | h
    · exact (mem_ball_zero_iff.1 (hR' hz)).le.trans (le_max_right _ _)
    · exact (hR a h z hz).trans (le_max_left _ _)

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- The boundary axiom for the family with a common direction of the times. -/
lemma bdry {order : ℕ → ℕ} (hp : Props T order) {N : ℕ} (v : Fin N → T.Tag) {h : Fin N → ℝ}
    (hh : StrictMono h) (t : Fin N → YangMills.TestFunction) :
    Tendsto (fun r : ℝ => ∫ x, Hierarchy.tensorTest t x * lin T v h (r * Complex.I) x) (𝓝[>] 0)
      (𝓝 (T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) t)) := by
  refine (hp.reconstruction.boundary v h hh t).congr fun r => ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [mul_comm]
  congr 1
  unfold lin Hierarchy.complexShift
  congr 1
  funext i
  push_cast
  ring

/-- The vacuum expectation value with one inserted letter. -/
lemma vev_ins (τ : T.labels.carrier → T.Tag) (hτ : ∀ a, T.toLabel (τ a).1 (τ a).2 = a)
    (L A B : List (T.labels.carrier × YangMills.TestFunction)) (hL : L = A ++ B) {N : ℕ}
    (hN : N = L.length) (p : Fin (N + 1)) (hp : (p : ℕ) = A.length) (b : T.Field 4)
    (f : YangMills.TestFunction) :
    T.theory.fields.vacuumExpectation
      (fun i => T.toLabel (ins p (⟨4, b⟩ : T.Tag)
        (fun i : Fin N => τ (L[(i : ℕ)]'(hN ▸ i.2)).1) i).1
        (ins p (⟨4, b⟩ : T.Tag) (fun i : Fin N => τ (L[(i : ℕ)]'(hN ▸ i.2)).1) i).2)
      (ins p f fun i : Fin N => (L[(i : ℕ)]'(hN ▸ i.2)).2) =
    inner ℂ T.theory.fields.vacuum.1 (wd T.theory.fields A (T.theory.fields.field (T.toLabel 4 b) f
      (wd T.theory.fields B T.theory.fields.vacuum))).1 := by
  subst hL
  unfold FieldSystem.vacuumExpectation
  have h1 : (fun i => (T.toLabel (ins p (⟨4, b⟩ : T.Tag)
        (fun i : Fin N => τ ((A ++ B)[(i : ℕ)]'(hN ▸ i.2)).1) i).1
        (ins p (⟨4, b⟩ : T.Tag) (fun i : Fin N => τ ((A ++ B)[(i : ℕ)]'(hN ▸ i.2)).1) i).2,
      ins p f (fun i : Fin N => ((A ++ B)[(i : ℕ)]'(hN ▸ i.2)).2) i)) =
      ins p (T.toLabel 4 b, f) fun i : Fin N => (A ++ B)[(i : ℕ)]'(hN ▸ i.2) := by
    funext i
    obtain h | ⟨j, h⟩ := Fin.eq_self_or_eq_succAbove p i
    · rw [h]
      refine Prod.ext ?_ ?_
      · exact (congrArg (fun a : T.Tag => T.toLabel a.1 a.2) (ins_same _ _ _)).trans
          (by rw [ins_same])
      · simp only [ins_same]
    · rw [h]
      refine Prod.ext ?_ ?_
      · exact (congrArg (fun a : T.Tag => T.toLabel a.1 a.2) (ins_succ _ _ _ _)).trans
          (by rw [ins_succ]; exact hτ _)
      · simp only [ins_succ]
  rw [h1, ofFn_ins A B _ hN p hp, vector_eq]
  unfold wd
  rw [List.foldr_append]
  rfl

lemma cs_int {order : ℕ → ℕ} (hp : Props T order) (hG : Growth T) {N : ℕ}
    (v : Fin N → T.Tag) {h : Fin N → ℝ} (hh : StrictMono h) {Ψ : Points N → ℂ}
    (hΨ : Continuous Ψ) (hΨ' : HasCompactSupport Ψ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    Integrable fun x => Ψ x * lin T v h (t * Complex.I) x := by
  obtain ⟨R, hR, hs⟩ := hΨ'.isCompact.isBounded.subset_ball_lt 0 (0 : Points N)
  obtain ⟨A, K, hA, hAK⟩ := growth_lin T hG v hh hR.le
  refine Integrable.mono' ((hΨ.integrable_of_hasCompactSupport hΨ').norm.mul_const (A * t⁻¹ ^ K))
    (hΨ.aestronglyMeasurable.mul (lin_meas T hp v hh ht.1)) (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  by_cases hx : x ∈ tsupport Ψ
  · exact mul_le_mul_of_nonneg_left (hAK t ht x (mem_ball_zero_iff.1 (hs hx)).le) (norm_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport hx]
    simp

/-- The translation of the letters of `w`. -/
def shiftW (w : List (T.labels.carrier × YangMills.TestFunction)) (r : ℝ) :
    List (T.labels.carrier × YangMills.TestFunction) :=
  w.map fun a => (a.1, SchwartzMap.compSubConstCLM ℂ (EuclideanSpace.single (0 : Axis) r) a.2)

/-- The window limit for words, with the derivative of the shifted word. -/
theorem word_limit {order : ℕ → ℕ} (hp : Props T order) {s : Axis → Axis → T.Field 4}
    (hw : EuclidWard T s) (hdec : EuclidDecay T s) (hG : Growth T) (hS : StressDecay T s)
    (u w : List (T.labels.carrier × YangMills.TestFunction)) (hne : w ≠ [])
    (hK : ∀ a ∈ u ++ w, HasCompactSupport (a.2 : Spacetime → ℂ))
    {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hr0 : HasCompactSupport r) (hr1 : ∫ t, r t = 1)
    (f : ℕ → YangMills.TestFunction)
    (hf : ∀ k x, f k x = ((r (time x) * bw k (spatial x) : ℝ) : ℂ)) :
    ∃ d : ℂ, Tendsto (fun k =>
        inner ℂ T.theory.fields.vacuum.1 (wd T.theory.fields (u ++ w)
          (T.theory.fields.field (T.toLabel 4 (s 3 0)) (f k) T.theory.fields.vacuum)).1 -
        inner ℂ T.theory.fields.vacuum.1 (wd T.theory.fields u
          (T.theory.fields.field (T.toLabel 4 (s 3 0)) (f k)
            (wd T.theory.fields w T.theory.fields.vacuum))).1) atTop (𝓝 d) ∧
      HasDerivAt (fun ρ : ℝ => inner ℂ T.theory.fields.vacuum.1
        (wd T.theory.fields (u ++ shiftW T w ρ) T.theory.fields.vacuum).1) d 0 := by
  classical
  let F := T.theory.fields
  obtain ⟨τ, hτ⟩ := hp.reconstruction.covers.hasRightInverse
  have hτ : ∀ a, T.toLabel (τ a).1 (τ a).2 = a := hτ
  have hwl : 0 < w.length := List.length_pos_iff.2 hne
  obtain ⟨n, hn⟩ : ∃ n, n + 1 = (u ++ w).length := ⟨(u ++ w).length - 1, by
    rw [List.length_append]; omega⟩
  have hn2 : n + 1 = u.length + w.length := by rw [hn, List.length_append]
  let v : Fin (n + 1) → T.Tag := fun i => τ ((u ++ w)[(i : ℕ)]'(hn ▸ i.2)).1
  let t : Fin (n + 1) → YangMills.TestFunction := fun i => ((u ++ w)[(i : ℕ)]'(hn ▸ i.2)).2
  have ht : ∀ i, HasCompactSupport (t i : Spacetime → ℂ) := fun i =>
    hK _ (List.getElem_mem (hn ▸ i.2))
  let χ : Points (n + 1) → ℂ := Hierarchy.tensorTest t
  have hχ : ContDiff ℝ ∞ χ := tensor_smooth t
  have hχ' : HasCompactSupport χ := tensor_compact ht
  let a : Fin (n + 1) → ℝ := fun i => (i : ℕ)
  have ha : StrictMono a := fun i j hij => Nat.cast_lt.2 hij
  let p : Fin (n + 2) := Fin.last (n + 1)
  let q : Fin (n + 2) := ⟨u.length, by omega⟩
  let γ : ℝ := (n : ℝ) + 1
  let γ' : ℝ := (u.length : ℝ) - 1 / 2
  have hlt : ∀ i : Fin (n + 1), a i < γ := fun i => by
    have : ((i : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_lt.2 i.2
    simpa [a, γ] using this
  have hγ : γ' < γ := by
    have : ((u.length : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.2 (by omega)
    push_cast at this
    simp only [γ, γ']
    linarith
  have hsp : StrictMono (ins p γ a) := ins_mono ha (fun i _ => hlt i) fun i h => by
    have := i.2
    simp only [p, Fin.val_last] at h
    omega
  have hq1 : ∀ i : Fin (n + 1), (i : ℕ) < u.length → a i < γ' := fun i h => by
    have : (((i : ℕ) + 1 : ℕ) : ℝ) ≤ (u.length : ℝ) := Nat.cast_le.2 h
    push_cast at this
    simp only [a, γ']
    linarith
  have hq2 : ∀ i : Fin (n + 1), u.length ≤ (i : ℕ) → γ' < a i := fun i h => by
    have : (u.length : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_le.2 h
    simp only [a, γ']
    linarith
  have hsq : StrictMono (ins q γ' a) := ins_mono ha hq1 hq2
  let I : Finset (Fin (n + 1)) := Finset.univ.filter fun i => γ' < a i ∧ a i < γ
  have hI : ∀ i, i ∈ I ↔ u.length ≤ (i : ℕ) := fun i => by
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨_, h, _⟩
      by_contra h'
      exact absurd (hq1 i (not_le.1 h')) (not_lt.2 h.le)
    · exact fun h => ⟨Finset.mem_univ _, hq2 i h, hlt i⟩
  -- the derivative term
  let e : Fin (n + 1) → Points (n + 1) := fun i => PiLp.single 2 i (EuclideanSpace.single 0 1)
  let E : Fin (n + 1) → ℂ := fun i => F.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2)
    (Function.update t i (LineDeriv.lineDerivOp (EuclideanSpace.single 0 1 : Spacetime) (t i)))
  have hE : ∀ i, Tendsto (fun r : ℝ => ∫ x, fderiv ℝ χ x (e i) * lin T v a (r * Complex.I) x)
      (𝓝[>] 0) (𝓝 (E i)) := by
    intro i
    refine (bdry T hp v ha _).congr fun r => ?_
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← tensor_deriv, Function.update_eq_self]
  let d : ℂ := -∑ i ∈ I, E i
  have hd : Tendsto (fun r : ℝ => -∑ i ∈ I, ∫ x, fderiv ℝ χ x (e i) * lin T v a (r * Complex.I) x)
      (𝓝[>] 0) (𝓝 d) := (tendsto_finsetSum _ fun i _ => hE i).neg
  refine ⟨d, ?_, ?_⟩
  · -- the window terms
    have hcut : ∀ (p : Fin (n + 2)) k X, Hierarchy.tensorTest (ins p (f k) t) X =
        cut p (bw k) X * base p χ r X := by
      intro p k X
      rw [tensor_ins, hf]
      simp only [cut, base, χ]
      push_cast
      ring
    have hbd : ∀ (p : Fin (n + 2)) (γ : ℝ), StrictMono (ins p γ a) → ∀ k,
        Tendsto (fun r' : ℝ => ∫ X, cut p (bw k) X * base p χ r X *
          lin T (ins p ⟨4, s 3 0⟩ v) (ins p γ a) (r' * Complex.I) X) (𝓝[>] 0)
          (𝓝 (F.vacuumExpectation (fun i => T.toLabel (ins p ⟨4, s 3 0⟩ v i).1
            (ins p ⟨4, s 3 0⟩ v i).2) (ins p (f k) t))) := by
      intro p γ h k
      refine (bdry T hp (ins p ⟨4, s 3 0⟩ v) h (ins p (f k) t)).congr fun r' => ?_
      simp only [hcut]
    have key := window_limit T hp hw hdec (growth_dom T hG) v ha hγ hsp hsq (decay_slot T hS v p)
      (decay_slot T hS v q) (decay_tube T hS v p hsp) (decay_tube T hS v q hsq) hr hr0 hr1 hχ hχ'
      (hbd p γ hsp) (hbd q γ' hsq) hd
    refine key.congr fun k => ?_
    congr 1
    · exact vev_ins T τ hτ (u ++ w) (u ++ w) [] (List.append_nil _).symm hn p
        (by simp only [p, Fin.val_last]; exact hn) (s 3 0) (f k)
    · exact vev_ins T τ hτ (u ++ w) u w rfl hn q rfl (s 3 0) (f k)
  · -- the shifted word
    let U : Points (n + 1) := ∑ i ∈ I, e i
    have hU : ∀ i, U i = if u.length ≤ (i : ℕ) then EuclideanSpace.single 0 1 else 0 := by
      intro i
      have h1 : U i = ∑ j ∈ I, (e j : Points (n + 1)) i := by
        simp only [U, WithLp.ofLp_sum, Finset.sum_apply]
      rw [h1]
      have h2 : ∀ j, (e j : Points (n + 1)) i = if i = j then EuclideanSpace.single 0 1 else 0 := by
        intro j
        by_cases h : i = j
        · subst h; simp [e]
        · simp [e, h]
      simp only [h2, Finset.sum_ite_eq, hI]
    let ts : ℝ → Fin (n + 1) → YangMills.TestFunction := fun ρ i => if u.length ≤ (i : ℕ) then
      SchwartzMap.compSubConstCLM ℂ (EuclideanSpace.single (0 : Axis) ρ) (t i) else t i
    have hts : ∀ ρ x, Hierarchy.tensorTest (ts ρ) x = χ (x - ρ • U) := by
      intro ρ x
      refine Finset.prod_congr rfl fun i _ => ?_
      have h1 : (x - ρ • U) i = x i - ρ • U i := rfl
      rw [h1, hU]
      by_cases h : u.length ≤ (i : ℕ)
      · simp only [ts, h, if_true]
        change t i (x i - EuclideanSpace.single (0 : Axis) ρ) = _
        congr 2
        ext j
        simp [Pi.single_apply]
      · simp only [ts, h, if_false, smul_zero, sub_zero]
    have hword : ∀ ρ, F.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) (ts ρ) =
        inner ℂ F.vacuum.1 (wd F (u ++ shiftW T w ρ) F.vacuum).1 := by
      intro ρ
      unfold FieldSystem.vacuumExpectation
      rw [← vector_eq]
      congr 3
      refine List.ext_getElem (by simp [shiftW, hn2]) fun i h1 h2 => ?_
      rw [List.getElem_ofFn]
      simp only [v, ts, t, hτ]
      by_cases h : u.length ≤ i
      · simp only [h, if_true]
        rw [List.getElem_append_right h]
        simp only [shiftW, List.getElem_map, List.getElem_append_right h]
      · simp only [h, if_false]
        rw [List.getElem_append_left (not_le.1 h), List.getElem_append_left (not_le.1 h)]
    refine shift_limit T hp hG v ha hχ hχ' U (fun ρ => ?_) (hd.congr' ?_)
    · rw [← hword]
      refine (bdry T hp v ha (ts ρ)).congr fun r' => ?_
      simp only [hts]
    · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with r' hr'
      congr 1
      rw [← integral_finsetSum]
      · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [U, map_sum, Finset.sum_mul]
      · intro i _
        exact cs_int T hp hG v ha ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const)
          (hχ'.fderiv_apply (𝕜 := ℝ) (e i)) hr'

/-- **The Ward identity in a limit of windows.** -/
theorem ward_limit {order : ℕ → ℕ} (hp : Props T order) {s : Axis → Axis → T.Field 4}
    (hw : EuclidWard T s) (hdec : EuclidDecay T s) (hG : Growth T) (hS : StressDecay T s)
    (u w : List (T.labels.carrier × YangMills.TestFunction))
    (hK : ∀ a ∈ u ++ w, HasCompactSupport (a.2 : Spacetime → ℂ)) :
    ∃ (h : ℕ → YangMills.TestFunction) (g : ℝ → ℝ) (χ : ℕ → Space → ℝ) (d : ℂ),
      (∀ n, (∀ x, h n x = ((g (time x) * χ n (spatial x) : ℝ) : ℂ)) ∧
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n) ∧
      ∫ s, g s = 1 ∧
      (∀ s ∈ tsupport g, ∀ a ∈ w, ∀ z ∈ tsupport (a.2 : Spacetime → ℂ), ∀ y,
        ‖y - spatial z‖ < |s - time z| + 1 → χ n y = 1)) ∧
      Tendsto (fun n => inner ℂ T.theory.fields.vacuum.1 (wd T.theory.fields u
          (T.theory.fields.field (T.toLabel 4 (-s 3 0)) (h n)
            (wd T.theory.fields w T.theory.fields.vacuum))).1 -
        inner ℂ T.theory.fields.vacuum.1 (wd T.theory.fields u (wd T.theory.fields w
          (T.theory.fields.field (T.toLabel 4 (-s 3 0)) (h n) T.theory.fields.vacuum))).1)
        atTop (𝓝 d) ∧
      HasDerivAt (fun r : ℝ => inner ℂ T.theory.fields.vacuum.1 (wd T.theory.fields u
        (wd T.theory.fields (shiftW T w r) T.theory.fields.vacuum)).1) d 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let r : ℝ → ℝ := b.normed volume
  have hr : ContDiff ℝ ∞ r := b.contDiff_normed
  have hr0 : HasCompactSupport r := b.hasCompactSupport_normed
  have hr1 : ∫ t, r t = 1 := b.integral_normed
  choose f hf using window_test hr hr0
  obtain ⟨R, hR⟩ := supp_bound w fun a ha => hK a (List.mem_append_right _ ha)
  obtain ⟨R', _, hR'⟩ := hr0.isCompact.isBounded.subset_ball_lt 0 (0 : ℝ)
  let m : ℕ := ⌈2 * R + R'⌉₊
  have hm : 2 * R + R' ≤ m := Nat.le_ceil _
  have hwin : ∀ n, (∀ x, f (n + m) x = ((r (time x) * bw (n + m) (spatial x) : ℝ) : ℂ)) ∧
      ContDiff ℝ ∞ r ∧ HasCompactSupport r ∧ ContDiff ℝ ∞ (bw (n + m)) ∧
      HasCompactSupport (bw (n + m)) ∧ ∫ s, r s = 1 ∧
      (∀ s ∈ tsupport r, ∀ a ∈ w, ∀ z ∈ tsupport (a.2 : Spacetime → ℂ), ∀ y,
        ‖y - spatial z‖ < |s - time z| + 1 → bw (n + m) y = 1) := by
    refine fun n => ⟨hf _, hr, hr0, bw_smooth _, bw_compact _, hr1, fun s hs a ha z hz y hy => ?_⟩
    refine bw_one ?_
    have h1 : |s| ≤ R' := (mem_ball_zero_iff.1 (hR' hs)).le
    have h2 := hR a ha z hz
    have h3 : |time z| ≤ ‖z‖ := by
      refine abs_le_of_sq_le_sq ?_ (norm_nonneg z)
      rw [norm_sq_split]
      nlinarith [sq_nonneg ‖spatial z‖]
    have h4 := spatial_le z
    have h5 := norm_add_le (y - spatial z) (spatial z)
    rw [sub_add_cancel] at h5
    have h6 := abs_sub s (time z)
    have h7 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast
    linarith
  by_cases hne : w = []
  · subst hne
    refine ⟨fun n => f (n + m), r, fun n => bw (n + m), 0, hwin, ?_, ?_⟩
    · refine tendsto_const_nhds.congr fun n => ?_
      exact (sub_self _).symm
    · simp only [shiftW, List.map_nil]
      exact hasDerivAt_const _ _
  · obtain ⟨d, h1, h2⟩ := word_limit T hp hw hdec hG hS u w hne hK hr hr0 hr1 f hf
    have happ : ∀ (w' : List (T.labels.carrier × YangMills.TestFunction)) ψ,
        wd T.theory.fields (u ++ w') ψ = wd T.theory.fields u (wd T.theory.fields w' ψ) :=
      fun w' ψ => List.foldr_append
    simp only [happ] at h1 h2
    refine ⟨fun n => f (n + m), r, fun n => bw (n + m), d, hwin, ?_, h2⟩
    refine (h1.comp (tendsto_add_atTop_nat m)).congr fun n => ?_
    have hneg : -s 3 0 = (-1 : ℂ) • s 3 0 := by simp
    rw [hneg]
    simp only [Function.comp_apply, map_smul, LinearMap.smul_apply, wd_smul, Submodule.coe_smul,
      inner_smul_right]
    ring

end assembly

end OMA.YMLimitIdentity

end

open OMA.YMLimitIdentity in
theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1.H4 := by
  intro g C T hp hG s he hd F P W I l u w hK
  exact ward_limit (order := id) T ⟨hp⟩ (fun n f x hx => (he n f x hx).1)
    (fun {n} f x hx => (he n f x hx).2) hG hd u w hK
