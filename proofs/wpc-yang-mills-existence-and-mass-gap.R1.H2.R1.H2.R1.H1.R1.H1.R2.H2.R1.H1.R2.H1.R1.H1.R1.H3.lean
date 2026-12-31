import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1

-- Step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1.H3: hypothesis H3 of reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1
-- Credit: @vince-gonzalez

/-!
# Conservation of the current built from the Euclidean stress tensor

The Euclidean identity holds with the insertion at any slot. It is smeared, continued to complex
times by the identity theorem on a strip, and taken to the boundary. The growth bound gives the
local integrable majorants which allow this (`growth_dom`).
-/

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff

noncomputable section

namespace OMA.YMConservation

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

/-- Conservation for the vacuum expectation values, one slot of an ordered product. -/
theorem vev_conserved {order : ℕ → ℕ} (hp : Props T order) {s : Axis → Axis → T.Field 4}
    (hw : EuclidWard T s) (hD : Dom T) {n : ℕ} (v : Fin (n + 2) → T.Tag) (p : Fin (n + 2))
    (t : Fin (n + 2) → YangMills.TestFunction) (q : YangMills.TestFunction)
    (ht : ∀ i, HasCompactSupport (Function.update t p q i : Spacetime → ℂ)) :
    ∑ a : Axis, (if a = 3 then Complex.I else 1) *
      T.theory.fields.vacuumExpectation
        (fun i => T.toLabel (Function.update v p ⟨4, s a 0⟩ i).1
          (Function.update v p ⟨4, s a 0⟩ i).2)
        (Function.update t p (LineDeriv.lineDerivOp (EuclideanSpace.single a 1 : Spacetime) q))
      = 0 := by
  let h : Fin (n + 2) → ℝ := fun i => (i : ℕ)
  have hh : StrictMono h := fun i j hij => Nat.cast_lt.2 hij
  have h1 := fun a : Axis => (hp.reconstruction.boundary (Function.update v p ⟨4, s a 0⟩) h hh
    (Function.update t p (LineDeriv.lineDerivOp (EuclideanSpace.single a 1 : Spacetime) q))).const_mul
      (if a = 3 then Complex.I else 1)
  have h2 := tendsto_finsetSum Finset.univ fun a _ => h1 a
  refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr : 0 < r := hr
  have h3 := complex_smeared T hp hw hD v p (h := fun i => r * h i)
    (fun i j hij => mul_lt_mul_of_pos_left (hh hij) hr)
    (tensor_smooth (Function.update t p q)) (tensor_compact ht)
  rw [← h3]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [tensor_deriv]
  rw [mul_comm]
  congr 1
  unfold fam seg Hierarchy.complexShift
  simp only [mul_one]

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

/-- Replacing the letter behind `u` in a word, as a function on positions. -/
lemma ofFn_word {A B X : Type*} (π : B → A) (τ : A → B) (hτ : ∀ a, π (τ a) = a)
    (u w : List (A × X)) (c0 : A × X) {N : ℕ} (hN : N = (u ++ c0 :: w).length)
    (p : Fin N) (hp : (p : ℕ) = u.length) (b : B) (x : X) :
    List.ofFn (fun i : Fin N =>
      (π (Function.update (fun i : Fin N => τ ((u ++ c0 :: w)[(i : ℕ)]'(hN ▸ i.2)).1) p b i),
        Function.update (fun i : Fin N => ((u ++ c0 :: w)[(i : ℕ)]'(hN ▸ i.2)).2) p x i)) =
      u ++ (π b, x) :: w := by
  refine List.ext_getElem (by simp [hN]; omega) fun i h1 h2 => ?_
  rw [List.getElem_ofFn]
  by_cases h : i = u.length
  · have h3 : (⟨i, by simpa using h1⟩ : Fin N) = p := Fin.ext (h.trans hp.symm)
    rw [h3]
    subst h
    simp
  · have h3 : (⟨i, by simpa using h1⟩ : Fin N) ≠ p := fun h4 =>
      h ((congrArg Fin.val h4).trans hp)
    rw [Function.update_of_ne h3, Function.update_of_ne h3, hτ]
    rcases lt_or_gt_of_ne h with h4 | h4
    · simp [List.getElem_append_left h4]
    · obtain ⟨k, rfl⟩ : ∃ k, i = u.length + (k + 1) := ⟨i - u.length - 1, by omega⟩
      simp [List.getElem_append_right]

/-- A compactly supported test function of integral one. -/
lemma exists_unit_test : ∃ f : YangMills.TestFunction, HasCompactSupport (f : Spacetime → ℂ) ∧
    ∫ x, f x = 1 := by
  let b : ContDiffBump (0 : Spacetime) := ⟨1, 2, one_pos, one_lt_two⟩
  have h1 : HasCompactSupport fun x => ((b.normed volume x : ℝ) : ℂ) :=
    (b.hasCompactSupport_normed).comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
  have h2 : ContDiff ℝ ∞ fun x => ((b.normed volume x : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff_normed
  refine ⟨h1.toSchwartzMap h2, h1, ?_⟩
  change ∫ x, ((b.normed volume x : ℝ) : ℂ) = 1
  rw [integral_complex_ofReal, b.integral_normed, Complex.ofReal_one]

section
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- The Minkowski current built from the Euclidean stress tensor. -/
def cur (s : Axis → Axis → T.Field 4) (a : Axis) : T.Field 4 :=
  if a = 3 then -s 3 0 else Complex.I • s a 0

lemma word_conserved_pos {order : ℕ → ℕ} (hp : Props T order)
    {s : Axis → Axis → T.Field 4} (hw : EuclidWard T s) (hD : Dom T)
    (u w : List (T.labels.carrier × YangMills.TestFunction)) (hne : 0 < (u ++ w).length)
    (hK : ∀ a ∈ u ++ w, HasCompactSupport (a.2 : Spacetime → ℂ))
    (q : YangMills.TestFunction) (hq : HasCompactSupport (q : Spacetime → ℂ)) :
    ∑ a : Axis, inner ℂ T.theory.fields.vacuum.1
      (wd T.theory.fields u (T.theory.fields.field (T.toLabel 4 (cur T s a))
        (LineDeriv.lineDerivOp (EuclideanSpace.single a 1 : Spacetime) q)
        (wd T.theory.fields w T.theory.fields.vacuum))).1 = 0 := by
  let F := T.theory.fields
  let π : T.Tag → T.labels.carrier := fun a => T.toLabel a.1 a.2
  obtain ⟨τ, hτ⟩ := hp.reconstruction.covers.hasRightInverse
  let c0 : T.labels.carrier × YangMills.TestFunction := (T.toLabel 4 (s 0 0), q)
  obtain ⟨n, hn⟩ : ∃ n, n + 2 = (u ++ c0 :: w).length := by
    refine ⟨(u ++ w).length - 1, ?_⟩
    simp only [List.length_append, List.length_cons] at hne ⊢
    omega
  let p : Fin (n + 2) := ⟨u.length, by rw [hn]; simp⟩
  let v : Fin (n + 2) → T.Tag := fun i => τ ((u ++ c0 :: w)[(i : ℕ)]'(hn ▸ i.2)).1
  let t : Fin (n + 2) → YangMills.TestFunction := fun i => ((u ++ c0 :: w)[(i : ℕ)]'(hn ▸ i.2)).2
  have ht : ∀ i, HasCompactSupport (Function.update t p q i : Spacetime → ℂ) := by
    intro i
    by_cases h : i = p
    · subst h
      simpa using hq
    · rw [Function.update_of_ne h]
      have h1 : (u ++ c0 :: w)[(i : ℕ)]'(hn ▸ i.2) ∈ u ++ c0 :: w := List.getElem_mem _
      rcases List.mem_append.1 h1 with h2 | h2
      · exact hK _ (List.mem_append_left _ h2)
      · rcases List.mem_cons.1 h2 with h3 | h3
        · change HasCompactSupport (((u ++ c0 :: w)[(i : ℕ)]'(hn ▸ i.2)).2 : Spacetime → ℂ)
          rw [h3]
          exact hq
        · exact hK _ (List.mem_append_right _ h3)
  have h1 := vev_conserved T hp hw hD v p t q ht
  rw [← mul_zero Complex.I, ← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h2 := ofFn_word π τ hτ u w c0 hn p rfl ⟨4, s a 0⟩
    (LineDeriv.lineDerivOp (EuclideanSpace.single a 1 : Spacetime) q)
  have h3 : F.vacuumExpectation (fun i => π (Function.update v p ⟨4, s a 0⟩ i))
      (Function.update t p (LineDeriv.lineDerivOp (EuclideanSpace.single a 1 : Spacetime) q)) =
      inner ℂ F.vacuum.1 (wd F u (F.field (T.toLabel 4 (s a 0))
        (LineDeriv.lineDerivOp (EuclideanSpace.single a 1 : Spacetime) q)
        (wd F w F.vacuum))).1 := by
    unfold FieldSystem.vacuumExpectation
    rw [h2, vector_eq]
    unfold wd
    rw [List.foldr_append]
    rfl
  refine Eq.trans ?_ (congrArg (fun c => Complex.I * ((if a = 3 then Complex.I else 1) * c)) h3.symm)
  by_cases ha : a = 3
  · subst ha
    have hc : cur T s 3 = (-1 : ℂ) • s 3 0 := by simp [cur]
    rw [hc]
    simp only [if_true, map_smul, LinearMap.smul_apply, wd_smul, Submodule.coe_smul,
      inner_smul_right]
    rw [← mul_assoc, Complex.I_mul_I]
  · simp only [cur, ha, if_false, one_mul, map_smul, LinearMap.smul_apply, wd_smul,
      Submodule.coe_smul, inner_smul_right]
    rfl

/-- The current is conserved inside every vacuum expectation value. -/
theorem word_conserved {order : ℕ → ℕ} (hp : Props T order)
    (hunit : ∃ e : T.Field 4, ∀ f : YangMills.TestFunction,
      T.theory.fields.field (T.toLabel 4 e) f = (∫ x : Spacetime, f x) • LinearMap.id)
    {s : Axis → Axis → T.Field 4} (hw : EuclidWard T s) (hD : Dom T)
    (u w : List (T.labels.carrier × YangMills.TestFunction))
    (hK : ∀ a ∈ u ++ w, HasCompactSupport (a.2 : Spacetime → ℂ))
    (q : YangMills.TestFunction) (hq : HasCompactSupport (q : Spacetime → ℂ)) :
    ∑ a : Axis, inner ℂ T.theory.fields.vacuum.1
      (wd T.theory.fields u (T.theory.fields.field (T.toLabel 4 (cur T s a))
        (LineDeriv.lineDerivOp (EuclideanSpace.single a 1 : Spacetime) q)
        (wd T.theory.fields w T.theory.fields.vacuum))).1 = 0 := by
  obtain ⟨e, he⟩ := hunit
  obtain ⟨f, hf, hf1⟩ := exists_unit_test
  have h1 := word_conserved_pos T hp hw hD u (w ++ [(T.toLabel 4 e, f)]) (by simp) (by
    intro a ha
    rw [← List.append_assoc] at ha
    rcases List.mem_append.1 ha with h | h
    · exact hK a h
    · rw [List.mem_singleton.1 h]
      exact hf) q hq
  have h2 : wd T.theory.fields (w ++ [(T.toLabel 4 e, f)]) T.theory.fields.vacuum =
      wd T.theory.fields w T.theory.fields.vacuum := by
    unfold wd
    rw [List.foldr_append]
    congr 1
    change T.theory.fields.field (T.toLabel 4 e) f T.theory.fields.vacuum = _
    rw [he, hf1, one_smul]
    rfl
  rwa [h2] at h1

end

lemma norm_sq_split (y : Spacetime) : ‖y‖ ^ 2 = ‖spatial y‖ ^ 2 + time y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [spatial, time, timeAxis]

section growth
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- Tempered growth of the continued correlations in the ordered tube. -/
def Growth : Prop :=
  ∀ (n : ℕ) (v : Fin n → T.Tag), ∃ (A : ℝ) (K : ℕ), ∀ (z : Fin n → ℂ), ∀ δ ∈ Ioc (0 : ℝ) 1,
    (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X : Fin n → Space,
      ‖T.continuation v z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K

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

end growth

end OMA.YMConservation

end

open OMA.YMConservation in
theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1.H3 := by
  intro g C T hp he hG s hs F W I K l u w hK q hq
  exact word_conserved (order := id) T ⟨hp⟩ he hs (growth_dom T hG) u w hK q hq
