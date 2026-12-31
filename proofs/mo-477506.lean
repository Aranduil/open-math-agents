import OMAStatements.S_mo_477506
-- Source: https://mathoverflow.net/questions/477506
-- Giorgio Metafune's comments explain the common direction and radial cancellation.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1bbedee57bfc20c8f0083c78ed34a1b229bd0b76/proofs/mo-477506.lean

open MeasureTheory Set Metric OMA.S_mo_477506
open scoped ENNReal

noncomputable section

namespace PolarEstimate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure]

lemma polar_integral (x : E) (f : E → ℝ≥0∞) :
    (∫⁻ y, f y) = ∫⁻ p : UnitSphere E × Positive, f (x + (p.2 : ℝ) • (p.1 : E))
      ∂((volume : Measure E).toSphere.prod
        (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
  let μ : Measure E := volume
  let H := homeomorphUnitSphereProd E
  let g : UnitSphere E × Positive → ℝ≥0∞ := fun p => f (x + (p.2 : ℝ) • (p.1 : E))
  let S : Set E := {0}ᶜ
  have hs : MeasurableSet S := (measurableSet_singleton _).compl
  have he (y : S) : g (H y) = f (x + (y : E)) := by
    have hh := congrArg Subtype.val (H.symm_apply_apply y)
    change (↑(H y).2 : ℝ) • (↑(H y).1 : E) = (y : E) at hh
    simp only [g, hh]
  calc
    (∫⁻ y, f y) = ∫⁻ y, f (x + y) := (lintegral_add_left_eq_self f x).symm
    _ = ∫⁻ y : S, f (x + (y : E)) ∂(μ.comap Subtype.val) := by
      simpa only [S, restrict_compl_singleton] using
        (lintegral_subtype_comap (μ := μ) hs (fun y : E => f (x + y))).symm
    _ = ∫⁻ y : S, g (H y) ∂(μ.comap Subtype.val) := by
      simp only [he]
    _ = _ := μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
      H.measurableEmbedding g

/-- Translate and polarize once, then use Tonelli for either of the two integrands. -/
lemma polar_indicator (x : E) {B : Set E} (hB : MeasurableSet B)
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y in B, f y) = ∫⁻ ω : UnitSphere E, ∫⁻ r : Positive,
      B.indicator f (x + (r : ℝ) • (ω : E))
      ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1) ∂(volume : Measure E).toSphere := by
  have hY : Continuous (fun p : UnitSphere E × Positive => x + (p.2 : ℝ) • (p.1 : E)) := by
    fun_prop
  rw [← lintegral_indicator hB, polar_integral x]
  exact lintegral_prod _ ((hf.indicator hB).comp hY.measurable).aemeasurable

lemma polar_norm (ω : UnitSphere E) (r : Positive) :
    ‖(r : ℝ) • (ω : E)‖ = r := by
  have hω : ‖(ω : E)‖ = 1 := mem_sphere_zero_iff_norm.mp ω.property
  rw [norm_smul, Real.norm_of_nonneg r.property.le, hω, mul_one]

lemma segment_on_ray (x : E) (ω : UnitSphere E) (r : Positive) (V : E → ℝ≥0∞) :
    alongSegment x (x + (r : ℝ) • (ω : E)) V = alongRay x ω r V := by
  simp only [alongSegment, alongRay, direction, add_sub_cancel_left, polar_norm,
    smul_smul, inv_mul_cancel₀ (show (r : ℝ) ≠ 0 from ne_of_gt r.property), one_smul]

lemma potential_eq_angular (x : E) {B : Set E} (hB : MeasurableSet B)
    {V : E → ℝ≥0∞} (hV : Measurable V) :
    potential x B V = angularRays x B V := by
  let n := Module.finrank ℝ E - 1
  let f : E → ℝ≥0∞ := fun y => V y / ENNReal.ofReal (‖y - x‖ ^ n)
  have hf : Measurable f := hV.div (by fun_prop)
  unfold potential angularRays
  change (∫⁻ y in B, f y) = _
  rw [polar_indicator x hB hf]
  apply lintegral_congr
  intro ω
  have hD : Measurable (fun r : Positive => ENNReal.ofReal ((r : ℝ) ^ n)) := by fun_prop
  have hF : Measurable (fun r : Positive => B.indicator f (x + (r : ℝ) • (ω : E))) :=
    (hf.indicator hB).comp (by fun_prop)
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ hD hF]
  apply lintegral_congr
  intro r
  by_cases h : x + (r : ℝ) • (ω : E) ∈ B
  · have hp : 0 < (r : ℝ) ^ n := pow_pos r.property _
    have h₀ := (ENNReal.ofReal_pos.mpr hp).ne'
    simp only [Pi.mul_apply, Set.indicator_of_mem h, f, add_sub_cancel_left, polar_norm]
    rw [mul_comm, ENNReal.div_mul_cancel h₀ ENNReal.ofReal_ne_top]
  · simp [Set.indicator_of_notMem h]

lemma alongSegment_measurable (x : E) {V : E → ℝ≥0∞} (hV : Measurable V) :
    Measurable (fun y => alongSegment x y V) := by
  have hd : Measurable (direction x : E → E) := by
    unfold direction
    fun_prop
  let T : Set (E × ℝ) := {p | 0 < p.2 ∧ p.2 < ‖p.1 - x‖}
  have hT : MeasurableSet T :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (by fun_prop))
  let f : E × ℝ → ℝ≥0∞ := fun p => V (x + p.2 • direction x p.1)
  have hf : Measurable f := hV.comp (by fun_prop)
  have h := (hf.indicator hT).lintegral_prod_right' (ν := (volume : Measure ℝ))
  have he (y : E) :
      (∫⁻ r : ℝ, T.indicator f (y, r)) = alongSegment x y V := by
    rw [alongSegment, ← lintegral_indicator measurableSet_Ioo]
    apply lintegral_congr
    intro r
    simp [T, f, alongSegment, Set.indicator]
  simpa only [he] using h

lemma segments_eq_polar (x : E) {B : Set E} (hB : MeasurableSet B)
    {V : E → ℝ≥0∞} (hV : Measurable V) :
    (∫⁻ y in B, alongSegment x y V) = polarSegments x B V := by
  rw [polar_indicator x hB (alongSegment_measurable x hV)]
  unfold polarSegments
  apply lintegral_congr
  intro ω
  apply lintegral_congr
  intro R
  change B.indicator (fun y => alongSegment x y V) (x + (R : ℝ) • (ω : E)) = _
  by_cases h : x + (R : ℝ) • (ω : E) ∈ B <;> simp [h, segment_on_ray]

lemma alongRay_le (c x : E) {ρ : ℝ} (hx : x ∈ Metric.ball c ρ)
    (ω : UnitSphere E) (R : Positive) (hy : x + (R : ℝ) • (ω : E) ∈ Metric.ball c ρ)
    (V : E → ℝ≥0∞) :
    alongRay x ω R V ≤
      ∫⁻ r : Positive, (Metric.ball c ρ).indicator V (x + (r : ℝ) • (ω : E))
        ∂(volume.comap Subtype.val) := by
  let B := Metric.ball c ρ
  let f : ℝ → ℝ≥0∞ := fun r => B.indicator V (x + r • (ω : E))
  have hseg (r : ℝ) (hr : r ∈ Set.Ioo 0 (R : ℝ)) : x + r • (ω : E) ∈ B := by
    have ha : r / (R : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hr.1.le R.property.le, (div_le_one R.property).mpr hr.2.le⟩
    simpa only [smul_smul, div_mul_cancel₀ _ (show (R : ℝ) ≠ 0 from ne_of_gt R.property)] using
      (convex_ball c ρ).add_smul_mem hx hy ha
  calc
    alongRay x ω R V = ∫⁻ r in Set.Ioo 0 (R : ℝ), f r := by
      unfold alongRay
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact (Set.indicator_of_mem (hseg r hr) V).symm
    _ ≤ ∫⁻ r in Set.Ioi (0 : ℝ), f r := lintegral_mono_set Set.Ioo_subset_Ioi_self
    _ = _ := (lintegral_subtype_comap measurableSet_Ioi f).symm

lemma radius_lt_two (c x : E) {ρ : ℝ} (hx : x ∈ Metric.ball c ρ)
    (ω : UnitSphere E) (R : Positive) (hy : x + (R : ℝ) • (ω : E) ∈ Metric.ball c ρ) :
    (R : ℝ) < 2 * ρ := by
  have h := (dist_triangle_right _ x c).trans_lt
    (add_lt_add (Metric.mem_ball.mp hy) (Metric.mem_ball.mp hx))
  rwa [dist_eq_norm, add_sub_cancel_left, polar_norm, ← two_mul] at h

lemma segment_bound (c x : E) {ρ : ℝ} (hρ : 0 < ρ) (hx : x ∈ Metric.ball c ρ)
    {V : E → ℝ≥0∞} (hV : Measurable V) :
    (∫⁻ y in Metric.ball c ρ, alongSegment x y V) ≤
      ENNReal.ofReal ((2 * ρ) ^ Module.finrank ℝ E / Module.finrank ℝ E) *
        potential x (Metric.ball c ρ) V := by
  let B := Metric.ball c ρ
  let n := Module.finrank ℝ E - 1
  let u : Positive := ⟨2 * ρ, by change 0 < 2 * ρ; positivity⟩
  let J : UnitSphere E → ℝ≥0∞ := fun ω =>
    ∫⁻ r : Positive, B.indicator V (x + (r : ℝ) • (ω : E)) ∂(volume.comap Subtype.val)
  rw [segments_eq_polar x measurableSet_ball hV, potential_eq_angular x measurableSet_ball hV]
  unfold polarSegments angularRays
  have hm (ω : UnitSphere E) : ∀ R : Positive,
      B.indicator (fun _ : E => alongRay x ω R V) (x + (R : ℝ) • (ω : E)) ≤
        (Set.Iio u).indicator (fun _ => J ω) R := by
    intro R
    by_cases hy : x + (R : ℝ) • (ω : E) ∈ B
    · have hR : R ∈ Set.Iio u := radius_lt_two c x hx ω R hy
      simp only [Set.indicator_of_mem hy, Set.indicator_of_mem hR]
      exact alongRay_le c x hx ω R hy V
    · simp [Set.indicator_of_notMem hy]
  have hmass : Measure.volumeIoiPow n (Set.Iio u) =
      ENNReal.ofReal ((2 * ρ) ^ Module.finrank ℝ E / Module.finrank ℝ E) := by
    have hd : n + 1 = Module.finrank ℝ E := Nat.sub_add_cancel Module.finrank_pos
    have hs : (n : ℝ) + 1 = (Module.finrank ℝ E : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun k : ℕ => (k : ℝ)) hd
    rw [Measure.volumeIoiPow_apply_Iio, hd, hs]
  calc
    _ ≤ ∫⁻ ω : UnitSphere E, ∫⁻ R : Positive, (Set.Iio u).indicator (fun _ => J ω) R
        ∂Measure.volumeIoiPow n ∂(volume : Measure E).toSphere := by
      apply lintegral_mono
      intro ω
      exact lintegral_mono (hm ω)
    _ = _ := by
      simp_rw [lintegral_indicator_const measurableSet_Iio, hmass]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      exact mul_comm _ _

end PolarEstimate

theorem OMA.solution : type_of% @OMA.S_mo_477506.main := by
  intro E _ _ _ _ _ _ _ x V hV
  refine ⟨fun B hB => PolarEstimate.segments_eq_polar x hB hV,
    fun B hB => (PolarEstimate.potential_eq_angular x hB hV).symm, ?_⟩
  intro c ρ hρ hx A hA
  exact (lintegral_mono_set hA).trans (PolarEstimate.segment_bound c x hρ hx hV)
