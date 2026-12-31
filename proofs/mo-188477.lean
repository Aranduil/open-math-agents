import OMAStatements.S_mo_188477
open OMA.S_mo_188477

open Set Finset MeasureTheory

section
variable {d n : ℕ} (p : Fin n → Space d) (f : Space d → ℝ)

lemma ip_bary (w : Fin n → ℝ) :
    barycenter p w = ∑ i, w i • p i := by
  simp [barycenter]

lemma ip_compact (x : Space d) :
    IsCompact ((λ w : Fin n → ℝ => ∑ i, w i * f (p i)) ''
      (stdSimplex ℝ (Fin n) ∩ barycenter p ⁻¹' {x})) := by
  refine ((isCompact_stdSimplex ℝ (Fin n)).inter_right
    (isClosed_singleton.preimage (barycenter p).continuous_of_finiteDimensional)).image ?_
  fun_prop

lemma ip_min {x : Space d}
    (hx : x ∈ sampleHull p) :
    ∃ w ∈ stdSimplex ℝ (Fin n), barycenter p w = x ∧
      ∑ i, w i * f (p i) = interpolant p f x := by
  obtain ⟨v,hv,rfl⟩ := hx
  obtain ⟨w,⟨hw,e⟩,h⟩ := (ip_compact p f (barycenter p v)).sInf_mem ⟨_, v, ⟨hv, rfl⟩, rfl⟩
  exact ⟨w,hw,e,h⟩

lemma ip_le {x : Space d}
    {w : Fin n → ℝ} (hw : w ∈ stdSimplex ℝ (Fin n)) (hwx : barycenter p w = x) :
    interpolant p f x ≤ ∑ i, w i * f (p i) :=
  csInf_le (ip_compact p f x).bddBelow ⟨w, ⟨hw, hwx⟩, rfl⟩

lemma ip_diff (g : Space d → ℝ) (B : ℝ)
    (hB : ∀ i, |f (p i) - g (p i)| ≤ B) {x : Space d}
    (hx : x ∈ sampleHull p) :
    interpolant p f x ≤ interpolant p g x + B := by
  obtain ⟨w,hw,he,eq⟩ := ip_min p g hx
  refine (ip_le p f hw he).trans ?_
  rw [← eq, ← one_mul B, ← hw.2, sum_mul, ← sum_add_distrib]
  refine sum_le_sum λ i _ ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 (hB i)).2]) (hw.1 i)

lemma ip_convex :
    ConvexOn ℝ (sampleHull p) (interpolant p f) := by
  refine ⟨(convex_stdSimplex ℝ (Fin n)).linear_image _, ?_⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨w,hw,hwx,ew⟩ := ip_min p f hx
  obtain ⟨v,hv,hvy,ev⟩ := ip_min p f hy
  have hz := convex_stdSimplex ℝ (Fin n) hw hv ha hb hab
  have hzx : barycenter p (a • w + b • v) = a • x + b • y := by
    rw [map_add, map_smul, map_smul, hwx, hvy]
  refine (ip_le p f hz hzx).trans_eq ?_
  rw [← ew, ← ev]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl λ _ _ ↦ by ring

end

theorem OMA.solution : type_of% @OMA.S_mo_188477.main := by
  intro d n p f g c₁ c₂ B hdn hinj hp hf hg hK hB0 hB
  set S := sampleHull p
  have hconv : Convex ℝ S := (convex_stdSimplex ℝ (Fin n)).linear_image _
  have hsub : S ⊆ Set.Icc 0 1 := by
    rintro _ ⟨w, hw, rfl⟩
    rw [ip_bary]
    exact (convex_Icc 0 1).sum_mem (λ i _ ↦ hw.1 i) hw.2 (λ i _ ↦ hp i)
  have hmeasS : MeasurableSet S :=
    ((isCompact_stdSimplex ℝ (Fin n)).image (barycenter p).continuous_of_finiteDimensional).isClosed.measurableSet
  have hfin : volume S < ⊤ := (measure_mono hsub).trans_lt measure_Icc_lt_top
  set F : Space d → ℝ := λ x ↦
    (interpolant p f x - interpolant p g x) ^ 2 with hF
  have hFb : ∀ x ∈ S, ‖F x‖ ≤ B ^ 2 := by
    intro x hx
    have h1 := ip_diff p f g B hB hx
    have h2 := ip_diff p g f B (λ i ↦ by rw [abs_sub_comm]; exact hB i) hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [hF]
    nlinarith
  have hcont : ContinuousOn F (interior S) :=
    (((ip_convex p f).continuousOn_interior).sub ((ip_convex p g).continuousOn_interior)).pow 2
  have hfront : volume (frontier S) = 0 := hconv.addHaar_frontier volume
  have hmeas : AEStronglyMeasurable F (volume.restrict S) := by
    have h1 := hcont.aestronglyMeasurable (μ := volume) isOpen_interior.measurableSet
    rwa [Measure.restrict_congr_set (interior_ae_eq_of_null_frontier hfront)] at h1
  have hint : IntegrableOn F S := IntegrableOn.of_bound hfin hmeas (B ^ 2)
    ((ae_restrict_iff' hmeasS).2 (Filter.Eventually.of_forall hFb))
  refine ⟨hint, ?_⟩
  have hmem : ∀ i, p i ∈ S := by
    intro i
    refine ⟨Pi.single i 1, single_mem_stdSimplex ℝ i, ?_⟩
    rw [ip_bary]
    simp [Pi.single_apply]
  have hcount : sampleCount p S = n := by
    classical
    simp [sampleCount, hmem]
  have hvol : volume.real S ≤ c₂ := by
    have := (hK S hconv hsub (by rw [hcount]; exact hdn)).2
    rw [hcount] at this
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rwa [mul_div_cancel_left₀ _ hn] at this
  have h1 := norm_setIntegral_le_of_norm_le_const hfin hFb
  rw [Real.norm_eq_abs] at h1
  rw [mul_comm c₂]
  exact (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left hvol (sq_nonneg _)))
