import OMAReductions.R_mo_258103_R1_H2_R1

-- Credit: @sashaMSU
open Set Filter Topology OMA.S_mo_258103
open scoped Manifold ContDiff

theorem OMA.solution : OMA.R_mo_258103_R1_H2_R1.H2 := by
  intro m N _ _ _ _
  let Δ := Metric.ball (0 : ℂ) 1
  change ∀ (f : ℕ → ℂ → N) (h : ℂ → N),
    (∀ j, MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, E m) (f j) Δ) →
    (∀ K : Set ℂ, IsCompact K → K ⊆ Δ → TendstoUniformlyOn f h atTop K) →
    MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, E m) h Δ
  intro f h hf hlim x hx
  obtain ⟨K, ⟨hxK, hK⟩, hKΔ⟩ := (compact_basis_nhds x).mem_iff.mp
    (show Δ ∈ 𝓝 x from Metric.isOpen_ball.mem_nhds hx)
  have hl := hlim K hK hKΔ
  have hc : ContinuousAt h x :=
    (hl.continuousOn (Frequently.of_forall fun j =>
      (hf j).continuousOn.mono hKΔ)).continuousAt hxK
  -- Trap the images in a compact part of a single chart.
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (E m) N
  let e := extChartAt 𝓘(ℂ, E m) (h x)
  obtain ⟨L, ⟨hxL, hL⟩, hLe⟩ := (compact_basis_nhds (h x)).mem_iff.mp
    (show e.source ∈ 𝓝 (h x) from extChartAt_source_mem_nhds (h x))
  obtain ⟨r, hr, hrL⟩ := Metric.mem_nhds_iff.mp hxL
  obtain ⟨V, hV, ho, hxV⟩ := mem_nhds_iff.mp
    (inter_mem hxK (hc.preimage_mem_nhds (Metric.ball_mem_nhds (h x) (half_pos hr))))
  have hVK : V ⊆ K := fun y hy => (hV hy).1
  have hsmall (y) (hy : y ∈ V) : dist (h y) (h x) < r/2 :=
    Metric.mem_ball.mp (hV hy).2
  have hhL : MapsTo h V L := fun y hy =>
    hrL (Metric.mem_ball.mpr ((hsmall y hy).trans (half_lt_self hr)))
  have hevent : ∀ᶠ j in atTop, MapsTo (f j) V L := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hl (r/2) (half_pos hr)] with j hj
    intro y hy
    apply hrL
    rw [Metric.mem_ball]
    calc
      dist (f j y) (h x) ≤ dist (f j y) (h y) + dist (h y) (h x) := dist_triangle _ _ _
      _ < r/2 + r/2 := add_lt_add (by rw [dist_comm]; exact hj y (hVK hy)) (hsmall y hy)
      _ = r := add_halves _
  have hu : UniformContinuousOn e L :=
    hL.uniformContinuousOn_of_continuous
      ((continuousOn_extChartAt (I := 𝓘(ℂ, E m)) (h x)).mono hLe)
  have hu' : TendstoUniformlyOn (fun j => e ∘ f j) (e ∘ h) atTop V := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
    filter_upwards [hevent, Metric.tendstoUniformlyOn_iff.mp hl δ hδ] with j hj hdist
    exact fun y hy => hmod _ (hhL hy) _ (hj hy) (hdist y (hVK hy))
  -- The model space is complete, so the usual holomorphic limit theorem applies.
  have hd : ∀ᶠ j in atTop, DifferentiableOn ℂ (e ∘ f j) V := by
    filter_upwards [hevent] with j hj
    apply mdifferentiableOn_iff_differentiableOn.mp
    intro y hy
    have hsrc : f j y ∈ (chartAt (E m) (h x)).source := by
      rw [← extChartAt_source 𝓘(ℂ, E m)]
      exact hLe (hj hy)
    exact ((mdifferentiableWithinAt_iff_target_of_mem_source
      (I := 𝓘(ℂ, ℂ)) (I' := 𝓘(ℂ, E m)) (f := f j) hsrc).mp
      ((hf j).mono (hVK.trans hKΔ) y hy)).2
  have dh := hu'.tendstoLocallyUniformlyOn.differentiableOn hd ho
  apply MDifferentiableAt.mdifferentiableWithinAt
  apply (mdifferentiableAt_iff_target_of_mem_source (mem_chart_source (E m) (h x))).mpr
  exact ⟨hc, (mdifferentiableOn_iff_differentiableOn.mpr dh).mdifferentiableAt
    (ho.mem_nhds hxV)⟩
