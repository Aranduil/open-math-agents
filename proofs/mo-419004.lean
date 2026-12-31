import OMAStatements.S_mo_419004

open Diffeology Set Topology

namespace OMA.Mo419004

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev allPlots : DiffeologicalSpace Bool where
  plots _ := univ
  constant_plots _ := mem_univ _
  plot_reparam _ _ := mem_univ _
  locality _ := mem_univ _

private abbrev locallyClosedPlots : DiffeologicalSpace Bool where
  plots _ := {p | IsLocallyClosed (p ⁻¹' {true})}
  constant_plots b := by
    change IsLocallyClosed ((fun _ => b) ⁻¹' {true})
    cases b <;> simp [isOpen_empty.isLocallyClosed, isOpen_univ.isLocallyClosed]
  plot_reparam hp hf := IsLocallyClosed.preimage hp hf.continuous
  locality {n p} hp := by
    let s : Set (E n) := p ⁻¹' {true}
    change IsLocallyClosed s
    apply ((isLocallyClosed_tfae s).out 0 3).mpr
    intro x hx
    obtain ⟨u, hu, hxu, hlocal⟩ := hp x
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hu x hxu
    -- A smooth parametrization of the ball transfers local closedness to the true fiber there.
    let e := OpenPartialHomeomorph.univBall x r
    have hsource : e.source = univ := OpenPartialHomeomorph.univBall_source x r
    have htarget : e.target = Metric.ball x r := OpenPartialHomeomorph.univBall_target x hr
    have hmap (y : E n) : e y ∈ u := hball <| htarget ▸ e.map_source (by simp [hsource])
    have he : IsOpenEmbedding e := e.isOpenEmbedding hsource
    have hpre : IsLocallyClosed (e ⁻¹' s) :=
      hlocal hmap OpenPartialHomeomorph.contDiff_univBall
    have hinter : IsLocallyClosed (s ∩ range e) := by
      simpa only [image_preimage_eq_inter_range] using
        hpre.image he.isInducing he.isOpen_range.isLocallyClosed
    have hxrange : x ∈ range e :=
      e.toPartialEquiv.target_subset_range (htarget.symm ▸ Metric.mem_ball_self hr)
    obtain ⟨v, z, hv, hz, heq⟩ := hinter
    have hxv : x ∈ v := (heq ▸ mem_inter hx hxrange).1
    refine ⟨v ∩ range e, ⟨hxv, hxrange⟩, hv.inter he.isOpen_range, ?_⟩
    rintro y ⟨⟨hyv, hyrange⟩, hycl⟩
    have hyz : y ∈ z := (closure_minimal (fun t ht => (heq ▸ ht).2) hz)
      (he.isOpen_range.closure_inter ⟨hycl, hyrange⟩)
    exact (heq.symm ▸ mem_inter hyv hyz).1

private theorem indiscrete_of_locallyClosedPlots (D : DiffeologicalSpace Bool)
    (h : ∀ p : E 1 → Bool, IsLocallyClosed (p ⁻¹' {true}) → @IsPlot Bool D 1 p) :
    D.dTopology = ⊤ := by
  classical
  let boolTopology : TopologicalSpace Bool := D.dTopology
  have membership (s : Set Bool) (hs : IsOpen s) (a b : Bool) (ha : a ∈ s) (hb : b ∉ s) :
      False := by
    let p : E 1 → Bool := fun x => if x = 0 then a else b
    have hp : IsLocallyClosed (p ⁻¹' {true}) := by
      cases a <;> cases b
      · simp [p, isOpen_empty.isLocallyClosed]
      · convert (isOpen_compl_singleton (x := (0 : E 1))).isLocallyClosed using 1
        ext x
        by_cases hx : x = 0 <;> simp [p, hx]
      · convert (isClosed_singleton (x := (0 : E 1))).isLocallyClosed using 1
        ext x
        by_cases hx : x = 0 <;> simp [p, hx]
      · simp [p, isOpen_univ.isLocallyClosed]
    have hopen := D.isOpen_iff_preimages_plots.mp hs p (h p hp)
    have hpre : p ⁻¹' s = {0} := by
      ext x
      by_cases hx : x = 0 <;> simp [p, hx, ha, hb]
    rw [hpre] at hopen
    exact not_isOpen_singleton 0 hopen
  have htop : IndiscreteTopology Bool := IndiscreteTopology.of_forall_inseparable fun a b =>
    inseparable_iff_forall_isOpen.mpr fun s hs =>
      ⟨fun ha => by_contradiction fun hb => membership s hs a b ha hb,
       fun hb => by_contradiction fun ha => membership s hs b a hb ha⟩
  exact htop.eq_top

private theorem smooth_real_iff (D : DiffeologicalSpace Bool) (hD : D.dTopology = ⊤)
    (f : Bool → ℝ) : @DSmooth Bool ℝ D _ f ↔ f false = f true := by
  let boolDiffeology : DiffeologicalSpace Bool := D
  let boolTopology : TopologicalSpace Bool := D.dTopology
  let compatible : IsDTopologyCompatible Bool := ⟨rfl⟩
  let indiscrete : IndiscreteTopology Bool := ⟨hD⟩
  constructor
  · intro hf
    exact ((Inseparable.all false true).map hf.continuous').eq
  · intro hf
    have h : f = fun _ => f true := by
      funext b
      cases b
      · exact hf
      · rfl
    rw [h]
    exact dSmooth_const

private theorem rationalPlot_not_locallyClosed :
    ∃ p : E 1 → Bool, ¬ IsLocallyClosed (p ⁻¹' {true}) := by
  classical
  let q : Set ℝ := range ((↑) : ℚ → ℝ)
  let p : E 1 → Bool := fun x => decide (x 0 ∈ q)
  refine ⟨p, fun h => ?_⟩
  let line : ℝ → E 1 := fun t => WithLp.toLp 2 (fun _ : Fin 1 => t)
  have hline : Continuous line :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_id)
  have hfiber : line ⁻¹' (p ⁻¹' {true}) = q := by
    ext t
    change decide (t ∈ q) = true ↔ t ∈ q
    simp
  have hq := h.preimage hline
  rw [hfiber] at hq
  have hdense : Dense q := Rat.denseRange_cast
  have hopen := hq.isOpen_coborder
  rw [coborder_eq_union_closure_compl, hdense.closure_eq, compl_univ, union_empty] at hopen
  obtain ⟨x, hxq, hxi⟩ := dense_irrational.inter_open_nonempty q hopen (by
    exact ⟨0, 0, by simp⟩)
  exact hxi hxq

end OMA.Mo419004

open OMA.Mo419004 in
theorem OMA.solution : type_of% @OMA.S_mo_419004.main := by
  have h₁ := indiscrete_of_locallyClosedPlots allPlots (fun _ _ => mem_univ _)
  have h₂ := indiscrete_of_locallyClosedPlots locallyClosedPlots (fun _ h => h)
  refine ⟨allPlots, locallyClosedPlots, h₁, h₂, smooth_real_iff _ h₁, smooth_real_iff _ h₂, ?_⟩
  intro h
  obtain ⟨p, hp⟩ := rationalPlot_not_locallyClosed
  exact hp (h 1 p (mem_univ _))
