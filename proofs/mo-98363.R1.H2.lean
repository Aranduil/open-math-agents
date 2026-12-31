import OMAReductions.R_mo_98363_R1

-- Step mo-98363.R1.H2: hypothesis H2 of reduction mo-98363.R1
-- Credit: @PythonProgrammer77
-- H2 := ∀ (R : Type) [TopologicalSpace R] [ChartedSpace E4 R], ¬ Nonempty R → UniversalExotic R →     ∃ (M : Type) (_top : TopologicalSpace M) (_charts : ChartedSpace E3 M),       letI : ChartedSpace E4 (M × ℝ) := prodChartedSpace E3 M ℝ ℝ       T2Space M ∧ SecondCountableTopology M ∧ ConnectedSpace M ∧       ¬ CompactSpace M ∧ IsManifold 𝓘(ℝ, E3) ∞ M ∧ OrientedAtlas M ∧       Embeds R (M × ℝ)

-- Source: https://mathoverflow.net/questions/98363 by cccmjj.
-- The compact-piece and covering arguments in @Cameron-Lyons's notes
-- on mo-98363 motivate keeping both conclusions for arbitrary four-spaces.
open OMA.S_mo_98363 Topology Metric

namespace FourSpaceLifts

/-- Pick one centre for all compact neighborhoods and all based lifts.
Only the underlying topology is used. In particular the lifted embedding
is a topological open embedding, with no claim about smoothness. -/
theorem centre {R : Type} [TopologicalSpace R] [ChartedSpace E4 R]
    (s : FourSpace R) :
    ∃ x : R,
      (∀ K : Set R, IsCompact K → ∃ B : Set R, IsCompact B ∧ IsConnected B ∧
        x ∈ interior B ∧ K ⊆ interior B) ∧
      (∀ {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
        (q : Z → Y) (_ : IsCoveringMap q) (f : R → Y) (_ : IsOpenEmbedding f)
        (z : Z), q z = f x →
        ∃ g : R → Z, IsOpenEmbedding g ∧ g x = z ∧ q ∘ g = f) := by
  obtain ⟨e⟩ := s.2
  refine ⟨e.symm 0,?_,?_⟩
  · intro K hK
    obtain ⟨r,hr,sub⟩ := (hK.image e.continuous).isBounded.subset_ball_lt 0 0
    let B := closedBall (0 : E4) r
    have conn : IsConnected B :=
      ⟨⟨0, mem_closedBall_self hr.le⟩, (convex_closedBall (0 : E4) r).isPreconnected⟩
    have ins : e ⁻¹' ball 0 r ⊆ interior (e.symm '' B) := by
      apply interior_maximal _ (isOpen_ball.preimage e.continuous)
      intro y hy
      exact ⟨e y, ball_subset_closedBall hy, e.symm_apply_apply y⟩
    refine ⟨e.symm '' B, (isCompact_closedBall _ _).image e.symm.continuous,
      conn.image _ e.symm.continuous.continuousOn,ins ?_,fun y hy => ins ?_⟩
    · simpa only [Set.mem_preimage,e.apply_symm_apply] using
        (mem_ball_self hr : (0 : E4) ∈ ball 0 r)
    · exact sub (Set.mem_image_of_mem e hy)
  · intro Y Z _ _ q cov f emb z hz
    let F : C(E4,Y) := ⟨f ∘ e.symm,emb.continuous.comp e.symm.continuous⟩
    obtain ⟨G,⟨hG,hq⟩,_⟩ := cov.existsUnique_continuousMap_lifts F 0 z hz
    have comm : q ∘ (G ∘ e) = f := by
      funext y
      have he : q (G (e y)) = f (e.symm (e y)) := congrFun hq (e y)
      simpa only [Function.comp_apply,e.symm_apply_apply] using he
    refine ⟨G ∘ e, cov.isLocalHomeomorph.isOpenEmbedding_of_comp
      (by rw [comm]; exact emb) (G.continuous.comp e.continuous),?_,comm⟩
    simpa only [Function.comp_apply,e.apply_symm_apply] using hG

end FourSpaceLifts

theorem OMA.solution : OMA.R_mo_98363_R1.H2 := by
  intro R _ _ empty h
  obtain ⟨x,_⟩ := FourSpaceLifts.centre h.1
  exact (empty ⟨x⟩).elim
