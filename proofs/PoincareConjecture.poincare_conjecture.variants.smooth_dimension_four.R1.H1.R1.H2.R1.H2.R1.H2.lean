-- Complete proof of PoincareConjecture.poincare_conjecture.variants.smooth_dimension_four.R1.H1.R1.H2.R1.H2.R1.H2
-- (Every compact manifold with boundary W modeled on EuclideanHalfSpace 5 is second countable,
--  hence any closed subspace A embedded via IsClosedEmbedding i : A -> W is second countable.)
--
-- Author: Xavier Butler (with AI research assistance).

import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H2_R1_H2_R1

namespace OMA.PoincareSecondCountableH2

open Set Topology

private lemma secondCountable_of_compact_charted
    {H W : Type*} [TopologicalSpace H] [SecondCountableTopology H]
    [TopologicalSpace W] [CompactSpace W] [ChartedSpace H W] :
    SecondCountableTopology W := by
  have hcov : (univ : Set W) ⊆ ⋃ w : W, (chartAt H w).source := by
    intro w _
    exact mem_iUnion.mpr ⟨w, mem_chart_source H w⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun w : W => (chartAt H w).source)
    (fun w : W => (chartAt H w).open_source) hcov
  have hchart_sc : ∀ w : W, SecondCountableTopology ((chartAt H w).source) := by
    intro w
    exact (chartAt H w).toHomeomorphSourceTarget.isInducing.secondCountableTopology
  let Bw : ∀ w : W, Set (Set ((chartAt H w).source)) :=
    fun w => (@TopologicalSpace.exists_countable_basis ((chartAt H w).source) _ (hchart_sc w)).choose
  have hBw_cnt : ∀ w : W, (Bw w).Countable :=
    fun w => (@TopologicalSpace.exists_countable_basis ((chartAt H w).source) _ (hchart_sc w)).choose_spec.1
  have hBw_bas : ∀ w : W, TopologicalSpace.IsTopologicalBasis (Bw w) :=
    fun w => (@TopologicalSpace.exists_countable_basis ((chartAt H w).source) _ (hchart_sc w)).choose_spec.2.2
  let B : Set (Set W) :=
    ⋃ w ∈ (s : Set W), (fun U : Set ((chartAt H w).source) => (Subtype.val '' U : Set W)) '' (Bw w)
  have hB_cnt : B.Countable :=
    s.countable_toSet.biUnion fun w _ => (hBw_cnt w).image _
  have hB_bas : TopologicalSpace.IsTopologicalBasis B := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · intro V hV
      rcases mem_iUnion₂.mp hV with ⟨w, _, U, hU, rfl⟩
      exact (chartAt H w).open_source.isOpenMap_subtype_val U ((hBw_bas w).isOpen hU)
    · intro x O hx hO
      have hx_cov : x ∈ ⋃ w ∈ s, (chartAt H w).source := hs (mem_univ x)
      rcases mem_iUnion₂.mp hx_cov with ⟨w, hws, hxw⟩
      have hpre_open : IsOpen ((Subtype.val : (chartAt H w).source → W) ⁻¹' O) :=
        hO.preimage continuous_subtype_val
      have hx_pre : (⟨x, hxw⟩ : (chartAt H w).source) ∈ (Subtype.val : (chartAt H w).source → W) ⁻¹' O := hx
      obtain ⟨U, hU_mem, hxU, hUO⟩ := (hBw_bas w).exists_subset_of_mem_open hx_pre hpre_open
      refine ⟨Subtype.val '' U, ?_, ⟨⟨x, hxw⟩, hxU, rfl⟩, image_subset_iff.mpr hUO⟩
      exact mem_iUnion₂.mpr ⟨w, hws, ⟨U, hU_mem, rfl⟩⟩
  exact ⟨⟨B, hB_cnt, hB_bas.eq_generateFrom⟩⟩

end OMA.PoincareSecondCountableH2

theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro A B W _ _ _ _ _ _ _ _ _ _ _ _ _ i j hnot hi _ _ _ _ _
  let _ : SecondCountableTopology (EuclideanHalfSpace 5) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  let _ : SecondCountableTopology W :=
    OMA.PoincareSecondCountableH2.secondCountable_of_compact_charted (H := EuclideanHalfSpace 5)
  exact False.elim (hnot hi.isEmbedding.isInducing.secondCountableTopology)
